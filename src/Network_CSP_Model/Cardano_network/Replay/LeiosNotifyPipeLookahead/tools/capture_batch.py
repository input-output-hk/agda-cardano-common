#!/usr/bin/env python3
"""Batch-replay every LeiosNotify session of a multi-host raw capture through LookaheadMain.

The raw log is split by its JSON `host` field; each host subset goes through
normalize_logs.split_into(include_notify=True), keeping original raw line numbers.
Every Notify session runs locally (server under generic-next and node-next, client
once) and is labeled with generation "<NewMux count before it>.<Done segment within
that mux>". The count is per host, so one NewMux missing from a host's log shifts its
later labels, and literal addresses (reconnects reuse ports) are no shared evidence.
Pairs are therefore never inferred for the checker: a client at host A on "x y" and
the unique server at another host on the literal "y x" with an equal label are only
listed in DIR/pair-candidates.jsonl for review. Only pairs the operator declares in
--pairs FILE, a JSON list of
  {"client": {"host", "connection", "generation"}, "server": {...}}
(each endpoint one session of its role, hosts differ, connections literal swaps,
generations may differ) run paired, under both contracts, recorded
pairing=operator-declared; without --pairs the summary says pairing=none.
Timeouts, output-budget and heap exhaustion are resource-inconclusive; exit/tag
disagreement is checker-inconclusive. Neither is a protocol verdict.

Every session is checked from the protocol's initial state, so a run needs
--assume-fresh: the operator asserts that (generation 0.* sessions have no recorded
NewMux), and every result row and the summary record freshness=operator-asserted.

Writes DIR/results.jsonl, DIR/summary.json, DIR/pair-candidates.jsonl and DIR/input.sha256
(DIR must be new; a --pairs entry that resolves to no session refuses the run before DIR exists).
"""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SILENCED = 'driver-log-no-request-votes'
CONTRACTS = ('generic-next', 'node-next')
ENDPOINT = ('host', 'connection', 'generation')


def module_at(name, path):
    """Load repository-owned helpers by path, never via the interpreter search path."""
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


RUNNER = module_at('capture_batch_runner', HERE / 'replay_lookahead.py')
NORMAL = module_at('capture_batch_normal', HERE.parents[1] / 'LogProcessing/normalize_logs.py')
PAIR = RUNNER.PAIR
NEWMUX = NORMAL.MUX + 'NewMux'


def owners(raw):
    """Map raw line -> host for Notify and NewMux rows; count NewMux lines per (host, connection)."""
    owner, muxes = {}, defaultdict(list)
    with open(raw, encoding='utf-8') as lines:
        for number, line in enumerate(lines, 1):
            marked = NORMAL.LN in line or NEWMUX in line  # raw text only picks error over skip
            try:
                try:
                    record = NORMAL.decode_record(line)  # selects by decoded ns, as split_into does
                except ValueError:
                    if marked:
                        raise
                    continue
                if record is None or 'ns' not in record:
                    if marked:
                        raise ValueError('no JSON record with "ns"')
                    continue
                ns = record['ns']
                if not (isinstance(ns, str) and (ns.startswith(NORMAL.LN) or ns == NEWMUX)):
                    continue
                host = record['host']
                if not isinstance(host, str) or not host:
                    raise ValueError('host must be a nonempty string')
                owner[number] = host
                if ns == NEWMUX:
                    muxes[host, record['data']['bearer']['connectionId']].append(number)
            except (ValueError, KeyError, TypeError) as exc:
                raise ValueError('%s line %d: Notify/NewMux row needs JSON with ns, host and data: %s'
                                 % (raw, number, exc)) from exc
    return owner, muxes


def sessions(raw, out, owner, muxes):
    """Split each host subset in place (other lines blanked) so .src files keep raw line numbers."""
    found = []
    for index, host in enumerate(sorted(set(owner.values()))):
        target = out / 'sessions' / ('host-%02d' % index)
        target.mkdir(parents=True)
        with open(raw, encoding='utf-8') as lines:
            rows = NORMAL.split_into((line if owner.get(n) == host else '' for n, line in enumerate(lines, 1)),
                                     target, include_notify=True)
        segments = Counter()
        for sid, cid, role, *_rest, protocol in rows:  # rows are in session-open order
            if protocol != 'notify':
                continue
            stem = target / ('%s-notify-%s' % (sid, role))
            src = stem.with_suffix('.src').read_text().splitlines()
            first = int(src[0].split()[0])
            mux = bisect_left(muxes[host, cid], first)
            segment = segments[cid, role, mux]
            segments[cid, role, mux] += 1
            found.append({'host': host, 'connection': cid, 'role': role, 'generation': '%d.%d' % (mux, segment),
                          'firstLine': first, 'lastLine': int(src[-1].split()[0]),
                          'file': stem.with_suffix('.txt'), 'sourceMap': stem.with_suffix('.src')})
    return found


def swapped(cid):
    """The peer's view of a literal "local remote" connection string, or None."""
    parts = cid.split(' ')
    return parts[1] + ' ' + parts[0] if len(parts) == 2 else None


def pairs(found):
    """Pair a client with a server only if each is the other's unique exact-literal, equal-generation match."""
    clients = defaultdict(list)
    servers = defaultdict(list)
    for s in found:
        (clients if s['role'] == 'client' else servers)[s['connection'], s['generation']].append(s)
    matched = []
    for c in (s for s in found if s['role'] == 'client'):
        cands = [s for s in servers[swapped(c['connection']), c['generation']] if s['host'] != c['host']]
        if len(cands) == 1:
            back = [x for x in clients[c['connection'], c['generation']] if x['host'] != cands[0]['host']]
            if back == [c]:
                matched.append((c, cands[0]))
    return matched


def declared_pairs(spec, found):
    """Resolve the operator's --pairs list to (client, server) sessions; refuse any unmatched or non-swapped entry."""
    if not isinstance(spec, list):
        raise ValueError('--pairs must hold a JSON list')
    matched = []
    for n, item in enumerate(spec):
        ends = []
        for role in ('client', 'server'):
            want = item.get(role) if isinstance(item, dict) else None
            if not (isinstance(want, dict) and all(isinstance(want.get(k), str) for k in ENDPOINT)):
                raise ValueError('--pairs entry %d: %s needs string host, connection and generation' % (n, role))
            hits = [s for s in found if s['role'] == role and all(s[k] == want[k] for k in ENDPOINT)]
            if len(hits) != 1:
                raise ValueError('--pairs entry %d: %s %s matches %d sessions, not 1'
                                 % (n, role, json.dumps({k: want[k] for k in ENDPOINT}), len(hits)))
            ends.append(hits[0])
        c, s = ends
        if c['host'] == s['host'] or swapped(c['connection']) != s['connection']:
            raise ValueError('--pairs entry %d: hosts must differ and connections must be literal swaps' % n)
        if any(e is x for pair in matched for x in pair for e in ends):
            raise ValueError('--pairs entry %d: a session is already in another declared pair' % n)
        matched.append((c, s))
    return matched


def classify(execution, observation):
    """Return (status, firstDiagnostic); only an exit code agreeing with the first-line tag is a verdict."""
    out, err = execution['stdout'].splitlines(), execution['stderr']
    if execution['failure'] or 'heap exhausted' in err.lower():
        return 'resource-inconclusive', execution['failure'] or 'heap exhausted'
    expected = {0: 'accepted-prefix', 1: 'protocol-rejected', 2: 'invalid-input'}
    if observation == SILENCED:
        expected[3] = 'undetermined'
    detail = next((l for l in out[1:] if not l.startswith(('observation=', 'initial=', 'connection='))), None)
    if not out or expected.get(execution['code']) != out[0]:
        return 'checker-inconclusive', (err.strip().splitlines() or ['exit/tag disagree'])[0]
    return out[0], detail


def run_batch(raw, checker, out, observation, timeout=60, heap='512M', pairs_file=None):
    """Run every local session and every operator-declared pair sequentially; return the summary counts."""
    if not re.fullmatch(r'[1-9][0-9]*[KMG]', heap):
        raise ValueError('heap must be a positive K/M/G limit, for example 512M')
    raw, checker, out = Path(raw).resolve(), Path(checker).resolve(), Path(out).resolve()
    if any(c.isspace() for c in raw.name):
        raise ValueError('raw log file name must not contain whitespace (it labels pair sources)')
    if not (checker.is_file() and os.access(checker, os.X_OK)):
        raise ValueError('%s is not an executable checker' % checker)
    owner, muxes = owners(raw)  # validate before creating DIR
    spec = json.loads(Path(pairs_file).read_text()) if pairs_file else []
    with tempfile.TemporaryDirectory(prefix='capture-batch-') as stage:  # split and resolve --pairs before DIR exists
        stage = Path(stage)
        found = sessions(raw, stage, owner, muxes)
        matched = declared_pairs(spec, found)
        out.mkdir(parents=True)  # refuses an existing DIR, so runs never mix
        if (stage / 'sessions').exists():
            shutil.move(str(stage / 'sessions'), str(out / 'sessions'))
    for s in found:
        s['file'], s['sourceMap'] = (out / s[k].relative_to(stage) for k in ('file', 'sourceMap'))
    (out / 'input.sha256').write_text('%s  %s\n' % (RUNNER.sha256_file(raw)[0], raw))
    candidates = pairs(found)  # per-host generation labels are no pairing evidence: listed for review, never checked
    with open(out / 'pair-candidates.jsonl', 'w') as stream:
        for c, s in candidates:
            stream.write(json.dumps({e['role']: {k: e[k] for k in (*ENDPOINT, 'role', 'firstLine', 'lastLine')}
                                     for e in (c, s)}) + '\n')
    counts = Counter()

    def run(row, mode, args, source):
        argv = [str(checker), *args, '--observation', observation, '--assume-fresh', '+RTS', '-M' + heap, '-RTS']
        execution = RUNNER.execute(argv, timeout, 1048576)
        status, diagnostic = classify(execution, observation)
        row = dict(row, mode=mode, status=status, exit=execution['code'], seconds=execution['seconds'],
                   firstDiagnostic=diagnostic, sourceFile=str(source), freshness='operator-asserted')
        counts['/'.join([mode, row['role'], row['contract'], status])] += 1
        with open(out / 'results.jsonl', 'a') as stream:
            stream.write(json.dumps(row) + '\n')

    for s in found:
        key = {k: s[k] for k in ('host', 'connection', 'role', 'generation')}
        for contract in (CONTRACTS if s['role'] == 'server' else ('-',)):
            run(dict(key, contract=contract), 'local',
                ['--notify-lookahead', str(s['file']), '--role', s['role'],
                 '--next-contract', 'generic-next' if contract == '-' else contract], s['file'])
    for index, (c, s) in enumerate(matched):
        pair_file = out / 'pairs' / ('pair-%04d.txt' % index)
        pair_file.parent.mkdir(exist_ok=True)
        key = dict(host=[c['host'], s['host']], connection=c['connection'], role='pair',
                   generation=[c['generation'], s['generation']], pairing='operator-declared')
        try:
            declared = [PAIR.endpoint(dict(node=e['host'], connection=Path(e['file']).stem, generation=e['generation'],
                                           capture='fresh', file=str(e['file']), source=raw.name,
                                           sourceMap=str(e['sourceMap'])), role, out, 'LeiosNotifyP')
                        for e, role in ((c, 'client'), (s, 'server'))]
        except (ValueError, OSError) as exc:
            for contract in CONTRACTS:
                counts['paired/pair/%s/invalid-input' % contract] += 1
                with open(out / 'results.jsonl', 'a') as stream:
                    stream.write(json.dumps(dict(key, mode='paired', contract=contract, status='invalid-input',
                                                 exit=None, seconds=0, firstDiagnostic=str(exc),
                                                 sourceFile=str(pair_file), freshness='operator-asserted')) + '\n')
            continue
        pair_file.write_text('\n'.join(['pair LeiosNotifyP pair-%04d %s-%s' % (index, c['generation'], s['generation']),
                                        declared[0][0], declared[1][0], *declared[0][1], *declared[1][1]]) + '\n')
        for contract in CONTRACTS:
            run(dict(key, contract=contract), 'paired',
                ['--paired-notify-lookahead', str(pair_file), '--next-contract', contract], pair_file)
    summary = dict(sorted(counts.items()), pairedMatched=len(matched), pairedUnmatched=len(found) - 2 * len(matched),
                   pairing='operator-declared' if matched else 'none', pairCandidates=len(candidates),
                   freshness='operator-asserted')
    (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary


def synthetic_log(path):
    """Two hosts: one graceful pair (after NewMux) and one client-only session with a RequestNext row.
    One Notify row is supervisor-wrapped (node JSON in a `message` string after a journal prefix);
    one NewMux and one Notify namespace are spelled with JSON \\u escapes."""
    def row(host, cid, ns, **msg):
        return {'host': host, 'at': 't', 'ns': ns, 'data': {'peer': {'connectionId': cid}, 'msg': msg}}

    def mux(host, cid):
        return {'host': host, 'at': 't', 'ns': 'Net.Mux.Remote.NewMux', 'data': {'bearer': {'connectionId': cid}}}

    a, b, ln = '10.0.0.1:3001 10.0.0.2:3001', '10.0.0.2:3001 10.0.0.1:3001', 'LeiosNotify.Remote.'
    rows = [mux('A', a), mux('B', b),
            row('B', b, ln + 'Send.BlockAnnouncement'), row('A', a, ln + 'Receive.BlockAnnouncement'),
            row('A', a, ln + 'Send.Quit'), row('B', b, ln + 'Receive.Quit'),
            row('B', b, ln + 'Send.Canceled'), row('A', a, ln + 'Receive.Canceled'),
            row('B', b, ln + 'Send.Done'), row('A', a, ln + 'Receive.Done'),
            row('A', '10.0.0.1:3001 10.0.0.3:3001', ln + 'Send.RequestNext'),
            row('A', a, 'LeiosFetch.Remote.Send.Done')]
    rows[7] = {'message': 'node[1]: ' + json.dumps(rows[7])}  # A Receive.Canceled
    text = [json.dumps(r) for r in rows]
    text[0] = text[0].replace('Net.Mux', 'Net\\u002eMux')  # A NewMux
    text[2] = text[2].replace('LeiosNotify', 'Leios\\u004eotify')  # B Send.BlockAnnouncement
    path.write_text('not json\n' + ''.join(t + '\n' for t in text))


def lost_mux_log(path):
    """Seven rows where B lost its first NewMux, so A's first and B's second session both get label 1.0."""
    ab, ba = '10.0.0.1:3001 10.0.0.2:3001', '10.0.0.2:3001 10.0.0.1:3001'
    mux = lambda host, cid: {'host': host, 'at': 't', 'ns': NEWMUX, 'data': {'bearer': {'connectionId': cid}}}
    done = lambda host, cid, way: {'host': host, 'at': 't', 'ns': NORMAL.LN + way + '.Done',
                                   'data': {'peer': {'connectionId': cid}, 'msg': {}}}
    rows = [mux('A', ab), done('A', ab, 'Receive'), done('B', ba, 'Send'), mux('A', ab), mux('B', ba),
            done('A', ab, 'Receive'), done('B', ba, 'Send')]
    path.write_text(''.join(json.dumps(r) + '\n' for r in rows))


FAKE = '''import sys
from pathlib import Path
args = sys.argv[1:]
text = Path(args[1]).read_text()
if %r:
    import time; time.sleep(30)
if args[0] == '--notify-lookahead' and 'RequestNext' in text and '%s' in args:
    print('invalid-input\\nobservation=fake\\ninitial=fake\\ninput line 2: silenced kind present'); raise SystemExit(2)
print('accepted-prefix\\nobservation=fake\\ninitial=fake\\nfake accepted'); raise SystemExit(0)
'''


def selftest(checker=None, out=None):
    """Assert the per-session/pair summary on the synthetic capture; a fake checker unless one is given."""
    run = lambda code, out, err='': dict(code=code, stdout=out, stderr=err, failure=None)
    assert classify(run(3, 'undetermined\nconnection=c\nno verdict'), SILENCED) == ('undetermined', 'no verdict')
    assert classify(run(3, 'undetermined\n'), 'driver-log')[0] == 'checker-inconclusive'
    assert classify(run(251, '', 'Heap exhausted;'), SILENCED)[0] == 'resource-inconclusive'
    assert classify(run(1, 'accepted-prefix\n'), SILENCED)[0] == 'checker-inconclusive'
    with tempfile.TemporaryDirectory(prefix='capture-batch-') as tmp:
        tmp = Path(tmp)
        # Keep the smoke capture beside --out so input.sha256 names a surviving file.
        raw = Path(str(out) + '-capture.log') if out else tmp / 'capture.log'
        synthetic_log(raw)
        fakes = []
        for slow in (False, True):
            fake = tmp / ('fake-slow' if slow else 'fake')
            fake.write_text('#!' + sys.executable + '\n' + FAKE % (slow, SILENCED))
            fake.chmod(0o700)
            fakes.append(fake)
        cli = [sys.executable, '-I', '-B', __file__, '--raw', str(raw), '--checker', str(fakes[0]),
               '--out', str(tmp / 'unasserted'), '--observation', 'driver-log']
        p = subprocess.run(cli, capture_output=True)  # no freshness assertion: refused before DIR exists
        assert p.returncode == 2 and not (tmp / 'unasserted').exists(), p
        ab, ba = '10.0.0.1:3001 10.0.0.2:3001', '10.0.0.2:3001 10.0.0.1:3001'

        def declare(name, client, server):
            """Write a one-pair --pairs file from (host, connection, generation) triples."""
            (tmp / name).write_text(json.dumps([dict(client=dict(zip(ENDPOINT, client)),
                                                     server=dict(zip(ENDPOINT, server)))]))
            return tmp / name

        declared = declare('pairs.json', ('A', ab, '1.0'), ('B', ba, '1.0'))
        summary = run_batch(raw, checker or fakes[0], out or tmp / 'run', SILENCED, timeout=15, pairs_file=declared)
        expect = {'local/server/node-next/accepted-prefix': 1, 'local/server/generic-next/accepted-prefix': 1,
                  'local/client/-/invalid-input': 1, 'local/client/-/accepted-prefix': 1,
                  'paired/pair/node-next/accepted-prefix': 1, 'paired/pair/generic-next/accepted-prefix': 1,
                  'pairedMatched': 1, 'pairedUnmatched': 1, 'pairing': 'operator-declared', 'pairCandidates': 1,
                  'freshness': 'operator-asserted'}
        assert summary == expect, summary
        rows = [json.loads(l) for l in ((out or tmp / 'run') / 'results.jsonl').read_text().splitlines()]
        assert {(r['role'], r['connection'], str(r['generation'])) for r in rows} == {
            ('client', '10.0.0.1:3001 10.0.0.2:3001', '1.0'), ('server', '10.0.0.2:3001 10.0.0.1:3001', '1.0'),
            ('client', '10.0.0.1:3001 10.0.0.3:3001', '0.0'), ('pair', ab, "['1.0', '1.0']")}, rows
        assert {r['freshness'] for r in rows} == {'operator-asserted'}, rows
        assert {r.get('pairing') for r in rows if r['mode'] == 'paired'} == {'operator-declared'}, rows
        graceful = next(r for r in rows if r['role'] == 'client' and r['generation'] == '1.0')
        assert 'Receive.Canceled' in Path(graceful['sourceFile']).read_text(), graceful  # wrapped row kept
        # Lost NewMux on B: the inferred candidate joins A line 2 with B line 7 (both 1.0) and is never checked.
        lost = tmp / 'lost-mux.log'
        lost_mux_log(lost)
        bare = run_batch(lost, checker or fakes[0], tmp / 'lost', SILENCED, timeout=15)
        cands = [json.loads(l) for l in (tmp / 'lost' / 'pair-candidates.jsonl').read_text().splitlines()]
        assert [tuple(c[e][k] for e in ('client', 'server') for k in ('host', 'firstLine', 'generation'))
                for c in cands] == [('A', 2, '1.0', 'B', 7, '1.0')], cands
        assert bare['pairing'] == 'none' and bare['pairedMatched'] == 0, bare
        assert not any(k.startswith('paired/') for k in bare) and not (tmp / 'lost' / 'pairs').exists(), bare
        run_batch(lost, checker or fakes[0], tmp / 'lost-declared', SILENCED, timeout=15,
                  pairs_file=declare('lost.json', ('A', ab, '2.0'), ('B', ba, '1.0')))
        paired = [r for r in map(json.loads, (tmp / 'lost-declared' / 'results.jsonl').read_text().splitlines())
                  if r['mode'] == 'paired']
        assert sorted(r['contract'] for r in paired) == sorted(CONTRACTS), paired
        assert all(r['host'] == ['A', 'B'] and r['generation'] == ['2.0', '1.0'] and
                   r['pairing'] == 'operator-declared' for r in paired), paired
        for r in paired:
            text = Path(r['sourceFile']).read_text()
            assert 'client 6 ' in text and 'server 7 ' in text, text
            assert 'client 2 ' not in text and 'server 3 ' not in text, text
        cli = [sys.executable, '-I', '-B', __file__, '--raw', str(lost), '--checker', str(fakes[0]),
               '--out', str(tmp / 'undeclared'), '--observation', SILENCED, '--assume-fresh',
               '--pairs', str(declare('bad.json', ('A', ab, '9.9'), ('B', ba, '1.0')))]
        p = subprocess.run(cli, capture_output=True)  # declared endpoint matches no session: refused before DIR
        assert p.returncode == 2 and not (tmp / 'undeclared').exists() and b'matches 0 sessions' in p.stderr, p
        if checker:
            return {'selftest': 'passed', 'checker': str(checker), 'runs': len(rows), 'summary': summary}
        slow = run_batch(raw, fakes[1], tmp / 'slow', SILENCED, timeout=0.3, pairs_file=declared)
        assert set(k.split('/')[-1] for k in slow if '/' in k) == {'resource-inconclusive'}, slow
    return {'selftest': 'passed', 'checker': 'fake', 'runs': len(rows), 'timeoutControl': 'resource-inconclusive'}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--raw', type=Path, help='raw multi-host JSON capture')
    parser.add_argument('--checker', type=Path, help='compiled LookaheadMain (with --selftest: real-binary smoke)')
    parser.add_argument('--out', type=Path, help='new output directory')
    parser.add_argument('--observation', choices=['driver-log', SILENCED])
    parser.add_argument('--timeout', type=float, default=60, help='seconds per checker run (default 60)')
    parser.add_argument('--heap', default='512M', help='checker RTS heap cap (default 512M)')
    parser.add_argument('--selftest', action='store_true',
                        help='synthetic capture; fake checker unless --checker is given')
    parser.add_argument('--assume-fresh', action='store_true',
                        help='operator asserts every Notify session in the capture starts at the protocol\'s '
                             'initial state (including generation 0.* sessions, which have no recorded NewMux); '
                             'required to run the checker')
    parser.add_argument('--pairs', type=Path,
                        help='JSON list of operator-declared {"client": {host, connection, generation}, "server": '
                             '{...}} pairs; the only pairs checked (inferred ones go to pair-candidates.jsonl)')
    args = parser.parse_args()
    if args.selftest:
        if args.raw or args.observation or args.pairs:
            parser.error('--selftest takes only --checker/--out')
        print(json.dumps(selftest(args.checker, args.out), indent=2))
        return
    if not (args.raw and args.checker and args.out and args.observation):
        parser.error('--raw, --checker, --out and --observation are required unless --selftest is used')
    if not 0 < args.timeout < float('inf'):
        parser.error('--timeout must be finite and positive')
    if not args.assume_fresh:
        parser.error('protocol verdicts need --assume-fresh (operator freshness assertion)')
    try:
        summary = run_batch(args.raw, args.checker, args.out, args.observation, args.timeout, args.heap, args.pairs)
    except (OSError, ValueError) as exc:
        parser.exit(2, 'error: %s\n' % exc)
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
