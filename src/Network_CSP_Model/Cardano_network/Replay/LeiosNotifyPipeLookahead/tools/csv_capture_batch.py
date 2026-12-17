#!/usr/bin/env python3
"""Split a per-connection CSV capture into LeiosNotify sessions and replay each with LookaheadMain.

CSV columns: at,protocol,direction,msg,ebSlot,ebHash,ebBodySize,ebBytesSize,rbHash,voterId,nVotes
One file per remote address:port, named conn-<address>-<port>.csv. Role follows
message agency; Done closes that role's session. File order is kept (timestamps are
not sorted).

The capture has no NewMux, handshake or connection id, and an outbound reconnect
reuses the peer's listening port, so it lands in the same file as the dead
connection. A role's session is therefore also closed when its next row is a
RequestNext that follows at least --split-silence seconds without rows while that
session still has unanswered requests (a live client at full depth resumes with a
reply, not a request). When the new session ever has more replies than requests, the
split is kept and flagged tentativeBoundary=negative-balance for operator review: a
negative balance can come either from a live pause or from a reply logged before its
Send hook in a fresh session, and the log does not tell them apart. The checker only
runs under --assume-fresh: the operator asserts every inferred session starts on a
fresh connection, and every result row records freshness=operator-asserted.
--split-only writes the inferred boundaries without that assertion.

Each client session runs under `generic` and `node-client-control`; each server
session under `generic-next` and `node-next`. Timeouts are resource-inconclusive;
exit/tag disagreement is checker-inconclusive. Neither is a protocol verdict.

Writes OUT_DIR/sessions/, splits.jsonl, results.jsonl and summary.json (OUT_DIR must be new).

usage: csv_capture_batch.py CAPTURE_DIR OUT_DIR --checker BIN (--assume-fresh | --split-only)
                            [--timeout S] [--heap 2G] [--only GLOB] [--split-silence S]
       csv_capture_batch.py --selftest
"""
import argparse, csv, glob, itertools, json, os, subprocess, sys, tempfile, time
from collections import Counter
from datetime import datetime, timezone

sys.dont_write_bytecode = True
KIND = {'MsgLeiosNotificationRequestNext': 'RequestNext', 'MsgQuit': 'Quit',
        'MsgLeiosBlockAnnouncement': 'BlockAnnouncement', 'MsgLeiosBlockOffer': 'BlockOffer',
        'MsgLeiosBlockTxsOffer': 'BlockTxsOffer', 'MsgLeiosVotes': 'Votes',
        'MsgCanceled': 'Canceled', 'MsgDone': 'Done'}
INITIATOR = {'RequestNext', 'Quit'}  # client sends; everything else the server sends
# (local checker, extra args) per role
RUNS = {'client': [('generic', ['--role', 'client', '--next-contract', 'generic-next']),
                   ('node-client-control', ['--role', 'client', '--client-policy', 'node-client-control'])],
        'server': [('generic-next', ['--role', 'server', '--next-contract', 'generic-next']),
                   ('node-next', ['--role', 'server', '--next-contract', 'node-next'])]}


def hexf(s):
    if not s or any(c not in '0123456789abcdefABCDEF' for c in s):
        raise ValueError('bad hex %r' % s)
    return s.lower()


def nat(s):
    if not s.isdigit():
        raise ValueError('bad natural %r' % s)
    return str(int(s))


def event(r, lossy):
    kind = KIND[r['msg']]
    direction = {'Send': 'Send', 'Receive': 'Recv'}[r['direction']]
    role = 'client' if (direction == 'Send') == (kind in INITIATOR) else 'server'
    if kind == 'BlockAnnouncement':
        f = [r['ebHash'], r['ebSlot'], r['ebBodySize']]
        pay = '-' if not any(f) else '%s %s %s' % (hexf(f[0]), nat(f[1]), nat(f[2]))
    elif kind == 'BlockOffer':
        pay = '%s %s %s' % (hexf(r['ebHash']), nat(r['ebSlot']), nat(r['ebBytesSize']))
    elif kind == 'BlockTxsOffer':
        pay = '%s %s' % (hexf(r['ebHash']), nat(r['ebSlot']))
    elif kind == 'Votes':
        # ponytail: CSV keeps one sample vote plus a count; payload does not constrain control.
        n = int(r['nVotes'] or 0)
        if n != 1:
            lossy['votesNot1'] += 1
        pay = '-' if n == 0 else '%s:%s' % (hexf(r['rbHash']), nat(r['voterId']))
    else:
        pay = ''
    return role, kind, ('%s %s %s' % (direction, kind, pay)).rstrip()


def stamp(s):
    """Seconds since the epoch; fractions vary in length and may carry a zone (Z or ±HH:MM) or a quote.
    The zone is kept; a timestamp without one is read as UTC, never in the machine's local timezone."""
    t = s.strip().strip('"')
    if t.endswith('Z'):
        t = t[:-1] + '+00:00'
    head, dot, frac = t.partition('.')
    digits = ''.join(itertools.takewhile(str.isdigit, frac))
    d = datetime.fromisoformat(head + '.' + (digits + '000000')[:6] + frac[len(digits):] if dot else head)
    return (d if d.tzinfo else d.replace(tzinfo=timezone.utc)).timestamp()


def split(capture, out, only, silence):
    sessions, lossy = [], Counter()
    for path in sorted(glob.glob(os.path.join(capture, only))):
        conn = os.path.basename(path)[len('conn-'):-len('.csv')]
        seg = {'client': 0, 'server': 0}
        open_ = {}
        with open(path, newline='') as fh:
            for line, r in enumerate(csv.DictReader(fh), start=2):
                if r['protocol'] != 'LeiosNotify':
                    continue
                try:
                    role, kind, ev = event(r, lossy)
                    at = stamp(r['at'])
                except (KeyError, ValueError) as e:
                    sys.exit('%s:%d: invalid row: %s' % (path, line, e))
                gap = None
                if role in open_:
                    s = open_[role]
                    if kind == 'RequestNext' and s['outstanding'] > 0 and at - s['lastAt'] >= silence:
                        gap = at - s['lastAt']
                        s['txt'].close(); s['src'].close()
                        s['endsBy'] = 'silence'
                        del open_[role]
                        seg[role] += 1
                if role not in open_:
                    name = '%s.%s.%d' % (conn, role, seg[role])
                    s = {'name': name, 'conn': conn, 'role': role, 'segment': seg[role],
                         'rows': 0, 'last': None, 'firstLine': line, 'outstanding': 0, 'low': 0,
                         'endsBy': 'eof', 'silenceBefore': None if gap is None else round(gap, 1),
                         'txt': open(os.path.join(out, 'sessions', name + '.txt'), 'w'),
                         'src': open(os.path.join(out, 'sessions', name + '.src'), 'w')}
                    s['txt'].write('role %s\n' % role)
                    open_[role] = s
                    sessions.append(s)
                s = open_[role]
                s['txt'].write(ev + '\n')
                s['src'].write('%d %s\n' % (line, r['at']))
                s['rows'] += 1
                s['last'] = kind
                s['lastAt'] = at
                s['outstanding'] += 1 if kind == 'RequestNext' else 0 if kind in ('Quit', 'Done') else -1
                s['low'] = min(s['low'], s['outstanding'])
                if kind == 'Done':
                    s['txt'].close(); s['src'].close()
                    s['endsBy'] = 'done'
                    del open_[role]
                    seg[role] += 1
        for s in open_.values():
            s['txt'].close(); s['src'].close()
    for s in sessions:  # live pause or reply logged before its Send hook: the operator decides
        s['tentativeBoundary'] = 'negative-balance' if s['silenceBefore'] is not None and s['low'] < 0 else None
    return sessions, lossy


def run(checker, txt, extra, timeout, heap):
    cmd = [checker, '--notify-lookahead', txt] + extra + ['--observation', 'driver-log', '--assume-fresh',
                                                          '+RTS', '-M' + heap, '-RTS']
    t = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return 'resource-inconclusive', None, time.monotonic() - t, 'timeout'
    lines = p.stdout.splitlines()
    tag = lines[0] if lines else ''
    expect = {0: 'accepted-prefix', 1: 'protocol-rejected', 2: 'invalid-input'}.get(p.returncode)
    status = tag if tag == expect else 'checker-inconclusive'
    diag = next((l for l in lines[1:] if l.strip() and not l.startswith(('observation=', 'initial=', 'connection='))),
                p.stderr.strip()[:300])
    return status, p.returncode, time.monotonic() - t, diag


def selftest():
    """A reconnect after silence splits; a live pause and a request with nothing outstanding
    do not; a split whose new session has more replies than requests is kept and flagged."""
    hdr = 'at,protocol,direction,msg,ebSlot,ebHash,ebBodySize,ebBytesSize,rbHash,voterId,nVotes\n'
    row = lambda t, d, m, f=',,,,,,': '2026-11-06T08:%s,LeiosNotify,%s,%s,%s\n' % (t, d, m, f)
    rn, cx = 'MsgLeiosNotificationRequestNext', 'MsgCanceled'
    rows = [row('00:00.0000001', 'Send', rn), row('00:00.0000002', 'Send', rn),
            row('00:01.0', 'Receive', cx),               # 1 outstanding
            row('02:00.0', 'Receive', cx),               # live pause of 119 s: reply, no split
            row('03:00.0', 'Send', rn),                  # 60 s, nothing outstanding: no split
            row('04:00.0', 'Send', rn),                  # 60 s, 1 outstanding: reconnect, split
            row('04:00.1', 'Send', rn)]
    live = [row('00:00.1', 'Send', rn), row('00:00.2', 'Send', rn),
            row('01:00.2', 'Send', rn),                  # candidate split after 60 s...
            row('01:00.3', 'Receive', cx), row('01:00.4', 'Receive', cx),
            row('01:00.5', 'Receive', cx)]               # ...3 replies to 1 request: kept, flagged
    bo = lambda t: row(t, 'Receive', 'MsgLeiosBlockOffer', '5,ab,,100,,,')
    early = [row('00:00.0', 'Send', rn), row('00:00.5', 'Send', 'MsgQuit'),  # Quit leaves 1 outstanding
             row('01:00.0', 'Send', rn),                 # 59.5 s later: split
             bo('01:00.1'), bo('01:00.2'),               # replies logged before their Send hook
             row('01:00.3', 'Send', rn)]
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, 'cap')); os.makedirs(os.path.join(d, 'out', 'sessions'))
        open(os.path.join(d, 'cap', 'conn-1.2.3.4-3001.csv'), 'w').write(hdr + ''.join(rows))
        open(os.path.join(d, 'cap', 'conn-5.6.7.8-3001.csv'), 'w').write(hdr + ''.join(live))
        open(os.path.join(d, 'cap', 'conn-9.9.9.9-3001.csv'), 'w').write(hdr + ''.join(early))
        ss, _ = split(os.path.join(d, 'cap'), os.path.join(d, 'out'), 'conn-*.csv', 30)
        got = [(s['name'], s['rows'], s['endsBy'], s['silenceBefore'], s['tentativeBoundary']) for s in ss]
        lines = [open(s['txt'].name).read().count('\n') for s in ss]
        fake = os.path.join(d, 'fake-checker')
        open(fake, 'w').write('#!%s\nprint("protocol-rejected\\nobservation=x\\ninitial=y\\n'
                              'input line 3: real reason"); raise SystemExit(1)\n' % sys.executable)
        os.chmod(fake, 0o755)
        fr = run(fake, ss[0]['txt'].name, [], 5, '64M')
    assert got == [('1.2.3.4-3001.client.0', 5, 'silence', None, None),
                   ('1.2.3.4-3001.client.1', 2, 'eof', 60.0, None),
                   ('5.6.7.8-3001.client.0', 2, 'silence', None, None),
                   ('5.6.7.8-3001.client.1', 4, 'eof', 60.0, 'negative-balance'),
                   ('9.9.9.9-3001.client.0', 2, 'silence', None, None),
                   ('9.9.9.9-3001.client.1', 4, 'eof', 59.5, 'negative-balance')], got
    assert lines == [s['rows'] + 1 for s in ss], lines  # role header + rows: nothing merged
    assert (fr[0], fr[1], fr[3]) == ('protocol-rejected', 1, 'input line 3: real reason'), fr
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, 'cap'))
        open(os.path.join(d, 'cap', 'conn-1.2.3.4-3001.csv'), 'w').write(hdr + rows[0])
        cli = [sys.executable, '-I', '-B', __file__, os.path.join(d, 'cap'), os.path.join(d, 'out'),
               '--checker', os.path.join(d, 'no-checker')]
        p = subprocess.run(cli, capture_output=True)  # no freshness assertion: refused
        assert p.returncode == 2 and not os.path.exists(os.path.join(d, 'out')), p
        p = subprocess.run(cli + ['--split-only'], capture_output=True)
        assert p.returncode == 0 and os.path.exists(os.path.join(d, 'out', 'splits.jsonl')), p
    assert stamp('2026-11-01T02:00:00Z') - stamp('2026-11-01T01:59:59Z') == 1
    assert (stamp('2026-11-01T02:00:00Z') == stamp('2026-11-01T02:00:00')
            == stamp('"2026-11-01T04:00:00.0000000+02:00"') == 1793498400.0)
    assert stamp('2026-11-06T08:00:00.0000001Z') == stamp('2026-11-06T08:00:00Z')
    print('selftest ok')


def main():
    if sys.argv[1:] == ['--selftest']:
        return selftest()
    ap = argparse.ArgumentParser()
    ap.add_argument('capture'); ap.add_argument('out')
    ap.add_argument('--checker', required=True)
    ap.add_argument('--timeout', type=float, default=600)
    ap.add_argument('--heap', default='2G')
    ap.add_argument('--only', default='conn-*.csv')
    ap.add_argument('--split-silence', type=float, default=30)
    ap.add_argument('--split-only', action='store_true', help='write sessions and splits.jsonl, run nothing')
    ap.add_argument('--assume-fresh', action='store_true',
                    help='operator asserts every inferred session (the first segment of each file and every '
                         'silence split) starts on a fresh connection; required to run the checker')
    a = ap.parse_args()
    if not (a.split_only or a.assume_fresh):
        ap.error('protocol verdicts need --assume-fresh (operator freshness assertion); '
                 '--split-only inspects the inferred boundaries without it')
    os.makedirs(os.path.join(a.out, 'sessions'))  # must be new
    sessions, lossy = split(a.capture, a.out, a.only, a.split_silence)
    with open(os.path.join(a.out, 'splits.jsonl'), 'w') as fh:
        for s in sessions:
            fh.write(json.dumps({k: s.get(k) for k in ('name', 'conn', 'role', 'segment', 'rows', 'firstLine',
                                                       'endsBy', 'silenceBefore', 'tentativeBoundary')}) + '\n')
    if a.split_only:
        return
    summary = Counter()
    with open(os.path.join(a.out, 'results.jsonl'), 'w') as res:
        for s in sessions:
            graceful = s['last'] == 'Done'
            for label, extra in RUNS[s['role']]:
                status, code, secs, diag = run(a.checker, s['txt'].name, extra, a.timeout, a.heap)
                row = {'session': s['name'], 'conn': s['conn'], 'role': s['role'], 'segment': s['segment'],
                       'rows': s['rows'], 'firstCsvLine': s['firstLine'], 'endsWithDone': graceful,
                       'endsBy': s['endsBy'], 'silenceBefore': s['silenceBefore'],
                       'tentativeBoundary': s['tentativeBoundary'], 'check': label, 'status': status, 'exit': code, 'seconds': round(secs, 2),
                       'firstDiagnostic': diag, 'freshness': 'operator-asserted'}
                res.write(json.dumps(row) + '\n'); res.flush()
                summary['%s/%s/%s/%s' % (s['role'], label, s['endsBy'], status)] += 1
                print(json.dumps(row), flush=True)
    report = {'sessions': len(sessions), 'freshness': 'operator-asserted', 'lossy': lossy,
              'tentativeBoundaries': sum(s['tentativeBoundary'] is not None for s in sessions),
              'counts': dict(sorted(summary.items()))}
    with open(os.path.join(a.out, 'summary.json'), 'w') as fh:
        json.dump(report, fh, indent=1)
    print(json.dumps(report, indent=1))


if __name__ == '__main__':
    main()
