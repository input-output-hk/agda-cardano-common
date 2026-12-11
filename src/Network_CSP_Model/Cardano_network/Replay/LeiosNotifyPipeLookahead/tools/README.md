# LeiosNotify lookahead tools

Use `replay_lookahead.py` for normalized replay and `replay_raw_lookahead.py`
for raw-log replay. `lookahead_manifest.py`, `profiles/` and `raw-input/`
provide configuration and normalization. See the [replay guide](../README.md).

`check_agda.py` and `certify.py` support bounded Agda checks and certificates.
`run.py` and `Main.hs` retain controlled peer/driver regression scenarios.

Profiling, search stress, completion-history, arithmetic investigation and
candidate-patch tools and their associated reports have been removed.
Development evidence bundles and dated result reports have also been removed.
Historical research notes may still describe their earlier results.

## Normalized lookahead CLI and manifest runner

`LookaheadMain` is the lookahead CLI; [the replay guide](../README.md#normalized-input-and-cli-delivery)
lists its forms and exit codes and states the model scope, prefix semantics and
raw-fidelity limitations. The legacy `Replay/Main.agda` is separate.

Build `LookaheadMain` separately. Use a fresh disk-backed output directory;
splitting generation and GHC avoids holding both heaps simultaneously. From
`src/`, so that Agda picks up `csp-ptree.agda-lib` and its library
dependencies (running from the repository root with `-i src` fails to find
`Class.DecEq`):

```sh
LOOKAHEAD_BUILD=/var/tmp/leiosnotify-lookahead-build
agda --compile --ghc-dont-call-ghc \
  --compile-dir="$LOOKAHEAD_BUILD" \
  --ghc-flag=-O0 --ghc-flag=-threaded --ghc-flag=-rtsopts \
  Cardano_network/Replay/LeiosNotifyPipeLookahead/LookaheadMain.agda \
  +RTS -M2G -RTS
ghc --make -O -threaded -rtsopts -i"$LOOKAHEAD_BUILD" \
  -main-is MAlonzo.Code.Cardano_network.Replay.LeiosNotifyPipeLookahead.LookaheadMain \
  "$LOOKAHEAD_BUILD/MAlonzo/Code/Cardano_network/Replay/LeiosNotifyPipeLookahead/LookaheadMain.hs" \
  -o "$LOOKAHEAD_BUILD/LookaheadMain" +RTS -M2G -RTS
```

Use `-O` for capture-sized input: on 2026-11-10 it ran the generic client check
of a 730k-event session in 8.8 s instead of 93 s at `-O0`, and the
node-client-control check of a 2302-row session in 1.8 s instead of 31 s. The
GHC step then takes about a minute and 1 GB. `-O0` builds faster and gives the
same verdicts.

`LookaheadMain` is the new ordinary IO/environment/exit boundary; it is not a
safe theorem module. Its proof/report dependencies are checked separately with
`--safe`. Installed library interface caches may need to be generated on first
use of stdlib exit bindings.

Copy a [profile example](profiles/README.md), replace its illustrative capture
assertions/paths with actual declarations, and supply normalized local or paired
input in the existing grammar. Then use the bounded runner:

```sh
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/replay_lookahead.py \
  --checker "$LOOKAHEAD_BUILD/LookaheadMain" --manifest /path/to/manifest.json
```

Default runtime limits are 60 seconds, 512M checker heap and 16 MiB aggregate
normalized input/source-map bytes. Raw source hashes stream. The runner validates
declared artifacts, preserves each role's order/coordinates and checks the
binary's verdict tag against its exit code. Output is JSON. Exit classes are
0 accepted prefix, 1 protocol rejected, 2 invalid input, 3 missing capture
assertions, and 4 inconclusive/resource/checker failure or `model-undetermined`. Untagged direct CLI IO
exceptions are inconclusive, never a rejection proof. The validator alone
neither opens captures nor executes the checker.

Lightweight isolated checks and the compiled-CLI regression suite are:

```sh
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/lookahead_manifest.py --selftest
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/replay_lookahead.py --selftest
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/test_lookahead_cli.py \
  --binary "$LOOKAHEAD_BUILD/LookaheadMain" --out /tmp/new-lookahead-cli-regressions
```

The compiled-CLI suite has 66 cases at `6b52b420`, including one intentional
operational inconclusive (a missing input file). These synthetic tests do not establish
raw-log fidelity, source-map authenticity, whole-node completion, large-capture
performance or deployed implementation refinement.

## Raw capture preparation and correspondence

Start with the [capture preflight guide](capture-preflight/README.md). The
inspected local testnet config silences RequestNext and Votes in both directions.
The strict October 29 rescan confirms the old missing-request diagnosis, without
attributing that capture to the inspected config or rejecting the protocol.

The [raw helper guide](raw-input/README.md) specifies the accepted envelope,
selectors, canonical maps and limits. Normalize each explicitly selected endpoint
into a new output directory, retaining raw originals:

```sh
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/raw-input/lookahead_raw.py \
  normalize --raw /captures/client.log --selector /work/client-selector.json \
  --out /work/client
```

The outputs are `local.txt`, `local.src`, `map.jsonl` and `selector.json`.
Repeat for the server when checking a pair. The selector names exact `host`,
`connection`, `role`, `observedMuxGeneration` and `segmentAfterDone`; generation
zero means no NewMux was observed. No freshness or peer identity is inferred.

Prepare an existing [profile manifest](profiles/README.md), naming each endpoint's
`local.txt` as `file`, original log as `source`, and `local.src` as `sourceMap`.
For local mode, `checkerInput.file` can name that same `local.txt`. For paired
mode, assemble `pair.txt` with the existing
[paired session helper](../../LogProcessing/paired_sessions.py) and its existing
manifest format; it takes the endpoint fields `node`, `connection`, `generation`,
`capture`, `file`, `source` and `sourceMap`, rather than the entire new profile
manifest. Pairing and fresh/ordered/lossless assertions must have an operator's
stated basis. Keep unknown deployed revisions unknown.

Start the raw bindings file from
[`raw-replay-bindings.example.json`](raw-replay-bindings.example.json), a paired
client/server example. Retain exactly the roles in the replay manifest (drop
`server` in local mode), copy each endpoint's `selector.json` into `selector`,
and set `detailedMap` to its `map.jsonl`. Detailed-map paths resolve relative
to the bindings file. Then run:

```sh
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/replay_raw_lookahead.py \
  --checker "$LOOKAHEAD_BUILD/LookaheadMain" \
  --manifest /work/replay-manifest.json --raw-bindings /work/raw-bindings.json
```

This opt-in coordinator rederives every selected normalized event and canonical
line/byte/thread-map row before invoking the unchanged normalized runner. Selected
event omission, payload/coordinate tampering and extra rows fail distinctly from
model rejection. Exit classes remain 0 accepted prefix, 1 completed model
rejection, 2 invalid input, 3 missing declarations and 4 inconclusive. File
mutation/deletion and allocation failures remain inconclusive. The checker still
requires a matching verdict tag and exit code.

The default raw limits apply per endpoint scan: 16 GiB, ten million lines and
300 seconds, with the raw helper's bounded line/lifecycle state. The default
16 MiB aggregate metadata budget here includes the manifests, checker input,
local traces and both map formats. `--max-raw-bytes`, `--max-raw-records`,
`--max-raw-seconds` and `--max-input-bytes` override these explicitly; the
checker's separate `--timeout` defaults to 60 seconds and `--heap` to 512M.
Repeated scans of a shared raw file are deliberate, bounded and not an event
deduplication strategy. This is executable correspondence to supplied bytes,
not a formal proof about Python, a lossless logger or the deployed implementation.

Run the new controls with:

```sh
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/capture_preflight.py --selftest
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/raw-input/test_lookahead_raw.py
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/test_replay_raw_lookahead.py
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/test_replay_raw_lookahead.py \
  --binary "$LOOKAHEAD_BUILD/LookaheadMain"
```

Paired search cost is sensitive to schedule order on large inputs. Check local
endpoints first, keep explicit paired limits, and treat timeouts as
inconclusive; never replace a full inconclusive history by an accepted prefix.

## Silenced observation and capture batch replay

When the logger silences RequestNext and Votes in both directions, use the
existing CLI forms with `--observation driver-log-no-request-votes`:

```sh
LookaheadMain --notify-lookahead FILE --role client|server \
  --next-contract generic-next|node-next --observation driver-log-no-request-votes --assume-fresh
LookaheadMain --paired-notify-lookahead PAIR \
  --next-contract generic-next|node-next --observation driver-log-no-request-votes --assume-fresh
```

`LookaheadMain --help` documents both observation choices and their supported
forms. A silenced RequestNext/Votes row in the input is `invalid-input`; the
checker never erases it. Checker exit 3 is
`undetermined`: both local silenced checks pass but no paired protocol verdict
exists. It is only reachable in silenced paired mode. `replay_lookahead.py`
reports it as `model-undetermined` with exit class 4 and no protocol verdict.

`capture_batch.py` replays every Notify session of a multi-host raw capture:

```sh
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/capture_batch.py \
  --raw /captures/all-hosts.log --checker "$LOOKAHEAD_BUILD/LookaheadMain" \
  --out /var/tmp/new-batch-dir --observation driver-log-no-request-votes \
  --assume-fresh [--pairs pairs.json] [--timeout 60] [--heap 512M]
```

The tool works as follows:

- It splits the log by its top-level JSON `host` field. A Notify or NewMux row
  without one is an input error (exit 2), and no DIR is created.
- It runs `normalize_logs.split_into(..., include_notify=True)` on each host
  subset. Other lines are blanked, so the source maps keep raw line numbers.
- Each server session runs locally under `generic-next` and `node-next`. Each
  client session runs once, with contract `-`.
- Each session is labeled with generation `<NewMux rows for that
  host/connection before the session>.<Done segment>`. The count is per host,
  so a NewMux missing from one host's log shifts that host's later labels, and
  equal labels on two hosts do not show one connection. Addresses are literal
  and reconnects reuse ports, so the log holds no shared connection evidence.
- Pairs are therefore never inferred for the checker. A client at host A on
  `x y` and the unique server at another host on the literal `y x` with an
  equal generation are only listed in `pair-candidates.jsonl` for review.
- Only pairs the operator declares with `--pairs FILE` run paired, each under
  both contracts. FILE is a JSON list:

  ```json
  [{"client": {"host": "A", "connection": "10.0.0.1:3001 10.0.0.2:3001", "generation": "2.0"},
    "server": {"host": "B", "connection": "10.0.0.2:3001 10.0.0.1:3001", "generation": "1.0"}}]
  ```

  Each endpoint must match exactly one session of its role, the hosts must
  differ, the connections must be literal swaps and no session may be in two
  pairs; generations may differ. Otherwise the run exits 2 and no DIR is
  created. Other keys are ignored, so a reviewed `pair-candidates.jsonl` line
  is accepted. Without `--pairs` only local runs happen (`pairing: none`).
- Every session is checked from the protocol's initial state, so verdicts need
  the operator's `--assume-fresh` assertion (without it: exit 2, no DIR). It is
  recorded as `freshness: operator-asserted`. Generation `0.*` sessions have no
  recorded NewMux, so nothing in the capture shows where their connection began.
- Runs are sequential. Each run gets a timeout and an `+RTS -M<heap> -RTS` cap.
  A timeout, the output budget or heap exhaustion gives `resource-inconclusive`.
  An exit code that disagrees with the first-line tag gives
  `checker-inconclusive`.

DIR must be new. It receives:

- `results.jsonl`, one row per run with the keys `host connection role
  generation mode contract status exit seconds firstDiagnostic sourceFile
  freshness`.
  Paired rows have `host` and `generation` as `[client, server]`, `role: pair`
  and `pairing: operator-declared`.
- `summary.json`, counts keyed `mode/role/contract/status` plus `pairedMatched`
  (declared pairs), `pairedUnmatched` (sessions in no pair), `pairing`
  (`operator-declared` or `none`), `pairCandidates` and `freshness`.
- `pair-candidates.jsonl`, one unchecked inferred pair per line:
  `{"client": {...}, "server": {...}}`, each with `host connection generation
  role firstLine lastLine` (raw line numbers).
- `input.sha256`.
- The `sessions/` and `pairs/` inputs that were checked.

`--selftest` uses a synthetic two-host capture with a declared pair and a fake
checker, plus a timeout control. A second capture loses one NewMux on B, so the
only candidate joins the wrong sessions; it is checked only when declared
(A `2.0` with B `1.0`), and an undeclarable endpoint exits 2 with no DIR.
`--selftest --checker BIN --out DIR` runs the same assertions with a real
binary. Silenced acceptance is not full-observation acceptance.

## Per-connection CSV captures

`csv_capture_batch.py` replays a capture made of one CSV file per remote
address and port (`conn-<address>-<port>.csv`, columns `at,protocol,direction,msg,
ebSlot,ebHash,ebBodySize,ebBytesSize,rbHash,voterId,nVotes`):

```sh
python3 -I -B src/Cardano_network/Replay/LeiosNotifyPipeLookahead/tools/csv_capture_batch.py \
  CAPTURE_DIR /var/tmp/new-batch-dir --checker "$LOOKAHEAD_BUILD/LookaheadMain" \
  (--assume-fresh | --split-only) \
  [--timeout 600] [--heap 2G] [--only 'conn-*.csv'] [--split-silence 30]
```

- Role follows message agency. `Done` closes that role's session.
- The capture records no connection boundary, and an outbound reconnect reuses
  the peer's listening port, so both connections share one file. Without a
  split, the dead connection's unanswered requests stay open and the next
  connection looks like a depth violation. A role's session therefore also ends
  when a `RequestNext` follows at least `--split-silence` seconds without rows
  while requests are still unanswered (timestamps keep their zone; zone-less
  ones are read as UTC). A live client at full depth resumes with
  a reply, not a request.
- A split whose new session ever has more replies than requests is kept and
  flagged `tentativeBoundary: negative-balance` for operator review. The
  negative balance can come from a live pause or from a reply logged before its
  `Send` hook in a fresh session, and the log does not tell them apart. In the
  2026-11-05 capture 2 of 239 splits are flagged (after 30.9 s and 42.0 s of
  silence). Earlier versions merged them back as live pauses.
- Client sessions run under `generic` and `node-client-control`, server sessions
  under `generic-next` and `node-next`, all with `--observation driver-log
  --assume-fresh`. The checker runs only when the operator passes
  `--assume-fresh`, asserting that every inferred session (each file's first
  segment and every silence split) starts on a fresh connection; without it or
  `--split-only` the CLI exits 2. Result rows and `summary.json` record
  `freshness: operator-asserted`. Timeouts are `resource-inconclusive` and
  exit/tag disagreement is `checker-inconclusive`.

DIR must be new. It receives `sessions/` (each `.txt` with a `.src` map of CSV
line and timestamp), `splits.jsonl` (each session's rows, end (`done`,
`silence` or `eof`), the silence before it and its `tentativeBoundary`),
`results.jsonl` (which repeats `tentativeBoundary` on every row) and
`summary.json` (with a `tentativeBoundaries` count of the flagged sessions
whose verdicts rest on a boundary needing review). `--split-only` stops after
`splits.jsonl` and needs no freshness assertion.
`--selftest` covers a reconnect, a live pause, a request with nothing
outstanding, two flagged splits (a live pause and replies logged before their
`Send` hook), a `firstDiagnostic` that skips the checker's metadata lines, and
the CLI refusing to check without `--assume-fresh`.

The splits are a reading of the log, not observed connection boundaries. A
capture that records the local port or a connection id would make them
unnecessary.
