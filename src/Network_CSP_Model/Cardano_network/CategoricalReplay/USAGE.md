# Unified mini-protocol file checking

One CategoricalReplay executable handles Fetch and control-only ChainSync,
BlockFetch, TxSubmission2 and bounded LeiosNotify. Fetch is the default; normalized
control inputs use --chainsync, --blockfetch, --txsubmission2 or --notify. The raw
wrapper selects the corresponding --protocol chainsync/blockfetch/txsubmission2/notify
value. See [CHAIN_SYNC.md](CHAIN_SYNC.md), [BLOCK_FETCH.md](BLOCK_FETCH.md),
[TX_SUBMISSION2.md](TX_SUBMISSION2.md) and [NOTIFY.md](NOTIFY.md) for scope and evidence.
Notify here means the bounded prototype; implementation-lookahead and silenced
observations are not selected by --notify.

Run the examples below in Ubuntu/WSL Bash. Repository-root commands use
`src/Network_CSP_Model/Cardano_network/CategoricalReplay` as the project directory.

For all-protocol checks with retained inputs, checker identities and structured
reports, use the batch workflow in [BATCH_USAGE.md](BATCH_USAGE.md):

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_capture.py capture.log \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --out src/Network_CSP_Model/Cardano_network/CategoricalReplay/reports/run-001
```

Each batch needs a fresh output directory. Missing protocols/evidence are
reported separately from malformed input, protocol rejection and runtime failure.
Set bounds and boundary conventions explicitly for the intended capture/model;
Notify remains the bounded prototype with default depth 1.

## Build the executable

Register the dependencies listed in [README.md](README.md), including the local
categorical-crypto checkout with `CategoricalCrypto/Machine/Trace.agda`. From
`src/Network_CSP_Model/Cardano_network/CategoricalReplay`:

```sh
REPLAY_BUILD=/tmp/categorical-replay-build
agda --compile --ghc-dont-call-ghc --compile-dir="$REPLAY_BUILD" \
  --ghc-flag=-O --ghc-flag=-threaded --ghc-flag=-rtsopts \
  CategoricalReplay/Main.agda +RTS -M2G -RTS
ghc --make -O -threaded -rtsopts -i"$REPLAY_BUILD" \
  -main-is MAlonzo.Code.CategoricalReplay.Main \
  "$REPLAY_BUILD/MAlonzo/Code/CategoricalReplay/Main.hs" \
  -o "$REPLAY_BUILD/CategoricalReplay" +RTS -M2G -RTS
```

Register the relocated standalone library at
`src/Network_CSP_Model/Cardano_network/CategoricalReplay/cardano-categorical-replay.agda-lib`,
alongside `src/Network_CSP_Model/cardano-network-csp.agda-lib` and its other
dependencies. The `.agda-lib` dependency names and `include: .` are unchanged;
`CategoricalReplay.*` imports resolve from this standalone root.
Update any existing library-registry entry that still names the former location.

Use `--library-file=/path/to/libraries` on Agda when using an isolated registry.
Generation and linking are separate to bound peak memory. `-rtsopts` is needed
for the raw-log wrapper's runtime heap cap. Build output belongs outside the
repository; run one Agda process at a time.

The `/tmp` paths below are build destinations; their contents may disappear
after cleanup or restart. In this workspace a retained checker/reference pair
is also available at `reports/niten-2026-11-20/artifacts/checker` and
`reports/niten-2026-11-20/artifacts/reference`, relative to this library root.
These ignored local artifacts are not included in a fresh clone.

## Check a raw test.log

From the repository root:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_log.py test.log \
  --binary /tmp/categorical-replay-build/CategoricalReplay
```

The wrapper uses the existing `normalize_logs.py` Fetch-only adapter, checks
every extracted session, and supplies each session's source map to the new
executable. It preserves file order, protocol-role session boundaries and raw
coordinates. It does not combine sessions into a paired communication check.
The default client pipeline bound is 150; override it with `--depth N`.

For captures with successful handshake/matching handler cleanup records instead
of NewMux boundaries, add `--connection-lifecycle`. Preserve one node process's
ordered capture and the existing normalizer's capture assumptions. Neither
normalization nor replay proves that the capture is complete or fresh.

Each session prints a verdict, followed by a total session count. Wrapper exits:

| Exit | Meaning |
| --- | --- |
| 0 | Every extracted session is an accepted prefix. |
| 1 | At least one protocol rejection, with no input/runtime failures. |
| 2 | Invalid capture/input, or no Fetch sessions, with no runtime failure. |
| 3 | Inconclusive: timeout, checker failure, missing binary, or inconsistent verdict tag/exit code. |

The wrapper continues checking remaining sessions after a checker failure.
It defaults to a 60-second timeout and a 1G RTS heap per session; change these
with `--timeout SECONDS` and `--heap SIZE`. Runtime failures take precedence
over input errors and protocol rejection. Normalized files are temporary; use
the next workflow to retain them.

A synthetic raw capture is provided for a quick smoke check:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_log.py \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/fetch.jsonl \
  --binary /tmp/categorical-replay-build/CategoricalReplay
```

Expected: one session, `accepted-prefix`, three events, exit 0.

## Check or retain normalized sessions

From the repository root:

```sh
OUT=$(mktemp -d /tmp/fetch-input.XXXXXX)
python3 -I -B \
  src/Network_CSP_Model/Cardano_network/Replay/LogProcessing/normalize_logs.py \
  test.log "$OUT/normalized" --fetch-only

/tmp/categorical-replay-build/CategoricalReplay \
  "$OUT/normalized/s0001-client.txt" 150 \
  --source-map "$OUT/normalized/s0001-client.src"
```

Choose the actual session filename from `index.tsv`; the first role may be
server. `CategoricalReplay` accepts one session file, not `interleaved.txt` or a paired
file. The optional depth precedes the optional source-map argument:

```text
CategoricalReplay [--fetch] FILE [DEPTH] [--source-map MAP]
CategoricalReplay --chainsync FILE [DEPTH] [--source-map MAP]
CategoricalReplay --blockfetch FILE [DEPTH] [--source-map MAP]
CategoricalReplay --txsubmission2 FILE [DEPTH] [--source-map MAP]
CategoricalReplay --notify FILE [DEPTH] [--source-map MAP]
CategoricalReplay --help
```

A small normalized input is also included:

```sh
/tmp/categorical-replay-build/CategoricalReplay src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/client.txt
```

Protocol flags precede the filename. The existing parsers are reused without
changing their grammars. Defaults are Fetch 150, ChainSync 300, BlockFetch 100
and TxSubmission2 4; bounded Notify defaults to 1. All modes select the endpoint
from the role header. Notify bounds outstanding credits at both roles.
A file begins with `role client` or `role server`, followed by Send/Recv events.
EOF is an allowed prefix boundary. The bound is a decimal natural, including zero.
Fetch, ChainSync and BlockFetch bound client pipelining and have sequential
servers. TxSubmission2 instead bounds the requester/server asynchronous queue;
its submitter/client stays sequential regardless of the supplied bound. Its raw
logs require explicit blocking and reply-emptiness evidence, as documented in
[TX_SUBMISSION2.md](TX_SUBMISSION2.md).

Source maps have one positive, strictly increasing raw line number per visible
event, followed optionally by metadata such as a timestamp. Their row count
must match the session. The normalizer's `.src` files have this format. Supplied
coordinates are provenance information, not a proof of physical packet origin.

## Read the result

The executable's first stdout line is one of:

| Tag | Exit | Meaning |
| --- | --- | --- |
| `accepted-prefix` | 0 | The parsed rows form an allowed finite execution prefix under the selected model and bound. |
| `protocol-rejected` | 1 | No allowed execution preserves the parsed rows. |
| `invalid-input` | 2 | Invalid arguments, normalized syntax, or source map. |

Explicit help exits 0 without a verdict tag. IO/runtime failures can exit without
a verdict tag; an exit code alone is not evidence of protocol rejection. The
raw-log wrapper checks both the tag and exit code and classifies these failures
as inconclusive.

Rejections identify the first impossible visible-event prefix, normalized file
line (including the role header), and raw line when a map is supplied. Inferred
service, throw, and drain entries do not shift visible-row coordinates.
Fetch diagnostics reuse the existing checked-history explanation and can
mention an earlier failed check: a shorter prefix may still have been explained
by draining. Fetch localization uses binary prefix search, validates both sides
of the candidate boundary, and retains the sequential scan as a fallback. The
other four modes locate the first failure by following their deterministic
source transition function once in forward order.

Fetch reconstructs silent hints before generic verification; the other modes
verify visible entries directly. Accepted Fetch draining-only histories retain
the original note explaining which checked reply failed. Acceptance establishes
an allowed finite prefix under the selected model, bound, and capture assumptions. It does not prove completion or
successful application processing of every reply.

## Validation

The pure reports and argument parser are `--safe`; the unified `Main.agda` is the IO boundary using the standard
library's IO/environment/exit bindings. All earlier proof-test modules remain
`--safe`.

With a compiled original `Cardano_network.Replay.Main` for comparison:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/test_cli.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --reference /path/to/original/Main
```

The suite covers source coordinates, source-map validation, CLI arguments,
draining diagnostics, raw normalization, all-session handling, empty/malformed
captures, runtime verdict consistency, first/middle/late failure boundaries,
and 20 differential Fetch cases. The 16 Fetch test methods also include the
empty-reply capture regression and two further original-checker comparisons.

Synthetic profiling is available through `tools/benchmark.py`; measurement
method, results, and limits are in [PERFORMANCE.md](PERFORMANCE.md). The earlier
`miniprotocols-cardano-node.log` capture (no longer present in `examples/`)
was checked for Fetch: 4,184 accepted prefixes and eight rejections. The eight
rejection positions agreed with the original checker. It contains no ChainSync or BlockFetch rows;
see [PROJECT_STATE.md](PROJECT_STATE.md) for capture-boundary limitations.
Its Notify rows omit RequestNext and Votes, so the bounded full-observation
Notify mode cannot meaningfully validate it; see [NOTIFY.md](NOTIFY.md).

The later Niten batch checked 216 Fetch sessions (215 accepted, one rejected),
110 ChainSync client sessions, 78 BlockFetch client sessions and 222 bounded
Notify sessions at depth 1000. All 626 reference comparisons agreed. TxSubmission2
wire records were absent. See [BATCH_USAGE.md](BATCH_USAGE.md) and
[PROJECT_STATE.md](PROJECT_STATE.md) for retained artifacts and boundary limits.

The older standalone Fetch and ChainSync entry-point sources remain available,
but the wrapper and recommended build now use the unified executable.

Unified argument/default regressions:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/test_unified_cli.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay
```


The real Niten empty-reply regression is preserved under
`examples/regressions/leiosfetch-empty-reply/`. Its full trace rejects at event
3 (original raw line 27079), after a zero-count reply to a 140-transaction request.
The preceding two-event prefix accepts only via draining; the capture itself
records a matching node exception. See [FETCH_EMPTY_REPLY.md](FETCH_EMPTY_REPLY.md)
for source analysis, exact evidence and reproduction commands.
