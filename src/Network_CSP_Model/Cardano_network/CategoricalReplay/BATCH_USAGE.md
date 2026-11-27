# Reproducible capture batches

`tools/check_capture.py` checks a raw capture with the unified categorical
executable and saves a reviewable report bundle. It supports Fetch, ChainSync,
BlockFetch, TxSubmission2 and bounded Notify. It does not add new protocol
semantics, implementation-lookahead Notify, paired checking, or automatic repair
of missing observations.

The older `tools/check_log.py` remains the small, single-protocol workflow
documented in [USAGE.md](USAGE.md).

## Run a batch

From the repository root in Ubuntu/WSL Bash, after building the executable:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_capture.py \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/niten-capture.log \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --out src/Network_CSP_Model/Cardano_network/CategoricalReplay/reports/niten-run-001 \
  --notify-depth 1000 --boundaries mux --copy-capture
```

The output directory must not exist. A previous bundle is never overwritten
or merged. Choose a new name for each run. The library ignores `reports/`;
bundles can also be saved elsewhere. They remain on disk until explicitly
removed and can be large, especially with `--copy-capture`.

By default all five protocols are selected. Restrict the batch by repeating
`--protocol`:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_capture.py node.log \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --out src/Network_CSP_Model/Cardano_network/CategoricalReplay/reports/client-run-001 \
  --protocol chainsync --protocol blockfetch --boundaries lifecycle
```

The source normalizer is selected from the original Replay tree by default.
`--normalizer PATH` selects an explicit version, which is copied and fingerprinted
like the default. Normalization behavior is recorded by that source hash.

## Bounds and observations

| Protocol | Default | Override | Scope |
| --- | ---: | --- | --- |
| Fetch | 150 | `--fetch-depth N` | Existing client bound; sequential server |
| ChainSync | 300 | `--chainsync-depth N` | Client RequestNext pipeline; control only |
| BlockFetch | 100 | `--blockfetch-depth N` | Client range pipeline; control only |
| TxSubmission2 | 4 | `--txsubmission2-depth N` | Requester/server async queue; enriched control |
| Notify | 1 | `--notify-depth N` | Both roles' bounded prototype credits |

Zero is a valid bound. Bounds are explicit model parameters, not values inferred
from a capture. The Niten example uses 1000 for Notify to reproduce the previous
bounded checks; that is not a new default or a lookahead-node conformance claim.

`--boundaries mux` is the default: NewMux splits connection sessions, and protocol
Done ends its own session. `--boundaries lifecycle` uses the existing strict
handshake/thread/cleanup convention. There is no automatic fallback between
them. The selected convention is written to the manifest and each result.

Lifecycle tracking does not automatically reset on process-start markers.
A capture spanning a restart without old cleanup may therefore fail lifecycle
normalization. The Niten capture has this limitation; its recorded validation
uses NewMux boundaries. Any process partitioning or stronger freshness,
ordering and losslessness assertions remain separate responsibilities.

## Saved bundle

```text
BUNDLE/
  manifest.json
  summary.json
  results.jsonl
  artifacts/
    checker
    checker-help.stdout
    checker-help.stderr
    reference                  # with --reference
    normalize_logs.py
    check_capture.py
    capture.log                # with --copy-capture
  protocols/PROTOCOL/
    summary.json
    normalized/
      index.tsv
      interleaved.txt
      interleaved.src
      connections.tsv          # lifecycle mode
      sNNNN[-PROTOCOL]-ROLE.txt
      sNNNN[-PROTOCOL]-ROLE.src
    SESSION.stdout
    SESSION.stderr
    SESSION-reference.stdout   # with --reference
    SESSION-reference.stderr
```

`manifest.json` records:

- schema version, start/finish timestamps and environment;
- selected protocols, exact bounds, boundary convention and resource limits;
- raw capture SHA-256, byte length and original path;
- checker SHA-256, byte length, original path and retained artifact;
- reference checker identity when requested;
- copied normalizer and runner identities.

The unified checker has no semantic `--version` flag. Its exact executable
SHA-256 is the version identifier; the bundle also retains its help output.
A source checkout revision is not substituted for the binary's identity.
The retained executables still require a compatible OS/runtime; the bundle
does not package the entire Nix or system environment.

`summary.json` is the final aggregate report. It records each protocol's status,
session/event counts where normalization succeeded, role coverage, verdict
counts and reference comparison counts. `coverage_complete` means every selected
protocol was present and checked without evidence, input, runtime, comparison
or integrity gaps. It does not mean every trace was accepted.

`results.jsonl` contains one JSON object per checked session, appended as work
completes. Each result includes protocol, role, connection, bound, session end,
event count, normalized/map paths and hashes, structured checker verdict and
process outcome, and stdout/stderr paths and hashes. Rejection coordinates are
stored as `position.event_index`, `position.normalized_line`, and
`position.raw_line` when the checker supplies them. The original text diagnostics
are retained in stdout. Lifecycle results also record generation, handler thread
and handshake raw line.

Intermediate `manifest.state = running` or partial JSONL output is not a complete
batch verdict. If forcibly terminated before final reporting, retain those files
as partial artifacts; do not interpret missing results as acceptance.

## Input identity and retention

The original capture is never modified by the runner.

Without `--copy-capture`, the runner reads the original file and rechecks its hash
before final reporting. It must remain unchanged throughout the batch. A detected
change makes the batch inconclusive.

With `--copy-capture`, the runner verifies and retains a copy, then normalizes
that copy. This permits preserving a capture before the original filename is
reused for another node, as happened during the incremental validation sessions.
The checked raw input and retained executable/source snapshots are rehashed
before final reporting. A detected change is an integrity error and makes the
batch inconclusive. Normalized inputs, maps and process output hashes are
recorded per session; they can be checked again when reviewing a bundle.

The checker, optional reference, normalizer and runner are retained in the bundle;
later replacement of the original `/tmp` binaries does not change which binary
that batch used. Normalized sessions and source maps are preserved in either mode.

To recheck one preserved normalized session, use the retained checker, bound and
source map, for example:

```sh
BUNDLE=src/Network_CSP_Model/Cardano_network/CategoricalReplay/reports/niten-run-001
"$BUNDLE/artifacts/checker" --chainsync \
  "$BUNDLE/protocols/chainsync/normalized/s0001-chainsync-client.txt" \
  300 --source-map \
  "$BUNDLE/protocols/chainsync/normalized/s0001-chainsync-client.src"
```

Use the actual filename from that protocol's `index.tsv`. Commands in process
metadata record their original absolute paths; artifact/result paths are also
stored relative to the bundle for locating them after a move.

## Missing evidence and input isolation

Each protocol is normalized independently using the copied original normalizer.
The runner passes only that protocol's records and the selected connection
boundary records, replacing unrelated raw lines with blank rows to preserve
coordinates. Therefore a malformed Notify row or absent TxSubmission2 control
field cannot poison a valid ChainSync trace. Unknown/malformed selected rows
remain errors and are never silently discarded.

Per-protocol statuses include:

| Status | Meaning |
| --- | --- |
| accepted-prefix | Every extracted session accepts |
| protocol-rejected | At least one session rejects |
| missing-protocol | No wire-message session exists for this selection |
| missing-evidence | Selected TxSubmission2 rows omit required blocking or reply-emptiness evidence |
| invalid-input | Malformed selected data, invalid field types, boundary ambiguity or checker input error |
| inconclusive | Runtime/timeout/output/integrity failure or inconclusive/disagreeing reference comparison |

TxSubmission2 needs a logged JSON boolean `blocking` for RequestTxIds and a
`txIdCount` or `txIds` array for ReplyTxIds. Missing fields are evidence gaps;
present fields with invalid types or conflicting counts are invalid input.
No values are guessed from later messages.

A protocol whose normalization stops early has `wire_rows_seen`, not a claimed
whole-capture wire count. No checker sessions are run from its aborted partial
normalization. Other selected protocols continue.

Capture integrity and protocol semantics are separate. A valid fingerprint
identifies the checked bytes; it does not establish that the logger observed
every message or that the node conformed to the implementation.

## Verdict and exit conventions

A checker invocation is trusted only when its first stdout line and exit code
agree: accepted-prefix/0, protocol-rejected/1 or invalid-input/2.
An untagged failure, inconsistent code/tag, launch failure, timeout or excessive
output is inconclusive.

Batch exits:

| Exit | Aggregate status |
| --- | --- |
| 0 | All selected protocols present, checked and accepted |
| 1 | Protocol rejection |
| 2 | Invalid input |
| 3 | Inconclusive runtime/comparison/integrity result |
| 4 | Incomplete coverage due to missing protocols or evidence |

Precedence is inconclusive, invalid input, rejection, incomplete coverage, then
acceptance. A rejection can therefore determine exit 1 while the same summary
also reports missing TxSubmission2 coverage. Always read `coverage_complete`
and the per-protocol statuses as well as the exit code.

Default per-process limits are 60 seconds, 1G RTS heap, and 1 MiB combined saved
stdout/stderr. Override with `--timeout`, `--heap`, and `--max-output-bytes`.
Output overflow is inconclusive and saved output is truncated to the configured
combined byte cap. On Ubuntu/WSL, timeout/overflow kills the process group created
for the invocation. Memory is bounded through the compiled checker's RTS cap;
the existing Python normalizer still buffers session/interleaving data and has
no new streaming-memory guarantee.

## Optional original-checker comparison

Add `--reference /path/to/original/Main` to compare each normalized session
against the legacy replay executable:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_capture.py capture.log \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --reference /tmp/categorical-replay-reference-build/Main \
  --out src/Network_CSP_Model/Cardano_network/CategoricalReplay/reports/compared-run-001
```

This option expects original Replay/Main conventions: Fetch has no protocol
flag; other protocols use their existing flags; verdicts are prose on stdout
and normally exit 0. It is not an interface for LookaheadMain.

Both verdict and first rejection event index must agree. A disagreement or
inconclusive reference invocation makes the aggregate inconclusive while
preserving the categorical verdict and both outputs. Comparison is optional;
the original reference executable is not required. Fetch still reuses the
original search internally to reconstruct hints before generic verification;
the other four modes invoke the deterministic generic checker directly.

## Tests

```sh
python3 -I -B -W error::ResourceWarning \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/test_capture_batch.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --reference /tmp/categorical-replay-reference-build/Main
```

The 13 end-to-end test methods cover all five protocols, exact artifact identities,
original source coordinates, preserved rejection evidence, missing versus
malformed evidence, selected-protocol isolation, tag/code failures, timeouts,
output overflow, absent binaries, reference disagreement, capture mutation,
strict lifecycle failure without fallback, and refusal to overwrite an existing
bundle. It exercises the real compiled checker as well as controlled failure
executables. No Agda semantics or proof source is changed by this orchestration.
