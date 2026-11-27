# ChainSync control-trace checking

ChainSync is supported by the unified `CategoricalReplay` executable. It checks
the unchanged control language in `Cardano_network.Replay.ChainSyncSession`:
the eight message kinds, endpoint-relative agency, RequestNext depth,
AwaitReply phase, exclusive intersection requests, and Done. It does not validate
headers, intersection-point payloads, chain contents, or consensus properties.

## Specification and generic verification

`CategoricalReplay.FunctionalReplay.Check` adapts any Set₀ replay model with:

- a deterministic `next` function;
- proofs that successful updates are exactly the original visible steps;
- a proof that the replay model has no silent steps.

It provides a categorical machine, unit-hint `Checkable` and `Complete`,
exact echo-output observations, and bidirectional original-run correspondence.
`ChainSync.Checker k role` instantiates it with the existing
`ChainSyncSession.Spec k role.model`. Its Step is definitionally a successful
`next k role` update; its silent relation is empty.

The generic verifier decides these typed traces directly. There is no old
protocol search before it and no silent-hint reconstruction. ChainSync's client
bound defaults to 300. Its server remains sequential, regardless of the supplied
client bound. Depth zero still permits intersection and Done.

Existing PTree bridges retain their observations and premises. This is
control-level correspondence, not a new full-payload or deployed-code theorem.

## Build and use

Build the single executable using [USAGE.md](USAGE.md). From the repository root
in Ubuntu/WSL Bash:

```sh
/tmp/categorical-replay-build/CategoricalReplay --chainsync \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/chainsync-client.txt

python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_log.py test.log \
  --protocol chainsync --binary /tmp/categorical-replay-build/CategoricalReplay
```

For the synthetic capture, replace `test.log` with
`src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/chainsync.jsonl`. It yields one accepted
four-event session. Override the raw wrapper's depth with `--depth N`.

The same executable checks Fetch by default or with `--fetch`:

```text
CategoricalReplay [--fetch] FILE [DEPTH] [--source-map MAP]
CategoricalReplay --chainsync FILE [DEPTH] [--source-map MAP]
CategoricalReplay --help
```

The protocol flag precedes the filename. The raw wrapper supplies it based on
`--protocol`; both modes use the same binary. Source-map and verdict conventions
are in [USAGE.md](USAGE.md). The older `ChainSync.Main` standalone entry point
remains available for compatibility, but is not required for normal use.

The unchanged normalizer's control mode selects Fetch, BlockFetch and ChainSync.
The wrapper then checks only ChainSync sessions. Malformed records selected by
that normalizer remain input errors. This is independent-session checking, not
paired communication checking.

## Input and diagnostics

A normalized file begins with `role client` or `role server`. The existing
ChainSync parser accepts plain control names and exact tracer namespaces.
Extra payload tokens are syntax errors. Example:

```text
role client
Send RequestNext
Recv AwaitReply
Recv RollForward
Send Done
```

Verdicts are accepted-prefix/0, protocol-rejected/1, and invalid-input/2. Runtime
failures without consistent tags are inconclusive; the wrapper returns 3 for
those failures. Acceptance is finite-prefix acceptance.

Because transitions are visible and deterministic, diagnostics locate the first
error by following the same original next function once in forward order.
They retain visible-event, normalized-file and optional raw-line coordinates.
The generic verifier, rather than the diagnostic scan, supplies the verdict.

## Files and validation

- `FunctionalReplay.agda`: reusable deterministic checker and correspondence.
- `ChainSync/Checker.agda`: the original model instance.
- `ChainSync/Report.agda`: pure diagnostics.
- `Files.agda`: shared verdicts, source maps and normalized role framing.
- `Arguments.agda` and `Main.agda`: unified argument parsing and IO dispatch.
- `ChainSync/Tests.agda`: computation tests and source-run certificates.
- `tools/test_chainsync_cli.py`: compiled comparisons and raw-workflow tests.

The model adapters, proof tests, argument parser, file helpers and pure reports
are `--safe`. IO entry points use stdlib IO and guardedness.

```sh
# From src/Network_CSP_Model/Cardano_network/CategoricalReplay:
agda CategoricalReplay/ChainSync/Tests.agda +RTS -M2G -RTS

# From the repository root:
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/test_chainsync_cli.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --reference /path/to/original/Main
```

Validation includes 22 ChainSync verdict comparisons with the original checker
and the Fetch regression suite. In addition, the Niten batch checked 110 real
client sessions (52,819 events) at depth 300; all accepted and agreed with the
original checker. Real server-role coverage and full-payload validation remain
outstanding. See [BATCH_USAGE.md](BATCH_USAGE.md) and
[PROJECT_STATE.md](PROJECT_STATE.md) for the retained report and boundary limits.
