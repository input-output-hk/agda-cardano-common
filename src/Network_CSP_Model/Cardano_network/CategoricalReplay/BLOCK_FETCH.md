# BlockFetch control-trace checking

The unified executable supports `--blockfetch` for normalized sessions and the
raw wrapper supports `--protocol blockfetch`. The role header selects the
unchanged pipelined client or sequential server replay specification.

This checks the six control kinds, direction/agency, outstanding-request bound,
batch start/body/end ordering, NoBlocks and ClientDone. Range contents, block
payloads, hashes, chain validity and transport delivery are outside this
observation. Acceptance means an allowed finite prefix, including EOF during a
batch; it does not require ClientDone or a completed request.

## Specification and certified adapter

The source specifications are:

- `Cardano_network.Replay.BlockFetchClientSession.Spec k.model`;
- `Cardano_network.Replay.BlockFetchServerSession.model`.

Both have empty silent relations and successor lists of length zero or one.
`CategoricalReplay.BlockFetch.Checker` proves that each genuine source step has
exactly its singleton successor list. Taking its first element therefore gives
a deterministic `next` function with soundness and completeness proofs for the
original visible relation.

`Checker.Client k` and `Checker.Server` instantiate
`FunctionalReplay.Check`. They inherit unit-hint Checkable/Complete instances,
exact output observations, certificates and bidirectional original-run
correspondence. Runtime verdicts come directly from the unmodified categorical
generic verifier. The original exhaustive replay search is not run first.

The client bound defaults to 100, matching the original CLI. Requests may be
pipelined, including during a batch, while capacity remains. NoBlocks or
BatchDone completes one outstanding range; Block keeps the current batch open.
ClientDone requires an empty pipeline. Depth zero allows an empty prefix and
ClientDone, but no RequestRange.

The server consumes one RequestRange at a time, sends either NoBlocks or a
StartBatch/Block*/BatchDone sequence, then returns to idle. It ignores the client
bound, including zero. These are protocol receive/send observations, not mux
ingress observations.

Existing `BlockFetchClientBridge` and `BlockFetchServerBridge` connect these
source abstractions to the original PTree processes under their original
observations and premises. No bridge statement or original specification was
changed, and no new full-payload or deployed-code theorem is claimed here.

## Build and use

Build the unified executable as in [USAGE.md](USAGE.md). From the repository root
in Ubuntu/WSL Bash:

```sh
/tmp/categorical-replay-build/CategoricalReplay --blockfetch \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/blockfetch-client.txt

python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_log.py test.log \
  --protocol blockfetch --binary /tmp/categorical-replay-build/CategoricalReplay
```

The normalized example accepts five events. A synthetic raw example is provided
at `examples/blockfetch.jsonl`; it also yields one accepted five-event session.
The earlier `miniprotocols-cardano-node.log` capture contained only LeiosFetch
and LeiosNotify. The later Niten capture supplies real BlockFetch client traces;
see the validation results below.

```text
CategoricalReplay --blockfetch FILE [DEPTH] [--source-map MAP]
```

The flag precedes the filename. Override the wrapper bound with `--depth N`.
A normalized file begins with `role client` or `role server`. For example:

```text
role client
Send RequestRange
Recv StartBatch
Recv Block
Recv BatchDone
Send ClientDone
```

The existing strict parser also accepts exact BlockFetch tracer namespaces.
Extra payload tokens are parse errors. Source maps, verdict tags/exits and
runtime-failure handling follow [USAGE.md](USAGE.md). Rejection diagnostics use
the certified next functions to find the first failed visible step and retain
normalized-file and optional raw-line coordinates.

The existing normalizer's control mode selects Fetch, ChainSync and BlockFetch;
the wrapper filters the resulting session index to BlockFetch before checking.
Malformed rows selected by that normalizer remain input errors. Session
boundaries retain the normalizer's conventions. Each session is checked
independently; paired or heterogeneous communication checking is not added.

## Validation

From `src/Network_CSP_Model/Cardano_network/CategoricalReplay`:

```sh
agda CategoricalReplay/BlockFetch/Tests.agda +RTS -M2G -RTS
```

The checker, pure report and proof computations use `--safe`. Tests include
source-run certificates for both endpoints, exact row preservation, pipeline
and batch prefixes, invalid ordering, depth zero, sequential servers and a
rejection-derived impossibility of an original execution.

From the repository root:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/test_blockfetch_cli.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --reference /path/to/original/Main
```

The CLI suite compares 31 control-language verdicts with the original checker
and checks source coordinates, invalid source maps, defaults/overrides, both
raw endpoint roles and protocol filtering. Run the existing Fetch, ChainSync
and unified CLI suites against the same executable for integration regressions.

The Niten batch checked 78 real client sessions (3,774 events) at depth 100.
All accepted and agreed with the original checker. Real server-role coverage
remains outstanding. See [BATCH_USAGE.md](BATCH_USAGE.md) and
[PROJECT_STATE.md](PROJECT_STATE.md) for the retained report and boundary limits.
