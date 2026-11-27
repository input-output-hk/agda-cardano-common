# TxSubmission2 enriched-control checking

The unified executable accepts `--txsubmission2` for normalized sessions.
The raw wrapper accepts `--protocol txsubmission2`. Both reuse the unchanged
`Cardano_network.Replay.TxSubmission2Session.Spec k role.model`.

## Roles and scope

Unlike Fetch and BlockFetch, the TxSubmission2 `server` is the requester and
the `client` is the transaction submitter. Directions are relative to the
logged local endpoint:

| Local role | Init | Requests | Replies and Done | Capacity |
| --- | --- | --- | --- | --- |
| server (requester) | Recv | Send | Recv | configurable; default 4 |
| client (submitter) | Send | Recv | Send | sequential; ignores supplied bound |

Both roles start before Init. RequestTxIds NonBlocking and RequestTxs enqueue
different reply families in one FIFO. Replies must match the oldest request.
The requester bound counts outstanding asynchronous messages, not transaction
IDs, bytes or payload size.

RequestTxIds Blocking requires an empty asynchronous queue. While blocking,
only a NonEmpty ID reply or Done is permitted. Done closes the session; an Empty
reply is forbidden for a blocking request. Depth zero forbids asynchronous
requests but still allows Init, blocking requests and their replies or Done.
EOF is an allowed prefix boundary in every reachable state.

This checks agency, Init, FIFO families, capacity, blocking exclusivity,
reply emptiness and closure. It does not validate transaction contents, requested
ID membership, acknowledgement counts, advertised sizes or ledger validity.
Acceptance means an allowed finite control prefix.

## Generic verification and specification

The source visible relation is definitionally a successful
`TxSubmission2Session.next k role` update; its silent relation is empty.
`CategoricalReplay.TxSubmission2.Checker k role` therefore instantiates the
existing `FunctionalReplay.Check` adapter directly. It inherits unit-hint
Checkable/Complete instances, exact output observations, original-run
certificates and bidirectional source-trace correspondence.

Runtime decisions execute the unmodified categorical generic verifier; no
original exhaustive trace search precedes it. Diagnostics use the same source
next function only to locate a certified rejection.

The existing `TxSubmission2ClientBridge` and `TxSubmission2ServerBridge`
retain their control-level correspondences with the original PTree processes,
observations and premises. No protocol, bridge or external verifier source was
changed. The new checker does not establish deployed-code conformance.

## Build and use

Build the unified executable using [USAGE.md](USAGE.md). From the repository
root in Ubuntu/WSL Bash:

```sh
/tmp/categorical-replay-build/CategoricalReplay --txsubmission2 \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/txsubmission2-server.txt

python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_log.py test.log \
  --protocol txsubmission2 --binary /tmp/categorical-replay-build/CategoricalReplay
```

Override normalized depth after the filename, or use `--depth N` with the
wrapper. Normalized syntax:

```text
CategoricalReplay --txsubmission2 FILE [DEPTH] [--source-map MAP]
```

A requester example is:

```text
role server
Recv Init
Send RequestTxIds NonBlocking
Send RequestTxs
Recv ReplyTxIds Empty
Recv ReplyTxs
Send RequestTxIds Blocking
Recv Done
```

The example above accepts seven events at the default depth. The corresponding
synthetic enriched capture is `examples/txsubmission2.jsonl`; use it in place of
`test.log` to exercise normalization and source maps.

## Required log evidence

The existing strict parser requires these exact normalized control distinctions:

- `RequestTxIds Blocking` or `RequestTxIds NonBlocking`;
- `ReplyTxIds Empty` or `ReplyTxIds NonEmpty`.

Other shapes are Init, RequestTxs, ReplyTxs and Done. Exact tracer namespaces
are also accepted, using `TxSubmission.Remote.` and the exceptional `MsgInit`
spelling, for example `TxSubmission.Remote.Send.MsgInit`.

The existing normalizer requires enriched JSON message fields:

| Message | Required evidence |
| --- | --- |
| RequestTxIds | `blocking`: a JSON boolean |
| ReplyTxIds | `txIdCount`: a nonnegative integer, or `txIds`: a JSON array |

If both reply fields occur, their lengths/counts must agree. Missing flags,
unknown reply emptiness, invalid field types and contradictory counts are input
errors. The wrapper does not infer these distinctions from later messages.
Standard node tracing that omits them cannot be checked by this control model.

TxSubmission2 mode enables enriched normalization and filters its session index
to TxSubmission2. Other CLI modes continue to ignore TxSubmission2 rows and
do not acquire these evidence requirements. Fetch rows remain selected by the
underlying normalizer; malformed selected rows remain input errors. Connection
boundaries retain the original normalizer's conventions.

Source maps, verdict tags/exits and inconclusive runtime outcomes follow
[USAGE.md](USAGE.md). Sessions are checked independently; this does not add
paired or heterogeneous communication checking. Neither the earlier
`miniprotocols-cardano-node.log` capture nor the later Niten capture provides
TxSubmission2 wire-message coverage. Niten contains TxInbound termination
diagnostics, which are not protocol messages. Its batch result is
`missing-protocol`; suitable enriched real wire records are still needed.

## Validation

From `src/Network_CSP_Model/Cardano_network/CategoricalReplay`:

```sh
agda CategoricalReplay/TxSubmission2/Tests.agda +RTS -M2G -RTS
```

The checker, pure report and proof computations use `--safe`. Tests retain
both source final states and exact rows, exercise mixed queues and reversed
roles, and transfer a generic rejection back to source-trace impossibility.
The endpoint imports earlier BlockFetch, ChainSync and Fetch proof tests.

From the repository root:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/test_txsubmission2_cli.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --reference /path/to/original/Main
```

The CLI suite compares 37 verdicts against the original checker. It also checks
source coordinates, map validation, defaults and overrides, both raw roles,
protocol filtering, malformed/missing enriched evidence and conflicting reply
counts. Run all earlier CLI suites against the same binary for integration
regressions. These are synthetic/enriched-control tests, not real TxSubmission2
capture or payload validation.
