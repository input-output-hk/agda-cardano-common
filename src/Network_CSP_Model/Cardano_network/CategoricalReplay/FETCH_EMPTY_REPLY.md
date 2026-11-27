# Niten Fetch empty-reply investigation

The current count rule should remain unchanged. The capture records the local
node rejecting the same malformed reply identified by the replay model:

`MsgLeiosBlockTxs count mismatch: (0,140)`

This is direct error evidence, not merely a disagreement between two checkers.
It does not establish why the remote peer returned no transactions, or prove a
particular remote implementation defect.

## Capture evidence

Original capture: `examples/niten-capture.log`.

SHA-256:
`62518f46210bb1c3ef5038656be54428d7289344a4987f1b54c83b61ec268609`.

Connection: `164.132.115.144:3010 149.248.207.219:3003`.
Original normalized session: `s0037-fetch-client`.

| Raw line | UTC time on 2026-11-10 | Observation |
| --- | --- | --- |
| 14347 | 13:44:02.418344403 | Handshake succeeds, handler thread 1066 |
| 15112 | 13:44:08.800207496 | NewMux |
| 26667 | 13:44:10.788488993 | Send BlockTxsRequest, 140 transactions |
| 26701 | 13:44:11.874222010 | Receive BlockTxs, count 0 and bytes 0 |
| 27011 | 13:44:12.233920113 | Application logs start of processing this reply |
| 27079 | 13:44:12.246232170 | Send another BlockTxsRequest, count 124 |
| 27080–27082 | 13:44:12.246279043–12.246345912 | Send three further requests |
| 34845 | 13:44:14.089271987 | Mini-protocol 19 exits with count-mismatch exception (0,140) |
| 34987 | 13:44:16.625995963 | Mux state becomes Dead |
| 35991 | 13:44:16.669816994 | Inbound governor records the same MuxErrored reason |
| 36892 | 13:44:17.121805331 | Connection handler records ShutdownPeer with that reason |
| 36930 | 13:44:17.350136723 | ConnectionCleanup |

The request and response are preserved exactly in the raw excerpt: the
normalizer did not manufacture the zero count or lose an echoed request ID.
BlockTxs replies are positional and have no echoed point or bitmap.

The relevant send rows use thread 1239, the receive/handler rows use thread
1238, and the connection handler uses thread 1066. The later sends precede the
recorded mini-protocol termination. The trace therefore does not establish that
the application treated the empty reply as valid. It is consistent with
concurrent sending while the failure is being processed/propagated; the exact
scheduler causality is not proved by timestamps alone.

The second startup sequence begins later, around raw line 61902. It does not
explain this earlier request/reply mismatch. The handshake, NewMux, malformed
exchange and matching exception occur in the first process run.

## Source checks

The current `ouroboros-consensus` working tree is a different implementation
generation, so its idle-only client is not used as evidence about the captured
prototype. The investigation inspected the locally available prototype revision
`2416493bfdbe93b761b3a4bb1ccf2b4a913e5e4b` (2026-11-01). This is a source
comparison point, not an established identity of either captured binary.

Paths below are relative to that consensus repository/revision:

| Source | Relevant rule |
| --- | --- |
| `ouroboros-consensus/src/ouroboros-consensus/LeiosDemoLogic.hs:1451` | The client compares vector length with requested offset count and raises `invalidReply` on mismatch |
| `LeiosDemoLogic.hs:1443` in the same directory | `invalidReply` emits arrival telemetry then raises an error |
| `LeiosDemoLogic.hs:297` in the same directory | The server throws when the database does not return every requested offset |
| `LeiosDemoLogic.hs:305` in the same directory | Missing/placeholder transaction bytes also cause a server exception |
| `ouroboros-consensus/src/ouroboros-consensus/LeiosDemoTypes.hs:1590` | Logged request count is the bitmap popcount |
| `LeiosDemoTypes.hs:1596` in the same directory | Logged response count is the actual vector length |
| `ouroboros-consensus/src/ouroboros-consensus/LeiosDemoOnlyTestFetch.hs:647` | Pipelined sending registers a receiver and continues the sender |
| `LeiosDemoOnlyTestFetch.hs:669` in the same directory | The receiver invokes the application handler unless already draining |

For example:

```sh
git -C ../ouroboros-consensus show \
  2416493bfdbe93b761b3a4bb1ccf2b4a913e5e4b:ouroboros-consensus/src/ouroboros-consensus/LeiosDemoLogic.hs
```

An empty vector is not an alternative successful reply to a nonempty request
under these rules. It is valid only when the requested count itself is zero.
A source/node contract that explicitly allows short batches would require its
own separately justified model; this investigation found no basis for changing
the checked count equality to accept this capture.

## Why the model rejects at event 3

`Cardano_network.Replay.LeiosFetchSession.Spec` requires equal transaction
counts in `cRecvTxs`. Its `cStop` transition permits entering a drain state,
where `cDrainTxs` consumes replies by kind without count matching. Draining
forbids issuing new requests.

Consequently:

- The first request and zero-count reply form an accepted weak prefix only via
  the existential drain path. The CLI reports this qualification.
- Adding the next request makes the prefix impossible: normal processing cannot
  explain event 2, and draining cannot explain event 3.
- The first rejected visible prefix is therefore event 3, at original raw line
  27079. The triggering reply mismatch is event 2, raw line 26701.

This is a peer/control abstraction, not a complete asynchronous driver or
whole-connection failure model. Acceptance of a drain prefix does not mean the
application validated its response or that the connection succeeded. The node's
recorded exception must not be dismissed merely because a shorter weak prefix
is accepted.

The categorical checker and the original replay checker agree on the complete
six-event trace and on the accepted two-event drain prefix. Neither replay
semantics nor the external generic verifier was changed.

## Preserved regression

`examples/regressions/leiosfetch-empty-reply/` contains:

- `client.txt`: the exact six normalized wire events;
- `client.src`: their original raw line numbers and timestamps;
- `capture.jsonl`: the six original wire records, in order;
- `evidence.json`: capture fingerprint, event coordinates, handshake and
  failure diagnostics, source-comparison revision and expected verdict.

The raw excerpt has its own lines 1–6; its third event is raw excerpt line 3.
Use `client.src` with the normalized fixture for coordinates in the original
capture. The excerpt omits handshake/lifecycle records, so it is a fresh-session
regression under the default raw normalization convention, not an independently
complete lifecycle capture.

From the repository root:

```sh
/tmp/categorical-replay-build/CategoricalReplay \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/regressions/leiosfetch-empty-reply/client.txt \
  150 --source-map \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/regressions/leiosfetch-empty-reply/client.src

python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/test_cli.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --reference /tmp/categorical-replay-reference-build/Main
```

The added tests preserve the full-trace rejection, the qualified accepted drain
prefix and the raw-normalization behavior. All 16 Fetch CLI methods passed,
including the previous 20 differential cases and two new reference comparisons.
No Agda source or executable changed, so no proof rebuild or executable relink
was required. Other protocol suites were not rerun for this fixture/test and
documentation change.
