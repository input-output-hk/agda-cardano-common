# Bounded LeiosNotify checking

The unified categorical verifier supports the bounded prototype Notify model.
Use `--notify` for normalized input and `--protocol notify` for raw logs. The default depth is 1, matching the original `Main --notify`.

## Specification and scope

The source specification is
`Cardano_network.Replay.LeiosNotifyPipeline.Spec depth role.leiosNotify`.
This is the bounded credit model, not the implementation-lookahead model under
`Cardano_network.LeiosNotifyPipeLookahead`. Lookahead describes implementation
scheduling and callback semantics; it does not mean an unbounded pipeline. The
original checker exposes it through the separate `LookaheadMain` executable,
with explicit observation and callback-contract choices. The categorical CLI
currently supports only the bounded model.

Both local roles start with zero outstanding credits. A client sends RequestNext;
a server receives it. Each request adds one credit below the supplied bound.
A notification or Canceled consumes one credit. The bound applies to both roles.

Quit freezes request issuance. The client may drain owed notifications or
Canceled messages before receiving Done. After receiving Quit, the bounded
server sends Canceled for each remaining credit, then Done. Done requires an
empty credit count. Depth zero permits Quit/Done but no requests. EOF remains an
allowed finite prefix.

The parser retains announcement metadata, block/transaction offers and vote
hash/voter pairs. Those values are preserved exactly by categorical entries and
echo-output observations. State transitions inspect only direction and message
kind; acceptance does not validate payload provenance, signatures, hashes,
advertised sizes or ledger truth.

The older strict alternating `LeiosNotifySession.Spec` is also distinct: bounded
depth one permits Quit while a request is outstanding and subsequent draining.
This checker uses the same bounded target as the existing `Main --notify`.

## Generic verifier

`LeiosNotify.Checker depth role` instantiates `FunctionalReplay.Check` with the
source `nextKind depth role state (forget event)`. Source visible steps are
definitionally successful updates; the silent relation is empty.

The adapter supplies unit-hint Checkable/Complete instances, exact observations,
source-run certificates and bidirectional original-run correspondence. Runtime
decisions execute the unmodified categorical generic verifier directly.
There is no preliminary exhaustive Notify search or silent-hint reconstruction.

The existing `LeiosNotifyPipeBridge` and related original PTree results retain
their observations and premises. No protocol, PTree bridge, normalizer or external
generic-verifier implementation is changed by this integration.

## Build and use

Build the unified executable using [USAGE.md](USAGE.md). From the repository root
in Ubuntu/WSL Bash:

```sh
/tmp/categorical-replay-build/CategoricalReplay --notify \
  src/Network_CSP_Model/Cardano_network/CategoricalReplay/examples/notify-client.txt

python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_log.py test.log \
  --protocol notify --binary /tmp/categorical-replay-build/CategoricalReplay
```

The normalized and synthetic raw `examples/notify.jsonl` examples each accept six
events. Override normalized depth after the filename or use `--depth N` with
the wrapper:

```text
CategoricalReplay --notify FILE [DEPTH] [--source-map MAP]
```

A normalized example:

```text
role client
Send RequestNext
Recv BlockAnnouncement a 10 30
Send Quit
Recv Done
```

The existing parser accepts exact `LeiosNotify.Remote.Send/Receive` namespaces,
including the RequestNext/NotificationRequestNext alias. Announcements accept
either `-` or hash/slot/body-size metadata; offers and votes require their
existing payload syntax. Unknown kinds and malformed metadata are input errors.

Raw mode enables the existing Notify normalizer, then selects only Notify
sessions from its index. Fetch rows remain selected by the underlying normalizer;
malformed selected records remain input errors. Other modes still ignore Notify
records. Session boundaries and source maps retain the original conventions.

## Real-capture validation

The later Niten batch checked 222 Notify sessions (6,644,327 events; 110 client
and 112 server sessions) at bounded depth 1000 with NewMux boundaries. All
accepted and agreed with the original bounded checker. This is bounded-model
agreement, not implementation-lookahead verification. The default remains 1.
See [BATCH_USAGE.md](BATCH_USAGE.md) and [PROJECT_STATE.md](PROJECT_STATE.md)
for the retained report and the process-restart boundary qualification.

### Earlier capture without request/vote observations

The earlier `examples/miniprotocols-cardano-node.log` capture, no longer present
at that path, contained 1,965,040 Notify rows, distributed as follows:

| Message kind | Receive | Send |
| --- | ---: | ---: |
| BlockAnnouncement | 171532 | 355574 |
| BlockOffer | 164155 | 342660 |
| BlockTxsOffer | 163975 | 338938 |
| Canceled | 191785 | 235563 |
| Quit | 237 | 192 |
| Done | 192 | 237 |
| RequestNext / NotificationRequestNext | 0 | 0 |
| Votes | 0 | 0 |

This full-file observation scan found no request credits. The bounded verifier
expects RequestNext rows; it does not reconstruct unlogged requests. Therefore
this capture is not suitable for meaningful full-observation bounded verification.
No complete bounded-checker run of the capture is claimed.

The original lookahead tooling has a separate
`driver-log-no-request-votes` observation that hides both kinds. A categorical
adapter for that model/observation is not currently implemented. Absence of rows
alone does not establish intentional logger silencing, freshness, ordering or
losslessness; those capture assumptions must be established before interpreting
a lookahead result. Do not erase recorded rows, insert requests or raise the bound
to manufacture acceptance.

## Validation

From `src/Network_CSP_Model/Cardano_network/CategoricalReplay`:

```sh
agda CategoricalReplay/LeiosNotify/Tests.agda +RTS -M2G -RTS
```

Checker, report and proof tests use `--safe`. Tests include original executions
and categorical final-state certificates for both roles, exact row preservation,
pipeline capacity, zero-depth shutdown, pending prefixes, all notification
families, draining asymmetry and source impossibility derived from rejection.
The endpoint imports the earlier TxSubmission2, BlockFetch, ChainSync and Fetch
proof tests.

From the repository root:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/test_notify_cli.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --reference /path/to/original/Main
```

The suite compares 32 verdicts with the original bounded checker. It also checks
raw roles and protocol filtering, depth defaults/overrides, metadata errors and
visible/normalized/raw source coordinates. All earlier CLI suites remain
applicable to the unified executable. This validation establishes bounded-model
agreement, not lookahead or deployed-node conformance.
