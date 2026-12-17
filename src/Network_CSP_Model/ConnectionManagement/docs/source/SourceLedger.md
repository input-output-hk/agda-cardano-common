# Source-to-transition ledger

The [branch matrix](BranchMatrix.md) records current branch classification.
Both configured directions now have initialized runs. Increment 96 supplies
the selected V15/Tx V2 and 5/120 inputs, with a finite policy-history abstraction.
G0/G2 are met for that reviewed profile. The pinned source still discards
Server admission handles and uses map-snapshot CM cleanup. The historical
registry and no-cancel admission joins are design variants and a separate
prototype. [Gate audit](GateAudit.md),
[model and prototype ordering](../design/DesignContract.md#model-and-prototype-ordering).

**Initial ledger: 15 October 2026; coverage status reconciled 4 November 2026.**
Companion to [DESIGN.md](../design/DESIGN.md).

**Source authority (promoted 9 November 2026, M6):** network
`2f1c154f248659b89523d5679ca532f442e7ed2a`, the dependency of consensus
`2e44d98a843168ba3b189e305820b79943ac7d1e`. CM Core, IG, Server and JobPool are
byte-identical at both network pins (source audit, 6 November), so ranges cited
below at `96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d` still locate the same code
for those files. Ranges in changed files (mux, handler setup, egress, diffusion,
governor, consensus DB) are cited at the new pin in the M3/M4 tables and the
[migration profile](MigrationProfile.md). Results and replays recorded at
`96ee6e…` / consensus `585a861…` keep that pin.
These are fixed baselines, not a claim about the latest branch heads.

The original ledger uses **Expanded** for entries that define selected
operation boundaries checked against the source. **Family** entries locate the
required behavior but still need per-branch transcription before coding. These design statuses alone do not mean implemented, tested, or proved.
The implementation coverage below records successive slices. An unexpanded branch is not implicitly
unreachable and must never silently become `nothing` in `advance`.

## Latest prototype audit (6 November 2026)

This heading refers to the source-baseline audit of the Leios prototype.
Increment 100's quiescent-shutdown prototype is recorded separately in the
[replay record](../../SourceReplay/README.md#quiescent-shutdown-prototype-increment-100).

The [current-source audit](../../reviews/connection-management-source-baseline-audit-2026-11-06.md)
verified the observed consensus/network pair `2e44d98…` / `2f1c154…` from live
refs and exact fetched objects. CM/IG/Server/JobPool source is unchanged, but mux
held-batch readiness, handler setup, egress ownership, governor observations and
synchronous DB completion waits require source-contract reconciliation.
At audit time the model kept its pins. The M0–M6 migration then reconciled
these contracts and promoted the model on 9 November 2026. This is not a
source-refinement claim. Old proof evidence through model commit `daf111d` is
preserved. The linked audit records the migration gates, and the plan records
the remaining open items.

### M3 handler setup and outer scopes (network `2f1c154`)

| Source operation | Owner | Model | Status |
| --- | --- | --- | --- |
| `newMux`: `newWithEgress` (`registerBearer` draws a bucket bearer id; private TVars) | Handler thread before the promise write | `configureMux` (M2); failure inside it is the existing `muxAllocation` site | Implemented. A bearer id is a counter value with no registry row, so no finalizer is owed. |
| `egressRuleOf addr dataFlow remoteHot` | Handler thread | `egressSetup` (stage `setupPending`→`ruleObtained`); unwind site `egressRule`, sync or async | Implemented. The rule source is an `EgressPolicyRule` parameter, so it may block; the diffusion instance (`mkEgressRule`) only allocates private TVars. |
| `atomically (setEgressRankSource; setEgressChargeSink; rule now)` | Handler thread | `egressSetup` (`ruleObtained`→`rankInstalled`); site `rankInstall`, sync or async, with the installation rolled back on failure | Implemented. The stored rank and sink values are not modelled; M4 scheduling consumes them. |
| `traceWith tracer_ (TraceEgressRank rank)` | Handler thread | `egressSetup` (`rankInstalled`→`rankTraced`); site `rankTrace`, sync or async | Implemented. |
| `withCounters c mux` | Pure field update | No transition; counter cells register before pool entry (M2 `registerCounters`) | Pure, so there is no exceptional exit. |
| `writePromise` | Handler thread | `publishSuccess` | A scheduled mux requires `rankTraced`. A plain mux skips setup and publishes as before. |
| `countersLoop` raced against the whole remote/local diffusion (`Diffusion.hs` `runM`) | `runM` main thread via `Async.race` | Not a modelled actor. Its failure, or its tracer's failure, cancels the remote thread, which enters the existing `AsyncScope.beginUnwind`. | Excluded scope. It sits outside `AsyncScope` and outside any all-worker claim. |
| `withPoolRelays` (outermost `withAsync` around the whole remote callback, in every `waitAny` list when egress is scheduled) | Remote diffusion thread | `Rules/PoolRelays`: one `m Void` thread, present only with pool allowances, and its owner's `Outer` layer around `ServerPeers` (`ServerPeersRelays`). Cancellation and the owner's return wait for `serverReturned`; inner steps stop once cancellation starts. Its failure, through `waitAny`, remains one abstract cause of `beginUnwind`. | Implemented. `Properties/PoolRelays` certifies that the outer return implies the inner return and, on a scheduled node, the relays join; plain and scheduled presence is fixed. Socket closing between server return and relays cancellation is not modelled. |
| Pool relays DNS semaphore and `poolRelaysThread` body | Pool relays thread | Not modelled | Excluded, together with its owner. |

Controls: `Negative/PoolRelays` checks the normal relays close, refusal of cancellation before the inner return and of the owner's return before the join, no normal body exit, a plain node with no thread, and an initialized scheduled close lifted from the accepted server-return run. It also checks that the relays thread can fail and publish its result before the callback returns. With the inner-return flag supplied separately, a later cancel request preserves that result and leaves no cancellation to deliver. A composed test would be needed to show that `waitAny` observes that failure and starts unwinding the callback. `Negative/MuxConfiguredHandler` checks that publication is refused before each setup step returns, that a plain mux has no setup, and that each setup step runs once. `Negative/MuxEgressSetupUnwind` checks per-site enablement and out-of-order refusal, failure capture with no promise write, a failed owner's refusal to continue, and an initialized trace-failure path.

### M4a lane waits and shared buckets (network `2f1c154`)

| Source operation | Owner | Model | Status |
| --- | --- | --- | --- |
| `mkLanes`: Unscheduled, Credit (Direct), Reserved (Slice), Scheduled_ (ranked) | Mux startup | `modeOf layout lane` | Implemented. A plain mux keeps writing directly with no waits. |
| `gate` (`awaitWritable`, SDU timeout) | Lane muxer | `advance openGate` (`ready`→`gated`); a timeout is `writeFailed` from `ready` | Implemented. The gate-timeout counter is not modelled. |
| `awaitGrantWith` fast path (one STM: queue empty and tokens there) | Lane muxer, budget or slice bucket | `advance grantFast`; the bucket's queue must be empty; charged in the same step | Implemented. Token availability is an abstract choice. |
| Masked enqueue (ticket, rank, floor entry) | Lane muxer | `advance queueRequest`; adds `waiting (mux, batch)` | Implemented. Rank, ticket order and floor are abstract. |
| `waitQueued`: masked `registerDelayCancellable tierRefresh` | Lane muxer | `advance armTimer`; adds `armed (mux, batch)` | Implemented. `refreshExpired` removes the spent timer while retaining its queued request; `rearmRefresh` installs the next timer. [PrimitiveGrantRefresh](../../Negative/PrimitiveGrantRefresh.agda) covers repeated cycles and grant/cancel controls. Timer winner/rank/token observations remain abstract. |
| Grant transaction (`takeOrBorrow`/floor; delete key; `queueChanged`; `wakeHead`; charge or ChargeSink) | Lane muxer at the head, or picked by the floor | `advance grantQueued`; removes the request and appends one charge (`rankedGrant` or `sliceGrant`) | Implemented. Which request is granted is abstract; there is no fairness or progress claim. |
| `finally` cancels the refresh timer | Lane muxer | `advance disarmTimer` | Implemented. |
| `cancel` (`onException`): leave the queue if still a member; `wakeHead`; `floorLeave` | Lane muxer | `writeFailed` removes the request and timer; a charge already made stays | Implemented. Waking other waiters is not modelled. |
| Locked `writeMany` (`bracket_ takeTMVar/putTMVar`, one lock per scheduled mux) | Lane muxer | `advance takeLock` (lock free) then `returnWrite`; `writeFailed` while writing puts the lock back | Implemented. |
| Masked post-write STM: release, Direct `takeOnCredit`, `isEmptyTBQueue` | Lane muxer | `writeAccount` after `returnWrite`, with `directCredit` for Direct; nothing can fail in between | Implemented. |
| Egress interval delay, `bsServed`/burst statistics, detector, rotation | Lane muxer, bucket | Not modelled | Excluded policy observations. |

Controls: `Negative/MuxEgress` checks wait-stage ordering, that Direct has no grant, that the lock is shared and is released when a blocked write is cancelled, that nothing can fail after the write returns, and that a plain mux writes directly. `Negative/MuxEgressScheduling` checks the queue, timer, grant and charge lifecycle, that a request cannot be granted twice, that a fast grant waits behind a queued request on the same bucket only, cancellation while queued or armed (no charge), and cancellation after the grant (the charge is kept). `Negative/MuxConfiguredTraffic` runs the initialized Direct write through gate, lock and return, with its credit charge.

### M4b governor observations for egress tenure (network `2f1c154`)

| Source operation | Owner | Model | Status |
| --- | --- | --- | --- |
| `activeSince` inserted in `jobPromoteWarmPeer` | Governor | `complete` activate `succeeded` (still established): `put p now` | Implemented. |
| `activeSince` restricted in `jobDemoteActivePeer` success and failure, and in `Monitor.connections` | Governor | `complete` deactivate (non-timeout) and `applyMonitor`: `delete p`. Under the invariant this equals the source's `restrictKeys`. | Implemented. A timed-out demotion keeps the peer and its tenure. |
| `assert (Map.keysSet activeSince == activePeersSet)` | Governor | `Properties/ActiveTenure`: `Tenure` (membership agrees and keys are unique) for every governor-state transition, and `Coordinator.tenure-runs` for the private state, the published state and a parked decision along every coordinator run | Proved. |
| `toPublicState`: `hotUpstreamSince = activeSince` | Governor, at its public-state write | `publishPublicState` copies the private state, so tenure is published with the active set it belongs to | Implemented. The model publishes the whole state, which over-approximates the source's three public fields. |
| `toPublicState`: `localRootAddrs` | Governor | The selected profile has no local roots, so this set is empty | Outside the profile. |
| `standingOf` (rank rule: `localRootsVar`, `hotUpstreamSince`, tenure threshold, `remoteHot`) read in the enqueue, grant and refresh transactions | Lane muxer, inside bucket STM | Not observed: grant order and rank are abstract (M4a), so no model state depends on these reads | Explicit gap. A rank model must read the published state and the local-roots TVar at those transactions, never the governor's private state. |
| `jobPeerShare` failure backoff only for peers still established | Governor | No peer sharing in the selected profile | Outside the profile (an upstream race fix). |
| `localRootPeersProvider` applying its configuration before DNS and carrying DNS results across restarts | Local-roots thread | No local roots in the profile | Outside the profile. |

Controls: `Negative/OutboundGovernor` checks that tenure is recorded on promotion, dropped by successful, failed and monitor demotions, kept by a timed-out demotion and restarted by a re-promotion, and that `Tenure` holds along the actual promotion.

## SI4 source-coverage audit (10 November 2026)

Scope: the Server, inbound-governor, CM outer-scope and remote-diffusion scope
code at network `2f1c154`, read from the pinned objects of the 6 November
baseline audit (`Server.hs`, `InboundGovernor.hs`, `ConnectionManager/Core.hs`,
`Diffusion.hs`). Each source outcome is classified as **implemented**,
**contract** (an explicit observed-operation or profile premise), **excluded**
(a justified profile exclusion) or **missing**. Handler-internal outcomes keep
the classification of the increment records in [Supervision](../lifecycle/Supervision.md).
This is a documentation audit; no model, proof or replay changed.

The table below records the audit's original coverage. Increments 68–70 model
external interruption, IG-first and accept-first exit for one listener. The
production action-exception path uses the earlier action-exit chain under the
trace/exception abstraction explained below. Increments 71–72 derive the
finished-relays certificate and CM snapshot wait. Raw worker ownership and
historical handler coverage remain separate. [Current shutdown status](../lifecycle/Supervision.md#current-status-at-increment-100).

### Audit finding: the modelled Server exit has no production instance

This heading records the initial reading of `returnAction`. The resolution
below maps it to body exit and the end of the unwind on the production
action-exception route.

Both production callers pass `Server.with` a callback that cannot return
normally. The node-to-node callback ends in `Async.waitAny` over `m Void`
threads (ledger and local-root providers, governor, churn, inbound governor and
optional pool relays; `Diffusion.hs` 930–950). The node-to-client callback is
`Async.wait inboundGovernorThread` (`Diffusion.hs` 466). A `Void` thread
completes only by an exception, which `waitAny` and `wait` rethrow. So the
action thread always exits with an exception, unless the thread running
`Server.with` is cancelled first.

The model's only Server scope exit is the chain of
[ServerAdmission](../../ServerAdmission.agda) (`returnAction` … `serverReturned`),
documented as the normal action return. The pool-relays owner return
(`ServerPeersRelays`) and the selected CM-wait and Server-return routes are
built on it. The peer side is modelled on its exceptional path
(`AsyncScope.beginUnwind`), and the composed runtime enables `returnAction`
only after the peer side has closed (`ServerPeers.peerClosed`).

Below the race, a normal return and an action-thread exception unwind in the
same order:

1. `race` cancels the accept loops, and the listener `finally` closes the socket.
2. `TrServerStopped` is traced.
3. `withAsync` cancels and waits for the (finished) action thread.
4. The IG `withAsync` cancels the IG thread.
5. `withConnectionManager`'s `finally` runs.

The exception path adds a `TrServerError` trace for synchronous exceptions and
ends by rethrowing instead of returning.

**Resolution (increment 1, documentation only).** Neither difference is model
state: the action's return value is not modelled, and traces are observed
successful operations. The existing chain is therefore read as follows.

- `returnAction` is the action thread's body exit. In the composed runtime it
  is the exit by the exception that `waitAny` rethrows after the peer side has
  unwound. That is the only production exit, and `peerClosed` gates it in the
  same order as the source: churn, governor, providers, then PSA.
- `publishActionResult` publishes that outcome; `selectActionWinner` is the
  `waitEither`/`race` decision, which cancels the accept loops either way.
- `traceStopped` covers `TrServerStopped` together with the `TrServerError` that
  follows it, under the existing trace contract.
- `serverReturned` is the end of `Server.with`'s unwind. In production,
  `Server.with` then rethrows the action's exception, and the pool-relays
  `withAsync` and the diffusion scopes unwind as that exception propagates.
  The model does not represent the rethrow, so `ServerPeersRelays` reads
  `serverReturned` as the end of the callback's unwind.

No transition or theorem changes; the module comments that say "normal return"
describe the same transitions. Increments 2–4 remain: there, the action thread
is still running when the Server unwinds, which the chain cannot express.

### `Server.with` and the accept loop (`Server.hs` 147–254)

| Source outcome | Status | Model / reason |
| --- | --- | --- |
| Action thread returns `x` | Implemented | `ServerAdmission` scope chain; not used by the production callers |
| Action thread raises (sync or async), via `waitEither` | Implemented (increment 1, reinterpretation) | The same chain; `TrServerError` is merged into the `traceStopped` contract and the final rethrow is not model state |
| IG thread raises first (it is `Void`), via `waitEither` | Implemented (increment 69) | The IG phase is separate from the Server stage. `failIGBody` or `ServerIGExit.fail` enters the catch while the Server serves; `igWins` closes the accept loops once the IG result is available; the later `joinIG` reads the finished thread's result |
| An accept loop raises first (`raceAll` / `waitAny`) | Implemented for one listener (increment 70) | `acceptFails` (to `acceptFailed`) until the race's cancellation reaches the loop; its `finally` closes the listener, then the existing chain runs while the action thread is still live. Cancelling other loops is excluded with several listeners |
| External cancellation of the thread running `Server.with` | Implemented (increment 68) | `interruptServer`: the race wait is interrupted, the accept chain runs while the peer side stays live, and the action thread is joined only after the peer side closes. Diffusion races the remote thread with the counters loop and the local thread (`Diffusion.hs` 281–296) |
| `AcceptFailure` with `ECONNABORTED`: delay and retry | Excluded (no state change) | Not modelled; a delay with no allocation |
| `runConnectionRateLimits` delays | Excluded | Recorded as absent in the README; timing only |
| `getLocalAddr`/trace failure after `accept` | Implemented (increment 70) | The same `acceptFails` step: the accepted socket is closed before any handoff and never enters the model's socket table |
| Raw admission worker (bare `async`) | Implemented for selected phases | `ServerAdmission` leaves workers outside scope joins. The [Server replay](../../SourceReplay/README.md#actual-server-admission-worker-lifetime-replay) observes escape. The [initialized model witness](../../Negative/ServerLateAdmission.agda) includes a fork after CM shutdown. The [pristine source replays](../../SourceReplay/README.md#late-admission-after-the-cm-shutdown-10-november-2026) observe the delayed worker and late API include separately. |
| Raw admission worker errors before handoff | Covered for selected one-listener branches | `acceptFails` covers fatal accept and observed getLocalAddr/tracer failure. Increment 80 adds failed `async` allocation, close/rethrow and no fabricated child. [Branch matrix](BranchMatrix.md), [fork-failure control](../../Negative/PrimitiveAdmissionFork.agda). |
| Several listeners | Excluded (one listener) | The `withAsyncAll` cancellation order of several loops is not modelled |
| `TrServerStopped` / `TrServerError` tracer failure | Contract | Traces are observed successful operations |

### `InboundGovernor.with` (`InboundGovernor.hs` 145–236)

| Source outcome | Status | Model / reason |
| --- | --- | --- |
| IG thread cancelled by its `withAsync` | Implemented | `ServerAdmission` IG stages and [ServerIGExit](../../ServerIGExit.agda): pending CM call interruption, deactivate, drain, nonempty remote-state trace |
| IG thread fails on its own (sync or async exception) | Implemented (increment 69) | Same `catch` body, entered by `ServerIGExit.fail` at the cancellation receipt sites |
| `withConnectionManager` around the IG scope | Implemented | CM outer `finally` below |

### CM outer `finally` (`Core.hs` 523–550)

| Source outcome | Status | Model / reason |
| --- | --- | --- |
| Snapshot under `uninterruptibleMask_`, blocking on the map lock | Implemented | `CMShutdown.captureSnapshot` requires a full map cell |
| `throwTo` per handler thread, then wait for all snapshot results | Implemented | `CMShutdown` read/request/acknowledge/finish; delivery receipts by the handler layers (increments 63–67) |
| Handlers forked after the snapshot | Contract | The source does not join them. The model keeps them independent and asserts no global freeze. Reachable by a late admission worker (increment 73) |
| Exceptional entry (the callback raised) | Implemented (increment 1) | The body is the same; only the entry differs |

### Remote diffusion scopes (`Diffusion.hs` 860–950)

| Source outcome | Status | Model / reason |
| --- | --- | --- |
| A provider, governor or churn thread fails; `waitAny` rethrows; `withAsync` cancels churn, then the governor; provider and PSA scopes unwind | Implemented as an abstract cause | `AsyncScope.beginUnwind` and the PSA/governor pool close, then the action thread's exceptional exit (`returnAction`, increment 1) |
| `inboundGovernorThread` in the same `waitAny` list | Implemented as an abstract cause (increment 69) | The action thread's `waitAny` observation is one cause of `AsyncScope.beginUnwind`, independent of the Server's `igWins` |
| `withPoolRelays` around the whole callback | Implemented | `ServerPeersRelays` waits for `serverReturned`, read as the end of the callback's unwind |
| Initiator-only mode (no Server) | Excluded | Not in the CM/IG/OG/Server composition |
| Local (node-to-client) server | Excluded | A separate CM/IG instance with the same exit shape |

### Proposed increments, ranked

1. **Exceptional Server exit.** Done as a reinterpretation of the existing
   chain (see the resolution above). The user chose this over adding an outcome
   tag to the model state.
2. **IG-thread failure as race winner.** Done in increment 69. The user chose
   a faithful model over an exclusion: the IG thread's phase is now separate
   from the Server stage.
3. **Accept-loop failure as race winner**, including the `getLocalAddr`
   failure after a successful accept. Done in increment 70.
4. **External cancellation** of the remote thread (counters-loop or local
   thread failure, or node shutdown). Done in increment 68, ahead of 2 and 3,
   because it is the ordinary node-shutdown path.
5. **SI5:** derive `completeShutdown` from the exceptional exit and the existing
   CM/handler certificates, for the justified one-listener profile. Admission
   quiescence stays separate: raw admission workers outlive the scope in every
   branch. SI5a is done in increment 71 (Server return, peer closure with
   component certificates, relays join), and SI5b in increment 72 (the closed,
   drained CM coordinator with its physical final wait).


## Current implementation coverage

The entries here describe the original slice progression. Use the
[gate audit](GateAudit.md) for the accepted branch-wide coverage and the
[disparity review](../../reviews/connection-management-architecture-review-2026-11.md#11-model-source-and-proof-disparities)
for limits on transferring those results to the pinned implementation.

**Reading this section:** the paragraphs and rule-family status cells accumulate
historical implementation checkpoints; they are not a unified inventory at
today's HEAD. For current initialized Server/supervision coverage, use
[Supervision's maintained overview](../lifecycle/Supervision.md#current-composed-lifecycle-certificates)
through model commit `daf111d`, with [remaining obligations](../lifecycle/Supervision.md#open-questions-and-reconciled-status).
The operation mappings retain the fixed upstream revisions above.

### Initial admission and handshake slices

The [CM primitives](../../Rules/CM.agda) implement map take/put/restore, captured-entry
writes and the entry-selection transaction. The [server prefix](../../Rules/Server.agda)
executes admission after handoff through map publication and the subsequent counter
read, ending at handshake wait. It includes normal hard-limit rejection and
forbidden/fork-failure restoration and socket closure. The inbound-count projection
also follows `Core.hs:174–215`, which is needed by `Core.hs:557–562`.

[Map-lock properties](../../Properties/MapLocks.agda), [prefix witnesses](../../Scenarios/Admission.agda)
and [a negative control](../../Negative/HeapRollback.agda) typecheck. They establish
primitive guarantees and model-prefix behavior, not source refinement or complete
coverage of these rule families. At this initial checkpoint, accepted-socket
handoff was the fixture boundary;
`SERVER.ACCEPT/HANDOFF`, child body execution and general exception/supervision behavior
were not implemented. The later [ServerAdmission](../../ServerAdmission.agda) runtime
models `acceptedFork` and selected raw-worker phases, while complete accept-loop
and general exception coverage remain separate obligations. See
[reconciled scope](../lifecycle/Supervision.md#open-questions-and-reconciled-status).

[Handshake rules](../../Rules/Handshake.agda) now transcribe the inbound result consumer
in `Core.hs:897–1101`: separate read, success update or error/query cleanup, counter
read, IG enqueue and return. `Types.hs:266–322` supplies non-consuming promise reads
and duplicate-write exceptions. `InformationChannel.hs:35–54` supplies the queue
bound of 100. `ConnectionHandler.hs:186–200` supplies the two error classes;
`401–460` locates the abstract publication boundary. In this original slice,
actual negotiation, handle/mux allocation and delayed query shutdown were
unimplemented; handler cleanup was modeled separately from an abstract exit
boundary (see §4.2). Later selected startup/publication paths are recorded in
[Supervision](../lifecycle/Supervision.md); this paragraph does not describe their coverage.

[Handshake witnesses](../../Scenarios/Handshake.agda), [local reference lemmas](../../Properties/Entries.agda),
[success preservation](../../Properties/Handshake.agda) and the [stale-result negative
control](../../Negative/StaleHandshake.agda) check this slice. They do not establish
source reachability for injected replacement/self-connection fixtures, whole-state
validity, exception unwinding, or IG registration. Enqueueing a notification is not
registering or running a responder.

The [combined dispatcher](../../Machine.agda) delegates to these rule families with a
fixed responder mode and explicit duplicate-publication faults. The [CSP
interpretation](../../CSP/README.md) renders that dispatcher directly, proves raw
step/finite-trace correspondence, and reuses the dependency's hiding laws. This
adds a semantics for the existing rules, not new source coverage. Scope diagnostics
identify selected unimplemented continuations without inventing progress events.

[Information-channel rules](../../Rules/InformationChannel.agda) now implement the
capacity-100 FIFO operations in [InformationChannel.hs][info]. Handshake enqueue
uses the shared write operation. An all-or-retry burst helper represents several
writes in one STM transaction. The implemented responder tracer commits its
counter changes with those queue writes.
[IG batch selection](../../Rules/IGBatch.agda) implements the ordered selection/flush
kernel in [the batch source][ig-batch], checked by
[batch scenarios](../../Scenarios/IGBatch.agda). It takes readiness candidates as inputs;
the integrated [IG runtime](../lifecycle/IGRegistration.md) derives its candidates from stored
freshness, timers and ordered keys. The queue now carries the full source event
union. Registration invokes a state-derived mux startup fold, preserving earlier
successful starts when a later invocation fails. Mux callbacks, job completion,
result publication and monitor consumption are separate transitions. Tracer
queue bursts and counters commit together. The [runtime endpoint](../../CSP/IGRuntime.agda)
checks repeated batches, startup outcomes, blocking callbacks and captured mux
identities. `InboundGovernor/State.hs:189–192` uses signed Int tracer counters;
the model preserves negative values with integers, abstracting machine-word
overflow. [Inbound release](../lifecycle/InboundRelease.md) now implements the CommitRemote
call under enabled assertions, with explicit cancellation delivery.
[Promotion/demotion](../lifecycle/RemoteState.md) execute their branches and IG continuations.
[Pruning](../lifecycle/Pruning.md) implements diffusion-policy ordering, atomic victim writes
and captured cancellation delivery. Random scores are explicit generation-tagged
inputs, not a concrete StdGen implementation. Full handler/supervision execution
remains partial. [Tracked async cancellation](../handlers/HandlerLifecycle.md) now links
delivery, pool-close completion, Dead tracing and finalizer entry. [Normal and
selected synchronous exits](../handlers/HandlerOutcomes.md) now include both rethrow-policy
branches; concrete policy evaluation remains an input. ConnectionId ordering is remote-before-
local in both IG and pruning.

The [source replay results](../../SourceReplay/README.md) record the integrated
governor retry path and over-limit release against the exact pin. The latter
confirms that release writes only pruning victims, leaving a surviving self
in OutboundDup Ticking; the model now preserves this behavior.

## 1. Rule record and naming

Every implemented rule receives a stable identifier, for example
`CM.MAP.TAKE`, plus a branch discriminator where needed. Record:

```text
id; source SHA/path/range; enclosing function; worker/caller;
entry continuation; captured inputs; guard;
read set; write set; resource/lock effects;
atomicity; successor continuation/result;
retry conditions; synchronous exceptions; async delivery/masking;
diagnostic label; external observation (if any);
abstraction justification; scenario coverage; validation witness/property.
```

Events in the ledger name actual state changes or diagnostic labels, not new
channels inserted into the Haskell design. Calls execute in their caller's frame.
Do not omit a real queue-writing tracer as “logging.” Pure diagnostic tracing can
be abstracted only with its assumptions recorded.

## 2. Shared primitives and helper audit

| ID | Source | Worker / boundary | Required behavior | Status |
|---|---|---|---|---|
| `CM.MAP.TAKE/BODY/PUT/RESTORE` | [Core helpers][cm-helpers] | Caller of IO `modifyTMVar` | Map taken in STM, IO body, put or saved-map restoration; current heap survives restoration | Expanded §4 |
| `CM.MAP.STM` | [Core helpers][cm-helpers] | Caller of STM helpers | Take/body/put in one commit; retry rolls back all tentative writes | Expanded §4 |
| `SYNC.FIRST` | [Synchronisation][sync] | STM caller | `FirstToFinish` uses alternative semantics; preserve ordering of operands | Family: specialize each call site |
| `SYNC.ALL` | [PeerStateActions results][results] | Action/monitor caller | Preserve result/error aggregation and empty-bundle behavior; not an arbitrary “all done” flag | Family |
| `JOB.FORK/REGISTER` | [JobPool fork][job-fork] | Parent and newly runnable child | Parent masked, child can execute before registry insertion | Expanded §5 |
| `JOB.COMPLETE/DEREGISTER` | [JobPool fork][job-fork] | Job child | Queue result only for `WithQueue`; deregister waits for registration; async exceptions excluded from ordinary error handler | Expanded §5 |
| `JOB.WAIT/CANCEL` | [JobPool][job-pool] | OG or scope owner | `waitForJob` reads unbounded TQueue; pool close cancels jobs with source masking/join behavior | Family |
| `IG.QUEUE` | [InformationChannel][info] | Producers and IG | Capacity 100 TBQueue; FIFO write and whole-queue flush in caller STM | Full event union and queue/tracer integration implemented in selected runtime profile (§6) |
| `MUX.STOP/STOPPED` | [Mux API][mux-api] | Calling action/IG thread | Stop writes `CmdShutdown` to an unbounded command TQueue; stopped reads mux status and may retry | Implemented commands/status wait; cancellation/egress completion is a boundary |
| `EXN.DELIVER` | Call sites plus pinned concurrency dependencies | Sender/target/scope owner | Distinguish request, blocking `throwTo`, permitted delivery, unwinding and termination | Tracked monitoring-phase cancellation and completed-target acknowledgment implemented; other masking windows pending; [contracts](../handlers/HandlerLifecycle.md) |
| `TIMER/PROMISE` | [Handler][handler], [OG loop][og], [Actions][actions] | Owner and observer | Capture fresh token/promise, readiness, read, cancellation; preserve timeout winner ordering | Family; dependency audit required |

The mux also has its own execution/job machinery and an egress queue. Do not
identify any of those with the IG information queue or OG job-completion queue.
The first model abstracts detailed egress scheduling through an explicit contract;
it must not add a bounded queue to a source-unbounded channel.

## 3. Component coverage index

### Server and runtime wiring

| ID | Source | State/effect and continuation boundary | Status |
|---|---|---|---|
| `WIRE.START/SUPERVISE` | [Diffusion][diffusion], [CM/peer-action wiring][diffusion-cm], [Server.with][server] | Initiator/responder wiring; IG public state to OG when enabled; server action/IG/accept-loop failure propagation | Family |
| `SERVER.RATE.READ` | [RateLimiting][rate] | Atomic count read, then decide no delay/soft delay/hard wait | Expanded: read separate from admission |
| `SERVER.RATE.WAIT` | [RateLimiting][rate] | Hard wait for count below limit, then any remaining minimum delay; soft delay is separate | Family |
| `SERVER.ACCEPT` | [acceptLoop][accept] | Interruptible accept; socket held after success; aborted-accept delay versus fatal failure | Family |
| `SERVER.HANDOFF` | [acceptLoop][accept] | Masked interval, local-address lookup, async admission; close on relevant failures; parent resumes next accept | Expanded §4 |

### CM and handler operations

| ID | Source | State/effect and continuation boundary | Status |
|---|---|---|---|
| `CM.INCLUDE` | [Inbound admission][include] | Lock map, check hard limit, select/overwrite/create entry, fork handler, restore map, await handshake | Expanded §4 |
| `CM.INCLUDE.RESULT` | [Inbound admission][include] | Read captured entry, branch on current state and handshake result, negotiated update, notification transaction, return | Inbound consumer implemented; handler execution pending |
| `CM.ACQUIRE.SELECT` | [Outbound acquisition][acquire] | Remote-address lookup and PRNG state; return existing connection/error/wait/reservation branch | Implemented: reservation-first remote selection, explicit eligible-member input and shared draw counter (also advanced by pruning); concrete PRNG abstract |
| `CM.ACQUIRE.CONNECT` | [Outbound acquisition][acquire] | Reserve unknown local address, socket/connect, update local key, fork handler and await negotiation | Implemented: phased socket IO, address collision, fork, promise consumption, atomic success enqueue and error/query paths |
| `CM.ACQUIRE.REUSE` | [Outbound acquisition][acquire] | Duplex reuse, current entry/handle captures and CM transition; reject unsupported unidirectional reuse | Implemented: exhaustive CM-state case table and captured inbound wait |
| `CM.RELEASE.IN` | [Inbound release][release-in] | Lookup key, atomic state/result decision, trace/count read, possible cancellation, assertion evaluation, return | Implemented with enabled assertions and explicit delivery; see [contracts](../lifecycle/InboundRelease.md) |
| `CM.RELEASE.OUT` | [Outbound release][release-out] | Per-constructor release decisions, pruning, idle/termination waits and later cancellation | Implemented: exhaustive case table, timer winner/write separation, scored pruning and cancellation; see [Outbound](../lifecycle/Outbound.md) |
| `CM.REMOTE.WARM` | [Remote promotion][remote-warm] | Promotion transitions and relevant pruning/cancellation | Implemented, including pruning with explicit random-score inputs; [contracts](../lifecycle/RemoteState.md) |
| `CM.REMOTE.COLD` | [Remote demotion][remote-cold] | Demotion by exact key/entry, state-dependent results | Implemented with enabled assertions, later counter read and separate IG timer/publication |
| `CM.PRUNE` | [Pruning helper][prune] and operation call sites | Candidate selection, committed state changes, subsequent cancellation | Promotion and outbound-release call sites implemented with scored inputs and ordered delivery |
| `HANDLER.PUBLISH/RUN` | [ConnectionHandler][handler] | Negotiate, allocate control bundle/mux handle, publish promise, then enter mux execution | Tracked async, normal and selected synchronous exits implemented with pool/buffer/policy/delivery inputs; [contracts](../handlers/HandlerOutcomes.md) |
| `HANDLER.CLEANUP` | [forkConnectionHandler cleanup][cleanup] | Identity-sensitive map cleanup, entry updates, socket/timeout/cancellation obligations | Expanded §4.2; cleanup slice implemented with exit/timeout/close boundaries |

### IG

| ID | Source | State/effect and continuation boundary | Status |
|---|---|---|---|
| `IG.BATCH` | [Setup and batch selection][ig-batch] | Read time, arm inactivity timer, choose STM alternative, prefix generated event if applicable, flush queue | Repeated batches with derived readiness implemented; untimed expiry and abstract ordered addresses (§6) |
| `IG.NEW` | [Event handling][ig-events] | Read published state; keep existing entry or prepare/start responders and register new entry | State-derived startup success/failure and duplicate paths implemented; handler allocation remains a boundary |
| `IG.FINISHED` | [MuxFinished handler][ig-finished] | Capture currently registered mux by key; wait on captured mux; prepare unregister decision | Implemented; source mapping §6 |
| `IG.PROTOCOL.END` | [Event handling][ig-events] | Current registration, outcome, and restart behavior | Implemented for modeled responder profiles |
| `IG.REMOTE` | [Event handling][ig-events] | WaitIdle, promote/demote, maturity and idle-state transitions | Hot/warm, maturity and caller-run CM calls including scored pruning implemented |
| `IG.COMMIT` | [CommitRemote/publication][ig-commit] | Caller-run CM release; CommitTr/KeepTr/unsupported handling against captured state | Expanded §7 |
| `IG.PUBLISH` | [CommitRemote/publication][ig-commit] | Commit prepared decision under masking, then traces/continuation | Expanded boundary; specialize each decision |
| `IG.TRACER` | [Mux tracer][ig-tracer] | Sample active flag; producer STM reads counters/IG state; conditional retries and atomic message bursts | Atomic tracer bursts/counters and sampled-active callbacks implemented (§6) |
| `IG.EXIT` | [Setup and exception handler][ig-batch] | Set inactive, final queue flush, trace and rethrow; already captured active reads remain possible | Deactivation/flush implemented; entry is an exception boundary, rethrow pending |

### OG, peer actions and protocol lifecycle

| ID | Source | State/effect and continuation boundary | Status |
|---|---|---|---|
| `OG.DECIDE` | [Governor loop][og] | Inputs/time, ordered guarded alternatives, timed decision, private state and published view | Implemented for ordinary fixed-known-peer profile: ordered guards, clock/wakeup and timed application |
| `OG.LAUNCH` | [Governor loop][og] | Publish view/traces then fork selected jobs individually; parent continuation retained | Implemented: publication/tracing, individual fork and later pool registration |
| `OG.COMPLETE` | [Monitor.jobs][og-monitor] | Read completion in guarded STM; apply captured completion function to current OG state/time | Implemented: FIFO and current-state interpretation; successful hot-demotion assertion retained |
| `OG.ESTABLISH/CLOSE` | [EstablishedPeers][established] | Target/eligibility guards, in-progress changes, establish/close jobs, exception completions | Implemented for ordinary peers, including failure/backoff and Cold-wait timeout |
| `OG.ACTIVATE/DEMOTE` | [ActivePeers][active] | Guards, captured peer handle, hot promotion/demotion jobs and completion bookkeeping | Implemented for ordinary peers, including late/aborted completions and timeout membership |
| `ACTION.ESTABLISH` | [PeerStateActions][actions] | Acquire; initialize controls/results; start selected groups; publish Warm; fork monitor | Implemented with real CM acquire, sequential startup/result publication and monitor fork; IO/policy boundaries explicit |
| `ACTION.ACTIVATE` | [PeerStateActions][actions] | State-dependent controls/start operations and status publication | Implemented: status/controls, sequential starts and later promotion-time write |
| `ACTION.DEACTIVATE` | [Deactivation and close][actions-close] | Guarded control transaction, all-hot-results wait, status-sensitive result branch or stop/cooling/error | Implemented: all-hot-result wait, status-sensitive branch, timeout stop and cooling |
| `ACTION.CLOSE` | [Deactivation and close][actions-close] | All-temperature termination, result wait and CM release/error/timeout paths | Implemented: controls, all-results, real CM release and timeout/error continuations |
| `PEER.MONITOR` | [Peer monitoring][actions-monitor] | First-result alternatives, concurrent demotion/close, source Cold condition | Implemented: ordered first-result reads, background close/demotion and CM Cold condition |
| `OG.DEMOTE.ERROR` | [Demotion job][demote-job] | Separate timed wait for Cold; timeout-dependent completion membership changes | Implemented: separate Cold wait and timeout-dependent completion |
| `PROTOCOL.CONTRACT` | [Consensus bundle][bundle], [Notify][notify], [Fetch][fetch], [BlockFetch registry][registry], [cleanup][registry-cleanup], [sync bracket][registry-sync] | Control reads, pending work, blocking, run results and bracket cleanup | Reviewed lifecycle contracts in [ProtocolContracts](ProtocolContracts.md). Increments 92 and 94 supply initialized contract-coupled outbound and inbound witnesses. Increment 96 supplies source-configured examples. Actual driver, payload, DB and application observations remain contracted. |

## 4. Expanded admission and map-lock boundaries

### `SERVER.HANDOFF`

Caller: accept loop after a successful `runAccept`. Captured values: accepted
socket, remote address and next accept action. The source masking scope protects
handoff; it does not make the entire sequence one transaction. Obtain the local
address, construct the key and fork an admission worker. The child runs the CM
include operation with the captured hard limit. Disconnected and exception paths
close the socket. The parent continues accepting independently.

The initial socket-ownership obligation begins at acceptance, before map insertion.
Fork is an observable machine step but not a rendezvous requiring IG or OG to be
ready. Source synchronous exceptions and interruptible operations still need their
correct handlers; “masked” does not imply “cannot throw.” [acceptLoop][accept]

### `CM.INCLUDE`: branch table under map ownership

Caller: admission worker. First take the map TMVar using IO `modifyTMVar`.
Read the incoming count over the held map's entry references in its source STM
transaction. If adding one would exceed the hard limit, retain the map and return
the disconnected result after putting it back.

Otherwise select the exact-key entry and execute the source entry transaction:

| Existing entry state | Effect |
|---|---|
| Absent | Allocate a fresh mutable entry containing unnegotiated inbound state |
| Reserved outbound | Write unnegotiated inbound state into the existing entry |
| Unnegotiated | Write unnegotiated inbound state into the existing entry |
| Any established outbound/inbound/duplex state, including outbound idle | Throw the source forbidden-operation exception |
| Terminating or terminated | Allocate a fresh mutable entry |

Fork the connection handler at its source point, retaining the selected entry and
handshake promise. Return an updated map to the helper, which publishes it in a
separate transaction. Only then does the caller proceed to the handshake promise
wait. The child may run before the map is put back. [Admission][include]

**Read set:** map binding captured under ownership, entry TVars for counting and
selection, identity supply. **Write set:** selected entry or fresh entry/supply,
promise allocation, child worker state, then map publication. These are several
steps, not one combined write set committed atomically.

**Exception restoration:** put back the saved map binding structure; retain
earlier committed entry changes and IO effects. `ServerAdmission.workerException`
captures the restored-body fault; `workerRestore` invokes the separate masked
`Rules.Server.restoreBody` transaction. The outer raw-worker socket close/result
then follows; an already forked child is retained, without a fabricated join.
[PrimitiveIncludeRestoration](../../Negative/PrimitiveIncludeRestoration.agda) covers
these steps and premature/foreign-lease controls. Whole-state rollback is incorrect.

The comment above the overwrite code mentions replacement, but the executable
reserved/unnegotiated branches write the existing TVar and return that same entry.
Transcribe executable branches, not an isolated comment. [Admission][include]

### 4.1 Implemented inbound handshake consumer

| Model operation | Pinned source | Atomicity and result |
| --- | --- | --- |
| `publishBoundary` | `ConnectionHandler.hs:422–455`, `Types.hs:297–317` | Abstract entry at handler `writePromise`; ordinary publication or explicit duplicate-write exception. No negotiation/allocation rule implied. |
| `readResult` | `Core.hs:897` | One non-consuming STM read; retains the result and captured entry across subsequent scheduling. |
| `commitResult` / `decideSuccess` | `Core.hs:909–965` | One entry-only STM; every constructor has an outcome, including impossible-state exception. No global-map wait. |
| `commitResult` / `terminateResult` | `Core.hs:1007–1101` | One STM reads captured entry and full map, compares entry identities, updates and deletes only if still current. |
| `readResultCounters` | `Core.hs:968`, `1073` | Separate map/entry read; can block behind another map owner. |
| `enqueueInbound` | `Core.hs:984–989`, `InformationChannel.hs:35–54` | Connected responder-mode results enter the capacity-100 FIFO. No IG-active guard or drain added. |
| `returnResult` | `Core.hs:990–995`, `1075` | Explicit CM API return; server handling remains later work; handler cleanup is a separate rule family. |

`OutboundIdleState` uses the pre-existing flow in the new entry but reports the
negotiated result flow in `Connected`/`NewConnectionInfo`. `OutboundUniState` and
`OutboundDupState` retain the existing entry while reporting outbound provenance.
These are transcribed branch behaviors, not evidence that arbitrary mismatched
flow fixtures are source-reachable.

### 4.2 Implemented handler cleanup

[Cleanup rules](../../Rules/Cleanup.agda) transcribe `forkConnectionHandler`'s finalizer
at `Core.hs:594–713`. The fork now retains the connection key as well as entry,
socket and promise references. `beginCleanupBoundary` assumes body exit and prevents
later publication by that body; it does not run negotiation, mux, query delay, or
rethrow policy. Ordinary trace calls are abstracted as total/nonblocking. Counter
reads are retained. Socket-close success/failure and delay readiness are explicit
inputs, not derived from transport or a clock model.

| Model operation | Source | Atomicity and effects |
| --- | --- | --- |
| `takeCleanupMap` | `606`, helper `2366–2380` | Take map separately; retain a saved map lease. |
| `selectCleanupEntry` | `607–653` | One entry STM while holding map. All ordinary constructors write `Terminated Nothing` and propose identity-guarded purge. Already-Terminated proposes purge without writing. Terminating retains state/map and captures the TIME_WAIT branch. |
| `closeHandlerSocket` | `655–662` | Socket IO while map remains taken; proposed map is still unpublished. |
| `failSocketClose` / `restoreCleanupMap` | `658/661`, helper exception branch | Mark socket outcome uncertain; restore saved map, retain committed entry writes, expose cleanup error. |
| `publishCleanupMap` | helper completion | Put proposed map separately; route to counter read or TIME_WAIT. |
| `timeWaitElapsed` / `interruptTimeWait` | `666–669` | Untimed environment completion/interruption of unmasked delay; both enter finally. |
| `deliverReleaseTimeWait` | `667–668`; callers `2032`, `1254` | A release caller's `throwTo` lands in its frame's target only during this unmasked delay: `interruptTimeWait` plus the caller's `cancellationDelivered` in one step (increment 67). |
| `finishTimeWait` | `677–709` | One STM writes captured entry and identity-guards deletion. If map is taken, neither effect commits. Uses captured state, not a refreshed decision. |
| `readCleanupCounters` | `665/713` | Separate full-map/entry read, then finalizer completion or delayed interruption propagation. |

The Terminating branch is the only valid entrance to TIME_WAIT. Therefore the
captured abstract-state comparison in the finalizer requests a write even if the
current entry has since changed. A different mapped EntryId protects that binding;
a changed WorkerId in the same entry does not. Already-Terminated in the initial
selection preserves its error, unlike the finalizer reached from Terminating.

[Cleanup properties](../../Properties/Cleanup.agda) prove local purge, map-cell,
reference-preservation and atomic-blocking facts. [Scenarios](../../Scenarios/Cleanup.agda)
cover result/cleanup ordering, close failure, interruption and replacement fixtures.
The [negative control](../../Negative/CleanupAtomicity.agda) refutes splitting the final
STM into an exposed entry write followed by a blocking map acquisition. These are
model properties under stated boundaries, not source refinement or race-reachability
proofs. No global exception/masking semantics or real-time liveness claim is made.

## 5. Expanded job-pool boundaries

`forkJob'` masks the parent, forks the child, then inserts the child's handle in
the pool registry. The child runs its action under the supplied restore operation.
Its ordinary exception handler excludes asynchronous exceptions. On normal result,
`WithQueue` publishes to its unbounded TQueue; `WithoutQueue` publishes no result
queue item. Deregistration is a later transaction which retries if the parent's
insertion has not happened yet. Exception cleanup also deregisters. [JobPool fork][job-fork]

Consequences for the model:

- Result readiness, completion consumption and job deregistration are distinct.
- A completion can be consumed while deregistration is still pending.
- Parent registry insertion is not fused with the child's first operation.
- Async cancellation does not automatically produce an ordinary failure completion.
- OG decision jobs use `WithQueue`. Per-peer monitoring jobs use `WithoutQueue`.
  Mux use of the helper has its own pool and must not share either registry.

The model should use explicit child phases `action`, `handleError`, `publish`,
`deregister`, `done`, with captured result/error where applicable. Cancelled-child
phases follow the exception stack and source pool cleanup semantics rather than
unconditionally traversing the normal result path.

## 6. Expanded IG boundaries

### Batch selection

The IG samples time and arms an inactivity timer, then runs ordered STM
alternatives. A maturity event or first ready idle-commit event can be prefixed to
the flushed queue. Other alternatives flush a nonempty queue or produce an
inactivity event. Preserve the source fold/alternative order and captured time;
do not choose an arbitrary ready peer or replace the sampled time each retry.
The exact interaction with freshness and timer helpers is part of per-branch
transcription. [Batch selection][ig-batch]

After the transaction, the batch is IG-local state and queue capacity is available
to producers again. IG handles events sequentially, reading published state for
each event. It does not hold a transaction open across the whole batch.

### `MuxFinished`

At the handler's published-state read, resolve the event's key. If no entry exists,
continue with no decision. Otherwise capture that entry's mux, await
`Mux.stopped` in STM, then prepare removal by key from the captured IG state and
later publish it. The event contains a key, not the originating mux identity.
The wait cannot switch target simply because another map binding would now be
found. [Handler][ig-finished]

### Producer tracing and exit

The mux tracer first reads IG's active flag outside the later event-specific STM
transaction. Preserve that captured boolean. Protocol-start/end branches consult
published IG state and responder counters. A completion can enqueue three messages
in one commit; a full queue retries the entire transaction. Producer blocking
therefore blocks that source worker, not an invented asynchronous logging service.
[Tracer][ig-tracer]

IG exit first sets the active flag false, then performs a final queue flush, then
traces/rethrows. A tracer that already sampled true retains that value. Do not
claim exit atomically disables every in-flight producer. A live IG blocked in an
event handler does not execute this exit path merely because it is blocked.
[Exception handler][ig-batch]

## 7. Expanded inbound release and caller continuation

Caller: IG handling `CommitRemote`, or another permitted caller specified by the
scenario. Capture the connection key; lookup and current-entry read occur inside
the release transaction, so they need not identify the mux in IG's snapshot.

Selected source branches, before later assertion evaluation/cancellation:

| Current CM condition | State effect | Nominal result / later work |
|---|---|---|
| No map binding | None | CommitTr, no cancellation |
| Reserved / unnegotiated / outbound unidirectional | None | UnsupportedState |
| Outbound duplex, Ticking | Mark Expired | KeepTr |
| Outbound duplex, Expired | Unexpected/assertion path | Do not assume KeepTr returns with assertions enabled |
| Outbound idle | None | CommitTr plus unexpected/assertion handling |
| Inbound idle | Mark Terminating | CommitTr; capture handler for cancellation |
| Inbound active | Mark Terminating | UnsupportedState; capture handler and assertion handling |
| Duplex | Change to outbound duplex Ticking | UnsupportedState plus assertion handling |
| Terminating | None | CommitTr |
| Terminated | None | UnsupportedState |

The release transaction returns pending effects and its result. Source code then
traces the transition, reads/traces counters, requests cancellation with `throwTo`
where applicable, evaluates pending assertion handling, and finally returns. The
counter read can itself wait for the map TMVar; cancellation can block its sender.
Preserve inline assertion evaluation as well as deferred assertion handling.
[Inbound release][release-in]

The IG remains in this call until return or exception. After successful return:
CommitTr prepares unregister; KeepTr prepares RemoteCold; UnsupportedState yields
no decision. Publication is a separate masked STM action. Do not collapse CM update,
cancellation and IG publication, or force a nominal result to return through an
assertion exception. [IG CommitRemote][ig-commit]

## 8. Expanded demotion milestones

1. OG selects a source-permitted demotion and records in-progress work.
2. The job captures the peer connection handle and calls deactivation.
3. In the PeerHot branch, one STM transaction writes hot Terminate and warm Continue.
4. The action waits for hot results under its deactivation timeout. All-success,
   error and concurrent peer-status changes have distinct handling.
5. Timeout enqueues mux stop, conditionally updates Cooling, and throws; mux cleanup
   is not completed by this step.
6. The job's synchronous-error handler waits for observed Cold under a separate
   demotion timeout. Timeout of this outer wait changes the returned completion's
   treatment of active/established peers.
7. OG later consumes the completion against its then-current state.

Per-peer monitoring runs concurrently throughout. A return from deactivation does
not unconditionally imply that peer status is Warm: preserve state checks and the
source PeerWarm shortcut. Do not carry over HotDemotion's simplified immediate
post-timeout outcome. [Actions][actions-close], [Demotion job][demote-job]

## 9. Source expansion and implementation checklist

Before declaring a selected rule implemented:

- Give every source case either a rule or a proved/explained scenario exclusion.
- Distinguish impossible-state exceptions from disabled transitions.
- Follow helper implementations and all enclosing masking/bracket scopes.
- Identify fields captured before a wait; do not refresh them on resumption.
- Give every allocated object an explicit lifetime and cleanup responsibility.
- Record the semantic effect of any omitted trace, assertion, IO or policy hook.
- Add a small reachable witness or guard/branch check appropriate to the rule.

Priority expansion order: map primitives → accept/admission/handler → IG batch and
registration → outbound acquisition/peer establishment → OG jobs/monitoring →
activation/demotion → release/cleanup → combined race scenarios. Add assertions,
exceptions and cleanup while implementing each path, not after its happy path is
declared complete.

The generic concurrency dependency's promise/timeout/exception semantics and the
full protocol lifecycle contracts remain explicit audit items. No source-refinement
or complete-ledger claim is made by this initial document.

## 10. Outbound and ordinary-peer implementation update

[Outbound.md](../lifecycle/Outbound.md) records the implementation contracts and limitations.
The profile retains ordinary known peers and sane targets from the design; discovery,
root groups, ledger peers, churn and full diffusion supervision are not implemented.
`Rules/OutboundAcquire` follows Core 1273–1832 and `Rules/OutboundRelease` follows
1834–2060. `Rules/OutboundGovernor`, `Rules/PeerActions`, `Rules/PeerJobs` and
`Subsystem` expand the ordinary branches of the pinned governor/action sources.

The [JobPool][job-pool] deregistration transaction checks that the parent's insert
has happened and retries otherwise. `Negative/Subsystem` delays parent registration
while the child completes, proves early deregistration unavailable, and then checks
parent registration followed by child removal. Completion enqueue is not evidence
that deregistration or parent registration already occurred.

The open-socket failure has a checked model trace and a
[direct CM IOSim reproduction](../../SourceReplay/README.md), including a
post-acquisition configuration-failure cleanup control.
It depends on reservation preceding the `bracketOnError` acquisition in [Core][acquire].
The model preserves the distinction between acquisition failure and errors after
socket acquisition. Policy and supervision must be included in source validation.

The producer obligation is closed for the selected synchronous-failure path by
`CSP/RegistryProducer`: admission, startup and actual CM promotion precede queued
failure/mux notifications and registered-mux removal. This does not complete all
handler, Server, exception or source-refinement obligations.

### Ordinary-peer failure-limit boundary

The pinned `PeerSelection/State/KnownPeers.hs` `reportFailures` (lines 452–507)
uses the pre-increment `allPeers` in its maximum-failure filter, with an explicit
unforgetable-peer exception. `Governor/EstablishedPeers.hs` (lines 522–540) uses
`pred failCount` when calculating exponential backoff from the incremented count.
`CSP/GovernorFailureLimit` checks six attempts with configured limit five, ending
in OG forgetting while CM retains the reservation. The 211-action trace and its
negative endpoint are model proofs. The Haskell follow-up replays actual OG,
PSA and CM through forgetting at seeds 0, 1 and 42 with injected socket-open
failure. [Integrated replay](../../SourceReplay/README.md#verified-og--peer-state-actions--cm-replay),
[M6 revalidation](../../SourceReplay/README.md#m6-revalidation-at-network-2f1c154-9-november-2026).

## Pinned references

[cm-helpers]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L2364-L2400
[sync]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/monoidal-synchronisation/src/Data/Monoid/Synchronisation.hs
[job-fork]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/network-mux/src/Control/Concurrent/JobPool.hs#L113-L177
[job-pool]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/network-mux/src/Control/Concurrent/JobPool.hs
[info]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor/InformationChannel.hs#L35-L54
[mux-api]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/network-mux/src/Network/Mux.hs#L121-L180
[diffusion]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/Diffusion.hs#L625-L825
[diffusion-cm]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/Diffusion.hs#L539-L600
[server]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/Server.hs#L134-L180
[accept]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/Server.hs#L188-L254
[rate]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/Server/RateLimiting.hs#L68-L139
[include]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L780-L1101
[acquire]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1264-L1832
[release-in]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1107-L1260
[release-out]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1834-L2060
[remote-warm]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L2061-L2252
[remote-cold]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L2253-L2355
[prune]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L720-L777
[cleanup]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L570-L719
[handler]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionHandler.hs#L324-L455
[ig-batch]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor.hs#L182-L280
[ig-events]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor.hs#L278-L598
[ig-finished]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor.hs#L400-L415
[ig-commit]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor.hs#L529-L598
[ig-tracer]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor.hs#L625-L735
[og]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/Governor.hs#L497-L725
[og-monitor]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/Governor/Monitor.hs#L97-L320
[established]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/Governor/EstablishedPeers.hs
[active]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/Governor/ActivePeers.hs
[demote-job]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/Governor/ActivePeers.hs#L961-L1080
[actions]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs
[actions-monitor]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs#L600-L855
[actions-close]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs#L985-L1107
[results]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs#L361-L435
[bundle]: https://github.com/IntersectMBO/ouroboros-consensus/blob/585a86117618ff86d7d5b541f9d23b03356d4c3a/ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/Network/NodeToNode.hs
[notify]: https://github.com/IntersectMBO/ouroboros-consensus/blob/585a86117618ff86d7d5b541f9d23b03356d4c3a/ouroboros-consensus/src/ouroboros-consensus/LeiosDemoOnlyTestNotify.hs#L529-L723
[fetch]: https://github.com/IntersectMBO/ouroboros-consensus/blob/585a86117618ff86d7d5b541f9d23b03356d4c3a/ouroboros-consensus/src/ouroboros-consensus/LeiosDemoOnlyTestFetch.hs#L591-L687
[registry]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/BlockFetch/ClientRegistry.hs#L75-L193
[registry-cleanup]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/BlockFetch/ClientRegistry.hs#L196-L207
[registry-sync]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/lib/Ouroboros/Network/BlockFetch/ClientRegistry.hs#L217-L257
