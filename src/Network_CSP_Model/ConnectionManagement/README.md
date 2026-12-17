# Standalone connection-management model

The design and source ledger below remain
the authority for scope and source mappings.

## Documentation map

| Area | Where to start |
| --- | --- |
| Model overview | [CM summary](CM_Summary.md) |
| Numbered results and reviews | [Review index](reviews/README.md) · [CM-P proofs](reviews/connection-management-csp-guarantees.md) · [CM-I findings](reviews/connection-management-identified-issues-summary.md) · [CM-TD progress findings](CM_Summary.md#5-timeout-deadlock-and-livelock) |
| Design and plans | [Architecture and design](docs/design/DESIGN.md) · [Shutdown design contract](docs/design/DesignContract.md) · [Patched-main proof plan](docs/design/MainPropertiesPlan.md) · [Source migration plan](docs/design/BASELINE_MIGRATION_PLAN.md) |
| Connection and governor lifecycles | [Supervision](docs/lifecycle/Supervision.md) · [Outbound](docs/lifecycle/Outbound.md) · [Inbound release](docs/lifecycle/InboundRelease.md) · [IG registration](docs/lifecycle/IGRegistration.md) · [Remote state](docs/lifecycle/RemoteState.md) · [Pruning](docs/lifecycle/Pruning.md) |
| Handlers and resource origins | [Handler lifecycle](docs/handlers/HandlerLifecycle.md) · [Handler outcomes](docs/handlers/HandlerOutcomes.md) · [Handler validity](docs/handlers/HandlerValidity.md) · [Handler references](docs/handlers/HandlerReferences.md) · [Capture retention](docs/handlers/HandlerCapture.md) · [Unique ownership](docs/handlers/HandlerUniqueOwnership.md) · [Resource origins](docs/handlers/HandlerOrigin.md) · [Origin monitor](docs/handlers/OriginMonitor.md) · [Allocation attribution](docs/handlers/AttributedOrigin.md) · [Invocation registry](docs/handlers/OriginRegistry.md) |
| Source mapping and contracts | [Source ledger](docs/source/SourceLedger.md) · [Branch matrix](docs/source/BranchMatrix.md) · [Primitive contracts](docs/source/PrimitiveMatrix.md) · [Protocol contracts](docs/source/ProtocolContracts.md) · [Gate audit](docs/source/GateAudit.md) · [Migration profile](docs/source/MigrationProfile.md) |
| Proof and implementation evidence | [CSP semantics](CSP/README.md) · [Exploration](Exploration/README.md) · [Haskell source replays](SourceReplay/README.md) · [Presentations](Presentations/README.md) |
| Supporting modules, source inputs and design variants | [Further modules and folders](#further-modules-and-folders) · [SourceInputs/](SourceInputs/) · [Variants/](Variants/) |

## Model scope and progress

Start with the [CM summary](CM_Summary.md), [gate audit](docs/source/GateAudit.md) and
[branch disparity review](reviews/connection-management-architecture-review-2026-11.md#11-model-source-and-proof-disparities).
G0–G5 are met within their declared scopes. The pinned source-derived shutdown
certificate covers collected handlers. The ownership/registry variant adds
endpoint quiescence under explicit premises. The increment 100 Haskell prototype
provides finite results with a different join/sweep order and explicit progress
failures. [Current supervision status](docs/lifecycle/Supervision.md#current-status-at-increment-100),
[model and prototype ordering](docs/design/DesignContract.md#model-and-prototype-ordering).

[Increment 91 configuration reconciliation](docs/source/BranchMatrix.md#pinned-locallifecycle-profile--increment-91)
records the checked two-peer targets and exact bundle: source KeepAlive uses
StartOnDemandAny, now supported by increment 92. The full configured
[initialized outbound witness](Negative/FullConfiguredWitness.agda) extends the
24-event diagnostic prefix. [Increment 94](docs/lifecycle/Supervision.md#ninety-fourth-increment-responder-contracts-and-full-configured-inbound-lifecycle)
adds the configured initialized inbound responder run and [OwnedCallers](Variants/OwnedCallers.agda).
[Increment 95](docs/lifecycle/Supervision.md#ninety-fifth-increment-selected-source-inputs-and-policy-erasure-obstruction)
checks selected V15/data/V2 inputs in both full runs and the four reached ranking
decisions. [Increment 96](docs/lifecycle/Supervision.md#ninety-sixth-increment-source-policy-profile-and-seed-history-abstraction)
adds the source 5/120 initializer, both full configured runs, and proved seed/split/
finite-STM-history abstraction at all four reached selections. **G0/G2 are met for
the reviewed finite profile**; the existing fixtures remain the reduced-60 profile.
Other random readers, infinite retries, universal progress and native refinement
are outside that result.

The earlier supervision findings and questions reconcile the lifecycle claims
through their respective checkpoints. [Composed lifecycle certificates](docs/lifecycle/Supervision.md#current-composed-lifecycle-certificates),
[dated questions](docs/lifecycle/Supervision.md#open-questions-and-reconciled-status).

Accepted [increment 53](docs/lifecycle/Supervision.md#fifty-third-increment-initialized-handler-resource-origins)
adds initialized inbound resource histories at publication and CM's wait;
[increment 54](docs/lifecycle/Supervision.md#fifty-fourth-increment-primitive-admission-steps-from-frontend-events)
derives their primitive steps from the frontend events.
[Increment 55](docs/lifecycle/Supervision.md#fifty-fifth-increment-initialized-outbound-handler-resource-origins)
adds the initialized outbound acquisition route through pre-handshake publication
and the guarded outer CM wait.
[Increment 56](docs/lifecycle/Supervision.md#fifty-sixth-increment-outbound-origins-through-frontend-interference)
admits arbitrary enabled frontend histories before outbound birth.
[Increment 57](docs/lifecycle/Supervision.md#fifty-seventh-increment-initialized-physical-handler-birth-backing)
derives an earlier physical fork from initialized frontend execution and a
current physical-handler lookup and retains that birth through CM acknowledgement,
handler result publication and final CM wait. These certificates keep
historical resources separate from live ownership and whole-system shutdown.
[Increment 58](docs/lifecycle/Supervision.md#fifty-eighth-increment-acknowledged-collected-handler-birth-backing) derives physical membership and
an earlier actual fork for acknowledged CM-collected workers directly from
initialization and enabled frontend history. Entry/pending targets remain
separate.
[Increment 59](docs/lifecycle/Supervision.md#fifty-ninth-increment-initializer-boundary-and-gap-aware-resource-histories)
adds witnessed inbound histories with enabled gaps through publication/final wait
and a formal preloaded-acquisition initializer control. Operational alignment
premises remain explicit in that witnessed constructor.
[Increment 60](docs/lifecycle/Supervision.md#sixtieth-increment-automatic-inbound-occurrence-reconstruction)
automatically derives the matching inbound allocation/selection history and resource
facts from an actual enabled fork, preserving original labels and gaps.
[Increment 61](docs/lifecycle/Supervision.md#sixty-first-increment-collected-inbound-resource-origins) composes discovered collected
births with automatic inbound resources, preserving actual events and returning
outbound births explicitly. Its [dependent acceptance endpoint](Negative/ServerPeersOrigins.agda)
imports the complete existing ServerPeers suite through its checked interface to
bound elaboration memory.
[Increment 62](docs/lifecycle/Supervision.md#sixty-second-increment-automatic-outbound-collected-resource-origins)
adds automatic outbound collected origins under the explicit `O.initial core`
profile; its topic records the exact scope and fresh full acceptance.
[Increment 63](docs/lifecycle/Supervision.md#sixty-third-increment-initialized-finished-target-acknowledgement)
adds actual finished-target receipt discovery and same-origin retention after
independent cancellation; fresh full acceptance passed. The late-read control
skips the terminated entry, keeping this route distinct from normal return.
[Increment 64](docs/lifecycle/Supervision.md#sixty-fourth-increment-outbound-negotiated-mux-receipt-and-final-wait)
adds the outbound negotiated-mux route through actual Server/nonempty-IG
closure, coupled receipt, interrupted-group unwind and handler result wait.
Its supported initialization and inactive-tracer effects are explicit; fresh full
acceptance passed; it is committed in `eef9971`.
[Increment 65](docs/lifecycle/Supervision.md#sixty-fifth-increment-initialized-time_wait-receipt-and-finalizer-routes)
now follows the audited TIME_WAIT route from genuine idle expiry and release
timeout through elapsed/interrupted finally, publication and both same-origin CM
waits; fresh full acceptance passed and is committed in `a54d4fd`. That accepted
profile retains its independent release caller.
[Increment 66](docs/lifecycle/Supervision.md#sixty-sixth-increment-framed-mux-outbound-release-receipt-and-return)
now connects that caller to an actual coupled mux or available-result receipt and
separate source return, retaining the same birth/resources through final CM wait.
Fresh full acceptance passed; it is committed in `daf111d`. The generic
[release receipt properties](Properties/ServerPeersReleaseReceipt.agda) derive
captured-target, source acknowledgement, permission and coordinator evidence.
[Increment 67](docs/lifecycle/Supervision.md#sixty-seventh-increment-release-caller-delivery-at-time_wait)
adds the caller's delivery into the target's TIME_WAIT, as an initialized run
that retains the same birth/resources through the final CM wait.
The [latest-source audit](reviews/connection-management-source-baseline-audit-2026-11-06.md)
verified the observed `2e44d98…` / `2f1c154…` pair. The [migration](docs/design/BASELINE_MIGRATION_PLAN.md)
then implemented its changed held-batch readiness, setup, scheduling,
worker-lifetime and DB-wait contracts, and on 9 November 2026 promoted the
model to that pair.
The [historical execution plan](docs/lifecycle/Supervision.md#remaining-work-and-parallel-execution)
records how those proof workstreams were ordered.

This directory develops a source-derived CSP model of CM, IG, OG and Server
together. It is independent of `Cardano_network`, `GovernorWedge` and
`HotDemotion`.

The current model covers **inbound admission, outbound acquisition/release, an
ordinary-peer OG, peer jobs/monitoring, handler cleanup, IG batches/registration
and selected mux/tracer behavior**. [Outbound.md](docs/lifecycle/Outbound.md) describes the new
combined dispatcher, source mapping and checked lifecycles.
The [pinned peer-policy wrapper](docs/lifecycle/Outbound.md#exception-policy-and-node-delivery)
filters acquisition faults and separates exception delivery from an externally
supplied shutdown-completion boundary; full thread supervision remains open.
A [standalone governor-pool close](docs/lifecycle/Outbound.md#one-governor-job-pool-close) now
models sequential cancellation/joins and proves result availability for the
captured snapshot. [Supervision integration](docs/lifecycle/Supervision.md) now couples that
pool to executable CM caller unwind and a separate physical monitor registry,
with ordered Async joins and capture/supply preservation. The next
[CM shutdown audit](reviews/connection-management-si4-source-audit-2026-10-27.md)
distinguishes map snapshots, late entry reads, cancellation delivery and the final
collective result wait. Its standalone coordinator preserves late-admission races.
The bounded `HandlerSupervision` and `OutboundHandlerSupervision` adapters track
actual inbound/outbound forks and couple pre-handshake cancellation, CM cleanup
and Async result publication to that wait. Their proofs retain actual source
interleavings and the allocation/capture premises. `MuxHandlerSupervision` now
couples actual successful promise publication to a per-handler `Rules/MuxStartup`
instance, tracks muxer/demuxer forks in the same queued pool and protects the
post-handshake prefix from old cancellation/cleanup entry points. `MuxProtocolJobs`
adds direction/generation captures and exact result publication to those same
pools. `ServerPeers.Protocols` supplies the selected initiator frontend coupling
described below.
`MuxResultMonitor` consumes their typed FIFO and models status/tracer effects
using current physical group membership; monitor finish does not imply pool or
handler completion. `MuxGroupShutdown` adds interruptible cancellation/join of a
current registered protocol-job snapshot, graceful drain, and a separate whole
pool close. Owner cancellation abandons the graceful cursor before whole-pool
unwind and the async Failed/Dead path. `MuxHandlerExit` couples observed buffer
scope exit and typed handler outcomes to captured CM cleanup and the physical CM result wait. Buffer-provider behavior,
`MuxExitCancellation` adds observed interruptible buffer, classifier-tracer and
node-send delivery with CM acknowledgment. Provider masks remain contracts;
`MuxStartupUnwind` adds post-publication setup/startup faults and synchronous
mux/IG-tracer unwind, retaining incomplete startup and actual current-pool joins.
Async mux/IG callback delivery now preserves the held result and committed effects
through actual pool close, Failed/Dead and captured CM cleanup. `MuxDeltaQ` now
records actual typed FIFO tickets and exposes normal/sync/async bearer DeltaQ
callback outcomes, retaining source effects through pool close and CM results.
The lower monitor keeps its successful-callback observation; the extended adapter
blocks that shortcut until DeltaQ actually returns. Initiator-direction completion
traces now have separate invocation, return and exception actions before clean
DeltaQ or error Dead. Initialized failure-cleanup witnesses now cancel and join
a live responder in the same pool; source-profile findings remain conditional
on tracer/provider/policy inputs. The new CM-delivery acceptance is described in
[Supervision.md](docs/lifecycle/Supervision.md).
`MuxCatchUnwind` now retains caught exceptions and pending Dead callbacks
through observed blocking-tracer/full-queue catch interruption and outer cleanup.
Its IO profile respects masked-interruptible catch delivery; a GHC boundary
probe checks that mask and exception escape, without replaying the concrete mux.
`MuxPublicationUnwind` now covers selected failures before successful promise
publication, without inventing a buffer/pool or replacement handler. Corrected
initialized outbound and CM histories reach physical completion and a genuine
empty-promise read at awaitResult (after the real counter-read step). CM-PUB1
remains a conditional candidate pending concrete contracts and pinned replay.
The 30 October forcing audit rejects the previous strictHandle failure case;
four tracer cases remain. A separate driver/mux contract probe confirms the
evaluation boundaries. The production handler-body replay now passes ten
inbound/outbound sync fault/control cases. A further actual-CM IO replay passes
18 fault/control cases including blocked-tracer async receipt and CM-owned
shutdown delivery. The five-case inbound initialized Agda endpoint has passed;
inbound/outbound CM wait endpoints also pass at 8 GB. A six-case actual Server
replay shows unjoined admission workers after scope return under pre-publication
faults; broader Server/governor recovery remains open. See [SourceReplay](SourceReplay/README.md#handshake-result-forcing-contract-probe).
[ServerAdmission](ServerAdmission.agda) now records raw admission Async birth and
separate body/close/result phases, with a checked normal single-listener owned
scope path through IG cleanup and CM shutdown. Its initialized counterexample
refutes inferring all admission results from Server return, and a checked explicit
recovery suffix prevents a permanent-blocking interpretation. This post-setup
profile leaves broader worker failures and full outer
composition open; see [Supervision increment 18](docs/lifecycle/Supervision.md#eighteenth-increment-raw-admission-workers-and-owned-server-scope-return).
[ServerAdmissionPrefix](Negative/ServerAdmissionPrefix.agda) now checks initialized
hard-limit, pre-birth fork-failure and forbidden-entry exits, including restoration,
physical close attempts and worker results. Controls cover close retry/exception
replacement, premature results, lower-close bypass and inconsistent hard limits.
The forbidden-entry history completes a real modeled handshake and caller first;
its duplicate-key input remains abstract. See
[Supervision increment 19](docs/lifecycle/Supervision.md#nineteenth-increment-initialized-server-admission-prefix-exits).
[ServerAdmissionInvariants](Properties/ServerAdmissionInvariants.agda) now lifts
the existing outbound capture, entry/promise supply and existing-handler resource
predicates through every implemented Server action and finite execution. New
handoff/socket writers have explicit preservation proofs; inherited effects reuse
checked lower traces. Resources retain the original descriptor and stored entry/
socket identities, including closed records. Initial supply bounds remain a
premise. See
[Supervision increment 20](docs/lifecycle/Supervision.md#twentieth-increment-server-handoff-and-close-invariants).
[ServerIGExit](ServerIGExit.agda) extends the same selected Server profile with
receipts at blocked masked CM reads/sends and unmasked demotion boundaries. It
archives the exact interrupted call, preserves committed state, then models IG
deactivation, one queue drain, published-state snapshot and individual final
tracer calls before result publication/join. Initialized histories cover nonempty
exit, tracer failures and a sampled-active callback enqueue after the drain;
capture/supply/resource lifts cover every adapter step. Pruning-send coverage is
conditional. Broader outer composition and other exception windows remain open;
see [Supervision increment 21](docs/lifecycle/Supervision.md#twenty-first-increment-pending-ig-calls-and-nonempty-exit).
[ServerPeers](ServerPeers.agda) now composes that adapter with PSA/governor
supervision over one authoritative CM configuration. [PeerContext](PeerContext.agda)
stores only peer metadata; reconstruction uses the current Server source. Common
CM steps retain both adapters' permissions and cancellation-region bookkeeping.
Successful callback return derives the peer pool/scope certificates after an
initialized shared execution. Checked histories cover map interference during
detached socket cleanup and a pending IG release across peer-scope closure.
Its `Protocols` extension now couples nonempty peer bundle requests to a mixed
controller command FIFO, selected start tracing, actual physical fork/registration
and per-generation completion cells. Clean completion, bundle publication, body
return, typed FIFO publication and Async results remain separate. Initialized
histories cover same-number initiator/responder overlap, selection/result races,
Shutdown observations and nonempty PSA monitor cancellation/join before callback
return. Capability in the initiator direction is an explicit application contract;
the selected start tracer now has observed sync/async fault paths through real
pool cancellation and joins. A synchronous fault preserves Ready; the async catch
writes Failed and traces Dead only after closure. CM-owned receipt has a separate
closing-stage guard. An initialized history now closes both nonempty peer pools,
the inner scopes, accept scope and IG before CM receipt; its inactive-IG catch
preserves the empty cell and does not enqueue MuxFinished. Its initialized
continuation now performs buffer return, captured handler cleanup and Async
result publication before CM's collective wait completes and Server returns.
The separate raw admission worker remains unfinished at Server return.
Published physical completion
reads now drive the selected first/all PSA waiter continuations, preserving local
result priority, source retry ordering and actual monitor/job permissions.
Initialized paths cover Shutdown-driven monitor cooling and governor deactivation
waiting for Cold, plus successful local-result deactivation after mux failure.
An initialized 188-action history now drives target-selected deactivation and a
second hot activation, allocating a fresh result cell and physical initiator job.
The old generation's delayed physical completion leaves the new cell empty;
the new published action later reads its own distinct error and cools the peer.
Old cells remain readable, and stale writes and identity reuse are rejected.
Close-all and additional multi-protocol read controls remain conditional.
Raw logical poll/wait/result shortcuts stay excluded. See
[Supervision increment 22](docs/lifecycle/Supervision.md#twenty-second-increment-shared-server-and-peer-supervision)
and [increment 23](docs/lifecycle/Supervision.md#twenty-third-increment-peer-initiator-starts-and-physical-results),
then [increment 24](docs/lifecycle/Supervision.md#twenty-fourth-increment-physical-completion-reads-in-peer-waiters).
Selected start-tracer faults are covered in
[increment 25](docs/lifecycle/Supervision.md#twenty-fifth-increment-selected-initiator-start-tracer-faults).
The initialized CM scope-exit history is in
[increment 26](docs/lifecycle/Supervision.md#twenty-sixth-increment-initialized-scope-exit-and-cm-start-cancellation),
with handler/CM/Server completion in
[increment 27](docs/lifecycle/Supervision.md#twenty-seventh-increment-initialized-handler-result-cm-wait-and-server-return).
The initialized second activation is in
[increment 28](docs/lifecycle/Supervision.md#twenty-eighth-increment-initialized-second-hot-activation).
An initialized 273-action continuation now shuts down the restarted initiator
at the normal mux monitor, joins the actual four-handle snapshot and finishes
handler cleanup, its Async result, CM's collective wait and Server return.
The old clean cell survives, the new empty cell observes Shutdown, and the raw
admission-worker obstruction remains explicit; see
[increment 29](docs/lifecycle/Supervision.md#twenty-ninth-increment-initialized-restarted-initiator-shutdown).
A second initialized shutdown history lets the old generation publish normally
after physical pool capture. It joins that finished handle without cancellation
delivery and retains its exact typed FIFO through handler/CM/Server completion;
see [increment 30](docs/lifecycle/Supervision.md#thirtieth-increment-old-publication-racing-captured-pool-close).
An initialized 275-action race now lets the current generation commit clean
after cancellation is requested but before child delivery. Its local result
wins over later actual mux Failed/Shutdown while physical cancellation and
handler/CM/Server completion remain separate; see
[increment 31](docs/lifecycle/Supervision.md#thirty-first-increment-current-clean-completion-before-child-cancellation).
[Generic committed-cell preservation](Properties/ServerPeers.agda) now covers
every enabled Protocols event and finite execution. The initializer and prefix
derive unique generation keys; committed call records and their local clean/error
observations then survive any enabled suffix, independently of mux status.
Initialized clean/error instances and an unreachable duplicate-key negative
control check the scope; see
[increment 32](docs/lifecycle/Supervision.md#thirty-second-increment-generic-committed-generation-cell-preservation).
Other ignored callbacks, remaining allocation/publication gaps and
outer supervision scopes still need coverage before full shutdown. Source rechecking
identified **SI4-F1**, now corrected: graceful TraceStopped invokes IG, waits for
its actual transaction/return, then permits monitor return and whole-pool close.
Queue retry and callback interruption are checked; see Supervision.md. The earlier inbound
dispatcher has lease-ownership, allocation-supply and reference-preservation
theorems. [Combined capture and supply preservation](docs/lifecycle/Outbound.md#invariant-extension-captured-entry-prerequisite)
now covers every successful `Subsystem.advance` and arbitrary finite
`Subsystem.Executes`, including outbound/OG writes. From the real nested
initializer, it requires only the initial shared world's entry/promise bounds;
acquisition-capture validity is derived.
[Exclusive map-lease ownership](docs/lifecycle/Outbound.md#combined-exclusive-map-ownership)
also holds through every successful subsystem action and arbitrary finite
execution, requiring only the initial ownership premise.
[Current and captured map uniqueness](docs/lifecycle/Outbound.md#current-saved-and-prospective-map-uniqueness)
also holds across the combined dispatcher, including saved lease maps and cleanup
prospective maps. [Entry-reference validity](docs/lifecycle/Outbound.md#entry-references-in-current-saved-and-prospective-maps)
now covers those maps too, with an additional pending-publication certificate.
[Existing handler entry/socket records](docs/lifecycle/Outbound.md#existing-handler-entry-and-socket-records)
are also preserved across every finite combined execution, conditional on their
initial presence. [Existing prepared and published chains](docs/lifecycle/Outbound.md#existing-prepared-and-published-chains-across-the-subsystem)
also retain their handle descriptors and mux keys through all combined
interleavings. These are historical reference-coherence results; wider
handler/runtime validity still needs extension.
Admission starts after accepted-socket handoff. The consumer continues from an explicitly abstracted handler publication
to the CM return boundary, or an explicit impossible-state exception boundary.
Cleanup starts at a handler-exit boundary, derived for opt-in tracked handlers, and includes socket
close, map restoration, and the untimed TIME_WAIT finalizer. The earlier
admission-only witnesses remain available.

The [CSP layer](CSP/README.md) supplies raw process renderings and machine/trace
correspondence for the dispatchers, concrete trace/refusal checks, and a hidden
view of the earlier inbound process. The
subsystem remains open and partial; no source deadlock/liveness claim follows.

The [27 October correction plan](reviews/connection-management-correction-plan-2026-10-27.md)
records the source/spec review response. Shared initiator/responder FIFO ordering
and start-tracer retry precedence are corrected and checked. Mode/flow-dependent
tracer attachment and initiator-only shared engine driving are also implemented
and checked. Ordinary target bounds and latest-input selection are also corrected.
Root/big-ledger targets, negative input values, policy/supervision and other
documented profile extensions remain separate; these checks do not establish
source refinement.

The [source replays](SourceReplay/README.md) check governor retries after
socket-open failure and over-limit outbound release against the exact network
pin. The confirmed release mismatch is corrected in the model.

## Reading order

1. [DESIGN.md](docs/design/DESIGN.md): target architecture, scenario, state design and gates.
2. [SourceLedger.md](docs/source/SourceLedger.md): pinned source locations and coverage.
3. [Domain.agda](Domain.agda), [Store.agda](Store.agda), [State.agda](State.agda).
4. [CM primitives](Rules/CM.agda) and [admission prefix](Rules/Server.agda).
5. [Handshake consumer](Rules/Handshake.agda) and [handshake witnesses](Scenarios/Handshake.agda).
6. [Cleanup rules](Rules/Cleanup.agda), [cleanup witnesses](Scenarios/Cleanup.agda),
   [cleanup properties](Properties/Cleanup.agda), and
   [atomicity negative control](Negative/CleanupAtomicity.agda).
7. [Entry references](Properties/Entries.agda), [handshake preservation](Properties/Handshake.agda),
   [map-lock properties](Properties/MapLocks.agda),
   [admission witnesses](Scenarios/Admission.agda),
   [heap-rollback negative control](Negative/HeapRollback.agda), and
   [stale-handshake negative control](Negative/StaleHandshake.agda).

8. [Inbound dispatcher](Machine.agda), [CSP guide](CSP/README.md),
   [renderer](CSP/Process.agda), [correspondence](CSP/Correspondence.agda),
   [hiding](CSP/Hiding.agda), and [CSP scenarios](CSP/Scenarios.agda).

9. [Outbound CM and OG](docs/lifecycle/Outbound.md), [combined subsystem](Subsystem.agda),
   and [integrated lifecycle](CSP/GovernorLifecycle.agda).

The [November architecture review](reviews/connection-management-architecture-review-2026-11.md)
contains the current source/runtime/semantic diagrams and disparities. The
[October design review](reviews/connection-management-architecture-review.md)
and [progress review](reviews/connection-management-progress-review.md) preserve
the earlier architecture and implementation priorities.

The [information-channel kernel](Rules/InformationChannel.agda) provides FIFO
reads, whole-queue flush and capacity-100 writes, including atomic multi-message
bursts. The handshake enqueue uses this shared helper. The
[IG batch-selection kernel](Rules/IGBatch.agda) preserves source ordering.
The [integrated IG runtime](docs/lifecycle/IGRegistration.md) now derives readiness from stored
freshness, timers and ordered keys, and determines responder-start outcomes from
mux/protocol state. It carries the full event union and models atomic tracer
bursts/counters, monitor callbacks and repeated batches.
[IG inbound release](docs/lifecycle/InboundRelease.md) now executes its CM call, counter read,
cancellation boundary and separate IG publication. [Remote promotion/demotion](docs/lifecycle/RemoteState.md)
now execute too, including [over-limit pruning](docs/lifecycle/Pruning.md) with explicit random
score inputs, atomic victim writes and ordered cancellation delivery.
[Tracked async handler cancellation](docs/handlers/HandlerLifecycle.md) now connects delivery,
pool-close completion, Dead tracing and CM cleanup. [Normal and selected synchronous
exits](docs/handlers/HandlerOutcomes.md) now include rethrow-policy branches and node-delivery
ordering. Full handler coverage remains incomplete; the ordinary-peer OG profile is now
executable through [Subsystem](Subsystem.agda).

[Tracked-handler validity](docs/handlers/HandlerValidity.md) now checks captured references,
unique ownership and lifecycle/cleanup consistency at every state of selected
executions. A startup-to-node-rethrow scenario attaches before monitor execution.
The separate supervised CM-I4c theorem proves `FullValidity` for runs from
successful `initialize (O.initial c₀) g`. [Handler validity](docs/handlers/HandlerValidity.md).
A separate [capture-retention theorem](docs/handlers/HandlerCapture.md) now covers every
successful dispatcher step and arbitrary finite executions: stored mux captures
cannot disappear or change. [Unique tracked ownership](docs/handlers/HandlerUniqueOwnership.md)
is also preserved by every successful action and arbitrary finite executions.

## Implemented behavior

- Distinct identity types; abstract address family/host/port; exact local/remote
  keys and unknown-local reservation keys.
- Source CM state constructors with separate handler and handle references.
- Nested remote/local map bindings separate from the mutable entry heap.
- Caller-owned map take, put and exception restoration; captured-entry writes
  can occur while the global map is taken.
- Source inbound-count projection and a separate hard-limit transaction.
- Fresh allocation, reserved/unnegotiated overwrite retaining entry identity,
  established-entry rejection, and fresh replacement of terminating/terminated
  entries.
- Separate promise allocation, entry commit, handler-fork record, map publication,
  post-publication counter read, and handshake-wait boundary.
- Rejection and modeled synchronous fork failure restore the map before closing
  the accepted socket. Previously committed entry writes are retained.

The handshake consumer additionally implements:

- Non-consuming promise reads, separate from the entry-update transaction.
- Every CM-state branch of the successful-result transaction, including explicit
  impossible-state outcomes and terminating/terminated disconnections.
- Error/query cleanup in one map-and-entry transaction, guarded by captured/current
  entry identity; a replacement binding and the old entry are both left untouched.
- A separate counter read followed by bounded IG notification in responder mode.
  The source queue depth is 100; a full queue retries. IG batch selection drains it atomically.
- Explicit return continuations, with no automatic server closure or child cleanup.

```mermaid
flowchart LR
  A[Admission prefix] --> W[Await handshake]
  H[Abstract handler publication] --> P[(Promise result)]
  P --> W
  W --> R[Read and capture result]
  R --> S[Success: captured-entry STM]
  R --> E[Error/query: map-and-entry STM]
  S --> X[Impossible-state boundary]
  S --> C[Counter read: requires full map]
  E --> C
  C --> Q[Connected responder: bounded IG queue]
  C --> D[Disconnected or no responder]
  Q --> T[CM return boundary]
  D --> T
```

The cleanup slice preserves these source boundaries:

```mermaid
flowchart LR
  E[Abstract handler exit] --> T[Take map]
  T --> S[Entry STM and proposed map]
  S --> C[Close socket while map held]
  C --> P[Publish proposed map]
  C --> R[Close failure: restore saved map]
  R --> X[Cleanup exception boundary]
  P --> N[Ordinary path: counter read]
  P --> W[Terminating path: TIME_WAIT]
  W --> F[Expiry or interruption: finally STM]
  F --> N
  N --> D[Cleanup completion]
```

- Every entry-state constructor has a cleanup decision. Ordinary states become
  `Terminated Nothing`; already-terminated entries retain their stored error;
  terminating entries defer the write and purge until TIME_WAIT finishes.
- Map deletion checks **entry identity**. The captured entry can still be written
  when the map has a different replacement entry. Changing only its worker field
  does not change entry identity.
- The first heap write commits before socket close and map publication. A modeled
  close failure restores the saved map, retaining that write. Socket status becomes
  `closeUncertain`: a throwing close does not establish that the socket is closed.
- The finalizer's entry write and identity-guarded deletion are one STM operation.
  It uses the state captured before waiting. A taken map blocks the whole commit.
- TIME_WAIT expiry and interruption are explicit untimed environment events.
  Interruption still runs the finalizer and counter read before propagating its error.
- Cleanup neither fills a handshake promise nor removes its stored result. Once
  cleanup begins, the abstract publication boundary rejects later body publication.

`State` contains the CM resources and shared queue; `Configuration` additionally
contains the IG runtime. `OutboundMachine` embeds it, and `Subsystem` adds OG,
peer-action and job state; transport and general supervision remain outside scope. Worker
IDs supplied for the future handler are symbolic references for the source's lazy
`mfix` reference; recording the fork is separate from running the child. Handler
body execution, handle/mux allocation, and evaluation of unresolved lazy references
after a failed fork are outside these slices, so fork-failure witnesses are not source-bug claims.

## Properties and witnesses

The general map-lock lemmas show that a taken map cannot be taken again, a
non-owner cannot put it, successful restoration preserves the current entry heap,
and a captured-entry write preserves map ownership. These are safety statements
about the primitives, not eventual-release or whole-system invariants.

Executable witnesses check admission through handshake wait, handler reference
publication, overwrite versus replacement, survival of old entries, exact-key
lookup without unknown-local fallback, established rejection, hard-limit rejection,
map-only restoration after a committed overwrite, and two callers retaining their
separate bindings. A second caller can block the first caller's counter read after
publication; this boundary is retained explicitly.

`Negative/HeapRollback.agda` intentionally restores the old heap as well as the
map and proves that it disagrees with correct restoration after a committed write.
It is a typechecking counterexample to a modeling shortcut, not a code defect.
`Negative/StaleHandshake.agda` similarly refutes deleting a replacement connection
by key alone when processing an old handshake result.

`MapReferences` expresses lookup validity through both levels of the connection
map, including unknown-local reservations. General lemmas show that entry overwrite
preserves all existing references, and every successful-result decision preserves
the map cell and any previously valid map references. The separate
[`SubsystemMapReferences`](Properties/SubsystemMapReferences.agda) invariant now
checks current, saved, and prospective maps structurally across all finite
combined-subsystem executions, including shadowed bindings. Its initial premise
also certifies entries awaiting admission publication; it implies the unchanged
`CounterStateValid` predicate. See the
[proof scope and negative controls](docs/lifecycle/Outbound.md#entry-references-in-current-saved-and-prospective-maps).
Broader handler/runtime
validity remains open.

Handshake witnesses cover normal admission-to-return, early publication before the
map is restored, non-consuming reads, duplicate-write exception outcomes, successful
entry commit under a competing map lock, blocked counters/error commits, source
error classification, full notification queues, and self-connection branches.
Replacement and self-connection state injections are **branch fixtures**, not
whole-source reachable race witnesses. The outbound-idle fixture preserves the
source distinction between the old flow stored in the entry and the negotiated flow
reported to IG. No source bug is claimed.

Cleanup witnesses compose with admission and result consumption to cover competing
map ownership, close-before-publication, both sides of the cleanup/result race,
interrupted TIME_WAIT, and failed-close restoration. Direct fixtures test replacement
entry protection, same-entry worker changes, and the captured-state decision after
another actor changes an entry. These injections are not source-reachability claims.
`Negative/CleanupAtomicity.agda` refutes exposing the finalizer's entry write before
it can acquire the map. General lemmas establish identity-guarded purge, preservation
of the map cell and existing references during selection, and atomic blocking of
the finalizer. None proves eventual completion.

## Counter validity before interpreting refusals

[Properties/Counters.agda](Properties/Counters.agda) proves that
`countIncoming heap map` succeeds exactly when every stored map binding refers
to an existing heap entry. The structural predicate `CounterReferences` includes
both map levels and unknown-local keys. It implies the earlier lookup-based
`MapReferences` property and is preserved by entry updates. At an admission
`countPublished` continuation, a valid full map enables the counter step; a taken
map blocks it. Worker lookup remains a separate premise of the dispatcher.

[Properties/CounterState.agda](Properties/CounterState.agda) collects the full map,
admission leases, cleanup leases, and proposed cleanup maps. `CounterStateValid`
checks all these maps against the current heap, including while the global map
is taken. It is a reference-validity obligation, **not** a whole-state validity or
machine-preservation theorem. Unique keys, fresh supplies, ownership, other
references, and reachability still need separate obligations.

[Negative/CounterValidity.agda](Negative/CounterValidity.agda) checks initial,
handshake-wait, committed-result, cleanup and map-held snapshots. Its malformed
fixtures demonstrate two distinct hazards: a duplicate remote key can hide a
bucket from lookup while counter traversal still visits it; and a dangling
reference can produce a raw CSP singleton refusal even with a full map. A dangling
saved map is also rejected when the global cell is taken. These are negative
controls for model validity, not reachable source defects or global deadlocks.

## Store uniqueness and allocation freshness

[Properties/Stores.agda](Properties/Stores.agda) uses the standard library's
`AllPairs` to express unique store keys. Local `put` and `delete` preserve this
property and predicates on retained keys/values. Under uniqueness, properties of
all successful lookups hold for every stored binding.

[Properties/MapUniqueness.agda](Properties/MapUniqueness.agda) requires unique
remote keys and unique local keys in each bucket. Both `insertLocal` and
`deleteConnection` preserve this nested property. With it, the earlier
`MapReferences` predicate implies `CounterReferences`, closing the gap exposed
by the shadowed-bucket counterexample. Distinct keys may still alias an entry;
key uniqueness is not unique ownership of heap entries.

[Properties/Freshness.agda](Properties/Freshness.agda) bounds every stored ID's
serial strictly below the next supply. This proves the next ID is absent, and
allocation followed by supply increment preserves the bound. Applied to
`freshInbound`, unique heap keys and this bound guarantee a successful allocation
whose heap remains unique and bounded. The generic lemmas apply to typed ID
stores. The reachable allocation-bound proof below covers promise allocation and
the complete current dispatcher; uniqueness of other stores remains separate.

[Properties/SubsystemMapUnique.agda](Properties/SubsystemMapUnique.agda) now
preserves nested-map uniqueness through every successful subsystem action and
arbitrary finite executions. Its initial premise covers the current full map,
every saved lease map, and cleanup's prospective output maps. It adds no
ownership, allocation-bound, or unique worker-store premise. The
[map-uniqueness report](docs/lifecycle/Outbound.md#current-saved-and-prospective-map-uniqueness)
describes the component proofs and counterexamples to weaker premises;
[Negative/SubsystemMapUnique.agda](Negative/SubsystemMapUnique.agda) checks both
malformed-map controls and existing lifecycle/race/failure paths. This is distinct
from unique entry aliases, valid map references, or unique keys in other stores.

[Negative/Freshness.agda](Negative/Freshness.agda) checks a unique heap containing
a future ID: the current ID is unused and one allocation succeeds, but the next
allocation collides. This rejects next-ID absence as a sufficient inductive
invariant. It also checks the maintained singleton map/heap premises and proves
the shadowed-map fixture violates uniqueness. These are model-validity controls,
not source defect claims.

## Reachable allocation bounds

[Properties/SupplyBounds.agda](Properties/SupplyBounds.agda) defines `SupplyBounds`:
every heap entry ID is strictly below `nextEntry`, and every allocated promise ID
is strictly below `nextPromise`. It proves that guarded entry updates preserve the
bound, fresh allocation advances it, and prepending a newly allocated promise
preserves the incremented promise bound.

[Properties/SupplyInvariant.agda](Properties/SupplyInvariant.agda) proves
preservation by **every `Machine.advance` action**, arbitrary finite executions,
and successful replay. It uses the
[admission](Properties/SupplyAdmission.agda),
[cleanup](Properties/SupplyCleanup.agda), and
[handshake](Properties/SupplyHandshake.agda) rule-family proofs. The only state
premise is initial `SupplyBounds`; ownership, unique keys and reference validity
are not assumed. Each potentially writing entry operation uses its actual
successful lookup, including cleanup selection, error-result handling and
TIME_WAIT finalization.

[CSP/SupplyInvariant.agda](CSP/SupplyInvariant.agda) transfers the invariant to
arbitrary finite raw CSP executions/traces, recovering bounded machine endpoints
without assuming renderer injectivity.
[Scenarios/SupplyInvariant.agda](Scenarios/SupplyInvariant.agda) establishes it
from the accepted-socket start, checks the existing race, lock and duplicate-write
paths, and proves both next IDs unused at every reachable state. The earlier
future-entry collision fixture is unreachable from that start.

These bounds concern entry and allocated-promise identities only. They do not
exclude duplicates already present in an arbitrary initial store/list, validate
references, bound worker/handle IDs, impose finite explorer capacities, or prove
whole-state validity or source correspondence. Remaining store-uniqueness and
reference-preservation obligations are separate.

## Exclusive map ownership

[Properties/Ownership.agda](Properties/Ownership.agda) collects lease claims from
all stored admission and cleanup continuations. `Ownership` requires no claim
when the map is full, and exactly one claim when it is taken. That claimant's
worker must equal both the map owner and the captured lease owner. This rejects
orphaned locks, duplicate claims (even for the same worker), and stale leases
retained after publication. It does not certify saved-map contents, socket
ownership, fresh IDs, or other references.

[Properties/OwnershipSteps.agda](Properties/OwnershipSteps.agda) proves preservation
through the **actual `Machine.advance` dispatcher** for `closeHandlerSocket` and
`failSocketClose`. These operations change socket status and cleanup continuation
while retaining the same lease. The proof handles handler/continuation lookup and
all disabled phase combinations, rather than assuming the intended branch ran.
The projection lemma works for the local store's first-match update; it does not
need unique store keys.

[Properties/OwnershipCensus.agda](Properties/OwnershipCensus.agda) proves the
list-context facts for adding a claim to an empty census and removing the sole
claim from a singleton census. [OwnershipMapSteps](Properties/OwnershipMapSteps.agda)
uses them for admission and cleanup continuation changes and the actual CM
`takeMap`/`putMap` outcomes. No uniqueness premise is added to these ownership
proofs; reference validity and store uniqueness remain separate obligations.

[Properties/OwnershipMapDispatcher.agda](Properties/OwnershipMapDispatcher.agda)
covers the six map-changing action families through `Machine.advance`: admission
`take`, `putMapBack`, `restore`, and cleanup `takeCleanupMap`, `publishCleanupMap`,
`restoreCleanupMap`. Coverage includes hard-limit publication, forbidden/fork-failed
restoration, and both counter and TIME_WAIT publication tails. Disabled phase
combinations are inverted explicitly.

[Properties/OwnershipInvariant.agda](Properties/OwnershipInvariant.agda) now
proves `advance-preserves` for **every action** of the current dispatcher, followed
by `exec-preserves` for arbitrary finite executions and `replay-preserves` for
successful replay. Its sole state premise is `Ownership` of the initial world;
there is no restriction to a selected action set or schedule. Supporting modules
[OwnershipNeutral](Properties/OwnershipNeutral.agda),
[OwnershipAdmission](Properties/OwnershipAdmission.agda),
[OwnershipCleanup](Properties/OwnershipCleanup.agda), and
[OwnershipHandshake](Properties/OwnershipHandshake.agda) cover the remaining
branches. Handler publication/exit retain their existing abstract-boundary semantics.

[Properties/SubsystemOwnership.agda](Properties/SubsystemOwnership.agda) now
extends the same ownership proposition to all outbound/OG subsystem actions and
arbitrary finite interleavings. It reuses the inbound proof and adds outbound
acquisition/release, peer-job, and subsystem lifts. No capture-validity or supply
premise is required. [The outbound report](docs/lifecycle/Outbound.md#combined-exclusive-map-ownership)
records the exact component statements, held-map interleaving fixture, four
malformed-state exclusions, and validation. Saved-map validity, socket ownership,
and map uniqueness remain separate.

[CSP/Ownership.agda](CSP/Ownership.agda) retains the narrower action-family lemmas.
[CSP/OwnershipInvariant.agda](CSP/OwnershipInvariant.agda) transfers the complete
invariant to arbitrary finite raw CSP executions and traces. It recovers an owned
machine endpoint and a corresponding action sequence, without assuming that the
renderer is injective. These are safety statements about the current partial
machine. They do not prove eventual release, whole-state validity, source
refinement, or hidden-process liveness/divergence freedom.

[Negative/Ownership.agda](Negative/Ownership.agda) checks initial and handshake-wait
snapshots and both socket-close outcomes. Its negative controls reject a taken map
without a claimant, a full map with a retained lease, duplicate claimants, and a
mismatched lease owner. These are malformed-fixture controls, not source defects.
[Scenarios/MapOwnership.agda](Scenarios/MapOwnership.agda) checks enabled steps
and ownership at both endpoints for each map action, including hard-limit,
forbidden, fork-failure, TIME_WAIT and failed-close restoration branches. These
are local snapshots; source reachability is not established.
[Scenarios/OwnershipInvariant.agda](Scenarios/OwnershipInvariant.agda) instantiates
the invariant at the accepted-socket start state for every finite execution. It
applies to the two existing cleanup/result race paths, the map-lock refusal path,
and the duplicate-publication path. The four malformed ownership fixtures are
proved unreachable from that start state for every finite action sequence. This
is model unreachability, not a claim about Haskell source reachability or equality
of rendered processes.

## Scope and fixture assumptions

- The network source pin is
  `2f1c154f248659b89523d5679ca532f442e7ed2a`, from consensus
  `2e44d98a843168ba3b189e305820b79943ac7d1e` (since 9 November 2026). Earlier
  results keep `96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d` /
  `585a86117618ff86d7d5b541f9d23b03356d4c3a`.
- Fixtures have unique store keys, valid entry references, fresh identity supplies,
  distinct admission/child workers, and accepted sockets associated with their
  callers. The current witnesses meet these conditions; a general preservation
  invariant for the future combined machine is not proved.
- Association stores model exact lookup/update. Outbound acquisition now validates
  remote-bucket selection and reservation priority; concrete PRNG replay remains
  abstract. Source-sensitive peer/protocol traversals use explicit ordering.
- Addresses and exceptions have abstract carriers. Concrete source replay must
  instantiate valid addresses and admissible errors.
- `Machine.advance` dispatches admission, handshake, cleanup and IG/mux/tracer steps,
  with responder mode fixed in its configuration. The CSP process directly uses
  this dispatcher. The raw view exposes diagnostic scheduling labels; a separate
  view hides selected internal operations using the library's CSP operator.
  `publishBoundary` assumes the recorded child has reached `writePromise`; supplied
  handles and error classifications must be admissible source outcomes. Its success
  payload does not allocate or validate a mux/control bundle. It explicitly reports
  duplicate-write exceptions; neither those exceptions nor impossible-state outcomes
  have unwinding rules yet. It does not model `forcePromise`.
- For untracked handlers, `beginCleanupBoundary` assumes the body has exited.
  [Tracked handlers](docs/handlers/HandlerLifecycle.md) derive cleanup entry through the async
  cancellation path, with pool-join and buffer-unwind completion inputs.
  [Normal and selected synchronous exits](docs/handlers/HandlerOutcomes.md) also enter cleanup;
  concrete rethrow-policy evaluation remains an input;
  `cleanupDone cleanupNormal` describes the finalizer, not successful body execution.
  Ordinary tracing is assumed total/nonblocking; counter-read transactions remain
  explicit. Close outcomes are supplied by the environment. General IO
  exceptions, asynchronous delivery outside the modeled release/IG-exit/TIME_WAIT boundaries, and masking semantics are
  still outside the model. The cleanup continuation and lease must match the worker.
- IG startup outcomes follow installed mux/protocol state. Handle allocation,
  on-demand traffic, job outcomes and shutdown completion remain explicit
  boundaries; see [IGRegistration.md](docs/lifecycle/IGRegistration.md). `CommitRemote` uses
  [inbound release](docs/lifecycle/InboundRelease.md); [promotion/demotion](docs/lifecycle/RemoteState.md)
  preserve assertion/counter ordering and separate idle-timer allocation.
  Over-limit promotion executes the diffusion pruning policy with abstract random
  score inputs and explicit cancellation delivery. Opt-in tracked handlers
  connect that delivery to mux failure tracing and finalization.
- Complete handler body execution, OG discovery/root/ledger/churn policies, continuous-time scheduling, general
  asynchronous exception delivery/unwinding, server handling of CM returns, and
  accept-loop rate limiting remain absent. No enabled-step completeness,
  source refinement, deadlock, divergence, or liveness claim follows from it.
- `nothing` from a wrong-phase attempt means that attempt is unavailable. Helpers
  can also reject malformed fixture references/supplies; such results must not be
  interpreted as source blocking. The later explorer needs explicit validity and
  cutoff handling before reporting deadlocks.
- No capacity bounds are imposed on semantic identity allocation here. The finite
  explorer and cutoff handling described in the design are not implemented.
- Raw step/finite-trace correspondence is proved between the machine and its
  `PTree` rendering. This is not source correspondence or equivalence with a
  separate parallel architecture. This layer supplies no exporter, FDR search or
  hidden-process divergence proof. Finite [Haskell replays](SourceReplay/README.md)
  are recorded separately and do not establish source correspondence. G2 acceptance
  for the selected finite source-configured profile is recorded in increment 96.
- `CSP.Scope` reports selected incomplete continuations without adding tick or
  self-loop events. An empty offer set in this partial process is not evidence of
  a source deadlock. Absence of a scope diagnostic does not establish completeness.

## Validation

Run from the library root with Agda 2.8.0, one process at a time:

```sh
agda ConnectionManagement/State.agda
agda ConnectionManagement/Rules/Server.agda
agda ConnectionManagement/Scenarios/Admission.agda
agda ConnectionManagement/Negative/HeapRollback.agda
agda ConnectionManagement/Negative/StaleHandshake.agda
agda ConnectionManagement/Negative/CleanupAtomicity.agda
agda ConnectionManagement/Negative/CounterValidity.agda +RTS -M2G -RTS
agda ConnectionManagement/Negative/Freshness.agda +RTS -M2G -RTS
agda ConnectionManagement/Negative/Ownership.agda +RTS -M2G -RTS
agda ConnectionManagement/Scenarios/MapOwnership.agda +RTS -M2G -RTS
agda ConnectionManagement/Scenarios/OwnershipInvariant.agda +RTS -M2G -RTS
agda ConnectionManagement/Scenarios/SupplyInvariant.agda +RTS -M2G -RTS
agda ConnectionManagement/Scenarios/IGBatch.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/IGRegistration.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/IGRuntime.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/InboundRelease.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/RemoteState.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/Pruning.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/HandlerLifecycle.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/HandlerOutcomes.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/HandlerValidity.agda +RTS -M2G -RTS
agda ConnectionManagement/Negative/HandlerValidity.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/HandlerCapture.agda +RTS -M2G -RTS
agda ConnectionManagement/Negative/HandlerCapture.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/HandlerUniqueOwnership.agda +RTS -M2G -RTS
agda ConnectionManagement/Negative/HandlerUniqueOwnership.agda +RTS -M2G -RTS
agda ConnectionManagement/CSP/Scenarios.agda +RTS -M2G -RTS
```

The negative-control endpoints import the admission/handshake witnesses and local
properties transitively, including cleanup. The new modules preserve
`--guardedness` and contain no
postulates, holes or unsafe termination pragmas. This describes the local sources,
not a term-level audit of external dependencies. No existing network or historical
model was changed, and no heavy network proof rebuild is required.

Next: extend validity/invariant coverage to the combined outbound/OG dispatcher
and replay the source candidates described in [Outbound.md](docs/lifecycle/Outbound.md). Retain
existing structural invariants as regression checks for their original dispatcher. Full runtime validity, bounded exploration and
source replay remain required before interpreting candidates as source defects.

Reference-chain preservation now covers arbitrary finite sequences of handler
lifecycle actions, including a raw CSP trace lift. See [Handler references](docs/handlers/HandlerReferences.md)
for the exact premises, creation negative controls, and remaining dispatcher coverage.

`CSP/HandlerAttachment.agda` and `Negative/HandlerAttachment.agda` add conditional
creation at attachment and show why its resource/coherence premises are needed.
The premises are not yet invariants of all allocation/publication executions.

`CSP/HandlerBoundaries.agda` extends reference preservation and conditional
creation to raw traces interleaving lifecycle, publication and handler exit.
`CSP/HandlerCleanup.agda` further adds all cleanup steps, including socket-close
failure, map restoration and interrupted TIME_WAIT. Reference existence survives
closure and CM map removal; global runtime validity remains a separate obligation.

`CSP/HandlerManagement.agda` also covers inbound release and remote operations,
including scored pruning and cancellation delivery. `HandlerIGBoundary` now adds
IG decision publication and fresh handle/mux installation to the same theorem.
The extensions below complete coverage of the implemented dispatcher.
See the action coverage table in the handler reference documentation.

`HandlerIGStartup` adds responder startup/restart and the failed-start stop
request, including partial bundle failure. `HandlerIGMux` adds monitor, job and
tracer execution, including error outcomes and blocking negative controls.
`HandlerIGLoop` covers the remaining event-loop operations, and `HandlerIG`
combines all IG actions into an exhaustive reference-preservation theorem and
raw CSP trace lift. It requires an existing tracked chain, but no IG action
coverage certificate. `HandlerAdmission` and `HandlerHandshake` now cover Server
admission and handshake consumers. [`HandlerAll`](CSP/HandlerAll.agda) lifts preservation to arbitrary finite raw dispatcher traces and
conditional attachment followed by any suffix. This is existing-reference safety,
not full runtime validity or source completeness.


[`HandlerEstablishment`](CSP/HandlerEstablishment.agda) derives a new tracked chain through
selection/fork, matched installation, publication and attachment, then preserves
it through any dispatcher suffix. The caller need not provide the earlier
`CreationPremises`; resource evidence is derived from selection/fork in the
concrete witness. A negative CSP trace installs the wrong key and still attaches,
proving that arbitrary abstract boundary inputs cannot guarantee coherence.
See [the reference-safety analysis](docs/handlers/HandlerReferences.md) for the exact scope and remaining source-boundary obligation.

[`HandlerInterference`](CSP/HandlerInterference.agda) carries resource, prepared-handle and
published-chain evidence across parent map publication/counter reads and all
handshake-consumer actions before attachment. The raw CSP theorem permits these
interleavings around result publication and retains arbitrary suffixes after
attachment. Coverage is explicit; preserved evidence does not guarantee that
publication or attachment remains enabled.

[`HandlerRuntimeInterference`](CSP/HandlerRuntimeInterference.agda) extends that alphabet with all ten
mux monitor/job/tracer forms, handler exit and every cleanup action. Shared
retention proofs keep the earlier chain APIs intact. Pre-attachment evidence
survives socket closure, map removal and mux stopping, while negative CSP checks
exclude publication after cleanup and attachment to a stopped mux. The next layer below adds IG
startup and loop actions; fresh installation and decision publication remain pending.

[`HandlerIGInterference`](CSP/HandlerIGInterference.agda) extends pre-attachment runtime interference
with all ten IG loop actions and all three startup/restart actions. It transports
preparation through registration and responder execution, and through a local
partial-start failure fixture. Its negative control rejects a stale clock sample
after batch completion. Fresh installation and decision publication remain outside
this pre-attachment alphabet; the existing tracked-chain theorem still covers them.

[`HandlerAllIGInterference`](CSP/HandlerAllIGInterference.agda) adds fresh installation and decision
publication, completing pre-attachment coverage of all 25 current IG action forms.
It uses preservation of old handle lookups so tables may grow; the earlier
handle-table equality API remains unchanged. CSP witnesses cover fresh insertion
before original publication/attachment and a local decision removing membership.
Negative controls reject occupied IDs and repeated out-of-phase publication.
Other dispatcher families and source correspondence remain separate obligations.

[`HandlerGovernorInterference`](CSP/HandlerGovernorInterference.agda) further covers all release and remote-state
actions before attachment, including scored pruning. Shared effects preserve
resource identities through atomic entry edits and retain the IG engine. CSP
witnesses transport preparation through release, promotion and local pruning
fixtures; negative controls retain cancellation, phase and generation guards.
The following layer adds lifecycle interference; admission and publication remain.

[`HandlerLifecycleInterference`](CSP/HandlerLifecycleInterference.agda) adds all handler lifecycle actions to
the governor-interference alphabet, using existing exhaustive mux-anchor proofs.
Preparation survives attachment, cancellation unwind and cleanup, including a
closed socket and removed map binding. It does not imply the handler stays
unattached or can attach again. Negative controls preserve join and unwind order.
The following layer adds the remaining admission and result-publication actions.

[`HandlerDispatcherInterference`](CSP/HandlerDispatcherInterference.agda) completes preservation across every
current dispatcher action, with no action-subset or lifecycle-frame premise.
Fresh handler/result writes retain older lookups; resources, preparation and
untracked chains survive arbitrary successful finite executions and raw CSP traces.
The second-admission witness runs without lifecycle frames, and negative controls
reject reused child IDs, result overwrites and retries after a writer fault.
This proves preservation of existing evidence, not coherent creation or progress.
The matched installation/publication source contract is the next obligation.

[Handle-origin contract](docs/handlers/HandlerOrigin.md) maps the pinned handler's shared mux,
application and agreed-options values to matched installation/publication inputs.
`HandlerOrigin` certifies the exact installed bundle and flow and retains them
across arbitrary dispatcher traces. A negative CSP witness installs unidirectional
flow but publishes duplex: attachment and reference coherence still succeed, while
the matching origin certificate is impossible. This is an open-boundary mismatch,
not a source bug or a Haskell refinement theorem.

[Executable origin monitor](docs/handlers/OriginMonitor.md) checks one selected worker/handle pair around
the unchanged dispatcher. It accepts the good establishment trace and rejects
key, flow, handle and ordering mismatches. Accepted allocation derives an origin
certificate given resource evidence, and every finite monitored CSP trace projects
to the open process. Multi-worker attribution, error profiles and source scheduling
constraints remain outside this first success profile.

`Properties/OriginMonitorInvariant` now certifies every ticket reached from a
fresh observation with initial worker resource evidence. Its CSP counterpart
retains the actual endpoint of every finite raw execution. A forged published
phase before allocation is proved unreachable; source identity attribution and
multi-worker coverage remain separate obligations.

[Explicit allocation attribution](docs/handlers/AttributedOrigin.md) adds a visible worker tag,
rejects raw allocation bypasses, and projects accepted traces into the existing
single-target monitor. The reachable invariant is preserved; the dynamic
registry below extends this boundary to multiple invocations.

[Dynamic invocation registry](docs/handlers/OriginRegistry.md) registers fresh worker/handle pairs
at allocation and checks every registered invocation. Accepted traces erase to
the open machine; per-allocation resource evidence establishes the all-entry
invariant. The two-worker fixture publishes in reverse order and rejects handle
swaps. `CSP/RegistryAdmission` now also derives both resource premises from
selection/fork traces starting at the accepted-socket fixture, preserving the
first ticket through the second admission. `Negative/RegistryAdmission` checks
swap and repeated-allocation refusals after those reachable prefixes.

`Properties/RegistryUnique` proves separate worker-ID and handle-ID uniqueness
for every finite execution from an empty registry, without resource premises.
Its CSP theorem retains the actual endpoint; generic duplicate-identity controls
exclude both worker and handle forgeries. Descriptor origin still needs the
separate per-allocation resource evidence.

`Properties/RegistryPublication` connects accepted successful publication to its
unique pending registry entry, matching handle/flow, published successor and
exact descriptor origin before and after the step. Its CSP theorem retains both
actual endpoints and the prefix resource premise. Both admission-derived
publications instantiate the theorem; repeated-success certificates are excluded.

`Properties/RegistryAttachment` connects a supported publication to successful
attachment across arbitrary accepted interleavings, retaining the exact ticket
mux in the lifecycle frame and preserving origin through the suffix. Its CSP
counterpart retains actual endpoints. The two-handler witness includes another
attachment during the delay and a CM read afterward; readiness is not inferred.

`Properties/RegistryCleanup` preserves an attachment certificate across every
successful dispatcher or registry continuation. A checked registry shutdown
witness ends with a failed mux, closed socket, terminated entry and removed map
binding while retaining the certificate. This local fixture is conditional; the
separate composition below supplies an admission-to-cleanup prefix.

`CSP/RegistryShutdown` now connects one allocation-first admission to IG
registration, inbound release and cleanup in a 45-action registry trace.
Its terminal attachment certificate comes from selection/fork and publication,
without a pre-seeded certificate. Full-prefix negative controls reject premature
exit and reattachment. Cancellation and timeout readiness remain explicit inputs.

`CSP/RegistryReturn` adds a 48-action admission-to-cleanup trace in which the
release caller returns and IG removes registration before pool closure. The
remaining tracer and cleanup steps are rechecked after unregistration; the
admission-derived attachment certificate survives. Negative controls separate
registration removal from handler exit and socket closure. The subsequent batch is checked below.

`CSP/RegistryBatch` extends that trace to 54 actions: IG drains the queued
mux-finished notification, skips its absent registration, and returns to the
batch boundary without another CM call. The identity certificate survives;
`Negative/RegistryBatch` rejects replay and checks the distinct queue, read and
batch-completion boundaries. This is a finite witness, not universal progress.

`CSP/RegistryRegisteredFinish` checks the complementary registered-event fixture:
IG captures the current mux, polls a stopped or failed status, then publishes
removal. Negative CSP controls reject ready/stopping polls and skipped polling.
This local fixture assumes an already-selected notification.
`CSP/RegistryProducer` now supplies a 57-action admission-derived producer and
registered-consumer trace, including actual startup-event consumption and CM
promotion. Its attachment certificate survives; `Negative/RegistryProducer`
checks notification order and the final registration/handler distinction.

[Outbound CM and OG](docs/lifecycle/Outbound.md) adds the shared `OutboundMachine` and
`Subsystem` dispatchers, their productive CSP renderings and trace inversion,
and a 146-action ordinary-peer establishment/activation/demotion/release witness.
The fixed-known-peer profile includes failure, timeout, monitoring and completion
rules; source replay and general combined invariants remain separate obligations.


[Source replay](SourceReplay/README.md) now reproduces the socket-open reservation
leak at the pinned CM interface, with a configuration-failure cleanup control.
`CSP/GovernorOpenFailure` separately checks the modeled OG backoff/retry consequence
in 64 actions; its negative endpoint excludes premature retry and duplicate
completion. The source governor retry path is now replayed with peer-state-actions and CM;
full diffusion supervision remains outside the replay.

`CSP/GovernorFailureLimit` extends that model trace to 211 actions: with a
configured failure limit of five, the sixth failure makes OG forget the peer
while CM retains the reservation. Its negative controls prove the fifth/sixth
boundary and reject further ordinary promotion and timer expiry from that
endpoint. This is a finite fixed-known-peer witness, not global deadlock.

Initialized call-thread capture soundness is proved by
`Properties.ServerPeers.CaptureIdentity.Frontend.initialized-soundness`: each
stored thread reference has a historical physical job with the call's captured
owner, mux, direction, protocol number and generation. The theorem derives
representation validity from initialization. Clean/error/restart acceptance and
an unbacked-reference control pass in the existing ServerPeers acceptance file.
This does not establish live ownership, physical completion or Async availability.
See [Supervision increment 33](docs/lifecycle/Supervision.md#thirty-third-increment-initialized-call-thread-capture-soundness)
for validation and scope.

`Properties.ServerPeersResults.Frontend.initialized-agreement` additionally backs
every committed initialized local cell with a current historical physical row
whose captured result and generation identity match the call. The generic proof
and consolidated clean/error/restart acceptance pass; controls reject missing
physical backing and a mismatched result. This does not infer body return,
publication or Async availability/outcome. See
[Supervision increment 34](docs/lifecycle/Supervision.md#thirty-fourth-increment-initialized-local-result-agreement)
for theorem scope, proof-layer performance repairs and validation.

`Properties.ServerPeersResults.Observations` extends this agreement to the PSA
read selectors and actual initialized poll/job-wait/monitor-wait events. Live
local reads carry the selected generation's physical result; Shutdown carries
an empty local cell and the actual non-ready mux status. Cached returned and
retired actions carry their exact published constant instead. Original run
membership survives protocol sorting and first/all/temperature selection.
Physical provenance for initialized cached constants is supplied by the cache
invariant below. See
[Supervision increment 35](docs/lifecycle/Supervision.md#thirty-fifth-increment-psa-observation-provenance)
for theorem scope and validation status.

`Properties.ServerPeersCache.Frontend.initialized-cache` backs every stored
actual/published result on initialized peers with a retained committed call.
`initialized-actual` and `initialized-published` join that witness to the exact
physical capture; `initialized-pick-local` covers both constant and live branches
of the reader certificates when the peer is the actual before-state peer.
Restart retains historical witnesses rather than identifying a constant with the
latest call. Initialization derives the invariant without a cache-coherence or
supply premise. All acceptance stays in `Negative/ServerPeers.agda`. See
[Supervision increment 36](docs/lifecycle/Supervision.md#thirty-sixth-increment-initialized-peer-cache-provenance)
for the theorem scope and validation evidence.

`initialized-physical-poll`, `initialized-physical-job-wait` and
`initialized-physical-monitor-wait` in the same cache proof layer retain the
actual reader gates and attach physical evidence to every observed result.
Local values carry historical captures; Shutdown carries the selected running
action, empty cell and actual non-ready mux status. Polls that do not select a
result make no synthetic completion claim. See
[Supervision increment 37](docs/lifecycle/Supervision.md#thirty-seventh-increment-physical-certificates-for-initialized-result-reads)
for the scope, acceptance controls and validation evidence.

`Properties.ServerPeersContinuations` adds initialized read-to-continuation
agreements. Successful hot waits and all-bundle continuations to release require
clean certified observations and retain their historical physical captures and exact peer
updates. Failed reads enter the captured failed/demotion continuation while
retaining physical state and pools. Inherited paths retain their real guarded
lower transition; clean observations alone are not a success or progress theorem.
See [Supervision increment 38](docs/lifecycle/Supervision.md#thirty-eighth-increment-read-to-continuation-safety)
for scope and validation.

The same continuation layer now derives the exact governor body-return update
and certifies actual completion publication to both source and pool ledgers.
Publication leaves the handle pending deregistration; Async availability remains
a later event. Certified monitor waits preserve physical monitor state, and
physical monitor return has its own `normalFinishing` boundary. Initialized
checks and premature-completion controls remain in ServerPeers.agda. See
[Supervision increment 39](docs/lifecycle/Supervision.md#thirty-ninth-increment-continuation-return-and-completion-publication).

Governor continuation certificates now also expose actual FIFO completion
selection, branch priority, monotone-time application and both assertion
outcomes. Application retains public state until its separate loop publication.
Timer cancellation and pool/monitor bookkeeping remain explicit. The initialized
path and conditional guard controls stay in ServerPeers.agda. See
[Supervision increment 40](docs/lifecycle/Supervision.md#fortieth-increment-governor-completion-selection-and-application).

`Properties.ServerPeersCompletions` derives initialized provenance for pending
and consumed governor completions, including an actual historical publication
and earlier modeled body return with exact job identity/work/outcome agreement.
The historical handle remains backed after consumption and later updates. A
readable queue with erased pool history is proved unreachable from initialization.
Acceptance remains in ServerPeers.agda. See
[Supervision increment 41](docs/lifecycle/Supervision.md#forty-first-increment-initialized-completion-provenance)
for proof scope, validation and the separate source-queue/body-ledger boundary.

`Properties.ServerPeersDeactivation` connects each initialized successfully
consumed deactivation completion to its exact original job's success history:
already Warm at entry, or an actual certified clean hot-result wait. The
before/after frames, work and physical result identities remain historical;
current peer status and protocol/Async completion are separate. Actual frontend
selectors derive the frame invariant without extra coherence or supply premises.
The initialized Warm-entry race and forged-control rejection stay in
ServerPeers.agda. See
[Supervision increment 42](docs/lifecycle/Supervision.md#forty-second-increment-initialized-deactivation-success-origins)
for theorem scope and validation status.

`Properties.ServerPeersClose` derives initialized close-job stage histories and
joins consumed success to its actual Cold observation. The successful-Cold wait
retains its route: Cold/Cooling entry, operation timeout, or certified clean
all-bundle results followed by CM release request and result collection.
Publication and physical/Async completion remain separate. The initialized
acceptance cases stay in ServerPeers.agda. See
[Supervision increment 43](docs/lifecycle/Supervision.md#forty-third-increment-initialized-close-and-release-success-histories)
for scope and current validation status.

`Properties.ServerPeersMonitorReturns` records the actual physical monitor exit
in an initialized finite frontend trace. Its captured thread and cause retain
normal return, handled-error return and cancellation unwind separately. Registry
removal and Async publication have their own enabled events and primitive pool
certificates; later execution retains the history. This is event-occurrence
provenance, not inversion of arbitrary terminal handle lookups or a guarantee
of eventual shutdown. Acceptance is consolidated in ServerPeers.agda. See
[Supervision increment 44](docs/lifecycle/Supervision.md#forty-fourth-increment-initialized-physical-monitor-exit-histories)
for the exact statements and validation status.

The [current supervision findings](docs/lifecycle/Supervision.md#current-composed-lifecycle-certificates)
consolidate increments 45–52, committed in `6878713`: initialized monitor
exit/removal/publication histories, ordered joins and snapshots, callback/CM
entry, and physical handler-result waits through the selected race suffixes.
See that topic's [open questions](docs/lifecycle/Supervision.md#open-questions-and-reconciled-status)
for the limits on handler provenance, admission quiescence and whole-system
shutdown; its dated increment sections retain the detailed acceptance evidence.

ChainSync/BlockFetch, TxSubmission2/KeepAlive, LeiosNotify/LeiosFetch and shared
registry/peer-resource lifecycle boundaries are reviewed in
[ProtocolContracts](docs/source/ProtocolContracts.md), with three captured-invocation kernels
and conditional physical mux-job adapters. [ConfiguredProtocols](ConfiguredProtocols.agda)
couples these batches to the [full initialized outbound witness](Negative/FullConfiguredWitness.agda);
[ConfiguredResponders](ConfiguredResponders.agda) couples server contracts to the
[full initialized inbound witness](Negative/InboundConfiguredWitness.agda) and
[OwnedCallers certificate](Negative/InboundConfiguredCallers.agda). Increment 96 closes
the selected-profile instantiation items in the [gate audit](docs/source/GateAudit.md), using
source-120 runs and a checked abstraction for all finite reached seed histories.

## Further modules and folders

Top-level modules and folders not introduced above:

| Module or folder | Role |
| --- | --- |
| [ConnectionOrder](ConnectionOrder.agda) | Source `ConnectionId` ordering: remote address before local, over the explicit family/host/port abstraction. |
| [IGTypes](IGTypes.agda) | Source IG `Event`/`Terminated` payloads and responder descriptors (temperature, start mode, run result); payload execution stays abstract. |
| [GovernorPool](GovernorPool.agda) | Governor-owned jobs coupled to the shared subsystem and actual CM caller unwind; one supervision scope only. |
| [PeerSupervision](PeerSupervision.agda) | Physical PSA monitor threads and outer Async scopes over the governor pool. |
| [ServerPeersRelays](ServerPeersRelays.agda) | Outer relays pool scope around the Server/PSA/governor composition; the runtime used by [Exploration](Exploration/README.md). |
| [ProtocolContracts](ProtocolContracts.agda) · [ProtocolContracts2](ProtocolContracts2.agda) · [ProtocolContracts3](ProtocolContracts3.agda) | Captured-invocation lifecycle kernels: ChainSync/BlockFetch; TxSubmission2/KeepAlive; LeiosNotify/LeiosFetch with the shared ChainSync client. See [ProtocolContracts.md](docs/source/ProtocolContracts.md). |
| [ProtocolContractJobs](ProtocolContractJobs.agda) · [ProtocolContractJobs2](ProtocolContractJobs2.agda) · [ProtocolContractJobs3](ProtocolContractJobs3.agda) | Conditional adapters binding each kernel's endpoints to captured physical mux jobs, checking protocol numbers (2/3, 4/8, 2/18/19) and directions on every use. |
| [SourceInputs/](SourceInputs/) | Increment 95/96 source inputs: [Negotiation](SourceInputs/Negotiation.agda) (selected V15 offers), [Policy](SourceInputs/Policy.agda) (source 5/120 profile; existing fixtures are reduced-60), [Ranking](SourceInputs/Ranking.agda), [PolicyHistory](SourceInputs/PolicyHistory.agda), [DiffusionSeeds](SourceInputs/DiffusionSeeds.agda), [SeededSchedule](SourceInputs/SeededSchedule.agda), [SeededConfigured](SourceInputs/SeededConfigured.agda), [SourcePolicyBoundaries](SourceInputs/SourcePolicyBoundaries.agda) and the [Schedule](SourceInputs/Schedule.agda) helper. [SourcePolicyOutbound](SourceInputs/SourcePolicyOutbound.agda) and [SourcePolicyInbound](SourceInputs/SourcePolicyInbound.agda) are the complete source-policy runs; their numbered parts recheck each original edge under the 5/120 profile. See the [gate audit](docs/source/GateAudit.md). |
| [Variants/](Variants/) | Design variants, excluded from the unrestricted source profile: [OwnedCallers](Variants/OwnedCallers.agda) (no raw foreign CM call starts), [ServerOwnedWorkers](Variants/ServerOwnedWorkers.agda) (own and join admission workers; insufficient, with counterexamples) and [ServerOwnedHandlers](Variants/ServerOwnedHandlers.agda) (adds a historical handler registry and second shutdown sweep). See the [design contract](docs/design/DesignContract.md) and [branch matrix](docs/source/BranchMatrix.md#later-design-variants-and-proof-only-additions). |
