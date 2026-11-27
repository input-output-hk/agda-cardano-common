# What the connection-management model establishes

For stable identifiers and their proof scopes, see the [CM-P catalogue](connection-management-csp-guarantees.md).

The [CSP guarantee tables](connection-management-csp-guarantees.md) bring together the baseline proofs, counterexamples, ownership variants, patched-main results and related governor wedge study through model commit `c24daa7`.

Summary reconciled 17 November 2026 against model commit `687463c`, the pinned
source and recorded replays through increment 100. See the
[issues summary](connection-management-identified-issues-summary.md) and
[branch disparity review and validation](connection-management-architecture-review-2026-11.md#11-model-source-and-proof-disparities).

## Model and source boundary

The model covers a selected CM/IG/OG/Server subsystem of network
`2f1c154f248659b89523d5679ca532f442e7ed2a`, pinned by consensus
`2e44d98a843168ba3b189e305820b79943ac7d1e`. The
[source ledger](../docs/source/SourceLedger.md) maps operations to that
revision and retains historical pins. Source mapping and selected implementation
replays connect the model to Haskell; there is no full Haskell refinement theorem.

```mermaid
flowchart TD
    Outer[Outer shutdown scopes and pool relays] --> Server[Server action scope]
    Outer --> OG[Outbound governor: jobs and peer monitors]
    Server --> Accept[Accept loop]
    Accept --> Workers[Admission workers]
    Server --> IG[Inbound governor]
    Workers --> CM[CM shared map and caller frames]
    OG --> CM
    IG --> CM
    CM --> Handlers[Handlers and handshake promises]
    Handlers --> Mux[Mux pools and protocol jobs]
    Mux --> IG
```

CM is shared state operated on callers' stacks, rather than a service thread.
The [architecture](../docs/design/DESIGN.md) separates connection entries,
sockets, promises, handlers, muxes and protocol invocations. IO map take/body/restore,
atomic STM commits, cancellation receipt, cleanup and physical Async results remain
distinct. Layered supervisors assemble these operations on one state; CSP and
exploration interpret the same dispatcher.

The reviewed `LocalLifecycle` profile starts after listener/governor setup, with
an empty CM, one listener and two ordinary known peers; targets are known 2,
established 2, active 1. Transport, protocol, tracer and application outcomes have
explicit contracts. Expirations are untimed inputs, even where sampled clock
values are retained. This is a subsystem profile, not a whole-node boot model.

## Source behaviours reproduced

| Coverage | Established result and evidence kind |
| --- | --- |
| Primitive operations ([CM-P-07](connection-management-csp-guarantees.md#cm-p-07) · [CM-P-16](connection-management-csp-guarantees.md#cm-p-16)) | **90/90 selected contracts** have executable rules and paired enabled/refusal controls: map leases/restoration, STM retry/rollback, fork/registration, promises, queues, results, masking, cancellation and timers. [Primitive matrix](../docs/source/PrimitiveMatrix.md); [increment 80](../docs/lifecycle/Supervision.md#eightieth-increment-g1-primitive-runtime-closure). This is model contract coverage, not equivalence of IO and IOSim. |
| Source branches ([CM-P-14](connection-management-csp-guarantees.md#cm-p-14)) | The inventory accounts for **99 rows: 67 implemented, 19 contracted, 13 excluded, zero missing**. “Contracted” retains a reviewed source-operation boundary; “excluded” contributes no behaviour claim. [Branch matrix](../docs/source/BranchMatrix.md), reconciled by [GateAudit](../docs/source/GateAudit.md). These counts are an inventory, not universal branch execution. |
| Configured bundles ([CM-P-17](connection-management-csp-guarantees.md#cm-p-17)) | Hot ChainSync/BlockFetch/TxSubmission2/LeiosNotify/LeiosFetch, empty warm, established KeepAlive; eager initiators and demand/grouped-Any responders. Coupled contracts preserve captured jobs, control reads, pipeline draining and shared-resource cleanup. [Protocol contracts](../docs/source/ProtocolContracts.md); [increments 88–94](../docs/lifecycle/Supervision.md#eighty-eighth-increment-g0-chainsync-blockfetch-and-registry-contracts). |
| Source-policy instantiation ([CM-P-18](connection-management-csp-guarantees.md#cm-p-18)) | Full outbound **381 contract inputs/322 frontend events** and inbound **246/208** runs use source retry/clearing values **5/120**, selected V15/version data and explicit Tx V2. [SourcePolicyOutbound](../SourceInputs/SourcePolicyOutbound.agda), [SourcePolicyInbound](../SourceInputs/SourcePolicyInbound.agda), `initialized-contracts`/`initialized-frontend`. [Increment 96](../docs/lifecycle/Supervision.md#ninety-sixth-increment-source-policy-profile-and-seed-history-abstraction) proves seed/split/comparator independence for the reached finite decision histories, including rollback/restarts. It fixes eligible sets, clocks/order and outcomes; it does not cover arbitrary selections or random distributions. |

The six G2 obligations have finite model witnesses. Each starts at the
initializer or fixture state of its named layer and uses supplied observations:

| Lifecycle | Witness and endpoint |
| --- | --- |
| Clean inbound ([CM-P-17](connection-management-csp-guarantees.md#cm-p-17)) | [InboundCleanLifecycle](../Negative/InboundCleanLifecycle.agda), 109 events; extended to six responders by [InboundConfiguredWitness](../Negative/InboundConfiguredWitness.agda). Protocols finish normally; handler cancellation at unmasked TIME_WAIT yields `asyncException 42`, with cleanup/result and IG unregistration. |
| Clean outbound ([CM-P-17](connection-management-csp-guarantees.md#cm-p-17)) | [OutboundCleanLifecycle](../Negative/OutboundCleanLifecycle.agda), 156 events; [FullConfiguredWitness](../Negative/FullConfiguredWitness.agda) extends through all six initiators, release, cleanup and Cold. The second selected establishment job remains registered but unentered. |
| Duplex reuse ([CM-P-19](connection-management-csp-guarantees.md#cm-p-19)) | [ServerPeers.Protocols](../Negative/ServerPeers.agda), `initialized-to-start`: actual admission, publication and IG registration precede outbound acquisition of the existing bearer, under `canInitiate`. |
| Handshake failure ([CM-P-19](connection-management-csp-guarantees.md#cm-p-19) · [CM-TD-01](../CM_Summary.md#cm-td-01)) | [SupervisedHandshakeFailure](../Negative/SupervisedHandshakeFailure.agda), `initialized-to-cleanup`: 40 events through observed deadline failure, promise publication, disconnected caller return, socket/map cleanup and handler result. |
| Successful hot demotion ([CM-P-20](connection-management-csp-guarantees.md#cm-p-20)) | [GovernorLifecycle](../CSP/GovernorLifecycle.agda), `path`, uses a reduced subsystem initializer with two pre-accepted admission callers. The separate [ServerPeersDeactivation](../Properties/ServerPeersDeactivation.agda) theorem `origin-success` takes successful deactivation provenance in an initialized supervised history and distinguishes actual clean hot-result waiting from entry already Warm. |
| Timeout/Cooling ([CM-P-20](connection-management-csp-guarantees.md#cm-p-20) · [CM-TD-07](../CM_Summary.md#cm-td-07)) | [TimeoutCoolingOwned](../Negative/TimeoutCoolingOwned.agda), `initialized-to-completion`: 145 events through PSA timeout, mux/pool shutdown, direct handler cleanup and monitor Cold. The production-caller path requires neither foreign CM release nor TIME_WAIT. |

For G3, [ConcurrentLifecycles](../Negative/ConcurrentLifecycles.agda)
certifies 294 events for two executing peers, including child-before-registration
and job/monitor interleavings. [OverlapInitialized](../Negative/OverlapInitialized.agda)
certifies 303 events with three same-key incarnations while another key remains
present; old TIME_WAIT finalizers preserve the newer bindings. Both histories
execute under OwnedCallers. [Increment 85](../docs/lifecycle/Supervision.md#eighty-fifth-increment-g3-initialized-concurrency-histories)
records controls and budgets. The overlap endpoint intentionally retains live
handlers; these are not exhaustive schedule or universal completion results.

Pinned-source controls also reproduce successful cleanup: configuration failure
after socket open closes the socket and removes the reservation; release with
spare capacity changes the connection to inbound-idle; self-pruning removes only
the selected connection. These are **finite actual-CM IOSim observations**, with
synthetic transport/handshake inputs, revalidated by
[M6](../SourceReplay/README.md#m6-revalidation-at-network-2f1c154-9-november-2026).
The same record reports production-handler publication/setup ordering and
LeiosDB write-await controls; the latter uses real SQLite rather than IOSim.
They validate selected operation contracts, not all source executions.

## Guarantees of the source-derived model

Each row states a model theorem, not an unconditional property of the pinned
Haskell implementation. “Every run” means every finite execution admitted by
the named layer and premises, without imposing explorer depth bounds.

| Guarantee | Premises, scope and theorem |
| --- | --- |
| Exclusive map ownership ([CM-P-07](connection-management-csp-guarantees.md#cm-p-07)) | Given initial `Ownership`, every machine step preserves exactly one matching lease claimant for a taken map, none for a full map: [OwnershipInvariant](../Properties/OwnershipInvariant.agda), `advance-preserves`. [SubsystemOwnership](../Properties/SubsystemOwnership.agda), `from-initial`, lifts this through initialized OG/CM execution. |
| Map/key uniqueness ([CM-P-08](connection-management-csp-guarantees.md#cm-p-08)) | Given valid initial maps, [SubsystemMapUnique](../Properties/SubsystemMapUnique.agda), `from-initial`, preserves map uniqueness through every subsystem execution. [OwnedFramesExecution](../Properties/OwnedFramesExecution.agda) and its runtime lift preserve caller-table and peer ownership/key invariants. These are distinct from arbitrary whole-store validity. |
| CM-I4c handler/reference validity ([CM-P-11](connection-management-csp-guarantees.md#cm-p-11)) | [LiveTrackerInitialized](../Properties/LiveTrackerInitialized.agda), `Frontend.from-initial`: every `Runs` state from successful `initialize (O.initial c₀) g` satisfies `FullValidity`, with no additional invariant/history premise. It combines physical resources/captures, phase/cleanup agreement, handle/mux/promise chains, failure snapshots, control/PC/ticket/job coverage, pool contents and saved-call ownership. [HandlerValidity](../docs/handlers/HandlerValidity.md) distinguishes this from legacy trace checks and the false unrestricted-initializer claim. |
| SI5 shutdown certificate ([CM-P-22](connection-management-csp-guarantees.md#cm-p-22)) | [ServerShutdownCoordinator](../Properties/ServerShutdownCoordinator.agda), `Protocols.complete`: successful initialization plus an outer run from initial relays to **finished relays** gives returned Server, closed peer pools/scopes, snapshot job results and joined relays; CM is closed with no unread snapshot entries. Its actual closing wrapper wait observed every collected handler result. [Increments 71–72](../docs/lifecycle/Supervision.md#seventy-first-increment-derived-shutdown-certificate-for-the-outer-composition-si5a). |
| Residue c1 ([CM-P-23](connection-management-csp-guarantees.md#cm-p-23)) | Same finished-outer-run premises: [IGPendingQuiet](../Properties/IGPendingQuiet.agda), `Protocols.ig-quiet`, gives exited/inactive IG with neither pending inbound-release nor remote CM call. |
| Restated residue c2 ([CM-P-23](connection-management-csp-guarantees.md#cm-p-23)) | Additionally initialize via `O.initial`: [ForeignFrames](../Properties/ForeignFrames.agda), `Protocols.foreign-frames`, proves any remaining acquire/release frame has no result and belongs to neither a peer job nor a monitor. Thus library-owned callers leave no such residue; foreign callers remain an explicit environment over-approximation. |

```mermaid
sequenceDiagram
    participant S as Server and outer scopes
    participant A as Accept loop
    participant I as IG
    participant C as CM
    participant H as Snapshot handlers
    Note over S: Peer jobs and monitors close and join
    S->>A: Stop and join accept scope
    S->>I: Cancel or observe exit, then join
    Note over I,C: c1: IG has no pending CM call
    S->>C: Begin snapshot shutdown
    C->>H: Cancel and collect physical results
    H-->>C: Results available at closing wait
    C-->>S: Coordinator closed, snapshot drained
    Note over S,H: Finished outer run: SI5 and restated c2
```

This shows the guarantee boundaries, not every winner's exact unwind order.
SI5 covers the collected snapshot, not all historical handlers or raw admission
workers. It is conditional on reaching the endpoint, not a termination theorem.

## Semantic and exploration guarantees

| Evidence | Exact guarantee |
| --- | --- |
| CSP correspondence ([CM-P-01](connection-management-csp-guarantees.md#cm-p-01) · [CM-P-02](connection-management-csp-guarantees.md#cm-p-02)) | [Supervised](../CSP/Supervised.agda) / [SupervisedInner](../CSP/SupervisedInner.agda): `step-intro`/`step-inv`, `trace-intro`/`trace-inv` relate actual dispatcher executions and raw process traces. [Dispatcher](../CSP/Dispatcher.agda), `refusal-exact`, equates stable refusal with disabled actions at every state; no initialization or finite-alphabet premise. This is representation correspondence, not Haskell refinement. |
| Bounded exploration ([CM-P-05](connection-management-csp-guarantees.md#cm-p-05)) | [Bounded](../Exploration/Bounded.agda), `enabled-sound`/`enabled-complete`, `reach-sound`/`reach-complete`: exact enabled edges and all runs within the declared finite alphabet, depth and visited-state allocation cutoff. Six witness-membership certificates use completeness rather than materializing six exhaustive searches. [Exploration scope](../Exploration/README.md) separates cutoff, alphabet exhaustion and deadlock. |
| Checked transport/shrinking ([CM-P-06](connection-management-csp-guarantees.md#cm-p-06)) | [Text](../Exploration/Text.agda), `round-trip`/`check-sound`, preserves actions and initialized endpoints; [Minimise](../Exploration/Minimise.agda), `reduction-sound`/`coarse-sound`, preserves execution and the same violation. Three certified reductions are 50→46, 85→82, 192→183 events; no global minimality claim. |

```mermaid
flowchart LR
    S[Pinned source] --> L[Ledger and matrices]
    L --> M[Executable model]
    M --> P[Proofs and initialized witnesses]
    P --> B[Bounded search and checked shrinking]
    B --> R[Selected IOSim operation replays]
```

The pipeline provides traceable evidence, not an automatic source-refinement proof.
[Replay records](../SourceReplay/README.md) retain operation
controls and classifications; the combined late Server race remains unconfirmed.

## Additional design guarantees and implementation evidence

The [design contract](../docs/design/DesignContract.md) adds owned callers,
retained admission workers joined **without cancellation**, and a historical
handler registry independent of the live map.

| Design evidence | Additional guarantee |
| --- | --- |
| Owned-callers proof ([CM-P-31](connection-management-csp-guarantees.md#cm-p-31)) | [OwnedCallers](../Properties/OwnedCallers.agda), `Protocols.no-frames`: explicit `O.initial` initialization and guarded variant execution to finished relays imply **no acquire/release frames**, the original c2. |
| Combined registry proof ([CM-P-32](connection-management-csp-guarantees.md#cm-p-32)) | [ServerOwnedHandlers](../Properties/ServerOwnedHandlers.agda): `no-late-admission`/`no-late-fork` give joined admission results and refuse admission take/fork at closingCM/returned boundaries. Under initialized variant execution to finished relays, `quiescence`/`historical-quiescence` give results for every physical handler, including earlier registry members; `si5` retains the original certificate. These are endpoint safety guarantees. |
| Haskell prototype | [Increment 100 replay](../SourceReplay/README.md#quiescent-shutdown-prototype-increment-100): the pinned prototype passes 18 IOSim checks, including five teardown routes, Server self-purge, rollback and POR (597 schedules/property within 20,000/20 bounds). Four positive quiescence assertions fail on pristine source. Four passing negative tests expose failed progress from blocked cleanup, unpublished promises and post-IG queue saturation. |

The Haskell worker joins occur inside the IG callback, and its historical
sweep follows exit from the map-based finalizer. The Agda variant gates CM
entry on worker joins and allows the sweep during CM shutdown. The patch relies
on caller scope, and a retained handle still accepts a post-return include.
[Model and prototype ordering](../docs/design/DesignContract.md#model-and-prototype-ordering).

No result proves eventual shutdown, deadlines, fairness or universal delivery.
Multiple listeners, arbitrary application bundles, deployment callback contracts,
full phase-C detachment coverage and source refinement remain outside acceptance.
The [issues summary](connection-management-identified-issues-summary.md) records
remaining defects, candidates and model corrections alongside these positive results.
