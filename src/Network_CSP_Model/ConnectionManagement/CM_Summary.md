# Connection-management model: what it establishes, what it found, and a shutdown design

## 1. Summary

- The project models the connection manager (CM), inbound governor (IG), outbound governor (OG), Server admission, and selected handler, mux and protocol lifecycles. It separates logical connection state from physical thread completion.
- Source mapping, model proofs, initialized examples, bounded exploration and Haskell replays provide complementary evidence. G0–G5 are met at their declared scopes; there is no full model-to-Haskell refinement theorem or universal progress result.
- Positive results cover primitive contracts, configured inbound/outbound lifecycles, concurrent incarnations, map ownership/uniqueness, handler-reference validity, and conditional shutdown certificates for collected handlers and owned callers.
- The pinned Haskell handshake timed out as configured. The supervised Agda model has two pre-completion deadlock witnesses and a hidden Cold poll loop. The main-based fork now repairs the failed-fork ordering behind one of those witnesses. [Timeout, deadlock, and livelock](#5-timeout-deadlock-and-livelock).
- Three older CM findings—retained reservations, incomplete over-limit release, and unpublished handshake results—were re-tested at [IntersectMBO/ouroboros-network](https://github.com/IntersectMBO/ouroboros-network) [`2f1c154f248659b89523d5679ca532f442e7ed2a`](https://github.com/IntersectMBO/ouroboros-network/tree/2f1c154f248659b89523d5679ca532f442e7ed2a). The older IG overlap wedge remains evidence at [`4b3ab7664f609a1aee0f0c24dcfcfd0ab899fc42`](https://github.com/IntersectMBO/ouroboros-network/tree/4b3ab7664f609a1aee0f0c24dcfcfd0ab899fc42), without re-testing at the current pin.
- A self-purged handler can outlive CM shutdown. A direct-CM replay observes the pending result after return, and a pristine full-Server control observes that shutdown did not wait. The combined late Server-worker/include race remains unconfirmed. The foreign-caller trace exposed a model ownership artefact.
- Recommend Server-owned admission workers joined without cancellation, plus a historical CM handler registry swept at shutdown, with CM callers confined to their owning scopes.
- The 16 November prototype supports conditional quiescence. Later fork changes recover from handler exit without publication and drain the notification queue after IG exit. Shutdown still depends on handler cleanup and callbacks finishing. [Shutdown design and prototype](#6-shutdown-design-recommendation-and-prototype).

## 2. What the model is

This is a source-derived, executable model for engineers investigating connection ownership, races and teardown. Its objective is both to find source problems and to explore a correct design. It is independent of the repository's broader network-medium proofs and the older standalone GovernorWedge study. Readers do not need Agda to use the evidence summaries or review the proposed patch.

CM is shared state operated on callers' stacks, rather than a service thread. The machine represents interleavings between CM operations, IG decisions, OG jobs and monitors, Server admission workers, handlers, handshake promises, mux pools and protocol invocations. A connection-map entry, socket, handler, mux and protocol job have separate identities and lifetimes. Taking/restoring the map, committing STM, publishing a promise, sending cancellation, receiving it, running cleanup and obtaining an actual Async result are separate events. This exposes assumptions that a connection-state diagram alone would hide.

The current source authorities are [IntersectMBO/ouroboros-network](https://github.com/IntersectMBO/ouroboros-network) at [**`2f1c154f248659b89523d5679ca532f442e7ed2a`**](https://github.com/IntersectMBO/ouroboros-network/tree/2f1c154f248659b89523d5679ca532f442e7ed2a) and [IntersectMBO/ouroboros-consensus](https://github.com/IntersectMBO/ouroboros-consensus) at [**`2e44d98a843168ba3b189e305820b79943ac7d1e`**](https://github.com/IntersectMBO/ouroboros-consensus/tree/2e44d98a843168ba3b189e305820b79943ac7d1e). These are fixed revisions, not today's upstream status. [SourceLedger](docs/source/SourceLedger.md) preserves historical pins and migration evidence. CM Core, IG, Server and JobPool are byte-identical between the historical CM pin of [IntersectMBO/ouroboros-network](https://github.com/IntersectMBO/ouroboros-network) [`96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d`](https://github.com/IntersectMBO/ouroboros-network/tree/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d) and the promoted [IntersectMBO/ouroboros-network](https://github.com/IntersectMBO/ouroboros-network) pin; byte comparison alone is not re-testing.

The reviewed `LocalLifecycle` profile starts after listener/governor setup: empty CM, one listener, two ordinary known peers, and known/established/active targets 2/2/1. These are scenario values. Peras, peer sharing, roots, discovery, churn and big-ledger policy are outside the profile. Transport, protocol, tracer and application outcomes have explicit contracts.

The [configured bundle][bundle] contains hot ChainSync, BlockFetch, TxSubmission2, LeiosNotify and LeiosFetch; warm is empty; established contains KeepAlive. Descriptor modes are demand-start for the hot group and grouped `StartOnDemandAny` for KeepAlive. Effective policy differs by direction: [initiator starts override descriptors with `StartEagerly`][start-init], while [IG responder starts retain descriptor modes][start-resp]. Duplex permits bearer reuse, not automatic execution of every callback. Payloads, drivers, DB readiness and private resources retain reviewed [protocol contracts](docs/source/ProtocolContracts.md).

### Evidence and gates

| Evidence kind | What to take from it |
| --- | --- |
| Source audit/mapping | Operations and exception boundaries located at a fixed revision; supplied contracts and exclusions remain visible. |
| Model proof | A guarantee for every execution admitted by the named model layer and premises. It does not by itself establish source fidelity. |
| Initialized finite witness | A concrete executable lifecycle or counterexample from the stated initializer; existence, not inevitable completion. |
| Bounded exploration and checked shrinking | Coverage within a declared alphabet and bounds; shrinking preserves execution and the same violation, without global minimality. |
| Implementation replay | Selected operations in pinned Haskell, under recorded schedules and supplied inputs; finite observations, not universal implementation guarantees. |

[GateAudit](docs/source/GateAudit.md) records acceptance as follows:

| Gate | Accepted scope |
| --- | --- |
| G0: domain/source mapping | Reviewed finite LocalLifecycle profile and explicit operation contracts. |
| G1: primitives | Selected map, STM, fork, promise, queue, timeout and cancellation contracts. |
| G2: combined lifecycle | Reviewed initialized finite lifecycles, including configured inbound/outbound bundles. |
| G3: concurrency | Initialized finite two-peer and same-key overlap histories. |
| G4: semantic bridge | Full raw supervised machine/process correspondence, including refusals of disabled actions. |
| G5: exploration/replay | Declared finite enumeration, checked exports/shrinking, and classified source-operation tests. |

The model takes timeout expirations as inputs. Policy fixtures can check stored deadlines against supplied clock samples. Wall-clock timing is established only for the measured implementation runs. Finite examples and searches establish neither fairness nor universal progress, delivery or deadlock freedom. G4 connects two representations of the model, not the model to Haskell. Selected one-listener scopes, initialization and callback contracts remain material limits. Full application behavior and arbitrary scheduling remain outside acceptance.

## 3. What it establishes

The [CM-P catalogue](reviews/connection-management-csp-guarantees.md) assigns a stable ID to each checked guarantee. The [detailed verified-properties summary](reviews/connection-management-verified-properties-summary.md) gives exact theorem names and premises.

### Reproduced behaviours

| Result | Evidence kind and premises |
| --- | --- |
| Primitive and branch coverage | Executable rules plus paired enabled/refusal controls cover 90/90 selected primitive contracts. The branch inventory has 99 rows: 67 implemented, 19 contracted, 13 excluded, zero missing. This accounts for reviewed boundaries; it is not universal branch execution or IO/IOSim equivalence. |
| Six lifecycle obligations | Finite witnesses cover clean inbound, clean outbound, duplex reuse, handshake failure/cleanup, successful hot demotion and timeout/Cooling/Cold. The reduced hot-demotion witness starts from a subsystem initializer with pre-accepted callers; the other supervised paths have their own initialization certificates. The configured extensions cover all six protocol numbers. The production timeout path uses mux shutdown and direct handler cleanup. |
| Concurrent connections | Initialized OwnedCallers histories cover two executing peers (294 events) and three same-key incarnations with another key present (303). Old TIME_WAIT finalizers preserve newer bindings. The overlap endpoint intentionally retains live handlers; it is not a shutdown result. |
| Source policy inputs | Configured inbound/outbound runs use retry/clearing values 5/120, selected V15 data and explicit Tx V2. Proofs establish seed/split/comparator independence only for reached finite decisions, fixing eligible sets, clocks/order and outcomes; they establish no probability distribution. |
| Successful source controls | Actual-CM IOSim replays confirm cleanup after post-open configuration failure, transition to inbound-idle with spare capacity, and self-pruning of only the selected connection. M6 revalidates these at the current pin using synthetic transport/handshake inputs. |

The [exploration record](Exploration/README.md) distinguishes exact enabled-edge and bounded-reachability proofs from running an exhaustive search. Completeness holds only within the declared finite alphabet, depth and allocation cutoff. Checked text transport preserves actions and initialized endpoints; checked reductions retain the late, self-purge and foreign violations while shortening 50→46, 85→82 and 192→183 events. These are model traces, not automatically Haskell replay scripts.

### Proved guarantees

| Guarantee | Evidence kind, premises and practical scope |
| --- | --- |
| Exclusive map ownership ([CM-P-07](reviews/connection-management-csp-guarantees.md#cm-p-07)) | Model invariant: starting with valid ownership, each step preserves one matching claimant for a taken map and none for a full map. An initialized OG/CM execution lift retains this guarantee. |
| Map/key uniqueness ([CM-P-08](reviews/connection-management-csp-guarantees.md#cm-p-08)) | Model invariants preserve uniqueness from valid initial maps; caller-table and peer/key ownership have separate execution proofs. This does not assert arbitrary whole-store validity. |
| Handler/reference validity, CM-I4c ([CM-P-11](reviews/connection-management-csp-guarantees.md#cm-p-11)) | Model theorem: every run from successful `initialize (O.initial c₀) g` satisfies `FullValidity`, without extra invariant/history premises. It covers physical resources/captures, phases, handle/mux/promise chains, failure snapshots, controls, jobs, pools and saved-call ownership. The unrestricted-initializer claim is false. |
| Shutdown certificate, SI5 ([CM-P-22](reviews/connection-management-csp-guarantees.md#cm-p-22)) | Model theorem: successful initialization and an outer run reaching finished relays imply returned Server, closed peer pools/scopes, snapshot job results and joined relays. CM is closed with its snapshot drained; the closing wait observed every collected handler result. It covers that snapshot, not every historical handler or raw admission worker. |
| Quiet IG and caller residue ([CM-P-23](reviews/connection-management-csp-guarantees.md#cm-p-23)) | Under the finished-outer-run premises, IG is exited/inactive with no pending inbound-release or remote CM call. With `O.initial`, any remaining acquire/release frame is foreign to peer jobs and monitors and has no result. This explains residue rather than certifying arbitrary external callers. |
| Process semantics ([CM-P-01](reviews/connection-management-csp-guarantees.md#cm-p-01) · [CM-P-02](reviews/connection-management-csp-guarantees.md#cm-p-02)) | Model correspondence relates dispatcher executions to raw process traces and equates stable refusal with disabled actions at every state, without initialization or finite-alphabet premises. It is not source refinement. |

The shutdown results are conditional on reaching their endpoints. They neither claim that every handler appears in the live map nor prove eventual return. The design variants in [section 6](#6-shutdown-design-recommendation-and-prototype) deliberately strengthen ownership and historical coverage beyond this source-derived snapshot certificate.

## 4. What it found

The [CM-I findings register](reviews/connection-management-identified-issues-summary.md) records the status and evidence for each finding. The failed replacement fork is covered in [section 5](#cm-td-03).

### Four earlier findings

| Finding | Revision and re-testing | Observation and source |
| --- | --- | --- |
| [CM-I-01](reviews/connection-management-identified-issues-summary.md#cm-i-01) Socket-open failure leaves a reservation | Established at [`96ee6e0`](https://github.com/IntersectMBO/ouroboros-network/tree/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d); re-tested at [`2f1c154`](https://github.com/IntersectMBO/ouroboros-network/tree/2f1c154f248659b89523d5679ca532f442e7ed2a) in M6. | Actual CM/IOSim injection makes `openToConnect` throw while `ReservedOutbound` remains. Subsequent acquisitions return `ConnectionExists`; integrated governor replay eventually forgets the peer while CM retains the reservation. See the [historical acquire path][open-old] and [current acquire path][open-current]. This is not a real OS-exhaustion/deployment test. |
| [CM-I-02](reviews/connection-management-identified-issues-summary.md#cm-i-02) Over-limit release reports success without completing the transition | Established at [`96ee6e0`](https://github.com/IntersectMBO/ouroboros-network/tree/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d); re-tested at [`2f1c154`](https://github.com/IntersectMBO/ouroboros-network/tree/2f1c154f248659b89523d5679ca532f442e7ed2a) in M6. | Actual CM API replay selects another connection for pruning. The surviving released connection stays `OutboundDup Ticking` instead of becoming inbound-idle. See the [historical over-limit branch][release-old] and [same branch at the current pin][release-current]. Spare-capacity and self-pruning controls distinguish the failure. |
| [CM-I-03](reviews/connection-management-identified-issues-summary.md#cm-i-03) Unpublished handshake result strands a caller | Established at [`96ee6e0`](https://github.com/IntersectMBO/ouroboros-network/tree/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d); CM and Server probes re-tested at [`2f1c154`](https://github.com/IntersectMBO/ouroboros-network/tree/2f1c154f248659b89523d5679ca532f442e7ed2a) in M6, using plain mux. | Injected faults after negotiation but before promise publication leave the caller waiting after handler completion and map cleanup. See [historical handler publication][publication-old], [current handler ordering][publication-current] and the [inbound promise read][promise-read]. Actual Server replay observes admission workers blocked after scope return. Deployment relevance depends on the injected faults. |
| [CM-I-04](reviews/connection-management-identified-issues-summary.md#cm-i-04) IG wedge from overlapping incarnations | Separate study at [`4b3ab76`](https://github.com/IntersectMBO/ouroboros-network/tree/4b3ab7664f609a1aee0f0c24dcfcfd0ab899fc42); **not re-tested at [`2f1c154`](https://github.com/IntersectMBO/ouroboros-network/tree/2f1c154f248659b89523d5679ca532f442e7ed2a)**. | A stale mux callback [looks up the current mux by connection key][wedge-callback], potentially selecting a newer live incarnation; the [IG completion path waits for it][wedge-wait]. Field observations, source analysis and checked model witnesses support this finding, rather than an M6 native replay. See [GovernorWedge scope and limits](../GovernorWedge/README.md#1-what-this-is). |

For the first three, [SourceReplay/M6](SourceReplay/README.md#m6-revalidation-at-network-2f1c154-9-november-2026) records exact controls and limitations. Fault injection and finite observations do not establish permanent leaks, production deadlock or deployment frequency. The Server report also records instrumentation/garbage-collection limits; external recovery remains possible.

<a id="self-purged-handler-outliving-cm-shutdown--replay-confirmed"></a>

### [CM-I-05](reviews/connection-management-identified-issues-summary.md#cm-i-05) Self-purged handler outliving CM shutdown — replay-confirmed

The [current CM finalizer][shutdown] reads the connection map once, then cancels/waits for handlers found there. [Ordinary cleanup][cleanup] removes the binding before its counter tracer and physical completion. An empty map therefore does not imply every handler has finished.

In the direct-CM replay, admission succeeds and its worker is joined. A supplied buffer-acquisition failure starts actual handler cleanup. The socket closes exactly once, the binding disappears, and the cleanup counter tracer pauses. The actual CM-created handler still has no Async result before and after CM returns. Opening the gate lets it finish; the unpaused control has its result before return.

The later pristine full-Server control reports `shutdownWaited = False` while
the tracer gate is closed. Its observer then opens the gate before waiting for
the scope and sampling the handler result. The direct-CM replay supplies the
separate pending-after-return observation. Both use synthetic handler/transport
inputs and a controlled tracer. [Direct-CM record](SourceReplay/README.md#handler-self-purge-before-the-cm-returns-12-november-2026),
[full-Server control](SourceReplay/README.md#controls-and-physical-observations).

<a id="late-admission--separate-halves-confirmed-combined-race-unconfirmed"></a>

### [CM-I-06](reviews/connection-management-identified-issues-summary.md#cm-i-06) Late admission — separate halves confirmed, combined race unconfirmed

[Server forks admission workers and discards their handles][workers]; its [surrounding action, IG and accept-loop scopes][scopes] do not join them. CM snapshots without marking the API closed, and [inbound include][include] has no shutdown guard.

An initialized model witness closes CM over an empty snapshot, returns Server, then lets an already-forked worker create a handler. On source, IOSimPOR explores 628 schedules within 20,000 schedule/20 branching bounds and finds Server/CM returned before the worker's first step, leaving an accepted connection unreleased. Separately, a retained CM handle accepts an include after shutdown and forks a handler. No explored unpatched trace combines that delayed Server worker with its late include. [Late-admission evidence](SourceReplay/README.md#late-admission-after-the-cm-shutdown-10-november-2026) therefore supports a strong candidate, not a confirmed combined race; bounded absence does not prove unreachability.

<a id="foreign-callers--model-artefact"></a>

### [CM-I-07](reviews/connection-management-identified-issues-summary.md#cm-i-07) Foreign callers — model artefact

The unrestricted model lets an external worker retain a CM handle, begin an outbound call and survive shutdown. Production outbound calls belong to [governor peer jobs and monitors][owned-calls]; the surviving frame belongs to the external caller's stack. Proofs classify residual frames as foreign, and an owned-callers variant excludes them. The deliberately external-caller replay is an environment/ownership correction, not a library cleanup defect.

### Model corrections, not further source defects

Fidelity work corrected primitive restoration/cancellation, timeout continuations, source policy inputs and protocol start modes. Inbound release originally lacked physical cancellation receipt: the corrected model separates send, target receipt, release return, protected cleanup and result publication. The [source inbound-release path][release-in] masks the sender, captures the handler and sends cancellation; the target can receive it during the [explicitly unmasked TIME_WAIT delay][timewait]. Receipt is not completion. Increment 82 supplies the initialized clean lifecycle. The issues summary also tracks earlier A1–A9 and SI4-F1 mapping limitations; extending these model rules is not a Haskell bug fix.

<a id="deadlock-and-livelock-in-the-supervised-model"></a>

## 5. Timeout, deadlock, and livelock

The implementation comparisons refer to the Leios pin `2f1c154f`, the four-fix Leios fork `5d6444bfc`, and the main-based fork at `fdf855cd5`. The later inbound fork-ordering fix is local to the main-based fork at `4d4f32372`. The baseline Agda witnesses retain their original model and initializer.

<a id="1-handshake-receive-timeout"></a>
<a id="cm-td-01"></a>

### CM-TD-01 Handshake receive timeout ([CM-P-19](reviews/connection-management-csp-guarantees.md#cm-p-19))

The deadline behaved as configured in all three Haskell replays. In IOSim a responder starting at 9 seconds negotiated successfully, and one starting at 11 seconds caused `ExceededTimeLimit SingConfirm` at 10 seconds. Over loopback TCP a silent peer led to `Disconnected` with the same typed timeout after about 10.01 seconds on each revision. The caller observed an empty connection map in each run. No timer change is indicated. The 40-step Agda witness starts its failure suffix with a supplied expiry and follows it through promise publication, caller return, socket cleanup and physical handler result. [Haskell replay and fork comparison](SourceReplay/README.md#handshake-receive-deadline) · [Agda witness](Negative/SupervisedHandshakeFailure.agda).

<a id="2-handler-exits-before-publishing-a-handshake-result"></a>
<a id="cm-td-02"></a>

### CM-TD-02 Handler exits before publishing a handshake result ([CM-I-03](reviews/connection-management-identified-issues-summary.md#cm-i-03), [CM-P-14](reviews/connection-management-csp-guarantees.md#cm-p-14))

On the Leios pin, injected failures between negotiation and publication can leave a caller waiting on the promise after the handler has exited. Both four-fix forks let the caller observe the handler's exit and return `Disconnected`. A published result retains priority when both observations are ready. [Pinned caller replay](SourceReplay/README.md#actual-cm-caller-and-cleanup-replay-for-cm-pub1) · [Fork's result wait][fork-promise-wait].

<a id="3-responder-shutdown-after-a-failed-replacement-fork"></a>
<a id="cm-td-03"></a>

### CM-TD-03 Responder shutdown after a failed replacement fork ([CM-I-08](reviews/connection-management-identified-issues-summary.md#cm-i-08), [CM-P-28](reviews/connection-management-csp-guarantees.md#cm-p-28), [CM-P-34](reviews/connection-management-csp-guarantees.md#cm-p-34))

The 78-step Agda witness starts from empty initialization with zero peer targets and no relays thread. The second inbound admission overwrites the first call's entry, then fails to fork. Restoring the map binding leaves the overwrite visible. Shutdown reads the unborn handler reference and waits for cancellation delivery. The original handler publishes its result independently, and Agda proves that all outer actions are disabled before completion under every behavioral hiding policy. [Initialized execution](Negative/SupervisedFailedForkWait.agda) · [Deadlock proof](Negative/SupervisedFailedForkDeadlock.agda).

The pin and the earlier forks update the reused entry before the replacement fork succeeds. Separate controls observed successive TCP accepts with the same full key and `FixIOException` when GHC forced an abandoned recursive `Async`. Neither control exercised a natural fork failure in the full Server. On the earlier forks the registry sweep runs if an exception unwinds the preceding map traversal. A permanent Haskell Server deadlock remains unconfirmed. [Pinned admission path][inbound] · [Source and control evidence](docs/design/MainPropertiesPlan.md#stage-1b-result) · [Registry sweep](docs/design/MainPropertiesPlan.md#stage-2-result).

Local main-based fork commit `4d4f32372` repairs the ordering. It forks and registers the handler first, then updates the entry and releases the waiting child in one STM transaction. A failed fork leaves the original handler reference intact. The framework simulations and the separate inbound-governor race check passed. The test coverage includes admission, rollback and shutdown, and excludes actual thread-creation failure. The 78-step certificate still describes the baseline model.

<a id="4-initiator-only-shutdown-deadlock"></a>
<a id="cm-td-04"></a>

### CM-TD-04 Initiator-only shutdown deadlock ([CM-P-27](reviews/connection-management-csp-guarantees.md#cm-p-27))

The unrestricted Agda initializer accepts `noResponderMode` with a live Server inbound governor. In the 39-step witness, cancellation is received but the mode guard refuses deactivation. Every outer action is disabled under every behavioral hiding policy. The same schedule in responder mode permits deactivation. On the pin and both forks, initiator-only node-to-node startup runs peer selection without a Server or inbound governor. The standard Haskell Server and inbound governor APIs require a responder-capable mux mode. The witness therefore identifies a model-initializer configuration gap. [Agda counterexample and responder control](Negative/SupervisedInitiatorOnlyDeadlock.agda) · [Pinned mode dispatch][pinned-n2n-mode] · [Pinned Server type][pinned-server-mode].

<a id="5-cold-monitor-livelock-under-behavioral-hiding"></a>
<a id="cm-td-05"></a>

### CM-TD-05 Cold monitor livelock under behavioral hiding ([CM-P-29](reviews/connection-management-csp-guarantees.md#cm-p-29), [CM-P-38](reviews/connection-management-csp-guarantees.md#cm-p-38))

The baseline model's 112-step run reaches Cold while a close follow-up is waiting at `awaitCold`. Repeating `pollResults` leaves the entire state unchanged even though `observeCold` is enabled. Hiding the repeat permits an infinite silent run. The revised dispatcher requires each hidden poll to discharge an outstanding observation. It refuses the repeated Cold poll, retains the enabled follow-up, and is divergence-free from any outer state under the `monitorPolls` policy. The revised wait follows the Haskell STM wait and loop exit. Its formal result concerns the revised Agda process. [Baseline poll-loop proof](Negative/SupervisedPollLoop.agda) · [Revised proof and source mapping](docs/design/MainPropertiesPlan.md#stage-4-result).

<a id="cm-td-06"></a>

### CM-TD-06 Hidden egress setup livelock ([CM-P-29](reviews/connection-management-csp-guarantees.md#cm-p-29))

The bare machine can repeat an egress configuration step after installation and setup. The legacy hiding policy turns the repeat into a silent loop. This proof concerns the bare-machine hiding policy. [Agda counterexample](CSP/HiddenProgress.agda).

<a id="cm-td-07"></a>

### CM-TD-07 Peer close timeout and cleanup ([CM-P-20](reviews/connection-management-csp-guarantees.md#cm-p-20))

An initialized run follows a supplied peer-state action timeout through Cooling, mux shutdown, handler cleanup and the monitor's Cold observation. The same module checks a distinct outer demotion timeout at the subsequent Cold wait. That edge leaves the peer Cooling and reports `demotionTimedOut`. [Agda witness and controls](Negative/TimeoutCoolingOwned.agda).

<a id="cm-td-08"></a>

### CM-TD-08 Governor failure-clearing deadline ([CM-P-18](reviews/connection-management-csp-guarantees.md#cm-p-18))

The activation fixture uses the pinned source policy's 120-second clearing delay. It checks the actual completion at model time 3 and the stored deadline 123. [Source-configured fixture](Negative/SourceSelectionActivate.agda).

<a id="cm-td-09"></a>

### CM-TD-09 Shutdown with permanently blocked cleanup ([CM-P-36](reviews/connection-management-csp-guarantees.md#cm-p-36))

In the prototype replay a cleanup callback that never returns prevents CM or Server teardown from returning. The patched-main shutdown proof requires cleanup, cancellation and callbacks to complete. [Prototype progress controls](SourceReplay/README.md#progress-findings-and-limits).

<a id="cm-td-10"></a>

### CM-TD-10 Admission notification backpressure after IG exit ([CM-P-35](reviews/connection-management-csp-guarantees.md#cm-p-35))

The prototype replay can strand 101 admission workers at a capacity-100 notification queue after IG exits. The later forks drain notifications while joining the already-owned admissions. The Agda queue theorem covers productive schedules of a finite write list, and the shutdown theorem also requires the workers to supply physical results. [Prototype queue control](SourceReplay/README.md#progress-findings-and-limits) · [Patched-main evidence](docs/design/MainPropertiesPlan.md#stage-2-result).

### Shutdown completion controls

After capturing `n` entries, the local CM coordinator has at most `3n + 2` steps remaining. Every maximal coordinator run closes under the ready-input contract. The raw renderer has no silent divergence and represents completed shutdown as a stuck state. The behavioral view offers a completion tick after the outer relays finish, including under behavioral hiding. The initialized successful shutdown control checks that tick. [Coordinator proof](Properties/CMShutdownProgress.agda) · [Raw progress proof](CSP/SupervisedProgress.agda) · [Behavioral view](CSP/README.md#full-supervised-behavior) · [Completion control](Negative/ServerShutdownComplete.agda).

## 6. Shutdown design recommendation and prototype

Adopt the ownership/registry design in [DesignContract](docs/design/DesignContract.md):

1. Retain Server admission Asyncs. Protect fork/registration together, preserve child masking, stop/join accept loops, and join every worker **without cancellation** before CM shutdown. Observe errors without skipping remaining joins, on every teardown route.
2. Retain every [inbound][inbound] and [outbound][outbound] CM handler Async independently of the live map. Make successful birth inseparable from registration. Preserve history across deletion, replacement, pruning and rollback.
3. Preserve existing snapshot cleanup, then sweep historical handlers: skip completed ones, cancel pending ones through permitted sites, and wait for every physical result. Quiesce owned callers before freezing history. Preserve [handler cleanup masking and unmasked TIME_WAIT][handler-finally].

Why these pieces are necessary:

| Alternative | Failure |
| --- | --- |
| Own, cancel and join admissions | Cancellation after handler fork but before publication can make [`modifyTMVar` restore the old map][restore], losing the child binding. Joining the worker does not join its child. Evidence includes a standalone primitive-contract probe, not a full CM/Server replay. |
| Own and join admissions without handler history | Joined workers can leave self-purged or failed-handshake handlers pending outside the map. Initialized model counterexamples retain both cases. |
| Join handlers only on failure/query | Successful admission followed by self-purge bypasses that join. |

The combined model proves endpoint quiescence: at completed teardown, admission workers are joined and every physical handler has a result, including historical registrations. It excludes late admission/fork at shutdown boundaries. These are safety guarantees **if those boundaries are reached**, not eventual-shutdown theorems. [ServerOwnedHandlers properties](Properties/ServerOwnedHandlers.agda) state `quiescence`, `historical-quiescence`, `no-late-admission` and `no-late-fork`, under explicit initialization and variant-execution premises. The no-outbound-frame theorem belongs separately to [OwnedCallers](Properties/OwnedCallers.agda).

### Prototype result and progress conditions

The 16 November [production prototype patch](SourceReplay/QuiescentShutdownPrototype.patch) changes six files: 695 additions/28 deletions, including only 60 additions/27 deletions in production code. It retains the old snapshot finalizer and handler masking/TIME_WAIT behavior; admission joins run inside the IG callback. History is retained until CM exit, without an early reclamation policy.

The Agda variant gates CM entry on completed admission joins and inherited IG
join, then allows the historical sweep during CM shutdown. The prototype joins
admissions inside the IG callback and runs the sweep after the existing CM
finalizer exits. An escaped CM handle can still start a late include in the
prototype. [Model and prototype ordering](docs/design/DesignContract.md#model-and-prototype-ordering).

All eleven original defect/control properties reproduce on pristine production code; four positive quiescence assertions fail there. The prototype passes eighteen IOSim checks, including full Server self-purge, rollback, five teardown routes, and POR at 20,000/20 bounds with 597 schedules per property. Four checks deliberately confirm failed progress. Existing coverage passes 37 properties at 100 cases and IG-race at 10; IG-race at 100 hits the same 60-second limit on baseline and prototype. These are recorded results, not checks rerun for this documentation update. [DesignContract](docs/design/DesignContract.md#prototype-result) and the [prototype replay record](SourceReplay/README.md#quiescent-shutdown-prototype-increment-100) give the exact scope.

The 16 November prototype’s progress controls cover [unpublished results](#cm-td-02), [permanently blocked cleanup](#cm-td-09), and [notification backpressure](#cm-td-10). The later forks add handler-exit recovery and post-IG queue draining. Shutdown still depends on scheduled workers, released map leases, and terminating callbacks and handler cleanup. [Patched-main shutdown assumptions](docs/design/MainPropertiesPlan.md#stage-2-result).

## 7. Next steps

Review the fork's handler-exit recovery, post-IG admission drain and inbound fork ordering alongside the prototype. Add positive progress controls and check the resulting shutdown ordering against the model. Agree callback termination contracts and historical-handle reclamation requirements.

Complete dedicated physical-result tests for remaining detachments: outbound failure/query/alias paths, pruning/replacement, TIME_WAIT tails, fork failures and multiple listeners. Preserve unpatched controls and the unconfirmed classification of the combined late-admission race. Revalidate the historical IG wedge separately before extending its source-version claim. Broader application coverage, full source refinement and universal progress remain distinct obligations beyond the accepted finite gates.

## 8. Pointers

- [Verified properties summary](reviews/connection-management-verified-properties-summary.md): positive results, exact evidence kinds and premises.
- [Identified issues summary](reviews/connection-management-identified-issues-summary.md): every finding, revision and classification.
- [November architecture review](reviews/connection-management-architecture-review-2026-11.md): source mapping, runtime assembly and semantic/exploration boundaries.
- [Branch disparity review](reviews/connection-management-architecture-review-2026-11.md#11-model-source-and-proof-disparities): current differences between model, proof scope, pinned Haskell and the prototype.
- [DesignContract](docs/design/DesignContract.md): recommendation, rejected alternatives, proof scope, progress obligations and prototype.
- [GateAudit](docs/source/GateAudit.md): G0–G5 acceptance scopes and remaining obligations.
- [SourceReplay README](SourceReplay/README.md): patches, source controls, reproduction instructions, schedules and exclusions.
- [SourceLedger](docs/source/SourceLedger.md), [BranchMatrix](docs/source/BranchMatrix.md) and [Exploration README](Exploration/README.md): operation mapping, profile coverage and checked search/shrinking guarantees.

[bundle]: https://github.com/IntersectMBO/ouroboros-consensus/blob/2e44d98a843168ba3b189e305820b79943ac7d1e/ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/Network/NodeToNode.hs#L1963-L2100
[start-init]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs#L1180-L1198
[start-resp]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor.hs#L777-L795
[open-old]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1264-L1832
[open-current]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1392-L1832
[release-old]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1903-L1939
[release-current]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1903-L1939
[publication-old]: https://github.com/IntersectMBO/ouroboros-network/blob/96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionHandler.hs#L324-L455
[publication-current]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionHandler.hs#L379-L518
[promise-read]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L895-L897
[fork-promise-wait]: https://github.com/RandallYe/ouroboros-network/blob/fdf855cd50807bde9dd3cfcfb70f2445be6476ce/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L577-L591
[pinned-n2n-mode]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/lib/Ouroboros/Network/Diffusion.hs#L889-L927
[pinned-server-mode]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/Server.hs#L101-L128
[wedge-callback]: https://github.com/IntersectMBO/ouroboros-network/blob/4b3ab7664f609a1aee0f0c24dcfcfd0ab899fc42/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor.hs#L692-L699
[wedge-wait]: https://github.com/IntersectMBO/ouroboros-network/blob/4b3ab7664f609a1aee0f0c24dcfcfd0ab899fc42/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor.hs#L397-L397
[owned-calls]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs#L777-L1107
[release-in]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1107-L1260
[queue]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor/InformationChannel.hs#L35-L54
[shutdown]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L524-L550
[cleanup]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L606-L665
[workers]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/Server.hs#L239-L254
[scopes]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/Server.hs#L147-L186
[include]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L801-L880
[inbound]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L839-L879
[outbound]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1532-L1563
[restore]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L2373-L2379
[handler-finally]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L580-L713
[timewait]: https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L667-L668
