# Connection management properties on patched main

The target is [`RandallYe/ouroboros-network` at `2faf2f765`][main-fixes], the
four-fix series based on `main` at `5f356486a`. This plan develops properties
of the repaired paths. The original model and replays retain their own source
pin. The existing [shutdown design](DesignContract.md) provides the earlier
quiescence proof and the progress assumptions to revisit at this revision.

| Stage | Property | Acceptance |
| --- | --- | --- |
| 1A | Account for every successful handler fork until its physical result becomes available. | Prove finite-trace coverage from empty initialization, preservation of pending registry members, and a rollback witness. Include the interval between fork and registration and the reaping of completed handles. |
| 1B | Resolve failed-fork ownership. | Track the mutable entry and old handler across same-entry selection, fork failure, and restoration. Establish which preconditions the `main` accept path can reach and how evaluating the recursive `Async` behaves. Prove a valid shutdown target invariant or exhibit a counterexample in the corresponding model. [Current source questions](../../reviews/connection-management-increment58-coverage-2026-11-05.md#source-fidelity-and-profile-limits). |
| 2 | Establish conditional shutdown progress. | Relate the actual admission joins and notification drain to the model. For finitely many owned producers and scheduled steps, show that governor exit and a full queue cannot strand those producers. Carry the handler obligations from stage 1 through the ordered map finalizer and registry sweep, with explicit cancellation, cleanup, and callback assumptions. [Current progress contract](DesignContract.md#3-explicit-implementation-progress-assumptions). |
| 3 | Preserve the inbound hard limit. | Start within the limit and formalize a policy that selects sufficiently many eligible victims. Prove the count bound across inbound admission, promotion, and outbound release. Exercise both self-pruning and other-victim release. [Pruning rules](../lifecycle/Pruning.md). |
| 4 | Establish livelock freedom for the revised hidden behavior. | Replace the repeatable Cold poll with a wait for a state change, then prove that the chosen hiding policy admits no reachable infinite silent run in the revised model. Check the original poll counterexample as a control. [Current counterexample](../../Negative/SupervisedPollLoop.agda). |

## Stage 1A source mapping

The registry uses the physical `Async` identity independently of the connection
key. `forkConnectionHandler` calls `asyncWithUnmask` and inserts the returned
handle in a later STM transaction, while the parent remains masked. Both
inbound and outbound call the same helper. The new rules represent the physical
fork and the registration as separate steps. Between them, `registering`
records the handle held by the parent. An `Async` result can become available
before registration. [Fork and registration][fork-register],
[inbound caller][inbound-fork], [outbound caller][outbound-fork].

Registration inserts the new handle and polls old handles in the same
transaction. It keeps old handles with an unavailable result and reaps the
others. The model records births and published results as proof observations.
The handshake promise and the handler's physical `Async` result are distinct.
Map operations reuse the existing `takeMap`, `selectInbound`, `putMap`,
`restoreMap`, and `writeCaptured` primitives. A map publication can remove or
replace bindings. The rollback transition restores the saved map and leaves
both the entry heap and the separate registry intact. [Registry update][fork-register],
[Map restoration][map-restore].

## Stage 1A proof boundary

[MainHandlerRegistry rules](../../Rules/MainHandlerRegistry.agda) model the successful
fork and registry transaction slice. The transition relation assumes that a
successful birth leaves the parent responsible through registration and that
published physical results remain available. Map edits are abstracted through
their existing primitives. Source-to-model correspondence for the full
dispatcher, exceptions outside this slice, and eventual completion remain
separate obligations.

[MainHandlerRegistry properties](../../Properties/MainHandlerRegistry.agda) state
that from empty initialization every pending physical birth is held by its
registering parent or present in the registry. `registered-pending-persists`
preserves any already registered handler whose result is still pending at the
end of a finite suffix. `pending-at-boundary` gives registry membership when
the parent no longer holds that handle. The existing
[`quiescence` theorem](../../Properties/ServerOwnedHandlers.agda) concerns completion
in the broader design variant, which retains historical handles and packs
registration into the physical birth edge.

The [initialized scenario](../../Scenarios/MainHandlerRegistry.agda) uses actual
inbound map selection, rollback, and deletion after publication. It witnesses
the gap before registration, the pending handler remaining registered after
rollback or self-purge, and a later registration reaping its handle once the
result is available.

The rules, properties, and scenario type-checked with Agda 2.8.0 on
25 November 2026. The scenario check used
`agda ConnectionManagement/Scenarios/MainHandlerRegistry.agda +RTS -M2G -RTS`.
The local proof audit found no holes, postulates, or disabled checks. Its four
possible-hole hits are uses of the decidable operators `¬?` and `_∈?_`.

## Stage 1B result

[CM-TD-03](../../CM_Summary.md#cm-td-03) tracks this model result and the later Haskell fork-ordering repair. Stage 1B describes patched-main revision `2faf2f765`.

**Complete for the patched-main ownership slice.** An initialized execution
refutes physical backing for every target returned by a shutdown map read.
The first admission publishes entry zero with a registered, pending handler.
The next admission uses the same full key and a different socket. The incoming
count is one and its limit is two. Selection updates entry zero in place.
Failure before physical birth restores the original binding to that same
entry. The late read now returns the second, unborn reference, while the
first handler remains registered. The proof follows the visible binding and
the shared shutdown projection. Its endpoint is a map observation, before
delivery or any whole-Server shutdown progress claim.
[Checked witness and refutation](../../Scenarios/MainHandlerRegistry.agda).

**Accept preconditions.** Server takes the local address from the accepted
socket and the remote address from the accept result. IPv4 TCP passes the peer
address through. A Linux 7.0.0-44 loopback control observed successive accepts
with equal local and remote addresses after the first connection reset, while
the first server descriptor remained open. The CM can still have an
unnegotiated entry if its handler has yet to process the disconnect. This
last scheduling step is an inference from the CM cleanup path. The transport
control exercised socket identity alone. Ordinary overlapping established TCP
connections require distinct tuples. The Unix snocket instead appends a
per-accept counter to the remote name. Exact CM lookup also excludes an
unknown-local outbound reservation until its promotion to a known local
address. Terminating and terminated entries select fresh TVars.
[Server accept][server-accept], [snocket address construction][accept-key],
[exact lookup][exact-lookup], [entry selection][same-entry], [cleanup][cleanup].

**Forcing the handle.** The unnegotiated constructor is lazy in its Async
field. On GHC 9.6.7, IO's `fixIO` fills a private MVar only when its body
returns. An exception before birth leaves the delayed read without a writer.
Forcing `asyncThreadId` then waits until the runtime detects the unreachable
writer and translates `BlockedIndefinitelyOnMVar` to `FixIOException`.
The isolated IO control observed that exception under `uninterruptibleMask_`
and checked that a successful fixed point returned the expected thread ID.
There is no time bound on detection. The map finalizer's inner `finally`
runs the registry sweep on exceptional exit too. If the sweep completes
normally the map exception propagates. The Stage 2 progress statement must
account for exceptional exit and for the time spent forcing the map field.
[Lazy state field][lazy-field], [base 4.18.3.0 fixIO][fix-io],
[shutdown and sweep][shutdown-order], [IO control](../../SourceReplay/FailedFixIO.hs).

**Validation, 25 November 2026.** Agda 2.8.0 checked the scenario at its own
endpoint with `+RTS -M2G -RTS`. The local proof audit had zero findings.
The IO control compiled with `ghc -Wall -threaded -package async-2.2.6` and
exited successfully. Its exception was injected before returning the tuple.
The separate Linux socket control exited successfully. Neither run exercised
a natural RTS fork failure or the complete Server shutdown sequence.

## Stage 2 result

**Complete at the conditional, scheduled-observation scope.**
[MainShutdownProgress](../../Properties/MainShutdownProgress.agda) proves
`server-shutdown` for a finite frozen list of admissions, any finite order of
their remaining notification writes, and a queue of positive capacity.
After governor exit, every productive schedule of these writes and the Server
drain terminates. Every unfinished queue state has an enabled move, including
a full queue. A write consumes one item from the schedule. A drain consumes
a nonempty batch and cannot repeat until another write. The left-biased join
drains even after the last write before observing all frozen worker results.
The proof works for capacity 100 and for capacity one.

The source freezes the admission list after the accept loops stop. Its
`orElse` checks governor exit and a nonempty flush before trying the collective
`waitCatchSTM`. While IG is live the consumer must still make progress or
eventually exit. After exit the theorem quantifies over the residual write
order, including repeated writers and workers with no remaining writes.
Worker identity membership is checked against the frozen list. The theorem
assumes remaining handshake/recovery, callbacks and worker tails eventually
supply physical results once their writes can commit. It also assumes
scheduling of enabled actions, scoped callers, completed accept/IG teardown
and no unaccounted producers. Worker failure is an observable Async result.
[Admission join][join-main], [bounded channel][channel-main].

`Finalizers.shutdown` captures a full map and reads each captured entry
from a supplied later heap. Under finite forcing and cancellation receipt,
each selected field either supplies a usable target or raises the modeled
forcing exception. Normal traversal waits collectively for the collected
results. Exceptional traversal skips that wait. Both exits carry their outcome
through the subsequent pending-registry sweep. At sweep time the proof uses
the Stage 1 initialized history, the current result snapshot and discharged
parent registrations. Every pending registry member has a receipt and result
and every physical birth has a result, including births absent from the map.
The sweep abstracts concurrent branches as pointwise obligations at their
join. Its premises require that branch creation and callbacks succeed,
cancellation returns, physical cleanup finishes and published results persist.
A stalled map read, indefinite masking or nonterminating cleanup can still
prevent return. [Map traversal and sweep][shutdown-order].

The [Stage 1B regression](../../Scenarios/MainHandlerRegistry.agda) instantiates the
exceptional exit on its initialized restored map and checks the sweep of the
old handler under an explicit successful cleanup observation. The proofs
compose finite source-operation observations. Scheduler fairness, physical
callback progress and full Haskell correspondence remain external premises.

On 25 November 2026, Agda 2.8.0 freshly checked the properties and regression
serially with `+RTS -M2G -RTS`. The local audit's only match was the decidable
membership operator. The existing patched-main `framework-sim-tests -p
QuiescentShutdown` executable passed all nine tests, including the 101-worker
capacity-100 case after IG exit, rollback, and permanently blocked CM and
Server cleanup controls. This rerun used the existing binary. The next
milestone is Stage 3, inbound hard-limit preservation.

[join-main]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/Server.hs#L189-L209
[channel-main]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/InboundGovernor/InformationChannel.hs#L35-L54

## Stage 3 result

**Complete for the patched-main count projection.** From any within-limit
initial count, `runs-bound` preserves the limit at every finite sequence of
modeled commits. `map-count-bound` transfers that result to successful
`State.countIncoming` observations of nested maps and entry heaps at both
ends. The proof counts each binding using the existing `inboundCount`.
Unknown-local bindings contribute to the count when their state counts and
are excluded from victim selection. [Proof](../../Properties/MainInboundLimit.agda).

Admission requires headroom for one and inserts or overwrites one binding.
For remote promotion from outbound duplex or outbound idle duplex, and local
release from ticking outbound duplex, the transaction computes the eligible
set with the proposed self state. A retained self gets its new state in the
same commit as the victim terminations. A selected self stays terminated.
The prospective map is a proof intermediate. Other operation branches can
use the nonincrease rule by supplying their count inequality.
[Admission guard][admit-limit], [promotion][promote-limit],
[patched release][release-limit], [victim writes][prune-main].

The policy obligation concerns **distinct effective eligible victims**. It
requires at least `old count + 1 ∸ limit` victims when room is needed and
zero when there is headroom. `balance` proves that the final count plus
the selected cardinality equals the prospective count. `self-policy`
constructs a sufficient choice for every within-limit promotion or release,
including limit zero. At most one victim is needed from such a starting
state, and prospective self is eligible. Diffusion takes its requested
prefix of ranked map keys. The theorem permits any sufficient choice.
[Diffusion policy][diffusion-main].

The source interpretation uses one projected row per map binding, with
distinct keys and independently editable entries for the touched rows.
Admission's guard must apply to the projected pre-edit count, or intervening
changes must preserve its headroom. The proof covers projected commits and
their concrete counter observations. Correspondence of every concurrent
dispatcher step, arbitrary aliased heaps and machine-integer overflow are
outside that result. The original Leios release model retains its pinned
victim-only behavior.

The [scenarios](../../Scenarios/MainInboundLimit.agda) check both release outcomes
at capacity, compare both exact edit lists with the executable scored
`makePlan`, compose an admission with promotion, and show how selecting no
victim can exceed the bound. All three patched-main Haskell release tests
passed when rerun from the existing binary, including the within-limit
control. Stage 4 addresses the hidden Cold monitor poll.

## Stage 4 result

**The revised supervised process is divergence-free under `monitorPolls`.**
The policy hides every `pollResults` action, for any peer and caller, and
keeps the other actions visible. The theorem starts at any outer runtime
state and covers every reachable residual. It requires no fairness,
cleanup-completion or finite-total-run assumption.
[Dispatcher and theorem](../../CSP/MainMonitorWait.agda).

The revised dispatcher offers a poll when the original dispatcher accepts
it and it discharges an outstanding observation of the addressed peer.
The finite physical-monitor table determines these observations: consumption
of a protocol result, demotion to Cold, and exit from the observing phase.
A clean result installs a followup. An error may instead advance the status
to Cooling. A followup already waiting at Cold can take its own
`observeCold` action. An additional read of the same observations retries.
The comparison preserves other peers' observations. A visible step uses the
original successor and can introduce new outstanding work.

Every hidden step strictly shortens that finite list. Induction on its
length rules out an infinite silent suffix, and the behavioral dispatcher's
correspondence lifts this to `DivergenceFree` of the hidden process tree.
The same argument applies when a scheduler alternates polls between peers.
The theorem concerns the revised poll rule in the supervised dispatcher.
Broader hiding policies, deadlock freedom and delivery progress have
separate proof obligations.

The [paired control](../../Scenarios/MainMonitorWait.agda) reaches the same outer
state through the original 112 events in order. Both the clean-result poll
and the Cold-producing poll execute. The read before demotion waits, the
repeated Cold read at the endpoint waits, and the visible followup remains
enabled. The [original dispatcher](../../Negative/SupervisedPollLoop.agda)
still admits the infinite hidden repetition under the same policy.

On patched main, the peer monitoring loop waits in STM for a protocol result
or for outbound demotion while Cooling. At Cold it returns from that loop;
the governor followup can separately wait for Cold. The Agda change models
these observations at the dispatcher boundary. The stage establishes a
property of the revised model; Haskell equivalence and an integrated
dispatcher incorporating all earlier proof slices remain unproved.
[Physical monitoring loop][monitor-main], [loop exit][monitor-exit-main],
[governor followup][followup-main].

On 25 November 2026 Agda 2.8.0 freshly checked the revised dispatcher, the
paired scenario, and the original poll counterexample, serially with
`+RTS -M7G -RTS`. All three exited successfully without warnings. The local
proof audit found zero issues in the two new modules. Validation used the
Agda model and inspection of the pinned Haskell source. No Haskell replay
was run for this stage.

[monitor-main]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs#L661-L706
[monitor-exit-main]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs#L743-L775
[followup-main]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/lib/Ouroboros/Network/PeerSelection/Governor/EstablishedPeers.hs#L916-L931

[admit-limit]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L837-L915
[promote-limit]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L2180-L2265
[release-limit]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1973-L2009
[prune-main]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L766-L801
[diffusion-main]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/lib/Ouroboros/Network/Diffusion/Policies.hs#L284-L306

[server-accept]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/Server.hs#L257-L281
[accept-key]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/Snocket.hs#L164-L201
[exact-lookup]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/ConnMap.hs#L167-L175
[cleanup]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L638-L697
[lazy-field]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f765/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/State.hs#L194-L201
[fix-io]: https://hackage-content.haskell.org/package/base-4.18.3.0/docs/src/System.IO.html

[main-fixes]: https://github.com/RandallYe/ouroboros-network/tree/2faf2f76576565aa66690322e96f01dbca0ee5b8
[fork-register]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f76576565aa66690322e96f01dbca0ee5b8/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L606-L625
[inbound-fork]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f76576565aa66690322e96f01dbca0ee5b8/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L905-L915
[outbound-fork]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f76576565aa66690322e96f01dbca0ee5b8/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L1600-L1604
[map-restore]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f76576565aa66690322e96f01dbca0ee5b8/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L2448-L2455
[same-entry]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f76576565aa66690322e96f01dbca0ee5b8/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L879-L908
[shutdown-order]: https://github.com/RandallYe/ouroboros-network/blob/2faf2f76576565aa66690322e96f01dbca0ee5b8/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L527-L563
