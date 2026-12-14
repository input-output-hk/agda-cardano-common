# LeiosFetch kernel models

This folder is for standalone models of upstream LeiosFetch in the `ouroboros-consensus` fork at commit `89d8569de16c99bbea4d160bdd728e5c5ddd64fc`. The models were first written against `a030e37fe37dabe277ca5ff3addd06f798d13f38`; the code paths they model are unchanged at the new pin, and the line citations have been re-pinned.

## Findings

Defects found in upstream LeiosFetch at the pin, with the model that reproduces each, its issue write-up in [docs/](docs/), and the Haskell tests that reproduce it (below). None has been filed upstream. The Status column links the proposed fixes (see "Proposed fixes" below).

| ID | Finding | Model | Write-up | Status |
|---|---|---|---|---|
| F1 | `AcquiredEb` / `AcquiredEbTxs` can be emitted twice for one point if the client thread is cancelled during settle. | `Acquire`, `AcquireWitness`, `AcquireLost`, `AcquireInvariant` | [issue-F1-duplicate-acquisition.md](docs/issue-F1-duplicate-acquisition.md) | Fix proposed: [`52086f902`](https://github.com/RandallYe/ouroboros-consensus/commit/52086f9028f4c5dadf3e4f69b9d868d4da2122d5) |
| F2 | The server disconnects an honest peer that requests an uncertified EB it was offered, once the EB falls below the promoted slot. | `Unservable` | [issue-F2-unservable-offer.md](docs/issue-F2-unservable-offer.md) | Open |
| F3 | The client sends a job it already took after the stop signal, and at full depth waits for a reply without seeing the stop signal. | `StopAtDepth` | [issue-F3-stop-at-full-depth.md](docs/issue-F3-stop-at-full-depth.md) | Fix proposed: [`281c89dc2`](https://github.com/RandallYe/ouroboros-consensus/commit/281c89dc25b8263f755925bba3ee991464899aa4) |
| F5 | Queued requests are sent for points that have since been pruned or unfocused, and hold the peer's byte budget meanwhile. This includes the budget held after a prune (F4). | `StaleQueue` | [issue-F5-stale-queued-requests.md](docs/issue-F5-stale-queued-requests.md) | Fix proposed: [`0ef7318d8`](https://github.com/RandallYe/ouroboros-consensus/commit/0ef7318d8da638325d47fd948ba7ed23aaf08562) |
| F8b | A queued transaction batch is sent after another peer's reply has completed its jobs, while the point stays focused. Efficiency only. Same fix as F5. | not modelled | section "Related" of [issue-F5-stale-queued-requests.md](docs/issue-F5-stale-queued-requests.md) | Fix proposed: [`0ef7318d8`](https://github.com/RandallYe/ouroboros-consensus/commit/0ef7318d8da638325d47fd948ba7ed23aaf08562) |
| F10 | For a CertRB offer the size comes from the predecessor's announcement, so a relay serving the correct body is disconnected if the announcing producer misstated the size. A size of 0 is charged 0 bytes against the budget. Partly confirmed: it needs a producer that misstates the size, and upstream already acknowledges it (`Leios/Protocol.hs:51-65`). | not modelled; see ZERO-SIZE below | [issue-F10-certrb-declared-size.md](docs/issue-F10-certrb-declared-size.md) | Open |

### Haskell reproduction tests

Branch [`leiosfetch-repro-tests-89d8569de`](https://github.com/RandallYe/ouroboros-consensus/tree/leiosfetch-repro-tests-89d8569de) of the fork adds tests on top of `89d8569de`, in commits `d0bd1c4f6` (F3, F5, F8b) and `ace440d3d` (F1, F10, F2). Only test code changes. Each test asserts the intended behaviour, so it fails at the pin. The tests sit in tasty groups whose names start with `Repro`. Each write-up's "Reproduction" section links the tests and quotes their output. The tests were first written against `a030e37fe` (branch `leiosfetch-repro-tests`, commits `62066d981` and `b7348a267`) and give the same failures there.

| ID | Tests | Result at `89d8569de` |
|---|---|---|
| F1 | `test_cancelledDuringSettle` (`LeiosFetch/Replies.hs`, IOSim with a fixed schedule) | Fails: both acquisitions are emitted twice, and the point is back in `NoBody` after the cancellation. |
| F2 | `test_uncertifiedReadableUntilCollected` (`leios-storage-test`, both LeiosDB implementations); `nodeServesAfterPromotion`, `nodeServesOfferAfterPromotion` (`LeiosFetch/Node.hs`) | Fails: the body is unreadable after promotion although its volatile row survives, and the node's server throws `ExnLeiosUnknownBlockRequested`, also at a peer it offered the EB to. The control `test_uncertifiedRowSurvivesPromotion` passes. |
| F3 | `test_stopAtFullDepth`, `test_stopAfterDequeue` (`LeiosFetch/Client.hs`) | Fails: job 3 is sent at t=10 after a stop at t=5, and `MsgDone` comes at 30 s instead of 20 s. Below depth, a job taken just before the stop is sent at t=1. |
| F5 | `test_staleBody` (pruned and refocused cases), `test_staleBodyAtFullDepth` (`LeiosFetch/Replies.hs`) | Fails: the slot-5 request goes out before the fresh slot-7 one, and 142 bytes stay charged instead of 71. The control `test_freshBodySent` passes. |
| F8b | `test_completedBatchStillQueued` (`LeiosFetch/Replies.hs`) | Fails: peer B sends the batch peer A already completed, stays charged 84 bytes, and still lists the job as in flight. |
| F10 | `nodeTakesCertRbDeclaring`, `nodeChargesCertRb` (`LeiosFetch/Node.hs`); `test_certRbDeclaredSize` (`LeiosFetch/Replies.hs`) | Fails: for a declared size of 0 or one byte too many, the node acquires the body, then its client fails with `ExnLeiosBlockWrongSize` and the closure is never fetched. A declared 0 charges 0 bytes. Controls with the correct size pass. |

Suite totals at the branch tip: `consensus-diffusion-test -p LeiosFetch` has 14 of 111 tests failing, all of them new Repro tests; the 94 earlier tests and 3 new controls pass. `leios-storage-test` has 2 of 81 failing, the F2 test on each implementation; the 77 earlier tests and 2 new controls pass.

Limits:
- **F10 tests assume a fix direction.** They require keeping the peer and charging at least the body's size, so they are a proposal to upstream.
- **F5 full-depth test is timing-sensitive.** It uses real time, with a 1 s wait. The fix branch replaces it (see below).
- **F3 below-depth test is strict.** It requires a stop check just before sending.
- **The tests use the test block type.** They do not exercise the Cardano ledger.

To run them, from the fork's root:

```
cabal test consensus-diffusion-test --test-options="-p Repro"
cabal test leios-storage-test --test-options="-p Repro"
```

Use `-p '/Repro F1 /'` to run F1 alone, since `Repro F1` also matches `Repro F10`.

#### Proposed fixes

Branch [`leiosfetch-fixes-89d8569de`](https://github.com/RandallYe/ouroboros-consensus/tree/leiosfetch-fixes-89d8569de) of the fork adds three fixes on top of the test branch `leiosfetch-repro-tests-89d8569de`:
- F1: [`52086f902`](https://github.com/RandallYe/ouroboros-consensus/commit/52086f9028f4c5dadf3e4f69b9d868d4da2122d5) emits a settle's acquisitions and installs the new state under `modifyMVarMasked`. It also replaces `test_cancelledDuringSettle` with an IOSimPOR property of the same name.
- F3: [`281c89dc2`](https://github.com/RandallYe/ouroboros-consensus/commit/281c89dc25b8263f755925bba3ee991464899aa4) gives the stop signal priority at every send, as LeiosNotify does.
- F5 and F8b: [`0ef7318d8`](https://github.com/RandallYe/ouroboros-consensus/commit/0ef7318d8da638325d47fd948ba7ed23aaf08562) re-checks a queued request under `lfcOutstanding` right before it is sent, and refunds what it drops. It adds `test_partlyCompletedBatchStillQueued`, and replaces `test_staleBodyAtFullDepth` with `test_staleBodyAfterTaken`, since after F3 the client no longer holds a job at full depth.

Each commit builds. At the tip, `consensus-diffusion-test -p LeiosFetch` has 7 of 112 tests failing, and the whole `consensus-diffusion-test` has 7 of 353 failing: exactly the 5 F10 and 2 F2 node tests. `leios-storage-test` has 2 of 81 failing, the F2 test on each LeiosDB implementation. All F1, F3, F5 and F8b tests pass.

F2 and F10 are not fixed. Each needs a protocol or design decision, which is left to the consensus team.

## What the models show

`Acquire` models two peers fetching the same endorser block (EB). `AsBuilt` broadcasts acquisitions before installing the new state. `Masked` keeps that order and masks cancellation while the lock is held. `EmitAfter` moves the broadcast after installation. [Acquire.agda](Acquire.agda)

`Unservable` models an honest peer that requests a previously offered EB after the offering node can no longer serve it (F2, called H3 below). [Unservable.agda](Unservable.agda)

`StopAtDepth` models a LeiosFetch client told to stop while waiting for work or holding a job (F3). It tracks reply polls separately from the wait for stop or work and from the `request` action. `Fixed` gives stop priority, waits for stop or a ready reply at full depth, and discards a held job before draining if stop has been signalled. [StopAtDepth.agda](StopAtDepth.agda)

`StaleQueue` models pruning between charging a request and sending it (F5). Charging precedes queue publication, and popping precedes sending. `FilterOnPrune` refunds requests in the queue at prune time. `CheckAtSend` checks focus at the send commitment and drops and refunds a stale held job. [StaleQueue.agda](StaleQueue.agda)

Each model exposes its interleaved actions as visible process events.

- `dupEb` witnesses two `AcquiredEb` broadcasts for one point after cancellation and a new request. [AcquireWitness](AcquireWitness.agda)
- `dupEb-redundant` witnesses the same duplicate when the second request was already in flight before cancellation. [AcquireWitness](AcquireWitness.agda)
- `dupTxs` witnesses two `AcquiredEbTxs` broadcasts when cancellation interrupts settlement of the sole transaction job. [AcquireWitness](AcquireWitness.agda)
- `masked-happy` witnesses successful body and transaction acquisition under masking, leaving no jobs pending. [AcquireWitness](AcquireWitness.agda)
- `masked-cancel-refetch` witnesses cancellation before taking the lock and a successful refetch by the other peer under masking. [AcquireWitness](AcquireWitness.agda)
- `window-open` shows that `AsBuilt` allows cancellation after the body broadcast and before installation, rolling back the outstanding state. [AcquireWitness](AcquireWitness.agda)
- `window-closed` shows that `Masked` blocks cancellation in that same reachable state. [AcquireWitness](AcquireWitness.agda)
- `lost-run` witnesses cancellation in `EmitAfter` after installing the body and before broadcasting `AcquiredEb`. [AcquireLost](AcquireLost.agda)
- `lost-forever` proves that every continuation from that state still has zero body broadcasts. [AcquireLost](AcquireLost.agda)
- `atMostOnce` proves that every finite process trace from the initial `Masked` state contains at most one broadcast of each acquisition kind. [AcquireInvariant](AcquireInvariant.agda)
- `dropped-run` witnesses a disconnect when B requests a previously offered body after A has expired its announcement and promoted past the point. [Unservable](Unservable.agda)
- `offer-legit` witnesses the offer while A's announcement is live and A can still serve the body. [Unservable](Unservable.agda)
- `served-run` witnesses the offer, request, and successful lookup before A promotes past the point. [Unservable](Unservable.agda)
- `promote-needs-expiry` shows that promotion from the initial state is disabled while the announcement is live. [Unservable](Unservable.agda)
- `late-word` lists the actions that fill the pipeline, take a third job, signal stop, send the held job, and drain. [StopAtDepth](StopAtDepth.agda)
- `late-run` witnesses that `AsBuilt` executes `late-word` from the initial state and reaches `finished`. [StopAtDepth](StopAtDepth.agda)
- `late-count` computes exactly one request after `terminate` in `late-word`. [StopAtDepth](StopAtDepth.agda)
- `late-trace` realizes `late-word` as a finite process trace of `AsBuilt`. [StopAtDepth](StopAtDepth.agda)
- `late-below-depth` witnesses exactly one late request when `AsBuilt` takes a job below depth and sends it after `terminate`. [StopAtDepth](StopAtDepth.agda)
- `blind-wait` shows that `AsBuilt` refuses `startDrain` in `holding` at full depth after receiving the stop signal. [StopAtDepth](StopAtDepth.agda)
- `fixed-sees-stop` shows that `Fixed` enables `startDrain` at full depth after the stop signal, including when a reply is ready and the third job is still queued. [StopAtDepth](StopAtDepth.agda)
- `fixed-sees-stop-ready` reaches that full-depth state with a ready reply and takes `startDrain`. [StopAtDepth](StopAtDepth.agda)
- `fixed-no-take` shows that `Fixed` refuses `takeJob` from the full-depth `idle` state `tF′`. [StopAtDepth](StopAtDepth.agda)
- `fixed-never-holds-at-depth` proves that `out + ready < k` in both held-job phases (`holding` and `sendHeld`) of every reachable `Fixed` state. [StopAtDepth](StopAtDepth.agda)
- `fixed-pipelines` witnesses that `Fixed` can fill both slots. [StopAtDepth](StopAtDepth.agda)
- `fixed-drains` witnesses that `Fixed` can drain both slots after `terminate` and send `done`. [StopAtDepth](StopAtDepth.agda)
- `fixed-no-late-request` proves that every finite `Fixed` process trace from the initial state has zero request commitments after `terminate`. The client's STM decision checks the stop flag before it can commit. [StopAtDepth](StopAtDepth.agda)
- `stale-run` witnesses `AsBuilt` charging and publishing a request, pruning the point, then popping and sending the request. [StaleQueue](StaleQueue.agda)
- `stale-count` computes exactly one send after `prune` in the witness word. [StaleQueue](StaleQueue.agda)
- `stale-trace` realizes the stale-send witness as a finite process trace of `AsBuilt`. [StaleQueue](StaleQueue.agda)
- `stale-charge` witnesses the F4 state after pruning, with the point unfocused and one request still charged in the queue. [StaleQueue](StaleQueue.agda)
- `filter-misses-pending` witnesses one stale send under `FilterOnPrune` when the charged job is published after pruning. [StaleQueue](StaleQueue.agda)
- `filter-misses-held` witnesses one stale send under `FilterOnPrune` when pruning occurs while a popped job is waiting for a pipeline slot. [StaleQueue](StaleQueue.agda)
- `no-stale-send` proves that every finite `CheckAtSend` process trace from the initial state has zero request commitments after `prune`. The client's STM decision checks focus before it can commit. [StaleQueue](StaleQueue.agda)
- `fixed-sends-while-focused` witnesses that charging, publishing, popping, committing a request, and receiving a reply while focused remain possible under `CheckAtSend`. [StaleQueue](StaleQueue.agda)

## Scope and claim limits

`Acquire` and `Unservable` track one point and omit byte budgets and explicit slot numbers. `Acquire` tracks one transaction job. The `settleBody` branch that emits `AcquiredEbTxs` when the job pool is empty and the path for a locally forged EB also broadcast before installing the outstanding state. Both paths are outside the model (`R:410-432`, `R:572-574`).

`Unservable` certifies that the interleaving is consistent with the modeled preconditions. Its correspondence to upstream rests on the Task 1 source audit below. The `offer` step assumes a local acquisition for a live announcement, delivery of a valid offer, and independent focus at B. The model requires expiry before LeiosDB promotion, a stronger condition than the documented margin against the published immutable tip, which advances after promotion. The server's partition lookup decides whether the request can be served. B consumes the offer when the request is assigned. See `NotifyLog.hs:207-217`, `LeiosNotify/Client/State.hs:234-250`, `Decision.hs:909-918,959-963`, `Kernel.hs:590-603`, `Validation.hs:394-420`, `Background.hs:244-260`, `Read.hs:123-143`, and `LeiosFetch.hs:120-129`.

An unmodelled consequence of a duplicate acquisition is a LeiosNotify disconnect. The offer relay appends one log entry per acquisition (`Leios/NotifyLog.hs:211-217`, no deduplication at `130-142`), and each per-peer LeiosNotify server relays every log entry from its cursor with no record of what it already offered (`serveNext`, `ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/Network/NodeToNode/LeiosNotify.hs:212-223`). A downstream client that receives a repeated `BlockOffer` or `BlockTxsOffer` from the same peer for the same point disconnects that peer. See `MiniProtocol/LeiosNotify/Client/State.hs:234-238,262-266` and `Network/NodeToNode/LeiosNotify.hs:149-156,175-189`.

`StopAtDepth` uses depth 2 and counts FIFO replies, distinguishing replies that are still outstanding from those ready to collect. The `done` action represents sending `MsgDone`.

`StaleQueue` tracks one point and one peer at depth 2. Pruning represents the immutable tip advancing past the point, so focus never returns. Each request carries one unit of modeled charge through pending publication, queueing, holding, and flight. Per-request `publish` over-approximates upstream, which publishes a decision's request lists in one STM transaction (`Kernel.hs:589-603`). The pending witness needs only one request. The full-depth witness uses three requests for the same point, as can arise from batching closure jobs (`Decision.hs:1095-1120,1152-1156`). A modeled reply refunds the in-flight charge and frees a slot. Under `CheckAtSend`, stale charge persists until the client drops the held job and refunds it.

In the candidate fixes, `Fixed`'s `request` and `CheckAtSend`'s `send` represent the client's commitment in the STM decision that checks stop or focus. The theorems rule out a commitment once that decision observes `Terminate` (F3) or the prune (F5). The driver yields separately. In the intended discipline, there is no blocking between commitment and yield. If `Terminate` or prune occurs in that ephemeral interval, the committed request can still reach the wire. This follows the LeiosNotify pattern (`LeiosNotify/Client.hs:151-184`, typed-protocols 1.2.2.0 `Driver.hs:304-307`).

Both models omit peer registration and teardown. In F3, `assign` can still queue work after `done`, and `dropHeld` discards the job whose charge upstream unregister would refund. In F5, `reply` releases in-flight charge. Upstream reads the registered peers under the same lock used to charge requests. Unregister removes the peer under that lock, excludes it from later decisions, and refunds its outstanding charges in bulk. A decision that already charged a request can still publish it to the retired peer's queue. See `Kernel.hs:286-294,540-547,589-603` and `Decision.hs:595-621`.

## F3 and F5 upstream citations

`C/` denotes `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/` at the pinned commit above. Upstream uses pipeline depth 150 (`ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/Network/LeiosFetch.hs:21`).

| Model | Rule | Upstream source |
| --- | --- | --- |
| F3 and F5 | F3 `assign` and F5 `publish` append work to the peer's request queue. F5 `charge` checks focus and accounts for the request while holding the outstanding-state lock, before publication. | `C/MiniProtocol/LeiosFetch/Kernel.hs:540,589-603`, `C/MiniProtocol/LeiosFetch/Decision.hs:909-918,1017-1037` |
| F3 | `terminate` signals the stop condition. | `C/MiniProtocol/LeiosFetch/Client/Replies.hs:233-240` |
| F3 | `arrive` accounts for a reply becoming ready after the receiver processes it. The drain handler skips the job callback. | `C/MiniProtocol/LeiosFetch/Client.hs:139-158` |
| F3 | `collect` consumes a ready reply. An empty `poll` selects `next` or, with a job held below depth, the send branch of the second poll. | `C/MiniProtocol/LeiosFetch/Client.hs:98-102,113-125,160-168`, typed-protocols 1.2.2.0 `Driver.hs:315-322` |
| F3 | `startDrain` follows the stop result of `next`, which gives stop priority over the next job. `Fixed` also gives stop priority over collection. | `C/MiniProtocol/LeiosFetch/Client.hs:91-92,109-112`, `C/MiniProtocol/LeiosNotify/Client.hs:151-184` |
| F3 | `takeJob` removes a job at any depth in `AsBuilt`, where `request` yields the held job after any required collection. In `Fixed`, `request` is the STM commitment after checking stop. | `C/MiniProtocol/LeiosFetch/Client/Replies.hs:253-258`, `C/MiniProtocol/LeiosFetch/Client.hs:113-137`, `C/MiniProtocol/LeiosNotify/Client.hs:151-184` |
| F3 | `done` sends `MsgDone` after the drain empties the pipeline. | `C/MiniProtocol/LeiosFetch/Client.hs:160-168` |
| F5 | `prune` removes the point from focus while preserving the queue in `AsBuilt`. `FilterOnPrune` refunds only jobs currently queued. | `C/MiniProtocol/LeiosFetch/Kernel.hs:655-667`, `C/MiniProtocol/LeiosFetch/Decision.hs:579-585` |
| F5 | `pop` takes a queued job into the client's held slot. In `AsBuilt` and `FilterOnPrune`, `send` yields the job when there is capacity. In `CheckAtSend`, `send` is the STM commitment after checking focus, and `dropHeld` refunds a stale job. | `C/MiniProtocol/LeiosFetch/Client/Replies.hs:253-258`, `C/MiniProtocol/LeiosFetch/Client.hs:113-137` |
| F5 | `reply` releases the charge for the answered request. | `C/MiniProtocol/LeiosFetch/Client/Replies.hs:314-316,637-644` |

## Candidate H3 fixes

These candidates are outside the models' scope.

- Keep the previously offered body readable through a defined fetch window, including requests already in flight when that window closes.
- Allow the sender to withdraw outstanding offers explicitly and finish serving requests it has already accepted.
- Return a recoverable unavailable response for an expired offer so the requester can drop it and try another peer without tearing down the connection.

## Typechecking

From the library root (`src/Network_CSP_Model`), run the commands below for one module at a time. Set `module` to `Acquire`, `AcquireWitness`, `AcquireLost`, `AcquireInvariant`, `Unservable`, `StopAtDepth`, or `StaleQueue`. The interface path shown is for Agda 2.8.0. Record the `Checking Cardano_network.LeiosFetchKernel.<Module>` line, exit code, and wall time for each check.

```sh
module=AcquireWitness
source_file="Cardano_network/LeiosFetchKernel/$module.agda"
interface_file="_build/2.8.0/agda/Cardano_network/LeiosFetchKernel/$module.agdai"
rm -f "$interface_file"
agda +RTS -M20G -RTS "$source_file"
rm -f "$interface_file"
agda +RTS -M20G -RTS --safe "$source_file"
```

## Task 1 upstream citations

Citation key `R:n` = `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Client/Replies.hs:n`. Network source citations use commit `bcfb5f8ec851a8b16c1d453d7df4ac0b8166065d`, pinned by `cabal.project:23-32`.

| fact | CONFIRMED / REFUTED / NOT DETERMINABLE | path:line | one-line note |
| --- | --- | --- | --- |
| A1 | CONFIRMED | `ouroboros-consensus.cabal:441-463`, `ouroboros-network/ouroboros-network.cabal:125-129`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Util/NormalForm/StrictMVar.hs:36-46`, `strict-checked-vars-0.2.1.0/src/Control/Concurrent/Class/MonadMVar/Strict/Checked.hs:178-191`, `io-classes-1.8.0.1/strict-mvar/src/Control/Concurrent/Class/MonadMVar/Strict.hs:105-110`, `io-classes-1.8.0.1/src/Control/Concurrent/Class/MonadMVar.hs:139-156`, `base-4.18.3.0/Control/Concurrent/MVar.hs:235-241` | In the dependency versions available locally, `modifyMVar` runs the callback in the caller's masking state, which is unmasked on this path, and puts back the old value if the callback throws. |
| A2 | CONFIRMED | `R:260-280`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Client.hs:139-158`, `ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/Network/NodeToNode.hs:1506-1524`, `ouroboros-network/framework/lib/Ouroboros/Network/Driver/Limits.hs:518-521`, `typed-protocols-1.2.2.0/src/Network/TypedProtocol/Driver.hs:199-217`, `network-mux/src/Network/Mux.hs:279-304`, `network-mux/src/Network/Mux.hs:541-555`, `network-mux/src/Network/Mux.hs:622-625`, `network-mux/src/Control/Concurrent/JobPool.hs:105-109`, `async-2.2.6/Control/Concurrent/Async/Internal.hs:729-747` | Mux teardown asynchronously cancels the running LeiosFetch job, and the pipelined driver's race cancels its receiver thread, which runs the reply handlers. |
| A3 | CONFIRMED | `R:410-432`, `R:711-726`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:371-380` | The handlers broadcast `AcquiredEb` and `AcquiredEbTxs` inside their callbacks, before `modifyMVar` installs the new outstanding state. |
| A4 | CONFIRMED | `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Kernel.hs:286-294`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:905-944`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:1007-1037`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:1078-1091`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:1122-1150` | The loop can assign a focused, still-missing body to another registered peer with an eligible offer and enough budget. It can have the same body or transaction job in flight to two peers. |
| A5 | CONFIRMED | `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Leios/Acquisitions.hs:63-80`, `io-classes-1.8.0.1/strict-stm/Control/Concurrent/Class/MonadSTM/Strict/TChan.hs:41-45`, `io-classes-1.8.0.1/src/Control/Monad/Class/MonadSTM/Internal.hs:643-652`, `stm-2.5.1.0/Control/Concurrent/STM/TChan.hs:118-123`, `base-4.18.3.0/Control/Exception.hs:333-337` | The broadcast write appends to an unbounded channel without calling `retry`, so this transaction cannot deliver an asynchronous exception under `mask`. |
| B1 | CONFIRMED | `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Storage/ChainDB/Impl/Background.hs:244-260`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Storage/LeiosDB/Impl/SQLite/Maintenance.hs:113-128`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Storage/LeiosDB/Impl/SQLite/Read.hs:123-143` | ChainDB advances the LeiosDB promoted slot before appending the blocks to ImmutableDB. A read started after promotion uses the immutable partition for points strictly below that slot. |
| B2 | CONFIRMED | `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Storage/ChainDB/Impl/Background.hs:245-246`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Storage/ChainDB/Impl/Background.hs:272-291`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Storage/LeiosDB/Impl/SQLite/Maintenance.hs:113-128` | ChainDB promotes only endorser blocks named by certificates in the blocks it copies, so an uncertified endorser block has no immutable row at that point. |
| B3 | CONFIRMED | `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Leios/NotifyLog.hs:195-217`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Leios/NotifyLog.hs:163-170`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/Leios/AnnounceState.hs:99-113`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosNotify/Client/Announcements/Validation.hs:394-420` | The relay uses announcement membership in the notify log. Expiry before the immutable tip depends on configuring `maxAnnouncementAgeSend` with the documented timing margin. |
| B4 | CONFIRMED | `ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/Network/NodeToNode/LeiosFetch.hs:101-129`, `ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/Network/NodeToNode/LeiosFetch.hs:155-161`, `network-mux/src/Network/Mux.hs:404-410`, `network-mux/src/Network/Mux.hs:518-525` | A body request for an unknown point throws `ExnLeiosUnknownBlockRequested`, which propagates out of the server and fails the connection's mux. |
| B5 | CONFIRMED | `ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/NodeKernel.hs:884-897`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:579-585`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:501-507`, `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/Decision.hs:933-976` | B removes a tracked point only after its own immutable tip passes the point's slot. A certificate can redirect focus and the decision loop can remove an individual peer's offer earlier. |

## Decision kernel: facts at the pin

These facts were read from `ouroboros-consensus` at `a030e37fe37dabe277ca5ff3addd06f798d13f38` before any of the decision-kernel model was written. Their line citations are re-pinned to `89d8569de16c99bbea4d160bdd728e5c5ddd64fc`, where each cited claim still holds. Path keys: `LF/` = `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/MiniProtocol/LeiosFetch/`, `C/` = `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/`, `N/` = `ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/`. `Q` is a peer lifetime and `P` a point, as in the design (section 5). Statements about the network layer (mux, peer selection, connection manager) and about the ledger are assumptions, marked as such.

### SHARED-REG: can the LeiosFetch client keep popping after another bracket released the lifetime?

Three brackets of one connection share one registration. The ChainSync client (when the version has Leios), the LeiosNotify client and the LeiosFetch client each call `withLeiosFetchPeer` with the same `them` (`N/Network/NodeToNode.hs:1111,1138-1141`, `1472`, `1516`). Registration finds an existing lifetime for the peer and returns it together with its `LeiosFetchPeer` variables, so all three hold the same lifetime id and the same request queue `lfpRequestsToSend` (`LF/Kernel.hs:265-284`). There is no reference count. The first bracket to end deletes the lifetime from `lfkPeers` and runs `removePeerFromOutstanding` under the outstanding-state lock (`LF/Kernel.hs:245-248,290-294`), which deletes the lifetime's byte balance and its `requestedEbPeers`, `requestedEbsPerPeer` and `requestedJobsPerPeer` entries (`LF/Decision.hs:606-621`).

Nothing ties the LeiosFetch client to the registration. Its stop condition is `awaitTerminate controlMessageSTM`, which fires only on `Terminate` (`N/Network/NodeToNode/LeiosFetch.hs:87-92`, `LF/Client/Replies.hs:234-240`). Its job source is `nextLeiosFetchJob` on the queue variable it was handed at bracket entry, which pops whatever is there and never consults `lfkPeers` (`LF/Client/Replies.hs:253-258`). The client prefers stop over a job only when both are ready in the same transaction (`LF/Client.hs:91-92`). So after ChainSync or LeiosNotify ends and unregisters the lifetime, the LeiosFetch client keeps popping and sending until it is told `Terminate`. Replies that arrive before it starts draining are still processed (`LF/Client.hs:154-158`). Their refunds do nothing, because the balance entry is gone (`LF/Decision.hs:649-659,671-677`), but a body reply can still be written and settled and can emit `AcquiredEb`.

What it can send after the release is bounded. The requests on the wire after the release that carry no charge are of three kinds. Some were already queued but not popped when the balance was deleted, some were popped or in flight, and at most one publication's worth was appended afterwards. The publication bound holds because the decision loop is one thread. It reads `lfkPeers` under the same lock that unregistering takes (`LF/Kernel.hs:540-547,291-292`) and publishes after releasing it to the snapshot it read (`LF/Kernel.hs:590-603`). So only the iteration whose locked section came before the release can append to the released lifetime's queue, and the next iteration's snapshot no longer contains the lifetime. Every one of these requests was charged before the release, so their total declared bytes are at most the balance that `removePeerFromOutstanding` deleted. That balance is at most the lifetime's cap, because a body is charged only if it fits the remaining budget and a job is picked only if it fits (`LF/Decision.hs:841-849,1016-1026,1141-1143`). The caps are 5 MB for an ordinary peer and 60 MB for a big-ledger peer (`LF/Decision.hs:757-765`, `N/NodeKernel.hs:523`, `N/Network/LeiosFetch.hs:39-40`). This is wider than one publication: the queued and in-flight requests at the moment of release count as well. Both kinds are covered by the same cap bound.

How long the client keeps running depends on code outside the cited files. The upstream comment assumes the diffusion layer answers a mini-protocol's end by demoting or closing the connection, which sends `Terminate` to LeiosFetch (`LF/Kernel.hs:595-600`). If the ending mini-protocol threw, the mux tears the connection down and cancels the LeiosFetch client (fact A2 of the earlier audit, above). I assumed that `Terminate` eventually follows a clean end. The verdict does not depend on that assumption, only the duration does. The converse case was not analysed. That case is a ChainSync or LeiosNotify restart on the same connection while the old LeiosFetch client is still running. It would create a fresh lifetime whose queue the running client does not read (`LF/Kernel.hs:279-284`). Whether that can happen is decided by the network layer's restart policy.

Verdict SHARED-REG: yes

### NO-WAKE: events that make a retained offer eligible without signalling `lfcReady`

The decision loop runs only after taking `lfcReady` (`LF/Kernel.hs:537-538`). Every signal is sent after the change it announces is committed, and `tryPutMVar` latches a signal sent while an iteration runs, so no signal is lost. The signal sites are unregistering (`LF/Kernel.hs:294`), recording an offer (`LF/Kernel.hs:311`, also when the offer is skipped as too old), a new announcement that takes focus (`LF/Kernel.hs:502-504`), the certificate focuser (`LF/Kernel.hs:633`), body reply processing (`LF/Client/Replies.hs:336`), body settle (`LF/Client/Replies.hs:443`), a forged EB (`LF/Client/Replies.hs:577`), and tx reply processing and settle (`LF/Client/Replies.hs:645,727`). I checked every input of `assignPeer` for writers outside that list.

1. **Pruning an earlier-ranked blocking offer** (`prune-blocker`). `pruneLeiosFetchToImmTip` drops points below the immutable tip from `ebState`, `elFocus` and every peer's offers, and does not signal (`LF/Kernel.hs:655-667`, `LF/Decision.hs:579-585`). It is called each time the immutable tip's slot advances (`N/NodeKernel.hs:884-897`). `Q`'s walk stops at the first offer that does not fit (`LF/Decision.hs:920-924,959-963,974-977`). Offers are ranked oldest first in the high tier (`LF/Decision.hs:869-880`), so a blocker below the immutable tip can be pruned while `P` stays (A1 allows `slot P' < immTip <= slot P`). Once it is gone, `P` is next in `Q`'s walk, but nothing runs the walk.

   When `Q`'s balance is positive this is harmless under A2, A7 and A8. By conservation (G1), a positive balance means some charged request of `Q` is awaiting refund, its reply is eventually processed, and that processing signals (`LF/Client/Replies.hs:336,645`). So this entry matters only for a blocker that does not fit `Q`'s empty budget. There are two candidate blockers of that kind.

   (a) A body offer larger than `Q`'s cap. Offered sizes are bounded only by the ledger's `llvMaxEbBodySize` (`C/MiniProtocol/LeiosNotify/Client/State.hs:247-249`, `ouroboros-consensus-protocol/src/ouroboros-consensus-protocol/Ouroboros/Consensus/Protocol/PolyPraos.hs:742-745`). This needs the protocol parameter `maxEndorserBlockReferencesSize` above 5 MB. Nothing in the code prevents that (`C/Leios/Types.hs:502-508`), but the tools config sets 512 KiB (`ouroboros-consensus-cardano/src/unstable-cardano-tools/Cardano/Tools/Config.hs:225`).

   (b) A closure job larger than `Q`'s cap. Jobs are built from the declared tx sizes in the EB's references, and a tx larger than `maxJobBytesSize` forms a job by itself (`LF/Jobs.hs:125-128,155-158`, `LF/Client/Replies.hs:417-418,457`). The only consensus-side check on declared sizes is the closure total against the ledger bound (`LF/Client/Replies.hs:372-373`), which the code comments put at 12 MB (`N/Network/LeiosFetch.hs:23-38`). So an EB from an adversarial issuer that declares one reference of more than 5 MB yields a job that no ordinary peer's budget ever fits. Once the other jobs are done, `pickJobs` draws that job and stops with `NextJobOverBudget` at zero balance (`LF/Decision.hs:1137-1143`), and the walk saturates there on every pass (`LF/Decision.hs:974-977`). An ordinary `Q` reaches this state by offering that point's closure, and LeiosNotify checks only that `Q` announced the point (`C/MiniProtocol/LeiosNotify/Client/State.hs:258-270`).

   I assumed that the ledger's EB decoder does not bound a single reference's declared size below 5 MB. That decoder is outside this repository and was not read. The decoder at the pin bounds only the encoding (600 kB) and rejects empty or duplicate references (`C/Leios/Types.hs:432-454`). Under that assumption, the entry is reachable with an ordinary-peer `Q`, an adversarial EB issuer, and every other assumption of A1–A9 holding, with A4 reduced to its minimum-version part. The stall lasts only until the next unrelated signal anywhere in the node. In a busy network that comes soon, but a fair trace of the model need not contain one.

2. **The clock reordering the priority tiers** (`tier-reorder`). The tiers depend on `mbHorizon`, computed from the current slot and the immutable ledger at each iteration (`LF/Kernel.hs:568-580`). A point moves from the high tier to the low tier once `slot + L < currentSlot`, and with no horizon (while syncing) everything is high tier (`LF/Decision.hs:869-880`). Neither the passing of slots nor the horizon becoming known signals. A zero-balance blocker older than `P` in the high tier goes stale before `P` does and moves behind `P`, after which `P` is first in `Q`'s walk. The preconditions are the same as entry 1, including the same ledger assumption. The blocker must stay unpruned for this route.

3. **The forecast range growing with the immutable ledger** (`forecast-growth`). `assignBody` skips a body whose bounds cannot be forecast, without blocking the walk (`LF/Decision.hs:1011-1015,1041-1043`). The forecast is from the immutable tip read at each iteration (`LF/Kernel.hs:545-564`), and the tip advances without a signal. This is not reachable as an enabler. An offer with its own bounds never forecasts. ChainSync offers carry bounds (`LF/Kernel.hs:349-353`), and merging keeps them (`LF/Decision.hs:222-227`). A LeiosNotify body offer is accepted only after a forecast to its slot from the immutable ledger read in the same transaction succeeds (`N/Network/NodeToNode/LeiosNotify.hs:149-153`, `C/MiniProtocol/LeiosNotify/Client/State.hs:241-246`), and every later iteration forecasts from that tip or a newer one, with the slot clamped to the anchor (`LF/Kernel.hs:554-564`, `LF/Decision.hs:786-792`). I assumed the forecast horizon never shrinks as the anchor advances. That is hard-fork forecasting code outside the cited files.

Events ruled out as enablers:

- Registration does not signal (`LF/Kernel.hs:265-284`) but adds no offers, and offers arrive through `recordLeiosOffer`, which signals.
- The decision's own offer drops, applied at publication without a signal (`LF/Kernel.hs:592-594`), only remove offers the walk had passed over without blocking (`LF/Decision.hs:947,955,963,976`).
- Pruning only removes focus, and an announcement that does not change focus changes nothing (`LF/Kernel.hs:492-501`).

Verdict NO-WAKE: prune-blocker reachable (conditional: no ledger cap below 5 MB on one EB reference's declared size), tier-reorder reachable (same condition), forecast-growth unreachable (conditional: the forecast horizon never shrinks as the immutable anchor advances, an assumption of the reconnaissance)

### ZERO-SIZE: size-0 body offers and the stale `requestedEbPeers` entry

**Reachability.** A LeiosNotify body offer of size 0 is rejected (`C/MiniProtocol/LeiosNotify/Client/State.hs:248-249`). A ChainSync CertRB offer takes its size from the announcement in the predecessor header (`LF/Kernel.hs:337-353`). Header validation checks only that size against the upper bound (`ouroboros-consensus-protocol/src/ouroboros-consensus-protocol/Ouroboros/Consensus/Protocol/PolyPraos.hs:734-745,780-786`). Honest forging writes the real encoded size (`ouroboros-consensus-cardano/src/shelley/Ouroboros/Consensus/Shelley/Ledger/Forge.hs:120-124`). So a size-0 offer is reachable only if an adversarial issuer signs an announcing header that states size 0 and some header after it claims a certificate. The peer `Q` that rolls those headers forward can be honest. A size-0 body always fits: `0 > budget` is false while the balance is at most the cap (`LF/Decision.hs:1016-1017`). Its charge is 0 (`LF/Decision.hs:1025-1026`), so the byte budget does not bound the reply bytes it brings. That reply can carry a body of up to 600 kB (`LF/Type.hs:234`, `C/Leios/Types.hs:444-445,507-508`).

**Every reply to it ends `Q`'s lifetime.** A body of the requested hash is either empty or not. An empty one fails to decode, because empty reference maps are rejected (`C/Leios/Types.hs:432-454`). It is then held with an empty pool and the client throws (`LF/Client/Replies.hs:317-322,338-341`). A non-empty one is taken (written, settled, `AcquiredEb` emitted, `LF/Client/Replies.hs:343-348,419`) and then fails the size check (`LF/Client/Replies.hs:349-353`). The same size check also throws after a discarded body. A wrong hash throws before the refund (`LF/Client/Replies.hs:305-308`). Each throw exits `Q`'s LeiosFetch bracket, whose release runs `removePeerFromOutstanding` (`LF/Kernel.hs:261,290-294`).

**The stale entry.** The refund is skipped when `Q` has no balance entry (`LF/Decision.hs:649-659`). That also leaves `Q` in `requestedEbPeers[P]` and `P` in `requestedEbsPerPeer[Q]`. While `Q` is registered, the entry can be absent only if `Q`'s outstanding charges are all zero, because a positive charge awaiting refund keeps the balance positive (G1). It disappears when a refund brings the balance to exactly 0 (`delIf (== 0)`, `LF/Decision.hs:653,675`). For example, `Q` has `P` at 0 and `S` at `s > 0` in flight. `S`'s refund deletes the entry, and `P`'s refund is then skipped. The design's framing, "refunded after the balance was deleted", does not produce a stale entry. Unregistering already removed `Q` from `requestedEbPeers` through `requestedEbsPerPeer` (`LF/Decision.hs:609-614`).

The stale entry does block a re-request of `P` from `Q` (`LF/Decision.hs:1008-1010`). It never matters, though. By the time it exists, `P`'s body has arrived, and the reply is already on a path that either acquires `P` or ends with a throw that tears `Q` down. Teardown removes the entry through `requestedEbsPerPeer[Q]`, which still lists `P`.

**Effect on the theorems.** G1 and G1a hold unchanged, since the skipped amount is 0. One detail for the builder: charging 0 to a lifetime with no entry creates an entry holding 0 (`Map.insertWith (+)`, `LF/Decision.hs:1025-1026`). So G1 must allow a present 0 as well as an absent entry, as "absent = 0" already does. G1b's "exactly once" needs the reading "a skipped refund releases a zero charge". Zero charges are the only ones that can be skipped while the lifetime is registered. G2 is unaffected. G3 is unaffected, because `AcquiredEb P` is emitted before the size check throws. Any auxiliary invariant that ties `requestedEbPeers` exactly to in-flight body requests is false at the pin. No theorem should rely on one.

A finding outside this verdict: for CertRB offers the offered size is the announcement's (`LF/Kernel.hs:352`). An honest `Q` that relays a header whose predecessor misstated the EB's size is therefore disconnected after delivering the body. This happens for size 0 or any other wrong size. It contradicts the comment that "an announcement's [size] has none [say]" (`LF/Decision.hs:986-992`). This is F10; see [issue-F10-certrb-declared-size.md](docs/issue-F10-certrb-declared-size.md).

Verdict ZERO-SIZE: changes-theorem no

## Decision kernel guarantees

The decision-kernel model is under [Decision/](Decision/). It transcribes the LeiosFetch decision accounting (`Outstanding.agda`) and runs it in a step machine (`Machine.agda`). Every lock-protected section and every client operation is one visible action. The theorems below are about that machine. Path keys are as in the previous section (`LF/`, `C/`, `N/`). All upstream lines are at pin `89d8569de`.

G1 accounts for charged requests at lock boundaries. G3 starts at a reachable state satisfying the full `Pending P Q` condition below. On a trace from that state, `AcquiredEb P` is emitted under `Assume` (A1–A6, A9 and R1 through `Allowed`) and witness weak fairness `FairW` for each of the nine A7/A8 service classes.

The Task 1 verdicts, with their arguments in the previous section.

- **SHARED-REG: yes.** The LeiosFetch client can keep popping after another bracket released the shared lifetime.
- **NO-WAKE:**
  - prune-blocker and tier-reorder are reachable under the ledger decoder assumption below.
  - forecast-growth cannot enable a request if the forecast horizon never shrinks as the immutable anchor advances. This was an assumption of the reconnaissance.
- **ZERO-SIZE: changes-theorem no.**

### Transcription

The model's maps are functions (`Map K V = K → Maybe V`, `Decision/Maps.agda`), and Haskell sets are duplicate-free lists. Job pools omit multiplicities. Three inputs of `decide` are free: the tier order (`fetchPriorityTiers`), the forecast, and the job pick (PRNG). `focus` and `unfocus` are free actions, because the announcement and certificate focus logic is not transcribed.

| Haskell function | Agda name | Deviations |
| --- | --- | --- |
| `LeiosOutstanding` `LF/Decision.hs:233-291` | `Outstanding.Outstanding` | Functional maps. `elFocus` is the predicate `focused`. |
| `EbFetchState` `LF/Decision.hs:325-343` | `EbFetch` (`noBody`, `bodyAcquired`) | The pool is a list of `(JobId , Job)`, with no multiplicities. |
| `LeiosJobPool`, `mkJobPool` `LF/Jobs.hs:111-158` | `JobPool` | The pool is an input of `writeDoneWithJobs`. It is checked only for distinct IDs and for disjoint, non-empty offsets (`validPool`). |
| `peerBudget` `LF/Decision.hs:841-849` | `balance`, with the private `exceedsCap` | `peerBudget` is the remaining budget `cap − balance`. The model keeps the balance (`balance`) and tests `cap < balance + size`. That test is equivalent to `size > cap − balance` while `balance ≤ cap`, which `Conservation.Guarantees.bounded` proves for every reachable state. |
| `refundEbRequest`, `refundTxRequest` `LF/Decision.hs:632-677` | same names | The model subtracts the transaction request's declared charge. Upstream subtracts received bytes. `Conservation.Guarantees.txRefund≡charge` equates the two amounts when the batch has disjoint job offsets, the reply passes the pre-refund count and per-job byte checks (`TxReplyChecks`), and the received byte total is below `2^32` (`ReplyBelowWord32`). The commitment check happens later. |
| `completeTxRequest` `LF/Decision.hs:679-706` | same name | An emptied inner job map can stay at the peer key. Upstream deletes it (`:693,706`). |
| `removePeerFromOutstanding` `LF/Decision.hs:595-630` | same name | — |
| `pruneOutstandingToImmTip` `LF/Decision.hs:573-585` | same name; actions `prune`, `sweepOffers` | The two halves of `pruneLeiosFetchToImmTip` (`LF/Kernel.hs:655-667`) are separate actions. Neither signals. |
| `acquireEbBody` `LF/Decision.hs:358-380` | same name | — |
| `assignBody`, `eEbBounds` `LF/Decision.hs:993-1043` | `decideBody`, `assignBody`, `boundAt` | The forecast is the free input `fc`. |
| `assignClosure`, `pickJobs` `LF/Decision.hs:1063-1150` | `assignClosure`, `orderJobs`, `pickFitting` | The PRNG pick is the free input `pick`. Eligible jobs that the pick omits follow in pool order. |
| `batchTxsRequests` `LF/Decision.hs:1152-1178` | `requestTxs`, `batchTxsFrom` | Greedily split the fitting pick in order at the node's 500,000-byte soft limit (`LF/Decision.hs:757-765`, `LF/Type.hs:218-219`). An oversized job forms a singleton. Each batch gets its own FIFO request, ghost ID and declared charge. Upstream keys the jobs within each batch by ID, and the model keeps them in pick order. The locked accounting charges the original pick, and `request-bytes` proves that the charges of all emitted batches sum to that pick's charge. |
| `assignPeer` `LF/Decision.hs:895-977` | `assignPeer` | Walks the offers in the order given. That order is `decide`'s free input `order`, resolved against the stored offers by `orderOffers`. |
| `fetchPriorityTiers` `LF/Decision.hs:869-880` | not transcribed | Free choice of `order`. G3 restricts the target lifetime to a permutation of its stored offers (R1). |
| `leiosFetchDecisionLoop` `LF/Kernel.hs:529-611` | `wake`, `decide`, `publish` | `wake` takes `lfcReady` (`ready`). `decide` is the locked section. `publish` is the separate publication transaction. |
| `recordLeiosOffer` `LF/Kernel.hs:299-357` | `offer`, `mergeOffer`, `mergeBound`, `mergeHalves` | The offer producers (LeiosNotify, ChainSync) are not modelled. Controls follow their shapes. |
| `withLeiosFetchPeer` `LF/Kernel.hs:241-294` | `register`, `release`, `exitLater` | Bracket exits of a shared lifetime are counted in `holders`. |
| client `go1`/`go2`/`send`/receiver `LF/Client.hs:76-168` | `pop`, `send`, `reply`, `stopClient` | The pipeline depth is a parameter. Controls use the node's 150 (`N/Network/LeiosFetch.hs:20-21`). |
| `processLeiosBlock`, `checkedEb` `LF/Client/Replies.hs:296-376` | `processBody`, `bodyDisposition` | The scalar guard enables `processBody _ P false` for encoded-body-size rejection. The `false` disposition models the refund, held-with-empty-pool update for a still-missing body, and failure that both upstream bound rejections share. A closure-only rejection with body bytes within the scalar limit has no separate transition. Upstream checks declared closure bytes after decoding (`:339-349`, disposition at `:287-295,310-314`). Hash and decode failures go through `fail`. The upstream decode rejection can also mark a missing body held. |
| `writeBodyWithLocalTxs`, `settleBody` `LF/Client/Replies.hs:410-528` | `writeDone`, `writeDoneWithJobs`, `settleBody`, `settleExtra` | `settleBody` is the first settlement and the `AcquiredEb` emission. |
| `processLeiosBlockTxs`, `settleTxs` `LF/Client/Replies.hs:612-727` | `processTxs`, `settleTxs` | — |

### Theorems

| Agda name | In plain words | Haskell functions | Assumptions |
| --- | --- | --- | --- |
| `Conservation.Guarantees.conserved` (G1) | At every reachable lock boundary, each lifetime's byte balance equals the sum of the charges of its live requests. An unregistered lifetime has no balance entry. | `assignBody`, `assignClosure`, `refundEbRequest`, `refundTxRequest`, `removePeerFromOutstanding` | none (reachable states) |
| `Conservation.Guarantees.bounded`, `word32` (G1a) | Every reachable balance is at most the lifetime's cap, and so below `2^32` when every cap is. | `peerBudget`, `assignBody`, `pickJobs` | caps below `2^32` (for `word32`) |
| `Conservation.Guarantees.exactlyOnce` (G1b) | Every issued request ID is in exactly one of the live and released ledgers. | refunds, `removePeerFromOutstanding` | none |
| `Conservation.Guarantees.refund-exact` (G1a) | A body reply subtracts exactly its request's charge without underflow. | `refundEbRequest` | Reachable state, specified arrived FIFO head `r`, matching point `pt r ≡ P`, present balance entry for the replying lifetime, and a successful `processBody l P ok` machine step. |
| `Conservation.Guarantees.txs-refund-exact` (G1a) | A transaction reply subtracts exactly its batch's charge without underflow. | `refundTxRequest` | Reachable state, specified arrived FIFO head, present balance entry and a successful `processTxs l P ok` machine step. |
| `Conservation.Guarantees.body-release-effect`, `txs-release-effect` (G1b) | Processing a live head adds that request to the released ledger. Processing a head already released by cancellation preserves both ledgers. | `processLeiosBlock`, `processLeiosBlockTxs` | Reachable state, specified arrived FIFO head and a successful processing step. The two conclusions use live and released membership, respectively. |
| `Conservation.Guarantees.release-cancels`, `fail-cancels` (G1b) | Cancellation moves exactly the lifetime's live requests to the released ledger and deletes its balance entry. | `withLeiosFetchPeer`, `removePeerFromOutstanding` | Successful release. For failure, the lifetime must also be registered and have a bracket holder. |
| `Conservation.Guarantees.released-persists`, `released-never-live` (G1b) | A released request remains released throughout finite continuations. Its ID stays outside the live ledger at every later reachable boundary, precluding a second release. | retirement, cancellation and later machine steps | Released membership and a finite continuation. ID exclusion also uses reachability of the continuation's start. |
| `Conservation.Guarantees.late-reply-free`, `late-txs-reply-free` (G1b) | A late body or transaction processing step preserves every balance entry. | `refundEbRequest`, `refundTxRequest` | Reachable state, unregistered replying lifetime and a successful processing step. |
| `Conservation.Guarantees.txRefund≡charge` | After the pre-refund count and per-job size checks for a batch, its received byte total equals its declared charge. These checks precede commitment validation, which can fail after the refund. | `processLeiosBlockTxs` `LF/Client/Replies.hs:620-658,685-690` | Disjoint job offsets, `TxReplyChecks` and a received byte sum below `2^32` (`ReplyBelowWord32`). |
| `Registry.Guarantees.decide-charges-registered` (G2) | A newly charged request belongs to the decision's locked registry snapshot. | `leiosFetchDecisionLoop` | Successful `decide` and a live member of the target state absent from the source live list. |
| `Registry.Guarantees.live-registered` (G2) | Every live charge belongs to a registered lifetime. | `leiosFetchDecisionLoop`, `withLeiosFetchPeer` | Reachable state and live request membership. |
| `Registry.Guarantees.uncharged-bound` (G2) | In every reachable state, the declared bytes of an unregistered lifetime's uncharged requests in the staged, queued, held, in-flight and arrived lists are at most its cap. | `removePeerFromOutstanding`, `leiosFetchDecisionLoop` | reachable state, lifetime not in the registry |
| `Registry.Witness.publish-after-release-run`, `queued-uncharged`, `uncharged-send-run` (G2) | A concrete run in which a publication appends a request to a lifetime released after the decision, the request carries no charge, and the client sends it. | `leiosFetchDecisionLoop` `LF/Kernel.hs:540-611`, `withLeiosFetchPeer` | realisable schedule (below) |
| `Liveness.Theorem.acquiredEb-live` (G3) | A trace from a reachable `Pending P Q` state eventually fires `settleBody _ P`. | decision loop, client, `processLeiosBlock`, `settleBody` | The full starting condition, `Assume` (A1–A6, A9 and R1) and `FairW` for each of the nine A7/A8 classes. |
| `Liveness/WitnessFairness.FairW⇒Fair` | The witness form of weak fairness implies the library's `Fair`. | — | — |
| `Controls.Concrete.prune-blocker-starves`, `tier-reorder-starves` (G4, NO-WAKE) | From a reachable, idle, unsignalled state in which `P` would be requested, no finite continuation without `wake` emits `AcquiredEb P`. | `pruneLeiosFetchToImmTip`, `fetchPriorityTiers`, `pickJobs`, `newLeiosJobPool` | ledger decoder assumption |

The checked process-trace forms are `Conservation.Guarantees.conserved-trace`, `Registry.Guarantees.decide-charges-registered-trace` and `Registry.Guarantees.live-registered-trace`. They recover a machine run from the observed actions.

The G2 publication and send witnesses have a pinned schedule on one hot connection. Here `CS` denotes `C/MiniProtocol/ChainSync/Client.hs`. The consensus pin selects ouroboros-network `bcfb5f8ec851a8b16c1d453d7df4ac0b8166065d` (`cabal.project:23-32`).

1. LeiosFetch and ChainSync join the same registration and queue. After the announcement takes focus, a validated CertRB roll-forward records the offer. The remote peer later sends a well-formed rollback before the candidate fragment's anchor and answers any remaining pipelined requests as ChainSync drains. The fragment rollback fails, and ChainSync returns `RolledBackPastIntersection` via `SendMsgDone`, exiting its bracket cleanly. The remote peer keeps the bearer open. (`LF/Kernel.hs:261-284,306-353`, `CS:915-956,1292-1314,1498-1508,1550-1570,1592-1625,2129-2132`, `N/Network/NodeToNode.hs:479-492,1506-1524`.)
2. Schedule the decision to commit the charge before ChainSync's bracket cleanup. Cleanup deletes the lifetime and the balance after the decision unlocks and before publication. Pause the ChainSync job after cleanup and before the mux records successful completion. The hot control remains `Continue` during this interval, assuming no independent demotion. Publication uses the saved queue that LeiosFetch still holds. (`LF/Kernel.hs:290-294,537-548,581-611`, `network-mux/src/Network/Mux.hs:356-381,511-525`, `ouroboros-network/lib/Ouroboros/Network/PeerSelection/PeerStateActions.hs:964-979,994-1033`.)
3. With room in mux egress, LeiosFetch pops the request while `awaitTerminate` retries on `Continue`. The pipelined driver sends it and mux egress can write it to the bearer before the paused job resumes. (`LF/Client/Replies.hs:233-267`, `LF/Client.hs:86-115,127-137`, `typed-protocols-1.2.2.0/src/Network/TypedProtocol/Driver.hs:304-307`, `ouroboros-network/framework/lib/Ouroboros/Network/Driver/Limits.hs:101-117,518-521`, `network-mux/src/Network/Mux/Egress.hs:211-218`.)

### G3 in plain words

The statement is `Liveness/Conditions.agda`'s `AcquiredEbLive`. Its starting condition is `Pending P Q s`, which combines `PendingWork`, `IdleIndices`, `written-empty`, `client-running` and `client-healthy`. Fix a point `P` and a peer lifetime `Q`. A reachable state `s` is **Pending** when all of these hold.

- `Q` is registered (`registered`).
- `Q`'s stored offers are exactly one offer, for `P`, and it advertises the body at exactly `bodySize P` (`sole-offer`, `OffersBody (bodySize P)`). That size fits `cap Q` (`initial-fit`).
- `P` is tracked as `noBody` (`missing`) and is focused (`in-focus`).
- No live request is owned by `Q` (`no-live`), and the staged request batch is empty (`unpublished-empty`).
- `Q`'s queue, held slot, in-flight list, arrived list, writing list and written slot are empty (`queue-empty` … `writing-empty`, `written-empty`).
- `Q`'s bookkeeping indices are absent (`IdleIndices`): `Q ∉ requestedEbPeers[P]`, `requestedEbsPerPeer[Q] ≡ nothing`, no job IDs under `requestedJobsPerPeer[Q]`, `requestedBytes[Q] ≡ nothing`, and no staged offer drop is for `Q` (`drops-absent`). Drops staged for other lifetimes may remain.
- The decision is signalled (`signalled`) and not running (`outside-decision`).
- `Q`'s client is running (`client-running`) and not failing (`client-healthy`).

The first settlement `settleBody _ P` is the `AcquiredEb P` emission proved by G3.

Fairness is the premise `FairW`, in witness form: from every suffix, each class eventually fires or is disabled. `FairW⇒Fair` is proved. `Liveness/FairnessStrength.liveness-implies-markov` shows that the library's `Fair` alone (continuous enabledness) would force Boolean Markov search. It is a MODEL-LEVEL proof-strength control, not an upstream execution, because its waiting steps are orphan offers for which upstream has no unbounded schedule.

### Assumptions

`Assume` checks point-level well-formedness and uses `Allowed` at the source of every step. `Fairness` supplies the nine service premises in `Liveness/Conditions.agda`.

- **A1** excludes `unfocus P` and any `prune` or `sweepOffers` cutoff past `slot P`. Pruning or unfocusing `P` removes it from the walk. (`LF/Decision.hs:573-585`.)
- **A2** excludes `release`, `fail` and `stopClient` for `Q` and permits `exitLater Q` only while `Q` is unregistered. Unregistering cancels `Q`'s charges and offers. (`LF/Kernel.hs:290-294`.)
- **A3** requires the effective bound for `P` from `Q` to exist and cover `bodySize P` at every decision. The current stored bound takes precedence. The machine uses the decision forecast only when the stored bound is absent or the offer is missing. (`eEbBounds`, `LF/Decision.hs:1041-1043`.)
- **A4** restricts every later offer by `Q` to `P` and requires a body half (minimum version). The proposed general-A4 control is discussed below.
- **A5** requires the body size `n` on every such later offer to satisfy `n ≤ cap Q`. The starting offer has its own `initial-fit` proof. An oversized body can saturate the offer walk at zero balance. (`LF/Decision.hs:959-963,1016-1017`.)
- **A6** requires the point-level predicate `wellFormed P ≡ true` in `Assume`. It abstracts the requested hash and successful body decode. (`LF/Client/Replies.hs:305-308,366-374`.)
- **A7** supplies `FairW` for `wake`, the locked `decide`, `publish`, `pop Q`, `send Q`, `processBody Q P` with either verdict, and the first settlement `settleBody _ P`.
- **A8** supplies `FairW` for the two remaining classes, `reply Q` and `writeDone Q P`. Each class must have a finite witness of firing or disabledness from every suffix. Continuous enabledness forces a firing. Upstream the receiver occupies the peer's callback through the write and settlement. (`LF/Client/Replies.hs:343-348`.)
- **A9** excludes `processBody _ P false` for every peer. In applying G3 upstream this must exclude both excess encoded body bytes and excess declared closure bytes at `checkedEb`. Both rejections can mark the body held with an empty pool without emitting `AcquiredEb P`. (`LF/Client/Replies.hs:314-322,366-376`.)
- **R1** requires every decision's order for `Q` to be a permutation of `Q`'s stored offers. `Allowed` checks it alongside A3 at that transition.

### G3 starting-condition controls

Together, `Liveness.Example.pending-reachable` and `pending-delivers-fair` give a reachable full `Pending` state and a trace that satisfies `Assume` and `FairW` and emits `AcquiredEb 7`. It is **MODEL-LEVEL** because the accepted three-byte EB and five-byte peer cap are synthetic.

- `stopped-client-starves` drops `client-running`. **MODEL-LEVEL.** It uses the synthetic fixture and keeps the bracket registered throughout its fair suffix after the client has stopped. The pinned client can drain after `Terminate`, then its bracket release unregisters the lifetime. An upstream schedule retaining registration throughout the fair suffix was not established. (`LF/Client/Replies.hs:233-240`, `LF/Client.hs:109-112,154-168`, `LF/Kernel.hs:290-294`.)
- `failing-client-starves` drops `client-healthy`. **MODEL-LEVEL.** Upstream the rejected receiver throws and tears down the connection. A2 excludes that teardown for `Q` on the suffix. (`LF/Client/Replies.hs:337-353`.)
- `pending-write-starves` drops `written-empty`. **MODEL-LEVEL.** It uses the synthetic three-byte EB and five-byte cap. At depth 150, the new request is sent, and its reply stalls behind the previous body's returned but unsettled write. Upstream the receiver processes no other reply during that callback. (`LF/Client/Replies.hs:343-348`.)
- `StaleIndex` is a counterexample to deriving clean indices from `no-live` alone. **MODEL-LEVEL.** It uses the same synthetic sizes and cap. A zero-charge refund skips unlinking, so the duplicate check still skips `P` for `Q`, even though the live charge is gone. The endpoint still has a write in progress. `stale-index-window-closes` shows that settlement, the subsequent size mismatch and teardown clear the stale index. (`LF/Decision.hs:642-659,1007-1010`, `LF/Client/Replies.hs:343-353`.)

### G4 necessity controls

The controls are in `Decision/Controls.agda` (module `Concrete`). Each is a run from `s₀`, checked by `replay … refl`, followed by a theorem over its continuations. Every free choice cites the code that makes it.

**Byte sizes.** The instance uses upstream byte counts:
- `cap = 5 000 000`, the ordinary peer's `maxRequestedBytesSizePerPeer` (`LF/Decision.hs:757-765`).
- Every EB body is 40 bytes. That is the encoding of a singleton reference map: the map header, plus one reference of `sizeEndorserBlockReference` bytes. A reference is a 32-byte hash with its 2-byte CBOR header (34 bytes) and a size of 6 000 000 encoded in 5 bytes (`C/Leios/Types.hs:391-413`).
- The forecast body bound is 524 288, the 512 KiB `maxEndorserBlockReferencesSize` of the tools config (`ouroboros-consensus-cardano/src/unstable-cardano-tools/Cardano/Tools/Config.hs:225`).
- The closure bound is 12 MiB (`Config.hs:226`).
- `P'`'s single reference declares 6 000 000 bytes. That is its whole closure (`leiosEbByteSizes` sums the declared sizes, `C/Leios/Types.hs:556-560`), and the node does not hold it, so it is missing.

The model gives every point the same 40-byte body, `P`'s included. `P`'s own references play no part in the run. The fixture preserves these comparisons:
- body ≤ forecast bound (40 ≤ 524 288);
- body within the cap (40 ≤ 5 000 000);
- job > cap (6 000 000 > 5 000 000);
- job > `maxJobBytesSize`;
- closure ≤ closure bound (6 000 000 ≤ 12 582 912).

Points are slots, and the pipeline depth is the node's 150.

**Ledger decoder assumption (strict form).** The controls need the ledger to accept an EB whose only tx reference declares a size strictly above 5 000 000 bytes, with a closure total within the closure bound. Then `checkedEb` accepts the body (`LF/Client/Replies.hs:366-374`). The ledger's EB decoder is outside this repository. The decoder at the pin bounds only the encoding and rejects empty or duplicate references (`C/Leios/Types.hs:432-454`). Task 1 found no cap on one reference's declared size, so this is an assumption about the ledger, not a fact.

**Sender.** `Q`'s offers pass the pinned *receiver* checks (cited below). `Q` need not be a stock sender. The stock LeiosNotify server relays a closure offer only after its own `AcquiredEbTxs`, and only while the announcement stays in its notify log (`C/Leios/NotifyLog.hs:207-217`, `N/Network/NodeToNode/LeiosNotify.hs:217-223`). A stock `Q` would therefore need to hold the complete closure and to have emitted `AcquiredEbTxs`. Settlement emits it when local fills or mempool transactions complete the closure (`LF/Client/Replies.hs:410-423,461-476`); fetching cannot, because the pinned codec caps a whole transaction reply at about 550 000 bytes (`LF/Type.hs:212-245`). No stock-sender schedule was established for this fixture, so the prefix uses a sender, possibly adversarial, whose offers the receiver accepts.

**Prefix `blockWord`** (`Q = 0`, `P′ = 6`, `P = 7`).

In the upstream prehistory, `Q` successfully relays a valid `MsgLeiosBlockAnnouncement` for each of `P′` and `P` on its LeiosNotify session before offering that point. Both announcements enter that receiver's per-peer state and survive until the respective offers. This supplies `announcedIt` for `P′`'s body and closure and for `P`'s body. Their validated announcements can take focus at the respective focus steps. (`N/Network/NodeToNode/LeiosNotify.hs:128-156`, `C/MiniProtocol/LeiosNotify/Client/State.hs:234-250,258-277`, `LF/Kernel.hs:450-512`.)

1. `register 0`.
2. `focus 6`: an announcement takes focus and signals (`onNewLeiosAnnouncement`, `LF/Kernel.hs:486-504`).
3. `offer 0 6 nothing (body 40)`: the LeiosNotify body offer, with no stored bound (`MsgLeiosBlockOffer`, `N/Network/NodeToNode/LeiosNotify.hs:149-153`). It is accepted because `claimed ≤ llvMaxEbBodySize` (`C/MiniProtocol/LeiosNotify/Client/State.hs:241-250`).
4. `wake`, then a decision with the forecast 524 288 (`LF/Kernel.hs:563-564`, `LF/Decision.hs:1041-1043`) and the oldest-first order `[6, 7]` (`LF/Decision.hs:869-880`). Only `P'` is offered, so its 40-byte body is requested.
5. `publish`, `pop`, `send`, `reply`.
6. `processBody 0 6 true`: 40 ≤ 524 288, and the closure total 6 000 000 is within 12 MiB (`LF/Client/Replies.hs:366-374`).
7. `writeDoneWithJobs 0 6 soloJob`, then `settleBody 0 6`. Settlement builds the pool with `newLeiosJobPool` from the missing references (`LF/Client/Replies.hs:416-418`, `LF/Decision.hs:352-356`). A reference above `maxJobBytesSize` (64 KiB, `LF/Decision.hs:763`) forms a solo job (`LF/Jobs.hs:125-128,148-158`), here of 6 000 000 bytes.
8. `offer 0 6 nothing closure`: the LeiosNotify closure offer (`MsgLeiosBlockTxsOffer`, `N/Network/NodeToNode/LeiosNotify.hs:154-156`; `checkLeiosClosureOffer`, `C/MiniProtocol/LeiosNotify/Client/State.hs:258-270`).
9. `focus 7`, then `offer 0 7 nothing (body 40)` (same producers as steps 2 and 3).
10. `wake`, then a decision with order `[6, 7]`. At balance 0, the 6 000 000-byte job exceeds the cap, so `pickJobs` stops with `NextJobOverBudget` (`LF/Decision.hs:1137-1143`), and the walk saturates at `P'` (`LF/Decision.hs:974-977`).

**Resulting state.** `blockState` satisfies:
- it is idle: no decision runs, nothing is staged, and every stage and written slot is empty (`block-idle`);
- it is unsignalled (`block-unsignalled`), so neither `wake` nor any `decide` is enabled (`block-no-wake`, `block-no-decide`);
- `P` is missing (`block-missing`).

**The two controls.**
- `tier-reorder-starves`: at `blockState`, once `P'` alone is stale, the high tier holds `P` and the low tier holds `P'`. A signalled decision with order `[7, 6]` would request `P` (`block-tier-eligible`). The passing of slots and the horizon do not signal (`LF/Kernel.hs:568-580`).
- `prune-blocker-starves`: `pruneWord` appends `prune 7` and `sweepOffers` to the prefix. The immutable tip passes `P'` but not `P`, so A1 holds, and neither step signals (`LF/Kernel.hs:655-667`, `N/NodeKernel.hs:884-897`). In `pruneState`:
  - `Q`'s sole stored offer is the body at `P` (point 7, `prune-offers`);
  - `P` is missing and `P'` is untracked (`prune-tracked`);
  - the spot-checked `Pending` clauses hold (`prune-near-pending`), but the state is not signalled (`prune-unsignalled`);
  - a signalled decision would request `P` (`prune-eligible`).

**Strength.** Both theorems have the form `Run X w t′ → All (_≢ wake) w → nAcqEbP 7 w ≡ 0`. `Run` is a finite run, so the statement is about every finite continuation that contains no `wake`. Such a continuation keeps the state idle, so no settlement is enabled. This shows reachable stalls in which an eligible `P` waits for an unrelated signal. These results do **not** show that `Pending.signalled` is necessary for G3. That would need a `FairW` starvation trace from `pruneState` satisfying the other `Pending` clauses and the G3 assumptions, and none was built. The tier-reorder state also stores two offers, so it does not isolate `signalled`.

**Deleted and unbuilt controls.**
- **`tight-bounds-blocks` (A9) was deleted.** The proposed upstream schedule obtained the low bound by anchor clamping: `P` is older than the immutable anchor and so gets the anchor's view (`LF/Kernel.hs:551-563`). That needs the immutable tip past `slot P`, which violates A1. No alternative schedule was established. The model-level run, in which another peer's `processBody _ P false` holds `P` with an empty pool so that no `settleBody _ P` is ever enabled, is therefore not shipped. A9 remains an assumption. The code behaviour it guards against is cited (`LF/Client/Replies.hs:316-322`: held with an empty pool, "never emitted as acquired").
- **`oversized-blocks` (A4 general, "the walk stops before `P` forever") was deleted.** No upstream forever schedule was established for the proposed witness. The pinned code establishes the following:
  - `fetchPriorityTiers` ranks the non-stale tier oldest first and the stale tier newest first, and ranks everything oldest first when the horizon is unknown (`LF/Decision.hs:869-880`).
  - An older over-budget `P'` therefore ranks before `P` while neither is stale.
  - `P` moves ahead of `P'` when `P'` alone becomes stale, or when both are stale (newest first).
  - A newer over-budget offer ranks before `P` once both are stale, and the pruner removes it only after `P`.
  - Neither a rank change nor pruning signals the loop (`LF/Kernel.hs:568-580,655-667`).

  A forever claim over all continuations also fails in the model, because other peers can fetch `P` and the decision order is free. A fair-trace control for the case where both offers are stale was not built. The reachable unsignalled part is covered by the NO-WAKE controls above.
- **`forecast-growth`** has no control. Task 1 ruled it out as an enabler conditional on the forecast horizon never shrinking as the immutable anchor advances. The pinned forecast monotonicity property was assumed.

### Module layout

[Decision/](Decision/) holds the transcription (`Maps`, `Outstanding`, `Machine`) and the four endpoints `Conservation` (G1), `Registry` (G2), `Liveness` (G3) and `Controls` (G4, with `Controls/Parts`). `Liveness.agda` assembles G3 from the modules in [Decision/Liveness/](Decision/Liveness/), which has no README of its own:

- statement and fairness: `Conditions`, `WitnessFairness`, `WitnessProgress`, `CheckedProgress` (native-prefix views of checked traces);
- shared step facts: `MachineParts`, `EnabledStages`, `ConcreteTrace`, `WaitingParts`, `WireEffects`;
- the progress chain from the pending boundary to first settlement (`PendingProgress` composes S1 with S2–S6): `PendingStart`, `PendingFrame`, `DecisionTarget`, `DecisionLock`, `DecisionCharge`, `DecisionEB`, `ChargedProgress`, `BatchPersistence`, `Publication`, `PipelinePlacement`, `PipelineProgress`, `RequestPoint`, `BodyCallback`, `BodyProcessing`, `NoBodyStep`, `NoBodyInvariant`, `ProcessingProgress`, `ReturnedWrite`, `Settlement`;
- the examples and controls re-exported as `Liveness.Example`: `Concrete`, `Delivery`, `FairDelivery`, `StoppedClient`, `FailingClient`, `FailureHistory`, `PendingWrite`, `PendingWriteHistory`, `FairnessStrength` (with `DelayedWakeTrace`, `DelayedWakeRun`, `DelayedWakeFair`) and `StaleIndex`.

### Limits

- The G3 modules' import closure contains the two LEM-derivable postulates in `Semantics/LTL/Traces_Based.agda`, at `:437` (`⟦G⟧⇒⟦G⟧⁺`) and `:733` (`¬G⇒F¬`). Both follow from one `dne`, as `Semantics/LTL/ClassicalFromLEM.agda` shows. No G3 proof names them. So `Liveness.agda` is checked without `--safe`, while G1 (`Conservation`), G2 (`Registry`) and `Controls` pass `--safe`.
- `Controls/Parts.agda` repeats the reflection helper of `Liveness/MachineParts`, because that module opens `Liveness/Conditions` and with it the postulates.
- The NO-WAKE theorems quantify over finite continuations without `wake`.
- Non-goals (design §3):
  - `AcquiredEbTxs` liveness, closure completeness and job-multiplicity bookkeeping;
  - the F1–F5 defects;
  - LeiosDB durability: the goal is the emission, not storage;
  - tier fairness across many points, the PRNG distribution and timing;
  - codecs, mux, the connection manager and peer selection;
  - a Haskell QuickCheck property.

To typecheck, run these from the library root, one at a time:

```
agda +RTS -M12G -RTS --safe Cardano_network/LeiosFetchKernel/Decision/Conservation.agda
agda +RTS -M12G -RTS --safe Cardano_network/LeiosFetchKernel/Decision/Registry.agda
agda +RTS -M12G -RTS --safe Cardano_network/LeiosFetchKernel/Decision/Controls.agda
agda +RTS -M12G -RTS Cardano_network/LeiosFetchKernel/Decision/Liveness.agda
```
