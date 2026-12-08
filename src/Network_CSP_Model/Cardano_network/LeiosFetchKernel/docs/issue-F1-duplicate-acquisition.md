## LeiosFetch can emit `AcquiredEb` / `AcquiredEbTxs` twice for one point if the client thread is cancelled during settle

**Version:** `main` at `89d8569de`. Paths below are under `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/`.

### Contract

`Leios/Acquisitions.hs:27-28` says:

> LeiosFetch emits each at most once per point: 'AcquiredEb' once the LeiosDB holds the point's body, and 'AcquiredEbTxs' once it holds its closure.

### What the code does

`settleBody` (`MiniProtocol/LeiosFetch/Client/Replies.hs:410-432`) broadcasts inside the `modifyMVar` body, before the new state is installed:

```haskell
traces <- modifyMVar lfcOutstanding $ \outstanding ->
  case Map.lookup point (ebState outstanding) of
    ...
    Just (MkEbState onset NoBody) -> do
      ...
      atomically $ lfcNotify $ AcquiredEb point (encodeEndorserBlockSize eb)   -- broadcast commits here
      when (Jobs.nullJobPool jobPool) $
        atomically $ lfcNotify $ AcquiredEbTxs point
      pure ( acquireEbBody point jobPool outstanding , ... )                   -- installed only after return
```

`modifyMVar` runs its body with asynchronous exceptions unmasked, and on an exception it puts back the **old** value.
If the client thread is cancelled after the `atomically` and before the body returns, then:

1. `AcquiredEb point` has already been broadcast;
2. `lfcOutstanding` goes back to `NoBody` for that point.

The next settle of a body for that point therefore takes the `NoBody` branch again and broadcasts `AcquiredEb point` a second time. That body can come from:
- a redundant request already in flight to another peer, or
- a new request, because the point is still focused and in `NoBody`.

`settleTxs` (`Replies.hs:711-726`) has the same shape for `AcquiredEbTxs`. After a cancellation, the closure-completing branch is restored to its non-null "before" pool and can fire again. The forged-EB path (`Replies.hs:572-576`) also broadcasts inside `modifyMVar`, although that thread is less exposed to cancellation.

The cancellation is routine: the LeiosFetch client is a mini-protocol thread, and it is cancelled when its connection or mux ends. Examples are a peer disconnect, a sibling mini-protocol failing, or a demotion timeout.

### Consequences

- **The documented contract is violated.**
- **Duplicate offers, likely disconnects.** `leiosOfferRelay` (`Leios/NotifyLog.hs:211-217`) appends a second `NotifyBlockOffer` / `NotifyBlockTxsOffer` for the point while it is still announced; `appendNotifyLog` (`Leios/NotifyLog.hs:130-142`) does not deduplicate. A downstream LeiosNotify client treats a repeated offer from the same peer as a protocol violation (`ExnLeiosRepeatedBlockOffer` / `ExnLeiosRepeatedClosureOffer`, `MiniProtocol/LeiosNotify/Client/State.hs:234-238,262-266`) and disconnects (`Network/NodeToNode/LeiosNotify.hs:149-156,175-189`). So if the server forwards both log entries, every downstream peer that already received the first offer drops its connection to this node.
- **Extra ChainSel work.** `acquiredEbsRunner` (`Storage/ChainDB/Impl/Background.hs:182-196`) inserts the point into an idempotent set, so the duplicate is harmless there, apart from an extra `addReprocessLeiosEb`.
- **Wasted fetch traffic.** Between the restore and the second settle, the fetch state says `NoBody` although the node has announced the body, so the decision loop may fetch it again.

### Suggested fix

Run the emit and the install together with asynchronous exceptions masked, for example with `modifyMVarMasked` (or `mask_` around the emit plus the returned state).

`writeTChan` on the broadcast channel never retries. So under `mask` the `atomically` is not an interruption point, and the broadcast and the `putMVar` of the new state happen together or not at all.

Moving the emit to **after** `modifyMVar` returns is not a fix. A cancellation between the install and the emit would then lose the acquisition for good: later replies see `BodyAcquired` and take the "extra" branch. ChainSel would then never learn that the closure is held.

### Proposed fix

Commit [`52086f902`](https://github.com/RandallYe/ouroboros-consensus/commit/52086f9028f4c5dadf3e4f69b9d868d4da2122d5) on branch [`leiosfetch-fixes-89d8569de`](https://github.com/RandallYe/ouroboros-consensus/tree/leiosfetch-fixes-89d8569de) runs the emit and the install under `modifyMVarMasked` in `settleBody`, `settleTxs` and the forged-EB path. `settleBody` also emits both acquisitions in one STM transaction, so they happen together or not at all.

The repro-branch test below shows the bug, but it cannot show the fix: it still passes with the mask removed. The fix commit therefore replaces it with an IOSimPOR property of the same name, which explores the schedules where the cancellation lands during the settle. It fails without the mask and passes with it.

### Reproduction

Branch [`leiosfetch-repro-tests-89d8569de`](https://github.com/RandallYe/ouroboros-consensus/tree/leiosfetch-repro-tests-89d8569de) adds Haskell tests on top of `89d8569de`, in commits `d0bd1c4f6` (F3, F5, F8b) and `ace440d3d` (F1, F10, F2). They change test code only, and they assert the intended behaviour, so they **fail at this commit**. Each sits in a tasty group whose name starts with `Repro`.

- [`test_cancelledDuringSettle`](https://github.com/RandallYe/ouroboros-consensus/blob/leiosfetch-repro-tests-89d8569de/ouroboros-consensus-diffusion/test/consensus-test/Test/Consensus/Leios/LeiosFetch/Replies.hs#L977-L992) in `consensus-diffusion-test`, group `Repro F1 cancelled settle`, runs in IOSim with a fixed schedule. A peer's reply settles the body while the mempool already holds its transactions, so `settleBody` emits both `AcquiredEb` and `AcquiredEbTxs` inside `modifyMVar`. The test cancels the settling thread right after the second emit. Then a second peer's reply for the same body arrives.

At `89d8569de` both acquisitions are emitted twice, and the point is back in `NoBody` after the cancellation:

```
expected: ([AcquiredBody p, AcquiredClosure p], True)
 but got: ([AcquiredBody p, AcquiredClosure p, AcquiredBody p, AcquiredClosure p], False)
```

Run it with:

```
cabal test consensus-diffusion-test --test-options="-p '/Repro F1 /'"
```

(the trailing space keeps the pattern from also matching `Repro F10`). The test passes at the fix commit, but it also passes with the mask removed; see "Proposed fix" for the property that tells the two apart.

### How found

Found by reading the code while building a small formal model of the LeiosFetch client.
