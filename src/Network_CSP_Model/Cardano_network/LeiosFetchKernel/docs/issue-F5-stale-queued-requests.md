## LeiosFetch sends queued requests for points that have since been pruned or are no longer focused

**Version:** `main` at `89d8569de`. `C/` stands for `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/`.

### What happens

The decision loop checks focus and the immutable tip when it **assigns** work. It then appends the requests to the peer's queue `lfpRequestsToSend` (`C/MiniProtocol/LeiosFetch/Kernel.hs:603`), and the peer's client sends them later, one at a time, as its pipeline allows.

Nothing removes a request from that queue once it has been appended:
- **Pruning ignores the queue.** `pruneOutstandingToImmTip` (`C/MiniProtocol/LeiosFetch/Decision.hs:579-585`, called at `Kernel.hs:657`) drops points below the immutable tip from `ebState` and `elFocus`, but does not touch `lfpRequestsToSend`.
- **Sending does not re-check.** `nextLeiosFetchJob` (`C/MiniProtocol/LeiosFetch/Client/Replies.hs:253-258`) pops the head of the queue and sends it, with no check of focus or of the pruned slot.

So a request for a point that has since been pruned, or whose election focus moved elsewhere on a certificate, is still sent.

### Consequences

- **Wasted bandwidth and server work.** The peer serves a body or a transaction batch that the client then discards: `settleBody` takes its "evicted" branch for a point no longer in `ebState` (`Replies.hs:411-413`). If the point is below the peer's promoted slot, the request can also hit the unservable-offer case reported separately, and get this node disconnected.
- **The byte budget stays charged.** Each queued request holds its share of the peer's budget (5 MB, or 60 MB for a big-ledger peer; `Decision.hs:756`, `peerBudget` at `Decision.hs:843`) until its reply arrives. Meanwhile the scheduler may refuse that peer work for fresh focused points (`BodyOverBudget` / `NextJobOverBudget`, `Decision.hs:957-963`, `1137-1140`). Holding the budget is right for requests already sent, since their bytes are still coming. For requests still queued it reserves budget for work nobody wants.
- **The stated guarantee fails on the wire.** "Nothing is requested for a point that is not focused" holds at assignment time but not on the wire.

The existing TODO at `pruneOutstandingToImmTip`, "still more it could prune (e.g. abandoned in-flight EB requests)", points at the same gap.

### Related: transaction batches whose jobs are already done

The same missing check also lets a queued transaction batch go out after its jobs have been completed, **while the point stays focused and unpruned**. The scheduler may give the same job to more than one peer: `pickLeastRequestedJobExcept` excludes only the jobs the chosen peer already has in flight (`C/MiniProtocol/LeiosFetch/Jobs.hs:183-189`). When one peer's batch settles, `completeTxRequest` removes its jobs from the EB's job pool and from **that** peer's in-flight set (`C/MiniProtocol/LeiosFetch/Decision.hs:679-690`). Another peer's copy of the same job stays queued and charged, and `nextLeiosFetchJob` still sends it (`Replies.hs:253-258`). The reply is refunded and its transactions are discarded as no longer pending (`Replies.hs:641-647`).

The job pool for a point is fixed when the body's write lands. So a job also stays pending, and can still be assigned and sent, after the node has obtained the same transaction at another point. The NOTE above `leiosFetchLogicIteration` acknowledges this and asks whether the client "could check again just before it sends the request" (`Decision.hs:778-782`).

This is an efficiency cost only: one wasted request and its reply bytes, and the peer's budget held until the reply arrives. The closure is still correct and `AcquiredEbTxs` is emitted once. A concrete schedule with honest peers A and B, where points `P` and `Q` both reference transaction `T`:

```mermaid
sequenceDiagram
    participant B as Peer B
    participant N as Node (LeiosFetch client)
    participant A as Peer A
    B->>N: body of P (T not held)
    Note over N: job pool of P = {J} (J fetches T)
    A->>N: body and closure of Q
    Note over N: T now stored at Q, but J still pending at P
    A-->>N: offers P's closure
    B-->>N: offers P's closure
    Note over N: one decision pass assigns J to A and to B, charging both budgets
    N->>A: BlockTxsRequest P {J}
    A->>N: txs for J
    Note over N: completeTxRequest: J done, P's pool empty, P still focused
    N->>B: BlockTxsRequest P {J} (popped from queue, no re-check)
    B->>N: txs for J
    Note over N: refund B, discard bytes as redundant
```

### Possible fix

Filtering `lfpRequestsToSend` when pruning is **not enough** on its own. A prune can land (a) after the decision loop has charged a request under `lfcOutstanding` but before it appends it to the queue (`Kernel.hs:540,589-603`), and (b) after `nextLeiosFetchJob` has popped a request but before the client sends it, which can be a long wait at full pipeline depth (`Client.hs:116-121`). Both requests escape the filter.

The robust fix checks the point immediately before the request goes on the wire: if it is pruned or no longer focused, drop the request and refund its bytes (the per-request refunds are already gated on the peer still being tracked, `Decision.hs:632-640`). Filtering the queue on prune can be kept as an optimisation that frees budget earlier.

The same check at send time can also drop the jobs of a transaction batch that are no longer pending in the point's job pool, and send only the rest, or nothing. That covers the related case above. Covering the cross-point case as well needs the transactions' hashes, as the existing NOTE says.

### Proposed fix

Commit [`0ef7318d8`](https://github.com/RandallYe/ouroboros-consensus/commit/0ef7318d8da638325d47fd948ba7ed23aaf08562) on branch [`leiosfetch-fixes-89d8569de`](https://github.com/RandallYe/ouroboros-consensus/tree/leiosfetch-fixes-89d8569de) re-checks each queued request under `lfcOutstanding` right before it is sent. For this, `nextLeiosFetchJob` now returns a new `MkDeferredLeiosFetchJob`, listed as Breaking in the changelog. A body request is dropped if its point was pruned or is no longer focused. A transaction request is trimmed to the jobs still pending in its point's job pool, or dropped if none is; this covers the related case above. The dropped bytes are refunded and the dropped jobs are removed from the peer's in-flight set.

The commit adds `test_partlyCompletedBatchStillQueued`, where B's batch is trimmed to the one job A's reply left pending. It replaces `test_staleBodyAtFullDepth` with `test_staleBodyAfterTaken`, where the point is pruned after the client took the request off the queue: after the F3 fix the client no longer holds a job at full depth, so that state cannot occur.

One gap is left for discussion: a transaction batch for a point that lost its focus but was not pruned is still sent.

### Reproduction

Branch [`leiosfetch-repro-tests-89d8569de`](https://github.com/RandallYe/ouroboros-consensus/tree/leiosfetch-repro-tests-89d8569de) adds Haskell tests on top of `89d8569de`, in commits `d0bd1c4f6` (F3, F5, F8b) and `ace440d3d` (F1, F10, F2). They change test code only, and they assert the intended behaviour, so they **fail at this commit**. Each sits in a tasty group whose name starts with `Repro`.

All tests are in `consensus-diffusion-test`. They call the real decision pass `leiosFetchLogicIteration`, feed its requests to `nextLeiosFetchJob` and the real pipelined client, and observe the first message the client sends with [`firstRequest`](https://github.com/RandallYe/ouroboros-consensus/blob/leiosfetch-repro-tests-89d8569de/ouroboros-consensus-diffusion/test/consensus-test/Test/Consensus/Leios/LeiosFetch/Replies.hs#L519-L530).

Group `Repro F5 stale body requests`:
- [`test_staleBody`](https://github.com/RandallYe/ouroboros-consensus/blob/leiosfetch-repro-tests-89d8569de/ouroboros-consensus-diffusion/test/consensus-test/Test/Consensus/Leios/LeiosFetch/Replies.hs#L532-L552) assigns body requests for slot 5 and slot 7. It then prunes to slot 6 (`Pruned` case) or moves the election's focus to a rival EB (`Refocused` case), and starts the client. At `89d8569de` both cases fail the same way. The stale slot-5 request is sent first, and both requests stay charged:

  ```
  expected: (SentBody (7, …), Just 71)
   but got: (SentBody (5, …), Just 142)
  ```

- [`test_staleBodyAtFullDepth`](https://github.com/RandallYe/ouroboros-consensus/blob/leiosfetch-repro-tests-89d8569de/ouroboros-consensus-diffusion/test/consensus-test/Test/Consensus/Leios/LeiosFetch/Replies.hs#L554-L585): the client holds the slot-5 request at full depth while the point is pruned. It sends that request once the earlier reply arrives, with the same result as above. This test uses real time and waits up to one second for the client to take the request.
- [`test_freshBodySent`](https://github.com/RandallYe/ouroboros-consensus/blob/leiosfetch-repro-tests-89d8569de/ouroboros-consensus-diffusion/test/consensus-test/Test/Consensus/Leios/LeiosFetch/Replies.hs#L587-L598) is a control: with nothing stale, the requests go out in order. It passes.

Group `Repro F8b completed transaction jobs` covers the related case above:
- [`test_completedBatchStillQueued`](https://github.com/RandallYe/ouroboros-consensus/blob/leiosfetch-repro-tests-89d8569de/ouroboros-consensus-diffusion/test/consensus-test/Test/Consensus/Leios/LeiosFetch/Replies.hs#L606-L643): one decision pass gives the same transaction job to peers A and B. A's reply settles it while the point stays focused, and B's queue still holds its batch followed by a fresh body request. At `89d8569de` B sends the completed batch, stays charged for it, and still lists the job as in flight:

  ```
  expected: (SentBody (7, …), Just 71, Nothing)
   but got: (SentTxs (5, …) [0,1], Just 84, Just (fromList [((5, …), fromList (0 :| []))]))
  ```

Run them with:

```
cabal test consensus-diffusion-test --test-options="-p '/Repro F5/ || /Repro F8b/'"
```

At the fix commit [`0ef7318d8`](https://github.com/RandallYe/ouroboros-consensus/commit/0ef7318d8da638325d47fd948ba7ed23aaf08562), `test_staleBody` (both cases) and `test_completedBatchStillQueued` pass, and `test_staleBodyAtFullDepth` is replaced by `test_staleBodyAfterTaken`, which passes (see "Proposed fix").

### How found

Found by reading the code. A small Agda model (one point, one peer) reproduces the stale send, shows by two traces that filtering the queue on prune misses both cases above, and proves that the check-at-send fix never commits a request after its check has observed the prune. A request committed just before the prune can still be sent, but only within the non-blocking step from the check to the send.
