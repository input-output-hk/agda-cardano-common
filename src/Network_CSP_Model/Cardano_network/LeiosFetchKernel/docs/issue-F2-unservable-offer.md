## LeiosFetch server disconnects an honest peer that requests an uncertified EB it was offered, once the EB falls below the promoted slot

**Version:** `main` at `a030e37fe`. Paths are relative to the repository root. `C/` stands for `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/`, and `D/` for `ouroboros-consensus-diffusion/src/ouroboros-consensus-diffusion/Ouroboros/Consensus/`.

### Summary

Node A offers an uncertified endorser block at point P to an honest downstream peer B. Later A's ChainDB promotes past P's slot. From then on A cannot read P's body, even if the volatile row is still there. If B now requests P, A throws `ExnLeiosUnknownBlockRequested` and the connection is torn down. B did nothing wrong: it requested a point A offered, and that point was still within B's own fetch horizon. Nothing in the protocol withdraws an offer.

### The steps

1. **A offers P while P is announced and readable.** `leiosOfferRelay` turns A's acquisition into a `NotifyBlockOffer` while P's announcement is in the notify log (`C/Leios/NotifyLog.hs:211-217`). A's per-peer LeiosNotify server relays it to B (`D/Network/NodeToNode/LeiosNotify.hs:212-223`).

2. **B keeps P until B's own immutable tip passes it.** B's fetch state drops a point only when B's immutable tip passes P's slot (`pruneOutstandingToImmTip`, `C/MiniProtocol/LeiosFetch/Decision.hs:579-585`). Until then B may request P from A, for example after its byte budget for A frees up.
   - A request already queued for A is sent without re-checking focus. So it can even go out after B's own prune.

3. **A's ChainDB promotes past P.** `copyToImmutableDB` first copies the EBs **certified** by the blocks being copied into the LeiosDB's immutable partition. It then advances the LeiosDB's promoted slot to the newest copied block, and only after that appends the blocks to the ImmutableDB (`C/Storage/ChainDB/Impl/Background.hs:217-222, 245-246, 276-281`). An uncertified P is never copied.

4. **A's reads of P now go to the immutable partition.** `readPartition` reads the immutable partition for any point older than the promoted slot, without trying the volatile one first (`C/Storage/LeiosDB/Impl/SQLite/Read.hs:116-140`). So `lookupEbBody` returns `Nothing` for P even while P's volatile row still exists.

5. **A throws on B's request.** `serveEb` throws `ExnLeiosUnknownBlockRequested` on `Nothing` (`D/Network/NodeToNode/LeiosFetch.hs:118-127`), and the exception tears down the connection. `serveTxs` does the same for a `BlockTxsRequest` at P (`D/Network/NodeToNode/LeiosFetch.hs:136-153`).

The code already notes the problem in two places:
- the `-- TODO Disconnect a client that requests what the node never offered it.` comments at `serveEb` and `serveTxs` say a request should be fatal only for what was never offered;
- the comment on `settleBody` (`C/MiniProtocol/LeiosFetch/Client/Replies.hs:365-372`) says that keeping fetch state and LeiosDB promotion in step depends only on timing.

### Why the configuration does not prevent it

`maxAnnouncementAgeSend` and its margin (`C/MiniProtocol/LeiosNotify/Client/Announcements/Validation.hs:394-420`) make sure B accepts the **offer**: it arrives before P falls behind B's immutable tip. They put no bound on when B sends the **request** relative to A's promoted slot. Two things make the window real:
- B's horizon ends at **B's** immutable tip, while A's readability ends at **A's** promoted slot. A node whose chain runs ahead of B's, or whose immutable tip moved first, closes its window before B does.
- B can hold P for a long time before requesting it, for example while A's budget is occupied.

### Impact

This is a liveness problem and causes connection churn; nothing is unsafe. An honest peer is disconnected for following the protocol and must reconnect, and the body is not served.

It needs an uncertified EB that B still wants, plus a request that lands between A's promotion and B's own prune. That should be rare when the immutable tip is hours old. It is more likely on networks where the immutable tip is minutes old, such as test networks, and where peers' chains differ.

### Possible fixes (for discussion)

- **Serve from the volatile partition while the row survives.** Make `readPartition` try the volatile partition when the immutable one has no row. This narrows the window to "until GC deletes the row" but does not close it.
- **Answer instead of throwing.** For a point the server offered to this peer but can no longer serve, give a negative answer (a new message) or end the session cleanly. Keep the throw for points never offered, as the existing TODO intends. This needs a per-peer record of offers, which that TODO implies anyway.
- **Requester side.** B could stop requesting from A points older than A's last announced or offered horizon. B does not know A's promoted slot, so this can only be a heuristic.

### How found

Found by reading the code while building a small formal model of the LeiosFetch client. The interleaving above is reachable in that model. The model's preconditions come from the code cited here.
