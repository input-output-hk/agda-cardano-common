## LeiosFetch client sends a job it already dequeued after the stop signal, and at full depth waits blind to it

**Version:** `main` at `a030e37fe`. `C/` stands for `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/`.

### What happens

`leiosFetchClientPeerPipelined` (`C/MiniProtocol/LeiosFetch/Client.hs:76-170`) waits on `next`, which prefers the stop signal over a new job (`orElse`, lines 90-91). When `next` returns a job while `depth` requests are already outstanding, the client takes the job off the peer's queue and blocks in `Collect Nothing` (lines 116-121):

```haskell
| natToInt n >= depth -> Collect Nothing (\MkC -> send stop m job)
```

While it is blocked there:

1. **It does not see `Terminate`.** It notices the stop signal only after one reply has arrived **and been fully handled**. A handler runs normally until the client starts draining, so this includes the handler's LeiosDB write wait (`C/MiniProtocol/LeiosFetch/Client/Replies.hs:316`).
2. **It then sends the job it already took** (`send stop m job`). Only after that does it check `next` again, see the stop signal, and start draining.

The same holds below full depth. Once `next` has returned a job, `go2` sends it without consulting the stop signal again: with outstanding requests it first runs `Collect (Just $ send stop n job) (\MkC -> send stop m job)` (lines 122-125), which collects a ready reply if there is one and then sends the held job. So any job the client has already taken is sent even if `Terminate` arrived in the meantime; at full depth the client additionally waits blind for one reply first.

So after the node tells the client to stop, the client may still send one more request whose reply it will ignore, and at full depth it first waits for one full reply. That contradicts the function's own doc comment, "If it could both stop and send a job, it stops."

### Comparison with LeiosNotify

The LeiosNotify client avoids exactly this. At full depth it blocks until a reply has arrived, in the same STM transaction that checks `checkDone`, before it calls `Collect Nothing`. In its own words: "We can only call Collect if it would only block ephemerally. That way we're always able to send MsgQuit as soon as the Diffusion Layer commands us to." (`C/MiniProtocol/LeiosNotify/Client.hs:151-184`).

### Impact

The impact is small: shutdown is slower and there is one wasted request. Nothing is unsafe.
- The client sends `MsgDone` late. The ignored request costs the server one EB body or transaction batch, up to about 600 KB.
- The delay is one reply's full handling time. Whatever is slow at that moment bounds it: the peer, or the local LeiosDB write.
- The hot-demotion timeout bounds it in the end.

### Possible fixes

- Follow LeiosNotify: give the stop signal priority everywhere. Never take a job at full depth; at full depth wait on `awaitStop` `orElse` "a reply has arrived"; and when holding a job, check `awaitStop` immediately before sending it, dropping the job (its accounting is released when the peer unregisters) if the client is stopping.
- Collecting before taking a job at full depth alone is not enough: it removes the blind wait but a job taken below full depth is still sent after `Terminate`.

### How found

Found by reading the code. A small Agda model of the client loop (depth 2) reproduces both late-request cases and the blind wait at full depth, and proves that the LeiosNotify-style client never commits a request after its STM decision has observed the stop signal. A request committed just before `Terminate` can still be sent, but only within the non-blocking step from that decision to the send, as in LeiosNotify.
