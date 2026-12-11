## LeiosFetch client sends a job it already dequeued after the stop signal, and at full depth waits blind to it

**Version:** `main` at `89d8569de`. `C/` stands for `ouroboros-consensus/src/ouroboros-consensus/Ouroboros/Consensus/`.

### What happens

`leiosFetchClientPeerPipelined` (`C/MiniProtocol/LeiosFetch/Client.hs:76-170`) waits on `next`, which prefers the stop signal over a new job (`orElse`, lines 90-91). When `next` returns a job while `depth` requests are already outstanding, the client takes the job off the peer's queue and blocks in `Collect Nothing` (lines 116-121):

```haskell
| natToInt n >= depth -> Collect Nothing (\MkC -> send stop m job)
```

While it is blocked there:

1. **It does not see `Terminate`.** It notices the stop signal only after one reply has arrived **and been fully handled**. A handler runs normally until the client starts draining, so this includes the handler's LeiosDB write wait (`C/MiniProtocol/LeiosFetch/Client/Replies.hs:343`).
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

### Proposed fix

Commit [`281c89dc2`](https://github.com/RandallYe/ouroboros-consensus/commit/281c89dc25b8263f755925bba3ee991464899aa4) on branch [`leiosfetch-fixes-89d8569de`](https://github.com/RandallYe/ouroboros-consensus/tree/leiosfetch-fixes-89d8569de) follows LeiosNotify. At full depth the client takes no job; it waits for either the stop signal or a reply that has already been handled, so `Collect` only blocks briefly. The client also checks the stop signal right before each send. If it is stopping, it drops the job it took; `unregister` releases that job's accounting.

### Reproduction

Branch [`leiosfetch-repro-tests-89d8569de`](https://github.com/RandallYe/ouroboros-consensus/tree/leiosfetch-repro-tests-89d8569de) adds Haskell tests on top of `89d8569de`, in commits `d0bd1c4f6` (F3, F5, F8b) and `ace440d3d` (F1, F10, F2). They change test code only, and they assert the intended behaviour, so they **fail at this commit**. Each sits in a tasty group whose name starts with `Repro`.

Both tests are in `consensus-diffusion-test`, group `Repro F3 stop priority`. They reuse the pipelined-client harness `runClient` in IOSim.

- [`test_stopAtFullDepth`](https://github.com/RandallYe/ouroboros-consensus/blob/leiosfetch-repro-tests-89d8569de/ouroboros-consensus-diffusion/test/consensus-test/Test/Consensus/Leios/LeiosFetch/Client.hs#L77-L90): depth 2, jobs `[1,2,3]` queued at time 0, each reply delayed by 10, stop at time 5. At `89d8569de` the client handles reply 1, sends request 3 at time 10 and sends `MsgDone` at 30:

  ```
  expected: ([(Time 0s,1),(Time 0s,2)], [], [Time 20s])
   but got: ([(Time 0s,1),(Time 0s,2),(Time 10s,3)], [1], [Time 30s])
  ```

  (request sends, handled replies, `MsgDone` times).
- [`test_stopAfterDequeue`](https://github.com/RandallYe/ouroboros-consensus/blob/leiosfetch-repro-tests-89d8569de/ouroboros-consensus-diffusion/test/consensus-test/Test/Consensus/Leios/LeiosFetch/Client.hs#L92-L102): below full depth, the stop is signalled right after the client takes job 2. At `89d8569de` job 2 is still sent:

  ```
  expected: [(Time 0s,1)]
   but got: [(Time 0s,1),(Time 1s,2)]
  ```

Run them with:

```
cabal test consensus-diffusion-test --test-options="-p '/Repro F3/'"
```

Both tests pass at the fix commit [`281c89dc2`](https://github.com/RandallYe/ouroboros-consensus/commit/281c89dc25b8263f755925bba3ee991464899aa4). The second test is strict: a fix that only makes taking and sending a job one step would still fail it.

### How found

Found by reading the code. A small Agda model of the client loop (depth 2) reproduces both late-request cases and the blind wait at full depth, and proves that the LeiosNotify-style client never commits a request after its STM decision has observed the stop signal. A request committed just before `Terminate` can still be sent, but only within the non-blocking step from that decision to the send, as in LeiosNotify.
