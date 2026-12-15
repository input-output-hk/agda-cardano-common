# Source replays

The replays below use named pinned Haskell revisions and explicit fixtures.
Increments 73, 78 and 99 compare the source-derived model's candidates with
pristine CM or Server operations. Increment 100 reports both pristine controls
and a separately patched prototype. [Issues and classifications](../reviews/connection-management-identified-issues-summary.md),
[model and prototype ordering](../docs/design/DesignContract.md#model-and-prototype-ordering).

## Handshake receive deadline

On 26 November 2026, [HandshakeDeadline.hs](HandshakeDeadline.hs) exercised the
handshake driver and the public outbound CM API in a clean detached checkout
of the Leios network pin `2f1c154f248659b89523d5679ca532f442e7ed2a`. Cabal
built the local network libraries and framework tests from that checkout
with GHC 9.6.7. The test selected the pin's standard handshake receive limits.
[Configured states](https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/Protocol/Handshake/Codec.hs#L80-L87) ·
[Ten-second limit](https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/api/lib/Ouroboros/Network/Protocol/Limits.hs#L134-L135).

| Case | Clock | Observed result |
| --- | --- | --- |
| Compatible responder starts at 9 s | IOSim | The client negotiated at 9 s. |
| Same responder starts at 11 s | IOSim | The client returned `HandshakeProtocolLimit (ExceededTimeLimit SingConfirm)` at 10 s. |
| CM acquires a connection to a silent peer | IOSim | The caller received `Disconnected` with the handshake time-limit error at 10 s. Its live map was empty before leaving CM scope. |
| Same public CM operation using IPv4 TCP on loopback | GHC IO, monotonic clock | The caller received the same typed error with an empty map. One measurement from acquisition to caller return was 10.011536238 s. |

The [Agda witness](../Negative/SupervisedHandshakeFailure.agda) takes deadline
expiry as an input and follows one schedule to cleanup. The Haskell driver
times the receive/decode operation. The native duration above also includes
connection setup and returning the error to the caller. The replay checks
the outcome and map membership. Handler-result timing, all cleanup orderings,
and races with a response arriving at exactly 10 s remain unmeasured.
[Driver](https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/Driver/Limits.hs#L121-L140) ·
[Outbound promise publication](https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionHandler.hs#L390-L407).

The framework test helper classifies every handler error as `HandshakeFailure`.
A control used a scratch copy of that helper with the node's classifier, which
maps a handshake protocol limit to `HandshakeProtocolViolation`. All three
IOSim assertions passed again with the original pinned CM and driver.
The native run used the stock helper. The pin's own `timeoutExpired` and
`timeouts enforced` properties also passed with seed 42731, 100 accepted
cases each. The latter discarded 106 generated cases.
[Test helper](https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/tests-lib/Test/Ouroboros/Network/ConnectionManager/Experiments.hs#L320-L340) ·
[Node classifier](https://github.com/IntersectMBO/ouroboros-network/blob/2f1c154f248659b89523d5679ca532f442e7ed2a/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionHandler.hs#L189-L204).

To repeat, set `replay_source` to the absolute path of
[HandshakeDeadline.hs](HandshakeDeadline.hs). From a clean checkout at the pin,
use GHC 9.6.7 and Cabal's default build directory. The executable binds an
ephemeral port on `127.0.0.1`. The run is bounded by a 60 s wall-clock limit
(coreutils `timeout`); exceeding it is reported as a failure. A passing run
takes about 10 s.

```sh
test "$(git rev-parse HEAD)" = 2f1c154f248659b89523d5679ca532f442e7ed2a || exit 1
cabal build ouroboros-network:test:framework-sim-tests
replay_build=$(mktemp -d)
compiler=ghc-9.6.7
jq -er '.["install-plan"][] | select(.id | endswith("-inplace-framework-sim-tests")) | .depends[] | "-package-id " + .' \
  dist-newstyle/cache/plan.json > "$replay_build/packages"
jq -er '.["install-plan"][] | select(.["pkg-name"] == "network" and .type == "configured") | "-package-id " + .id' \
  dist-newstyle/cache/plan.json >> "$replay_build/packages"
ghc -threaded -Wall -Werror -hide-all-packages \
  -package-db "$(cabal path --store-dir)/$compiler/package.db" \
  -package-db "dist-newstyle/packagedb/$compiler" @"$replay_build/packages" \
  -outputdir "$replay_build" "$replay_source" -o "$replay_build/check" || exit 1
# Independent wall-clock limit: the loopback peer never replies, so a broken
# receive timer would otherwise hang. timeout exits 124 when the limit fires.
timeout 60 "$replay_build/check"; status=$?
[ "$status" -ne 124 ] || echo 'FAIL: replay exceeded the 60 s wall-clock limit' >&2
exit "$status"
```

### Comparison with the four-fix branches

The same replay compiled with `-Wall -Werror` against clean checkouts of
`5d6444bfc` (the four fixes on Leios) and `fdf855cd5` (the main-based PR
tip inspected locally). All three IOSim observations matched the pin. The
native acquisition returned the same typed timeout and an empty map after
10.011945874 s on the Leios fork and 10.01115857 s on the main-based fork.
These are individual loopback measurements. The same 30 selected framework
tests passed on each fork, including the CM tests, `QuiescentShutdown`, and
`timeouts enforced`, with seed 42731 and a 100-case QuickCheck setting.

On the Leios fork the driver and timeout configuration are byte-identical to
the pin. On both forks the CM wait still gives priority to a published
handshake outcome, with a second branch for a handler that exits before
publication. Both forks also sweep independently registered handlers after
the live-map shutdown traversal. The source still updates the reused mutable
entry before the new fork. The failed-fork outcome in the full Haskell Server
remains unconfirmed.
[Leios fork CM](https://github.com/RandallYe/ouroboros-network/blob/5d6444bfc8fa8123299faccbb77e843bb26f47d5/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L527-L591) ·
[Main fork CM](https://github.com/RandallYe/ouroboros-network/blob/fdf855cd50807bde9dd3cfcfb70f2445be6476ce/ouroboros-network/framework/lib/Ouroboros/Network/ConnectionManager/Core.hs#L527-L591) ·
[Failed-fork evidence and scope](../docs/design/MainPropertiesPlan.md#stage-1b-result).

[CM-TD-03](../CM_Summary.md#cm-td-03) records the fork-ordering repair in commit `4d4f32372` of [PR #5481](https://github.com/IntersectMBO/ouroboros-network/pull/5481).

## M6 revalidation at network `2f1c154` (9 November 2026)

Every replay and probe below was rerun against network
`2f1c154f248659b89523d5679ca532f442e7ed2a`, the dependency of audited consensus
`2e44d98a843168ba3b189e305820b79943ac7d1e`. The setup was an isolated worktree
from the audit's fetched repository with GHC 9.6.7 and Cabal 3.12.1.0. The
build ran offline: every external dependency resolved from the existing store,
and only the repository's own packages were built. Production source is
unchanged.

- **Replay patches.** All three patches pass `git apply --check` at the new pin.
  Installed together (the OverLimit registration lines merged by hand), the
  `framework-sim-tests` build exits 0 with no compiler warnings. Running
  `-p '/GovernorCMReplay/||/socket-/||/OverLimitReleaseReplay/' --quickcheck-tests 1`
  passes all eight tests: governor seeds 0, 1 and 42, the three over-limit
  release cases, and the two socket controls.
- **Probes.** `CatchMaskProbe` and `HandshakeForcing` run unchanged and pass,
  with the expected output above. `PublicationHandler` (10 cases),
  `PublicationCM` (18 cases) and `PublicationServer` (6 cases) pass with
  `-Wall` and no warnings, after one adaptation. `makeConnectionHandler`
  gained three parameters at this pin, so the probes pass `Nothing` counters,
  `Nothing` egress policy and an unused tier rule. This builds the plain
  (unscheduled) mux, so the checked publication contract is the plain-mux one.
  The saved probe files are the adapted versions; the `96ee6e` versions are
  at commit `5003d2f`.
- **Scheduled-egress setup.** [EgressSetupHandler.hs](EgressSetupHandler.hs)
  runs the production handler with `Just` an egress policy (one budget
  bucket, `directionSplit`) and an observed egress rule. It injects a fault
  at each M3 setup site: the rule call, the rank installation (the rule's
  STM throws inside the install transaction) and the `TraceEgressRank`
  tracer. All eight cases (both roles) pass with `-Wall` and no warnings.
  Each setup fault is classified and writes no promise; the control that
  fails at `TraceStarting` writes the promise only after the rank is traced.
  This is the M3 contract the Agda model states.
- **LeiosDB write waits (consensus `2e44d98`).** [LeiosDbWaits.hs](LeiosDbWaits.hs)
  runs the production SQLite LeiosDB and its single writer; the fetch
  collector awaits these writes inline (`LeiosDemoLogic` 1006, 1007, 1455).
  Another connection's write lock holds the writer up (SQLite
  `busy_timeout` is 1000 ms). Three cases pass in each of three runs, with
  `-Wall` and no warnings:
  a completed write's await returns once its row is readable; an await
  blocks while its write is held up (200 ms), and cancelling the awaiting
  thread does not retract the queued write, which lands afterwards; a write
  that fails (`ErrorBusy` after a 2500 ms hold) stops and seals the writer:
  the probe first submits both writes in order and checks each submission
  returned a promise (so neither was refused at submission), then awaits
  each promise, and both awaits throw `LeiosDbWriteException`, the failure
  reaches the writer's linked owner, and a later submission is refused. This
  is the M5 contract the Agda model states. Setup: a worktree of consensus
  `2e44d98` building `lib:ouroboros-consensus` (215 packages, git
  dependencies fetched at their pinned tags), with `blockio +serialblockio`
  (no liburing; the disk backend is outside the contract) and the nix-store
  `libsodium-vrf`, `secp256k1` and `blst` libraries. Run with
  `cabal exec --offline -- runghc --ghc-arg=-Wall LeiosDbWaits.hs <scratch dir>`.
  After the failure case gained separate submission and await checks, all
  three cases passed again on 15 December 2026 (one run; the first failure's
  cause was `ErrorBusy: "database is locked"`).

Logs: `/tmp/cm-m6-20261109/` (`build.log`, `replay-tests.log`,
`probes/*.log`, including `EgressSetupHandler.log` and `LeiosDbWaits.log`). The results under the
headings below remain the original evidence at `96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d`.

# Socket-open reservation replay

Checked 16 October 2026 against network commit
`96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d` with GHC 9.6.7, Cabal 3.12.1.0
and the pinned project's resolved dependencies (including io-sim 1.8.0.1).

[SocketOpenFailure.patch](SocketOpenFailure.patch) adds two characterization tests
to the existing ConnectionManager IOSim harness. Only the test module changes;
CM implementation code is unchanged. This reproduces the **CM-level reservation
leak under an injected socket-open exception**. Full diffusion/OG supervision and
real operating-system socket exhaustion are not exercised.

| Injected failure | Map after first attempt | Second attempt | Open calls | Close calls |
| --- | --- | --- | --- | --- |
| `openToConnect` | Exactly the peer's unknown-local ReservedOutbound entry | ConnectionExists; no second open | 1 | 0 |
| `configureSocket` after successful open | Empty | IOException from a fresh configuration attempt; map empty again | 2 | 2 |

Both first attempts raise IOException. The tests inspect `readState` after both
attempts and compare the entire nested map, including the unknown-local key.
The injected exception is ResourceExhausted. The control confirms that the
post-acquisition bracket cleanup runs; it does not merely test the mock's error.
These passing tests deliberately characterize the leak; they are not assertions
that recovery is correct and would need updating if the implementation is fixed.

## Reproduce

In an isolated checkout of the pin, apply the patch using its absolute path:

```sh
git rev-parse HEAD
git apply --check /absolute/path/to/SocketOpenFailure.patch
git apply /absolute/path/to/SocketOpenFailure.patch
cabal build ouroboros-network:framework-sim-tests --offline -j2
cabal list-bin ouroboros-network:framework-sim-tests
```

Run the executable printed by `list-bin` with:

```sh
/path/to/framework-sim-tests -p '/socket-/' --quickcheck-tests 1
/path/to/framework-sim-tests -p '/Ouroboros.Network.ConnectionManager/' \
  --quickcheck-tests 100 --quickcheck-replay 42
```

The offline build requires dependencies already in the Cabal store. The initial
build found two test API mistakes (`modifyTVar'` versus strict `modifyTVar`, and
function-valued `Tracer` versus `nullTracer`); both were corrected. Cabal's log
write required access outside the workspace. The final build exited 0 without
new compiler warnings.

The focused run passed both cases. The broader filter reported all 12 selected
tests passing, with two pre-existing racy tests ignored. Its existing generated
transition/pruning tests reported zero observed transitions/connections and a
pruning coverage warning (0%, expected 35%). Do not treat that broader run as
strong concurrency/pruning coverage. The two new cases are deterministic;
repeating them 100 times does not add schedule coverage.

## Mapping and scope

The open-failure case corresponds to `CSP/OutboundOpenFailure.agda`: reserve,
allocate promise, fail open, return IOException, then reject a second acquire.
Core's reservation is outside the `bracketOnError` acquisition; the resource
release cannot run when acquisition itself throws. No socket or handler exists
for the reserved entry in this trace.

The replay calls the actual CM directly and catches errors in the test caller.
It does not run OG's job pool, rethrow policy, backoff or node supervision. The
pinned diffusion IO-error policy contributes `mempty` (ShutdownPeer), but this
source observation is not an integrated replay of deployment policy. Inbound
admission does not remove this unknown-local reservation: exact-key admission
and reservation-prioritizing outbound lookup preserve the obstruction. Node
shutdown/restart is outside this replay. No Haskell-to-Agda
refinement theorem, real-node reproducer or production fix is claimed.

## Integrated model continuation

[`CSP/GovernorOpenFailure.agda`](../CSP/GovernorOpenFailure.agda) extends the
model's first failed acquisition through OG completion, backoff, a fresh job and
second failure completion. The 64-action trace and its
[negative controls](../Negative/GovernorOpenFailure.agda) typecheck with Agda 2.8.0
and a 2 GB heap limit. They establish model reachability, not an IOSim replay of
the entire governor. The direct CM replay above is the source evidence for the
acquisition segment only.

## Verified OG / peer-state-actions / CM replay

[GovernorCMReplay.patch](GovernorCMReplay.patch) is the compiled and tested
version of the original draft. It applies independently to the same network pin
and leaves production code unchanged. Apply `SocketOpenFailure.patch` separately
to run its controls alongside it. `git apply --check` passed against the clean
pinned checkout. Do not apply the draft and verified patches together.

The new test uses actual `peerSelectionGovernor`, `withPeerStateActions` and CM,
with one ordinary peer supplied by a one-shot root fixture. It has no local roots,
protected extra peers, churn or peer sharing. Discovery, transport and socket
exhaustion are injected; handler/bearer sentinels fail if reached. No successful
handshake or mini-protocol is simulated.

All three fixed seeds (0, 1, 42) pass these assertions:

- Six failures: IOException followed by five ConnectionExists exceptions.
- Failure counts Just 1 through Just 5, then Nothing; only the sixth forgets.
- Consecutive completion delays lie within 2 seconds of 5, 10, 20, 40 and 80
  seconds, matching source jitter with no injected transport latency.
- The final observer callback sees no peer in the public-root set and no cold
  promotion in progress. This observes the actual decision state; it does not
  claim coverage of production public-state publication or all job-pool contents.
- CM still has exactly the unknown-local ReservedOutbound binding; open=1,
  connect=0 and close=0 before governor-scope shutdown.

The callback only records observations. It does not modify governor decisions.
The root provider blocks later discovery requests, so forgetting is assessed
without rediscovery. Protected-peer infinite retries, full diffusion supervision,
real OS exhaustion, recovery and universal liveness remain outside this test.

Validation on 16 October 2026 used GHC 9.6.7 and Cabal 3.12.1.0:

```sh
cabal build ouroboros-network:framework-sim-tests -j2
cabal list-bin ouroboros-network:framework-sim-tests
/path/to/framework-sim-tests -p '/GovernorCMReplay/||/socket-/' --quickcheck-tests 1
```

The build and all five focused cases exited 0. Initial draft compilation exposed
ambiguous names and unqualified record fields; these were fixed, and the final
build emitted no compiler warnings. Cabal needed permission to write its external
cache/logs. Logs in this session: `/tmp/cm-governor-replay-resume-build.log` and
`/tmp/cm-governor-replay-resume-tests.log`. The existing broader generated suite
was not rerun; its earlier coverage warning still applies. Three fixed seeds do
not constitute exhaustive scheduling or randomness coverage.

## Verified over-limit outbound-release replay

[OverLimitReleaseReplay.patch](OverLimitReleaseReplay.patch) is a standalone
characterization test against the same network pin. It applies to a clean checkout
without either socket-failure or governor patch. It adds a test module and test
registration only; production CM code is unchanged. The registration hunks may
need combining when installing multiple replay patches in one checkout.

The test reaches its precondition using public CM calls: acquire a fresh outbound
duplex connection to one peer, then admit an inbound duplex connection to another.
It checks the complete map before release: self is `OutboundDup Ticking`, the
other peer is `InboundIdle Duplex`. No CM entry or state variable is injected.
The same configured hard limit is passed to inbound admission.

| Case | Hard limit | Selected victim | Map after release and victim removal |
| --- | --- | --- | --- |
| Surviving self | 1 | Other peer | Self remains `OutboundDup Ticking`; other is removed |
| Self-pruning control | 1 | Self | Self is removed; other remains inbound-idle |
| Capacity control | 2 | None | Self changes to `InboundIdle Duplex`; other remains inbound-idle |

All three calls return `OperationSuccess (OutboundDupSt Ticking)`, describing the
pre-release abstract state. The test checks success separately from the resulting
map and asserts the exact pruning event: both candidates, one victim, one requested
prune. The capacity control asserts that there was no pruning event. It waits up
to 10 simulated seconds for the map to reach the expected state (victim removed).
CM publishes that map before its cleanup finishes (for example before
`traceCounters`), so the test does not show that the victim's handler or finalizer
completed; that would need a handler-result check.

This reproduces the source mismatch in `Core.hs:1903–1939`: the over-limit branch
discards `pruneSelf` and never writes the prospective inbound-idle state for a
survivor. `mkPruneAction:732–777` writes only selected victims. The corrected
Agda `Negative/Outbound.over-limit-release-retains-surviving-self` fixture agrees
with this source observation. No production fix or global refinement is claimed.

The transport and successful duplex handshake are synthetic. The handler fills
its promise then waits interruptibly; production CM performs all allocation,
state transitions, cancellation and finalization. A deterministic test pruning
policy chooses the victim; this does not exercise the deployed diffusion policy,
a real mux, real sockets, or OG's response to release. Unlike the Agda branch
fixture, the CM precondition is established through its actual API.

Reproduce in a clean checkout of `96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d`:

```sh
git apply --check /absolute/path/to/OverLimitReleaseReplay.patch
git apply /absolute/path/to/OverLimitReleaseReplay.patch
cabal build ouroboros-network:framework-sim-tests -j2
cabal list-bin ouroboros-network:framework-sim-tests
/path/to/framework-sim-tests -p '/OverLimitReleaseReplay/' --quickcheck-tests 1
```

Validation used GHC 9.6.7 and Cabal 3.12.1.0. Build exited 0; the focused run
including all three release tests, three governor seeds and two socket controls
reported **all eight tests passing**. Initial compilation required qualifying
`CM.TrPruneConnections`; the final build had no compiler warnings. Initial Cabal
resolution warned that its package indexes were 34 days old; the source pin was
not changed. Logs: `/tmp/cm-release-replay-build.log` and
`/tmp/cm-release-replay-tests.log`. Standalone patch applicability was separately
checked against the clean pin. The test ran in the existing combined replay
checkout; no broad generated suite or Agda rebuild was needed for this test-only
addition. These deterministic cases establish finite source behavior, not
exhaustive schedules or deployment impact.

## IO catch-mask boundary probe (29 October 2026)

`CatchMaskProbe.hs` is a small **GHC IO semantics probe**, not a replay of the
pinned Network.Mux, an IOSim schedule or the combined subsystem. It verifies the
exception-boundary assumptions used by `MuxCatchUnwind`:

```sh
runghc ConnectionManagement/SourceReplay/CatchMaskProbe.hs
```

Run from the Network_CSP_Model library root with GHC 9.6.7 / base 4.18.3.0. It
passed with pool-close, catch:MaskedInterruptible, outer-finally in that order;
the replacement UserInterrupt escaped. The original ThreadKilled enters the
catch only after the bracket release. The handler then blocks on an empty MVar;
UserInterrupt is delivered there and escapes to outer finally without entering
the same catch again. There is a five-second observation timeout.

The locally cached io-classes 1.8.0.1 source's `MonadCatch IO` delegates to
`Control.Exception.catch`. This version fits the pin's network-mux `^>=1.8`
constraint; the earlier replay records io-sim 1.8.0.1. This probe exercises
only the IO boundary and does not establish a new resolved dependency lock.
Mux.hs:275–279 places the async catch outside the JobPool bracket;
ConnectionHandler.hs:378–380 and :450–452 explicitly unmask Mux.run. A catch
entered from unmasked IO runs masked interruptibly: asynchronous delivery needs
an interruptible operation, such as an actually blocked caller tracer or a
retrying full IG information queue. An ordinary nonblocking status write is not
such a delivery site. Enclosing uninterruptible masking would prevent delivery;
provider/mask implementations and custom tracer behavior remain contracts.

The Agda adapter checks the actual post-close phase/status and retains the
caught exception and abandoned callback. Queue-retry controls distinguish real
full-queue retry from a transaction with room. The probe establishes the small
IO boundary only; it neither runs the concrete tracer nor proves source/model
refinement, whole-system shutdown or a deployment deadlock.

## Failed fixIO field control (25 November 2026)

[FailedFixIO.hs](FailedFixIO.hs) is a GHC IO control for an escaped field of the
recursive tuple in inbound CM, not a replay of the pinned source. It runs `mfix`
once returning normally and once failing before the tuple is returned. Forcing
the stored `asyncThreadId` under `uninterruptibleMask_` yields the expected
thread in the first case and `FixIOException` in the second. The
[patched-main proof plan](../docs/design/MainPropertiesPlan.md#stage-1b-result)
records its use and compilation with `ghc -Wall -threaded -package async-2.2.6`.


## Handshake-result forcing contract probe

Checked 30 October 2026 at the unchanged network pin above, with GHC 9.6.7,
typed-protocols 1.2.1.0 and io-classes 1.8.0.1.
[HandshakeForcing.hs](HandshakeForcing.hs) exercises the actual driver Done branch,
HandshakeResult NFData, Mux.new and strict Handle construction. It is a contract
probe: no transport, wire negotiation, makeConnectionHandler, CM cleanup,
IOSim scheduling or deployment tracer is exercised.

From an isolated checkout with the framework test dependencies already built:

```sh
cabal exec --offline -- runghc /absolute/path/to/HandshakeForcing.hs
```

The checked run used /tmp/cm-pub1-replay-20261029 and a temporary Cabal config
via --config-file=/tmp/cm-review-20261029/cabal-writable.config. That config copies
the existing settings, replacing build-summary and logs-dir with writable /tmp
paths; the global configuration is unchanged. This avoids the historical
read-only summary failure. It does not turn that earlier build's exit 1 into a
successful build. cabal exec and the probe exited 0; no new baseline test suite
run is claimed.

Expected output:

```text
version data forced before return: caught BadVersionData
application forced before return: caught BadApplication
list spine forced before return: caught BadList
lazy protocol element survived driver return
lazy protocol element forced inside Mux.new: caught BadProtocol
real strict Handle construction returned
all forcing controls passed
```

Faults are injected into values, and tests check their identities. The Done
probe has send/receive sentinels; neither is used. The lazy protocol element
case also observes TraceNewMux before the allocation failure. The list spine
itself must be non-bottom because both TemperatureBundle and its temperature
wrappers have strict fields. No assertion is made that production applications
actually supply such malformed elements.

This evidence supports rejecting the previous positive strictHandle model case.
The four tracer cases still require concrete deployment contracts and outer
recovery composition. Handler-body and CM replay increments are recorded below.
The separate allocation fault has since been added at returnedSuccess; its
Agda acceptance is pending (Supervision.md increment 17).


## Production handler body replay for CM-PUB1

Checked 30 October 2026 at the same network pin and resolved dependencies.
[PublicationHandler.hs](PublicationHandler.hs) calls actual makeConnectionHandler
in initiator/responder mode, for both outbound and inbound roles. The remote side
runs the corresponding real handshake peer, with the production CBOR codecs and
queue bearers. Production source is unchanged. This is a handler-body replay;
CM's surrounding finally, socket/map cleanup, calling governor and Server are
not included.

Run from the isolated built checkout:

```sh
cabal exec --offline -- runghc -Wall /absolute/path/to/PublicationHandler.hs
```

The checked run uses the temporary writable Cabal config described above.
All ten cases pass, without final compiler warnings. Each role has these five
synchronous injected-fault cases:

| Failure location | Ordinary promise writes | Observed callback order |
| --- | --- | --- |
| TrHandshakeSuccess | None; reader retries | success |
| TraceNewMux | None; reader retries | success, newMux |
| Lazy protocol element inside Mux.new | None; reader retries | success, newMux |
| Application payload forced inside handshake (control) | One Left HandlerError | None |
| TraceStarting after publication (control) | One Right HandshakeConnectionResult | success, newMux, starting |

The writer wrapper delegates the real PromiseWriter STM operations and records
writes in the same transaction. All cases observe zero forcePromise calls and
the exact injected exception at the production classifier tracer. Assertions
require remote negotiation to succeed and the actual handler action to produce
an exceptional Async result before inspecting writes/promise. The retry check
uses the real reader with STM orElse; no writerless synthetic handler is used.
The harness bounds each case by ten seconds, scopes both Asyncs and joins their
results. Its rethrow policy is explicitly mempty (ShutdownPeer), with a null IG
tracer and no real operating-system socket. These are chosen inputs, not audited
deployed tracer/policy contracts.

Logs: /tmp/cm-review-20261029/publication-handler-both.log. Earlier outbound-only
versions passed, then exact fault checking and both roles were added; redundant
imports were removed before the final warning-free run. The saved repository
artifact is the both-role version.

These results reproduce empty promises at the real production-handler boundary
under the stated synchronous injections, and validate the lazy allocation fault
as a distinct location. They do not prove a caller remains blocked permanently,
CM cleanup/physical scope completion, full diffusion deadlock, deployed fault
reachability, async blocking-tracer delivery, or universal schedule coverage.
The next increment below adds the actual CM caller/finally and async tracer
receipt; outer recovery composition remains open.
The allocation case and an initialized inbound history are now drafted in Agda;
full acceptance checks are pending.


## Actual CM caller and cleanup replay for CM-PUB1

Checked 30 October 2026 at network pin
`96ee6e0e689770b5a3d664c59f2d13b05c5d9c4d` using GHC 9.6.7/base 4.18.3.0 and
the resolved dependencies above. [PublicationCM.hs](PublicationCM.hs) runs the
actual CM and production makeConnectionHandler in **IO**, with encoded handshakes
over paired queue bearers. It calls acquireOutboundConnection or
includeInboundConnection from a fresh CM. Production source remains unchanged.

```sh
cabal exec --offline -- runghc -Wall /absolute/path/to/PublicationCM.hs
```

The checked command used the writable temporary Cabal configuration described
above. The original **14 cases** passed (seven per inbound/outbound role); their
results are below. The saved artifact now passes **18 cases**, adding the four
CM-owned shutdown cases in the following subsection. Final runghc -Wall exits 0
without warnings; log /tmp/cm-review-20261029/publication-CM-owned-final.log.
The earlier 14-case log remains publication-CM-IO.log.

| Injection, for each role | Writer result | Caller at observation | Cleanup before observation |
| --- | --- | --- | --- |
| TrHandshakeSuccess sync error | No write | Pending, blocked on STM | Handler finished, map empty, one close |
| TraceNewMux sync error | No write | Pending, blocked on STM | Same |
| Lazy protocol element during Mux.new | No write | Pending, blocked on STM | Same |
| TrHandshakeSuccess blocked tracer + AsyncCancelled | No write | Pending, blocked on STM | Same |
| TraceNewMux blocked tracer + AsyncCancelled | No write | Pending, blocked on STM | Same |
| Early application payload error (control) | One Left | Disconnected | Same |
| TraceStarting error after publication (control) | One Right | Connected or Disconnected | Same |

The table's close is the synthetic Snocket.close callback, not an operating-system
socket. The entire CM ConnMap must be empty, including remote and local keys.
The writer wrapper delegates the real writer operations and records ordinary
writes atomically; all cases require zero forcePromise calls. Sync cases must
reach the production classifier with the exact injected fault. Async cases
must bypass that classifier. The blocking tracers check MaskedInterruptible,
signal entry, and retry in STM; delivery occurs only after GHC reports the
handler blocked on STM. The sending thread is the external test harness, not
CM's shutdown snapshot/traversal.

The harness captures the actual handler ThreadId inside its MaskedAction.
A bounded readiness loop requires GHC threadStatus = ThreadFinished **before**
caller/map/writer observations; neither elapsed time nor close/map state is used
as the completion oracle. The pending caller must have ThreadBlocked BlockedOnSTM
and the expected completed counter callbacks on its own thread: two outbound,
one inbound. These counts distinguish the earlier outbound reservation callback
from the callback immediately preceding the actual promise read (Core.hs:1582–1584
and :895–897). In these fresh branches, zero promise writes prevent reaching any
later result-consumer action. The controls require caller completion. Late
publication races deliberately permit Connected or Disconnected; the final run
observed both across roles.

Each complete CM experiment has a ten-second bound. After observations, the
harness cancels/joins a pending caller and then leaves the real CM scope. The
remote handshake also has a scoped Async and must return success. No caller or
CM API is used after scope closure. The ordinary policy is explicitly mempty
(ShutdownPeer), IG tracer is null, transport is synthetic, and payload/tracer
faults are injected. This is a reproduction of **blocked acquisition after handler
cleanup under those inputs**, not evidence those inputs occur in deployment,
a permanently blocked job, exhaustive scheduling, full diffusion deadlock or
universal shutdown.

An earlier IOSim attempt passed both outbound sync tracer cases with an actual
EventThreadFinished before observation. Its pure lazy-allocation injection then
failed as a host evaluation error, outside the simulator's monadic exception
handling. That attempt exited 1; it is not a passing ten-case IOSim replay.
The saved replay uses actual IO to exercise ordinary Haskell payload faults
without changing production evaluation. Its earlier compile iterations repaired
name/API imports; the final run is warning-free. The scratch IOSim traceEvents
API returned tuples in resolved io-sim 1.8.0.1, converted to SimEvent for checking.

The five-case inbound/outbound and both CM wait endpoints now pass at 8 GB.
Next: model the raw Server admission-worker lifetime identified by the Server
replay below, then integrate broader caller/governor/Server recovery. The CM-owned
replay covers a single handler at each selected tracer; broader scope composition
remains open. Concrete deployment tracer/payload
contracts and broader safety/liveness gates remain open.


### CM-owned shutdown delivery (four additional cases)

The saved PublicationCM.hs also runs SuccessCMShutdown and NewMuxCMShutdown for
both inbound/outbound. These cases use **CM's actual finally** at Core.hs:527–548
to snapshot, read the entry, send AsyncCancelled and wait for its handler.
The harness sends no exception to that handler in these cases.

Before leaving the CM continuation, the test requires the exact singleton nested
map at the known local/remote key with UnnegotiatedSt for the right provenance,
a caller at its promise-read boundary, a handler actually blocked on STM in the
masked-interruptible tracer, zero writes/force calls and zero closes. It then
cancels/joins the **caller**, verifies that the exact live CM map and blocked
handler are unchanged, and returns from the continuation. This keeps all CM API
use inside its scope.

After Core.with returns, instrumentation must report no promise write, one
synthetic close, classifier bypass and GHC handler ThreadFinished. The lifecycle
markers must occur in this order:

```text
observed-open → caller-cancelled → cm-shutdown → socket-close → after-with
```

Only thread identities and instrumentation are observed after scope exit; no
CM API is called then. These cases show CM shutdown can cancel/join the blocked
handler under this profile. They do **not** leave a caller job running after
CM closure or prove how a production governor/server cancels its jobs. The
original 14 cases still observe the pending caller while CM remains open.
The two observation phases must not be merged into a claim of permanent blocking.
The final 18-case run also checks the original synchronous/async controls.

The first draft needed the actual ConnMap.LocalAddr constructor; after repair
and an extra exact-map check following caller cancellation, the repository
artifact passed all 18 cases with -Wall and no warnings. Source pin and dependency
versions are unchanged; the isolated network checkout remains clean.


## Actual Server admission-worker lifetime replay

[PublicationServer.hs](PublicationServer.hs) runs the actual Server.with,
InboundGovernor.with, CM and production handler, at the same network pin and
resolved versions. One synthetic listener accepts one queue-bearer connection;
the next accept blocks. The remote side runs the actual encoded handshake client.
Server's own accept loop forks the admission worker; the harness does not replace
it with a synthetic caller. The production IG tracer is attached normally.

```sh
cabal exec --offline -- runghc -Wall /absolute/path/to/PublicationServer.hs
```

The checked repository run used the writable temporary Cabal config, exited 0,
and emitted no warnings. Six cases passed; log
/tmp/cm-review-20261029/publication-Server-final.log.

| Injection | Admission status after Server.with returns | Connection/listener close callbacks |
| --- | --- | --- |
| TrHandshakeSuccess sync | Blocked on STM | 1 / 1 |
| TraceNewMux sync | Blocked on STM | 1 / 1 |
| Lazy allocation payload | Blocked on STM | 1 / 1 |
| TrHandshakeSuccess blocked tracer + async | Blocked on STM | 1 / 1 |
| TraceNewMux blocked tracer + async | Blocked on STM | 1 / 1 |
| Early handshake payload error (control) | Finished | 2 / 1 |

Before the server callback returns, the test requires successful remote
negotiation, GHC handler ThreadFinished, an empty entire CM map, zero force writes,
the expected ordinary writer calls, callback order and classifier fault identity.
The actual admission worker is identified through the CM counter tracer, excluding
the captured handler. Pending cases require one caller counter callback, placing
it at Core.hs:895–897's fresh promise read; no promise write occurred. Async
injections require an actually blocked MaskedInterruptible tracer and bypass the
sync classifier. The control writes Left, finishes the admission and observes the
handler cleanup close plus Server's Disconnected close; no OS descriptor reuse or
double-close safety conclusion is drawn from these synthetic counts.

After actual Server.with returns, the listener has closed but the five fault-case
admission workers are still blocked in STM. Instrumentation then explicitly
cancels each such worker and waits for ThreadFinished, so the test leaves no
orphan behind. No CM API is called outside its scope. A ten-second bound covers
each complete experiment. The source checkout remains unchanged.

**CM-PUB1 Server consequence:** pinned Server.hs:239–254 uses plain async for
includeInboundConnection and discards the Async handle. Its withAsync/race tree
owns the action, IG and accept loops, not those admission workers. The callback
API comment at :132–133 says all server threads stop when the callback returns;
the replay demonstrates an exception to that claim under the stated injected
fault contracts. This is a finite unjoined-admission-worker observation, not a
universal/permanent thread leak or deployment deadlock.

The instrumentation retains ThreadIds to inspect and clean up the workers;
those references may affect GHC garbage collection and deadlocked-STM detection.
It does not retain the original PromiseReader/Writer or test forced-GC recovery.
BlockedIndefinitelyOnSTM, external shutdown and process termination can change
later behavior. Concrete deployment tracer/payload contracts remain unverified.

The earlier 18-case CM replay explicitly owns/cancels its callers. Its four
CM-owned deliveries establish handler cleanup within that chosen caller scope;
they must not be cited as evidence Server cancels its raw admission workers.
Model Server admission as independent raw Async actors before deriving SI5;
remaining logical admission PCs alone do not certify physical thread lifetime.


Formal model continuation: ServerAdmission.agda and its properties/negative
endpoint now check. The initialized post-setup single-listener witness includes
two explicit handoffs (reusing the old two-admission fixture), actual IG/CM
cleanup and a separate physical/PC/empty-promise certificate for worker zero.
It refutes all-worker completion from owned scope return and includes an explicit
later cancellation/close/result suffix. This differs from the one-accept IO
fixture; no whole trace-refinement theorem equates them. New-writer invariants,
remaining admission/owned-scope failures and full outer composition are open.
See Supervision increment 18. No native replay was rerun for those Agda changes.

## Late admission after the CM shutdown (10 November 2026)

[ServerLateAdmissionReplay.patch](ServerLateAdmissionReplay.patch) adds one
module to `framework-sim-tests` at network `2f1c154`. It asks whether an
admission worker forked by `Server.with`'s own accept loop can include its
connection, and so fork a connection handler, after the CM's shutdown
snapshot. The CM's `finally` (`Core.hs` 524–550) only reads `stateVar`
(`readTMVar`); nothing marks the CM closed. `includeInboundConnectionImpl`
(`Core.hs` 796–) has no shutdown guard, and the handler it forks is an
`Async` that only the snapshot traversal would cancel.

The scenario uses IOSim with one listener, one client connect (no handshake
is sent) and a Server callback that returns once the connect completes.
Results:

| Test | Result |
| --- | --- |
| Default schedule | The worker includes before `TrShutdown`; its handler is in the snapshot. |
| IOSimPOR (`explorationScheduleBound = 20000`, `explorationBranching = 20`; 628 schedules, exhausted) | One schedule delays the worker (`Thread {4,1,1}`, forked by `accept-loop-0`) until after every server, inbound-governor, racing and accept-loop step and the test's own steps. `Server.with` returns and the CM `finally` completes while the worker has not taken its first step. The simulation then ends with `NotReleasedConnections` for the accepted connection. |
| IOSimPOR, same bounds | No explored schedule shows, within one trace, the delayed worker's include after `Server.with` returns. POR reverses conflicting TVar/STM steps; it does not move the teardown (ordered by `throwTo`/`waitCatch`) before the worker's map take. This is a bounded negative, not a proof of unreachability. |
| Direct API (deterministic) | The CM handle given to the callback is used after `Server.with` returns: `TrShutdown`, return, then `TrIncludeConnection`, a new `UnknownConnectionSt → UnnegotiatedSt Inbound` handler, which runs to its own handshake timeout and terminates; the call returns `Disconnected` with the typed reason `ExceededTimeLimit SingPropose` (the test prints it as `Deadline SingPropose`), exactly 10 s of IOSim time after the include. The test asserts both, so an earlier or different failure fails it. Nothing cancels or waits for that handler. |

```sh
git apply /absolute/path/to/ServerLateAdmissionReplay.patch
cabal build --offline ouroboros-network:test:framework-sim-tests
framework-sim-tests -p '/ServerLateAdmissionReplay/' --quickcheck-tests 1
```

All four tests passed in three runs (about 1.3 s each), with no compiler
warnings. The patch applies to the pristine pin on its own. Logs:
`/tmp/cm-m6-20261109/late-final-{1,2,3}.log`. After the direct test gained
its typed-reason and 10 s assertions, all four tests passed again on
15 December 2026 (one run, 1.78 s).

**Reading.** The source admits the state "Server returned, CM `finally` done,
admission worker not yet started on its include" (the POR witness). From that
state the worker's next step is the unguarded map take, and the direct replay
shows what the CM then does: it forks a handler outside every Server and CM
scope. The two parts are separate traces; a single trace with the late include
was not produced. This extends CM-PUB1 (workers blocked after return) to a
candidate late handler fork. It is evidence about the pinned source, not a
measurement of deployment frequency; in a node the window is narrow, because
the worker normally takes the map immediately after it is forked.


## Handler self-purge before the CM returns (12 November 2026)

[ServerHandlerSelfPurgeReplay.patch](ServerHandlerSelfPurgeReplay.patch) confirms
increment 78's **CM shutdown boundary** at network
`2f1c154f248659b89523d5679ca532f442e7ed2a`: the actual CM `with` finally can
complete while a handler it forked has no available Async result, after that
handler has closed its socket and removed its own map binding. This is a
deterministic direct-API IOSim replay of the CM boundary; it does not run
the full `Server.with`/IG/accept-loop schedule.

The patch adds one test module and its `framework-sim-tests` registration.
Production source is unchanged. A synthetic inbound handshake publishes success;
a separate admission worker calls the actual `includeInboundConnection`, returns
`Connected`, and is joined. The test checks the entire map is exactly one
`InboundIdle Duplex` connection and the handler is still pending before enabling
a synchronous failure in the supplied `withBuffer` acquisition. This follows
the production inbound handler's successful-promise/`withBuffer` order
(`ConnectionHandler.hs` 510–514); the handshake, handle and handler body are
fixtures, rather than a replay of `makeConnectionHandler` and its classifier.
CM performs the real fork, admission, map changes, socket-close call, cleanup and
shutdown.

**Hook.** Only the handler's `TrConnectionManagerCounters` callback is paused,
using a TMVar gate. The ordinary cleanup branch invokes it at `Core.hs` 665,
after `modifyTMVar` has closed the socket and published the purged map
(606–663). The test obtains the CM's actual handler `Async` from the existing
`trTracer` transition to `UnnegotiatedState Inbound`; it matches the callback's
thread ID against that handle, so admission's counter callbacks never pause.
The callback also checks `MaskedUninterruptible`, as prescribed by the cleanup
scope. This is a supplied, synchronous tracer at an existing source call site;
no extra fork, map mutation, cancellation or production instrumentation is added.
Blocking such a callback holds the cleanup continuation before Async completion.
The pause is slightly later than the model's `cleanupCount` read: the source
counter read has completed, but its tracer and handler exit have not.

Both cases use the same one-second simulated observation delay after the cleanup
counter callback is reached. No join forces the control to complete before CM
return. The paused case keeps the gate closed across return, then opens it and
joins the handler; neither case leaves a simulated handler behind.

| Observation | Paused cleanup tracer | No-pause control |
| --- | --- | --- |
| Admission result/worker | `Connected`, joined before failure | Same |
| Map before CM scope exit / socket close calls | Empty / exactly 1 | Same |
| Actual handler `pollSTM` before CM finally | `Nothing` | `Just (Left BufferFailure)` |
| Actual handler `pollSTM` after CM `with` returns | `Nothing` | `Just (Left BufferFailure)` |
| After gate release and final join | `Left BufferFailure` | `Left BufferFailure` |

The asserted event order is admission joined, buffer failure, cleanup entry,
socket close, cleanup counters, `TrShutdown`, CM return, final handler join.
The empty map has no subsequent writer, so the shutdown snapshot at
`Core.hs` 530 omits the handler; the traversal and result wait at 534–550 do
not collect it. Polling the captured CM-created Async establishes result
unavailability directly. Its eventual exception is the injected synchronous
failure, rather than cancellation.

### Commands and validation

The earlier `/tmp/cm-*` worktrees and audit fetch were absent. The exact commit
was recovered offline from the existing Cabal source cache:

```text
/home/rye/YE_Workspace_Research/Workspace_IOG/git_repos/ouroboros-consensus/dist-newstyle/src/ouroboros_-d8331e5b904ad4f3
```

A shared scratch clone was checked out detached at the pin. All scratch files,
logs and the independent patch-application checkout are under:

```text
/tmp/claude-1000/-home-rye-YE-Workspace-Research-Workspace-IOG-git-repos-agda-cardano-common-src-Network-CSP-Model/9d7888e1-89b9-40c9-a9a0-bb280db1e03c/scratchpad/replay78/
```

To reproduce in a clean checkout of the pin, with external dependencies already
in the Cabal store (GHC 9.6.7, Cabal 3.12.1.0, io-sim/io-classes 1.8.0.1):

```sh
git rev-parse HEAD
git apply --check /absolute/path/to/ServerHandlerSelfPurgeReplay.patch
git apply /absolute/path/to/ServerHandlerSelfPurgeReplay.patch
cabal --config-file=../cabal.config build --offline -j1 \
  ouroboros-network:test:framework-sim-tests
cabal --config-file=../cabal.config list-bin \
  ouroboros-network:test:framework-sim-tests
/path/printed/by/list-bin -p '/ServerHandlerSelfPurgeReplay/' \
  --quickcheck-tests 1 --quickcheck-verbose
```

`../cabal.config` is a scratch copy of the existing user config, replacing
`build-summary` and `logs-dir` with writable paths in the scratch directory;
the existing package cache and store are retained. There was one build at a
time, with `-j1`, and no network fetch. Offline planning took 2.23 s and required
only repository packages to build. The initial baseline build compiled and linked
but exited 1 after 54.17 s because the historical build-summary path was read-only;
that is not a successful build. After correcting the scratch config, the replay
build passed in 14.46 s with two unused-import warnings. Removing those imports
produced the final successful rebuild in 2.53 s, without warnings.

Both final tests passed in three runs (0.032, 0.042 and 0.023 s wall time).
`--quickcheck-verbose` records the complete reports, including the actual poll
results. `git apply --check` and application passed independently against a
pristine pinned checkout, and all three applied files matched the tested files
byte for byte. Scratch logs: `plan.log`, `build-baseline.log`,
`build-replay-1.log`, `build-final.log`, `final-tests-{1,2,3}.log` and
`verification.json`. No Agda or broader generated-suite check was run.

**Limits.** This confirms the selected self-purge/CM-finally behavior under a
controllable blocking tracer. It is not a full `Server.with` execution, a real
buffer-allocation failure, a deployment-tracer contract, a frequency estimate or
exhaustive schedule coverage. The socket and handshake are synthetic; no real
mux or protocol workers run. The control establishes completion on its one
unpaused IOSim schedule. The result supports the model's historical-handler
registry motivation, without validating the proposed registry implementation or
proving whole-system shutdown.

## Reduced cleanup candidates (increment 99)

[ShrunkCleanupReplay.patch](ShrunkCleanupReplay.patch) adds five deterministic
IOSim properties at network `2f1c154f248659b89523d5679ca532f442e7ed2a`
(GHC 9.6.7, Cabal 3.12.1.0, io-sim/io-classes 1.8.0.1). It applies independently
to pristine source, adding only a test module, its Cabal registration and the
Tasty entry point. Do not stack it with the older replay patches. No production
operation is replaced. The transport and handshake are synthetic; these tests
exercise selected CM operations corresponding to the model candidates, rather
than importing Agda event files into Haskell or proving trace refinement.

| Candidate / property | Observation and control | Classification |
| --- | --- | --- |
| Late admission | A handle returned by `CM.with` still accepts `includeInboundConnection`; the shutdown tracer has fired and the newly allocated handler is pending. The harness then cancels/joins it. | **Unconfirmed combined Server race.** The direct API behavior is confirmed, but this call comes from the harness after CM return. It does not show the Server's previously forked admission worker executing that include after Server return. The earlier 628-schedule POR result remains bounded evidence only. |
| Self-purge | The actual CM handler is captured by its transition tracer. A synchronous buffer-acquisition failure closes the socket and purges the map. Its cleanup-counter tracer pauses under `MaskedUninterruptible`; the map is empty and its Async result remains pending before and after CM return. Releasing the tracer produces `BufferFailure`, then the harness joins. The unpaused control has that result before CM return. | **Confirmed library behavior at this CM/tracer scope.** This does not execute the full Server or establish behavior with every deployment tracer. |
| Foreign frame | An externally forked outbound caller pauses at `TrIncludeConnection Outbound`, before touching the connection map. CM returns with an empty map and that caller still pending. The control cancels/joins the caller before CM scope exit; it has a result afterwards. Both cases finish harness cleanup. | **Model artefact / ownership over-approximation.** The extra caller is explicitly outside ouroboros ownership. This is no library-owned-worker cleanup defect, and does not reproduce an internal saved-frame representation. |

The self-purge test has exactly one socket close, admission already joined before
the failure, and the final ordered event list
`AdmittedAndJoined, BufferFailed, Cleanup, SocketClosed, CleanupCounters,
Shutdown, CMReturned, HandlerJoined`. The control uses the same one-unit
observation delay without forcing completion by joining. Every experiment has a
ten-unit timeout. Each property runs once; this is neither randomized scheduler
coverage nor an exhaustive IOSimPOR run.

To reproduce with cached offline dependencies, use a scratch checkout of the pin
and keep the build tree, Cabal config, summaries and logs in the task scratch
area. Before **each** Agda or Cabal process, require empty `pgrep -x agda` output
and `free -g` available memory at least 14. Run one heavy process at a time:

```sh
git apply --check /absolute/path/to/ShrunkCleanupReplay.patch
git apply /absolute/path/to/ShrunkCleanupReplay.patch
cabal --config-file="$task_scratch/cabal.config" build --offline -j1 \
  --builddir="$task_scratch/cabal-build" \
  ouroboros-network:test:framework-sim-tests
cabal --config-file="$task_scratch/cabal.config" list-bin --offline \
  --builddir="$task_scratch/cabal-build" \
  ouroboros-network:test:framework-sim-tests
/path/printed/by/list-bin -p '/ShrunkCleanupReplay/' \
  --quickcheck-tests 1 --quickcheck-verbose
```

The new patch passed an independent `git apply --check` against pristine files
from the pinned Git object; applying it produced files byte-identical to the
test checkout. The existing replay binary was rerun in this continuation:
**all five properties passed**, exit 0, reported 0.03 s. That is a new execution
of the earlier build, not a fresh rebuild. The earlier offline `-j1` build
passed in 14.25 s / 393,304 KiB peak RSS. The final continuation also rebuilt
offline with `-j1` and an explicit task-scratch builddir: **53.70 s / 0.689 GiB
peak RSS**, without warnings. All five newly built tests passed (reported 0.02 s).
Final model checks and G5 status are recorded in [increment 99](../docs/lifecycle/Supervision.md#ninety-ninth-increment-g5-trace-shrinking-and-conformance-tests).


## Quiescent shutdown prototype (increment 100)

16 November 2026. [QuiescentShutdownPrototype.patch](QuiescentShutdownPrototype.patch)
is a standalone patch against network
`2f1c154f248659b89523d5679ca532f442e7ed2a`. Apply it to pristine source, rather
than stacking it with the earlier replay patches. The durable edited checkout is
`/home/rye/YE_Workspace_Research/Workspace_IOG/git_repos/ouroboros-network-cm-pin`.
GHC **9.6.7**, Cabal **3.12.1.0**, io-sim/io-classes **1.8.0.1**; offline builds
use the existing Cabal store and `-j1`. No dependency pin changes or Agda runs.

The patch changes six Haskell-tree files, **695 insertions / 28 deletions**:

| File (under `ouroboros-network/`) | Added / removed | Purpose |
| --- | ---: | --- |
| `framework/lib/Ouroboros/Network/Server.hs` | 17 / 5 | Masked fork/registration of admission Asyncs; after the action/race/accept scopes unwind, join every result without cancellation, inside the IG callback and before CM shutdown. |
| `framework/lib/Ouroboros/Network/ConnectionManager/Core.hs` | 43 / 22 | One historical registry shared by inbound/outbound forks; fork/register masked together. Preserve the old map-snapshot finalizer and run the historical cancellation/join sweep even if its tracing fails. |
| `framework/sim-tests/Main.hs` | 5 / 1 | Register the two conformance modules. |
| `framework/sim-tests/Test/Ouroboros/Network/QuiescentAdmission.hs` | 284 / 0 | Adapt the late replay and add controlled admission/teardown tests. |
| `framework/sim-tests/Test/Ouroboros/Network/QuiescentShutdown.hs` | 343 / 0 | CM and full Server self-purge, rollback, and explicit failed-progress fixtures. |
| `ouroboros-network.cabal` | 3 / 0 | Test module registration. |

Only **60 insertions / 27 deletions** concern production source. The sweep polls
completed handlers, cancels pending handlers concurrently and observes every
`waitCatch` result. History survives map rollback, replacement and deletion;
completed handles remain retained until CM scope exit. This prototype trades
memory for a simple historical certificate; it has no early reclamation policy.
Handler `asyncWithUnmask`, uninterruptible cleanup and explicitly unmasked
TIME_WAIT remain unchanged. Admissions retain their original masking state.
`waitCatch` observes worker failures so one failure cannot skip later joins;
this does not introduce a new worker-error propagation policy.

### Controls and physical observations

All three earlier test modules were recovered byte for byte from their patches;
their overlapping Main/Cabal registrations were combined manually. With both
production files pristine, **all 11 original properties passed** by asserting
their documented defects/controls (1.50 s). The original POR negative exhausted
**628 schedules**, schedule bound **20,000**, branching **20**; its missing-release
witness was reproduced. The saved original binary was retained for comparisons.
Those three test modules are superseded in the final prototype by the two new
modules; the original standalone patches above remain unchanged.

The same four positive assertions were also built and run with pristine
production files: **4/4 failed**, exit 1 (0.28 s). They require no unreleased
accepted connection, admission join before CM shutdown, paused CM self-purge
waiting, and paused full Server self-purge waiting. The latter two report
`shutdownWaited = False` on the baseline; they fail on the missing wait, rather
than a watchdog or a harness fault. Restoring the production patch makes them
pass. An earlier development run had an extra read of an already consumed gate;
its two watchdog failures are excluded from this acceptance result.

The pristine full-Server control polls the scope while the cleanup tracer gate
is closed. It then opens the gate before reading the final handler result. Its
observation is that Server did not wait for the closed gate. The direct-CM
replay above separately observes the handler result still pending after CM
return. [Direct-CM observation](#handler-self-purge-before-the-cm-returns-12-november-2026),
[full-Server test body](QuiescentShutdownPrototype.patch).

Final prototype: **18/18 properties pass** (final run **1.97 s**), with seed **100** and one case per
property. Four intentionally assert **failed progress**, described below; they
are not successful shutdown executions. The two POR properties exhaust
**597 schedules each** at the original 20,000/20 bounds. Added synchronization
changes schedule identities/counts, so baseline schedule controls are not copied
verbatim onto the modified thread tree. Exhaustion is within these POR bounds,
not exhaustive Haskell concurrency coverage.

The controlled admission test uses the real Server, IG, accept loop, admission
and production handshake handler. It pauses the admission's first counter tracer
after map publication, observes listener shutdown, and requires Server pending
and no CM `TrShutdown` until the gate opens. It checks the admission is unmasked,
a handler was born, and strict IOSim shutdown has no threads left. The same
checks pass for normal return, action exception, IG-first, accept exception and
external cancellation. The handshake receives no peer handshake and reaches its
ordinary timeout; the worker is never cancelled. This is a new single-trace
join-order test, complementary to POR's first-step delays, not a claim that the
old combined late-include trace has now been reproduced on unpatched source.

Self-purge runs both at direct-CM scope and through actual Server/IG/accept
scopes. Transport, successful handshake publication, buffer failure and an empty
mux are fixtures. Direct admission is explicitly joined; the Server route
observes IG receiving the notification and lets admission finish. The actual
CM-created handler Async is captured from the transition tracer. In the paused
case the callback has `MaskedUninterruptible`, the map is empty, exactly one
connection socket has closed and `pollSTM` is `Nothing`. A separate observer
requires the CM/Server Async still pending after `TrShutdown`, then releases the
gate. The handler has `BufferFailure` **when the scope returns**, before the
harness's final join. No-pause controls already have the result. Strict IOSim
shutdown checks the remaining owned threads. The pre-publication rollback case
throws from the existing transition tracer after handler birth: `modifyTMVar`
restores an empty map while that handler is pending; the registry sweep still
cancels it, closes its socket and returns with `AsyncCancelled` available.

The escaped-API control still accepts a direct include after Server return. It
runs a new handler to handshake timeout; the prototype intentionally adds no
closed-handle flag. Caller ownership is therefore still an API scope premise.

### Progress findings and limits

- Permanently closing the cleanup-tracer gate produces IOSim `FailureDeadlock`
  for both CM and Server. Teardown does not bypass a pending physical result.
- A synthetic handler that throws before publishing its handshake promise
  finishes and purges its map entry, but Server's admission remains blocked.
  After observing Server stop, the harness stops IG's periodic timer so IOSim
  can report a finite deadlock. No CM shutdown event occurs. This exercises the
  **CM-PUB1 publication contract**, not the production handler's entire injected
  tracer/classifier route. The historical registry cannot recover a worker
  before the Server join reaches CM shutdown. A terminal-publication/recovery
  mechanism is still required for unconditional progress.
- With **101 actual Server admission workers/CM handlers**, delay all handshake
  publications until IG has stopped and joined. The real capacity-100 information
  channel commits **100 notifications**; the remaining write blocks an admission
  and hence Server's join. Wrapping `writeMessage` only counts committed writes;
  it delegates every write to the real channel. IOSim reports deadlock before
  CM shutdown. Thus IG-first/late-producer progress needs an explicit drain or
  terminating notification policy; the existing single final drain is insufficient.

Normal joins occur inside IG's callback, so IG can still consume notifications
unless it has itself failed/exited. This placement improves the normal route
but does not discharge the IG-first counterexample or establish correspondence
with every model shutdown ordering. The Haskell history sweep also runs after
the map-based finalizer exits, while the Agda variant allows it to run during
`closingCM`. [Model and prototype ordering](../docs/design/DesignContract.md#model-and-prototype-ordering).
These are finite conformance experiments,
not a universal safety/progress/refinement theorem. Dedicated physical-result
schedules for all §5 phase-C detachments, outbound rollback/query/alias paths,
pruning/replacement, TIME_WAIT tails, multiple listeners, fork-allocation failure
and deployment callback contracts remain open. Existing tests exercise related
operations but do not replace those missing conformance certificates.

### Existing suites, build evidence and reproduction

The existing `framework-sim-tests` properties ran serially with seed **100**:
**37/38 pass at 100 cases**; `bidirectional Sim (IG race)` reaches the 60-second
per-property limit. That property also times out at 100 cases on the saved
unpatched binary. At **10 cases**, both pass (baseline 12.37 s, prototype 13.23 s
in the comparison run). The final restored source is rerun separately: all 37
other properties at 100 cases (**33.44 s**) and IG-race at 10 cases (**12.99 s**). Coverage output includes
low/zero-frequency labels, including pruning; passing these runs is not a claim
that every production branch was exercised. Nightly-only exploration and other
Cabal suites were not run.

The original offline control build passed in **52.87 s**, peak **704,388 KiB**
RSS. The final restored build passed in **13.89 s**, peak **699,040 KiB** RSS,
without compiler warnings; control rebuilds also pass. Every
Cabal build was guarded by `free -g` available memory **at least 10 GB** and an
empty Agda/GHC/Cabal process check; there was one Cabal build at a time. Logs,
Cabal config/build tree, original/control binaries and verification files remain
in the supplied task scratch directory. No scratch paths are required to apply
the patch. Development compiler diagnostics, one 30-second harness watchdog
stop, and the excluded consumed-gate run are not counted as successful checks.

From the pinned Haskell checkout, after applying this patch:

```sh
# Set task_scratch to a writable log/build directory. Its cabal.config is a copy
# of the user config with build-summary/logs-dir redirected there; retain store.
free -g
pgrep -x agda
pgrep -x ghc
pgrep -x cabal
# Proceed only with >=10 GB available and no other heavy build.
cabal --config-file="$task_scratch/cabal.config" build --offline -j1 \
  --builddir="$task_scratch/cabal-build" ouroboros-network:test:framework-sim-tests
cabal --config-file="$task_scratch/cabal.config" list-bin --offline \
  --builddir="$task_scratch/cabal-build" ouroboros-network:test:framework-sim-tests
# Set sim_tests to that printed binary path.
"$sim_tests" -p '/Quiescent/' --num-threads 1 \
  --quickcheck-tests 1 --quickcheck-replay 100 --quickcheck-verbose
"$sim_tests" -p '! /Quiescent/ && ! /bidirectional Sim (IG race)/' \
  --num-threads 1 --quickcheck-tests 100 --quickcheck-replay 100 --timeout 60s
"$sim_tests" -p '/bidirectional Sim (IG race)/' --num-threads 1 \
  --quickcheck-tests 10 --quickcheck-replay 100 --timeout 60s
```

For the four positive baseline controls, reverse only the patch hunks for
`framework/lib/Ouroboros/Network/{Server.hs,ConnectionManager/Core.hs}` (paths
prefixed by `ouroboros-network/`), leaving the conformance modules registered.
Rebuild with the same guarded command and run:

```sh
"$sim_tests" --num-threads 1 --quickcheck-tests 1 --quickcheck-replay 100 \
  --quickcheck-verbose \
  -p '/no unreleased accepted/ || /delayed Server worker/ || /paused cleanup: CM/ || /Server self-purge: empty/'
```

Expected baseline exit is **1**, with four failures. Restore the production
hunks and rebuild before running the full conformance group. The final saved
patch passed independent `git apply --check` and application to pristine pin
files; all six resulting files match the tested checkout byte for byte.

**Local Git limitation.** The requested `cm-quiescent-prototype` branch creation
failed because the checkout's `.git` is mounted read-only. No local Haskell
commit/branch could be created; HEAD remains detached at the pin. The source
patch is present in the durable checkout and in this artifact. Nothing was
pushed. No git command was run in the Agda repository. See
[Prototype result](../docs/design/DesignContract.md#prototype-result) and
[increment 100](../docs/lifecycle/Supervision.md#one-hundredth-increment-quiescent-shutdown-haskell-prototype).
