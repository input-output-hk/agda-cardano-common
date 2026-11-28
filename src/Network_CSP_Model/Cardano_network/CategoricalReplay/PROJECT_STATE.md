# Development state

## Objective and completion criteria

Check mini-protocol captures with categorical-crypto's generic trace verifier,
starting with LeiosFetch, in this isolated library. Completion requires a
working raw-log workflow, checked `Checkable`/`Complete` instances, justified
hint reconstruction, and acceptance correspondence with existing Fetch replay
under its observation and capture assumptions. This implementation is now
available for five protocol modes, with the retained batch workflow and Niten
validation below. Remaining work concerns real-capture coverage gaps, the eight
earlier Fetch rejections and optional model extensions; see Next action.

## Completed: explicit-step machine adapter

- Independent library and source namespace; existing libraries are unchanged.
- Generic adapter from `Semantics.Replay.Replay 0ℓ S E` to
  `Machine (Action ⇿ E) I`.
- Original transition derivations are preserved, with explicit silent actions.
- `realize`, `project`, `sound`, and `bridge` establish finite-run correspondence.
- Fetch instance at arbitrary client depth; source-level semantic checks cover
  checked client replies, server service, draining, and an impossible trace.

The adapter and proof modules use `--safe`, without holes or added axioms. The channel sum
is unfolded locally inside the observation-alignment proof, following the
categorical library's opaque interface convention.

## Completed: explicit-hint verification

- `LeiosFetch.Checkable k` provides data-only `wire`, `serve`, `throw`, and
  `drain` hints.
- Visible checking reuses the original proof-carrying transition menu. Silent
  checking constructs original service, throw, or stop-and-drain derivations.
- `checkable` implements the unmodified generic trace interface.
- `complete` proves genuine error refutations and output/target uniqueness for
  each fixed hint, including arbitrary machine inputs.
- `verified-observation` preserves every submitted visible row;
  `verified-sound` extracts the corresponding original Fetch execution with
  the exact final state.
- `VerifierTests` computes generic `validTrace?`, `verifyTrace`, and `passing?`
  results for client/server exchanges, transaction bitmaps/counts, both server
  choices, draining, invalid hints, depth limits, error location, and output
  expectations. It also derives a logical impossibility from a rejected hinted
  trace using the generic completeness theorem.

## Completed: reconstruction and unhinted typed-log decision

- `Reconstruct.entries` and `expectations` compute proof-free entries and aligned
  output expectations from an original weak execution.
- `preserves-events`, `certificate`, and `outputs-match` preserve the exact
  visible rows, final state, and expected outputs.
- `final-unique` and `recheck` prove that actual generic verification returns
  the same target, including silent-only and trailing-silent executions.
- `Decide.check` uses the existing exhaustive Fetch decider to reconstruct an
  execution, then executes generic `passing?` before returning acceptance.
- `Certified` packages actual verification evidence with exact row preservation.
  `correspondence` proves equivalence with the original Fetch trace predicate.
  Negative decisions refute every possible certified expansion of the rows.
- `ReconstructionTests` checks client/server/drain reconstruction, exact outputs,
  distinct serve/throw EOF targets, a silent-only suffix, depth zero, wrong-role
  and wrong-kind errors, and mismatch followed by a forbidden new request.

## Completed: file-level CLI and raw-capture workflow

- `Report.agda` reuses the existing normalized Fetch parser, calls `Decide.check`,
  and preserves original checked-history and draining diagnostics.
- Optional `.src` maps must have one positive, increasing raw coordinate per
  event. Rejection positions count visible rows, never inferred silent entries.
- The initial standalone Fetch entry point emitted status-derived tags and exit
  codes with default depth 150. It was later replaced by the unified executable
  and removed after protocol selection became mandatory.
- `tools/check_log.py` normalizes raw captures with the existing Fetch-only
  adapter and checks every extracted session with its source map. Empty
  captures are invalid; timeout/runtime/tag mismatches are inconclusive.
- `tools/test_cli.py` tests the compiled programs, and `examples/` provides
  small synthetic normalized and raw inputs. `USAGE.md` documents both workflows.

## Completed: synthetic diagnostic profiling

- `tools/benchmark.py` records repeatable synthetic timings and peak RSS using
  GNU time, with binary/input fingerprints and explicit inconclusive outcomes.
- Profiling exposed the sequential prefix-reporting cost. `Report.agda` now
  uses binary prefix search and validates the accepted/rejected boundary.
  The original sequential scan remains a fallback. Protocol verdicts and
  visible/raw coordinate semantics are unchanged.
- Three repeated runs per workload before/after showed the 2001-event
  late-rejection median falling from 2.266953 s to 0.050415 s; the measured
  before/after peak RSS for that case was 15612/14960 KiB.
- `PERFORMANCE.md` records workloads, method, exact results and limits.
  These are synthetic results, not deployment evidence.

## Completed: ChainSync control verification

- Added `FunctionalReplay.Check`: certified deterministic next-function checking
  for a replay model with no silent steps. It provides unit-hint `Checkable`,
  `Complete`, exact outputs, original-run certificates and correspondence.
- `ChainSync.Checker k role` instantiates the unchanged control-only source model.
  The generic verifier is the runtime decision procedure; no old search precedes it.
- Shared `Files` helpers were extracted without changing Fetch framing/map
  behavior. A shared CLI helper initially supported a separate ChainSync
  executable; both were later removed in favor of the unified entry point.
- `check_log.py --protocol chainsync` selects ChainSync sessions from the
  existing normalizer's control mode. Protocol selection is now explicit.
- Synthetic normalized/raw ChainSync examples and a separate CLI suite were added.
- `CHAIN_SYNC.md` records control-only scope, build/use commands and assumptions.

## Completed: unified executable

- `Arguments.agda` parses explicit protocol flags and shared file/depth/map
  options under `--safe`. Fetch uses `--fetch` and ChainSync uses
  `--chainsync`; default bounds remain 150 and 300.
- `CategoricalReplay/Main.agda` is the single recommended IO entry point and
  routes to the unchanged Fetch or ChainSync pure report.
- The raw wrapper supplies the appropriate protocol flag to that same binary.
  The older standalone entry points were subsequently removed.
- `test_unified_cli.py` checks dispatch, grammar separation, defaults beyond
  the other protocol's bound, explicit overrides, source maps and argument errors.
  The ChainSync suite now invokes the unified binary with its protocol flag.
- The fresh argument-parser/entry-point typecheck and GHC 9.10.3 linking passed.
  All 23 CLI methods passed: 5 unified, 13 Fetch, 5 ChainSync, including the
  existing 42 verdict comparisons against the original replay checker.
  Both normalized examples also passed through the unified binary.
- `USAGE.md` and `CHAIN_SYNC.md` now recommend one build and one executable.
  Protocol models and generic verifier implementations were not changed.

## Completed: BlockFetch control verification

- Added `BlockFetch.Checker.Client k` and `Checker.Server` against the unchanged
  client and server source replay models. Singleton-successor proofs establish
  deterministic next-function soundness and completeness; silent relations are
  empty. Both instantiate the existing `FunctionalReplay.Check` adapter.
- Runtime decisions execute the unmodified generic verifier directly, with unit
  hints and exact observations. Source-run correspondence is inherited for
  each endpoint. No preliminary exhaustive BlockFetch search is used.
- `BlockFetch.Report` selects the endpoint from the role header, reuses the
  original strict parser and state descriptions, and preserves source-map
  validation and visible/raw rejection coordinates.
- The unified executable accepts `--blockfetch`, default client depth 100.
  The raw wrapper accepts `--protocol blockfetch` and filters normalized control
  sessions accordingly. The server stays sequential and ignores client bounds.
- Proof computations include both endpoint certificates, exact row preservation,
  pipelines, request-during-stream, batch prefixes, depth zero, invalid phases
  and a generic-rejection-to-source-impossibility result.
- Agda 2.8.0 freshly checked the new checker, report and tests under `--safe`,
  plus the updated argument parser and IO entry point. GHC 9.10.3 linked the
  unified executable successfully with `-O -threaded -rtsopts`.
- All 28 CLI methods passed: 5 BlockFetch, 5 unified, 13 Fetch and 5 ChainSync.
  The 31 new BlockFetch comparisons plus the existing 42 comparisons agree
  with the original checker (73 total). Raw tests cover both endpoint roles,
  source coordinates, selected-protocol filtering and no matching sessions.
- `BLOCK_FETCH.md`, the normalized example and the raw JSONL example describe
  control-only scope and usage. No original protocol, PTree bridge, or external
  verifier source was modified.

## Real Fetch capture validation (2026-11-19)

An external capture (not distributed with this repository) had 1,094,709,755 bytes,
2,675,000 lines. Its SHA-256 is
`ff368e837063f7d868ef609ff80a5361cf8ba504a3a34449619c2c0338053a53`.

The pre-BlockFetch unified executable checked all 4,192 extracted Fetch sessions
at client depth 150: 4,184 accepted prefixes and eight protocol rejections,
without invalid-input or inconclusive invocations. Coverage was 709,960 visible
events, 883 client sessions and 3,309 server sessions. All eight rejections
matched the original CSP replay checker at the same event indices; accepted
sessions were not all rerun through the reference checker.

Every rejection encountered a new request while the sequential server model
still held the previous request. Some boundaries have long time gaps. The log
contains only LeiosFetch (709,960 rows) and LeiosNotify (1,965,040 rows); it has no
Mux, handshake or cleanup records. Merged connection incarnations are therefore
a possible explanation, not a confirmed cause. These results alone do not prove
a deployed protocol violation. No ChainSync or BlockFetch capture validation is
provided by this file.

The checked binary's SHA-256 was
`bfb06fc15ba60cb55c6d6208fa3d932c0a4abadc3e605b7afb63d3f0de092d77`;
the BlockFetch integration subsequently rebuilt that executable. The full real
capture was not rerun after this integration; existing Fetch regressions passed.

## Completed: TxSubmission2 enriched-control verification

- Added `TxSubmission2.Checker k role` against the unchanged
  `TxSubmission2Session.Spec k role.model`. Visible steps are definitionally
  successful source next updates and the silent relation is empty, so it
  instantiates `FunctionalReplay.Check` directly, without new reconstruction
  or preliminary exhaustive protocol search.
- The inherited unit-hint Checkable/Complete instances and exact observations
  preserve bidirectional source-run correspondence. Runtime decisions execute
  the unmodified categorical generic verifier.
- `TxSubmission2.Report` reuses the source strict parser, state descriptions and
  next function for diagnostics. It retains visible-event, normalized-line and
  optional raw-line coordinates, with shared source-map validation.
- Added `--txsubmission2` to the unified executable and
  `--protocol txsubmission2` to the raw wrapper. The default bound is 4 and
  applies to asynchronous requester/server messages. The submitter/client
  remains sequential and ignores the supplied requester bound.
- Raw normalization requires a logged JSON boolean blocking flag for
  RequestTxIds and an ID count/array for ReplyTxIds. Missing evidence, invalid
  types or conflicting counts remain invalid input; nothing is inferred from
  later events. Other protocol modes still do not select TxSubmission2 rows.
- Safe proof computations cover both source-run certificates and final states,
  exact row preservation, mixed FIFO families, blocking exclusivity, Init,
  reversed roles, capacity/depth-zero behavior and source impossibility derived
  from generic rejection. The endpoint imports all earlier proof-test endpoints.
- Agda 2.8.0 freshly checked the new checker, pure report and proof tests under
  `--safe`, plus the updated arguments and unified IO entry point. GHC 9.10.3
  linked the executable with `-O -threaded -rtsopts`.
- All 35 CLI methods passed: 7 TxSubmission2, 5 unified, 5 BlockFetch,
  5 ChainSync and 13 Fetch. The 37 new comparisons plus the previous 73 agree
  with the original checker (110 total). Tests also cover raw roles, strict
  evidence, source coordinates, map validation, defaults and explicit overrides.
- Added normalized and enriched raw examples and `TX_SUBMISSION2.md`.
  No original protocol, PTree bridge, normalizer or external verifier source
  was modified. The supplied real capture has no TxSubmission2 rows, so the
  new protocol has synthetic/enriched-control validation only.

## Completed: bounded LeiosNotify verification

- Added `LeiosNotify.Checker depth role` against the unchanged
  `LeiosNotifyPipeline.Spec depth role.leiosNotify`, matching the original
  `Main --notify` target. This is explicitly the bounded prototype, not
  implementation-lookahead Notify or the older strict alternating table.
- The deterministic adapter uses source `nextKind` after `forget` with an empty
  silent relation. It inherits unit-hint Checkable/Complete, exact observations
  and bidirectional source-run correspondence. Runtime decisions execute the
  unmodified categorical verifier without preliminary exhaustive search.
- Announcements, offers and votes retain their parsed metadata in entries and
  outputs; the source transition function checks only kinds and agency.
  No payload-validity or provenance claim is added.
- Added `--notify` and raw `--protocol notify`, default depth 1. Notify bounds
  credits at both roles. Quit freezes requests; clients may drain notifications,
  while servers cancel owed credits before Done under this bounded model.
- Added safe proof tests for both final-state certificates, exact rows, all
  notification families, pipelines, zero depth, finite prefixes, draining
  asymmetry and source impossibility derived from generic rejection.
- Agda 2.8.0 freshly checked checker, report, tests and argument parser under
  `--safe`, plus the unified IO boundary. GHC 9.10.3 linking passed with
  `-O -threaded -rtsopts`.
- All 41 CLI methods passed: 6 Notify, 7 TxSubmission2, 5 unified, 5 BlockFetch,
  5 ChainSync and 13 Fetch. All 32 new bounded Notify comparisons agree with
  original `Main --notify`; the earlier 110 comparisons also passed (142 total).
- Added `NOTIFY.md`, normalized/raw examples and usage notes. No original model,
  PTree bridge, normalizer or external verifier source was modified.

## Notify real-capture observation scan (2026-11-19)

A full-file namespace count found 1,965,040 Notify rows. It found zero RequestNext
or NotificationRequestNext rows and zero Votes rows. The recorded counts are:

| Kind | Receive | Send |
| --- | ---: | ---: |
| BlockAnnouncement | 171532 | 355574 |
| BlockOffer | 164155 | 342660 |
| BlockTxsOffer | 163975 | 338938 |
| Canceled | 191785 | 235563 |
| Quit | 237 | 192 |
| Done | 192 | 237 |

This is observation preflight, not a complete bounded-checker verdict run.
Without recorded credits, the capture does not support meaningful verification
under the bounded full-observation model. No request rows were fabricated and
no payload rows were erased.

The original lookahead tool provides a distinct
`driver-log-no-request-votes` observation. A categorical adapter for that model
and observation remains the next implementation step. The scan alone does not
establish intentional silencing, freshness, order or losslessness. Those capture
assumptions must be declared and justified before interpreting lookahead results.

## Completed: Niten Fetch empty-reply investigation

- Preserved the exact six-event `s0037-fetch-client` sequence and original source
  map under `examples/regressions/leiosfetch-empty-reply/`, with raw wire records
  and permanent handshake/error evidence in `evidence.json`.
- The capture requests 140 transactions, receives zero, then sends more requests.
  At raw line 34845 the node logs `MsgLeiosBlockTxs count mismatch: (0,140)`;
  Mux Dead, MuxErrored, ShutdownPeer and cleanup follow. These events occur before
  the later process restart and within the same recorded connection.
- Inspected local prototype consensus revision
  `2416493bfdbe93b761b3a4bb1ccf2b4a913e5e4b`: client count validation rejects
  a short batch, server handling requires every requested offset, and the tracer
  records actual vector length. The current checkout is a different implementation
  generation; neither local source revision is asserted to identify a captured binary.
- No count-rule relaxation is warranted by this evidence. Later wire sends precede
  the recorded exception exit and occur on a separate sender thread; they do not
  establish successful application validation. Exact scheduler causality and the
  remote peer's reason for sending an empty batch remain unknown.
- The first two wire events are accepted only by the existing existential drain
  path. The third event is the first rejected prefix, because draining forbids
  further requests. This preserves the distinction between handler failure and
  local weak-prefix acceptance.
- Added three compiled regression methods for full-trace rejection at the original
  coordinates, qualified drain-prefix acceptance, and raw excerpt normalization.
  All 16 Fetch CLI methods passed, including 20 previous differential cases and
  two new comparisons with the original checker.
- `FETCH_EMPTY_REPLY.md` records immutable source comparison points, raw-line
  evidence, scope and reproduction commands. No Agda model, categorical verifier
  implementation, normalizer or binary was changed. No proof rebuild/relink or
  unrelated protocol-suite rerun was needed.

## Completed: reproducible capture batch workflow (2026-11-20)

- Added standalone `tools/check_capture.py` for all five supported protocol modes,
  retaining the existing pure/categorical checkers and original normalizer.
  The earlier single-protocol wrapper remains unchanged.
- A fresh output directory contains schema-versioned manifest/summary JSON,
  append-only per-session JSONL, normalized inputs/source maps and stdout/stderr.
  Exact checker, optional original reference, normalizer and runner snapshots
  are retained with SHA-256 identities. `--copy-capture` additionally retains
  and checks a verified raw snapshot; otherwise the input must remain unchanged.
- Records all bounds (including explicitly selected Notify depth), boundary mode,
  resource limits, role coverage, original source coordinates and comparisons.
  NewMux/lifecycle conventions are explicit and never silently substituted.
- Each protocol is normalized separately, blanking unrelated raw rows to retain
  original coordinates. Missing/malformed TxSubmission2 evidence cannot poison
  otherwise usable protocols. Missing protocol, missing evidence, invalid input
  and inconclusive runtime/comparison/integrity outcomes remain distinct.
- Matching categorical tags/exits are mandatory. Timeouts, excessive output and
  absent/inconsistent tags cannot become protocol rejections. On Linux the
  runner kills its checker process group, caps saved output and passes an RTS
  heap cap. The old Python normalizer still has its existing buffering behavior.
- Batch exits are 0 accepted, 1 rejected, 2 invalid input, 3 inconclusive, 4
  incomplete coverage. Precedence is inconclusive > input error > rejection >
  coverage gap > acceptance; `coverage_complete` is reported independently.
- `tools/test_capture_batch.py` passed all 13 end-to-end methods with resource
  warnings treated as errors. Tests exercise real checker/reference binaries
  and controlled failure executables: provenance, coordinates, missing evidence,
  protocol isolation, timeouts, overflow, tag mismatches, absent binaries,
  reference disagreements, input mutation, lifecycle ambiguity and no overwrite.
- `BATCH_USAGE.md` describes commands, report fields, retention, limits and
  replay. Generated `reports/` bundles are ignored by this library's Git rules.
  No Agda source, model, original normalizer or external library was modified;
  no proof rebuild or executable relink was needed.

### Full Niten batch validation

This historical validation used an external capture. The full capture, compiled
executables and generated report bundle are not distributed with the repository.
Use [BATCH_USAGE.md](BATCH_USAGE.md) to generate a bundle for your own capture.

Capture SHA-256:
`62518f46210bb1c3ef5038656be54428d7289344a4987f1b54c83b61ec268609`.

Checked executable SHA-256:
`7c638722f87b4157ac744a34b9a51ee4bceb4a6e4a0bb99136e6982a1fec1451`.

| Protocol | Bound | Sessions | Events | Result |
| --- | ---: | ---: | ---: | --- |
| Fetch | 150 | 216 | 35496 | 215 accepted, 1 rejected |
| ChainSync | 300 | 110 | 52819 | all client prefixes accepted |
| BlockFetch | 100 | 78 | 3774 | all client prefixes accepted |
| TxSubmission2 | 4 | 0 | 0 | missing wire-message records |
| bounded Notify | 1000 | 222 | 6644327 | all accepted |

All 626 reference comparisons agree. Capture and retained-artifact integrity
checks passed, with no runtime failures or malformed-input verdicts. The known
Fetch count-mismatch rejection remains at original raw line 27079.
The aggregate status is `protocol-rejected` (exit 1), and
`coverage_complete = false` because TxSubmission2 is absent. This reproduces
the prior checks while retaining their complete artifacts.

The full bundle retains the exact runner version used for that run. A final
targeted namespace guard then preserved the original exclusion of serialized
TxSubmission records and classified unknown namespaces as invalid input rather
than missing evidence. The final 13-method suite passed. The final runner was
also checked against the Niten TxSubmission selection: missing-protocol,
incomplete coverage, declared exit 4 and no integrity errors. The unchanged other-protocol paths
were not redundantly rerun after this targeted guard adjustment.

NewMux results retain the previously documented process-restart qualification.
This workflow adds no automatic process segmentation or lookahead Notify
verification. No success, completion, payload-validity or deployed-conformance
claim follows from prefix acceptance.

## Completed: standalone-library relocation (2026-11-27)

- Moved the complete standalone library into
  `src/Network_CSP_Model/Cardano_network/CategoricalReplay/`. The former
  `src/CategoricalReplay/` root no longer exists.
- Preserved the `CategoricalReplay.*` namespace, named Agda dependencies and
  `include: .`. The dependency remains categorical checker -> network replay
  library. The parent network library has no reverse dependency.
- Updated both Python runners to find the sibling
  `Replay/LogProcessing/normalize_logs.py`, all current documentation commands,
  parent README links and scope guidance. Tests already locate their sibling
  tools/fixtures relatively and required no source changes.
- All 57 CLI methods passed from the relocated tools directory: 16 Fetch,
  5 unified, 7 TxSubmission2, 5 BlockFetch, 5 ChainSync, 6 Notify and 13 batch.
  They used previously compiled checker/reference binaries;
  this was not a fresh executable rebuild or a repeat of the full Niten batch.
- Agda 2.8.0 freshly checked `CategoricalReplay/Main.agda` and
  `CategoricalReplay/LeiosNotify/Tests.agda` from the new standalone root,
  with 2 GiB RTS caps and no warnings. Only those endpoints' own interfaces
  were invalidated; their imports used valid caches as applicable.
- Restored the prior CSP dependency revision
  `bca6fd5927b6cf4728f91555b46bb54c94b8ab9d` with isolated dependency copies
  and a library registry pointing to the relocated standalone library. Dependency
  interfaces stayed outside the original checkouts. Update an old registration
  path as described in USAGE.
- Agda sources, protocol rules and library dependency declarations are byte-for-byte
  unchanged by this relocation. The move and path/documentation updates form a
  dedicated relocation change.

## Completed: documentation audit (2026-11-27)

- Compared current guides with the adapters, generic output observation,
  diagnostic implementations, CLI options and retained Niten summary.
- Updated protocol guides with the real ChainSync/BlockFetch client and bounded
  Notify results; identified the earlier missing-request/vote capture as
  historical. TxSubmission2 real wire coverage remains absent.
- Scoped Fetch reconstruction and binary-search diagnostics correctly, clarified
  exact echo-output equality and lookahead Notify, and corrected the pending
  milestones and executable availability. Kept historical benchmark measurements
  and immutable report artifacts unchanged.
- Both Python wrappers' help commands and the retained checker's help command
  passed. The five documented normalized examples accepted with 3/4/5/7/6 events
  respectively (Fetch/ChainSync/BlockFetch/TxSubmission2/Notify).
- Local Markdown links resolved and git diff --check passed. Only documentation
  changed; no Agda rebuild, full capture rerun or full CLI-suite rerun was needed.

## Completed: portable documentation (2026-11-27)

- Removed references to private report bundles, temporary validation files and
  machine-specific executable availability.
- Commands now use reader-supplied path placeholders or create their own build
  and normalization directories. Batch examples accept a user-supplied capture.
- Historical measurements and coverage remain documented, with full captures
  and generated artifacts explicitly identified as outside the repository.
  The committed Fetch regression remains available for reproduction.
- Verified local Markdown links against tracked files, shell-example syntax and
  the absence of private artifact paths. git diff --check passed. Documentation
  only; no executable or proof changes.

## Completed: explicit protocol selection (2026-11-27)

- The unified executable requires --fetch, --chainsync, --blockfetch,
  --txsubmission2 or --notify before the filename. Missing selection returns
  invalid-input/2; help remains available without a protocol.
- Both raw wrappers require --protocol. The capture runner accepts repeated
  selections and checks only those protocols; it has no implicit all-protocol
  selection. Missing selection fails before processing or creating a bundle.
- Wrappers, Fetch regressions and the synthetic benchmark pass --fetch explicitly
  to the unified executable. Original-reference invocation conventions remain
  unchanged. Per-protocol bounds and checker semantics are unchanged.
- Updated examples and protocol-selection descriptions. Fresh Agda 2.8.0 checks
  of Arguments and Main and GHC 9.10.3 compilation/linking passed.
- All 58 CLI test methods passed: 6 unified, 16 Fetch, 5 ChainSync, 5 BlockFetch,
  7 TxSubmission2, 6 Notify and 13 batch. This includes missing-selection cases
  and reference comparisons; ResourceWarnings were treated as errors.
- Both small synthetic benchmark outcomes passed. Documented shell syntax,
  explicit selection in all 18 checker commands, tracked Markdown links and
  git diff --check passed. No full real-capture rerun was needed.

## Completed: remove superseded CLI entry points (2026-11-28)

- Removed the standalone Fetch and ChainSync Main modules and their unused
  shared Cli helper. The unified CategoricalReplay.Main is the categorical
  executable entry point for all five protocol modes.
- Updated the module map, usage and ChainSync guide; historical validation
  records remain historical rather than advertising compatibility entry points.
- Checked every local Agda import: all 25 remaining modules are reachable from
  the unified CLI or proof-test roots, with no imports of deleted modules.
- Agda 2.8.0 freshly checked Main after invalidating only its own interface;
  imported interfaces were reused where valid. Code generation and incremental
  GHC 9.10.3 compilation/linking passed without warnings.
- All 58 CLI methods passed across seven suites, with ResourceWarnings treated
  as errors. Documentation links, shell syntax and git diff --check passed.
  No protocol model, checker proof, generic verifier or original replay source
  changed; no full capture rerun was needed.

## Validation

Reproduction commands below use the current relocated layout. Checks predating
2026-11-27 originally ran before the move. Register the documented dependencies
before running these commands.


On 2026-11-17, the original adapter endpoint and then the following verifier
endpoint were freshly checked with Agda 2.8.0 and a
2 GiB RTS heap cap, exiting successfully without warnings:

```sh
agda CategoricalReplay/LeiosFetch/VerifierTests.agda +RTS -M2G -RTS
```

Working directory: `src/Network_CSP_Model/Cardano_network/CategoricalReplay`. The adapter run's `Checking`
output included its tests, Fetch instance, and generic adapter. The new checker
and verifier tests were checked after their creation; the final revised
`VerifierTests` endpoint printed its own `Checking` line and exited 0.

On 2026-11-18, the reconstruction and decision modules were typechecked, then
the following endpoint printed its own fresh `Checking` line and exited 0
without warnings, under the same Agda 2.8.0 toolchain and 2 GiB cap:

```sh
agda CategoricalReplay/LeiosFetch/ReconstructionTests.agda +RTS -M2G -RTS
```

This endpoint imports both previous test endpoints transitively. The new modules
remain `--safe`; no new postulates, holes, termination bypasses, or weakened
protocol rules were introduced.

The CLI milestone was validated on 2026-11-18:

- Fresh typecheck of `Main.agda`, its `--safe` pure report, and newly imported
  existing parser modules, using Agda 2.8.0.
- Agda code generation and GHC 9.10.3 `-O -threaded -rtsopts` linking succeeded
  for the standalone `FetchReplay` executable.
- The unchanged reference `Replay/Main.agda` was generated and linked
  separately.
- All 11 compiled CLI regression tests passed, including 20 differential
  verdict cases against that reference, source maps, argument errors, draining,
  raw capture handling, and runtime verdict consistency.
- The normalized example and raw JSON example both accepted three events.
- `ReconstructionTests.agda` was rerun successfully from cached interfaces;
  this was not a fresh proof rebuild.
- `Main.agda` uses stdlib IO and is not `--safe`; the pure report and proof
  modules remain `--safe`, with no new postulates or proof gaps.

The diagnostic revision was freshly typechecked and rebuilt on 2026-11-18.
All 13 compiled CLI regression methods passed, including 20 differential verdict
cases and new validated-prefix boundary tests. Before/after profiles each
contained 18 successful expected-outcome measurements (36 total). The original
acceptance path was unchanged.

The ChainSync milestone was checked on 2026-11-18 with Agda 2.8.0 and a 2 GiB
heap cap. The new generic checker, ChainSync checker, tests and pure report
typechecked under `--safe`. The proof-test endpoint includes the previous Fetch
tests transitively. GHC 9.10.3 linked `ChainSyncReplay` and rebuilt Fetch after
shared-helper extraction. Five ChainSync CLI methods passed, including 22
differential verdict cases against the original `Main --chainsync`; all 13 Fetch
CLI methods also passed. No original protocol or external-library source was
modified. Only IO driver/entry modules omit `--safe`, using standard IO bindings.

The installed toolchain used standard-library 2.3, the matching classes/meta
packages, and agda-categories 0.3.0. The categorical-crypto revision was
`df6a1bda36c0181cf91bd429edf3f25a8e35236c`. The csp-ptree dependency
revision was
`bca6fd5927b6cf4728f91555b46bb54c94b8ab9d`.

Dependency copies and an isolated library registry kept generated interfaces
outside the original checkouts. These were validation arrangements, not
committed dependency pins or a persistent installation.

## Next action

Use the saved batch workflow for subsequent captures, preserving explicit model
bounds and capture boundary declarations. Obtain enriched TxSubmission2 wire
records and real server-role ChainSync/BlockFetch coverage.

Implementation-lookahead Notify remains an optional separate model extension
when needed, including its explicit no-request/votes observation. Preserve its
callback and freshness assumptions; bounded --notify remains distinct.

Validate TxSubmission2 against a suitable enriched real capture. Ordinary
traces without blocking and reply-emptiness evidence remain insufficient.

The Niten empty-reply rejection is explained by a recorded node error; preserve
its strict count regression. The eight earlier capture rejections still need
connection lifecycle evidence for investigation. Real client-side ChainSync and
BlockFetch validation is now recorded in the Niten batch; their server roles
and TxSubmission2 still need suitable captures. No new paired or heterogeneous interleaved semantics
have been implemented. Fetch reconstructs silent choices using the existing
exhaustive search; ChainSync, BlockFetch, TxSubmission2 and bounded Notify verify
visible control traces directly.

Build the unified checker using [USAGE.md](USAGE.md). Select --fetch
for Fetch, --chainsync for ChainSync, --blockfetch for BlockFetch,
--txsubmission2 for TxSubmission2 and --notify for bounded Notify. Compile the
original replay executable separately when reference comparison is needed.
