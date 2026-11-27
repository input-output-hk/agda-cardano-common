# Categorical mini-protocol replay

This standalone library develops log checking with
`CategoricalCrypto.Machine.Trace`, supporting LeiosFetch and control-only
ChainSync, BlockFetch, TxSubmission2 and bounded LeiosNotify. All new source,
tests and development notes live here. The existing CSP replay implementation,
its CLI, and the neighboring categorical-crypto library are unchanged.

The library lives under `Network_CSP_Model/Cardano_network/CategoricalReplay/`
but remains independent: this directory is its Agda include root and
`cardano-categorical-replay.agda-lib` keeps the `CategoricalReplay.*` namespace.
It depends on `cardano-network-csp`; the parent library does not depend on it.
Register both library files when checking the categorical modules.

## Current implementation

The machine adapter, explicit-hint checker, witness reconstruction, and typed-log
decision procedure are implemented. Hints are reconstructed automatically from
the existing exhaustive Fetch search, then checked by the unmodified generic
verifier. Acceptance is proved equivalent to the original Fetch trace predicate.
The unified CategoricalReplay executable and raw-capture wrapper are implemented.
See [USAGE.md](USAGE.md) for Fetch and [CHAIN_SYNC.md](CHAIN_SYNC.md) for ChainSync
build commands and checking `test.log`. ChainSync uses a reusable deterministic,
no-silent-step adapter and invokes the generic verifier directly.
BlockFetch now uses that adapter for both pipelined client and sequential server
control traces; see [BLOCK_FETCH.md](BLOCK_FETCH.md). TxSubmission2 also uses
the deterministic adapter, with reversed requester/submitter roles and strict
enriched-control evidence; see [TX_SUBMISSION2.md](TX_SUBMISSION2.md). Bounded
Notify uses the same deterministic adapter; see [NOTIFY.md](NOTIFY.md) for the
distinction from implementation-lookahead Notify and capture coverage.

| Module | Responsibility |
| --- | --- |
| `CategoricalReplay.Arguments` / `Main` | Unified protocol selection and IO entry point; required --fetch, --chainsync, --blockfetch, --txsubmission2 or bounded --notify flag. |
| `CategoricalReplay.ReplayMachine` | A generic Set₀ replay-to-machine adapter, explicit silent actions, and run correspondence. |
| `CategoricalReplay.FunctionalReplay` | Direct generic checking for deterministic replay models without silent steps, with source-trace correspondence. |
| `CategoricalReplay.LeiosNotify.Checker depth role` | Direct generic checking against the original bounded Notify credit model. |
| `CategoricalReplay.LeiosNotify.Report` / `Tests` | Payload-retaining reports and client/server shutdown certificates. |
| `CategoricalReplay.TxSubmission2.Checker k role` | Direct certified checking of the original requester/server and submitter/client control model. |
| `CategoricalReplay.TxSubmission2.Report` / `Tests` | Strict enriched-control file reports and source-run certificates. |
| `CategoricalReplay.BlockFetch.Checker` | Certified singleton-successor adapters for the original client and server control models. |
| `CategoricalReplay.BlockFetch.Report` | Role-selected control reports with visible/raw rejection coordinates. |
| `CategoricalReplay.ChainSync.Checker k role` | Unit-hint ChainSync control verification against the unchanged original rules. |
| `CategoricalReplay.ChainSync.Report` / `Main` / `Tests` | ChainSync file workflow and proof/computation checks. |
| `CategoricalReplay.Files` / `Cli` | Shared file framing, source maps, verdicts and IO dispatch. |
| `CategoricalReplay.LeiosFetch.Machine k` | Instantiate the adapter at the existing Fetch specification and client depth `k`. |
| `CategoricalReplay.LeiosFetch.Tests` | Client exchange, silent server service, client draining, and a rejected server trace. |
| `CategoricalReplay.LeiosFetch.Checkable k` | Data-only hints, checked transition derivations, error refutations, successor uniqueness, and verification soundness. |
| `CategoricalReplay.LeiosFetch.VerifierTests` | Executable generic-verifier decisions, first-error position, and exact-output observations. |
| `CategoricalReplay.LeiosFetch.Reconstruct k` | Extract hinted entries and expectations from original witnesses; preserve rows and targets; recheck with the generic verifier. |
| `CategoricalReplay.LeiosFetch.Decide k` | Decide unhinted typed logs using exhaustive reconstruction and generic validation. |
| `CategoricalReplay.LeiosFetch.ReconstructionTests` | End-to-end typed-log checks, EOF suffixes, target preservation, and exhaustive rejection. |
| `CategoricalReplay.LeiosFetch.Report` | Parse normalized Fetch input and source maps; report categorical decisions at visible-row coordinates. |
| `CategoricalReplay.LeiosFetch.Main` | Optional standalone Fetch entry point; normal use is through CategoricalReplay.Main. |
| `tools/check_capture.py` / `test_capture_batch.py` | Durable all-protocol batches, provenance, coverage and runtime checks. |
| `tools/check_log.py` | Reuse raw normalization and check selected Fetch, ChainSync, BlockFetch, TxSubmission2 or bounded Notify sessions. |
| `tools/test_cli.py` | Compiled CLI regressions and comparison against the original checker. |
| `tools/benchmark.py` | Repeatable synthetic acceptance/late-rejection profiling with per-process wall time and RSS. |

## Acceptance contract

A categorical machine input is a replay action:
either `event e`, containing a complete existing replay event (including its
Send/Recv direction), or `internal`, identifying a reconstructed silent step.
A visible action echoes `e` as its output; an internal action emits `nothing`.
These are interfaces of a validation machine. They do not reinterpret network
Send as categorical output or Recv as categorical input.

The machine's step constructors contain proofs of the original replay
relations. They do not duplicate the Fetch rules. For Fetch this preserves:

- client pipeline bound, FIFO reply handling, request hashes and counts;
- bitmap and canonical-offset checks and the existing role-specific wire caps;
- unlogged server service/throw and client stop-and-drain;
- finite-prefix acceptance, including unfinished sessions.

`Observes` erases only explicit internal steps and retains every visible event
in order. `realize` expands an original run into a categorical machine run.
`project` extracts an original run from any machine run. Both preserve the
exact starting and final state. `sound` validates a supplied observation.

The main theorem is:

```text
Original.HasTrace initial events
    iff
there exist expanded labels and a final state such that
    Machine.Trace.Run machine initial labels final
    and Observes labels events
```

The adapter theorem itself is a semantic equivalence. The new checker decides
validity of a supplied hinted expansion. A failed candidate expansion still does
not refute every expansion of an unhinted log.

The existing Fetch client/server bridge theorems connect the original replay
specification to the PTree protocol processes. This milestone reuses their
specification but does not import or restate those heavier bridges, nor does it
claim a new direct PTree or deployed-code conformance theorem.

## Hinted verification

`CategoricalReplay.LeiosFetch.Checkable k` defines these hints:

| Hint | Action | Original transition |
| --- | --- | --- |
| `wire` | `event e` | The legal visible Fetch step on `e`. |
| `serve` | `internal` | Busy server becomes ready. |
| `throw` | `internal` | Busy server enters the thrown state. |
| `drain` | `internal` | Open client starts draining. |

Hints contain only these tags, with no supplied proofs. Visible checking reuses
the original proof-carrying `steps` menu, including every protocol guard. The
checker constructs derivations for silent choices using the original rules.
Failures carry a reason and a refutation of the specified hinted step.
`complete` proves that errors refute and that a fixed hint determines output and
successor for every machine input.

The module exports `Verify = Machine.Trace.Verifier machine checkable`:

- `Verify.verifyTrace` returns a checked trace or a structured first error.
- `Verify.validTrace? complete` decides existence of a run with the supplied hints.
- `Verify.passing? complete observation` also checks output expectations.
- `verified-sound` turns any successful generic verification into an original
  weak Fetch execution with exactly the supplied visible rows and final state.

Outputs remain the event echoes of the adapter, not independently reconstructed
network responses. Every internal entry has a `nothing` output, so output
expectations must align with expanded entries, not just raw visible rows.
`VerifierTests` exercises this with `exactOutputs`. All five protocol adapters
use this observation: each expected `just (output e)` requires exactly that
event echo, and expected `nothing` requires no output; it is not a wildcard.
Equality covers the fields retained by each parser, not the truth of payload
claims in the log. The deterministic adapters have no internal entries.

A server log without an explicit service entry can be rejected by this checker
while a reconstruction of the same log containing `serve` is accepted. The
tests check both cases. The typed-log decision procedure below handles this
distinction by reconstructing an execution before checking its hints.

## Automatic reconstruction and typed-log checking

`Reconstruct.entries run` turns an original weak execution into a data-only
hinted trace. `expectations run` produces aligned output expectations.
`preserves-events` proves exact visible-row preservation, including payload
fields and order. `certificate` preserves the original final state, including
silent-only and trailing-silent suffixes. `recheck` proves that the actual
generic `verifyTrace` call returns a valid trace with that same target.

The public typed-log API is `Decide.check`:

```agda
module FetchCheck = CategoricalReplay.LeiosFetch.Decide 150

-- role : Common.Role; rows : List LeiosFetchSession.E
FetchCheck.check role rows
```

Its runtime chain is:

```text
Decide.check role rows
  -> existing Fetch hasTrace? search, with its accessibility certificate
  -> entries run + expectations run
  -> Machine.Trace.Verifier.passing?
       -> validTrace? -> verifyTrace -> Checkable.checkStep
       -> passes? with exact output equality
  -> Certified initial rows, or a refutation of every such certificate
```

A `Certified` result contains the expanded entries, expected outputs, the
generic verifier's actual valid trace and output-matching proof, and equality
between its visible rows and the input log. `correspondence` proves that this
certificate predicate is equivalent to the existing `Original.HasTrace`.

Reconstruction currently reuses the original exhaustive decision procedure.
It is not a new search algorithm. The generic verifier is called on every
successful reconstruction. If that call failed, the reconstruction proofs would
give a contradiction; its failure is not reclassified as protocol rejection.
A negative original search refutes every possible certified hinted expansion
preserving the input rows. A single rejected hint sequence still does not do so.

## Reproducible capture batches

Use `tools/check_capture.py` to check all supported protocols and retain a
versioned JSON manifest, per-session results, normalized inputs/source maps,
checker output and exact checker/normalizer artifacts. Optional raw-capture
retention and reference comparisons make later rechecks independent of the
temporary validation binaries. See [BATCH_USAGE.md](BATCH_USAGE.md) for commands,
coverage gaps, bounds, boundary conventions and exit precedence.

Historical Niten validation covered 626 sessions with 626 agreeing reference
comparisons, including the known Fetch rejection and missing TxSubmission2
coverage. The full capture and generated reports are not distributed with this
repository. A small reproducible Fetch regression is included under
`examples/regressions/leiosfetch-empty-reply/`.

## File-level workflow

From the repository root, after building `CategoricalReplay`, select the protocol
explicitly (Fetch in this example):

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/check_log.py test.log \
  --protocol fetch --binary /path/to/CategoricalReplay
```

The wrapper extracts Fetch-only sessions with the existing normalizer, invokes
the categorical CLI on every session, and supplies each source map. A capture
with no Fetch sessions is an input error. Normalized files can also be checked
directly with `CategoricalReplay --fetch FILE [DEPTH] [--source-map MAP]`; ChainSync uses a leading `--chainsync` flag, BlockFetch uses `--blockfetch`, TxSubmission2 uses `--txsubmission2` and bounded Notify uses `--notify`.

The runtime chain extends the typed checker:

```text
raw log -> existing normalizer -> session + .src map
  -> new Main -> Report -> existing Fetch parser -> Decide.check
  -> exhaustive reconstruction -> generic trace/output verification -> report
```

Failure coordinates count original visible rows, not inferred internal entries.
See [USAGE.md](USAGE.md) for verdict codes, capture assumptions, and examples.
Synthetic inputs are included under `examples/`.

## Build

Requires Agda 2.8.0 and these libraries registered in an Agda libraries file:

- `standard-library` (validated with 2.3);
- `standard-library-classes`, `standard-library-meta`, and `agda-categories`;
- `csp-ptree`;
- `cardano-network-csp` at `../../cardano-network-csp.agda-lib`;
- the neighboring `categorical-crypto` checkout, including `Machine/Trace.agda`.

From this directory:

```sh
agda CategoricalReplay/LeiosNotify/Tests.agda +RTS -M2G -RTS
```

An explicit isolated registry can be passed as `--library-file=/path/to/libraries`.
The endpoint checks the bounded Notify adapter and computation proofs, and imports
the earlier TxSubmission2, BlockFetch, ChainSync and Fetch proof-test endpoints transitively. Agda interfaces stay in this library's ignored `_build/` directory; executable
builds go outside the repository. Run one Agda process at a time.
The unified CLI entry point is `CategoricalReplay/Main.agda`; full linking
commands are in [USAGE.md](USAGE.md).

The Niten capture's Fetch rejection has been investigated: the node itself
logged `MsgLeiosBlockTxs count mismatch: (0,140)` and terminated the connection.
The exact sequence and original source coordinates are preserved as regressions;
see [FETCH_EMPTY_REPLY.md](FETCH_EMPTY_REPLY.md). The model's count rule remains
unchanged. A shorter prefix may accept only via draining, which does not establish
successful application validation.

## Next milestones

1. Investigate sequential-server Fetch rejections with suitable connection
   lifecycle evidence. Eight such rejections were recorded in an earlier capture
   that is not distributed here; both checkers agreed on their positions.
   See [PROJECT_STATE.md](PROJECT_STATE.md) for coverage and capture limitations.
2. Obtain real server-role coverage for ChainSync and BlockFetch and enriched
   TxSubmission2 wire records. The Niten batch covers the client roles of the
   first two protocols. TxSubmission2 requires blocking/emptiness evidence; see
   [TX_SUBMISSION2.md](TX_SUBMISSION2.md).
3. Add a categorical adapter for implementation-lookahead Notify and its explicit
   no-request/votes observation when that model is needed. The earlier capture
   omits both kinds and cannot meaningfully validate the bounded full-observation
   model; the later Niten capture includes suitable rows. See [NOTIFY.md](NOTIFY.md).
4. Consider paired or heterogeneous communication checking with explicit semantics
   when needed. Independent-session checking is already implemented in both raw
   wrappers; the batch workflow retains results across all five protocol modes.

See [PROJECT_STATE.md](PROJECT_STATE.md) for validation and continuation details.
