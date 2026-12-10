# Praos-over-Leios priority

BlockFetch (**Praos**) is prioritised over LeiosFetch (**Leios**) at each link's
send arbiter in the Cardano `NetworkLink` mux. Under contention *on the same
link* (in either direction), a pending BlockFetch `sndmsg` prunes a
concurrently-offered LeiosFetch `sndmsg` — but only while BlockFetch is actually competing, so LeiosFetch is
**delayed, not lost** (it reappears once the BlockFetch contention clears).

This folder collects the Cardano-specific priority work. The generic priority
machinery it builds on lives in the model-agnostic layer `CSP/Priority/`
(the operator `Priᶜ`, the finite-branching certificate `FinBr`, and the
`FinBr` closure lemmas — including `CSP/Priority/ClosureLoop.agda`'s
`finBr-loop0menu`/`finBr-⦀⋆` for the medium's `loop0 (pchoice …)` leaves).

## The idea

The channel-level priority operator `Priᶜ` (`CSP.Priority.Channel`) prunes an
offer whenever a *dominating* channel is present in the same node's finite offer
support. Two ingredients make it model praos-over-leios:

- **The order.** `bfOverLf` makes, per link, `sndmsg l d′ N2N_BlockFetch` dominate
  `sndmsg l d N2N_LeiosFetch` for **any** directions `d`, `d′` (and nothing else):
  `aboveBfLf (sndmsg l d LeiosFetch) = [sndmsg l lo BlockFetch, sndmsg l hi
  BlockFetch]`. Protocol identity is the `IDs` tag carried on every wire channel,
  so the order keys on a finite channel tag, never on payload. It is link-wide
  rather than per (link, direction) because `NetworkLink`'s `Transmitterₗ l` is
  *one* send arbiter accepting `sndmsg l d id` for every `d`; `Dir` only names the
  instance's initiating side, not a separate egress queue.
- **The placement.** `Priᶜ` overlays the per-link **send queue** `Inputsₗ l`
  (not the `Transmitterₗ` leaf). An `Input` cell offers its `sndmsg` only after
  it has buffered a message, so `Inputsₗ`'s offer support is *readiness-sensitive*:
  `Priᶜ` prunes LeiosFetch's `sndmsg` exactly when a BlockFetch message is
  genuinely queued. Overlaying the transmitter instead — whose menu offers every
  protocol unconditionally — would starve LeiosFetch outright.

## Modules

| Module | Lines | Purpose |
|---|--:|---|
| `BfOverLf.agda` | 177 | The channel-level priority **order** `bfOverLf : PriOrderC` over `Net Payload`: per link, BlockFetch's `sndmsg` (either direction) dominates that link's LeiosFetch `sndmsg` (either direction); every other channel pair is unordered. All order laws (irreflexivity/transitivity/soundness/completeness/inhabitation) proved by exhaustive case analysis. Consumed by `NetworkLinkPri`. |
| `NetworkLinkPri.agda` | 201 | The **prioritised medium**. Overlays `Priᶜ bfOverLf` onto each link's `Inputsₗ` send queue: `fbInputsₗ` assembles the required `FinBr` certificate (per-cell `finBr-loop0menu`, folded by `finBr-⦀⋆`), `TxSideₗ-pri` is the priority-overlaid Tx side, and `NetworkLinkPri`/`NetworkLinkPriA` (renamed into `Net_Api Payload`) are the drop-in replacements for `NetworkLink`/`NetworkA`. Construction only. |
| `FourNodeDiamondPri.lagda.md` | 47 | `systemPri` — the four-node diamond over the prioritised medium `NetworkLinkPriA`, reusing the existing `nodeA`/`nodeB`/`nodeC`/`nodeD` and `ioES` verbatim. A construction-only deliverable (it typechecks; no behavioural property is proved over the full system). |
| `TxSidePriOneLink.agda` | 243 | The **priority properties**, on a minimal fully-concrete `Params` (one link running exactly BlockFetch + LeiosFetch, both on `lo`) so the priority decision computes by reduction: P1 (prune-under-contention), P2 (delayed-not-lost), P3 (priority introduces no deadlock). |
| `TxSidePriCrossDir.agda` | 156 | **Cross-direction regression**: P1/P2/P3 again on `p₁` — `p₀` but with `linkConfig = (lo , BlockFetch) ∷ (hi , LeiosFetch) ∷ []` — BlockFetch buffered on `lo` still prunes LeiosFetch buffered on `hi`. |

## Properties (`TxSidePriOneLink.agda`, `TxSidePriCrossDir.agda`)

All three are proved by direct reduction on a fully-concrete `Params p₀`, over a
representative send-buffered state `bothBuffered = Pbf ⦀ Plf` (the two `Input`
cells' post-`input` continuations, competing for the wire):

- **P1 — prune-under-contention.** `pri-keeps-bf`: with both a BlockFetch and a
  LeiosFetch `sndmsg` offered, `Priᶜ bfOverLf` still offers BlockFetch's; and
  `pri-prunes-lf`: it does **not** offer LeiosFetch's (its dominator is present).
- **P2 — delayed-not-lost.** `pri-lf-reappears`: once BlockFetch's `sndmsg` fires
  and its cell moves on, LeiosFetch's `sndmsg` is offered again (its dominator
  has gone). `bf-fires` witnesses the connecting `─[ ev sBF ]─►` step.
- **P3 — no deadlock.** `pri-no-deadlock-contended`/`-drained` (something is
  always offered at the prioritised contention states) and `head-offers-input`
  (the fresh head of the *real* `Inputsₗ`/`fbInputsₗ` still offers `input`, since
  `bfOverLf` leaves incomparable channels untouched) — so priority pruning never
  empties the menu.
- **Cross-direction regression** (`TxSidePriCrossDir.agda`, on `p₁` with
  BlockFetch on `lo` and LeiosFetch on `hi`, state `crossBothBuffered`):
  `cross-keeps-bf` (BlockFetch's `sndmsg l₀ lo` still offered), `cross-prunes-lf`
  (LeiosFetch's `sndmsg l₀ hi` **not** offered), `cross-bf-fires` +
  `cross-lf-reappears` (after BlockFetch fires, LeiosFetch's `sndmsg l₀ hi` is
  offered again), `cross-no-deadlock-contended`/`-drained` (something is always
  offered).

## Scope & follow-ons

The proofs are deliberately scoped to the isolated one-link setting:

- `bothBuffered` is a hand-built **representative** of the contention state (it is
  the genuine `inputMenu` continuation), not proven reachable from
  `TxSideₗ-pri l₀`'s own transitions; the `p₀`-concreteness is what makes the
  priority decision reduce.
- `systemPri` is a construction, not a behavioural proof.
- **The order is link-wide, an artifact of the shared-arbiter abstraction.** The
  medium has one send arbiter per link, shared by both endpoints, so a node's
  BlockFetch send also delays the *other* node's LeiosFetch send on that link. A
  real full-duplex link gives each node its own egress queue, so there the rule
  would only relate a node's *own* sends. Per-sender priority does not need a new
  medium: the sender is known at the node layer — a node at direction `d` on link
  `l` runs the client peers of instances `(d, id)` and the server peers of
  `(opposite d, id)` (`Parametric/Node.bundleAtWith`, `NetworkPar.nodeBundle`), so
  a node's sends are exactly its own `input l _ _` events. It could be placed as
  `Priᶜ` over each node's bundle with `input l _ BlockFetch` dominating
  `input l _ LeiosFetch`. Caveat: priority does not distribute over parallel
  composition, so no-deadlock would have to be re-proved for the composed system
  (and it depends on whether a medium `Input` cell can still be busy when its peer
  offers `input`).

Documented follow-ons: hoist the generic `finBr-Output` helper from
`NetworkLinkPri.agda` into `CSP/Priority/Closure.agda`; a full
`DeadlockFree (TxSideₗ-pri l₀)` over the composed medium's reachable states;
behavioural properties over `systemPri`; and a general (non-concrete-`Params`)
restatement of P1/P2 (which would go through `MuxDelayed.priᶜ-mux-reappears`
plus a hand-built `ExactSupp`).

## Reading order

`BfOverLf` → `NetworkLinkPri` → `TxSidePriOneLink` / `TxSidePriCrossDir` (properties) →
`FourNodeDiamondPri` (whole-system construction). Prerequisites: the generic
`CSP/Priority/*` layer and the unprioritised `NetworkLink.agda` medium.
