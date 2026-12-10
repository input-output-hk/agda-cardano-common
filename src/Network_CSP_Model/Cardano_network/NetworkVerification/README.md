# NetworkVerification — behavioural proofs about the medium

Failures-divergences correctness proofs for the Cardano network **multiplexer**
(`Network`) against its behavioural **copy specification** (`CopySpec`), plus the
deadlock-freedom and divergence-freedom that follow. Everything here is over the
current `Link × Dir` config-driven medium (see the parent `Network.agda`), at the
single-channel instance `p1` (`numLinks = 1`, `linkConfig _ = (lo , N2N_KeepAlive) ∷ []`).

All 10 modules below typecheck with **0 postulates** and no `NON_TERMINATING`.
The folder also carries the link-indexed `NetworkLink`/`CopySpec` equivalence
work, now COMPLETE: as of Milestone 2b the general per-link `perLink`
(`(l : Link) → linkConfig l ≢ [] → Unique (linkConfig l) → NetOneLink l ≈DR
linkCopy l`) is PROVED in the `PerLink/` subsystem (`Leaf` → `Fold` → `Exp`
`⦀⋆`-fold expansion) — the last axiom is GONE. `NetworkLinkEquiv.agda` declares
**0 postulates**; the four headline theorems (`netLink≈DR`/`≈FD`/`⊑FD`/
`spec⊑FD-Link`) hold for any per-link `≢ [] × Unique` config, and the
all-singleton results (`netLink≈DR-single` / `netLink≈FD-single`) are now
corollaries. The whole subsystem is axiom-free modulo only the FD layer's
certified König/classical inputs, as everywhere else.

**Configuration premise.** The general results here (`perLink` and the
`netLink≈*` family) assume every link's `linkConfig` is non-empty and
duplicate-free: a duplicated `(Dir, IDs)` entry gives `CopySpec` two independent
copy cells for one instance, losing its FIFO order. Uniqueness is now enforced
by the `Params` field `linkConfig-unique`, but these theorems still carry the
premise explicitly for now; non-emptiness is not enforced. `NetworkDeadlockFree`'s
`CopySpec` liveness needs no such premise. Full statement, other consumers
(`MediumEquivA`, `BreakableSystemEquiv`, `LinkCfgWf`) and discharges:
[the network medium](../README.md#the-network-medium).

## The master key

Everything rests on one theorem — a **divergence-respecting weak bisimulation**
between the multiplexer and the copy spec:

```agda
net≈DR : Network ≈DR CopySpec          -- (Data → …, generalised in the payload)
```

proved via the **expansion** technique (`Semantics.Expansion`: `Expand`/`_⪰_`/
`⪯→≈DR`), with the composite mux inverted **per side** (`TxSide` / `RxSide`
separately) so the whole 6-leaf term never has to be normalised at once. From
`net≈DR` the failures-divergences / trace refinements and the liveness properties
follow by generic transfer lemmas.

## Dependency structure

```
NetworkRefinement            (Data = ⊤ base: expansion proof, net≈DR/net≈FD)
      │
      ▼
NetworkRefinementGen         (generalise the base in the payload Data)
      │
      ▼
NetworkRefinementGenExp      (net≈DR : Data → Network ≈DR CopySpec, + net≈FD/⊑FD/⊑T)
      │
      ├────────────► NetworkRefinementGenSanity   (Data := ⊤ ⇒ original headline)
      │
      ├────────────► NetworkDeadlockFreeThm ◄──── NetworkDeadlockFree (liveness groundwork)
      │                     │
      │                     ▼
      │              NetworkADeadlockFreeThm       (lift to renamed NetworkA)
      │
      └────────────► NetworkDivergenceFreeThm
                            │
                            ▼
                     NetworkADivergenceFreeThm     (lift to renamed NetworkA)

NetworkSanity                (standalone: reduction / refl sanity of Network)
```

## Files

| File | Proves | Depends on (within this folder) |
|---|---|---|
| [`NetworkRefinement.agda`](NetworkRefinement.agda) | The base expansion proof at `Data = ⊤`: `net≈DR : Network ≈DR CopySpec`, and downstream `net≈FD`, `net⊑FD`/`spec⊑FD`, `net⊑T`/`spec⊑T`. Contains the per-side phase expansions (`expA`/`expB`/`expG`) and step inversions (`sim-Tx-*`/`sim-Rx-*`) that characterise every τ / visible step of each side. | — (the foundation) |
| [`NetworkRefinementGen.agda`](NetworkRefinementGen.agda) | Generalises the base proof in the forwarded payload `(Data : Set) ⦃ DecEq Data ⦄` (the explicit-decode discipline that keeps the writer offers reducing for abstract `Data`). | [`NetworkRefinement`](NetworkRefinement.agda) |
| [`NetworkRefinementGenExp.agda`](NetworkRefinementGenExp.agda) | The generic-`Data` headline results: `net≈DR : Data → Network ≈DR CopySpec`, `net≈FD`, `net⊑FD`/`spec⊑FD`, `net⊑T`/`spec⊑T`. | [`NetworkRefinementGen`](NetworkRefinementGen.agda) |
| [`NetworkRefinementGenSanity.agda`](NetworkRefinementGenSanity.agda) | Certifies the generalisation is conservative: instantiating at `Data := ⊤` recovers the original headline `Network ≈FD CopySpec` (`_ = net≈FD tt`). | [`NetworkRefinementGenExp`](NetworkRefinementGenExp.agda) |
| [`NetworkDeadlockFree.agda`](NetworkDeadlockFree.agda) | Deadlock-freedom groundwork: the per-`(l,d,id)` `Copy` buffer's progress/liveness invariants, and `network-deadlockFree-fromBisim : Network ≈DR CopySpec → DeadlockFree Network`. | — (uses the generic liveness layer) |
| [`NetworkDeadlockFreeThm.agda`](NetworkDeadlockFreeThm.agda) | `network-deadlockFree : DeadlockFree Network` — applies the groundwork to `net≈DR`. | [`NetworkDeadlockFree`](NetworkDeadlockFree.agda), [`NetworkRefinementGen`](NetworkRefinementGen.agda), [`NetworkRefinementGenExp`](NetworkRefinementGenExp.agda) |
| [`NetworkDivergenceFreeThm.agda`](NetworkDivergenceFreeThm.agda) | `DivergenceFree-CopySpec` (the copy spec cannot diverge) and `Network-divergenceFree : DivergenceFree Network` (transferred across `net≈DR` by `drbisim-divergenceFree`). | [`NetworkRefinementGen`](NetworkRefinementGen.agda), [`NetworkRefinementGenExp`](NetworkRefinementGenExp.agda) |
| [`NetworkADeadlockFreeThm.agda`](NetworkADeadlockFreeThm.agda) | `NetworkA-deadlockFree : DeadlockFree NetworkA` — deadlock-freedom lifted to the renamed (`Net ↪ Net_Api`) multiplexer via `rename-DeadlockFree`. | [`NetworkDeadlockFreeThm`](NetworkDeadlockFreeThm.agda), [`NetworkRefinementGen`](NetworkRefinementGen.agda) |
| [`NetworkADivergenceFreeThm.agda`](NetworkADivergenceFreeThm.agda) | `NetworkA-divergenceFree : DivergenceFree NetworkA` — divergence-freedom lifted to `NetworkA` via `rename-DivergenceFree`. | [`NetworkDivergenceFreeThm`](NetworkDivergenceFreeThm.agda), [`NetworkRefinementGen`](NetworkRefinementGen.agda) |
| [`NetworkSanity.agda`](NetworkSanity.agda) | Standalone reduction / `refl` sanity checks on `Network` at `p1`: e.g. `offers-input` (the medium offers `input l0 d0 N2N_KeepAlive`), `hidden-sndmsg`/`hidden-tx` (the internal wire channels are hidden). | — |

## Other modules

Outside the `Network ≈DR CopySpec` chain above:

| File | Content |
|---|---|
| [`NetworkLinkEquiv.agda`](NetworkLinkEquiv.agda) + [`PerLink/`](PerLink/) | The link-indexed `NetworkLink ≈DR CopySpec` equivalence described in the introduction. |
| [`NetworkLinkOffers.agda`](NetworkLinkOffers.agda) | Link alphabets `linkAlpha l` and `OffersOnly` confinement: `oo-NetOneLink`/`oo-linkCopy` (one link's network and copy bundle only offer link-`l` events), plus `linkAlpha-disj`; discharges the pairwise-`Disj` premises of `cong-⦀Fin` in `NetworkLinkEquiv`. |
| [`NetworkLinkSanity.agda`](NetworkLinkSanity.agda) | Instantiates the all-singleton `NetworkLink ≈FD CopySpec` headline at a two-link scenario (KeepAlive on link 0, BlockFetch on link 1, `Data = ⊤`). |
| [`MediumTauAcc.agda`](MediumTauAcc.agda) | τ-accessibility at every reachable state for the concrete media `NetworkLinkA` and `NetworkLinkBreakableA`, by a modulo-hidden-set calculus over the medium's sides (each leaf discharged by `MAccR-loop0`). |
| [`PeerTauAccSmoke.agda`](PeerTauAccSmoke.agda) | Smoke test (imported by nothing): `MAccR-iter` from `CSP.Laws.DivFree.Loop` discharged on one real `iter` peer, the KeepAlive server. |
| [`LivenessSpike.agda`](LivenessSpike.agda) | **Disposable** FourNode-liveness feasibility spike (imported by nothing; `--allow-unsolved-metas`): `Realisableᴿ` dischargeability, `BisimStable` for the liveness atoms, and the `⊨ᵂ ⇒ ⊨` bridge obligation. |

### `Liveness/` — node-level ≈DR groundwork for the FourNode diamond

Milestones M1–M4 of the FourNode liveness campaign (no README of its own).

**Status: stale from `PipePairAssembly` onwards.** These modules were written
against an eight-peer `NetworkPar.miniProtocols` (KA/CS/BF/TS). The bundle now
also carries the four LeiosNotify/LeiosFetch peers, but `pipeSpec`,
`specBundle` and `specBundleFlip` still list only the eight. As stated,
`goalBD`/`goalCD` and `b0flip` are false: the LN/LF server offers a visible
wire receive that the spec cannot match. So `PipePairAssembly` fails to
typecheck, and so does everything that imports it (`NodeDOffers`, `NodeAOffers`,
`PipePairAssemblyFlip`, `NodeD`, `NodeA`, `NodeBC`, `System`). The eight
per-peer bisims and the eight-peer sub-bundle bisim (`b0`'s fold) are
unaffected. The table below describes the intended content.

| Module(s) | Content |
|---|---|
| [`PipePair`](Liveness/PipePair.agda) | M1 contract surface: the node-side consume pipeline `pipe l d` (no medium, no hide), its τ-free `pipeSpec`, the spec tables and the generic `OffersOnly`/rename transport. |
| [`PipePairPeersKB`](Liveness/PipePairPeersKB.agda), [`PipePairPeersKB2`](Liveness/PipePairPeersKB2.agda), [`PipePairPeers2`](Liveness/PipePairPeers2.agda)–[`PipePairPeers6`](Liveness/PipePairPeers6.agda) | Per-peer `≈DR` bisims (KA/BF/CS/TS × client/server, `∀ l`) for the straight orientation (server `lo`, client `hi`), and the CS/TS impl-side `OffersOnly` (`PipePairPeers2`). |
| [`PipePairAssembly`](Liveness/PipePairAssembly.agda) | Glues the eight per-peer bisims and the driver into `pipe l hi ≈DR pipeSpec l hi` (`goalBD`/`goalCD`). |
| `PipePairFlip{KAs,KAc,BFs,BFc,CSs,CSc,TSs,TSc}` (e.g. [`PipePairFlipKAs`](Liveness/PipePairFlipKAs.agda)) | The same per-peer bisims in the flipped orientation (server `hi`, client `lo`). |
| [`PipePairFlipBFsFSim`](Liveness/PipePairFlipBFsFSim.agda) | Cost experiment: `bfServerSpec l hi ⊑FD BFserverA l hi` via the one-way `Semantics.FailureSim` route (one stability obligation instead of three backward ones). |
| [`PipePairAssemblyFlip`](Liveness/PipePairAssemblyFlip.agda) | `b0flip : miniProtocols l lo hi ≈DR specBundleFlip l`. |
| [`NodeDOffers`](Liveness/NodeDOffers.agda), [`NodeAOffers`](Liveness/NodeAOffers.agda) | Link-refined `OffersOnly` (`apiLinkAlpha l`) for the consume- and produce-side bundles and drivers. |
| [`NodeD`](Liveness/NodeD.agda), [`NodeA`](Liveness/NodeA.agda), [`NodeBC`](Liveness/NodeBC.agda) | M2/M3: `nodeD ≈DR nodeDSpec`, `nodeA b1 ≈DR nodeASpec`, `nodeB ≈DR nodeBSpec`, `nodeC ≈DR nodeCSpec`. |
| [`System`](Liveness/System.agda) | M4 target `abstractSystem` and the recorded reason the planned `breakableSystem ≈DR abstractSystem` congruence assembly is blocked (edge nodes share full-duplex link events, so `Sep ∅ES` fails). |

## Typechecking

From the `src/Network_CSP_Model/` directory (never the repo root):

```
cd <repo>/src/Network_CSP_Model
agda Cardano_network/NetworkVerification/NetworkADeadlockFreeThm.agda
agda Cardano_network/NetworkVerification/NetworkADivergenceFreeThm.agda
```

The two `NetworkA*Thm` modules sit at the top of the dependency DAG, so checking
them transitively checks the whole chain. Note `NetworkRefinement.agda` is large
(~4300 lines) and slow to typecheck (minutes).

## Notes

- The port from the earlier per-protocol `Conn` model preserved the expansion
  proof rather than rebuilding it. One genuine semantic change was needed: the
  config-driven drainers (`Transmitter`/`Receiver`/`SndAck`/`RcvAck`) accept their
  event at **any** `(l, d, id)` (the old model implicitly pinned non-configured
  instances via an empty `Conn = Fin 0`), so the `sim-Tx-ev` / `sim-Rx-ev` `ack` /
  `tx` disjuncts are stated in a **generalised** form (`ackLbl-at` / `txLbl-at` +
  the `*-class-gen` classifiers).
- `≈DR`/`≈FD`/`⊑FD`/`⊑T` and the transfer lemmas (`drbisim→≈FD`,
  `drbisim-divergenceFree`, `rename-DeadlockFree`, `rename-DivergenceFree`) live in
  the generic `Semantics.*` layer.
