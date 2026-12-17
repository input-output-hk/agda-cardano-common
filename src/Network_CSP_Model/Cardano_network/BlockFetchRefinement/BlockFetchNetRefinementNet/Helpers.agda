{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- The `succev` proof in `Ev` uses two visible-step helpers from this module.
-- `JN-gevA` inverts visible steps of `JN` for a generic label.
-- `ISstr-no-recv` rules out the impossible `jeBoth` branch.
------------------------------------------------------------------------

open import Cardano_network.Params using (Params)

module Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Helpers (p : Params) where

open import Level using (lift) renaming (zero to lzero)
import Data.Unit.Polymorphic as Poly
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_,_; _×_; Σ; Σ-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Data.Maybe using (Maybe; just; nothing)

open import Process_Trees

open import Cardano_network.mini-protocols.node2node.BlockFetch p

-- API tags + carried payload types, needed for the JN-gevA result and the
-- impossible-jeBoth refuter.
open import Cardano_network.Net p
  using ( ApiBFTag; ApiBFCar; recvBFBlock )

open import Semantics.LTS {E = BFNetEv} {I = ExtI BFNetEv} hiding (Diverges)
open import Semantics.DRBisim {E = BFNetEv} {I = ExtI BFNetEv} using (Diverges)
open import Semantics.Failures {E = BFNetEv} {I = ExtI BFNetEv}
  using (_⟹⟨_⟩_)

open NetOps using (_∖_; Par; iter; _⦀_; _∥⇘_⇙_; ∅ES; EventSet)

-- everything from part 1: JN / Inner / the peer-state terms / the decomposers
-- (JN-τ-cases, JN-gev, JN-gev-none), the net*-τ inversions, and the nd-* layer.
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinement p

-- bring the coinductive `Good` projections (gnd / gτ / gev) into scope for copatterns.
open Good

-- the hide / parallel single-step inversions, at the network alphabet (same as part 1).
open import CSP.Laws.Traces.TraceLawsHide BFNetEv-≟
  using (Hide-ev-elim; heV; he√)
open import CSP.Laws.Traces.TraceLawsParallelElim BFNetEv-≟
  using (Par-ev-elim; evSync; evL; evR; evBoth)

-- a generic-event JN visible router: a surviving visible step at ANY label `e`
-- is in fact a peer-solo apiBF (the copy's events ∈ ioBF are hidden; peers offer
-- no bfMsg; bfIn/bfOut are hidden).  Returns the `JNev` classification so each
-- apiBF-offering node can route on it.  (`JN-gev` of part 1 needs the apiBF label
-- up front; `Good.gev` only gives a generic `e`, so we invert the hide here.)
JN-gevA : ∀ {cl sv cp} {W″ : PTree BFNetEv (ExtI BFNetEv) Rr} {e : Event√ Rr}
        → (∀ {X} {ee : BFNetEv X} {a Q'} → cp ─[ ev (evl (record { A = X ; e = ee ; a = a })) ]─► Q' → ioBF .EventSet.mem (X , ee) a)
        → (∀ {a P'} → cl ─[ ev (evl (record { A = BFMsg ; e = bfMsg ; a = a })) ]─► P' → ⊥)
        → (∀ {a Q'} → sv ─[ ev (evl (record { A = BFMsg ; e = bfMsg ; a = a })) ]─► Q' → ⊥)
        → (∀ {a Q'} → cp ─[ ev (evl (record { A = BFMsg ; e = bfMsg ; a = a })) ]─► Q' → ⊥)
        → (∀ {r} → PTree.force (NetOps.Par ioBF mrg2 (Inner cl sv) cp) ≡ ret r → ⊥)
        → JN (Inner cl sv) cp ─[ ev e ]─► W″
        → Σ[ m ∈ ApiBFTag ] Σ[ a ∈ ApiBFCar m ] JNev cl sv cp a (apiBF m) W″
JN-gevA {cl} {sv} {cp} cpMem clNoM svNoM cpNoM noRet st
  with Hide-ev-elim ioBF (NetOps.Par ioBF mrg2 (Inner cl sv) cp) st
... | he√ eqf = ⊥-elim (noRet eqf)
... | heV {e = bfMsg} P' ¬m pev = ⊥-elim (JN-no-bfMsg clNoM svNoM cpNoM pev)
... | heV {e = bfIn}  P' ¬m pev = ⊥-elim (¬m Poly.tt)
... | heV {e = bfOut} P' ¬m pev = ⊥-elim (¬m Poly.tt)
... | heV {e = apiBF m} {a = a} P' ¬m pev with Par-ev-elim ioBF mrg2 (Inner cl sv) cp pev
...   | evSync mm cstp sstp = ⊥-elim mm
...   | evR ¬m2 cst = ⊥-elim (¬m (cpMem cst))
...   | evBoth ¬m2 ist cst = ⊥-elim (¬m (cpMem cst))
...   | evL ¬m2 ist with Par-ev-elim ∅ES mrg cl sv ist
...     | evL ¬m3 clst = m , a , jeClL clst
...     | evR ¬m3 svst = m , a , jeSvR svst
...     | evBoth ¬m3 clst svst = m , a , jeBoth clst svst

-- ISn stStreaming offers no recvBFBlock apiBF (used to refute the impossible
-- jeBoth branch where client and server would fire the same apiBF).
ISstr-no-recv : ∀ {a Q''} → ISn stStreaming ─[ ev (evl (record { A = ApiBFCar recvBFBlock ; e = apiBF recvBFBlock ; a = a })) ]─► Q'' → ⊥
ISstr-no-recv (sVis refl ())
