{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Praos Phase-2 R3 — the WALK ASSEMBLY (`Praos.AbstractLive`).
--
-- Feeds `Walk.abstractLive` its ONE remaining slot, the positive walk
-- `walkPos`, to obtain the R3 target
--
--   abstractLive : ∀ b → abstractSystem ⊨ᵂ respondsAtoD b.
--
-- SESSION-34: the LAST scaffold premise `wprog` is DISCHARGED — `walkPos`
-- is now `WalkEngineB.walkPosB`, whose per-side descent runs
-- `WalkDeliverB.deliverB` (terminal frames refuted by the UNBROKEN-LINK
-- break offer carried in `Unb`, not by an enabledness premise) from
-- `WalkUnbLocate.locateU` (`PipeLocate.locate` + the confined-group `Unb`
-- fold, glued by the decode transport).  NO premise module remains.
-- In SESSION-33, `PipeLocate.locate` discharged `WalkLocate`'s `pcone` premise.
-- This assembly uses `Classical.dne` through `Walk.getProd` and `Walk.conf⊎`.
-- The final LTL proof also uses `Classical.dne` through `TProg.em`.
--
-- 0 hole/meta.
------------------------------------------------------------------------

open import Level using ( 0ℓ )
open import Data.Unit.Polymorphic using ( ⊤ )
open import Data.Nat using ( ℕ )
open import Data.Sum using ( _⊎_ )

open import Process_Trees using ( PTree; ExtI )

open import Cardano_network.FourNode.FourNodeDiamond using ( Block₃ )
module Cardano_network.FourNode.Liveness.LTL.Walk.AbstractLive (blkA : Block₃) where

open import Cardano_network.FourNode.FourNodeDiamond using ( p; Block₃ )
open import Cardano_network.Net p using ( Net_Api )
open import Cardano_network.Data p using ( Payload )

open import Cardano_network.FourNode.Liveness.R2_Bisim.AbstractSystem blkA
  using ( abstractSystem )

open import Semantics.LTL.Traces_Based
  {E = Net_Api Payload} {I = ExtI (Net_Api Payload)}
  using ( atom; ¬_; F_ )
open import Semantics.LTL.WTrace
  {E = Net_Api Payload} {I = ExtI (Net_Api Payload)}
  using ( WTrace; ⟦_⟧ᵂ; drop; _⊨ᵂ_ )

open import Cardano_network.FourNode.Liveness.LTL.Spec
  using ( producedA; arrivedD; brkG1; brkG2; respondsAtoD )

import Cardano_network.FourNode.Liveness.LTL.Walk.Walk blkA as W
open W using ( G⁺ᵂ )
-- SESSION-34: `wprog` is DISCHARGED — the walk comes premise-free from the
-- side-fixed engine (`WalkEngineB`), which packages `WalkDeliverB.deliverB`
-- and `WalkUnbLocate.locateU`.
open import Cardano_network.FourNode.Liveness.LTL.Walk.WalkEngineB blkA
  using ( walkPosB )

------------------------------------------------------------------------
-- The positive walk — UNCONDITIONAL (no scaffold premise).
------------------------------------------------------------------------

-- the premise-free positive walk (the `Walk.walkPos` slot, filled)
walkPos : (b : Block₃) (tr : WTrace (⊤ {0ℓ}) abstractSystem)
        → (G⁺ᵂ (¬ atom brkG1) tr ⊎ G⁺ᵂ (¬ atom brkG2) tr)
        → ∀ n → ⟦ atom (producedA b) ⟧ᵂ (drop n tr)
        → ⟦ F_ (atom (arrivedD b)) ⟧ᵂ (drop n tr)
walkPos = walkPosB

------------------------------------------------------------------------
-- R3 TARGET: the abstract system classically satisfies `respondsAtoD`.
------------------------------------------------------------------------

-- the R3 headline, now premise-free
abstractLive : (b : Block₃) → abstractSystem ⊨ᵂ respondsAtoD b
abstractLive = W.abstractLive walkPos
