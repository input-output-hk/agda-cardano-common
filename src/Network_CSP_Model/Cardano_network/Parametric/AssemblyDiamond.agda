{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Cardano network example — `Parametric.Assembly.Generic` AT THE
-- FOUR-NODE DIAMOND.
--
-- A usability check of the generic N-node `⊑FD` assembly lemma
-- (`Assembly.Generic.systemN-monoWith`) at the concrete four-node
-- diamond.  It lives in its own module, split out of
-- `Parametric.Assembly`, so that importers of `Assembly.Generic` (the
-- line/star instances, announcement safety, the Leios `*SystemL`
-- endpoints) do not load the concrete diamond — `FourNode.FourNodeDiamond`,
-- `FourNode.FourNodeDiamondBreakable` and `Parametric.DiamondInstance` —
-- into their import closure.
--
-- Sanity check: the lemma instantiated at the four-node diamond
--
-- This is a USABILITY check, not a new theorem — it exhibits exactly
-- what a caller has to supply.  Note that the conclusion is stated
-- about the HAND-WRITTEN `breakableSystem`, not about `systemOfCopy
-- (diamondLogic blkA)`: the two are definitionally equal by
-- `Parametric.DiamondInstance.diamond-faithful` (`= refl`), so the
-- generic lemma applies to the existing four-node development with no
-- transport at all.  The medium argument is therefore instantiated at
-- `CopySpecBreakableA`: `breakableSystem` is the composition over the
-- ABSTRACT copy medium, not over the concrete multiplexer that
-- `Parametric.Node.systemOf` defaults to.
------------------------------------------------------------------------

module Cardano_network.Parametric.AssemblyDiamond where

open import Data.Fin using (Fin)
open import Relation.Nullary using (¬_)

open import Process_Trees using (ExtI)
import Cardano_network.Net as N
import Cardano_network.Data as D
import CSP.Operators as O
open import Cardano_network.Parametric.Assembly using (module Generic)

open import Cardano_network.FourNode.FourNodeDiamond
  using (p; Block₃; apiES)
open import Cardano_network.FourNode.FourNodeDiamondBreakable
  using (breakableSystem)
open import Cardano_network.Parametric.DiamondInstance
  using (diamond; diamondLogic)
open N p using (Net_Api; Net_Api-≟)
open D p using (Payload)
open import Cardano_network.NetCommon p
  using (CopySpecBreakableA; ioES)
open O {E = Net_Api Payload} (Net_Api-≟ {Payload}) using (_∥⇘_⇙_; _∖_; ⦀Fin⁺)
open import Cardano_network.Parametric.Node p diamond apiES
  using (Proc; nodeUniform)
open import Semantics.FailuresDivergences
  {E = Net_Api Payload} {I = ExtI (Net_Api Payload)}
  using (_⊑FD_; divergences)

-- the diamond instantiation of `systemN-mono`: FOUR node obligations (one per
-- `Fin 4`), one medium obligation and one divergence-freedom obligation give the
-- whole four-node network refinement.  The generic lemma is applied verbatim; the
-- conclusion mentions `breakableSystem` only because the faithfulness gate is `refl`.
diamond-assembly : ∀ (blkA : Block₃) (mSpec : Proc) (nSpec : Fin 4 → Proc)
                 → mSpec ⊑FD CopySpecBreakableA
                 → (∀ n → nSpec n ⊑FD nodeUniform n (diamondLogic blkA n))
                 → (∀ {s} → ¬ divergences (breakableSystem blkA) s)
                 → ((mSpec ∥⇘ ioES ⇙ ⦀Fin⁺ 3 nSpec) ∖ ioES) ⊑FD breakableSystem blkA
diamond-assembly blkA mSpec nSpec hM hN hdf =
  Generic.systemN-monoWith p diamond apiES
    nodeUniform CopySpecBreakableA mSpec nSpec (diamondLogic blkA) hM hN hdf
