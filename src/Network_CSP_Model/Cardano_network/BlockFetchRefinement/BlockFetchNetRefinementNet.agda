{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- `net-noDiv` rules out divergence at every weakly reachable state of
-- `networkBF`. The statement uses `networkBF` directly because its
-- definition already hides `ioBF`.
--
-- Cfg gives the inductive family of 106 joint configurations and proves
-- each is divergence-free. Tau and Ev prove closure under silent and observable
-- steps, with visible-step inversions from Helpers. These functions handle
-- equality transport before the guarded call to `good-R`, so Agda checks
-- one corecursive definition in place of the former cycle of Good nodes.
------------------------------------------------------------------------

open import Cardano_network.Params using (Params)

module Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet (p : Params) where

open import Relation.Nullary using (¬_)

open import Process_Trees using (ExtI)

open import Cardano_network.mini-protocols.node2node.BlockFetch p using (BFNetEv; networkBF)

open import Semantics.DRBisim {E = BFNetEv} {I = ExtI BFNetEv} using (Diverges)
open import Semantics.Failures {E = BFNetEv} {I = ExtI BFNetEv}
  using (_⟹⟨_⟩_)

open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinement p
  using (Good; module Good; go-reach)
open Good using (gnd; gτ; gev)

open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Cfg p
  using (RCfg; rcA; ndR)
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Tau p using (succτ)
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Ev p using (succev)

-- Build the guarded invariant from local divergence freedom and step closure.
good-R : ∀ {W} → RCfg W → Good W
good-R c .gnd = ndR c
good-R c .gτ st = good-R (succτ c st)
good-R c .gev st = good-R (succev c st)

-- The initial network state is the configuration with all components idle.
gNetInit : Good networkBF
gNetInit = good-R rcA

-- Every weakly reachable state of networkBF is divergence-free.
net-noDiv : ∀ {s W} → networkBF ⟹⟨ s ⟩ W → ¬ Diverges W
net-noDiv = go-reach gNetInit
