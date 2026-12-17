{-# OPTIONS --guardedness #-}

-- This module was mechanically derived once from the original 106-node `Good` graph and is now maintained by hand.

open import Cardano_network.Params using (Params)

module Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Tau (p : Params) where

open import Data.Empty using (⊥-elim)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

open import Process_Trees using (ExtI)
open import Cardano_network.mini-protocols.node2node.BlockFetch p using (BFNetEv)
open import Semantics.LTS {E = BFNetEv} {I = ExtI BFNetEv} using (_─[_]─►_; τ)
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinement p
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Cfg p using (RCfg; module RCfg)
open RCfg

-- A silent step from a reachable configuration yields another reachable configuration.
succτ : ∀ {W W′} → RCfg W → W ─[ τ ]─► W′ → RCfg W′
succτ (rcA) st = ⊥-elim (netA-noτ st)
succτ (rcB {r}) st with netB-τ st
... | refl = rcBh
succτ (rcB2 {r}) st with netB2-τ st
... | refl = rcB3a
succτ (rcB3 {r}) st with netB3-τ st
... | inj₁ eq = subst RCfg (sym eq) rcB3a
... | inj₂ eq = subst RCfg (sym eq) rcB5
succτ (rcB3a {r}) st with netB3a-τ st
... | refl = rcB4
succτ (rcB4 {r}) st = ⊥-elim (netB4-noτ st)
succτ (rcB5 {r}) st with netB5-τ st
... | refl = rcB4
succτ (rcBD0a) st with netBD0a-τ st
... | refl = rcN5
succτ (rcBD0e) st with netBD0e-τ st
... | refl = rcBD0h
succτ (rcBD0h) st with netBD0h-τ st
... | inj₁ eq = subst RCfg (sym eq) rcBD0a
... | inj₂ eq = subst RCfg (sym eq) rcN3
succτ (rcBD1a {b₀}) st = ⊥-elim (netBD1a-noτ st)
succτ (rcBD1d) st with netBD1d-τ st
... | refl = rcBD0a
succτ (rcBD1e {b₀}) st with netBD1e-τ st
... | refl = rcBD1h
succτ (rcBD1h {b₀}) st with netBD1h-τ st
... | refl = rcBD1a
succτ (rcBD2a {b₁}) st with netBD2a-τ st
... | refl = rcBD2b
succτ (rcBD2b {b₁}) st with netBD2b-τ st
... | refl = rcBD1e
succτ (rcBD2d {b₁}) st with netBD2d-τ st
... | refl = rcBD2a
succτ (rcBD2e {b₀} {b₁}) st = ⊥-elim (netBD2e-noτ st)
succτ (rcBX1) st with netBX1-τ st
... | inj₁ eq = subst RCfg (sym eq) rcBD0e
... | inj₂ eq = subst RCfg (sym eq) rcBX2
succτ (rcBX2) st with netBX2-τ st
... | inj₁ eq = subst RCfg (sym eq) rcBD0h
... | inj₂ eq = subst RCfg (sym eq) rcBD1d
succτ (rcBX3) st with netBX3-τ st
... | inj₁ eq = subst RCfg (sym eq) rcBX3a
... | inj₂ eq = subst RCfg (sym eq) rcBX1
succτ (rcBX3a) st with netBX3a-τ st
... | refl = rcBD0e
succτ (rcBh {r}) st with netBh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcB2
... | inj₂ eq = subst RCfg (sym eq) rcB3
succτ (rcFl) st with netFl-τ st
... | refl = rcJ
succτ (rcG3) st with netG3-τ st
... | inj₁ eq = subst RCfg (sym eq) rcG3a
... | inj₂ (inj₁ eq) = subst RCfg (sym eq) rcG5
... | inj₂ (inj₂ eq) = subst RCfg (sym eq) rcG6
succτ (rcG3a) st with netG3a-τ st
... | inj₁ eq = subst RCfg (sym eq) rcG7
... | inj₂ eq = subst RCfg (sym eq) rcFl
succτ (rcG5) st with netG5-τ st
... | inj₁ eq = subst RCfg (sym eq) rcG7
... | inj₂ eq = subst RCfg (sym eq) rcI
succτ (rcG6) st with netG6-τ st
... | inj₁ eq = subst RCfg (sym eq) rcFl
... | inj₂ eq = subst RCfg (sym eq) rcI
succτ (rcG7) st with netG7-τ st
... | refl = rcJ
succτ (rcI) st with netI-τ st
... | refl = rcJ
succτ (rcIBMr) st with netIBMr-τ st
... | refl = rcM
succτ (rcIBNr) st with netIBNr-τ st
... | refl = rcN
succτ (rcIBSirr {r}) st with netIBSirr-τ st
... | refl = rcB2
succτ (rcIBbdsb) st with netIBbdsb-τ st
... | refl = rcBX3
succτ (rcIBblksb {b}) st with netIBblksb-τ st
... | refl = rcWX3
succτ (rcJ) st = ⊥-elim (netJ-noτ st)
succτ (rcLbBDsb) st with netLbBDsb-τ st
... | refl = rcIBbdsb
succτ (rcLbBLKsb {b}) st with netLbBLKsb-τ st
... | refl = rcIBblksb
succτ (rcLbBh {r}) st with netLbBh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcIBSirr
... | inj₂ eq = subst RCfg (sym eq) rcBh
succτ (rcLbM2) st with netLbM2-τ st
... | refl = rcM2
succτ (rcLbMh) st with netLbMh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcMh
... | inj₂ eq = subst RCfg (sym eq) rcLbM2
succτ (rcLbMi) st with netLbMi-τ st
... | inj₁ eq = subst RCfg (sym eq) rcM
... | inj₂ eq = subst RCfg (sym eq) rcLbMh
succτ (rcLbMr) st with netLbMr-τ st
... | inj₁ eq = subst RCfg (sym eq) rcIBMr
... | inj₂ eq = subst RCfg (sym eq) rcLbMi
succτ (rcLbN2) st with netLbN2-τ st
... | refl = rcN2
succτ (rcLbNh) st with netLbNh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcNh
... | inj₂ eq = subst RCfg (sym eq) rcLbN2
succτ (rcLbNi) st with netLbNi-τ st
... | inj₁ eq = subst RCfg (sym eq) rcN
... | inj₂ eq = subst RCfg (sym eq) rcLbNh
succτ (rcLbNr) st with netLbNr-τ st
... | inj₁ eq = subst RCfg (sym eq) rcIBNr
... | inj₂ eq = subst RCfg (sym eq) rcLbNi
succτ (rcM) st with netM-τ st
... | refl = rcMh
succτ (rcM2) st with netM2-τ st
... | refl = rcM5
succτ (rcM3) st with netM3-τ st
... | inj₁ eq = subst RCfg (sym eq) rcM4
... | inj₂ (inj₁ eq) = subst RCfg (sym eq) rcM5
... | inj₂ (inj₂ eq) = subst RCfg (sym eq) rcM6
succτ (rcM4) st with netM4-τ st
... | inj₁ eq = subst RCfg (sym eq) rcM7
... | inj₂ eq = subst RCfg (sym eq) rcM8
succτ (rcM5) st with netM5-τ st
... | inj₁ eq = subst RCfg (sym eq) rcM7
... | inj₂ eq = subst RCfg (sym eq) rcM9
succτ (rcM6) st with netM6-τ st
... | inj₁ eq = subst RCfg (sym eq) rcM8
... | inj₂ eq = subst RCfg (sym eq) rcM9
succτ (rcM7) st with netM7-τ st
... | refl = rcV0
succτ (rcM8) st with netM8-τ st
... | refl = rcV0
succτ (rcM9) st with netM9-τ st
... | refl = rcV0
succτ (rcMh) st with netMh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcM2
... | inj₂ eq = subst RCfg (sym eq) rcM3
succτ (rcN) st with netN-τ st
... | refl = rcNh
succτ (rcN2) st with netN2-τ st
... | refl = rcN5
succτ (rcN3) st with netN3-τ st
... | inj₁ eq = subst RCfg (sym eq) rcN4
... | inj₂ (inj₁ eq) = subst RCfg (sym eq) rcN5
... | inj₂ (inj₂ eq) = subst RCfg (sym eq) rcN6
succτ (rcN4) st with netN4-τ st
... | inj₁ eq = subst RCfg (sym eq) rcN7
... | inj₂ eq = subst RCfg (sym eq) rcN8
succτ (rcN5) st with netN5-τ st
... | inj₁ eq = subst RCfg (sym eq) rcN7
... | inj₂ eq = subst RCfg (sym eq) rcN9
succτ (rcN6) st with netN6-τ st
... | inj₁ eq = subst RCfg (sym eq) rcN8
... | inj₂ eq = subst RCfg (sym eq) rcN9
succτ (rcN7) st with netN7-τ st
... | refl = rcA
succτ (rcN8) st with netN8-τ st
... | refl = rcA
succτ (rcN9) st with netN9-τ st
... | refl = rcA
succτ (rcNh) st with netNh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcN2
... | inj₂ eq = subst RCfg (sym eq) rcN3
succτ (rcReqR {r}) st with netReqR-τ st
... | refl = rcB
succτ (rcReqSi {r}) st with netReqSi-τ st
... | inj₁ eq = subst RCfg (sym eq) rcB
... | inj₂ eq = subst RCfg (sym eq) rcLbBh
succτ (rcReqSr {r}) st with netReqSr-τ st
... | inj₁ eq = subst RCfg (sym eq) rcReqR
... | inj₂ eq = subst RCfg (sym eq) rcReqSi
succτ (rcV0) st = ⊥-elim (netV0-noτ st)
succτ (rcVocc1 {b}) st = ⊥-elim (netVocc1-noτ st)
succτ (rcW {b}) st with netW-τ st
... | refl = rcWh
succτ (rcW2 {b}) st with netW2-τ st
... | refl = rcW4
succτ (rcW2a {b₀} {b₁}) st = ⊥-elim (netW2a-noτ st)
succτ (rcW2d {b₁}) st with netW2d-τ st
... | refl = rcW2
succτ (rcW2e {b₀} {b₁}) st with netW2e-τ st
... | refl = rcW2h
succτ (rcW2h {b₀} {b₁}) st with netW2h-τ st
... | refl = rcW2a
succτ (rcW3 {b}) st with netW3-τ st
... | inj₁ eq = subst RCfg (sym eq) rcW4
... | inj₂ eq = subst RCfg (sym eq) rcW5
succτ (rcW3a {b₁} {b₂}) st with netW3a-τ st
... | refl = rcW3b
succτ (rcW3b {b₁} {b₂}) st with netW3b-τ st
... | refl = rcW2e
succτ (rcW3d {b₁} {b₂}) st with netW3d-τ st
... | refl = rcW3a
succτ (rcW3e {b₀} {b₁} {b₂}) st = ⊥-elim (netW3e-noτ st)
succτ (rcW4 {b}) st with netW4-τ st
... | refl = rcVocc1
succτ (rcW5 {b}) st with netW5-τ st
... | refl = rcVocc1
succτ (rcWX1 {b₁}) st with netWX1-τ st
... | inj₁ eq = subst RCfg (sym eq) rcW
... | inj₂ eq = subst RCfg (sym eq) rcWX2
succτ (rcWX2 {b₁}) st with netWX2-τ st
... | inj₁ eq = subst RCfg (sym eq) rcWh
... | inj₂ eq = subst RCfg (sym eq) rcW2d
succτ (rcWX3 {b₂}) st with netWX3-τ st
... | inj₁ eq = subst RCfg (sym eq) rcWX3a
... | inj₂ eq = subst RCfg (sym eq) rcWX1
succτ (rcWX3a {b₂}) st with netWX3a-τ st
... | refl = rcW
succτ (rcWh {b}) st with netWh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcW2
... | inj₂ eq = subst RCfg (sym eq) rcW3
succτ (rcCd2) st with netCd2-τ st
... | refl = rcCd4
succτ (rcCd3) st with netCd3-τ st
... | inj₁ eq = subst RCfg (sym eq) rcCd4
... | inj₂ (inj₁ eq) = subst RCfg (sym eq) rcCd5
... | inj₂ (inj₂ eq) = subst RCfg (sym eq) rcCd6
succτ (rcCd4) st with netCd4-τ st
... | inj₁ eq = subst RCfg (sym eq) rcCd7
... | inj₂ eq = subst RCfg (sym eq) rcCd8
succτ (rcCd5) st with netCd5-τ st
... | inj₁ eq = subst RCfg (sym eq) rcCd7
... | inj₂ eq = subst RCfg (sym eq) rcCd9
succτ (rcCd6) st with netCd6-τ st
... | inj₁ eq = subst RCfg (sym eq) rcCd8
... | inj₂ eq = subst RCfg (sym eq) rcCd9
succτ (rcCd7) st with netCd7-τ st
... | refl = rcZ
succτ (rcCd8) st with netCd8-τ st
... | refl = rcZ
succτ (rcCd9) st with netCd9-τ st
... | refl = rcZ
succτ (rcCdR) st with netCdR-τ st
... | refl = rcCdone
succτ (rcCdSi) st with netCdSi-τ st
... | inj₁ eq = subst RCfg (sym eq) rcCdone
... | inj₂ eq = subst RCfg (sym eq) rcLdCdh
succτ (rcCdSr) st with netCdSr-τ st
... | inj₁ eq = subst RCfg (sym eq) rcCdR
... | inj₂ eq = subst RCfg (sym eq) rcCdSi
succτ (rcCdh) st with netCdh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcCd2
... | inj₂ eq = subst RCfg (sym eq) rcCd3
succτ (rcCdone) st with netCdone-τ st
... | refl = rcCdh
succτ (rcIDScd) st with netIDScd-τ st
... | refl = rcCd2
succτ (rcLdCdh) st with netLdCdh-τ st
... | inj₁ eq = subst RCfg (sym eq) rcIDScd
... | inj₂ eq = subst RCfg (sym eq) rcCdh
succτ (rcZ) st = ⊥-elim (netZ-noτ st)
