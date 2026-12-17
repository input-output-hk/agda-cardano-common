{-# OPTIONS --guardedness #-}

-- This module was mechanically derived once from the original 106-node `Good` graph and is now maintained by hand.

open import Cardano_network.Params using (Params)

module Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Cfg (p : Params) where

open import Relation.Nullary using (¬_)

open import Process_Trees using (PTree; ExtI)
open import Cardano_network.mini-protocols.node2node.BlockFetch p
  using (BFNetEv; Rr; stIdle; stBusy; stStreaming; stDone
        ; mRequestRange; mClientDone; mStartBatch; mNoBlocks; mBlock; mBatchDone)
open import Semantics.DRBisim {E = BFNetEv} {I = ExtI BFNetEv} using (Diverges)
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinement p

-- Reachable joint configurations of the client, server, and copy medium.
data RCfg : PTree BFNetEv (ExtI BFNetEv) Rr → Set where
  rcA : RCfg (JN (Inner (ICn stIdle) (ISn stIdle)) Cidle)
  rcB : ∀ {r} → RCfg (JN (Inner (CB-req r) (ISn stIdle)) Cidle)
  rcB2 : ∀ {r} → RCfg (JN (Inner (ICn stBusy) (ISn stIdle)) (Chold (mRequestRange r)))
  rcB3 : ∀ {r} → RCfg (JN (Inner (CB-loop stBusy) (SB-req r)) Cret)
  rcB3a : ∀ {r} → RCfg (JN (Inner (ICn stBusy) (SB-req r)) Cret)
  rcB4 : ∀ {r} → RCfg (JN (Inner (ICn stBusy) (SB-req r)) Cidle)
  rcB5 : ∀ {r} → RCfg (JN (Inner (CB-loop stBusy) (SB-req r)) Cidle)
  rcBD0a : RCfg (JN (Inner (ICn stStreaming) (ISn stIdle)) (Chold mBatchDone))
  rcBD0e : RCfg (JN (Inner (ICn stStreaming) SB-bdone) Cidle)
  rcBD0h : RCfg (JN (Inner (ICn stStreaming) (SB-loop stIdle)) (Chold mBatchDone))
  rcBD1a : ∀ {b₀} → RCfg (JN (Inner (CB-blk b₀) (ISn stIdle)) (Chold mBatchDone))
  rcBD1d : RCfg (JN (Inner (CB-loop stStreaming) (ISn stIdle)) (Chold mBatchDone))
  rcBD1e : ∀ {b₀} → RCfg (JN (Inner (CB-blk b₀) SB-bdone) Cidle)
  rcBD1h : ∀ {b₀} → RCfg (JN (Inner (CB-blk b₀) (SB-loop stIdle)) (Chold mBatchDone))
  rcBD2a : ∀ {b₁} → RCfg (JN (Inner (ICn stStreaming) SB-bdone) (Chold (mBlock b₁)))
  rcBD2b : ∀ {b₁} → RCfg (JN (Inner (CB-blk b₁) SB-bdone) Cret)
  rcBD2d : ∀ {b₁} → RCfg (JN (Inner (CB-loop stStreaming) SB-bdone) (Chold (mBlock b₁)))
  rcBD2e : ∀ {b₀ b₁} → RCfg (JN (Inner (CB-blk b₀) SB-bdone) (Chold (mBlock b₁)))
  rcBX1 : RCfg (JN (Inner (CB-loop stStreaming) SB-bdone) Cidle)
  rcBX2 : RCfg (JN (Inner (CB-loop stStreaming) (SB-loop stIdle)) (Chold mBatchDone))
  rcBX3 : RCfg (JN (Inner (CB-loop stStreaming) SB-bdone) Cret)
  rcBX3a : RCfg (JN (Inner (ICn stStreaming) SB-bdone) Cret)
  rcBh : ∀ {r} → RCfg (JN (Inner (CB-loop stBusy) (ISn stIdle)) (Chold (mRequestRange r)))
  rcFl : RCfg (JN (Inner (ICn stBusy) (SB-loop stBusy)) Cidle)
  rcG3 : RCfg (JN (Inner (CB-loop stBusy) (SB-loop stBusy)) Cret)
  rcG3a : RCfg (JN (Inner (ICn stBusy) (SB-loop stBusy)) Cret)
  rcG5 : RCfg (JN (Inner (CB-loop stBusy) (ISn stBusy)) Cret)
  rcG6 : RCfg (JN (Inner (CB-loop stBusy) (SB-loop stBusy)) Cidle)
  rcG7 : RCfg (JN (Inner (ICn stBusy) (ISn stBusy)) Cret)
  rcI : RCfg (JN (Inner (CB-loop stBusy) (ISn stBusy)) Cidle)
  rcIBMr : RCfg (JN (Inner (ICn stBusy) SB-sbatch) Cret)
  rcIBNr : RCfg (JN (Inner (ICn stBusy) SB-noblk) Cret)
  rcIBSirr : ∀ {r} → RCfg (JN (Inner (ICn stBusy) (SB-loop stIdle)) (Chold (mRequestRange r)))
  rcIBbdsb : RCfg (JN (Inner (ICn stBusy) SB-bdone) (Chold mStartBatch))
  rcIBblksb : ∀ {b} → RCfg (JN (Inner (ICn stBusy) (SB-blk b)) (Chold mStartBatch))
  rcJ : RCfg (JN (Inner (ICn stBusy) (ISn stBusy)) Cidle)
  rcLbBDsb : RCfg (JN (Inner (CB-loop stBusy) SB-bdone) (Chold mStartBatch))
  rcLbBLKsb : ∀ {b} → RCfg (JN (Inner (CB-loop stBusy) (SB-blk b)) (Chold mStartBatch))
  rcLbBh : ∀ {r} → RCfg (JN (Inner (CB-loop stBusy) (SB-loop stIdle)) (Chold (mRequestRange r)))
  rcLbM2 : RCfg (JN (Inner (CB-loop stBusy) (ISn stStreaming)) (Chold mStartBatch))
  rcLbMh : RCfg (JN (Inner (CB-loop stBusy) (SB-loop stStreaming)) (Chold mStartBatch))
  rcLbMi : RCfg (JN (Inner (CB-loop stBusy) SB-sbatch) Cidle)
  rcLbMr : RCfg (JN (Inner (CB-loop stBusy) SB-sbatch) Cret)
  rcLbN2 : RCfg (JN (Inner (CB-loop stBusy) (ISn stIdle)) (Chold mNoBlocks))
  rcLbNh : RCfg (JN (Inner (CB-loop stBusy) (SB-loop stIdle)) (Chold mNoBlocks))
  rcLbNi : RCfg (JN (Inner (CB-loop stBusy) SB-noblk) Cidle)
  rcLbNr : RCfg (JN (Inner (CB-loop stBusy) SB-noblk) Cret)
  rcM : RCfg (JN (Inner (ICn stBusy) SB-sbatch) Cidle)
  rcM2 : RCfg (JN (Inner (ICn stBusy) (ISn stStreaming)) (Chold mStartBatch))
  rcM3 : RCfg (JN (Inner (CB-loop stStreaming) (SB-loop stStreaming)) Cret)
  rcM4 : RCfg (JN (Inner (ICn stStreaming) (SB-loop stStreaming)) Cret)
  rcM5 : RCfg (JN (Inner (CB-loop stStreaming) (ISn stStreaming)) Cret)
  rcM6 : RCfg (JN (Inner (CB-loop stStreaming) (SB-loop stStreaming)) Cidle)
  rcM7 : RCfg (JN (Inner (ICn stStreaming) (ISn stStreaming)) Cret)
  rcM8 : RCfg (JN (Inner (ICn stStreaming) (SB-loop stStreaming)) Cidle)
  rcM9 : RCfg (JN (Inner (CB-loop stStreaming) (ISn stStreaming)) Cidle)
  rcMh : RCfg (JN (Inner (ICn stBusy) (SB-loop stStreaming)) (Chold mStartBatch))
  rcN : RCfg (JN (Inner (ICn stBusy) SB-noblk) Cidle)
  rcN2 : RCfg (JN (Inner (ICn stBusy) (ISn stIdle)) (Chold mNoBlocks))
  rcN3 : RCfg (JN (Inner (CB-loop stIdle) (SB-loop stIdle)) Cret)
  rcN4 : RCfg (JN (Inner (ICn stIdle) (SB-loop stIdle)) Cret)
  rcN5 : RCfg (JN (Inner (CB-loop stIdle) (ISn stIdle)) Cret)
  rcN6 : RCfg (JN (Inner (CB-loop stIdle) (SB-loop stIdle)) Cidle)
  rcN7 : RCfg (JN (Inner (ICn stIdle) (ISn stIdle)) Cret)
  rcN8 : RCfg (JN (Inner (ICn stIdle) (SB-loop stIdle)) Cidle)
  rcN9 : RCfg (JN (Inner (CB-loop stIdle) (ISn stIdle)) Cidle)
  rcNh : RCfg (JN (Inner (ICn stBusy) (SB-loop stIdle)) (Chold mNoBlocks))
  rcReqR : ∀ {r} → RCfg (JN (Inner (CB-req r) (ISn stIdle)) Cret)
  rcReqSi : ∀ {r} → RCfg (JN (Inner (CB-req r) (SB-loop stIdle)) Cidle)
  rcReqSr : ∀ {r} → RCfg (JN (Inner (CB-req r) (SB-loop stIdle)) Cret)
  rcV0 : RCfg (JN (Inner (ICn stStreaming) (ISn stStreaming)) Cidle)
  rcVocc1 : ∀ {b} → RCfg (JN (Inner (CB-blk b) (ISn stStreaming)) Cidle)
  rcW : ∀ {b} → RCfg (JN (Inner (ICn stStreaming) (SB-blk b)) Cidle)
  rcW2 : ∀ {b} → RCfg (JN (Inner (ICn stStreaming) (ISn stStreaming)) (Chold (mBlock b)))
  rcW2a : ∀ {b₀ b₁} → RCfg (JN (Inner (CB-blk b₀) (ISn stStreaming)) (Chold (mBlock b₁)))
  rcW2d : ∀ {b₁} → RCfg (JN (Inner (CB-loop stStreaming) (ISn stStreaming)) (Chold (mBlock b₁)))
  rcW2e : ∀ {b₀ b₁} → RCfg (JN (Inner (CB-blk b₀) (SB-blk b₁)) Cidle)
  rcW2h : ∀ {b₀ b₁} → RCfg (JN (Inner (CB-blk b₀) (SB-loop stStreaming)) (Chold (mBlock b₁)))
  rcW3 : ∀ {b} → RCfg (JN (Inner (CB-blk b) (SB-loop stStreaming)) Cret)
  rcW3a : ∀ {b₁ b₂} → RCfg (JN (Inner (ICn stStreaming) (SB-blk b₂)) (Chold (mBlock b₁)))
  rcW3b : ∀ {b₁ b₂} → RCfg (JN (Inner (CB-blk b₁) (SB-blk b₂)) Cret)
  rcW3d : ∀ {b₁ b₂} → RCfg (JN (Inner (CB-loop stStreaming) (SB-blk b₂)) (Chold (mBlock b₁)))
  rcW3e : ∀ {b₀ b₁ b₂} → RCfg (JN (Inner (CB-blk b₀) (SB-blk b₂)) (Chold (mBlock b₁)))
  rcW4 : ∀ {b} → RCfg (JN (Inner (CB-blk b) (ISn stStreaming)) Cret)
  rcW5 : ∀ {b} → RCfg (JN (Inner (CB-blk b) (SB-loop stStreaming)) Cidle)
  rcWX1 : ∀ {b₁} → RCfg (JN (Inner (CB-loop stStreaming) (SB-blk b₁)) Cidle)
  rcWX2 : ∀ {b₁} → RCfg (JN (Inner (CB-loop stStreaming) (SB-loop stStreaming)) (Chold (mBlock b₁)))
  rcWX3 : ∀ {b₂} → RCfg (JN (Inner (CB-loop stStreaming) (SB-blk b₂)) Cret)
  rcWX3a : ∀ {b₂} → RCfg (JN (Inner (ICn stStreaming) (SB-blk b₂)) Cret)
  rcWh : ∀ {b} → RCfg (JN (Inner (ICn stStreaming) (SB-loop stStreaming)) (Chold (mBlock b)))
  rcCd2 : RCfg (JN (Inner (ICn stDone) (ISn stIdle)) (Chold mClientDone))
  rcCd3 : RCfg (JN (Inner (CB-loop stDone) (SB-loop stDone)) Cret)
  rcCd4 : RCfg (JN (Inner (ICn stDone) (SB-loop stDone)) Cret)
  rcCd5 : RCfg (JN (Inner (CB-loop stDone) (ISn stDone)) Cret)
  rcCd6 : RCfg (JN (Inner (CB-loop stDone) (SB-loop stDone)) Cidle)
  rcCd7 : RCfg (JN (Inner (ICn stDone) (ISn stDone)) Cret)
  rcCd8 : RCfg (JN (Inner (ICn stDone) (SB-loop stDone)) Cidle)
  rcCd9 : RCfg (JN (Inner (CB-loop stDone) (ISn stDone)) Cidle)
  rcCdR : RCfg (JN (Inner CB-cdone (ISn stIdle)) Cret)
  rcCdSi : RCfg (JN (Inner CB-cdone (SB-loop stIdle)) Cidle)
  rcCdSr : RCfg (JN (Inner CB-cdone (SB-loop stIdle)) Cret)
  rcCdh : RCfg (JN (Inner (CB-loop stDone) (ISn stIdle)) (Chold mClientDone))
  rcCdone : RCfg (JN (Inner CB-cdone (ISn stIdle)) Cidle)
  rcIDScd : RCfg (JN (Inner (ICn stDone) (SB-loop stIdle)) (Chold mClientDone))
  rcLdCdh : RCfg (JN (Inner (CB-loop stDone) (SB-loop stIdle)) (Chold mClientDone))
  rcZ : RCfg (JN (Inner (ICn stDone) (ISn stDone)) Cidle)

-- Each reachable configuration is nondivergent by its nd-* lemma.
ndR : ∀ {W} → RCfg W → ¬ Diverges W
ndR (rcA) = nd-A
ndR (rcB {r}) = nd-B {r}
ndR (rcB2 {r}) = nd-B2 {r}
ndR (rcB3 {r}) = nd-B3 {r}
ndR (rcB3a {r}) = nd-B3a {r}
ndR (rcB4 {r}) = nd-B4 {r}
ndR (rcB5 {r}) = nd-B5 {r}
ndR (rcBD0a) = nd-BD0a
ndR (rcBD0e) = nd-BD0e
ndR (rcBD0h) = nd-BD0h
ndR (rcBD1a {b₀}) = nd-BD1a {b₀}
ndR (rcBD1d) = nd-BD1d
ndR (rcBD1e {b₀}) = nd-BD1e {b₀}
ndR (rcBD1h {b₀}) = nd-BD1h {b₀}
ndR (rcBD2a {b₁}) = nd-BD2a {b₁}
ndR (rcBD2b {b₁}) = nd-BD2b {b₁}
ndR (rcBD2d {b₁}) = nd-BD2d {b₁}
ndR (rcBD2e {b₀} {b₁}) = nd-BD2e {b₀} {b₁}
ndR (rcBX1) = nd-BX1
ndR (rcBX2) = nd-BX2
ndR (rcBX3) = nd-BX3
ndR (rcBX3a) = nd-BX3a
ndR (rcBh {r}) = nd-Bh {r}
ndR (rcFl) = nd-Fl
ndR (rcG3) = nd-G3
ndR (rcG3a) = nd-G3a
ndR (rcG5) = nd-G5
ndR (rcG6) = nd-G6
ndR (rcG7) = nd-G7
ndR (rcI) = nd-I
ndR (rcIBMr) = nd-IBMr
ndR (rcIBNr) = nd-IBNr
ndR (rcIBSirr {r}) = nd-IBSirr {r}
ndR (rcIBbdsb) = nd-IBbdsb
ndR (rcIBblksb {b}) = nd-IBblksb {b}
ndR (rcJ) = nd-J
ndR (rcLbBDsb) = nd-LbBDsb
ndR (rcLbBLKsb {b}) = nd-LbBLKsb {b}
ndR (rcLbBh {r}) = nd-LbBh {r}
ndR (rcLbM2) = nd-LbM2
ndR (rcLbMh) = nd-LbMh
ndR (rcLbMi) = nd-LbMi
ndR (rcLbMr) = nd-LbMr
ndR (rcLbN2) = nd-LbN2
ndR (rcLbNh) = nd-LbNh
ndR (rcLbNi) = nd-LbNi
ndR (rcLbNr) = nd-LbNr
ndR (rcM) = nd-M
ndR (rcM2) = nd-M2
ndR (rcM3) = nd-M3
ndR (rcM4) = nd-M4
ndR (rcM5) = nd-M5
ndR (rcM6) = nd-M6
ndR (rcM7) = nd-M7
ndR (rcM8) = nd-M8
ndR (rcM9) = nd-M9
ndR (rcMh) = nd-Mh
ndR (rcN) = nd-N
ndR (rcN2) = nd-N2
ndR (rcN3) = nd-N3
ndR (rcN4) = nd-N4
ndR (rcN5) = nd-N5
ndR (rcN6) = nd-N6
ndR (rcN7) = nd-N7
ndR (rcN8) = nd-N8
ndR (rcN9) = nd-N9
ndR (rcNh) = nd-Nh
ndR (rcReqR {r}) = nd-ReqR {r}
ndR (rcReqSi {r}) = nd-ReqSi {r}
ndR (rcReqSr {r}) = nd-ReqSr {r}
ndR (rcV0) = nd-V0
ndR (rcVocc1 {b}) = nd-Vocc1 {b}
ndR (rcW {b}) = nd-W {b}
ndR (rcW2 {b}) = nd-W2 {b}
ndR (rcW2a {b₀} {b₁}) = nd-W2a {b₀} {b₁}
ndR (rcW2d {b₁}) = nd-W2d {b₁}
ndR (rcW2e {b₀} {b₁}) = nd-W2e {b₀} {b₁}
ndR (rcW2h {b₀} {b₁}) = nd-W2h {b₀} {b₁}
ndR (rcW3 {b}) = nd-W3 {b}
ndR (rcW3a {b₁} {b₂}) = nd-W3a {b₁} {b₂}
ndR (rcW3b {b₁} {b₂}) = nd-W3b {b₁} {b₂}
ndR (rcW3d {b₁} {b₂}) = nd-W3d {b₁} {b₂}
ndR (rcW3e {b₀} {b₁} {b₂}) = nd-W3e {b₀} {b₁} {b₂}
ndR (rcW4 {b}) = nd-W4 {b}
ndR (rcW5 {b}) = nd-W5 {b}
ndR (rcWX1 {b₁}) = nd-WX1 {b₁}
ndR (rcWX2 {b₁}) = nd-WX2 {b₁}
ndR (rcWX3 {b₂}) = nd-WX3 {b₂}
ndR (rcWX3a {b₂}) = nd-WX3a {b₂}
ndR (rcWh {b}) = nd-Wh {b}
ndR (rcCd2) = nd-Cd2
ndR (rcCd3) = nd-Cd3
ndR (rcCd4) = nd-Cd4
ndR (rcCd5) = nd-Cd5
ndR (rcCd6) = nd-Cd6
ndR (rcCd7) = nd-Cd7
ndR (rcCd8) = nd-Cd8
ndR (rcCd9) = nd-Cd9
ndR (rcCdR) = nd-CdR
ndR (rcCdSi) = nd-CdSi
ndR (rcCdSr) = nd-CdSr
ndR (rcCdh) = nd-Cdh
ndR (rcCdone) = nd-Cdone
ndR (rcIDScd) = nd-IDScd
ndR (rcLdCdh) = nd-LdCdh
ndR (rcZ) = nd-Z
