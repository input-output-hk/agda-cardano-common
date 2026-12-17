{-# OPTIONS --guardedness #-}

-- This module was mechanically derived once from the original 106-node `Good` graph and is now maintained by hand.

open import Cardano_network.Params using (Params)

module Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Ev (p : Params) where

open import Data.Empty using (⊥-elim)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

open import Process_Trees using (ExtI)
open import Cardano_network.mini-protocols.node2node.BlockFetch p using (BFNetEv; Rr; stIdle; stBusy; stStreaming)
open import Semantics.LTS {E = BFNetEv} {I = ExtI BFNetEv} using (Event√; _─[_]─►_; ev)
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinement p
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Cfg p using (RCfg; module RCfg)
open RCfg
open import Cardano_network.BlockFetchRefinement.BlockFetchNetRefinementNet.Helpers p using (JN-gevA; ISstr-no-recv)

-- An observable step from a reachable configuration yields another reachable configuration.
succev : ∀ {W W′} {e : Event√ Rr} → RCfg W → W ─[ ev e ]─► W′ → RCfg W′
succev (rcA) st with JN-gevA Cidle-mem (ICn-no-bfMsg {stIdle}) (ISn-no-bfMsg {stIdle}) Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with ICidle-api clst
...     | inj₁ (r , refl , refl) = rcB
...     | inj₂ (refl , refl) = rcCdone
succev (rcA) st | _ , _ , jeSvR svst = ⊥-elim (ISidle-no-api svst)
succev (rcA) st | _ , _ , jeBoth clst svst = ⊥-elim (ISidle-no-api svst)
succev (rcB {r}) st = ⊥-elim (JN-gev-none CBreq-no-api ISidle-no-api CBreq-no-bfMsg (ISn-no-bfMsg {stIdle}) Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcB2 {r}) st = ⊥-elim (JN-gev-none ICbusy-no-api ISidle-no-api (ICn-no-bfMsg {stBusy}) (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcB3 {r}) st with JN-gevA Cret-mem CBloop-no-bfMsg SBreq-no-bfMsg Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (CBloop-no-ev clst)
succev (rcB3 {r}) st | _ , _ , jeSvR svst with SBreq-api svst
...     | (refl , refl) = rcG3
succev (rcB3 {r}) st | _ , _ , jeBoth clst svst = ⊥-elim (CBloop-no-ev clst)
succev (rcB3a {r}) st with JN-gevA Cret-mem (ICn-no-bfMsg {stBusy}) SBreq-no-bfMsg Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (ICbusy-no-api clst)
succev (rcB3a {r}) st | _ , _ , jeSvR svst with SBreq-api svst
...     | (refl , refl) = rcG3a
succev (rcB3a {r}) st | _ , _ , jeBoth clst svst = ⊥-elim (ICbusy-no-api clst)
succev (rcB4 {r}) st with JN-gevA Cidle-mem (ICn-no-bfMsg {stBusy}) SBreq-no-bfMsg Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (ICbusy-no-api clst)
succev (rcB4 {r}) st | _ , _ , jeSvR svst with SBreq-api svst
...     | (refl , refl) = rcFl
succev (rcB4 {r}) st | _ , _ , jeBoth clst svst = ⊥-elim (ICbusy-no-api clst)
succev (rcB5 {r}) st with JN-gevA Cidle-mem CBloop-no-bfMsg SBreq-no-bfMsg Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (CBloop-no-ev clst)
succev (rcB5 {r}) st | _ , _ , jeSvR svst with SBreq-api svst
...     | (refl , refl) = rcG6
succev (rcB5 {r}) st | _ , _ , jeBoth clst svst = ⊥-elim (CBloop-no-ev clst)
succev (rcBD0a) st = ⊥-elim (JN-gev-none ICstr-no-api ISidle-no-api (ICn-no-bfMsg {stStreaming}) (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcBD0e) st = ⊥-elim (JN-gev-none ICstr-no-api SBbdone-no-api (ICn-no-bfMsg {stStreaming}) SBbdone-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcBD0h) st = ⊥-elim (JN-gev-none ICstr-no-api SBloop-no-ev (ICn-no-bfMsg {stStreaming}) SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcBD1a {b₀}) st with JN-gevA Chold-mem CBblk-no-bfMsg (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcBD1d
succev (rcBD1a {b₀}) st | _ , _ , jeSvR svst = ⊥-elim (ISidle-no-api svst)
succev (rcBD1a {b₀}) st | _ , _ , jeBoth clst svst = ⊥-elim (ISidle-no-api svst)
succev (rcBD1d) st = ⊥-elim (JN-gev-none CBloop-no-ev ISidle-no-api CBloop-no-bfMsg (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcBD1e {b₀}) st with JN-gevA Cidle-mem CBblk-no-bfMsg SBbdone-no-bfMsg Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcBX1
succev (rcBD1e {b₀}) st | _ , _ , jeSvR svst = ⊥-elim (SBbdone-no-api svst)
succev (rcBD1e {b₀}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBbdone-no-api svst)
succev (rcBD1h {b₀}) st with JN-gevA Chold-mem CBblk-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcBX2
succev (rcBD1h {b₀}) st | _ , _ , jeSvR svst = ⊥-elim (SBloop-no-ev svst)
succev (rcBD1h {b₀}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBloop-no-ev svst)
succev (rcBD2a {b₁}) st = ⊥-elim (JN-gev-none ICstr-no-api SBbdone-no-api (ICn-no-bfMsg {stStreaming}) SBbdone-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcBD2b {b₁}) st with JN-gevA Cret-mem CBblk-no-bfMsg SBbdone-no-bfMsg Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcBX3
succev (rcBD2b {b₁}) st | _ , _ , jeSvR svst = ⊥-elim (SBbdone-no-api svst)
succev (rcBD2b {b₁}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBbdone-no-api svst)
succev (rcBD2d {b₁}) st = ⊥-elim (JN-gev-none CBloop-no-ev SBbdone-no-api CBloop-no-bfMsg SBbdone-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcBD2e {b₀} {b₁}) st with JN-gevA Chold-mem CBblk-no-bfMsg SBbdone-no-bfMsg Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcBD2d
succev (rcBD2e {b₀} {b₁}) st | _ , _ , jeSvR svst = ⊥-elim (SBbdone-no-api svst)
succev (rcBD2e {b₀} {b₁}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBbdone-no-api svst)
succev (rcBX1) st = ⊥-elim (JN-gev-none CBloop-no-ev SBbdone-no-api CBloop-no-bfMsg SBbdone-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcBX2) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcBX3) st = ⊥-elim (JN-gev-none CBloop-no-ev SBbdone-no-api CBloop-no-bfMsg SBbdone-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcBX3a) st = ⊥-elim (JN-gev-none ICstr-no-api SBbdone-no-api (ICn-no-bfMsg {stStreaming}) SBbdone-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcBh {r}) st = ⊥-elim (JN-gev-none CBloop-no-ev ISidle-no-api CBloop-no-bfMsg (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcFl) st = ⊥-elim (JN-gev-none ICbusy-no-api SBloop-no-ev (ICn-no-bfMsg {stBusy}) SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcG3) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcG3a) st = ⊥-elim (JN-gev-none ICbusy-no-api SBloop-no-ev (ICn-no-bfMsg {stBusy}) SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcG5) st with JN-gevA Cret-mem CBloop-no-bfMsg (ISn-no-bfMsg {stBusy}) Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (CBloop-no-ev clst)
succev (rcG5) st | _ , _ , jeSvR svst with ISbusy-api svst
...     | inj₁ (refl , refl) = rcLbMr
...     | inj₂ (refl , refl) = rcLbNr
succev (rcG5) st | _ , _ , jeBoth clst svst = ⊥-elim (CBloop-no-ev clst)
succev (rcG6) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcG7) st with JN-gevA Cret-mem (ICn-no-bfMsg {stBusy}) (ISn-no-bfMsg {stBusy}) Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (ICbusy-no-api clst)
succev (rcG7) st | _ , _ , jeSvR svst with ISbusy-api svst
...     | inj₁ (refl , refl) = rcIBMr
...     | inj₂ (refl , refl) = rcIBNr
succev (rcG7) st | _ , _ , jeBoth clst svst = ⊥-elim (ICbusy-no-api clst)
succev (rcI) st with JN-gevA Cidle-mem CBloop-no-bfMsg (ISn-no-bfMsg {stBusy}) Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (CBloop-no-ev clst)
succev (rcI) st | _ , _ , jeSvR svst with ISbusy-api svst
...     | inj₁ (refl , refl) = rcLbMi
...     | inj₂ (refl , refl) = rcLbNi
succev (rcI) st | _ , _ , jeBoth clst svst = ⊥-elim (CBloop-no-ev clst)
succev (rcIBMr) st = ⊥-elim (JN-gev-none ICbusy-no-api SBsbatch-no-api (ICn-no-bfMsg {stBusy}) SBsbatch-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcIBNr) st = ⊥-elim (JN-gev-none ICbusy-no-api SBnoblk-no-api (ICn-no-bfMsg {stBusy}) SBnoblk-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcIBSirr {r}) st = ⊥-elim (JN-gev-none ICbusy-no-api SBloop-no-ev (ICn-no-bfMsg {stBusy}) SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcIBbdsb) st = ⊥-elim (JN-gev-none ICbusy-no-api SBbdone-no-api (ICn-no-bfMsg {stBusy}) SBbdone-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcIBblksb {b}) st = ⊥-elim (JN-gev-none ICbusy-no-api SBblk-no-api (ICn-no-bfMsg {stBusy}) SBblk-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcJ) st with JN-gevA Cidle-mem (ICn-no-bfMsg {stBusy}) (ISn-no-bfMsg {stBusy}) Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (ICbusy-no-api clst)
succev (rcJ) st | _ , _ , jeSvR svst with ISbusy-api svst
...     | inj₁ (refl , refl) = rcM
...     | inj₂ (refl , refl) = rcN
succev (rcJ) st | _ , _ , jeBoth clst svst = ⊥-elim (ICbusy-no-api clst)
succev (rcLbBDsb) st = ⊥-elim (JN-gev-none CBloop-no-ev SBbdone-no-api CBloop-no-bfMsg SBbdone-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcLbBLKsb {b}) st = ⊥-elim (JN-gev-none CBloop-no-ev SBblk-no-api CBloop-no-bfMsg SBblk-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcLbBh {r}) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcLbM2) st with JN-gevA Chold-mem CBloop-no-bfMsg (ISn-no-bfMsg {stStreaming}) Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (CBloop-no-ev clst)
succev (rcLbM2) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcLbBLKsb
...     | inj₂ (refl , refl) = rcLbBDsb
succev (rcLbM2) st | _ , _ , jeBoth clst svst = ⊥-elim (CBloop-no-ev clst)
succev (rcLbMh) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcLbMi) st = ⊥-elim (JN-gev-none CBloop-no-ev SBsbatch-no-api CBloop-no-bfMsg SBsbatch-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcLbMr) st = ⊥-elim (JN-gev-none CBloop-no-ev SBsbatch-no-api CBloop-no-bfMsg SBsbatch-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcLbN2) st = ⊥-elim (JN-gev-none CBloop-no-ev ISidle-no-api CBloop-no-bfMsg (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcLbNh) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcLbNi) st = ⊥-elim (JN-gev-none CBloop-no-ev SBnoblk-no-api CBloop-no-bfMsg SBnoblk-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcLbNr) st = ⊥-elim (JN-gev-none CBloop-no-ev SBnoblk-no-api CBloop-no-bfMsg SBnoblk-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcM) st = ⊥-elim (JN-gev-none ICbusy-no-api SBsbatch-no-api (ICn-no-bfMsg {stBusy}) SBsbatch-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcM2) st with JN-gevA Chold-mem (ICn-no-bfMsg {stBusy}) (ISn-no-bfMsg {stStreaming}) Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (ICbusy-no-api clst)
succev (rcM2) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcIBblksb
...     | inj₂ (refl , refl) = rcIBbdsb
succev (rcM2) st | _ , _ , jeBoth clst svst = ⊥-elim (ICbusy-no-api clst)
succev (rcM3) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcM4) st = ⊥-elim (JN-gev-none ICstr-no-api SBloop-no-ev (ICn-no-bfMsg {stStreaming}) SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcM5) st with JN-gevA Cret-mem CBloop-no-bfMsg (ISn-no-bfMsg {stStreaming}) Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (CBloop-no-ev clst)
succev (rcM5) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcWX3
...     | inj₂ (refl , refl) = rcBX3
succev (rcM5) st | _ , _ , jeBoth clst svst = ⊥-elim (CBloop-no-ev clst)
succev (rcM6) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcM7) st with JN-gevA Cret-mem (ICn-no-bfMsg {stStreaming}) (ISn-no-bfMsg {stStreaming}) Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (ICstr-no-api clst)
succev (rcM7) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcWX3a
...     | inj₂ (refl , refl) = rcBX3a
succev (rcM7) st | _ , _ , jeBoth clst svst = ⊥-elim (ICstr-no-api clst)
succev (rcM8) st = ⊥-elim (JN-gev-none ICstr-no-api SBloop-no-ev (ICn-no-bfMsg {stStreaming}) SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcM9) st with JN-gevA Cidle-mem CBloop-no-bfMsg (ISn-no-bfMsg {stStreaming}) Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (CBloop-no-ev clst)
succev (rcM9) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcWX1
...     | inj₂ (refl , refl) = rcBX1
succev (rcM9) st | _ , _ , jeBoth clst svst = ⊥-elim (CBloop-no-ev clst)
succev (rcMh) st = ⊥-elim (JN-gev-none ICbusy-no-api SBloop-no-ev (ICn-no-bfMsg {stBusy}) SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcN) st = ⊥-elim (JN-gev-none ICbusy-no-api SBnoblk-no-api (ICn-no-bfMsg {stBusy}) SBnoblk-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcN2) st = ⊥-elim (JN-gev-none ICbusy-no-api ISidle-no-api (ICn-no-bfMsg {stBusy}) (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcN3) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcN4) st with JN-gevA Cret-mem (ICn-no-bfMsg {stIdle}) SBloop-no-bfMsg Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with ICidle-api clst
...     | inj₁ (r , refl , refl) = rcReqSr
...     | inj₂ (refl , refl) = rcCdSr
succev (rcN4) st | _ , _ , jeSvR svst = ⊥-elim (SBloop-no-ev svst)
succev (rcN4) st | _ , _ , jeBoth clst svst = ⊥-elim (SBloop-no-ev svst)
succev (rcN5) st = ⊥-elim (JN-gev-none CBloop-no-ev ISidle-no-api CBloop-no-bfMsg (ISn-no-bfMsg {stIdle}) Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcN6) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcN7) st with JN-gevA Cret-mem (ICn-no-bfMsg {stIdle}) (ISn-no-bfMsg {stIdle}) Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with ICidle-api clst
...     | inj₁ (r , refl , refl) = rcReqR
...     | inj₂ (refl , refl) = rcCdR
succev (rcN7) st | _ , _ , jeSvR svst = ⊥-elim (ISidle-no-api svst)
succev (rcN7) st | _ , _ , jeBoth clst svst = ⊥-elim (ISidle-no-api svst)
succev (rcN8) st with JN-gevA Cidle-mem (ICn-no-bfMsg {stIdle}) SBloop-no-bfMsg Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with ICidle-api clst
...     | inj₁ (r , refl , refl) = rcReqSi
...     | inj₂ (refl , refl) = rcCdSi
succev (rcN8) st | _ , _ , jeSvR svst = ⊥-elim (SBloop-no-ev svst)
succev (rcN8) st | _ , _ , jeBoth clst svst = ⊥-elim (SBloop-no-ev svst)
succev (rcN9) st = ⊥-elim (JN-gev-none CBloop-no-ev ISidle-no-api CBloop-no-bfMsg (ISn-no-bfMsg {stIdle}) Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcNh) st = ⊥-elim (JN-gev-none ICbusy-no-api SBloop-no-ev (ICn-no-bfMsg {stBusy}) SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcReqR {r}) st = ⊥-elim (JN-gev-none CBreq-no-api ISidle-no-api CBreq-no-bfMsg (ISn-no-bfMsg {stIdle}) Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcReqSi {r}) st = ⊥-elim (JN-gev-none CBreq-no-api SBloop-no-ev CBreq-no-bfMsg SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcReqSr {r}) st = ⊥-elim (JN-gev-none CBreq-no-api SBloop-no-ev CBreq-no-bfMsg SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcV0) st with JN-gevA Cidle-mem (ICn-no-bfMsg {stStreaming}) (ISn-no-bfMsg {stStreaming}) Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (ICstr-no-api clst)
succev (rcV0) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcW
...     | inj₂ (refl , refl) = rcBD0e
succev (rcV0) st | _ , _ , jeBoth clst svst = ⊥-elim (ICstr-no-api clst)
succev (rcVocc1 {b}) st with JN-gevA Cidle-mem CBblk-no-bfMsg (ISn-no-bfMsg {stStreaming}) Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcM9
succev (rcVocc1 {b}) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcW2e
...     | inj₂ (refl , refl) = rcBD1e
succev (rcVocc1 {b}) st | _ , _ , jeBoth clst svst with CBblk-api clst
...     | (refl , refl) = ⊥-elim (ISstr-no-recv svst)
succev (rcW {b}) st = ⊥-elim (JN-gev-none ICstr-no-api SBblk-no-api (ICn-no-bfMsg {stStreaming}) SBblk-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcW2 {b}) st with JN-gevA Chold-mem (ICn-no-bfMsg {stStreaming}) (ISn-no-bfMsg {stStreaming}) Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (ICstr-no-api clst)
succev (rcW2 {b}) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcW3a
...     | inj₂ (refl , refl) = rcBD2a
succev (rcW2 {b}) st | _ , _ , jeBoth clst svst = ⊥-elim (ICstr-no-api clst)
succev (rcW2a {b₀} {b₁}) st with JN-gevA Chold-mem CBblk-no-bfMsg (ISn-no-bfMsg {stStreaming}) Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcW2d
succev (rcW2a {b₀} {b₁}) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcW3e
...     | inj₂ (refl , refl) = rcBD2e
succev (rcW2a {b₀} {b₁}) st | _ , _ , jeBoth clst svst with CBblk-api clst
...     | (refl , refl) = ⊥-elim (ISstr-no-recv svst)
succev (rcW2d {b₁}) st with JN-gevA Chold-mem CBloop-no-bfMsg (ISn-no-bfMsg {stStreaming}) Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst = ⊥-elim (CBloop-no-ev clst)
succev (rcW2d {b₁}) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcW3d
...     | inj₂ (refl , refl) = rcBD2d
succev (rcW2d {b₁}) st | _ , _ , jeBoth clst svst = ⊥-elim (CBloop-no-ev clst)
succev (rcW2e {b₀} {b₁}) st with JN-gevA Cidle-mem CBblk-no-bfMsg SBblk-no-bfMsg Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcWX1
succev (rcW2e {b₀} {b₁}) st | _ , _ , jeSvR svst = ⊥-elim (SBblk-no-api svst)
succev (rcW2e {b₀} {b₁}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBblk-no-api svst)
succev (rcW2h {b₀} {b₁}) st with JN-gevA Chold-mem CBblk-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcWX2
succev (rcW2h {b₀} {b₁}) st | _ , _ , jeSvR svst = ⊥-elim (SBloop-no-ev svst)
succev (rcW2h {b₀} {b₁}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBloop-no-ev svst)
succev (rcW3 {b}) st with JN-gevA Cret-mem CBblk-no-bfMsg SBloop-no-bfMsg Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcM3
succev (rcW3 {b}) st | _ , _ , jeSvR svst = ⊥-elim (SBloop-no-ev svst)
succev (rcW3 {b}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBloop-no-ev svst)
succev (rcW3a {b₁} {b₂}) st = ⊥-elim (JN-gev-none ICstr-no-api SBblk-no-api (ICn-no-bfMsg {stStreaming}) SBblk-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcW3b {b₁} {b₂}) st with JN-gevA Cret-mem CBblk-no-bfMsg SBblk-no-bfMsg Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcWX3
succev (rcW3b {b₁} {b₂}) st | _ , _ , jeSvR svst = ⊥-elim (SBblk-no-api svst)
succev (rcW3b {b₁} {b₂}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBblk-no-api svst)
succev (rcW3d {b₁} {b₂}) st = ⊥-elim (JN-gev-none CBloop-no-ev SBblk-no-api CBloop-no-bfMsg SBblk-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcW3e {b₀} {b₁} {b₂}) st with JN-gevA Chold-mem CBblk-no-bfMsg SBblk-no-bfMsg Chold-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcW3d
succev (rcW3e {b₀} {b₁} {b₂}) st | _ , _ , jeSvR svst = ⊥-elim (SBblk-no-api svst)
succev (rcW3e {b₀} {b₁} {b₂}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBblk-no-api svst)
succev (rcW4 {b}) st with JN-gevA Cret-mem CBblk-no-bfMsg (ISn-no-bfMsg {stStreaming}) Cret-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcM5
succev (rcW4 {b}) st | _ , _ , jeSvR svst with ISstr-api svst
...     | inj₁ (b′ , refl , refl) = rcW3b
...     | inj₂ (refl , refl) = rcBD2b
succev (rcW4 {b}) st | _ , _ , jeBoth clst svst with CBblk-api clst
...     | (refl , refl) = ⊥-elim (ISstr-no-recv svst)
succev (rcW5 {b}) st with JN-gevA Cidle-mem CBblk-no-bfMsg SBloop-no-bfMsg Cidle-no-bfMsg (λ ()) st
...   | _ , _ , jeClL clst with CBblk-api clst
...     | (refl , refl) = rcM6
succev (rcW5 {b}) st | _ , _ , jeSvR svst = ⊥-elim (SBloop-no-ev svst)
succev (rcW5 {b}) st | _ , _ , jeBoth clst svst = ⊥-elim (SBloop-no-ev svst)
succev (rcWX1 {b₁}) st = ⊥-elim (JN-gev-none CBloop-no-ev SBblk-no-api CBloop-no-bfMsg SBblk-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcWX2 {b₁}) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcWX3 {b₂}) st = ⊥-elim (JN-gev-none CBloop-no-ev SBblk-no-api CBloop-no-bfMsg SBblk-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcWX3a {b₂}) st = ⊥-elim (JN-gev-none ICstr-no-api SBblk-no-api (ICn-no-bfMsg {stStreaming}) SBblk-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcWh {b}) st = ⊥-elim (JN-gev-none ICstr-no-api SBloop-no-ev (ICn-no-bfMsg {stStreaming}) SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcCd2) st = ⊥-elim (JN-gev-none ICdone-no-api ISidle-no-api ICn-no-bfMsg (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcCd3) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcCd4) st = ⊥-elim (JN-gev-none ICdone-no-api SBloop-no-ev ICn-no-bfMsg SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcCd5) st = ⊥-elim (JN-gev-none CBloop-no-ev ISdone-no-api CBloop-no-bfMsg ISn-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcCd6) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcCd7) st = ⊥-elim (JN-gev-none ICdone-no-api ISdone-no-api ICn-no-bfMsg ISn-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcCd8) st = ⊥-elim (JN-gev-none ICdone-no-api SBloop-no-ev ICn-no-bfMsg SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcCd9) st = ⊥-elim (JN-gev-none CBloop-no-ev ISdone-no-api CBloop-no-bfMsg ISn-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcCdR) st = ⊥-elim (JN-gev-none CBcdone-no-api ISidle-no-api CBcdone-no-bfMsg (ISn-no-bfMsg {stIdle}) Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcCdSi) st = ⊥-elim (JN-gev-none CBcdone-no-api SBloop-no-ev CBcdone-no-bfMsg SBloop-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcCdSr) st = ⊥-elim (JN-gev-none CBcdone-no-api SBloop-no-ev CBcdone-no-bfMsg SBloop-no-bfMsg Cret-no-bfMsg Cret-no-api (λ ()) st)
succev (rcCdh) st = ⊥-elim (JN-gev-none CBloop-no-ev ISidle-no-api CBloop-no-bfMsg (ISn-no-bfMsg {stIdle}) Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcCdone) st = ⊥-elim (JN-gev-none CBcdone-no-api ISidle-no-api CBcdone-no-bfMsg (ISn-no-bfMsg {stIdle}) Cidle-no-bfMsg Cidle-no-api (λ ()) st)
succev (rcIDScd) st = ⊥-elim (JN-gev-none ICdone-no-api SBloop-no-ev ICn-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcLdCdh) st = ⊥-elim (JN-gev-none CBloop-no-ev SBloop-no-ev CBloop-no-bfMsg SBloop-no-bfMsg Chold-no-bfMsg Chold-no-api (λ ()) st)
succev (rcZ) st = ⊥-elim (JN-gev-none ICdone-no-api ISdone-no-api ICn-no-bfMsg ISn-no-bfMsg Cidle-no-bfMsg Cidle-no-api (λ ()) st)
