{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- PipePairAssemblyFlip — the FourNode M3 assembly of the twelve flipped
-- per-peer `≈DR` bisims (client lo, server hi) in `miniProtocols` order.
-- `cong-⦀` uses separation from the disjoint peer alphabets, and `≈DR-OO`
-- transfers OffersOnly from each spec peer to its implementation.
--
-- Regenerate from the repository root:
-- python3 .superpowers/sdd/gen_pipepair_peer.py assembly flip > src/Network_CSP_Model/Cardano_network/NetworkVerification/Liveness/PipePairAssemblyFlip.agda
------------------------------------------------------------------------

open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Process_Trees using (ExtI)

open import Cardano_network.FourNode.FourNodeDiamond using (p)
open import Cardano_network.Params using (Params)
open Params p
open import Cardano_network.Base
open import Cardano_network.Data p using (Payload)
open import Cardano_network.Net p

open import Cardano_network.NetworkPar p
  using ( KAclientA; KAserverA; CSclientA; CSserverA
        ; BFclientA; BFserverA; TSclientA; TSserverA
        ; LNclientA; LNserverA; LFclientA; LFserverA; miniProtocols )

import CSP.Operators {E = Net_Api Payload} (Net_Api-≟ {Payload}) as Op
open Op using ( _⦀_; ∅ES )

open import Semantics.DRBisim {E = Net_Api Payload} {I = ExtI (Net_Api Payload)}
  using ( _≈DR_ )
open import CSP.Laws.Bisim.DRCongruence (Net_Api-≟ {Payload})
  using ( cong-⦀ )
open import CSP.Laws.Bisim.DRCongruenceRep (Net_Api-≟ {Payload})
  using ( Alpha; OffersOnly; OffersOnly-mono; OffersOnly-⦀; sep-from-OffersOnly; ≈DR-OO )

open import Cardano_network.NetworkVerification.Liveness.PipePair
open import Cardano_network.NetworkVerification.Liveness.NodeAOffers using ( specBundleFlip )

-- The twelve flipped per-peer bisims.
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipKAc using ( kaClient≈DRlo )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipKAs using ( kaServer≈DRhi )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipCSc using ( csClient≈DRlo )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipCSs using ( csServer≈DRhi )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipBFc using ( bfClient≈DRlo )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipBFs using ( bfServer≈DRhi )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipTSc using ( tsClient≈DRlo )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipTSs using ( tsServer≈DRhi )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipLNc using ( lnClient≈DRlo )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipLNs using ( lnServer≈DRhi )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipLFc using ( lfClient≈DRlo )
open import Cardano_network.NetworkVerification.Liveness.PipePairFlipLFs using ( lfServer≈DRhi )

module Cardano_network.NetworkVerification.Liveness.PipePairAssemblyFlip where

-- Transfer KA client OffersOnly from the spec to the implementation.
kaClient-OOlo : (l : Link) → OffersOnly (peerAlpha N2N_KeepAlive lo) (KAclientA l lo)
kaClient-OOlo l = ≈DR-OO (kaClient≈DRlo l) (kaClientSpec-OffersOnly l lo)

-- Transfer KA server OffersOnly from the spec to the implementation.
kaServer-OOhi : (l : Link) → OffersOnly (peerAlpha N2N_KeepAlive hi) (KAserverA l hi)
kaServer-OOhi l = ≈DR-OO (kaServer≈DRhi l) (kaServerSpec-OffersOnly l hi)

-- Transfer CS client OffersOnly from the spec to the implementation.
csClient-OOlo : (l : Link) → OffersOnly (peerAlpha N2N_ChainSync lo) (CSclientA l lo)
csClient-OOlo l = ≈DR-OO (csClient≈DRlo l) (csClientSpec-OffersOnly l lo)

-- Transfer CS server OffersOnly from the spec to the implementation.
csServer-OOhi : (l : Link) → OffersOnly (peerAlpha N2N_ChainSync hi) (CSserverA l hi)
csServer-OOhi l = ≈DR-OO (csServer≈DRhi l) (csServerSpec-OffersOnly l hi)

-- Transfer BF client OffersOnly from the spec to the implementation.
bfClient-OOlo : (l : Link) → OffersOnly (peerAlpha N2N_BlockFetch lo) (BFclientA l lo)
bfClient-OOlo l = ≈DR-OO (bfClient≈DRlo l) (bfClientSpec-OffersOnly l lo)

-- Transfer BF server OffersOnly from the spec to the implementation.
bfServer-OOhi : (l : Link) → OffersOnly (peerAlpha N2N_BlockFetch hi) (BFserverA l hi)
bfServer-OOhi l = ≈DR-OO (bfServer≈DRhi l) (bfServerSpec-OffersOnly l hi)

-- Transfer TS client OffersOnly from the spec to the implementation.
tsClient-OOlo : (l : Link) → OffersOnly (peerAlpha N2N_TxSubmission lo) (TSclientA l lo)
tsClient-OOlo l = ≈DR-OO (tsClient≈DRlo l) (tsClientSpec-OffersOnly l lo)

-- Transfer TS server OffersOnly from the spec to the implementation.
tsServer-OOhi : (l : Link) → OffersOnly (peerAlpha N2N_TxSubmission hi) (TSserverA l hi)
tsServer-OOhi l = ≈DR-OO (tsServer≈DRhi l) (tsServerSpec-OffersOnly l hi)

-- Transfer LN client OffersOnly from the spec to the implementation.
lnClient-OOlo : (l : Link) → OffersOnly (peerAlpha N2N_LeiosNotify lo) (LNclientA l lo)
lnClient-OOlo l = ≈DR-OO (lnClient≈DRlo l) (lnClientSpec-OffersOnly l lo)

-- Transfer LN server OffersOnly from the spec to the implementation.
lnServer-OOhi : (l : Link) → OffersOnly (peerAlpha N2N_LeiosNotify hi) (LNserverA l hi)
lnServer-OOhi l = ≈DR-OO (lnServer≈DRhi l) (lnServerSpec-OffersOnly l hi)

-- Transfer LF client OffersOnly from the spec to the implementation.
lfClient-OOlo : (l : Link) → OffersOnly (peerAlpha N2N_LeiosFetch lo) (LFclientA l lo)
lfClient-OOlo l = ≈DR-OO (lfClient≈DRlo l) (lfClientSpec-OffersOnly l lo)

-- Transfer LF server OffersOnly from the spec to the implementation.
lfServer-OOhi : (l : Link) → OffersOnly (peerAlpha N2N_LeiosFetch hi) (LFserverA l hi)
lfServer-OOhi l = ≈DR-OO (lfServer≈DRhi l) (lfServerSpec-OffersOnly l hi)

-- the per-link flipped assembly (client dir lo, server dir hi)
module _ (l : Link) where

  -- The alphabet of peers 11 through 11 in the interleaving.
  U11 : Alpha
  U11 = peerAlpha N2N_LeiosFetch hi
  -- The alphabet of peers 10 through 11 in the interleaving.
  U10 : Alpha
  U10 at a = peerAlpha N2N_LeiosFetch lo at a ⊎ U11 at a
  -- The alphabet of peers 9 through 11 in the interleaving.
  U9 : Alpha
  U9 at a = peerAlpha N2N_LeiosNotify hi at a ⊎ U10 at a
  -- The alphabet of peers 8 through 11 in the interleaving.
  U8 : Alpha
  U8 at a = peerAlpha N2N_LeiosNotify lo at a ⊎ U9 at a
  -- The alphabet of peers 7 through 11 in the interleaving.
  U7 : Alpha
  U7 at a = peerAlpha N2N_TxSubmission hi at a ⊎ U8 at a
  -- The alphabet of peers 6 through 11 in the interleaving.
  U6 : Alpha
  U6 at a = peerAlpha N2N_TxSubmission lo at a ⊎ U7 at a
  -- The alphabet of peers 5 through 11 in the interleaving.
  U5 : Alpha
  U5 at a = peerAlpha N2N_BlockFetch hi at a ⊎ U6 at a
  -- The alphabet of peers 4 through 11 in the interleaving.
  U4 : Alpha
  U4 at a = peerAlpha N2N_BlockFetch lo at a ⊎ U5 at a
  -- The alphabet of peers 3 through 11 in the interleaving.
  U3 : Alpha
  U3 at a = peerAlpha N2N_ChainSync hi at a ⊎ U4 at a
  -- The alphabet of peers 2 through 11 in the interleaving.
  U2 : Alpha
  U2 at a = peerAlpha N2N_ChainSync lo at a ⊎ U3 at a
  -- The alphabet of peers 1 through 11 in the interleaving.
  U1 : Alpha
  U1 at a = peerAlpha N2N_KeepAlive hi at a ⊎ U2 at a

  -- The implementation tail starting at peer 11 offers only U11.
  ooI11 : OffersOnly U11 (LFserverA l hi)
  ooI11 = lfServer-OOhi l
  -- The implementation tail starting at peer 10 offers only U10.
  ooI10 : OffersOnly U10 (LFclientA l lo ⦀ (LFserverA l hi))
  ooI10 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lfClient-OOlo l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI11)
  -- The implementation tail starting at peer 9 offers only U9.
  ooI9 : OffersOnly U9 (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))
  ooI9 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lnServer-OOhi l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI10)
  -- The implementation tail starting at peer 8 offers only U8.
  ooI8 : OffersOnly U8 (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))))
  ooI8 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lnClient-OOlo l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI9)
  -- The implementation tail starting at peer 7 offers only U7.
  ooI7 : OffersOnly U7 (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))))
  ooI7 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (tsServer-OOhi l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI8)
  -- The implementation tail starting at peer 6 offers only U6.
  ooI6 : OffersOnly U6 (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))))))
  ooI6 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (tsClient-OOlo l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI7)
  -- The implementation tail starting at peer 5 offers only U5.
  ooI5 : OffersOnly U5 (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))))))
  ooI5 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (bfServer-OOhi l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI6)
  -- The implementation tail starting at peer 4 offers only U4.
  ooI4 : OffersOnly U4 (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))))))))
  ooI4 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (bfClient-OOlo l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI5)
  -- The implementation tail starting at peer 3 offers only U3.
  ooI3 : OffersOnly U3 (CSserverA l hi ⦀ (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))))))))
  ooI3 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (csServer-OOhi l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI4)
  -- The implementation tail starting at peer 2 offers only U2.
  ooI2 : OffersOnly U2 (CSclientA l lo ⦀ (CSserverA l hi ⦀ (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))))))))))
  ooI2 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (csClient-OOlo l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI3)
  -- The implementation tail starting at peer 1 offers only U1.
  ooI1 : OffersOnly U1 (KAserverA l hi ⦀ (CSclientA l lo ⦀ (CSserverA l hi ⦀ (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))))))))))
  ooI1 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (kaServer-OOhi l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI2)

  -- The specification tail starting at peer 11 offers only U11.
  ooS11 : OffersOnly U11 (lfServerSpec l hi)
  ooS11 = lfServerSpec-OffersOnly l hi
  -- The specification tail starting at peer 10 offers only U10.
  ooS10 : OffersOnly U10 (lfClientSpec l lo ⦀ (lfServerSpec l hi))
  ooS10 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lfClientSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS11)
  -- The specification tail starting at peer 9 offers only U9.
  ooS9 : OffersOnly U9 (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))
  ooS9 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lnServerSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS10)
  -- The specification tail starting at peer 8 offers only U8.
  ooS8 : OffersOnly U8 (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))
  ooS8 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lnClientSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS9)
  -- The specification tail starting at peer 7 offers only U7.
  ooS7 : OffersOnly U7 (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))))
  ooS7 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (tsServerSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS8)
  -- The specification tail starting at peer 6 offers only U6.
  ooS6 : OffersOnly U6 (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))))
  ooS6 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (tsClientSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS7)
  -- The specification tail starting at peer 5 offers only U5.
  ooS5 : OffersOnly U5 (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))))))
  ooS5 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (bfServerSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS6)
  -- The specification tail starting at peer 4 offers only U4.
  ooS4 : OffersOnly U4 (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))))))
  ooS4 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (bfClientSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS5)
  -- The specification tail starting at peer 3 offers only U3.
  ooS3 : OffersOnly U3 (csServerSpec l hi ⦀ (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))))))))
  ooS3 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (csServerSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS4)
  -- The specification tail starting at peer 2 offers only U2.
  ooS2 : OffersOnly U2 (csClientSpec l lo ⦀ (csServerSpec l hi ⦀ (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))))))))
  ooS2 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (csClientSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS3)
  -- The specification tail starting at peer 1 offers only U1.
  ooS1 : OffersOnly U1 (kaServerSpec l hi ⦀ (csClientSpec l lo ⦀ (csServerSpec l hi ⦀ (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))))))))))
  ooS1 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (kaServerSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS2)

  -- The bundle bisim for the tail starting at peer 11.
  b11 : (LFserverA l hi) ≈DR (lfServerSpec l hi)
  b11 = lfServer≈DRhi l
  -- The bundle bisim for the tail starting at peer 10.
  b10 : (LFclientA l lo ⦀ (LFserverA l hi)) ≈DR (lfClientSpec l lo ⦀ (lfServerSpec l hi))
  b10 = cong-⦀ (sep-from-OffersOnly ∅ES (λ {at} {a} _ h t → peerAlpha-Disj (λ ()) at a h t) (lfClient-OOlo l) ooI11)
                (sep-from-OffersOnly ∅ES (λ {at} {a} _ h t → peerAlpha-Disj (λ ()) at a h t) (lfClientSpec-OffersOnly l lo) ooI11)
                (sep-from-OffersOnly ∅ES (λ {at} {a} _ h t → peerAlpha-Disj (λ ()) at a h t) (lfClientSpec-OffersOnly l lo) ooS11)
                (lfClient≈DRlo l) b11
  -- The bundle bisim for the tail starting at peer 9.
  b9 : (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))) ≈DR (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))
  b9 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (t)) → peerAlpha-Disj (λ ()) at a h t }) (lnServer-OOhi l) ooI10)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (t)) → peerAlpha-Disj (λ ()) at a h t }) (lnServerSpec-OffersOnly l hi) ooI10)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (t)) → peerAlpha-Disj (λ ()) at a h t }) (lnServerSpec-OffersOnly l hi) ooS10)
                (lnServer≈DRhi l) b10
  -- The bundle bisim for the tail starting at peer 8.
  b8 : (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))) ≈DR (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))
  b8 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (t))) → peerAlpha-Disj (λ ()) at a h t }) (lnClient-OOlo l) ooI9)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (t))) → peerAlpha-Disj (λ ()) at a h t }) (lnClientSpec-OffersOnly l lo) ooI9)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (t))) → peerAlpha-Disj (λ ()) at a h t }) (lnClientSpec-OffersOnly l lo) ooS9)
                (lnClient≈DRlo l) b9
  -- The bundle bisim for the tail starting at peer 7.
  b7 : (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))))) ≈DR (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))))
  b7 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (t)))) → peerAlpha-Disj (λ ()) at a h t }) (tsServer-OOhi l) ooI8)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (t)))) → peerAlpha-Disj (λ ()) at a h t }) (tsServerSpec-OffersOnly l hi) ooI8)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (t)))) → peerAlpha-Disj (λ ()) at a h t }) (tsServerSpec-OffersOnly l hi) ooS8)
                (tsServer≈DRhi l) b8
  -- The bundle bisim for the tail starting at peer 6.
  b6 : (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))))) ≈DR (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))))
  b6 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (t))))) → peerAlpha-Disj (λ ()) at a h t }) (tsClient-OOlo l) ooI7)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (t))))) → peerAlpha-Disj (λ ()) at a h t }) (tsClientSpec-OffersOnly l lo) ooI7)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (t))))) → peerAlpha-Disj (λ ()) at a h t }) (tsClientSpec-OffersOnly l lo) ooS7)
                (tsClient≈DRlo l) b7
  -- The bundle bisim for the tail starting at peer 5.
  b5 : (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))))))) ≈DR (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))))))
  b5 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))) → peerAlpha-Disj (λ ()) at a h t }) (bfServer-OOhi l) ooI6)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))) → peerAlpha-Disj (λ ()) at a h t }) (bfServerSpec-OffersOnly l hi) ooI6)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))) → peerAlpha-Disj (λ ()) at a h t }) (bfServerSpec-OffersOnly l hi) ooS6)
                (bfServer≈DRhi l) b6
  -- The bundle bisim for the tail starting at peer 4.
  b4 : (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))))))) ≈DR (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))))))
  b4 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))) → peerAlpha-Disj (λ ()) at a h t }) (bfClient-OOlo l) ooI5)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))) → peerAlpha-Disj (λ ()) at a h t }) (bfClientSpec-OffersOnly l lo) ooI5)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))) → peerAlpha-Disj (λ ()) at a h t }) (bfClientSpec-OffersOnly l lo) ooS5)
                (bfClient≈DRlo l) b5
  -- The bundle bisim for the tail starting at peer 3.
  b3 : (CSserverA l hi ⦀ (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))))))))) ≈DR (csServerSpec l hi ⦀ (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))))))))
  b3 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))) → peerAlpha-Disj (λ ()) at a h t }) (csServer-OOhi l) ooI4)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))) → peerAlpha-Disj (λ ()) at a h t }) (csServerSpec-OffersOnly l hi) ooI4)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))) → peerAlpha-Disj (λ ()) at a h t }) (csServerSpec-OffersOnly l hi) ooS4)
                (csServer≈DRhi l) b4
  -- The bundle bisim for the tail starting at peer 2.
  b2 : (CSclientA l lo ⦀ (CSserverA l hi ⦀ (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))))))))) ≈DR (csClientSpec l lo ⦀ (csServerSpec l hi ⦀ (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))))))))
  b2 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))) → peerAlpha-Disj (λ ()) at a h t }) (csClient-OOlo l) ooI3)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))) → peerAlpha-Disj (λ ()) at a h t }) (csClientSpec-OffersOnly l lo) ooI3)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))) → peerAlpha-Disj (λ ()) at a h t }) (csClientSpec-OffersOnly l lo) ooS3)
                (csClient≈DRlo l) b3
  -- The bundle bisim for the tail starting at peer 1.
  b1 : (KAserverA l hi ⦀ (CSclientA l lo ⦀ (CSserverA l hi ⦀ (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi))))))))))) ≈DR (kaServerSpec l hi ⦀ (csClientSpec l lo ⦀ (csServerSpec l hi ⦀ (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi)))))))))))
  b1 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaServer-OOhi l) ooI2)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaServerSpec-OffersOnly l hi) ooI2)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaServerSpec-OffersOnly l hi) ooS2)
                (kaServer≈DRhi l) b2
  -- The bundle bisim for the tail starting at peer 0.
  b0 : (KAclientA l lo ⦀ (KAserverA l hi ⦀ (CSclientA l lo ⦀ (CSserverA l hi ⦀ (BFclientA l lo ⦀ (BFserverA l hi ⦀ (TSclientA l lo ⦀ (TSserverA l hi ⦀ (LNclientA l lo ⦀ (LNserverA l hi ⦀ (LFclientA l lo ⦀ (LFserverA l hi)))))))))))) ≈DR (kaClientSpec l lo ⦀ (kaServerSpec l hi ⦀ (csClientSpec l lo ⦀ (csServerSpec l hi ⦀ (bfClientSpec l lo ⦀ (bfServerSpec l hi ⦀ (tsClientSpec l lo ⦀ (tsServerSpec l hi ⦀ (lnClientSpec l lo ⦀ (lnServerSpec l hi ⦀ (lfClientSpec l lo ⦀ (lfServerSpec l hi))))))))))))
  b0 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaClient-OOlo l) ooI1)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaClientSpec-OffersOnly l lo) ooI1)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaClientSpec-OffersOnly l lo) ooS1)
                (kaClient≈DRlo l) b1

-- The flipped twelve-peer bundle bisim at link l.
b0flip : (l : Link) → miniProtocols l lo hi ≈DR specBundleFlip l
b0flip l = b0 l
