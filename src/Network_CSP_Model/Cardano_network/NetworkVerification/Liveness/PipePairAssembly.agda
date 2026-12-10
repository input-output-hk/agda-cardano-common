{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- PipePairAssembly — the FourNode M1 (Part 14) assembly of the twelve
-- per-peer `≈DR` bisims (KA/CS/BF/TS/LN/LF × client/server) with the
-- verbatim driver into `pipe l hi ≈DR pipeSpec l hi`. The eleven inner
-- `cong-⦀` steps use `sep-from-OffersOnly` and `peerAlpha-Disj`. The
-- outer `cong-Par⊤ apiES` uses `sep-R` and `drbisim-refl` for the driver.
--
-- Regenerate from the repository root:
-- python3 .superpowers/sdd/gen_pipepair_peer.py assembly straight > src/Network_CSP_Model/Cardano_network/NetworkVerification/Liveness/PipePairAssembly.agda
------------------------------------------------------------------------

open import Level using (0ℓ)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Process_Trees
open PTree

open import Cardano_network.FourNode.FourNodeDiamond
  using ( p; consume; apiES; linkBD; linkCD )
open import Cardano_network.Params using (Params)
open Params p
open import Cardano_network.Base
open import Cardano_network.Data p
open import Cardano_network.Net p

open import Cardano_network.NetworkPar p
  using ( KAclientA; KAserverA; CSclientA; CSserverA
        ; BFclientA; BFserverA; TSclientA; TSserverA
        ; LNclientA; LNserverA; LFclientA; LFserverA; miniProtocols )

import CSP.Operators {E = Net_Api Payload} (Net_Api-≟ {Payload}) as Op
open Op using ( _∥⇘_⇙_; _⦀_; _>>_; Skip; ∅ES; EventSet )
open EventSet using ( mem )

open import Semantics.DRBisim {E = Net_Api Payload} {I = ExtI (Net_Api Payload)}
  using ( _≈DR_; drbisim-refl )
open import Semantics.LTS {E = Net_Api Payload} {I = ExtI (Net_Api Payload)}
  using ( _─[_]─►_; ev; evl; evLabel )

open import CSP.Laws.Bisim.DRCongruence (Net_Api-≟ {Payload})
  using ( Sep; cong-⦀; cong-Par⊤ )
open Sep
open import CSP.Laws.Bisim.DRCongruenceRep (Net_Api-≟ {Payload})
  using ( Alpha; OffersOnly; OffersOnly-mono; OffersOnly-⦀; sep-from-OffersOnly
        ; OffersOnly->>=; OffersOnly-Prefix; OffersOnly-Prefix₀
        ; OffersOnly-Output; OffersOnly-Ret; OffersOnly-Skip; ≈DR-OO )

-- the contract surface + peer alphabets + KA/BF impl OO + all spec OO + driver
open import Cardano_network.NetworkVerification.Liveness.PipePair
-- CS/TS impl-side OffersOnly
open import Cardano_network.NetworkVerification.Liveness.PipePairPeers2
  using ( csServer-OO; csClient-OO; tsServer-OO; tsClient-OO )
-- the twelve per-peer bisims
open import Cardano_network.NetworkVerification.Liveness.PipePairPeersKB
  using ( kaServer≈DR; bfServer≈DR; kaClient≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeersKB2
  using ( bfClient≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeers3
  using ( csServer≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeers4
  using ( csClient≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeers5
  using ( tsServer≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeers6
  using ( tsClient≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeersLNc
  using ( lnClient≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeersLNs
  using ( lnServer≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeersLFc
  using ( lfClient≈DR )
open import Cardano_network.NetworkVerification.Liveness.PipePairPeersLFs
  using ( lfServer≈DR )

module Cardano_network.NetworkVerification.Liveness.PipePairAssembly where

-- asymmetric Sep intro: if Q offers only events inside the sync set A, then
-- Q never both-offers a non-sync event with ANY P, so `Sep A P Q` for all P.
sep-R : {A : EventSet} {β : Alpha} {Q : NetTree}
      → OffersOnly β Q → (∀ {at a} → β at a → A .mem at a)
      → (P : NetTree) → Sep A P Q
sep-R ooQ sub P .now ¬m Pst Qst = ¬m (sub (OffersOnly.now ooQ Qst))
sep-R ooQ sub P .stepL Pst = sep-R ooQ sub _
sep-R ooQ sub P .stepR Qst = sep-R (OffersOnly.step ooQ Qst) sub P

-- the api sync set viewed as an Alpha (value-blind)
apiAlpha : Alpha
apiAlpha at a = apiES .mem at a

-- the driver confines TIGHTLY to apiES (only apiCS/apiBF fire; all ∈ apiES)
consume-OO-api : (l : Link) → OffersOnly apiAlpha (consume l hi >> Skip {0ℓ})
consume-OO-api l =
  OffersOnly->>=
    (OffersOnly-Prefix₀ (λ _ → tt)
      (OffersOnly-Prefix (λ _ → tt)
        (λ { (header b , _) →
          OffersOnly-Output tt
            (OffersOnly-Prefix (λ _ → tt)
              (λ b′ →
                OffersOnly-Output tt
                  (OffersOnly-Prefix₀ (λ _ → tt) OffersOnly-Ret)))})))
    (λ _ → OffersOnly-Skip)

-- Transfer LN client OffersOnly from the spec to the implementation.
lnClient-OO : (l : Link) → OffersOnly (peerAlpha N2N_LeiosNotify hi) (LNclientA l hi)
lnClient-OO l = ≈DR-OO (lnClient≈DR l) (lnClientSpec-OffersOnly l hi)

-- Transfer LN server OffersOnly from the spec to the implementation.
lnServer-OO : (l : Link) → OffersOnly (peerAlpha N2N_LeiosNotify lo) (LNserverA l lo)
lnServer-OO l = ≈DR-OO (lnServer≈DR l) (lnServerSpec-OffersOnly l lo)

-- Transfer LF client OffersOnly from the spec to the implementation.
lfClient-OO : (l : Link) → OffersOnly (peerAlpha N2N_LeiosFetch hi) (LFclientA l hi)
lfClient-OO l = ≈DR-OO (lfClient≈DR l) (lfClientSpec-OffersOnly l hi)

-- Transfer LF server OffersOnly from the spec to the implementation.
lfServer-OO : (l : Link) → OffersOnly (peerAlpha N2N_LeiosFetch lo) (LFserverA l lo)
lfServer-OO l = ≈DR-OO (lfServer≈DR l) (lfServerSpec-OffersOnly l lo)

-- the per-link assembly (client dir hi, server dir lo = flipDir hi)
module _ (l : Link) where

  -- The alphabet of peers 11 through 11 in the interleaving.
  U11 : Alpha
  U11 = peerAlpha N2N_LeiosFetch lo
  -- The alphabet of peers 10 through 11 in the interleaving.
  U10 : Alpha
  U10 at a = peerAlpha N2N_LeiosFetch hi at a ⊎ U11 at a
  -- The alphabet of peers 9 through 11 in the interleaving.
  U9 : Alpha
  U9 at a = peerAlpha N2N_LeiosNotify lo at a ⊎ U10 at a
  -- The alphabet of peers 8 through 11 in the interleaving.
  U8 : Alpha
  U8 at a = peerAlpha N2N_LeiosNotify hi at a ⊎ U9 at a
  -- The alphabet of peers 7 through 11 in the interleaving.
  U7 : Alpha
  U7 at a = peerAlpha N2N_TxSubmission lo at a ⊎ U8 at a
  -- The alphabet of peers 6 through 11 in the interleaving.
  U6 : Alpha
  U6 at a = peerAlpha N2N_TxSubmission hi at a ⊎ U7 at a
  -- The alphabet of peers 5 through 11 in the interleaving.
  U5 : Alpha
  U5 at a = peerAlpha N2N_BlockFetch lo at a ⊎ U6 at a
  -- The alphabet of peers 4 through 11 in the interleaving.
  U4 : Alpha
  U4 at a = peerAlpha N2N_BlockFetch hi at a ⊎ U5 at a
  -- The alphabet of peers 3 through 11 in the interleaving.
  U3 : Alpha
  U3 at a = peerAlpha N2N_ChainSync lo at a ⊎ U4 at a
  -- The alphabet of peers 2 through 11 in the interleaving.
  U2 : Alpha
  U2 at a = peerAlpha N2N_ChainSync hi at a ⊎ U3 at a
  -- The alphabet of peers 1 through 11 in the interleaving.
  U1 : Alpha
  U1 at a = peerAlpha N2N_KeepAlive lo at a ⊎ U2 at a

  -- The implementation tail starting at peer 11 offers only U11.
  ooI11 : OffersOnly U11 (LFserverA l lo)
  ooI11 = lfServer-OO l
  -- The implementation tail starting at peer 10 offers only U10.
  ooI10 : OffersOnly U10 (LFclientA l hi ⦀ (LFserverA l lo))
  ooI10 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lfClient-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI11)
  -- The implementation tail starting at peer 9 offers only U9.
  ooI9 : OffersOnly U9 (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))
  ooI9 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lnServer-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI10)
  -- The implementation tail starting at peer 8 offers only U8.
  ooI8 : OffersOnly U8 (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))))
  ooI8 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lnClient-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI9)
  -- The implementation tail starting at peer 7 offers only U7.
  ooI7 : OffersOnly U7 (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))))
  ooI7 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (tsServer-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI8)
  -- The implementation tail starting at peer 6 offers only U6.
  ooI6 : OffersOnly U6 (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))))))
  ooI6 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (tsClient-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI7)
  -- The implementation tail starting at peer 5 offers only U5.
  ooI5 : OffersOnly U5 (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))))))
  ooI5 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (bfServer-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI6)
  -- The implementation tail starting at peer 4 offers only U4.
  ooI4 : OffersOnly U4 (BFclientA l hi ⦀ (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))))))))
  ooI4 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (bfClient-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI5)
  -- The implementation tail starting at peer 3 offers only U3.
  ooI3 : OffersOnly U3 (CSserverA l lo ⦀ (BFclientA l hi ⦀ (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))))))))
  ooI3 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (csServer-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI4)
  -- The implementation tail starting at peer 2 offers only U2.
  ooI2 : OffersOnly U2 (CSclientA l hi ⦀ (CSserverA l lo ⦀ (BFclientA l hi ⦀ (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))))))))))
  ooI2 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (csClient-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI3)
  -- The implementation tail starting at peer 1 offers only U1.
  ooI1 : OffersOnly U1 (KAserverA l lo ⦀ (CSclientA l hi ⦀ (CSserverA l lo ⦀ (BFclientA l hi ⦀ (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))))))))))
  ooI1 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (kaServer-OO l))
                        (OffersOnly-mono (λ _ _ → inj₂) ooI2)

  -- The specification tail starting at peer 11 offers only U11.
  ooS11 : OffersOnly U11 (lfServerSpec l lo)
  ooS11 = lfServerSpec-OffersOnly l lo
  -- The specification tail starting at peer 10 offers only U10.
  ooS10 : OffersOnly U10 (lfClientSpec l hi ⦀ (lfServerSpec l lo))
  ooS10 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lfClientSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS11)
  -- The specification tail starting at peer 9 offers only U9.
  ooS9 : OffersOnly U9 (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))
  ooS9 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lnServerSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS10)
  -- The specification tail starting at peer 8 offers only U8.
  ooS8 : OffersOnly U8 (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))
  ooS8 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (lnClientSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS9)
  -- The specification tail starting at peer 7 offers only U7.
  ooS7 : OffersOnly U7 (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))))
  ooS7 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (tsServerSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS8)
  -- The specification tail starting at peer 6 offers only U6.
  ooS6 : OffersOnly U6 (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))))
  ooS6 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (tsClientSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS7)
  -- The specification tail starting at peer 5 offers only U5.
  ooS5 : OffersOnly U5 (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))))))
  ooS5 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (bfServerSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS6)
  -- The specification tail starting at peer 4 offers only U4.
  ooS4 : OffersOnly U4 (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))))))
  ooS4 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (bfClientSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS5)
  -- The specification tail starting at peer 3 offers only U3.
  ooS3 : OffersOnly U3 (csServerSpec l lo ⦀ (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))))))))
  ooS3 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (csServerSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS4)
  -- The specification tail starting at peer 2 offers only U2.
  ooS2 : OffersOnly U2 (csClientSpec l hi ⦀ (csServerSpec l lo ⦀ (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))))))))
  ooS2 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (csClientSpec-OffersOnly l hi))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS3)
  -- The specification tail starting at peer 1 offers only U1.
  ooS1 : OffersOnly U1 (kaServerSpec l lo ⦀ (csClientSpec l hi ⦀ (csServerSpec l lo ⦀ (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))))))))))
  ooS1 = OffersOnly-⦀ (OffersOnly-mono (λ _ _ → inj₁) (kaServerSpec-OffersOnly l lo))
                        (OffersOnly-mono (λ _ _ → inj₂) ooS2)

  -- The bundle bisim for the tail starting at peer 11.
  b11 : (LFserverA l lo) ≈DR (lfServerSpec l lo)
  b11 = lfServer≈DR l
  -- The bundle bisim for the tail starting at peer 10.
  b10 : (LFclientA l hi ⦀ (LFserverA l lo)) ≈DR (lfClientSpec l hi ⦀ (lfServerSpec l lo))
  b10 = cong-⦀ (sep-from-OffersOnly ∅ES (λ {at} {a} _ h t → peerAlpha-Disj (λ ()) at a h t) (lfClient-OO l) ooI11)
                (sep-from-OffersOnly ∅ES (λ {at} {a} _ h t → peerAlpha-Disj (λ ()) at a h t) (lfClientSpec-OffersOnly l hi) ooI11)
                (sep-from-OffersOnly ∅ES (λ {at} {a} _ h t → peerAlpha-Disj (λ ()) at a h t) (lfClientSpec-OffersOnly l hi) ooS11)
                (lfClient≈DR l) b11
  -- The bundle bisim for the tail starting at peer 9.
  b9 : (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))) ≈DR (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))
  b9 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (t)) → peerAlpha-Disj (λ ()) at a h t }) (lnServer-OO l) ooI10)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (t)) → peerAlpha-Disj (λ ()) at a h t }) (lnServerSpec-OffersOnly l lo) ooI10)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (t)) → peerAlpha-Disj (λ ()) at a h t }) (lnServerSpec-OffersOnly l lo) ooS10)
                (lnServer≈DR l) b10
  -- The bundle bisim for the tail starting at peer 8.
  b8 : (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))) ≈DR (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))
  b8 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (t))) → peerAlpha-Disj (λ ()) at a h t }) (lnClient-OO l) ooI9)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (t))) → peerAlpha-Disj (λ ()) at a h t }) (lnClientSpec-OffersOnly l hi) ooI9)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (t))) → peerAlpha-Disj (λ ()) at a h t }) (lnClientSpec-OffersOnly l hi) ooS9)
                (lnClient≈DR l) b9
  -- The bundle bisim for the tail starting at peer 7.
  b7 : (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))))) ≈DR (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))))
  b7 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (t)))) → peerAlpha-Disj (λ ()) at a h t }) (tsServer-OO l) ooI8)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (t)))) → peerAlpha-Disj (λ ()) at a h t }) (tsServerSpec-OffersOnly l lo) ooI8)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (t)))) → peerAlpha-Disj (λ ()) at a h t }) (tsServerSpec-OffersOnly l lo) ooS8)
                (tsServer≈DR l) b8
  -- The bundle bisim for the tail starting at peer 6.
  b6 : (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))))) ≈DR (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))))
  b6 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (t))))) → peerAlpha-Disj (λ ()) at a h t }) (tsClient-OO l) ooI7)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (t))))) → peerAlpha-Disj (λ ()) at a h t }) (tsClientSpec-OffersOnly l hi) ooI7)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (t))))) → peerAlpha-Disj (λ ()) at a h t }) (tsClientSpec-OffersOnly l hi) ooS7)
                (tsClient≈DR l) b7
  -- The bundle bisim for the tail starting at peer 5.
  b5 : (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))))))) ≈DR (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))))))
  b5 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))) → peerAlpha-Disj (λ ()) at a h t }) (bfServer-OO l) ooI6)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))) → peerAlpha-Disj (λ ()) at a h t }) (bfServerSpec-OffersOnly l lo) ooI6)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))) → peerAlpha-Disj (λ ()) at a h t }) (bfServerSpec-OffersOnly l lo) ooS6)
                (bfServer≈DR l) b6
  -- The bundle bisim for the tail starting at peer 4.
  b4 : (BFclientA l hi ⦀ (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))))))) ≈DR (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))))))
  b4 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))) → peerAlpha-Disj (λ ()) at a h t }) (bfClient-OO l) ooI5)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))) → peerAlpha-Disj (λ ()) at a h t }) (bfClientSpec-OffersOnly l hi) ooI5)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))) → peerAlpha-Disj (λ ()) at a h t }) (bfClientSpec-OffersOnly l hi) ooS5)
                (bfClient≈DR l) b5
  -- The bundle bisim for the tail starting at peer 3.
  b3 : (CSserverA l lo ⦀ (BFclientA l hi ⦀ (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))))))))) ≈DR (csServerSpec l lo ⦀ (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))))))))
  b3 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))) → peerAlpha-Disj (λ ()) at a h t }) (csServer-OO l) ooI4)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))) → peerAlpha-Disj (λ ()) at a h t }) (csServerSpec-OffersOnly l lo) ooI4)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))) → peerAlpha-Disj (λ ()) at a h t }) (csServerSpec-OffersOnly l lo) ooS4)
                (csServer≈DR l) b4
  -- The bundle bisim for the tail starting at peer 2.
  b2 : (CSclientA l hi ⦀ (CSserverA l lo ⦀ (BFclientA l hi ⦀ (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo)))))))))) ≈DR (csClientSpec l hi ⦀ (csServerSpec l lo ⦀ (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))))))))
  b2 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))) → peerAlpha-Disj (λ ()) at a h t }) (csClient-OO l) ooI3)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))) → peerAlpha-Disj (λ ()) at a h t }) (csClientSpec-OffersOnly l hi) ooI3)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))) → peerAlpha-Disj (λ ()) at a h t }) (csClientSpec-OffersOnly l hi) ooS3)
                (csClient≈DR l) b3
  -- The bundle bisim for the tail starting at peer 1.
  b1 : (KAserverA l lo ⦀ (CSclientA l hi ⦀ (CSserverA l lo ⦀ (BFclientA l hi ⦀ (BFserverA l lo ⦀ (TSclientA l hi ⦀ (TSserverA l lo ⦀ (LNclientA l hi ⦀ (LNserverA l lo ⦀ (LFclientA l hi ⦀ (LFserverA l lo))))))))))) ≈DR (kaServerSpec l lo ⦀ (csClientSpec l hi ⦀ (csServerSpec l lo ⦀ (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo)))))))))))
  b1 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaServer-OO l) ooI2)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaServerSpec-OffersOnly l lo) ooI2)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t)))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaServerSpec-OffersOnly l lo) ooS2)
                (kaServer≈DR l) b2
  -- The bundle bisim for the tail starting at peer 0.
  b0 : miniProtocols l hi lo ≈DR (kaClientSpec l hi ⦀ (kaServerSpec l lo ⦀ (csClientSpec l hi ⦀ (csServerSpec l lo ⦀ (bfClientSpec l hi ⦀ (bfServerSpec l lo ⦀ (tsClientSpec l hi ⦀ (tsServerSpec l lo ⦀ (lnClientSpec l hi ⦀ (lnServerSpec l lo ⦀ (lfClientSpec l hi ⦀ (lfServerSpec l lo))))))))))))
  b0 = cong-⦀ (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaClient-OO l) ooI1)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaClientSpec-OffersOnly l hi) ooI1)
                (sep-from-OffersOnly ∅ES (λ { {at} {a} _ h (inj₁ t) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₁ t)) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₁ t))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₁ t)))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ t)))))))))) → peerAlpha-Disj (λ ()) at a h t ; {at} {a} _ h (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (t))))))))))) → peerAlpha-Disj (λ ()) at a h t }) (kaClientSpec-OffersOnly l hi) ooS1)
                (kaClient≈DR l) b1

  -- the top-level composition with the driver (Sep via sep-R; driver leg refl)
  pipe≈DR : pipe l hi ≈DR pipeSpec l hi
  pipe≈DR = cong-Par⊤ apiES
              (sep-R (consume-OO-api l) (λ x → x) _)
              (sep-R (consume-OO-api l) (λ x → x) _)
              (sep-R (consume-OO-api l) (λ x → x) _)
              b0 (drbisim-refl _)

-- BD instance of the per-link pipeline bisim.
goalBD-proof : goalBD
goalBD-proof = pipe≈DR linkBD

-- CD instance of the per-link pipeline bisim.
goalCD-proof : goalCD
goalCD-proof = pipe≈DR linkCD
