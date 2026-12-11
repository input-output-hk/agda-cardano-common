{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.StaleIndex where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Concrete
open import Data.Bool using (true)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (just; nothing)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Data.Product using (_,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  -- A closed schedule certificate reduces to the unit type at its valid endpoint.
  Valid : St → List Act → Set
  Valid s [] = ⊤
  Valid s (a ∷ as) with machineStep s a
  ... | nothing = ⊥
  ... | just t = Valid t as

  -- Convert the computed certificate into a native operational run.
  certify : ∀ s w → Valid s w → Run s w (runWord s w)
  certify s [] _ = stop
  certify s (a ∷ as) ok with machineStep s a in move
  ... | nothing = case-empty ok
    where
    -- A disabled transition cannot carry a certificate.
    case-empty : ⊥ → Run s (a ∷ as) (runWord s as)
    case-empty ()
  ... | just t = visibleStep move (certify t as ok)

  -- Concatenate two finite runs.
  run-++ : ∀ {s w t v u} → Run s w t → Run t v u → Run s (w ++ v) u
  run-++ stop later = later
  run-++ (internal () _) _
  run-++ (visibleStep first rest) later = visibleStep first (run-++ rest later)

  -- LeiosNotify offers point one's three-byte body without a bound.
  -- Haskell: leiosNotifyClient/MsgLeiosBlockOffer N/Network/NodeToNode/LeiosNotify.hs:149-153
  notifyOffer1 : Act
  notifyOffer1 = offer 0 1 nothing (Offered.body 3)

  -- A CertRB header offers point zero's body and closure at the announcement's declared size, zero.
  -- Haskell: recordLeiosCertOffer LF/Kernel.hs:337-353
  certOffer0 : Act
  certOffer0 = offer 0 0 (just 9) (Offered.bodyAndClosure 0)

  -- Charge the positive body first, then the zero-declared body. Upstream order: both points
  -- can sit in the low-priority (stale) tier while still tracked, and that tier is walked by
  -- descending slot, so point one precedes point zero.
  -- Haskell: fetchPriorityTiers LF/Decision.hs:869-880
  assign-both : Act
  assign-both = decide (λ _ → just 9) (λ _ jobs → jobs)
    (λ _ → (1 , nothing , Offered.body 3) ∷ (0 , just 9 , Offered.bodyAndClosure 0) ∷ [])

  -- The three-byte refund removes the balance entry before point zero's reply is refunded.
  history : List Act
  history =
    register 0 ∷ focus 1 ∷ focus 0 ∷ notifyOffer1 ∷ certOffer0 ∷
    wake ∷ assign-both ∷ publish ∷ pop 0 ∷ send 0 ∷ reply 0 ∷
    processBody 0 1 true ∷ writeDone 0 1 ∷ settleBody 0 1 ∷
    pop 0 ∷ send 0 ∷ reply 0 ∷ processBody 0 0 true ∷ []

  -- Q's receiver writes and settles the nonempty body, then the size check marks Q failing.
  -- Haskell: processLeiosBlock LF/Client/Replies.hs:343-353
  teardown : List Act
  teardown = writeDone 0 0 ∷ settleBody 0 0 ∷ fail 0 ∷ []

-- At this boundary the reply for point zero has retired and its write is in progress.
stale-index-state : St
stale-index-state = runWord s₀ history

-- MODEL-LEVEL: The positive reply uses the synthetic EB and cap from Concrete.
stale-index-reachable : Reachable stale-index-state
stale-index-reachable = history , certify s₀ history tt

-- Both live requests retired, leaving neither a live charge nor a byte-map entry.
stale-index-no-charge : live stale-index-state ≡ [] ×
  PeerMap.lookup 0 (requestedBytes (out stale-index-state)) ≡ nothing
stale-index-no-charge = refl , refl

-- Both body indices still claim that Q has a request for point zero.
stale-index-body : 0 ∈ PointMap.findWithDefault [] 0 (requestedEbPeers (out stale-index-state)) ×
  PeerMap.lookup 0 (requestedEbsPerPeer (out stale-index-state)) ≡ just (0 ∷ [])
stale-index-body = here refl , refl

-- Inside the window, Q is writing point zero's body, and a re-offer by Q is skipped.
stale-index-skips : ∀ fc pick →
  lookup′ 0 (writing stale-index-state) ≡ req 1 0 0 (Req₀.body 0 0 9) 0 ∷ [] ×
  PointMap.lookup 0 (ebState (out stale-index-state)) ≡ just noBody ×
  proj₁ (proj₂ (assignPeer 0 ((0 , just 9 , Offered.bodyAndClosure 0) ∷ []) fc pick
    (out stale-index-state))) ≡ []
stale-index-skips _ _ = refl , refl , refl

-- The window closes: settlement acquires point zero, the size mismatch fails Q, and teardown clears the indices.
stale-index-window-closes : Reachable (runWord stale-index-state teardown) ×
  PointMap.lookup 0 (ebState (out (runWord stale-index-state (writeDone 0 0 ∷ settleBody 0 0 ∷ [])))) ≡
    just (bodyAcquired []) ×
  PeerMap.lookup 0 (failing (runWord stale-index-state (writeDone 0 0 ∷ settleBody 0 0 ∷ []))) ≡ just true ×
  PointMap.lookup 0 (requestedEbPeers (out (runWord stale-index-state teardown))) ≡ nothing
stale-index-window-closes =
  (history ++ teardown , run-++ (certify s₀ history tt) (certify stale-index-state teardown tt)) ,
  refl , refl , refl

-- Bulk removal can clear the stale membership even after the byte entry is gone.
stale-index-cleared-on-removal :
  PointMap.lookup 0 (requestedEbPeers (removePeerFromOutstanding 0 (out stale-index-state))) ≡ nothing
stale-index-cleared-on-removal = refl
