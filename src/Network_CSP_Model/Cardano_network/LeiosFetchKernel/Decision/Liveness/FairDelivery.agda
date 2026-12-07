{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.FairDelivery where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Delivery
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-refl)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc)
open import Data.Product using (Σ-syntax; _,_; _×_)
open import Data.Unit using (tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Settlement signals a final iteration with no stored offers.
emptyDecision : Act
emptyDecision = decide (λ _ → just 9) (λ _ jobs → jobs) (λ _ → [])

-- Consume the final ready signal before repeating registrations.
afterDelivery : St
afterDelivery = runWord deliveredState (wake ∷ emptyDecision ∷ [])

-- The final empty iteration obeys A3 and R1.
after-delivery : CheckedRun 7 0 deliveredState (wake ∷ emptyDecision ∷ []) afterDelivery
after-delivery = next refl tt (next refl ((9 , refl , fit9) , ↭-refl) end)

-- After delivery, other peers churn forever while Q stays idle.
module DeliveredTail = ChurnTail afterDelivery refl (λ _ → refl) (λ _ → refl)

-- Every Q class is disabled at each churn cycle start after delivery.
delivered-tail-fair : Fairness 7 0 (DeliveredTail.loop 0)
delivered-tail-fair = DeliveredTail.churn-fair
  (λ k → pop-off k) (λ k → send-off k) (λ k → reply-off k)
  (λ k → disabled {s = DeliveredTail.S k} {C = ProcessBody 0 7} λ
    { .(processBody 0 7 ok) (ok , refl) → refl })
  (λ _ → refl)
  (λ k → disabled {s = DeliveredTail.S k} {C = Acquisition 7} λ
    { .(settleBody 0 7) (0 , refl) → refl
    ; .(settleBody (suc l) 7) (suc l , refl) → refl })
  where
  -- Q's queue stays empty.
  pop-off : ∀ k → machineStep (DeliveredTail.S k) (pop 0) ≡ nothing
  pop-off k rewrite DeliveredTail.C-q k = refl

  -- Q holds no request.
  send-off : ∀ k → machineStep (DeliveredTail.S k) (send 0) ≡ nothing
  send-off k rewrite DeliveredTail.C-q k = refl

  -- Q has nothing in flight.
  reply-off : ∀ k → machineStep (DeliveredTail.S k) (reply 0) ≡ nothing
  reply-off k rewrite DeliveredTail.C-q k = refl

-- Extend the positive finite delivery to an infinite execution.
delivered-tail : Trace ⊥ (Sys deliveredState)
delivered-tail = prepend after-delivery (DeliveredTail.loop 0)

-- The first settlement in the delivery word is the target acquisition.
delivery-hit : Any (AcqEb 7) deliveryWord
delivery-hit =
  there $ there $ there $ there $ there $ there $ there $ there $ here (0 , refl)

-- The positive control has a fair infinite extension that acquires point seven.
-- MODEL-LEVEL: This fair delivery accepts a synthetic three-byte EB under a five-byte cap.
pending-delivers-fair : Σ[ tr ∈ Trace ⊥ (Sys pendingState) ]
  Assume 7 0 tr × Fairness 7 0 tr × ◇ᵗ (atom (Fires (Acquisition 7))) tr
pending-delivers-fair =
  prepend delivery-allowed delivered-tail ,
  record
    { well-formed = delivery-well-formed
    ; on-prefix = prefix-allowed delivery-allowed delivered-tail
        (prefix-allowed after-delivery _ (DeliveredTail.allowed 0))
    } ,
  fair-with-prefix delivery-allowed delivered-tail
    (fair-with-prefix after-delivery _ delivered-tail-fair) ,
  prefix-acquires delivery-allowed delivered-tail delivery-hit
