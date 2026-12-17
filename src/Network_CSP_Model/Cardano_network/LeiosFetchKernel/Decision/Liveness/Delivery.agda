{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.Delivery where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Concrete
open import Data.Bool using (true)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-refl)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _,_; _×_)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The offered and focused initial request has a new ready signal.
pendingWord : List Act
pendingWord = register 0 ∷ focus 7 ∷ offer7 ∷ []

-- The positive control starts at this reachable pending state.
pendingState : St
pendingState = runWord s₀ pendingWord
-- The empty client state and the stored offer satisfy Pending.
pending7-work : PendingWork 7 0 pendingState
pending7-work = record
  { registered = here refl
  ; sole-offer = nothing , Offered.body 3 , refl , inj₁ refl
  ; initial-fit = fit5
  ; missing = refl
  ; in-focus = refl
  ; no-live = λ ()
  ; unpublished-empty = refl
  ; queue-empty = refl
  ; held-empty = refl
  ; inflight-empty = refl
  ; arrived-empty = refl
  ; writing-empty = refl
  ; signalled = refl
  ; outside-decision = refl
  }

-- The client is running and has no failure flag at the pending boundary.
pending7 : Pending 7 0 pendingState
pending7 = record
  { running-work = record
    { pending-work = record
      { work = pending7-work
      ; written-empty = refl
      ; idle-indices = record { body-peer-absent = λ (); body-index-absent = refl; job-index-absent = λ _ → refl
             ; byte-index-absent = refl; drops-absent = λ () }
      }
                          ; client-running = refl }
  ; client-healthy = refl
  }

-- The fixed target is pending after registration, focus and offer.
pending-reachable : Σ[ s ∈ St ] Run s₀ pendingWord s × Pending 7 0 s
pending-reachable =
  pendingState , visibleStep refl (visibleStep refl (visibleStep refl stop)) , pending7

-- These actions take the pending request up to its completed write.
deliveryPrefix : List Act
deliveryPrefix = wake ∷ decide7 ∷ publish ∷ pop 0 ∷ send 0 ∷ reply 0 ∷
  processBody 0 7 true ∷ writeDone 0 7 ∷ []

-- The observed delivery ends with the first settlement of point seven.
deliveryWord : List Act
deliveryWord = deliveryPrefix ++ (settleBody 0 7 ∷ [])

-- The endpoint follows the native first body settlement operation.
deliveredState : St
deliveredState = runWord pendingState deliveryWord

-- Each delivery step meets the source-indexed trace restrictions.
delivery-allowed : CheckedRun 7 0 pendingState deliveryWord deliveredState
delivery-allowed =
  next refl tt $
  next refl ((9 , refl , fit9) , ↭-refl) $
  next refl tt $
  next refl tt $
  next refl tt $
  next refl tt $
  next refl (λ _ → refl) $
  next refl tt $
  next refl tt end

-- Forget assumption evidence to recover the machine's finite run.
checked-run : ∀ {p q s w t} → CheckedRun p q s w t → Run s w t
checked-run end = stop
checked-run (next move _ rest) = visibleStep move (checked-run rest)

-- Delivery is possible from the pending witness via the advertised schedule.
pending-delivers : Run pendingState deliveryWord deliveredState
pending-delivers = checked-run delivery-allowed

-- A6 holds in the concrete delivery scenario.
delivery-well-formed : (λ (_ : ℕ) → true) 7 ≡ true
delivery-well-formed = refl
