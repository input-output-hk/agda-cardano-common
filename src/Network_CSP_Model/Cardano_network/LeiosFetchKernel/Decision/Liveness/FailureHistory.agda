{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.FailureHistory where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Concrete
open import Data.Bool using (false; true)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_; _×_)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  -- Point six's offer has the LeiosNotify shape: the peer claims two bytes and gives no bound.
  -- Haskell: leiosNotifyClient/MsgLeiosBlockOffer N/Network/NodeToNode/LeiosNotify.hs:149-153;
  -- Haskell: checkLeiosBlockOffer C/MiniProtocol/LeiosNotify/Client/State.hs:234-250
  offer6 : Act
  offer6 = offer 0 6 nothing (Offered.body 2)

  -- The earlier decision walks point six's offer with a two-byte forecast bound.
  -- Haskell: forecastEbBounds LF/Kernel.hs:564; eEbBounds LF/Decision.hs:1041-1043
  decide6 : Act
  decide6 = decide (λ _ → just 2) (λ _ jobs → jobs)
    (λ { 0 → (6 , nothing , Offered.body 2) ∷ [] ; _ → [] })

-- The peer serves three bytes for point six; the rejected reply precedes focus and the first offer for point seven.
failureHistory : List Act
failureHistory =
  register 0 ∷ focus 6 ∷ offer6 ∷ wake ∷ decide6 ∷ publish ∷ pop 0 ∷ send 0 ∷
  reply 0 ∷ processBody 0 6 false ∷ focus 7 ∷ offer7 ∷ []

-- The rejection retires the old request and leaves the client awaiting failure.
failurePending : St
failurePending = runWord s₀ failureHistory

-- Every action in the prehistory is a valid machine step from the initial state.
failure-history-run : Run s₀ failureHistory failurePending
failure-history-run =
  visibleStep refl (visibleStep refl (visibleStep refl (visibleStep refl
  (visibleStep refl (visibleStep refl (visibleStep refl (visibleStep refl
  (visibleStep refl (visibleStep refl (visibleStep refl (visibleStep refl stop)))))))))))

-- The target meets the running-client condition after the earlier rejection.
failure-pending : PendingWithoutFailure 7 0 failurePending
failure-pending = record
  { pending-work = record
    { idle-indices = record { body-peer-absent = λ (); body-index-absent = refl; job-index-absent = λ _ → refl
             ; byte-index-absent = refl; drops-absent = λ () }
    ; written-empty = refl
    ; work = record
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
    } }
  ; client-running = refl
  }

-- The running client has no pending write token but retains the failure flag.
failure-pending-flags : PeerMap.lookup 0 (clientUp failurePending) ≡ just true ×
  PeerMap.lookup 0 (written failurePending) ≡ nothing ×
  PeerMap.lookup 0 (failing failurePending) ≡ just true
failure-pending-flags = refl , refl , refl
