{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingWriteHistory where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Concrete
open import Data.Bool using (true)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  -- Point six's offer has the LeiosNotify shape: a three-byte body and no bound.
  -- Haskell: leiosNotifyClient/MsgLeiosBlockOffer N/Network/NodeToNode/LeiosNotify.hs:149-153
  offer6 : Act
  offer6 = offer 0 6 nothing (Offered.body 3)

  -- Walk the only offer in the preceding decision, with a nine-byte forecast bound.
  -- Haskell: forecastEbBounds LF/Kernel.hs:564; eEbBounds LF/Decision.hs:1041-1043
  decide6 : Act
  decide6 = decide (λ _ → just 9) (λ _ jobs → jobs)
    (λ { 0 → (6 , nothing , Offered.body 3) ∷ [] ; _ → [] })

-- A returned write survives pruning while its callback awaits settlement.
pending-write-history : List Act
pending-write-history =
  register 0 ∷ focus 6 ∷ offer6 ∷ wake ∷ decide6 ∷ publish ∷ pop 0 ∷ send 0 ∷
  reply 0 ∷ processBody 0 6 true ∷ writeDone 0 6 ∷ prune 7 ∷ sweepOffers ∷
  focus 7 ∷ offer7 ∷ []

-- The next point is offered after the returned write for point six.
pendingWriteState : St
pendingWriteState = runWord s₀ pending-write-history

-- The completed but unsettled write is reachable from the initial state.
pending-write-history-run : Run s₀ pending-write-history pendingWriteState
pending-write-history-run =
  visibleStep refl $ visibleStep refl $ visibleStep refl $ visibleStep refl $
  visibleStep refl $ visibleStep refl $ visibleStep refl $ visibleStep refl $
  visibleStep refl $ visibleStep refl $ visibleStep refl $ visibleStep refl $
  visibleStep refl $ visibleStep refl $ visibleStep refl stop

-- Point seven is pending and both lifetime health flags permit progress.
pending-write-pending : PendingWithoutWritten 7 0 pendingWriteState
pending-write-pending = record
  { work = record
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
  ; idle-indices = record { body-peer-absent = λ (); body-index-absent = refl; job-index-absent = λ _ → refl
             ; byte-index-absent = refl; drops-absent = λ () }
  ; client-running = refl
  ; client-healthy = refl
  }

-- The returned callback for point six occupies its own slot outside the FIFOs.
pending-write-token : PeerMap.lookup 0 (written pendingWriteState) ≡
  just (req 0 0 6 (Req₀.body 6 3 9) 3 , [])
pending-write-token = refl
