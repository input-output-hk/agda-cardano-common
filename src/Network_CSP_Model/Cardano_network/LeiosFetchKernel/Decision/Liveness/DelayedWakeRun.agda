{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeRun where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Delivery
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.FairDelivery
open import Data.Bool using (true)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-refl)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (_,_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (nothing)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches}
  using (WEnabled; enabledAt)

-- Peer one runs two mini-protocols under one lifetime and the first to end unregisters it.
-- Haskell: withLeiosFetchPeer LF/Kernel.hs:241-294
orphanWord : List Act
orphanWord = register 1 ∷ register 1 ∷ release 1 ∷ []

-- The pending boundary with peer one's still-running notify client orphaned.
waitingState : St
waitingState = runWord pendingState orphanWord

-- MODEL-LEVEL: the orphaned peer offers a fresh point at each false bit. The model's offer step
-- leaves the waiting state unchanged, but upstream has no schedule for arbitrarily many such
-- offers: the Notify client rejects a point the peer never announced (checkLeiosBlockOffer
-- LeiosNotify/Client/State.hs:234-250), and the diffusion layer demotes or closes a peer once
-- one of its mini-protocols ends (LF/Kernel.hs:595-600).
orphanOffer : ℕ → Act
orphanOffer i = offer 1 (100 + i) nothing (Offered.body 3)

-- The concrete waiting state, before the abstract boundary hides it.
private
  -- Point seven is still pending after peer one is orphaned.
  waiting-pending : Pending 7 0 waitingState
  waiting-pending = record
    { running-work = record
      { pending-work = record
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
        ; written-empty = refl
        ; idle-indices = record { body-peer-absent = λ (); body-index-absent = refl
          ; job-index-absent = λ _ → refl ; byte-index-absent = refl; drops-absent = λ () }
        }
      ; client-running = refl }
    ; client-healthy = refl
    }

  -- The successful resumption path ends here.
  resumed : St
  resumed = runWord waitingState (deliveryWord ++ (wake ∷ emptyDecision ∷ []))

-- After the resumed delivery, fresh lifetimes churn forever while Q stays idle.
module ResumeTail = ChurnTail resumed refl (λ _ → refl) (λ _ → refl)

-- Every Q class is disabled at each churn cycle start after the resumed delivery.
resume-tail-fair : Fairness 7 0 (ResumeTail.loop 0)
resume-tail-fair = ResumeTail.churn-fair
  (λ k → pop-off k) (λ k → send-off k) (λ k → reply-off k)
  (λ k → disabled {s = ResumeTail.S k} {C = ProcessBody 0 7} λ
    { .(processBody 0 7 ok) (ok , refl) → refl })
  (λ _ → refl)
  (λ k → disabled {s = ResumeTail.S k} {C = Acquisition 7} λ
    { .(settleBody 0 7) (0 , refl) → refl
    ; .(settleBody (suc l) 7) (suc l , refl) → refl })
  where
  -- Q's queue stays empty.
  pop-off : ∀ k → machineStep (ResumeTail.S k) (pop 0) ≡ nothing
  pop-off k rewrite ResumeTail.C-q k = refl

  -- Q holds no request.
  send-off : ∀ k → machineStep (ResumeTail.S k) (send 0) ≡ nothing
  send-off k rewrite ResumeTail.C-q k = refl

  -- Q has nothing in flight.
  reply-off : ∀ k → machineStep (ResumeTail.S k) (reply 0) ≡ nothing
  reply-off k rewrite ResumeTail.C-q k = refl

abstract
  -- The waiting boundary after i orphan offers; the offers leave it unchanged.
  waiting-at : ℕ → St
  waiting-at _ = waitingState

  -- The decision signal is consumed before the kernel takes its snapshot.
  woken-at : ℕ → St
  woken-at i = advance (waiting-at i) wake

  -- The finite resumption schedule after a true bit.
  resume-word : List Act
  resume-word = deliveryWord ++ (wake ∷ emptyDecision ∷ [])

  -- A false bit is one orphan offer, which re-signals an already set ready flag.
  wait-tick : ∀ i → MachineStep (waiting-at i) (orphanOffer i) (waiting-at (suc i))
  wait-tick i = refl

  -- A wake consumes its ready signal at once.
  woken-disables-wake : ∀ h → WEnabled (Exact wake) (Sys (woken-at h)) → ⊥
  woken-disables-wake h = exact-disabled {s = woken-at h} {a = wake} refl

  -- The successful path delivers the body and consumes the final decision signal.
  finish : ∀ h → CheckedRun 7 0 (waiting-at h) resume-word (ResumeTail.S 0)
  finish h =
    let woken = woken-at h
        decided = advance woken decide7
        published = advance decided publish
        popped = advance published (pop 0)
        sent = advance popped (send 0)
        replied = advance sent (reply 0)
        processed = advance replied (processBody 0 7 true)
        returned = advance processed (writeDone 0 7)
        settled = advance returned (settleBody 0 7)
        final-wake = advance settled wake
    in next {t = woken} refl tt $
       next {t = decided} refl ((9 , refl , fit9) , ↭-refl) $
       next {t = published} refl tt $
       next {t = popped} refl tt $
       next {t = sent} refl tt $
       next {t = replied} refl tt $
       next {t = processed} refl (λ _ → refl) $
       next {t = returned} refl tt $
       next {t = settled} refl tt $
       next {t = final-wake} refl tt $
       next {t = ResumeTail.S 0} refl ((9 , refl , fit9) , ↭-refl) end

  -- The fixed resumption schedule is followed by the fair churn loop.
  resume : ∀ h → Trace ⊥ (Sys (waiting-at h))
  resume h = prepend (finish h) (ResumeTail.loop 0)

  -- Every prefix of the successful path conforms to the trace assumptions.
  resume-allowed : ∀ h n → CheckedPrefix 7 0 n (waiting-at h) (resume h)
  resume-allowed h = prefix-allowed (finish h) _ (ResumeTail.allowed 0)

  -- All classes are fair once the resumption path is taken.
  resume-fair : ∀ h → Fairness 7 0 (resume h)
  resume-fair h = fair-with-prefix (finish h) _ resume-tail-fair

  -- The wake class fails continuous enabledness immediately after resumption.
  resume-breaks-wake : ∀ h → enabledAt (Exact wake) (resume h) 1 → ⊥
  resume-breaks-wake h = woken-disables-wake h

  -- The scanning trace starts at a reachable waiting boundary.
  initial-reachable : Reachable (waiting-at 0)
  initial-reachable = pendingWord ++ orphanWord ,
    visibleStep refl (visibleStep refl (visibleStep refl
    (visibleStep refl (visibleStep refl (visibleStep refl stop)))))

  -- The concrete starting boundary has neither queued work nor an unhealthy flag.
  initial-pending : Pending 7 0 (waiting-at 0)
  initial-pending = waiting-pending

  -- The parked client's classes stay disabled until the wake fires.
  no-decision : ∀ h → WEnabled Decision (Sys (waiting-at h)) → ⊥
  no-decision h = disabled {s = waiting-at h} {C = Decision} λ
    { .(decide fc pick order) (fc , pick , order , refl) → refl }

  -- A parked client cannot publish a batch before its decision.
  no-publish : ∀ h → WEnabled (Exact publish) (Sys (waiting-at h)) → ⊥
  no-publish h = exact-disabled {s = waiting-at h} {a = publish} refl

  -- The parked client's queue is empty.
  no-pop : ∀ h → WEnabled (Exact (pop 0)) (Sys (waiting-at h)) → ⊥
  no-pop h = exact-disabled {s = waiting-at h} {a = pop 0} refl

  -- The parked client has no held request.
  no-send : ∀ h → WEnabled (Exact (send 0)) (Sys (waiting-at h)) → ⊥
  no-send h = exact-disabled {s = waiting-at h} {a = send 0} refl

  -- The parked client has no in-flight request.
  no-reply : ∀ h → WEnabled (Exact (reply 0)) (Sys (waiting-at h)) → ⊥
  no-reply h = exact-disabled {s = waiting-at h} {a = reply 0} refl

  -- The parked client has no arrived request.
  no-process : ∀ h → WEnabled (ProcessBody 0 7) (Sys (waiting-at h)) → ⊥
  no-process h = disabled {s = waiting-at h} {C = ProcessBody 0 7} λ
    { .(processBody 0 7 ok) (ok , refl) → refl }

  -- The parked client has no write in progress.
  no-write : ∀ h → WEnabled (Exact (writeDone 0 7)) (Sys (waiting-at h)) → ⊥
  no-write h = exact-disabled {s = waiting-at h} {a = writeDone 0 7} refl

  -- No peer has a returned write in the parked state.
  no-settle : ∀ h → WEnabled (Acquisition 7) (Sys (waiting-at h)) → ⊥
  no-settle h = disabled {s = waiting-at h} {C = Acquisition 7} λ
    { .(settleBody zero 7) (zero , refl) → refl
    ; .(settleBody (suc l) 7) (suc l , refl) → refl }

  -- The Markov control uses the original continuous-enabledness premise.
  resume-weak-fair : ∀ h → WeakFairness 7 0 (resume h)
  resume-weak-fair h = record
    { fair-wake = FairW⇒Fair (FairClasses.fair-wake (resume-fair h))
    ; fair-decide = FairW⇒Fair (FairClasses.fair-decide (resume-fair h))
    ; fair-publish = FairW⇒Fair (FairClasses.fair-publish (resume-fair h))
    ; fair-pop = FairW⇒Fair (FairClasses.fair-pop (resume-fair h))
    ; fair-send = FairW⇒Fair (FairClasses.fair-send (resume-fair h))
    ; fair-reply = FairW⇒Fair (FairClasses.fair-reply (resume-fair h))
    ; fair-process = FairW⇒Fair (FairClasses.fair-process (resume-fair h))
    ; fair-write = FairW⇒Fair (FairClasses.fair-write (resume-fair h))
    ; fair-settle = FairW⇒Fair (FairClasses.fair-settle (resume-fair h))
    }
