{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.StoppedClient where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace
open import Data.Bool using (false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-refl)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc)
open import Data.Product using (_,_; _×_)
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The registered client can already have stopped before the original pending boundary.
failedHistory : List Act
failedHistory = register 0 ∷ stopClient 0 ∷ focus 7 ∷ offer7 ∷ []

-- Q remains registered with a stored offer even though its client stopped.
badPending : St
badPending = runWord s₀ failedHistory

-- The machine admits a stop before the theorem's trace starts.
failed-history-run : Run s₀ failedHistory badPending
failed-history-run =
  visibleStep refl (visibleStep refl (visibleStep refl (visibleStep refl stop)))

-- Despite the prior stop, this state satisfies the original pending condition.
bad-pending : PendingWithoutRunning 7 0 badPending
bad-pending = record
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

-- Wake, decision and publication all progress in the bad execution.
badWord : List Act
badWord = wake ∷ decide7 ∷ publish ∷ []

-- Publication has enqueued the target body, but pop is disabled.
badQueued : St
badQueued = runWord badPending badWord

-- All three steps obey the action conditions.
bad-prefix : CheckedRun 7 0 badPending badWord badQueued
bad-prefix =
  next refl tt $
  next refl ((9 , refl , fit9) , ↭-refl) $
  next refl tt end

-- After publication, other peers churn forever while the stopped client keeps the queued body.
module BadTail = ChurnTail badQueued refl (λ _ → refl) (λ _ → refl)

-- Construct the class fairness evidence after publication.
bad-tail-fair : Fairness 7 0 (BadTail.loop 0)
bad-tail-fair = BadTail.churn-fair
  (λ k → pop-off k) (λ k → send-off k) (λ k → reply-off k)
  (λ k → disabled {s = BadTail.S k} {C = ProcessBody 0 7} λ
    { .(processBody 0 7 ok) (ok , refl) → refl })
  (λ _ → refl)
  (λ k → disabled {s = BadTail.S k} {C = Acquisition 7} λ
    { .(settleBody 0 7) (0 , refl) → refl
    ; .(settleBody (suc l) 7) (suc l , refl) → refl })
  where
  -- Q cannot pop at a cycle start.
  pop-off : ∀ k → machineStep (BadTail.S k) (pop 0) ≡ nothing
  pop-off k rewrite BadTail.C-q k = refl

  -- Q cannot send at a cycle start.
  send-off : ∀ k → machineStep (BadTail.S k) (send 0) ≡ nothing
  send-off k rewrite BadTail.C-q k = refl

  -- Q cannot take a reply at a cycle start.
  reply-off : ∀ k → machineStep (BadTail.S k) (reply 0) ≡ nothing
  reply-off k rewrite BadTail.C-q k = refl

-- The counterexample is an actual infinite trace of the compiled kernel.
bad-trace : Trace ⊥ (Sys badPending)
bad-trace = prepend bad-prefix (BadTail.loop 0)

-- A1–A6, A9 and R1 hold on every prefix of the counterexample.
bad-assume : Assume 7 0 bad-trace
bad-assume = record
  { well-formed = refl
  ; on-prefix = prefix-allowed bad-prefix _ (BadTail.allowed 0)
  }

-- The counterexample is fair for every requested class.
bad-fair : Fairness 7 0 bad-trace
bad-fair = fair-with-prefix bad-prefix _ bad-tail-fair

-- No native acquisition appears in the counterexample.
bad-no-acquisition : ◇ᵗ (atom (Fires (Acquisition 7))) bad-trace → ⊥
bad-no-acquisition = prefix-no-acquisition bad-prefix _
  ((λ { (_ , ()) }) All.∷ (λ { (_ , ()) }) All.∷ (λ { (_ , ()) }) All.∷ All.[])
  (BadTail.no-acquisition 0)

-- The stopped client has the queued target body and cannot pop it.
failed-pending-pop-blocked : PeerMap.lookup 0 (clientUp badQueued) ≡ just false ×
  lookup′ 0 (queue badQueued) ≡ req 0 0 7 (Req₀.body 7 3 9) 3 ∷ [] ×
  machineStep badQueued (pop 0) ≡ nothing
failed-pending-pop-blocked = refl , refl , refl

-- Starting the trace with a stopped client refutes the original implication.
-- MODEL-LEVEL: The fair suffix retains Q's registration after client shutdown.
stopped-client-starves : AcquiredEbLiveWithoutRunning → ⊥
stopped-client-starves live =
  bad-no-acquisition (live (failedHistory , failed-history-run) bad-pending bad-trace bad-assume bad-fair)
