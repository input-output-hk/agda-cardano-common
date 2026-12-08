{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.FailingClient where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.FailureHistory
open import Data.Bool using (true)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-refl)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc)
open import Data.Product using (_,_; _×_)
open import Data.Unit using (tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Wake, decision and publication all progress in the failing-client execution.
failingWord : List Act
failingWord = wake ∷ decide7 ∷ publish ∷ []

-- Publication has enqueued the target body, but pop is disabled.
failingQueued : St
failingQueued = runWord failurePending failingWord

-- All three steps obey the action conditions.
failing-prefix : CheckedRun 7 0 failurePending failingWord failingQueued
failing-prefix =
  next refl tt $
  next refl ((9 , refl , fit9) , ↭-refl) $
  next refl tt end

-- After publication, other peers churn forever while the failing client keeps the queued body.
module FailingTail = ChurnTail failingQueued refl (λ _ → refl) (λ _ → refl)

-- Construct the class fairness evidence after publication.
failing-tail-fair : Fairness 7 0 (FailingTail.loop 0)
failing-tail-fair = FailingTail.churn-fair
  (λ k → pop-off k) (λ k → send-off k) (λ k → reply-off k)
  (λ k → disabled {s = FailingTail.S k} {C = ProcessBody 0 7} λ
    { .(processBody 0 7 ok) (ok , refl) → refl })
  (λ _ → refl)
  (λ k → disabled {s = FailingTail.S k} {C = Acquisition 7} λ
    { .(settleBody 0 7) (0 , refl) → refl
    ; .(settleBody (suc l) 7) (suc l , refl) → refl })
  where
  -- Q cannot pop at a cycle start.
  pop-off : ∀ k → machineStep (FailingTail.S k) (pop 0) ≡ nothing
  pop-off k rewrite FailingTail.C-q k = refl

  -- Q cannot send at a cycle start.
  send-off : ∀ k → machineStep (FailingTail.S k) (send 0) ≡ nothing
  send-off k rewrite FailingTail.C-q k = refl

  -- Q cannot take a reply at a cycle start.
  reply-off : ∀ k → machineStep (FailingTail.S k) (reply 0) ≡ nothing
  reply-off k rewrite FailingTail.C-q k = refl

-- The counterexample is an actual infinite trace of the compiled kernel.
failing-trace : Trace ⊥ (Sys failurePending)
failing-trace = prepend failing-prefix (FailingTail.loop 0)

-- A1–A6, A9 and R1 hold on every prefix of the counterexample.
failing-assume : Assume 7 0 failing-trace
failing-assume = record
  { well-formed = refl
  ; on-prefix = prefix-allowed failing-prefix _ (FailingTail.allowed 0)
  }

-- The counterexample is fair for every requested class.
failing-fair : Fairness 7 0 failing-trace
failing-fair = fair-with-prefix failing-prefix _ failing-tail-fair

-- No native acquisition appears in the counterexample.
failing-no-acquisition : ◇ᵗ (atom (Fires (Acquisition 7))) failing-trace → ⊥
failing-no-acquisition = prefix-no-acquisition failing-prefix _
  ((λ { (_ , ()) }) All.∷ (λ { (_ , ()) }) All.∷ (λ { (_ , ()) }) All.∷ All.[])
  (FailingTail.no-acquisition 0)

-- The new request is queued at the running client, whose failure flag disables pop.
failing-client-pop-blocked : PeerMap.lookup 0 (clientUp failingQueued) ≡ just true ×
  PeerMap.lookup 0 (failing failingQueued) ≡ just true ×
  lookup′ 0 (queue failingQueued) ≡ req 1 0 7 (Req₀.body 7 3 9) 3 ∷ [] ×
  machineStep failingQueued (pop 0) ≡ nothing
failing-client-pop-blocked = refl , refl , refl , refl

-- MODEL-LEVEL control: a prior rejection refutes the implication even when the client starts running.
-- Upstream the failing receiver throws (Client/Replies.hs:337-353: BodyTooBig and
-- ExnLeiosBlockWrongSize) and the connection is torn down; assumption A2 excludes
-- that teardown, so Q cannot deliver P either way. This is not an upstream execution.
failing-client-starves : AcquiredEbLiveWithoutFailure → ⊥
failing-client-starves live =
  failing-no-acquisition
    (live (failureHistory , failure-history-run) failure-pending
      failing-trace failing-assume failing-fair)
