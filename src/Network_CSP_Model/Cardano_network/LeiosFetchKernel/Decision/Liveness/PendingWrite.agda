{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingWrite where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingWriteHistory
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-refl)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (suc)
open import Data.Product using (Σ-syntax; _,_; _×_)
open import Data.Unit using (tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The new body is charged, queued, popped and sent at the node's pipelining depth of 150.
pending-write-word : List Act
pending-write-word = wake ∷ decide7 ∷ publish ∷ pop 0 ∷ send 0 ∷ []

-- Point seven's request is in flight while the older callback occupies the written slot.
pendingWriteSent : St
pendingWriteSent = runWord pendingWriteState pending-write-word

-- Every step from the pending boundary satisfies the action restrictions.
pending-write-prefix : CheckedRun 7 0 pendingWriteState pending-write-word pendingWriteSent
pending-write-prefix =
  next refl tt $
  next refl ((9 , refl , fit9) , ↭-refl) $
  next refl tt $
  next refl tt $
  next refl tt end

-- Send has capacity at depth 150, but the occupied written slot blocks P's reply.
-- Haskell: processLeiosBlock LF/Client/Replies.hs:316-321
pending-write-reply-blocked :
  PeerMap.lookup 0 (written pendingWriteSent) ≡ just (req 0 0 6 (Req₀.body 6 3 9) 3 , []) ×
  lookup′ 0 (inflight pendingWriteSent) ≡ req 1 0 7 (Req₀.body 7 3 9) 3 ∷ [] ×
  machineStep pendingWriteSent (reply 0) ≡ nothing
pending-write-reply-blocked = refl , refl , refl

-- Completing the older point's callback frees the written slot, so the reply can proceed.
pending-write-can-unblock : Σ[ t ∈ St ] Σ[ u ∈ St ]
  (MachineStep pendingWriteSent (settleExtra 0 6) t × MachineStep t (reply 0) u)
pending-write-can-unblock =
  advance pendingWriteSent (settleExtra 0 6) ,
  advance (advance pendingWriteSent (settleExtra 0 6)) (reply 0) , refl , refl

-- After the send, other peers churn forever while the old callback and P's request stay put.
module PendingWriteTail = ChurnTail pendingWriteSent refl (λ _ → refl) (λ _ → refl)

-- None of the requested classes includes the older point's remaining callback.
pending-write-tail-fair : Fairness 7 0 (PendingWriteTail.loop 0)
pending-write-tail-fair = PendingWriteTail.churn-fair
  (λ k → pop-off k) (λ k → send-off k) (λ k → reply-off k)
  (λ k → disabled {s = PendingWriteTail.S k} {C = ProcessBody 0 7} λ
    { .(processBody 0 7 ok) (ok , refl) → refl })
  (λ _ → refl)
  (λ k → disabled {s = PendingWriteTail.S k} {C = Acquisition 7} λ
    { .(settleBody 0 7) (0 , refl) → refl
    ; .(settleBody (suc l) 7) (suc l , refl) → refl })
  where
  -- Q has nothing queued at a cycle start.
  pop-off : ∀ k → machineStep (PendingWriteTail.S k) (pop 0) ≡ nothing
  pop-off k rewrite PendingWriteTail.C-q k = refl

  -- Q has nothing held at a cycle start.
  send-off : ∀ k → machineStep (PendingWriteTail.S k) (send 0) ≡ nothing
  send-off k rewrite PendingWriteTail.C-q k = refl

  -- The written slot blocks Q's reply at a cycle start.
  reply-off : ∀ k → machineStep (PendingWriteTail.S k) (reply 0) ≡ nothing
  reply-off k rewrite PendingWriteTail.C-q k = refl

-- The blocked execution has infinitely many visible frames.
pending-write-trace : Trace ⊥ (Sys pendingWriteState)
pending-write-trace = prepend pending-write-prefix (PendingWriteTail.loop 0)

-- The checked prefix and registration loop satisfy all trace assumptions.
pending-write-assume : Assume 7 0 pending-write-trace
pending-write-assume = record
  { well-formed = refl
  ; on-prefix = prefix-allowed pending-write-prefix _ (PendingWriteTail.allowed 0)
  }

-- Fairness on the loop also gives fairness from the pending boundary.
pending-write-fair : Fairness 7 0 pending-write-trace
pending-write-fair =
  fair-with-prefix pending-write-prefix _ pending-write-tail-fair

-- The new point never settles on this trace.
pending-write-no-acquisition :
  ◇ᵗ (atom (Fires (Acquisition 7))) pending-write-trace → ⊥
pending-write-no-acquisition = prefix-no-acquisition pending-write-prefix _
  ((λ { (_ , ()) }) All.∷ (λ { (_ , ()) }) All.∷ (λ { (_ , ()) }) All.∷
    (λ { (_ , ()) }) All.∷ (λ { (_ , ()) }) All.∷ All.[])
  (PendingWriteTail.no-acquisition 0)

-- The old callback can starve acquisition with both client health flags satisfied.
-- MODEL-LEVEL: The written slot holds a synthetic three-byte body under a five-byte cap.
pending-write-starves : AcquiredEbLiveWithoutWritten → ⊥
pending-write-starves live =
  pending-write-no-acquisition
    (live (pending-write-history , pending-write-history-run) pending-write-pending
      pending-write-trace pending-write-assume pending-write-fair)
