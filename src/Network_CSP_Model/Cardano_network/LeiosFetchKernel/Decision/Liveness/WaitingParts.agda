{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.WaitingParts where

open import Data.Bool using (Bool)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; foldl)
open import Data.List.Relation.Binary.Sublist.Propositional as Sub using (_⊆_)
import Data.List.Properties as Listₚ
open import Data.Nat using (ℕ)
open import Data.Maybe using (just; nothing)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (does; yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Conservation as Conservation
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts using (conservation-lemma)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts

-- Reuse Conservation's verified FIFO movement facts for request-point coherence.
module FIFO
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

  open MachineParts.Parts Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  module ConservationFacts = Conservation.Guarantees Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize

  -- Select the tokens owned by the named peer.
  owned : Peer → Req → Bool
  owned l r = does (l ≟ᵖ owner r)

  -- The waiting stream starts with arrived tokens and ends in the unpublished batch.
  waiting : Peer → St → List Req
  waiting l s = lookup′ l (arrived s) ++
    (lookup′ l (inflight s) ++ (lookup′ l (held s) ++
      (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s))))

  -- Publication changes only the location of a suffix of waiting requests.
  publish-waiting : ∀ s k →
    waiting k (record s { queue = foldl (λ table r → enqueue (owner r) r table) (queue s) (toPublish s)
                        ; toPublish = [] }) ≡ waiting k s
  publish-waiting = conservation-lemma ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "publish-waiting" ∷ []) ConservationFacts.bounded St

  -- Popping puts the current queue head in the empty held slot.
  pop-waiting : ∀ s l r rest →
    lookup′ l (held s) ≡ [] → lookup′ l (queue s) ≡ r ∷ rest →
    ∀ k → waiting k (record s { queue = PeerMap.insert l rest (queue s)
                              ; held = PeerMap.insert l (r ∷ []) (held s) }) ≡ waiting k s
  pop-waiting s l r rest held-eq queue-eq k with l ≟ᵖ k
  ... | yes refl rewrite held-eq | queue-eq = refl
  ... | no ne = refl

  -- Sending moves the held head to the end of the in-flight FIFO.
  send-waiting : ∀ s l r → lookup′ l (held s) ≡ r ∷ [] →
    ∀ k → waiting k (record s { held = PeerMap.delete l (held s)
                             ; inflight = enqueue l r (inflight s) }) ≡ waiting k s
  send-waiting s l r held-eq k with l ≟ᵖ k
  ... | yes refl rewrite held-eq with PeerMap.lookup l (inflight s)
  ...   | nothing = refl
  ...   | just rs = cong (lookup′ l (arrived s) ++_)
    (Listₚ.++-assoc rs (r ∷ []) (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s)))
  send-waiting s l r held-eq k | no ne = refl

  -- Receiving moves the in-flight head to the end of the arrived FIFO.
  reply-waiting : ∀ s l r rest → lookup′ l (inflight s) ≡ r ∷ rest →
    ∀ k → waiting k (record s { inflight = PeerMap.insert l rest (inflight s)
                             ; arrived = enqueue l r (arrived s) }) ≡ waiting k s
  reply-waiting s l r rest head-eq k with l ≟ᵖ k
  ... | yes refl rewrite head-eq with PeerMap.lookup l (arrived s)
  ...   | nothing = refl
  ...   | just rs = Listₚ.++-assoc rs (r ∷ [])
      (rest ++ (lookup′ l (held s) ++ (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s))))
  reply-waiting s l r rest head-eq k | no ne = refl

  -- Deleting any one contiguous FIFO stage leaves an ordered subsequence.
  drop-stage : ∀ (prefix removed suffix : List Req) → prefix ++ suffix Sub.⊆ prefix ++ removed ++ suffix
  drop-stage [] [] suffix = Sub.⊆-refl
  drop-stage [] (r ∷ rs) suffix = Sub._∷ʳ_ r (drop-stage [] rs suffix)
  drop-stage (r ∷ rs) removed suffix = Sub._∷_ refl (drop-stage rs removed suffix)

  -- Stopping discards the in-flight stage while preserving its charged ghost records.
  stop-waiting : ∀ s l k → waiting k
    (record s { inflight = PeerMap.delete l (inflight s) }) ⊆ waiting k s
  stop-waiting s l k with l ≟ᵖ k
  ... | yes refl = drop-stage (lookup′ l (arrived s)) (lookup′ l (inflight s))
      (lookup′ l (held s) ++ (lookup′ l (queue s) ++ filterᵇ (owned l) (toPublish s)))
  ... | no ne = Sub.⊆-refl

  -- Failure drops all three client-side waiting stages for the failed lifetime.
  fail-waiting : ∀ s l k → waiting k
    (record s { arrived = PeerMap.delete l (arrived s) ; inflight = PeerMap.delete l (inflight s)
              ; held = PeerMap.delete l (held s) }) ⊆ waiting k s
  fail-waiting s l k with l ≟ᵖ k
  ... | yes refl = Sub.⊆-trans
      (drop-stage [] (lookup′ l (held s)) _)
      (Sub.⊆-trans
        (drop-stage [] (lookup′ l (inflight s)) _)
        (drop-stage [] (lookup′ l (arrived s)) _))
  ... | no ne = Sub.⊆-refl

  -- Retirement only discards a scheduler token.
  retire-waiting-sub : ∀ s l r rs o →
    lookup′ l (arrived s) ≡ r ∷ rs →
    ∀ k → waiting k (retire l r rs o s) ⊆ waiting k s
  retire-waiting-sub = conservation-lemma ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "body-preserves" ∷ "retire-preserves" ∷ "retire-waiting-sub" ∷ []) ConservationFacts.bounded St

  -- Four preserved prefixes preserve the waiting list when its suffix changes.
  waiting-append : ∀ l s rs →
    waiting l (record s { toPublish = toPublish s ++ rs }) ≡ waiting l s ++ filterᵇ (owned l) rs
  waiting-append = conservation-lemma ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "assignAll-preserves" ∷ "mint-preserves" ∷ "waiting-append" ∷ []) ConservationFacts.bounded St

  -- The queue suffix added by publication consists exactly of that owner's batch entries.
  published-fifo : ∀ k m batch →
    lookup′ k (foldl (λ table r → enqueue (owner r) r table) m batch) ≡
    lookup′ k m ++ filterᵇ (owned k) batch
  published-fifo = conservation-lemma
    ("reachable" ∷ "run-invariant" ∷ "step-preserves-invariant" ∷ "publish-waiting" ∷ "published-fifo" ∷ [])
    ConservationFacts.bounded St
