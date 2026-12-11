{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.Publication where

open import Data.Bool using (Bool; false; true; _∨_; if_then_else_; T?)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_; foldl)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as Membership
open import Data.Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ)
open import Data.Sum using (inj₁)
import Data.Unit
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.BatchPersistence as BatchPersistence
import Cardano_network.LeiosFetchKernel.Decision.Liveness.CheckedProgress as CheckedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.EnabledStages as EnabledStages
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WaitingParts as WaitingParts

-- S2 moves a charged request from the held publication batch to its owner's queue.
module Stage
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
  open BatchPersistence.Batch Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (stays-unpublished)
  open EnabledStages Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (publish-enabled)
  module Scan = CheckedProgress Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open WaitingParts.FIFO Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (owned; published-fifo)
  open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
    using (LTLᵗ; ◇ᵗ-later)
  open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches}
    using (WEnabled)

  private
    -- Inspect the exact publication class at a native action.
    publishing? : ∀ a → Dec (a ≡ publish)
    publishing? publish = yes refl
    publishing? (register _) = no λ ()
    publishing? (release _) = no λ ()
    publishing? (exitLater _) = no λ ()
    publishing? (stopClient _) = no λ ()
    publishing? (offer _ _ _ _) = no λ ()
    publishing? (focus _) = no λ ()
    publishing? (unfocus _) = no λ ()
    publishing? (prune _) = no λ ()
    publishing? sweepOffers = no λ ()
    publishing? wake = no λ ()
    publishing? (decide _ _ _) = no λ ()
    publishing? (pop _) = no λ ()
    publishing? (send _) = no λ ()
    publishing? (reply _) = no λ ()
    publishing? (processBody _ _ _) = no λ ()
    publishing? (processTxs _ _ _) = no λ ()
    publishing? (fail _) = no λ ()
    publishing? (writeDone _ _) = no λ ()
    publishing? (writeDoneWithJobs _ _ _) = no λ ()
    publishing? (settleBody _ _) = no λ ()
    publishing? (settleExtra _ _) = no λ ()
    publishing? (settleTxs _ _) = no λ ()

    -- The unpublished request witnesses a nonempty publication batch.
    token-enables : ∀ {s r} → r ∈ toPublish s → WEnabled (Exact publish) (Sys s)
    token-enables {s} active with toPublish s in batch
    ... | _ ∷ _ = publish-enabled {s} batch
    ... | [] with active
    ...   | ()

    -- The dispatcher's publication guard identifies the actual queue update.
    publish-queues : ∀ {s t} → MachineStep s publish t →
      queue t ≡ foldl (λ table r → enqueue (owner r) r table) (queue s) (toPublish s)
    publish-queues {s} eq with nonEmpty (toPublish s) ∨ nonEmpty (dropsToPublish s)
    ... | true = cong queue (sym (just-injective eq))
    ... | false with eq
    ...   | ()

    -- The request survives the batch filter for its own lifetime.
    included : ∀ r → Data.Bool.T (owned (owner r) r)
    included r with owner r ≟ᵖ owner r
    ... | yes _ = Data.Unit.tt
    ... | no different = ⊥-elim (different refl)

  -- Decide membership in the publication class for a concrete dispatcher action.
  is-publication? : ∀ a → Dec (a ≡ publish)
  is-publication? = publishing?

  -- The publication action puts the tracked request in the owner's FIFO.
  published-token : ∀ {s t r} → MachineStep s publish t → r ∈ toPublish s →
    r ∈ lookup′ (owner r) (queue t)
  published-token {s} {t} {r} eq active =
    subst (r ∈_) (sym (trans (cong (lookup′ (owner r)) (publish-queues {s} {t} eq))
      (published-fifo (owner r) (queue s) (toPublish s))))
      (Membership.∈-++⁺ʳ (lookup′ (owner r) (queue s))
        (Membership.∈-filter⁺ (λ item → T? (owned (owner r) item)) active (included r)))

  -- Fair publication supplies the queued state and the same obligations on its suffix.
  s2-publishes : ∀ {p q s r ℓg} {goal : LTLᵗ ℓg Data.Empty.⊥}
    (tr : Trace Data.Empty.⊥ (Sys s)) → r ∈ toPublish s →
    Assume p q tr → Fairness p q tr →
    (∀ {t} (suffix : Trace Data.Empty.⊥ (Sys t)) →
      r ∈ lookup′ (owner r) (queue t) → Assume p q suffix → Fairness p q suffix →
      ◇ᵗ goal suffix) → ◇ᵗ goal tr
  s2-publishes {p} {q} {r = r} {goal = goal} tr present assume fair continue =
    StageScan.progress preserve fired tr present assume fair (FairClasses.fair-publish fair)
    where
    -- Track this one request until the shared publication operation.
    module StageScan = Scan.Stage p q (_≡ publish) (λ s → r ∈ toPublish s) goal
      publishing? (λ {s} → token-enables {s} {r})

    -- A different action leaves this request in the batch.
    preserve : StageScan.Quiet
    preserve {s} {a} {t} _ _ eq _ quiet active _ _ =
      inj₁ (stays-unpublished {s} {a} {t} {r} quiet eq active)

    -- Publication establishes the queued stage at the actual next frame.
    fired : StageScan.Fired
    fired {s} {_} {t} _ rest eq _ refl active suffix-assume suffix-fair =
      ◇ᵗ-later (continue (force rest) (published-token {s} {t} {r} eq active) suffix-assume suffix-fair)
