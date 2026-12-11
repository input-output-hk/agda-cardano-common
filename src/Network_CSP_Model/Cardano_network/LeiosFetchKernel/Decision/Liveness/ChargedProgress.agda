{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.ChargedProgress where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; filterᵇ)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (_,_; _×_; Σ-syntax)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
open import Relation.Nullary using (yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.BatchPersistence as BatchPersistence
import Cardano_network.LeiosFetchKernel.Decision.Liveness.CheckedProgress as CheckedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions as Conditions
import Cardano_network.LeiosFetchKernel.Decision.Liveness.EnabledStages as EnabledStages
import Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyInvariant as NoBodyInvariant
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PipelinePlacement as PipelinePlacement
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PipelineProgress as PipelineProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Publication as Publication
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WaitingParts as WaitingParts

-- Compose publication through settlement for the first charged body of the idle client.
module Charged
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  (p : Point)
  (q : Peer)
  where

  open Conditions Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open EnabledStages Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (publish-enabled)
  open NoBodyInvariant Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (reachable-next; missing-next; acquires?)
  open PipelinePlacement.Pipeline Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (Idle; idle-stays; publish-head)
  open PipelineProgress.Stages Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (s3-pops)
  open Publication.Stage Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (is-publication?)
  open WaitingParts.FIFO Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (owned)
  module Scan = CheckedProgress Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  module Batch = BatchPersistence.Batch Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches} using (WEnabled)
  open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
    using (◇ᵗ-now; ◇ᵗ-later)

  -- The tracked token is the first request in the batch for Q.
  Head : Req → List Req → Set
  Head r batch = Σ[ rest ∈ List Req ] filterᵇ (owned q) batch ≡ r ∷ rest

  private
    -- Queue filtering distributes over appending another decision batch.
    filter-append : ∀ (f : Req → Bool) xs ys →
      filterᵇ f (xs ++ ys) ≡ filterᵇ f xs ++ filterᵇ f ys
    filter-append f [] ys = refl
    filter-append f (r ∷ rs) ys with f r
    ... | true = cong (r ∷_) (filter-append f rs ys)
    ... | false = filter-append f rs ys

    -- Appending a later batch does not pass Q's first charged body.
    head-append : ∀ {r batch} added → Head r batch → Head r (batch ++ added)
    head-append {r} {batch} added (rest , first′) =
      rest ++ filterᵇ (owned q) added ,
      trans (filter-append (owned q) batch added) (cong (_++ filterᵇ (owned q) added) first′)

    -- A nonempty subsequence proves that publication is enabled.
    enabled-head : ∀ {s r} → Head r (toPublish s) → WEnabled (Exact publish) (Sys s)
    enabled-head {s} first′ with toPublish s in actual
    ... | _ ∷ _ = publish-enabled {s} actual
    ... | [] with first′
    ...   | _ , ()

  -- From the first charged body, S2–S6 eventually produce AcquiredEb at the fixed point.
  charged-eb-live : ∀ {s r size bound} → Reachable s → Idle s →
    Head r (toPublish s) → kind r ≡ Req₀.body p size bound → bodySize p ≤ bound →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
    ◇ᵗ (atom (Fires (Acquisition p))) tr
  charged-eb-live {s} {r} {size} {bound} reach idle first′ shape fits missing tr assume fair =
    StageScan.progress preserve finish tr (reach , idle , first′ , missing) assume fair (FairClasses.fair-publish fair)
    where
    -- Before publication the client is still idle and the charged body is first.
    Gate : St → Set
    Gate t = Reachable t × Idle t × Head r (toPublish t) ×
      (PointMap.lookup p (ebState (out t)) ≡ just noBody)

    -- This particular batch has work for Q, so the decision thread can publish.
    enabled : ∀ {t} → Gate t → WEnabled (Exact publish) (Sys t)
    enabled {t} (_ , _ , staged , _) = enabled-head {t} {r} staged

    -- Scan for the shared publishing action or an earlier first settlement.
    module StageScan = Scan.Stage p q (_≡ publish) Gate
      (atom (Fires (Acquisition p))) is-publication? enabled

    -- Before publication, a checked action keeps the client idle and retains the batch head.
    preserve : StageScan.Quiet
    preserve {source} {a} {target} _ _ eq allowed quiet (prior , idle-at , staged , no-body) _ _
      with acquires? p a
    ... | yes hit = inj₂ (◇ᵗ-now hit)
    ... | no no-acquire =
      inj₁
        ( reachable-next {source} {a} {target} prior eq
        , idle-stays {source} {target} {a} idle-at allowed quiet eq
        , Batch.Durable.preserve (Head r) (λ {xs} → head-append {r} {xs}) {source} {a} {target} quiet eq staged
        , missing-next {p} {q} {source} {a} {target} prior allowed no-acquire eq no-body )

    -- Publication makes the request Q's queue head and starts the client stages.
    finish : StageScan.Fired
    finish {source} {_} {target} _ rest eq allowed refl (prior , idle-at , (following , first-at) , no-body)
      suffix-assume suffix-fair =
      ◇ᵗ-later (s3-pops {r} {target} {size} {bound}
        (reachable-next {source} {publish} {target} prior eq)
        (publish-head {source} {target} {r} {following} idle-at first-at eq) shape fits
        (missing-next {p} {q} {source} {publish} {target} prior allowed
          (λ { (_ , ()) }) eq no-body)
        (force rest) suffix-assume suffix-fair)
