{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingProgress where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_)
open import Data.Bool.Properties using (∧-zeroʳ; ∨-zeroʳ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; filterᵇ)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ChargedProgress as ChargedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.CheckedProgress as CheckedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions as Conditions
import Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionLock as DecisionLock
import Cardano_network.LeiosFetchKernel.Decision.Liveness.DecisionTarget as DecisionTarget
import Cardano_network.LeiosFetchKernel.Decision.Liveness.EnabledStages as EnabledStages
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts
import Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyInvariant as NoBodyInvariant
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingFrame as PendingFrame
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PendingStart as PendingStart
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PipelinePlacement as PipelinePlacement
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Publication as Publication
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ReturnedWrite as ReturnedWrite
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WaitingParts as WaitingParts
import Cardano_network.LeiosFetchKernel.Decision.Liveness.WireEffects as WireEffects

-- S1 from the pending boundary to the first target charge, composed with S2–S6.
module Progress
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

  open MachineParts.Parts Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open PendingFrame.Standing Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
  open DecisionTarget.Target Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (decide-charges)
  open ChargedProgress.Charged Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (charged-eb-live)
  open PipelinePlacement.Pipeline Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (Idle; idle-stays)
  open WireEffects.Wire Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (publish-wire)
  open ReturnedWrite.Callback Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (outside-keeps)
  open WaitingParts.FIFO Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize using (owned)
  open NoBodyInvariant Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (reachable-next; missing-next; acquires?)
  open DecisionLock.Lock Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize using (decision?)
  open Publication.Stage Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (is-publication?)
  open EnabledStages Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (enable; wake-enabled; decide-enabled)
  open PendingStart.Start Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (pending-idle)
  module Scan = CheckedProgress Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches} using (WEnabled)
  open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
    using (LTLᵗ; ◇ᵗ-now; ◇ᵗ-later)

  -- The eventuality of the liveness theorem.
  Goal : LTLᵗ _ ⊥
  Goal = atom (Fires (Acquisition p))

  -- The wake action is a decidable class.
  is-wake? : ∀ a → Dec (a ≡ wake)
  is-wake? wake = yes refl
  is-wake? (register _) = no λ ()
  is-wake? (release _) = no λ ()
  is-wake? (exitLater _) = no λ ()
  is-wake? (stopClient _) = no λ ()
  is-wake? (offer _ _ _ _) = no λ ()
  is-wake? (focus _) = no λ ()
  is-wake? (unfocus _) = no λ ()
  is-wake? (prune _) = no λ ()
  is-wake? sweepOffers = no λ ()
  is-wake? (decide _ _ _) = no λ ()
  is-wake? publish = no λ ()
  is-wake? (pop _) = no λ ()
  is-wake? (send _) = no λ ()
  is-wake? (reply _) = no λ ()
  is-wake? (processBody _ _ _) = no λ ()
  is-wake? (processTxs _ _ _) = no λ ()
  is-wake? (fail _) = no λ ()
  is-wake? (writeDone _ _) = no λ ()
  is-wake? (writeDoneWithJobs _ _ _) = no λ ()
  is-wake? (settleBody _ _) = no λ ()
  is-wake? (settleExtra _ _) = no λ ()
  is-wake? (settleTxs _ _) = no λ ()

  -- An unlocked decision thread cannot decide.
  decide-off : ∀ {s a t} → deciding s ≡ false → Decision (event a) → MachineStep s a t → ⊥
  decide-off unlocked (_ , _ , _ , refl) eq = guard-false unlocked eq

  -- A held decision lock disables the wake.
  wake-off-locked : ∀ {s t} → deciding s ≡ true → MachineStep s wake t → ⊥
  wake-off-locked {s} locked eq = guard-false
    (subst (λ z → ready s ∧ not z ∧ not (nonEmpty (toPublish s)) ∧ not (nonEmpty (dropsToPublish s)) ≡ false)
      (sym locked) (∧-zeroʳ (ready s))) eq

  -- Staged drops disable the wake until publication.
  wake-off-drops : ∀ {s t} → nonEmpty (dropsToPublish s) ≡ true → MachineStep s wake t → ⊥
  wake-off-drops {s} staged eq = guard-false
    (subst (λ z → ready s ∧ not (deciding s) ∧ not (nonEmpty (toPublish s)) ∧ not z ≡ false) (sym staged)
      (trans (cong (λ z → ready s ∧ not (deciding s) ∧ z) (∧-zeroʳ (not (nonEmpty (toPublish s)))))
        (trans (cong (ready s ∧_) (∧-zeroʳ (not (deciding s)))) (∧-zeroʳ (ready s))))) eq

  -- Two empty batches disable publication.
  publish-off : ∀ {s t} → toPublish s ≡ [] → dropsToPublish s ≡ [] → MachineStep s publish t → ⊥
  publish-off {s} unpub drops eq =
    guard-false (subst₂ (λ x y → nonEmpty x ∨ nonEmpty y ≡ false) (sym unpub) (sym drops) refl) eq

  -- Staged drops enable publication.
  publish-drops-enabled : ∀ {s} → nonEmpty (dropsToPublish s) ≡ true → WEnabled (Exact publish) (Sys s)
  publish-drops-enabled {s} staged = enable {s = s} {a = publish} {C = Exact publish} refl (outcome staged)
    where
    -- The publication guard holds once a drop is staged.
    outcome : nonEmpty (dropsToPublish s) ≡ true → Σ[ t ∈ St ] MachineStep s publish t
    outcome d rewrite d | ∨-zeroʳ (nonEmpty (toPublish s)) = _ , refl

  -- Publishing an empty request batch keeps the target client idle.
  publish-idle : ∀ {s t} → Idle s → toPublish s ≡ [] → MachineStep s publish t → Idle t
  publish-idle {s} {t} (wire-view , recv-view) unpub eq =
    trans (publish-wire {s} {t} eq)
      (trans (cong (λ z → running q s , mustFail q s , z , lookup′ q (held s) , lookup′ q (inflight s))
        (trans (cong (λ batch → lookup′ q (queue s) ++ filterᵇ (owned q) batch) unpub)
          (++-identityʳ (lookup′ q (queue s)))))
      wire-view) ,
    trans (outside-keeps {s} {t} {publish} (λ ()) eq) recv-view

  -- The state facts shared by the three S1 phases.
  Common : St → Set
  Common t = Reachable t × Standing t × Idle t × (PointMap.lookup p (ebState (out t)) ≡ just noBody)

  -- The pending boundary establishes the common facts.
  pending-common : ∀ {s} → Reachable s → Pending p q s → Common s
  pending-common reach pending =
    reach , pending-standing pending , pending-idle pending , Pending.missing pending

  -- A checked step other than wake, decision, publication and first settlement keeps the common facts.
  common-next : ∀ {s a t} → Common s → Allowed p q s a → ¬ AcqEb p a → ¬ Decision (event a) →
    a ≢ wake → a ≢ publish → MachineStep s a t → Common t × Calm s t
  common-next {s} {a} {t} (reach , sd , idle , missing) allowed no-acq no-dec no-wake no-pub eq
    with step-standing sd allowed no-dec no-wake no-pub eq
  ... | sd′ , calm =
    (reachable-next {s} {a} {t} reach eq , sd′ , idle-stays {s} {t} {a} idle allowed no-pub eq ,
     missing-next {p} {q} {s} {a} {t} reach allowed no-acq eq missing) , calm

  -- Locked phase: the decision lock is held and both batches are empty.
  Locked : St → Set
  Locked t = Common t × (deciding t ≡ true) × (toPublish t ≡ []) × (dropsToPublish t ≡ [])

  -- Signalled phase: the unlocked thread is signalled and both batches are empty.
  Signalled : St → Set
  Signalled t = Common t × (ready t ≡ true) × (deciding t ≡ false) ×
    (toPublish t ≡ []) × (dropsToPublish t ≡ [])

  -- Draining phase: as signalled, but drops of other lifetimes are still staged.
  Draining : St → Set
  Draining t = Common t × (ready t ≡ true) × (deciding t ≡ false) ×
    (toPublish t ≡ []) × (nonEmpty (dropsToPublish t) ≡ true)

  -- S1c: the fair locked decision charges the target body, and S2–S6 follow.
  locked-live : ∀ {s} (tr : Trace ⊥ (Sys s)) → Locked s → Assume p q tr → Fairness p q tr → ◇ᵗ Goal tr
  locked-live tr gate assume fair =
    StageScan.progress quiet fired tr gate assume fair (FairClasses.fair-decide fair)
    where
    -- A held lock enables the decision.
    enabled : ∀ {t} → Locked t → WEnabled Decision (Sys t)
    enabled {t} (_ , locked , _ , _) = decide-enabled {t} locked

    -- Watch the single decision thread with its free snapshot inputs.
    module StageScan = Scan.Stage p q (λ a → Decision (event a)) Locked Goal decision? enabled

    -- Before the decision only first settlement can end the scan early.
    quiet : StageScan.Quiet
    quiet {s₁} {a} {t} _ _ eq allowed no-dec (c , locked , unpub , drops) _ _ with acquires? p a
    ... | yes hit = inj₂ (◇ᵗ-now hit)
    ... | no no-acq with is-wake? a | is-publication? a
    ...   | yes refl | _ = ⊥-elim (wake-off-locked {s₁} {t} locked eq)
    ...   | no _ | yes refl = ⊥-elim (publish-off {s₁} {t} unpub drops eq)
    ...   | no no-wake | no no-pub with common-next c allowed no-acq no-dec no-wake no-pub eq
    ...     | c′ , same-dec , same-pub , same-drops , _ =
      inj₁ (c′ , trans same-dec locked , trans same-pub unpub , trans same-drops drops)

    -- The decision charges the target body first among its requests.
    fired : StageScan.Fired
    fired {s₁} {_} {t} _ rest eq allowed (fc , pick , order , refl)
      ((reach , sd , idle , missing) , _ , unpub , _) assume′ fair′
      =
      let r , size , bound , first , shape , covers = decide-charges reach sd missing unpub allowed eq in
      ◇ᵗ-later (charged-eb-live {t} {r} {size} {bound}
        (reachable-next {s₁} {decide fc pick order} {t} reach eq)
        (idle-stays {s₁} {t} {decide fc pick order} idle allowed (λ ()) eq)
        first shape covers
        (missing-next {p} {q} {s₁} {decide fc pick order} {t} reach allowed (λ { (_ , ()) }) eq missing)
        (force rest) assume′ fair′)

  -- S1b: the fair wake takes the decision lock.
  signalled-live : ∀ {s} (tr : Trace ⊥ (Sys s)) → Signalled s → Assume p q tr → Fairness p q tr → ◇ᵗ Goal tr
  signalled-live tr gate assume fair =
    StageScan.progress quiet fired tr gate assume fair (FairClasses.fair-wake fair)
    where
    -- A signalled idle thread can wake.
    enabled : ∀ {t} → Signalled t → WEnabled (Exact wake) (Sys t)
    enabled {t} (_ , rdy , unlocked , unpub , drops) = wake-enabled {t} rdy unlocked unpub drops

    -- Watch the decision thread's wake.
    module StageScan = Scan.Stage p q (_≡ wake) Signalled Goal is-wake? enabled

    -- Before the wake no decision or publication is enabled.
    quiet : StageScan.Quiet
    quiet {s₁} {a} {t} _ _ eq allowed no-wake (c , rdy , unlocked , unpub , drops) _ _ with acquires? p a
    ... | yes hit = inj₂ (◇ᵗ-now hit)
    ... | no no-acq with decision? a | is-publication? a
    ...   | yes dec | _ = ⊥-elim (decide-off {s₁} {a} {t} unlocked dec eq)
    ...   | no _ | yes refl = ⊥-elim (publish-off {s₁} {t} unpub drops eq)
    ...   | no no-dec | no no-pub with common-next c allowed no-acq no-dec no-wake no-pub eq
    ...     | c′ , same-dec , same-pub , same-drops , kept-ready =
      inj₁ (c′ , kept-ready rdy , trans same-dec unlocked , trans same-pub unpub , trans same-drops drops)

    -- The wake enters the locked phase.
    fired : StageScan.Fired
    fired {s₁} {_} {t} _ rest eq allowed refl
      ((reach , sd , idle , missing) , _ , _ , unpub , drops) assume′ fair′
      =
      let sd′ , locked , same-pub , same-drops = wake-standing {s₁} {t} sd eq in
      ◇ᵗ-later (locked-live {t} (force rest)
        ((reachable-next {s₁} {wake} {t} reach eq , sd′ , idle-stays {s₁} {t} {wake} idle allowed (λ ()) eq ,
          missing-next {p} {q} {s₁} {wake} {t} reach allowed (λ { (_ , ()) }) eq missing) ,
         locked , trans same-pub unpub , trans same-drops drops) assume′ fair′)

  -- S1a: fair publication clears drops of other lifetimes staged before the pending boundary.
  draining-live : ∀ {s} (tr : Trace ⊥ (Sys s)) → Draining s → Assume p q tr → Fairness p q tr → ◇ᵗ Goal tr
  draining-live tr gate assume fair =
    StageScan.progress quiet fired tr gate assume fair (FairClasses.fair-publish fair)
    where
    -- A staged drop enables publication.
    enabled : ∀ {t} → Draining t → WEnabled (Exact publish) (Sys t)
    enabled {t} (_ , _ , _ , _ , staged) = publish-drops-enabled {t} staged

    -- Watch the publishing decision thread.
    module StageScan = Scan.Stage p q (_≡ publish) Draining Goal is-publication? enabled

    -- Before publication neither the wake nor a decision is enabled.
    quiet : StageScan.Quiet
    quiet {s₁} {a} {t} _ _ eq allowed no-pub (c , rdy , unlocked , unpub , staged) _ _ with acquires? p a
    ... | yes hit = inj₂ (◇ᵗ-now hit)
    ... | no no-acq with decision? a | is-wake? a
    ...   | yes dec | _ = ⊥-elim (decide-off {s₁} {a} {t} unlocked dec eq)
    ...   | no _ | yes refl = ⊥-elim (wake-off-drops {s₁} {t} staged eq)
    ...   | no no-dec | no no-wake with common-next c allowed no-acq no-dec no-wake no-pub eq
    ...     | c′ , same-dec , same-pub , same-drops , kept-ready =
      inj₁ (c′ , kept-ready rdy , trans same-dec unlocked , trans same-pub unpub ,
        trans (cong nonEmpty same-drops) staged)

    -- Publication enters the signalled phase.
    fired : StageScan.Fired
    fired {s₁} {_} {t} _ rest eq allowed refl
      ((reach , sd , idle , missing) , rdy , unlocked , unpub , _) assume′ fair′
      =
      let sd′ , cleared , dropped , same-ready , same-dec = publish-standing {s₁} {t} sd eq in
      ◇ᵗ-later (signalled-live {t} (force rest)
        ((reachable-next {s₁} {publish} {t} reach eq , sd′ , publish-idle {s₁} {t} idle unpub eq ,
          missing-next {p} {q} {s₁} {publish} {t} reach allowed (λ { (_ , ()) }) eq missing) ,
         trans same-ready rdy , trans same-dec unlocked , cleared , dropped) assume′ fair′)

  -- S1–S6 from the pending boundary.
  from-pending : ∀ {s} → Reachable s → Pending p q s → (tr : Trace ⊥ (Sys s)) →
    Assume p q tr → Fairness p q tr → ◇ᵗ Goal tr
  from-pending {s} reach pending tr assume fair with dropsToPublish s in staged
  ... | [] = signalled-live {s} tr
    (pending-common reach pending , Pending.signalled pending , Pending.outside-decision pending ,
     Pending.unpublished-empty pending , staged) assume fair
  ... | _ ∷ _ = draining-live {s} tr
    (pending-common reach pending , Pending.signalled pending , Pending.outside-decision pending ,
     Pending.unpublished-empty pending , cong nonEmpty staged) assume fair

-- G3: conditional AcquiredEb liveness at the corrected pending boundary.
module Theorem
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

  open Conditions Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize using (AcquiredEbLive)

  -- Every admissible trace from a reachable pending state eventually fires first settlement of the point.
  acquiredEb-live : AcquiredEbLive
  acquiredEb-live {p} {q} =
    Progress.from-pending Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
