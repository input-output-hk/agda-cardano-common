{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.PipelineProgress where

open import Data.Bool using (Bool)
open import Data.Empty using (⊥)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (_,_; _×_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (Dec; yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.BodyCallback as BodyCallback
import Cardano_network.LeiosFetchKernel.Decision.Liveness.CheckedProgress as CheckedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions as Conditions
import Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyInvariant as NoBodyInvariant
import Cardano_network.LeiosFetchKernel.Decision.Liveness.PipelinePlacement as PipelinePlacement
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ProcessingProgress as ProcessingProgress

-- S3 and S4 consume the healthy client's held, send, and reply transitions.
module Stages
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
  open NoBodyInvariant Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (reachable-next; missing-next; acquires?)
  open ProcessingProgress.Stage Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (s5-processes)
  open PipelinePlacement.Pipeline Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q public
    using (Placement; queued; held′; sent; Position; in-queue; in-hand; in-flight; Ready)
  open PipelinePlacement.Pipeline Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (service; ready-stays; ready-enabled; pop-advances; send-advances; reply-advances)
  open BodyCallback.Receiver Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize p q
    using (Arrived)
  module Scan = CheckedProgress Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches} using (WEnabled)
  open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
    using (◇ᵗ-now; ◇ᵗ-later)

  private
    -- Decide whether this is the fixed peer's pop operation.
    pop? : ∀ a → Dec (a ≡ pop q)
    pop? (pop l) with l ≟ᵖ q
    ... | yes refl = yes refl
    ... | no other = no λ { refl → other refl }
    pop? (register _) = no λ ()
    pop? (release _) = no λ ()
    pop? (exitLater _) = no λ ()
    pop? (stopClient _) = no λ ()
    pop? (offer _ _ _ _) = no λ ()
    pop? (focus _) = no λ ()
    pop? (unfocus _) = no λ ()
    pop? (prune _) = no λ ()
    pop? sweepOffers = no λ ()
    pop? wake = no λ ()
    pop? (decide _ _ _) = no λ ()
    pop? publish = no λ ()
    pop? (send _) = no λ ()
    pop? (reply _) = no λ ()
    pop? (processBody _ _ _) = no λ ()
    pop? (processTxs _ _ _) = no λ ()
    pop? (fail _) = no λ ()
    pop? (writeDone _ _) = no λ ()
    pop? (writeDoneWithJobs _ _ _) = no λ ()
    pop? (settleBody _ _) = no λ ()
    pop? (settleExtra _ _) = no λ ()
    pop? (settleTxs _ _) = no λ ()

    -- Decide whether this is the fixed peer's send operation.
    send? : ∀ a → Dec (a ≡ send q)
    send? (send l) with l ≟ᵖ q
    ... | yes refl = yes refl
    ... | no other = no λ { refl → other refl }
    send? (register _) = no λ ()
    send? (release _) = no λ ()
    send? (exitLater _) = no λ ()
    send? (stopClient _) = no λ ()
    send? (offer _ _ _ _) = no λ ()
    send? (focus _) = no λ ()
    send? (unfocus _) = no λ ()
    send? (prune _) = no λ ()
    send? sweepOffers = no λ ()
    send? wake = no λ ()
    send? (decide _ _ _) = no λ ()
    send? publish = no λ ()
    send? (pop _) = no λ ()
    send? (reply _) = no λ ()
    send? (processBody _ _ _) = no λ ()
    send? (processTxs _ _ _) = no λ ()
    send? (fail _) = no λ ()
    send? (writeDone _ _) = no λ ()
    send? (writeDoneWithJobs _ _ _) = no λ ()
    send? (settleBody _ _) = no λ ()
    send? (settleExtra _ _) = no λ ()
    send? (settleTxs _ _) = no λ ()

    -- Decide whether this is the fixed peer's reply operation.
    reply? : ∀ a → Dec (a ≡ reply q)
    reply? (reply l) with l ≟ᵖ q
    ... | yes refl = yes refl
    ... | no other = no λ { refl → other refl }
    reply? (register _) = no λ ()
    reply? (release _) = no λ ()
    reply? (exitLater _) = no λ ()
    reply? (stopClient _) = no λ ()
    reply? (offer _ _ _ _) = no λ ()
    reply? (focus _) = no λ ()
    reply? (unfocus _) = no λ ()
    reply? (prune _) = no λ ()
    reply? sweepOffers = no λ ()
    reply? wake = no λ ()
    reply? (decide _ _ _) = no λ ()
    reply? publish = no λ ()
    reply? (pop _) = no λ ()
    reply? (send _) = no λ ()
    reply? (processBody _ _ _) = no λ ()
    reply? (processTxs _ _ _) = no λ ()
    reply? (fail _) = no λ ()
    reply? (writeDone _ _) = no λ ()
    reply? (writeDoneWithJobs _ _ _) = no λ ()
    reply? (settleBody _ _) = no λ ()
    reply? (settleExtra _ _) = no λ ()
    reply? (settleTxs _ _) = no λ ()

    -- Each stage uses its own exact action class.
    service? : ∀ phase a → Dec (a ≡ service phase)
    service? queued = pop?
    service? held′ = send?
    service? sent = reply?

    -- Read the corresponding fairness witness at the current suffix.
    service-fair : ∀ phase {s} {tr : Trace ⊥ (Sys s)} →
      Fairness p q tr → FairW (Exact (service phase)) tr
    service-fair queued = FairClasses.fair-pop
    service-fair held′ = FairClasses.fair-send
    service-fair sent = FairClasses.fair-reply

    -- Sender and reply actions cannot themselves settle a body.
    service-no-acquire : ∀ phase → AcqEb p (service phase) → ⊥
    service-no-acquire queued (_ , ())
    service-no-acquire held′ (_ , ())
    service-no-acquire sent (_ , ())

    -- Follow one ready phase through service and provide its actual successor.
    progress : ∀ phase {r s} (After : St → Set) →
      (∀ {source target} → Ready r phase source → MachineStep source (service phase) target → After target) →
      Reachable s → Ready r phase s → PointMap.lookup p (ebState (out s)) ≡ just noBody →
      (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
      (∀ {t} → Reachable t → After t → PointMap.lookup p (ebState (out t)) ≡ just noBody →
        (suffix : Trace ⊥ (Sys t)) → Assume p q suffix → Fairness p q suffix →
        ◇ᵗ (atom (Fires (Acquisition p))) suffix) →
      ◇ᵗ (atom (Fires (Acquisition p))) tr
    progress phase {r} {s} After advance reach ready′ missing tr assume fair continue =
      StageScan.progress preserve finish tr (reach , ready′ , missing) assume fair (service-fair phase fair)
      where
      -- Keep the target position and its missing state together.
      Gate : St → Set
      Gate t = Reachable t × Ready r phase t × (PointMap.lookup p (ebState (out t)) ≡ just noBody)

      -- The current position enables the next operation of the same lifetime.
      enabled : ∀ {t} → Gate t → WEnabled (Exact (service phase)) (Sys t)
      enabled {t} (_ , placement , _) = ready-enabled {r} {phase} {t} placement

      -- Use the finite witness for this exact service.
      module StageScan = Scan.Stage p q (_≡ service phase) Gate
        (atom (Fires (Acquisition p))) (service? phase) enabled

      -- Another action preserves the position unless it acquires P immediately.
      preserve : StageScan.Quiet
      preserve {source} {a} {target} _ _ eq allowed quiet (prior , placement , no-body) _ _
        with acquires? p a
      ... | yes hit = inj₂ (◇ᵗ-now hit)
      ... | no not-acquired =
        inj₁ (reachable-next {source} {a} {target} prior eq ,
          ready-stays {r} {phase} {source} {target} {a} placement allowed quiet eq ,
          missing-next {p} {q} {source} {a} {target} prior allowed not-acquired eq no-body)

      -- The watched service reaches the next phase on the actual suffix.
      finish : StageScan.Fired
      finish {source} {_} {target} _ rest eq allowed refl (prior , placement , no-body)
        suffix-assume suffix-fair =
        ◇ᵗ-later (continue
          (reachable-next {source} {service phase} {target} prior eq) (advance placement eq)
          (missing-next {p} {q} {source} {service phase} {target}
            prior allowed (service-no-acquire phase) eq no-body)
          (force rest) suffix-assume suffix-fair)

  -- S4 reaches arrival and then acquires the EB.
  s4-replies : ∀ {r s size bound} → Reachable s → Ready r sent s →
    kind r ≡ Req₀.body p size bound → bodySize p ≤ bound →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
    ◇ᵗ (atom (Fires (Acquisition p))) tr
  s4-replies {r} {s} {size} {bound} reach ready′ shape fits missing tr assume fair =
    progress sent {r} {s} (Arrived r) (λ {source target} → reply-advances {r} {source} {target})
      reach ready′ missing tr assume fair
      (λ {t} closure arrived′ → s5-processes {p} {q} {t} {r} {size} {bound}
        closure arrived′ shape fits)

  -- S3 sends the held request and continues from the in-flight head.
  s3-sends : ∀ {r s size bound} → Reachable s → Ready r held′ s →
    kind r ≡ Req₀.body p size bound → bodySize p ≤ bound →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
    ◇ᵗ (atom (Fires (Acquisition p))) tr
  s3-sends {r} {s} {size} {bound} reach ready′ shape fits missing tr assume fair =
    progress held′ {r} {s} (Ready r sent) (λ {source target} → send-advances {r} {source} {target})
      reach ready′ missing tr assume fair
      (λ {t} closure sent′ → s4-replies {r} {t} {size} {bound} closure sent′ shape fits)

  -- S3 pops the queued first request and continues from its held slot.
  s3-pops : ∀ {r s size bound} → Reachable s → Ready r queued s →
    kind r ≡ Req₀.body p size bound → bodySize p ≤ bound →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
    ◇ᵗ (atom (Fires (Acquisition p))) tr
  s3-pops {r} {s} {size} {bound} reach ready′ shape fits missing tr assume fair =
    progress queued {r} {s} (Ready r held′) (λ {source target} → pop-advances {r} {source} {target})
      reach ready′ missing tr assume fair
      (λ {t} closure held-at → s3-sends {r} {t} {size} {bound} closure held-at shape fits)
