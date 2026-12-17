{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.ProcessingProgress where

open import Data.Bool using (Bool; true)
open import Data.Empty using (⊥)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _≤_)
open import Data.Product using (_,_; _×_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (_∘_)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.BodyCallback as BodyCallback
import Cardano_network.LeiosFetchKernel.Decision.Liveness.CheckedProgress as CheckedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions as Conditions
import Cardano_network.LeiosFetchKernel.Decision.Liveness.EnabledStages as EnabledStages
import Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyInvariant as NoBodyInvariant
import Cardano_network.LeiosFetchKernel.Decision.Liveness.RequestPoint as RequestPoint
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Settlement as Settlement

-- S5 processes the received body and observes either form of the write return.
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

  open Conditions Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open EnabledStages Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (process-enabled; write-enabled)
  open NoBodyInvariant Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (reachable-next; missing-next; acquires?)
  open RequestPoint.Coherence Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (reachable-head)
  open Settlement.Stage Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (s6-settles)
  module Scan = CheckedProgress Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  module Local = BodyCallback.Receiver Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches} using (WEnabled)
  open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
    using (◇ᵗ-now; ◇ᵗ-later)

  private
    -- Inspect a processing class at the fixed peer and point.
    processes? : ∀ q p a → Dec (ProcessBody q p (event a))
    processes? q p (processBody l point ok) with l ≟ᵖ q | point ≟ᴾ p
    ... | yes refl | yes refl = yes (ok , refl)
    ... | no other | _ = no λ { (_ , refl) → other refl }
    ... | yes refl | no other = no λ { (_ , refl) → other refl }
    processes? q p (register _) = no λ { (_ , ()) }
    processes? q p (release _) = no λ { (_ , ()) }
    processes? q p (exitLater _) = no λ { (_ , ()) }
    processes? q p (stopClient _) = no λ { (_ , ()) }
    processes? q p (offer _ _ _ _) = no λ { (_ , ()) }
    processes? q p (focus _) = no λ { (_ , ()) }
    processes? q p (unfocus _) = no λ { (_ , ()) }
    processes? q p (prune _) = no λ { (_ , ()) }
    processes? q p sweepOffers = no λ { (_ , ()) }
    processes? q p wake = no λ { (_ , ()) }
    processes? q p (decide _ _ _) = no λ { (_ , ()) }
    processes? q p publish = no λ { (_ , ()) }
    processes? q p (pop _) = no λ { (_ , ()) }
    processes? q p (send _) = no λ { (_ , ()) }
    processes? q p (reply _) = no λ { (_ , ()) }
    processes? q p (processTxs _ _ _) = no λ { (_ , ()) }
    processes? q p (fail _) = no λ { (_ , ()) }
    processes? q p (writeDone _ _) = no λ { (_ , ()) }
    processes? q p (writeDoneWithJobs _ _ _) = no λ { (_ , ()) }
    processes? q p (settleBody _ _) = no λ { (_ , ()) }
    processes? q p (settleExtra _ _) = no λ { (_ , ()) }
    processes? q p (settleTxs _ _) = no λ { (_ , ()) }

    -- Inspect the exact plain write action without comparing decision functions.
    writes? : ∀ q p a → Dec (a ≡ writeDone q p)
    writes? q p (writeDone l point) with l ≟ᵖ q | point ≟ᴾ p
    ... | yes refl | yes refl = yes refl
    ... | no other | _ = no λ { refl → other refl }
    ... | yes refl | no other = no λ { refl → other refl }
    writes? q p (register _) = no λ ()
    writes? q p (release _) = no λ ()
    writes? q p (exitLater _) = no λ ()
    writes? q p (stopClient _) = no λ ()
    writes? q p (offer _ _ _ _) = no λ ()
    writes? q p (focus _) = no λ ()
    writes? q p (unfocus _) = no λ ()
    writes? q p (prune _) = no λ ()
    writes? q p sweepOffers = no λ ()
    writes? q p wake = no λ ()
    writes? q p (decide _ _ _) = no λ ()
    writes? q p publish = no λ ()
    writes? q p (pop _) = no λ ()
    writes? q p (send _) = no λ ()
    writes? q p (reply _) = no λ ()
    writes? q p (processBody _ _ _) = no λ ()
    writes? q p (processTxs _ _ _) = no λ ()
    writes? q p (fail _) = no λ ()
    writes? q p (writeDoneWithJobs _ _ _) = no λ ()
    writes? q p (settleBody _ _) = no λ ()
    writes? q p (settleExtra _ _) = no λ ()
    writes? q p (settleTxs _ _) = no λ ()

  -- A pending body write eventually returns and settles, or the point settles earlier.
  s5-returns : ∀ {p q s r size bound} → Reachable s →
    Local.Writing p q r s → kind r ≡ Req₀.body p size bound → pt r ≡ p →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
    ◇ᵗ (atom (Fires (Acquisition p))) tr
  s5-returns {p} {q} {s} {r} {size} {bound} reach writing′ shape named missing tr assume fair =
    StageScan.progress preserve finish tr (reach , writing′ , missing) assume fair (FairClasses.fair-write fair)
    where
    -- The writing stage tracks the missing point and the body in its only writing slot.
    Gate : St → Set
    Gate t = Reachable t × Local.Writing p q r t ×
      (PointMap.lookup p (ebState (out t)) ≡ just noBody)

    -- The pending write enables the plain return for the named point.
    enabled : ∀ {t} → Gate t → WEnabled (Exact (writeDone q p)) (Sys t)
    enabled {t} (_ , writing-at , _) =
      subst (λ point → WEnabled (Exact (writeDone q point)) (Sys t)) named
        (write-enabled {t} {q} {r} {[]} (cong (proj₁ ∘ proj₂) writing-at))

    -- Wait for the plain return while also inspecting the write-with-jobs action.
    module StageScan = Scan.Stage p q (_≡ writeDone q p) Gate (atom (Fires (Acquisition p)))
      (writes? q p) enabled

    -- Steps before the plain return either preserve writing, settle, or return with jobs.
    preserve : StageScan.Quiet
    preserve {source} {a} {target} _ rest eq allowed quiet (prior , writing-at , no-body)
      suffix-assume suffix-fair with acquires? p a
    ... | yes hit = inj₂ (◇ᵗ-now hit)
    ... | no no-acquire with Local.writing-progress p q {source} {target} {a} {r} writing-at named allowed quiet eq
    ...   | inj₁ stays =
      inj₁ (reachable-next {source} {a} {target} prior eq , stays ,
        missing-next {p} {q} {source} {a} {target} prior allowed no-acquire eq no-body)
    ...   | inj₂ (jobs , returned) =
      inj₂ (◇ᵗ-later (s6-settles {p} {q} {target} {r} {jobs} {size} {bound}
        (reachable-next {source} {a} {target} prior eq) returned shape
        (missing-next {p} {q} {source} {a} {target} prior allowed no-acquire eq no-body)
        (force rest) suffix-assume suffix-fair))

    -- A plain return installs the token with an empty pool.
    finish : StageScan.Fired
    finish {source} {_} {target} _ rest eq allowed refl (prior , writing-at , no-body) suffix-assume suffix-fair =
      ◇ᵗ-later (s6-settles {p} {q} {target} {r} {[]} {size} {bound}
        (reachable-next {source} {writeDone q p} {target} prior eq)
        (Local.plain-returns p q {source} {target} {r} {p} writing-at eq) shape
        (missing-next {p} {q} {source} {writeDone q p} {target} prior allowed
          (λ { (_ , ()) }) eq no-body)
        (force rest) suffix-assume suffix-fair)

  -- A well-formed and sufficiently bounded arrival eventually processes and settles.
  s5-processes : ∀ {p q s r size bound} → Reachable s →
    Local.Arrived p q r s → kind r ≡ Req₀.body p size bound → bodySize p ≤ bound →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
    ◇ᵗ (atom (Fires (Acquisition p))) tr
  s5-processes {p} {q} {s} {r} {size} {bound} reach arrived′ shape fits missing tr assume fair =
    StageScan.progress preserve finish tr (reach , arrived′ , missing) assume fair (FairClasses.fair-process fair)
    where
    -- The only arrived callback holds the well-formed bounded body.
    Gate : St → Set
    Gate t = Reachable t × Local.Arrived p q r t ×
      (PointMap.lookup p (ebState (out t)) ≡ just noBody)

    -- The body head enables its successful processing verdict.
    enabled : ∀ {t} → Gate t → WEnabled (ProcessBody q p) (Sys t)
    enabled {t} (_ , arrived-at , _) =
      process-enabled {t} {q} {p} {r} {[]} {size} {bound}
        (cong proj₁ arrived-at) shape (Assume.well-formed assume) fits

    -- Wait for processing at the named receiver and point.
    module StageScan = Scan.Stage p q (λ a → ProcessBody q p (event a)) Gate
      (atom (Fires (Acquisition p))) (processes? q p) enabled

    -- Until processing fires, the arrived body stays or a first settlement already occurs.
    preserve : StageScan.Quiet
    preserve {source} {a} {target} _ _ eq allowed quiet (prior , arrived-at , no-body) _ _
      with acquires? p a
    ... | yes hit = inj₂ (◇ᵗ-now hit)
    ... | no no-acquire =
      inj₁ (reachable-next {source} {a} {target} prior eq ,
        Local.arrived-stays p q {source} {target} {a} {r} {size} {bound} arrived-at shape allowed quiet eq ,
        missing-next {p} {q} {source} {a} {target} prior allowed no-acquire eq no-body)

    -- A9 forces the verdict to be successful, which starts the write at the still-missing point.
    finish : StageScan.Fired
    finish {source} {_} {target} _ rest eq allowed (ok , refl) (prior , arrived-at , no-body)
      suffix-assume suffix-fair with allowed refl
    ... | refl =
      ◇ᵗ-later (s5-returns {p} {q} {target} {r} {size} {bound}
        (reachable-next {source} {processBody q p true} {target} prior eq)
        (Local.processed-writes p q {source} {target} {r} {size} {bound} arrived-at shape named no-body eq)
        shape named (missing-next {p} {q} {source} {processBody q p true} {target} prior
          allowed (λ { (_ , ()) }) eq no-body)
        (force rest) suffix-assume suffix-fair)
      where
      -- Minting coherence relates the ghost point to the real arrived request.
      named : pt r ≡ p
      named = reachable-head prior q {r} {[]} {p} {size} {bound} (cong proj₁ arrived-at) shape
