{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.Settlement where

open import Data.Bool using (Bool)
open import Data.Empty using (⊥)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; _×_; proj₂)
open import Data.Sum using (inj₁)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions as Conditions
import Cardano_network.LeiosFetchKernel.Decision.Liveness.CheckedProgress as CheckedProgress
import Cardano_network.LeiosFetchKernel.Decision.Liveness.EnabledStages as EnabledStages
import Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyInvariant as NoBodyInvariant
import Cardano_network.LeiosFetchKernel.Decision.Liveness.ReturnedWrite as ReturnedWrite
open import Function using (_∘_)

-- S6 progresses a returned body write to first settlement, possibly by another peer.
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
    using (settle-enabled)
  open NoBodyInvariant Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
    using (reachable-next; acquires?; missing-next)
  module Local = ReturnedWrite.Callback Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  module Scan = CheckedProgress Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches}
    using (WEnabled)
  open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
    using (◇ᵗ-now)

  -- A returned target body gives positive eventual acquisition under the checked obligations.
  s6-settles : ∀ {p q s r jobs size bound} → Reachable s →
    Local.Returned p q r jobs s → kind r ≡ Req₀.body p size bound →
    PointMap.lookup p (ebState (out s)) ≡ just noBody →
    (tr : Trace ⊥ (Sys s)) → Assume p q tr → Fairness p q tr →
    ◇ᵗ (atom (Fires (Acquisition p))) tr
  s6-settles {p} {q} {s} {r} {jobs} {size} {bound} reach returned shape missing tr assume fair =
    StageScan.progress preserve finish tr (reach , returned , missing) assume fair (FairClasses.fair-settle fair)
    where
    -- Track the returned token as long as the EB remains missing.
    Gate : St → Set
    Gate t = Reachable t × Local.Returned p q r jobs t ×
      (PointMap.lookup p (ebState (out t)) ≡ just noBody)

    -- A body token and a missing point enable first settlement at Q.
    enabled : ∀ {t} → Gate t → WEnabled (Acquisition p) (Sys t)
    enabled {t} (_ , token , no-body) =
      settle-enabled {t} {q} {p} {r} {jobs} {size} {bound}
        (cong (proj₂ ∘ proj₂) token) shape no-body

    -- Watch for first settlement at the fixed point by any peer.
    module StageScan = Scan.Stage p q (AcqEb p) Gate (atom (Fires (Acquisition p)))
      (acquires? p) enabled

    -- A quiet legal step preserves the write token and the missing EB state.
    preserve : StageScan.Quiet
    preserve {source} {a} {target} _ _ eq allowed quiet (start , token , no-body) _ _ =
      inj₁
        ( reachable-next {source} {a} {target} start eq
        , Local.returned-stays p q {source} {target} {a} {r} {jobs} {size} {bound}
            token shape no-body allowed quiet eq
        , missing-next {p} {q} {source} {a} {target} start allowed quiet eq no-body )

    -- The watched event is exactly the required acquisition.
    finish : StageScan.Fired
    finish _ _ _ _ hit _ _ _ = ◇ᵗ-now hit
