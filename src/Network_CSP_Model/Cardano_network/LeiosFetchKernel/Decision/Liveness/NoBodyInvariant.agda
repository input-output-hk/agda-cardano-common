{-# OPTIONS --guardedness #-}

open import Data.Bool using (Bool)
open import Data.Nat using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyInvariant
  (Peer Point : Set)
  (_≟ᵖ_ : DecidableEquality Peer)
  (_≟ᴾ_ : DecidableEquality Point)
  (slotOf : Point → ℕ)
  (cap : Peer → ℕ)
  (depth : ℕ)
  (wellFormed : Point → Bool)
  (bodySize : Point → ℕ)
  where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Conditions
  Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.NoBodyStep as NoBodyStep
open NoBodyStep.Preserve Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  using (noBody-step)
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.RequestPoint as RequestPoint
open RequestPoint.Coherence Peer Point _≟ᵖ_ _≟ᴾ_ slotOf cap depth wellFormed bodySize
  using (reachable-head)

open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe using (just)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (Dec; yes; no)

-- A finite run can extend reachability by any one successful native action.
reachable-next : ∀ {s a t} → Reachable s → MachineStep s a t → Reachable t
reachable-next {a = a} (w , run) move = w ++ (a ∷ []) , extend run move
  where
  -- Append the given transition to the witnessed prehistory.
  extend : ∀ {s u t w} → Run s w u → MachineStep u a t → Run s (w ++ (a ∷ [])) t
  extend stop eq = visibleStep eq stop
  extend (internal () _) eq
  extend (visibleStep first rest) eq = visibleStep first (extend rest eq)

-- First settlement at a fixed point is a decidable action class.
acquires? : ∀ p a → Dec (AcqEb p a)
acquires? p (settleBody l point) with point ≟ᴾ p
... | yes refl = yes (l , refl)
... | no other = no (λ { (_ , refl) → other refl })
acquires? p (register _) = no λ { (_ , ()) }
acquires? p (release _) = no λ { (_ , ()) }
acquires? p (exitLater _) = no λ { (_ , ()) }
acquires? p (stopClient _) = no λ { (_ , ()) }
acquires? p (offer _ _ _ _) = no λ { (_ , ()) }
acquires? p (focus _) = no λ { (_ , ()) }
acquires? p (unfocus _) = no λ { (_ , ()) }
acquires? p (prune _) = no λ { (_ , ()) }
acquires? p sweepOffers = no λ { (_ , ()) }
acquires? p wake = no λ { (_ , ()) }
acquires? p (decide _ _ _) = no λ { (_ , ()) }
acquires? p publish = no λ { (_ , ()) }
acquires? p (pop _) = no λ { (_ , ()) }
acquires? p (send _) = no λ { (_ , ()) }
acquires? p (reply _) = no λ { (_ , ()) }
acquires? p (processBody _ _ _) = no λ { (_ , ()) }
acquires? p (processTxs _ _ _) = no λ { (_ , ()) }
acquires? p (fail _) = no λ { (_ , ()) }
acquires? p (writeDone _ _) = no λ { (_ , ()) }
acquires? p (writeDoneWithJobs _ _ _) = no λ { (_ , ()) }
acquires? p (settleExtra _ _) = no λ { (_ , ()) }
acquires? p (settleTxs _ _) = no λ { (_ , ()) }

-- Every checked step short of first settlement keeps a reachable missing body missing.
missing-next : ∀ {p q s a t} → Reachable s → Allowed p q s a →
  (AcqEb p a → ⊥) → MachineStep s a t →
  PointMap.lookup p (ebState (out s)) ≡ just noBody →
  PointMap.lookup p (ebState (out t)) ≡ just noBody
missing-next {p} {q} {s} {a} {t} reach =
  noBody-step {p} {q} {s} {a} {t} (reachable-head reach)

-- If a checked run turns noBody into a pool, its word contains first settlement.
noBody-only-by-settle : ∀ {p q s w t jobs} → Reachable s → CheckedRun p q s w t →
  PointMap.lookup p (ebState (out s)) ≡ just noBody →
  PointMap.lookup p (ebState (out t)) ≡ just (bodyAcquired jobs) →
  Any (AcqEb p) w
noBody-only-by-settle reach end missing acquired with trans (sym missing) acquired
... | ()
noBody-only-by-settle {p} {q} reach (next {a = a} move allowed rest) missing acquired with acquires? p a
... | yes found = here found
... | no quiet = there (noBody-only-by-settle (reachable-next {a = a} reach move) rest
  (missing-next {p} {q} {a = a} reach allowed quiet move missing) acquired)
