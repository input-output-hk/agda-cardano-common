{-# OPTIONS --guardedness #-}

open import Data.Bool using (Bool)
open import Data.Nat using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Cardano_network.LeiosFetchKernel.Decision.Liveness.BodyProcessing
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
open import Data.Bool using (true; false; not; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (nothing; just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (_≤ᵇ_; _≡ᵇ_)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Nullary using (does; yes; no)

-- An accepted body reply refunds its request and may start a write.
-- EB entries stay unchanged until the separate settlement callback.
accepted-body-keeps-eb : ∀ {s t l p} → MachineStep s (processBody l p true) t →
  ebState (out t) ≡ ebState (out s)
accepted-body-keeps-eb {s} {l = l} {p = p} move with lookup′ l (arrived s)
... | [] with move
...   | ()
accepted-body-keeps-eb {s} {l = l} {p = p} move | r ∷ rest with kind r in kind-eq
... | txs _ _ with move
...   | ()
accepted-body-keeps-eb {s} {l = l} {p = p} move | r ∷ rest | Req₀.body point size bound
  with does (p ≟ᴾ point) ∧ wellFormed point ∧ (bodySize point ≤ᵇ bound)
... | false with move
...   | ()
accepted-body-keeps-eb {s} {l = l} {p = p} move
  | r ∷ rest | Req₀.body point size bound | true
  with PeerMap.lookup l (requestedBytes (out s))
... | nothing with PointMap.lookup (pt r) (ebState (out s))
...   | just noBody = cong (λ u → ebState (out u)) (sym (just-injective move))
...   | just (bodyAcquired _) with bodySize (pt r) ≡ᵇ charge r
...     | true = cong (λ u → ebState (out u)) (sym (just-injective move))
...     | false = cong (λ u → ebState (out u)) (sym (just-injective move))
accepted-body-keeps-eb {s} {l = l} {p = p} move
  | r ∷ rest | Req₀.body point size bound | true | nothing | nothing
  with bodySize (pt r) ≡ᵇ charge r
... | true = cong (λ u → ebState (out u)) (sym (just-injective move))
... | false = cong (λ u → ebState (out u)) (sym (just-injective move))
accepted-body-keeps-eb {s} {l = l} {p = p} move
  | r ∷ rest | Req₀.body point size bound | true | just charged
  with PointMap.lookup (pt r) (ebState (out s))
... | just noBody = cong (λ u → ebState (out u)) (sym (just-injective move))
... | just (bodyAcquired _) with bodySize (pt r) ≡ᵇ charge r
...   | true = cong (λ u → ebState (out u)) (sym (just-injective move))
...   | false = cong (λ u → ebState (out u)) (sym (just-injective move))
accepted-body-keeps-eb {s} {l = l} {p = p} move
  | r ∷ rest | Req₀.body point size bound | true | just charged | nothing
  with bodySize (pt r) ≡ᵇ charge r
... | true = cong (λ u → ebState (out u)) (sym (just-injective move))
... | false = cong (λ u → ebState (out u)) (sym (just-injective move))

-- A9 rules out the only disposition on a target-labelled reply that can
-- install an EB state before settlement.
target-processing-keeps-eb : ∀ {s t l p q ok} →
  Allowed p q s (processBody l p ok) → MachineStep s (processBody l p ok) t →
  ebState (out t) ≡ ebState (out s)
target-processing-keeps-eb {s} {t} {l} {p} allowed move with allowed refl
... | refl = accepted-body-keeps-eb {s} {t} {l} {p} move

-- The arrival token's ghost point agrees with the requested body point.
BodyHeadPoint : St → Peer → Set
BodyHeadPoint s l =
  ∀ {r rest point size bound} → lookup′ l (arrived s) ≡ r ∷ rest →
  kind r ≡ Req₀.body point size bound → pt r ≡ point

-- Installing the pool for a distinct point leaves the target lookup alone.
acquire-keeps-other : ∀ changed target jobs o → changed ≢ target →
  PointMap.lookup target (ebState (acquireEbBody changed jobs o)) ≡
  PointMap.lookup target (ebState o)
acquire-keeps-other changed target jobs o different with changed ≟ᴾ target
... | yes same = ⊥-elim (different same)
... | no _ = refl

-- A rejection contradicts A9 when the ghost point is the target.
reject-different : ∀ {r point p} → pt r ≡ point →
  (point ≡ p → false ≡ true) → pt r ≢ p
reject-different head-point a9 same with a9 (trans (sym head-point) same)
... | ()

-- A9 and the matching head point protect the target even when another body is rejected.
process-keeps-target : ∀ {s t l p q point ok} →
  BodyHeadPoint s l → Allowed p q s (processBody l point ok) →
  MachineStep s (processBody l point ok) t →
  PointMap.lookup p (ebState (out t)) ≡ PointMap.lookup p (ebState (out s))
process-keeps-target {s} {t} {l} {p} {point = label} {ok = true} _ _ move =
  cong (PointMap.lookup p) (accepted-body-keeps-eb {s} {t} {l} {label} move)
process-keeps-target {s} {t} {l} {p} {point = label} {ok = false} coherent allowed move
  with lookup′ l (arrived s)
... | [] with move
...   | ()
process-keeps-target {s} {t} {l} {p} {point = label} {ok = false} coherent allowed move
  | r ∷ rest with kind r in kind-eq
... | txs _ _ with move
...   | ()
process-keeps-target {s} {t} {l} {p} {point = label} {ok = false} coherent allowed move
  | r ∷ rest | Req₀.body point size bound with label ≟ᴾ point
... | no _ with move
...   | ()
process-keeps-target {s} {t} {l} {p} {point = label} {ok = false} coherent allowed move
  | r ∷ rest | Req₀.body point size bound | yes refl
  with wellFormed point ∧ not (bodySize point ≤ᵇ bound)
... | false with move
...   | ()
process-keeps-target {s} {t} {l} {p} {point = label} {ok = false} coherent allowed move
  | r ∷ rest | Req₀.body point size bound | yes refl | true
  with PeerMap.lookup l (requestedBytes (out s))
... | nothing =
  trans (cong (λ u → PointMap.lookup p (ebState (out u))) (sym (just-injective move)))
    (acquire-keeps-other (pt r) p [] (out s) (reject-different {r = r} {point = point} {p = p} (coherent {r = r} {rest = rest} refl kind-eq) allowed))
... | just _ =
  trans (cong (λ u → PointMap.lookup p (ebState (out u))) (sym (just-injective move)))
    (acquire-keeps-other (pt r) p [] (out s) (reject-different {r = r} {point = point} {p = p} (coherent {r = r} {rest = rest} refl kind-eq) allowed))

-- A first settlement installs the returned job pool at the missing point.
settlement-installs : ∀ {s t l p} → MachineStep s (settleBody l p) t →
  Σ[ jobs ∈ JobPool ] (PointMap.lookup p (ebState (out s)) ≡ just noBody) ×
    (ebState (out t) ≡ ebState (acquireEbBody p jobs (out s)))
settlement-installs {s} {l = l} {p = p} move with PeerMap.lookup l (written s)
... | nothing with move
...   | ()
settlement-installs {s} {l = l} {p = p} move | just (r , jobs) with kind r
... | txs _ _ with move
...   | ()
settlement-installs {s} {l = l} {p = p} move
  | just (r , jobs) | Req₀.body point size bound with p ≟ᴾ point
... | no _ with move
...   | ()
settlement-installs {s} {l = l} {p = p} move
  | just (r , jobs) | Req₀.body point size bound | yes refl
  with PointMap.lookup point (ebState (out s))
... | nothing with move
...   | ()
settlement-installs {s} {l = l} {p = p} move
  | just (r , jobs) | Req₀.body point size bound | yes refl | just (bodyAcquired _)
  with move
... | ()
settlement-installs {s} {l = l} {p = p} move
  | just (r , jobs) | Req₀.body point size bound | yes refl | just noBody
  with bodySize (pt r) ≡ᵇ charge r
... | true = jobs , refl , cong (λ u → ebState (out u)) (sym (just-injective move))
... | false = jobs , refl , cong (λ u → ebState (out u)) (sym (just-injective move))

-- A first settlement at another point leaves the target lookup alone.
settlement-keeps-other : ∀ {s t l point p} → point ≢ p →
  MachineStep s (settleBody l point) t →
  PointMap.lookup p (ebState (out t)) ≡ PointMap.lookup p (ebState (out s))
settlement-keeps-other {s} {t} {l} {point} {p} different move
  with settlement-installs {s} {t} {l} {point} move
... | jobs , _ , effect =
  trans (cong (PointMap.lookup p) effect) (acquire-keeps-other point p jobs (out s) different)
