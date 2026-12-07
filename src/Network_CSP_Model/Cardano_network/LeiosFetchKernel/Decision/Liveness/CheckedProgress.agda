{-# OPTIONS --guardedness #-}

open import Data.Bool using (Bool)
open import Data.Nat using (ℕ)
open import Relation.Binary using (DecidableEquality)

module Cardano_network.LeiosFetchKernel.Decision.Liveness.CheckedProgress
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
open import Cardano_network.LeiosFetchKernel.Decision.Liveness.WitnessProgress
  {E = Inst.Events} {I = Inst.Branches} using (fair-tail)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ-syntax; _,_; _×_)
open import Data.Unit using (⊤; tt)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (suc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Level using (Level; lift)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches}
  using (WEnabled)
open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
  using (LTLᵗ; frameState; tail; tailIdx; ◇ᵗ-now; ◇ᵗ-later; done; stuck; div)
open import Semantics.WeakBisim {E = Inst.Events} {I = Inst.Branches} using (_═[_]═►_)

-- Observe the native action independently of the propositional successor index.
observed : ∀ {t} → Trace ⊥ t → Maybe Act
observed (step {e = evl (evLabel _ Inst.operation a)} _ _) = just a
observed (step {e = Inst.LTS.√ ()} _ _)
observed (done {r = ()} _)
observed (stuck _) = nothing
observed (div _) = nothing

-- A native prefix exposes a dispatcher successor and the corresponding tail prefix.
PrefixView : ∀ (p : Point) (q : Peer) (n : ℕ) (s : St) {t} →
  (tr : Trace ⊥ t) → Maybe Act → Set₁
PrefixView p q n s tr nothing = Level.Lift _ ⊤
PrefixView p q n s tr (just a) =
  Σ[ u ∈ St ] MachineStep s a u × Allowed p q s a ×
    (tailIdx tr ≡ Sys u) × CheckedPrefix p q n u (tail tr)

-- Recover the first action and the checked suffix without equating coinductive tree indices.
view-prefix : ∀ {p q n s t} {tr : Trace ⊥ t} →
  CheckedPrefix p q (suc n) s tr → PrefixView p q n s tr (observed tr)
view-prefix (leaf {tr = step _ _} ())
view-prefix (leaf {tr = done {r = ()} _} _)
view-prefix (leaf {tr = stuck _} _) = lift tt
view-prefix (leaf {tr = div _} _) = lift tt
view-prefix (more eq allowed prefixes) = _ , eq , allowed , refl , prefixes

-- Prefix evidence for the same observed step has the same dispatcher successor.
checked-tail : ∀ {p q s a t n}
  {move : Sys s ═[ ev (evl (event a)) ]═► Sys t} {rest : ∞Trace ⊥ (Sys t)} →
  MachineStep s a t → CheckedPrefix p q (suc n) s (step move rest) →
  CheckedPrefix p q n t (force rest)
checked-tail eq prefix with view-prefix prefix
... | u , eq′ , _ , _ , prefixes with just-injective (trans (sym eq′) eq)
...   | refl = prefixes

-- The trace restriction record passes through an observed native transition.
assume-tail : ∀ {p q s a t}
  {move : Sys s ═[ ev (evl (event a)) ]═► Sys t} {rest : ∞Trace ⊥ (Sys t)} →
  MachineStep s a t → Assume p q (step move rest) → Assume p q (force rest)
assume-tail {p} {q} {s} {a} {t} {move} {rest} eq assume = record
  { well-formed = Assume.well-formed assume
  ; on-prefix = λ n → checked-tail {p} {q} {s} {a} {t} {n} {move} {rest}
      eq (Assume.on-prefix assume (suc n))
  }

-- Every trace frame reports the source tree as its current state.
frame-source : ∀ {t} (tr : Trace ⊥ t) → frameState (frameOf tr) ≡ t
frame-source (step _ _) = refl
frame-source (done _) = refl
frame-source (stuck _) = refl
frame-source (div _) = refl

-- Carry all service witnesses to the next observed frame.
fairness-tail : ∀ {p q t} {tr : Trace ⊥ t} → Fairness p q tr → Fairness p q (tail tr)
fairness-tail {tr = tr} fair = record
  { fair-wake = fair-tail {tr = tr} (FairClasses.fair-wake fair)
  ; fair-decide = fair-tail {tr = tr} (FairClasses.fair-decide fair)
  ; fair-publish = fair-tail {tr = tr} (FairClasses.fair-publish fair)
  ; fair-pop = fair-tail {tr = tr} (FairClasses.fair-pop fair)
  ; fair-send = fair-tail {tr = tr} (FairClasses.fair-send fair)
  ; fair-reply = fair-tail {tr = tr} (FairClasses.fair-reply fair)
  ; fair-process = fair-tail {tr = tr} (FairClasses.fair-process fair)
  ; fair-write = fair-tail {tr = tr} (FairClasses.fair-write fair)
  ; fair-settle = fair-tail {tr = tr} (FairClasses.fair-settle fair)
  }

-- Follow a checked trace to the first stage action or an alternate success.
module Stage
  (p : Point) (q : Peer) {ℓg}
  (C : Act → Set) (Gate : St → Set) (goal : LTLᵗ ℓg ⊥)
  (in-class? : ∀ a → Dec (C a))
  (enabled : ∀ {s} → Gate s → WEnabled (OnAction C) (Sys s))
  where

  -- Preserve the stage at non-firing steps, or recognize an alternate success at the tail.
  Quiet : Set _
  Quiet = ∀ {s a t}
    (move : Sys s ═[ ev (evl (event a)) ]═► Sys t) (rest : ∞Trace ⊥ (Sys t)) →
    MachineStep s a t → Allowed p q s a → ¬ C a → Gate s →
    Assume p q (force rest) → Fairness p q (force rest) →
    Gate t ⊎ ◇ᵗ goal (step move rest)

  -- Consume an actual firing, with the continuation free to use its successor.
  Fired : Set _
  Fired = ∀ {s a t}
    (move : Sys s ═[ ev (evl (event a)) ]═► Sys t) (rest : ∞Trace ⊥ (Sys t)) →
    MachineStep s a t → Allowed p q s a → C a → Gate s →
    Assume p q (force rest) → Fairness p q (force rest) → ◇ᵗ goal (step move rest)

  -- Inspect the finite witness prefix only until the first progress.
  scan : ∀ {s} → Quiet → Fired → (tr : Trace ⊥ (Sys s)) → Gate s →
    Assume p q tr → Fairness p q tr →
    ◇ᵗ (atom (FiresOrDisabled (OnAction C))) tr → ◇ᵗ goal tr
  scan {s} _ _ tr gate _ _ (◇ᵗ-now (inj₂ disabled)) =
    ⊥-elim (disabled (subst (WEnabled (OnAction C))
      (sym (frame-source tr)) (enabled {s} gate)))
  scan _ _ (done {r = ()} _) _ _ _ _
  scan _ _ (stuck _) _ _ _ (◇ᵗ-now (inj₁ (lift ())))
  scan _ _ (div _) _ _ _ (◇ᵗ-now (inj₁ (lift ())))
  scan quiet fired tr@(stuck _) gate assume fair (◇ᵗ-later future) =
    ◇ᵗ-later (scan quiet fired tr gate assume fair future)
  scan quiet fired tr@(div _) gate assume fair (◇ᵗ-later future) =
    ◇ᵗ-later (scan quiet fired tr gate assume fair future)
  scan _ _ (step {e = Inst.LTS.√ ()} _ _) _ _ _ _
  scan {s} quiet fired tr@(step {e = evl (evLabel _ Inst.operation a)} move rest)
    gate assume fair (◇ᵗ-now (inj₁ (lift hit)))
    with view-prefix (Assume.on-prefix assume 1)
  ... | t , eq , allowed , refl , _ =
    fired move rest eq allowed hit gate (assume-tail {p} {q} {s} {a} {t} {move} {rest} eq assume)
      (fairness-tail {tr = tr} fair)
  scan {s} quiet fired tr@(step {e = evl (evLabel _ Inst.operation a)} move rest)
    gate assume fair (◇ᵗ-later future)
    with view-prefix (Assume.on-prefix assume 1)
  ... | t , eq , allowed , refl , _ with in-class? a
  ...   | yes hit =
    fired move rest eq allowed hit gate (assume-tail {p} {q} {s} {a} {t} {move} {rest} eq assume)
      (fairness-tail {tr = tr} fair)
  ...   | no absent with quiet {s} {a} {t} move rest eq allowed absent gate
      (assume-tail {p} {q} {s} {a} {t} {move} {rest} eq assume) (fairness-tail {tr = tr} fair)
  ...     | inj₂ reached = reached
  ...     | inj₁ stays = ◇ᵗ-later (scan quiet fired (force rest) stays
      (assume-tail {p} {q} {s} {a} {t} {move} {rest} eq assume) (fairness-tail {tr = tr} fair) future)

  -- Apply witness-producing fairness from the current boundary.
  progress : ∀ {s} → Quiet → Fired → (tr : Trace ⊥ (Sys s)) → Gate s →
    Assume p q tr → Fairness p q tr → FairW (OnAction C) tr → ◇ᵗ goal tr
  progress quiet fired tr gate assume fair service =
    scan quiet fired tr gate assume fair (service 0)
