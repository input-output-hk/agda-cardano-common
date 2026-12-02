{-# OPTIONS --guardedness #-}

-- Safety of the masked fork and STM registration slice on patched main.
module ConnectionManagement.Properties.MainHandlerRegistry where

open import Data.Empty using (⊥-elim)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum using (_⊎_; inj₁; inj₂; map₁)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Class.DecEq using (_≟_)
open import ConnectionManagement.Domain using (DecEq-Id)
open import ConnectionManagement.Rules.MainHandlerRegistry

-- A result is a physical Async result. A pending child is either still
-- owned by the registering parent or present in the registry.
Accounted : State → Set
Accounted s = ∀ {w} → w ∈ born s → w ∉ results s →
  w ∈ registering s ⊎ w ∈ registry s

-- Registration handles the selected child and retains all other pending work.
step-accounted : ∀ {s t} → Step s t → Accounted s → Accounted t
step-accounted (fork _ _) covered (here refl) pending = inj₁ (here refl)
step-accounted (fork _ _) covered (there born) pending =
  map₁ there (covered born pending)
step-accounted (register {s} v _) covered {w} birth pending with covered birth pending
... | inj₂ held = inj₂ (there (∈-filter⁺ (pending? (results s)) held pending))
... | inj₁ held with w ≟ v
...   | yes refl = inj₂ (here refl)
...   | no different = inj₁ (∈-filter⁺ (different? v) held different)
step-accounted (publishResult _ _ _) covered birth pending =
  covered birth (λ result → pending (there result))
step-accounted (failInboundFork _ _ _ _ _) covered = covered
step-accounted (mapStep _) covered = covered

-- The invariant holds at every finite execution prefix from empty startup.
runs-accounted : ∀ {s t} → Star Step s t → Accounted s → Accounted t
runs-accounted ε covered = covered
runs-accounted (edge ◅ rest) covered = runs-accounted rest (step-accounted edge covered)

initialized-accounted : ∀ {s} → Star Step initial s → Accounted s
initialized-accounted run = runs-accounted run (λ ())

-- A published result stays observable across map operations and registry GC.
step-retains-result : ∀ {s t w} → Step s t → w ∈ results s → w ∈ results t
step-retains-result (fork _ _) ready = ready
step-retains-result (register _ _) ready = ready
step-retains-result (publishResult _ _ _) ready = there ready
step-retains-result (failInboundFork _ _ _ _ _) ready = ready
step-retains-result (mapStep _) ready = ready

runs-retain-result : ∀ {s t w} → Star Step s t → w ∈ results s → w ∈ results t
runs-retain-result ε ready = ready
runs-retain-result (edge ◅ rest) ready = runs-retain-result rest (step-retains-result edge ready)

-- Polling in the registration STM retains any handle with an empty result.
step-retains-pending : ∀ {s t w} → Step s t → w ∈ registry s →
  w ∉ results t → w ∈ registry t
step-retains-pending (fork _ _) held _ = held
step-retains-pending (register {s} _ _) held pending =
  there (∈-filter⁺ (pending? (results s)) held pending)
step-retains-pending (publishResult _ _ _) held _ = held
step-retains-pending (failInboundFork _ _ _ _ _) held _ = held
step-retains-pending (mapStep _) held _ = held

-- Once registered, a handler whose result is still pending remains registered
-- throughout any suffix, including map deletion, replacement and rollback.
registered-pending-persists : ∀ {s t w} → Star Step s t → w ∈ registry s →
  w ∉ results t → w ∈ registry t
registered-pending-persists ε held _ = held
registered-pending-persists (edge ◅ rest) held pending =
  registered-pending-persists rest
    (step-retains-pending edge held (λ ready → pending (runs-retain-result rest ready))) pending

-- At a boundary with no outstanding registration for this child, a pending
-- physical birth must be discoverable in the registry.
pending-at-boundary : ∀ {s w} → Star Step initial s → w ∈ born s →
  w ∉ results s → w ∉ registering s → w ∈ registry s
pending-at-boundary run birth pending outside with initialized-accounted run birth pending
... | inj₁ held = ⊥-elim (outside held)
... | inj₂ held = held
