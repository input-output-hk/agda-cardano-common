{-# OPTIONS --guardedness #-}

-- Progress properties of the raw diagnostic renderer, before hiding.
open import Data.Maybe using (Maybe; just; nothing)
module ConnectionManagement.CSP.DispatcherProgress
  (Configuration Action : Set)
  (advance : Action → Configuration → Maybe Configuration) where

open import Data.List using (map)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Process_Trees using (ExtI)
open import ConnectionManagement.CSP.Dispatcher Configuration Action advance
open import Semantics.LTS {E = Channel} {I = ExtI Channel}
  using (Event; evLabel; evl; √; ev; τ; Diverges)
open import Semantics.Deadlock {E = Channel} {I = ExtI Channel}
  using (IsStuck; HasDeadlock; _⟹∖√⟨_⟩_; embed∖√; ∖√-refl; ∖√-ev)
open import Semantics.DivergenceFree {E = Channel} {I = ExtI Channel}
  using (DivergenceFree)

-- Every reachable residual is another raw dispatcher state with no τ.
raw-divergence-free : ∀ s → DivergenceFree (Process s)
raw-divergence-free s reach diverges with all-exec-inv (embed∖√ reach)
... | as , t , _ , refl , _ = no-τ {c = t} (Diverges.step diverges)

-- Refusing every typed action is exactly deadlock at a raw residual.
all-disabled-stuck : ∀ {s} →
  (∀ a → advance a s ≡ nothing) → IsStuck (Process s)
all-disabled-stuck {s} disabled {l = τ} edge = no-τ {c = s} edge
all-disabled-stuck {s} disabled {l = ev (√ _)} edge = no-tick {c = s} edge
all-disabled-stuck {s} disabled {l = ev (evl (evLabel _ action a))} edge
  with step-inv {c = s} {a = a} edge
... | t , taken , _ with trans (sym (disabled a)) taken
...   | ()

stuck-all-disabled : ∀ {s} → IsStuck (Process s) → ∀ a → advance a s ≡ nothing
stuck-all-disabled stuck a = not-offered-disabled λ { (_ , edge) → stuck edge }

-- The raw path contains visible scheduling steps only.
exec-reach : ∀ {s as t} → Executes s as t →
  Process s ⟹∖√⟨ map (evLabel Action action) as ⟩ Process t
exec-reach done = ∖√-refl
exec-reach (next eq rest) = ∖√-ev (step-intro eq) (exec-reach rest)

-- Retain the actual run and distinguish a stuck endpoint from one refusal.
reachable-stuck : ∀ {s as t} → Executes s as t →
  (∀ a → advance a t ≡ nothing) → HasDeadlock (Process s)
reachable-stuck {as = as} {t = t} run disabled =
  map (evLabel Action action) as , Process t ,
  exec-reach run , all-disabled-stuck disabled
