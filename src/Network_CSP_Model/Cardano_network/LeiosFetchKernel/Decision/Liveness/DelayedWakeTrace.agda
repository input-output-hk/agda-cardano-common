{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeTrace where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Unit using (tt)
open import Function using (_∘_)

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.DelayedWakeRun

-- Scan an arbitrary Boolean stream; each false bit is one (model-level) orphan offer.
await : (ℕ → Bool) → ∀ h → Trace ⊥ (Sys (waiting-at h))

-- Suspend the next test without bounding how many false bits can precede it.
await-rest : (ℕ → Bool) → ∀ h → ∞Trace ⊥ (Sys (waiting-at h))

await b h with b zero
... | true = resume h
... | false = step {t = Sys (waiting-at h)} {e = evl (event (orphanOffer h))}
  {t' = Sys (waiting-at (suc h))}
  (visible {s = waiting-at h} {a = orphanOffer h} {t = waiting-at (suc h)} (wait-tick h))
  (await-rest (b ∘ suc) (suc h))

force (await-rest b h) = await b h

-- Prefix checking follows each false bit or the finite resumption path.
await-allowed : ∀ b h n → CheckedPrefix 7 0 n (waiting-at h) (await b h)
await-allowed b h zero = empty
await-allowed b h (suc n) with b zero
... | true = resume-allowed h (suc n)
... | false = more {s = waiting-at h} {a = orphanOffer h} {t = waiting-at (suc h)}
  (wait-tick h) (λ ()) (await-allowed (b ∘ suc) (suc h) n)

