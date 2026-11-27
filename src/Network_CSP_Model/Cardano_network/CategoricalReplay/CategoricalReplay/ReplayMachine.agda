{-# OPTIONS --safe #-}

-- Explicit-step categorical machines for existing replay specifications.
-- Silent replay steps are reconstruction actions, never invented log rows.
module CategoricalReplay.ReplayMachine where

open import Level using (0ℓ)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; Σ-syntax)
open import Function.Bundles using (_⇔_; mk⇔)
open import CategoricalCrypto.Channel.Core using (Channel; _⇿_; I; _⊗₀_)
open import CategoricalCrypto.Channel.Selection using (ϵ; _⊗R; _↑ᵢ_; _↑ₒ_)
open import CategoricalCrypto.Machine.Core using (Machine; MkMachine; MachineType; _⊗ᵀ_)
import CategoricalCrypto.Machine.Trace as Trace
open import Semantics.Replay using (Replay; module Traces)

-- The concrete machine interface in categorical-crypto currently uses Set₀.
module Adapt {S E : Set} (R : Replay 0ℓ S E) where
  open Replay R using (_-[_]→_; _-τ→_)
  module Original = Traces R

  -- Both Send and Recv are observed protocol events, carried by E unchanged.
  -- A later reconstruction layer must explicitly supply the silent actions.
  data Action : Set where
    internal : Action
    event    : E → Action

  -- Each visible action echoes its event; internal actions emit nothing.
  Interface : Channel
  Interface = Action ⇿ E

  -- Select the nonempty interface of a Machine Interface I.
  input : Action → Channel.inType (Interface ⊗ᵀ I)
  input a = ϵ ⊗R ↑ᵢ a

  output : E → Channel.outType (Interface ⊗ᵀ I)
  output e = ϵ ⊗R ↑ₒ e

  -- These constructors reuse the original relations, including every premise.
  data Step : MachineType Interface I S where
    silent-step : ∀ {s t} → s -τ→ t → Step s (input internal) nothing t
    event-step  : ∀ {s t e} → s -[ e ]→ t →
                  Step s (input (event e)) (just (output e)) t

  machine : Machine Interface I
  machine = MkMachine Step

  -- Machine.Trace exports Run through an anonymous parameterized section.
  module MachineTrace where
    Run : S → List (Trace.Input machine × Maybe (Trace.Output machine)) → S → Set
    Run = Trace.Run machine
    open Trace public using (done; _∷_)

  -- Labels are the actual labels of Machine.Trace.Run, with typed channels.
  Labels : Set
  Labels = List (Trace.Input machine × Maybe (Trace.Output machine))

  -- Observation erases only the explicitly reconstructed silent steps.
  -- A visible event is preserved exactly, including Send/Recv and all fields.
  data Observes : Labels → List E → Set where
    empty       : Observes [] []
    hide-silent : ∀ {ls es} → Observes ls es →
                  Observes ((input internal , nothing) ∷ ls) es
    keep-event  : ∀ {ls es e} → Observes ls es →
                  Observes ((input (event e) , just (output e)) ∷ ls) (e ∷ es)

  -- Every machine run projects to an original weak trace with the SAME target.
  project : ∀ {s t ls} → MachineTrace.Run s ls t →
            Σ[ es ∈ List E ] (Observes ls es × Original._⇒⟨_⟩_ s es t)
  project MachineTrace.done = [] , empty , Original.done
  project (MachineTrace._∷_ (silent-step st) run) with project run
  ... | es , obs , original = es , hide-silent obs , Original.tau st original
  project (MachineTrace._∷_ (event-step st) run) with project run
  ... | es , obs , original = _ ∷ es , keep-event obs , Original.vis st original

  -- Every original execution has an explicit machine expansion, same target.
  realize : ∀ {s t es} → Original._⇒⟨_⟩_ s es t →
            Σ[ ls ∈ Labels ] (MachineTrace.Run s ls t × Observes ls es)
  realize Original.done = [] , MachineTrace.done , empty
  realize (Original.tau st run) with realize run
  ... | ls , expanded , obs = _ ∷ ls , MachineTrace._∷_ (silent-step st) expanded , hide-silent obs
  realize (Original.vis st run) with realize run
  ... | ls , expanded , obs = _ ∷ ls , MachineTrace._∷_ (event-step st) expanded , keep-event obs

  -- Unfold only the channel sum representation when aligning equal labels.
  opaque
    unfolding _⊗₀_

    -- Soundness for a supplied observation.
    sound : ∀ {s t ls es} → MachineTrace.Run s ls t → Observes ls es →
            Original._⇒⟨_⟩_ s es t
    sound MachineTrace.done empty = Original.done
    sound (MachineTrace._∷_ (silent-step st) run) (hide-silent obs) =
      Original.tau st (sound run obs)
    sound (MachineTrace._∷_ (event-step st) run) (keep-event obs) =
      Original.vis st (sound run obs)

  -- Acceptance remains existential in BOTH silent expansion and final state.
  ObservedRun : S → List E → Set
  ObservedRun s es = Σ[ ls ∈ Labels ] Σ[ t ∈ S ]
                      (MachineTrace.Run s ls t × Observes ls es)

  -- No decider, hint inference, or termination claim is hidden in this theorem.
  bridge : ∀ {s es} → Original.HasTrace s es ⇔ ObservedRun s es
  bridge = mk⇔ forward backward
    where
    forward : ∀ {s es} → Original.HasTrace s es → ObservedRun s es
    forward (t , run) with realize run
    ... | ls , expanded , obs = ls , t , expanded , obs

    backward : ∀ {s es} → ObservedRun s es → Original.HasTrace s es
    backward (ls , t , run , obs) = t , sound run obs
