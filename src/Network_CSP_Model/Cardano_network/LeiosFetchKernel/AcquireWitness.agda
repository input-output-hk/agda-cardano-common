{-# OPTIONS --guardedness #-}

-- Model runs and process traces for the windows at R:383-405 and R:684-699.
-- See README.md for the citation key.
module Cardano_network.LeiosFetchKernel.AcquireWitness where

open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Cardano_network.LeiosFetchKernel.Acquire

-- The trace relation for the as-built policy.
module AsBuiltTraces = Traces AsBuilt

-- The trace relation for the masked policy.
module MaskedTraces = Traces Masked

-- The second peer requests the body after the first peer's cancellation.
dupEb-word : List Act
dupEb-word =
  request pa ∷ enter pa ∷ acqEb pa ∷ cancel pa ∷
  request pb ∷ enter pb ∷ acqEb pb ∷ install pb ∷ []

-- Both body emissions survive, and the second peer installs the body.
dupEb-end : St
dupEb-end = st (bodyAcq 1) nothing dead idle 2 0

-- The as-built callback can emit twice for the same point.
dupEb : Run AsBuilt s₀ dupEb-word dupEb-end
dupEb =
  visibleStep {m = AsBuilt} {t = st noBody nothing awaitB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) enteredB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) emittedB idle 1 0} refl $
  visibleStep {t = st noBody nothing dead idle 1 0} refl $
  visibleStep {t = st noBody nothing dead awaitB 1 0} refl $
  visibleStep {t = st noBody (just (pb , noBody)) dead enteredB 1 0} refl $
  visibleStep {t = st noBody (just (pb , noBody)) dead emittedB 2 0} refl $
  visibleStep {t = dupEb-end} refl stop

-- The dupEb run is an observable process trace.
dupEb-trace :
  Sys AsBuilt s₀ AsBuiltTraces.⟹∖√⟨ map (event {m = AsBuilt}) dupEb-word ⟩
    Sys AsBuilt dupEb-end
dupEb-trace = run-intro AsBuilt {es = dupEb-word} dupEb

-- The trace contains exactly two body emissions.
dupEb-count : nAcqEb dupEb-word ≡ 2
dupEb-count = refl

-- The second body request is already in flight when the first callback enters.
dupEb-redundant-word : List Act
dupEb-redundant-word =
  request pa ∷ request pb ∷ enter pa ∷ acqEb pa ∷
  cancel pa ∷ enter pb ∷ acqEb pb ∷ install pb ∷ []

-- An outstanding redundant request can emit again without a new request after cancellation.
dupEb-redundant : Run AsBuilt s₀ dupEb-redundant-word dupEb-end
dupEb-redundant =
  visibleStep {m = AsBuilt} {t = st noBody nothing awaitB idle 0 0} refl $
  visibleStep {t = st noBody nothing awaitB awaitB 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) enteredB awaitB 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) emittedB awaitB 1 0} refl $
  visibleStep {t = st noBody nothing dead awaitB 1 0} refl $
  visibleStep {t = st noBody (just (pb , noBody)) dead enteredB 1 0} refl $
  visibleStep {t = st noBody (just (pb , noBody)) dead emittedB 2 0} refl $
  visibleStep {t = dupEb-end} refl stop

-- The dupEb-redundant run is an observable process trace.
dupEb-redundant-trace :
  Sys AsBuilt s₀ AsBuiltTraces.⟹∖√⟨ map (event {m = AsBuilt}) dupEb-redundant-word ⟩
    Sys AsBuilt dupEb-end
dupEb-redundant-trace = run-intro AsBuilt {es = dupEb-redundant-word} dupEb-redundant

-- The redundant request trace also contains exactly two body emissions.
dupEb-redundant-count : nAcqEb dupEb-redundant-word ≡ 2
dupEb-redundant-count = refl

-- The analogous cancellation window opens while settling the sole transaction job.
dupTxs-word : List Act
dupTxs-word =
  request pa ∷ enter pa ∷ acqEb pa ∷ install pa ∷
  request pa ∷ enter pa ∷ acqTxs pa ∷ cancel pa ∷
  request pb ∷ enter pb ∷ acqTxs pb ∷ install pb ∷ []

-- The second peer completes the job after two transaction emissions.
dupTxs-end : St
dupTxs-end = st (bodyAcq 0) nothing dead idle 1 2

-- The as-built transaction callback can emit twice for the same point.
dupTxs : Run AsBuilt s₀ dupTxs-word dupTxs-end
dupTxs =
  visibleStep {m = AsBuilt} {t = st noBody nothing awaitB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) enteredB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) emittedB idle 1 0} refl $
  visibleStep {t = st (bodyAcq 1) nothing idle idle 1 0} refl $
  visibleStep {t = st (bodyAcq 1) nothing awaitT idle 1 0} refl $
  visibleStep {t = st (bodyAcq 1) (just (pa , (bodyAcq 1))) enteredT idle 1 0} refl $
  visibleStep {t = st (bodyAcq 1) (just (pa , (bodyAcq 1))) emittedT idle 1 1} refl $
  visibleStep {t = st (bodyAcq 1) nothing dead idle 1 1} refl $
  visibleStep {t = st (bodyAcq 1) nothing dead awaitT 1 1} refl $
  visibleStep {t = st (bodyAcq 1) (just (pb , (bodyAcq 1))) dead enteredT 1 1} refl $
  visibleStep {t = st (bodyAcq 1) (just (pb , (bodyAcq 1))) dead emittedT 1 2} refl $
  visibleStep {t = dupTxs-end} refl stop

-- The dupTxs run is an observable process trace.
dupTxs-trace :
  Sys AsBuilt s₀ AsBuiltTraces.⟹∖√⟨ map (event {m = AsBuilt}) dupTxs-word ⟩
    Sys AsBuilt dupTxs-end
dupTxs-trace = run-intro AsBuilt {es = dupTxs-word} dupTxs

-- The trace contains exactly two transaction emissions.
dupTxs-count : nAcqTxs dupTxs-word ≡ 2
dupTxs-count = refl

-- Under masking a single peer completes both the body and the transaction job.
masked-happy-word : List Act
masked-happy-word =
  request pa ∷ enter pa ∷ acqEb pa ∷ install pa ∷
  request pa ∷ enter pa ∷ acqTxs pa ∷ install pa ∷ []

-- The masked happy path installs a body with zero pending jobs.
masked-happy-end : St
masked-happy-end = st (bodyAcq 0) nothing idle idle 1 1

-- Both masked callbacks still run to completion.
masked-happy : Run Masked s₀ masked-happy-word masked-happy-end
masked-happy =
  visibleStep {m = Masked} {t = st noBody nothing awaitB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) enteredB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) emittedB idle 1 0} refl $
  visibleStep {t = st (bodyAcq 1) nothing idle idle 1 0} refl $
  visibleStep {t = st (bodyAcq 1) nothing awaitT idle 1 0} refl $
  visibleStep {t = st (bodyAcq 1) (just (pa , (bodyAcq 1))) enteredT idle 1 0} refl $
  visibleStep {t = st (bodyAcq 1) (just (pa , (bodyAcq 1))) emittedT idle 1 1} refl $
  visibleStep {t = masked-happy-end} refl stop

-- The masked-happy run is an observable process trace.
masked-happy-trace :
  Sys Masked s₀ MaskedTraces.⟹∖√⟨ map (event {m = Masked}) masked-happy-word ⟩
    Sys Masked masked-happy-end
masked-happy-trace = run-intro Masked {es = masked-happy-word} masked-happy

-- No transaction jobs remain after both masked callbacks finish.
masked-happy-complete : eb masked-happy-end ≡ bodyAcq 0
masked-happy-complete = refl

-- The first peer can be cancelled before entering the masked callback.
masked-cancel-refetch-word : List Act
masked-cancel-refetch-word =
  request pa ∷ cancel pa ∷ request pb ∷ enter pb ∷ acqEb pb ∷ install pb ∷ []

-- The surviving peer installs the body after a single emission.
masked-cancel-refetch-end : St
masked-cancel-refetch-end = st (bodyAcq 1) nothing dead idle 1 0

-- The masked policy permits cancellation outside the lock and a subsequent refetch.
masked-cancel-refetch : Run Masked s₀ masked-cancel-refetch-word masked-cancel-refetch-end
masked-cancel-refetch =
  visibleStep {m = Masked} {t = st noBody nothing awaitB idle 0 0} refl $
  visibleStep {t = st noBody nothing dead idle 0 0} refl $
  visibleStep {t = st noBody nothing dead awaitB 0 0} refl $
  visibleStep {t = st noBody (just (pb , noBody)) dead enteredB 0 0} refl $
  visibleStep {t = st noBody (just (pb , noBody)) dead emittedB 1 0} refl $
  visibleStep {t = masked-cancel-refetch-end} refl stop

-- The masked-cancel-refetch run is an observable process trace.
masked-cancel-refetch-trace :
  Sys Masked s₀ MaskedTraces.⟹∖√⟨ map (event {m = Masked}) masked-cancel-refetch-word ⟩
    Sys Masked masked-cancel-refetch-end
masked-cancel-refetch-trace = run-intro Masked {es = masked-cancel-refetch-word} masked-cancel-refetch

-- This prefix reaches the critical interval between body emission and installation.
window-word : List Act
window-word = request pa ∷ enter pa ∷ acqEb pa ∷ []

-- The body remains uninstalled even though its emission is observable.
window-state : St
window-state = st noBody (just (pa , noBody)) emittedB idle 1 0

-- The as-built run reaches the pre-installation state.
window-as-built-run : Run AsBuilt s₀ window-word window-state
window-as-built-run =
  visibleStep {m = AsBuilt} {t = st noBody nothing awaitB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) enteredB idle 0 0} refl $
  visibleStep {t = window-state} refl stop

-- The masked run reaches the same pre-installation state.
window-masked-run : Run Masked s₀ window-word window-state
window-masked-run =
  visibleStep {m = Masked} {t = st noBody nothing awaitB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) enteredB idle 0 0} refl $
  visibleStep {t = window-state} refl stop

-- The window-as-built-run run is an observable process trace.
window-as-built-trace :
  Sys AsBuilt s₀ AsBuiltTraces.⟹∖√⟨ map (event {m = AsBuilt}) window-word ⟩
    Sys AsBuilt window-state
window-as-built-trace = run-intro AsBuilt {es = window-word} window-as-built-run

-- The window-masked-run run is an observable process trace.
window-masked-trace :
  Sys Masked s₀ MaskedTraces.⟹∖√⟨ map (event {m = Masked}) window-word ⟩
    Sys Masked window-state
window-masked-trace = run-intro Masked {es = window-word} window-masked-run

-- The as-built callback can roll back after the body emission.
window-open : step AsBuilt window-state (cancel pa) ≡ just (st noBody nothing dead idle 1 0)
window-open = refl

-- Masking blocks cancellation by the holder in that state.
window-closed : step Masked window-state (cancel pa) ≡ nothing
window-closed = refl
