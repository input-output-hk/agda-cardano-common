{-# OPTIONS --guardedness #-}

-- The alternative ordering moves emission after the callback in R:383-405.
-- See README.md for the citation key and the asynchronous cancellation path (A2).
module Cardano_network.LeiosFetchKernel.AcquireLost where

open import Data.Bool using (false; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (zero; suc)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

open import Cardano_network.LeiosFetchKernel.Acquire

-- The body is installed, but the peer died before emitting its acquisition.
tLost : St
tLost = st (bodyAcq 1) nothing dead idle 0 0

-- Cancellation can occur after installation and before emission in EmitAfter.
lost-run : Run EmitAfter s₀ (request pa ∷ enter pa ∷ install pa ∷ cancel pa ∷ []) tLost
lost-run =
  visibleStep {m = EmitAfter} {t = st noBody nothing awaitB idle 0 0} refl $
  visibleStep {t = st noBody (just (pa , noBody)) enteredB idle 0 0} refl $
  visibleStep {t = st (bodyAcq 1) nothing installedB idle 0 0} refl $
  visibleStep {t = tLost} refl stop

private
  -- Exclude the phases that can install a body or emit its acquisition in EmitAfter.
  NoBodyWork : Phase → Set
  NoBodyWork enteredB = ⊥
  NoBodyWork installedB = ⊥
  NoBodyWork _ = ⊤

  -- Outstanding and saved states both retain the installed body.
  record LostInv (s : St) : Set where
    constructor lost-inv
    field
      body-present : eb s ≢ noBody
      body-count-zero : nEb s ≡ 0
      phases-safe : ∀ p → NoBodyWork (ph p s)
      saved-body-present : ∀ {p} → lock s ≢ just (p , noBody)

  open LostInv

  -- After the cancellation neither peer has a body callback to complete.
  initially-lost : LostInv tLost
  initially-lost = lost-inv (λ ()) refl (λ { pa → tt; pb → tt }) (λ ())

  -- Replacing one peer's phase preserves the other peer's phase proof.
  after-phase : ∀ {s} p {k} → NoBodyWork k → LostInv s → LostInv (setPhase p k s)
  after-phase pa ok i =
    lost-inv (body-present i) (body-count-zero i)
      (λ { pa → ok; pb → phases-safe i pb }) (saved-body-present i)
  after-phase pb ok i =
    lost-inv (body-present i) (body-count-zero i)
      (λ { pa → phases-safe i pa; pb → ok }) (saved-body-present i)

  -- Releasing the lock with a body keeps the invariant.
  after-release : ∀ {s} b → b ≢ noBody → LostInv s →
    LostInv (record s { eb = b; lock = nothing })
  after-release b present i =
    lost-inv present (body-count-zero i)
      (λ { pa → phases-safe i pa; pb → phases-safe i pb }) (λ ())

  -- Each successful step preserves the invariant, while a disabled action needs no proof.
  data Checked : Maybe St → Set where
    disabled : Checked nothing
    preserved : ∀ {t} → LostInv t → Checked (just t)

  -- With a body installed, a new request can only ask for transactions.
  request-checked : ∀ {s} p k l b → b ≢ noBody → LostInv s →
    Checked (requestStep k l b p s)
  request-checked p idle nothing noBody present i = ⊥-elim (present refl)
  request-checked p idle nothing (bodyAcq zero) present i = disabled
  request-checked p idle nothing (bodyAcq (suc _)) present i =
    preserved (after-phase p {k = awaitT} tt i)
  request-checked p idle (just _) b present i = disabled
  request-checked p awaitB l b present i = disabled
  request-checked p awaitT l b present i = disabled
  request-checked p enteredB l b present i = disabled
  request-checked p enteredT l b present i = disabled
  request-checked p emittedB l b present i = disabled
  request-checked p emittedT l b present i = disabled
  request-checked p installedB l b present i = disabled
  request-checked p installedT l b present i = disabled
  request-checked p dead l b present i = disabled

  -- A body reply is redundant. A transaction reply can save an installed body.
  enter-checked : ∀ {s} p k l b → b ≢ noBody → LostInv s →
    Checked (enterStep k l b p s)
  enter-checked p awaitB nothing noBody present i = ⊥-elim (present refl)
  enter-checked p awaitB nothing (bodyAcq _) present i =
    preserved (after-phase p {k = idle} tt i)
  enter-checked p awaitT nothing noBody present i = ⊥-elim (present refl)
  enter-checked p awaitT nothing (bodyAcq zero) present i =
    preserved (after-phase p {k = idle} tt i)
  enter-checked p awaitT nothing (bodyAcq (suc zero)) present i =
    preserved (after-phase p {k = enteredT} tt
      (lost-inv (body-present i) (body-count-zero i)
        (λ { pa → phases-safe i pa; pb → phases-safe i pb }) (λ ())))
  enter-checked p awaitT nothing (bodyAcq (suc (suc _))) present i =
    preserved (after-phase p {k = idle} tt i)
  enter-checked p awaitB (just _) b present i = disabled
  enter-checked p awaitT (just _) b present i = disabled
  enter-checked p idle l b present i = disabled
  enter-checked p enteredB l b present i = disabled
  enter-checked p enteredT l b present i = disabled
  enter-checked p emittedB l b present i = disabled
  enter-checked p emittedT l b present i = disabled
  enter-checked p installedB l b present i = disabled
  enter-checked p installedT l b present i = disabled
  enter-checked p dead l b present i = disabled

  -- Body emission would need the excluded installedB phase.
  emit-body-checked : ∀ {s} p k → NoBodyWork k → Checked (emitEbStep EmitAfter k p s)
  emit-body-checked p installedB ()
  emit-body-checked p idle _ = disabled
  emit-body-checked p awaitB _ = disabled
  emit-body-checked p awaitT _ = disabled
  emit-body-checked p enteredB _ = disabled
  emit-body-checked p enteredT _ = disabled
  emit-body-checked p emittedB _ = disabled
  emit-body-checked p emittedT _ = disabled
  emit-body-checked p installedT _ = disabled
  emit-body-checked p dead _ = disabled

  -- A transaction emission changes only its own count and peer phase.
  emit-txs-checked : ∀ {s} p k → LostInv s → Checked (emitTxsStep EmitAfter k p s)
  emit-txs-checked p installedT i =
    preserved (after-phase p {k = idle} tt
      (lost-inv (body-present i) (body-count-zero i)
        (λ { pa → phases-safe i pa; pb → phases-safe i pb }) (saved-body-present i)))
  emit-txs-checked p idle i = disabled
  emit-txs-checked p awaitB i = disabled
  emit-txs-checked p awaitT i = disabled
  emit-txs-checked p enteredB i = disabled
  emit-txs-checked p enteredT i = disabled
  emit-txs-checked p emittedB i = disabled
  emit-txs-checked p emittedT i = disabled
  emit-txs-checked p installedB i = disabled
  emit-txs-checked p dead i = disabled

  -- Only a transaction installation can be enabled, and it retains the body.
  install-checked : ∀ {s} p k → NoBodyWork k → LostInv s →
    Checked (installStep EmitAfter k p s)
  install-checked p enteredB () i
  install-checked p enteredT _ i =
    preserved (after-phase p {k = installedT} tt (after-release (bodyAcq 0) (λ ()) i))
  install-checked p idle _ i = disabled
  install-checked p awaitB _ i = disabled
  install-checked p awaitT _ i = disabled
  install-checked p emittedB _ i = disabled
  install-checked p emittedT _ i = disabled
  install-checked p installedB _ i = disabled
  install-checked p installedT _ i = disabled
  install-checked p dead _ i = disabled

  -- A cancelled lock holder restores its saved body. Other peers only change phase.
  cancel-held-checked : ∀ {s} p q b → just (q , b) ≢ just (q , noBody) → LostInv s →
    Checked (cancelHeld EmitAfter (samePeer p q) b p s)
  cancel-held-checked p q b saved i with samePeer p q
  ... | false = preserved (after-phase p {k = dead} tt i)
  ... | true =
    preserved (after-phase p {k = dead} tt (after-release b (λ { refl → saved refl }) i))

  -- Cancellation in any live phase has the same lock-dependent result as idle.
  cancel-checked : ∀ {s} p k l → (∀ {q} → l ≢ just (q , noBody)) → LostInv s →
    Checked (cancelStep EmitAfter k l p s)
  cancel-checked p dead l saved i = disabled
  cancel-checked p idle nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p awaitB nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p awaitT nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p enteredB nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p enteredT nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p emittedB nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p emittedT nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p installedB nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p installedT nothing saved i = preserved (after-phase p {k = dead} tt i)
  cancel-checked p idle (just (q , b)) saved i = cancel-held-checked p q b saved i
  cancel-checked p awaitB (just (q , b)) saved i = cancel-held-checked p q b saved i
  cancel-checked p awaitT (just (q , b)) saved i = cancel-held-checked p q b saved i
  cancel-checked p enteredB (just (q , b)) saved i = cancel-held-checked p q b saved i
  cancel-checked p enteredT (just (q , b)) saved i = cancel-held-checked p q b saved i
  cancel-checked p emittedB (just (q , b)) saved i = cancel-held-checked p q b saved i
  cancel-checked p emittedT (just (q , b)) saved i = cancel-held-checked p q b saved i
  cancel-checked p installedB (just (q , b)) saved i = cancel-held-checked p q b saved i
  cancel-checked p installedT (just (q , b)) saved i = cancel-held-checked p q b saved i

  -- Dispatch preservation according to the visible action.
  step-checked : ∀ {s} a → LostInv s → Checked (step EmitAfter s a)
  step-checked {s} (request p) i = request-checked p (ph p s) (lock s) (eb s) (body-present i) i
  step-checked {s} (enter p) i = enter-checked p (ph p s) (lock s) (eb s) (body-present i) i
  step-checked {s} (acqEb p) i = emit-body-checked p (ph p s) (phases-safe i p)
  step-checked {s} (acqTxs p) i = emit-txs-checked p (ph p s) i
  step-checked {s} (install p) i = install-checked p (ph p s) (phases-safe i p) i
  step-checked {s} (cancel p) i = cancel-checked p (ph p s) (lock s) (saved-body-present i) i

  -- A successful step exposes its target's invariant.
  checked-target : ∀ {target t} → target ≡ just t → Checked target → LostInv t
  checked-target refl (preserved i) = i

  -- Induction on a continuation preserves the invariant through every step.
  run-preserves : ∀ {s w u} → LostInv s → Run EmitAfter s w u → LostInv u
  run-preserves i stop = i
  run-preserves i (internal () _)
  run-preserves i (visibleStep {a = a} eq tail) =
    run-preserves (checked-target eq (step-checked a i)) tail

-- Every continuation of the cancellation run still lacks a body acquisition.
lost-forever : ∀ {w u} → Run EmitAfter tLost w u → nEb u ≡ 0
lost-forever run = LostInv.body-count-zero (run-preserves initially-lost run)
