{-# OPTIONS --guardedness #-}

-- Local progress for the actual CM shutdown coordinator with explicit inputs.
module ConnectionManagement.Properties.CMShutdownProgress where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; suc; _+_; _≤_; _<_; s≤s)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤n⇒m≤1+n)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (case_of_)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import ConnectionManagement.Domain using (WorkerId; EntryId)
open import ConnectionManagement.Store using (lookup)
import ConnectionManagement.State as S
open import ConnectionManagement.Rules.CMShutdown
import ConnectionManagement.Properties.CMShutdown as Wait

-- Each unread entry can take at most a read, a send and an acknowledgement.
unread : List EntryId → ℕ
unread [] = 0
unread (_ ∷ es) = suc (suc (suc (unread es)))

-- The offsets count the outstanding send/receipt and two final steps.
rank : State → ℕ
rank s with phase s
... | initial = 0
... | reading = suc (suc (unread (remaining s)))
... | sendReady _ _ = suc (suc (suc (suc (unread (remaining s)))))
... | awaitDelivery _ _ = suc (suc (suc (unread (remaining s))))
... | awaitResults = 1
... | closed = 0

-- One real coordinator step, allowing a different heap and result oracle
-- on each edge.
_≺_ : State → State → Set
t ≺ s = Σ S.CMStore (λ cm → Σ (WorkerId → Bool) (λ available →
  Σ Action (λ a → step cm available a s ≡ just t)))

-- Capture starts traversal. Every subsequent edge decreases the budget.
step-effect : ∀ cm available a s {t} → step cm available a s ≡ just t →
  (phase t ≢ initial) × (phase s ≢ initial → rank t < rank s)
step-effect cm available captureSnapshot (shutdownState initial snap rest ws) eq with S.mapCell cm
... | S.full m = case just-injective eq of λ { refl → (λ ()) , λ nonInitial → case nonInitial refl of λ () }
... | S.taken _ = case eq of λ ()
step-effect cm available readEntry (shutdownState reading snap (e ∷ es) ws) eq with lookup e (S.entries cm)
... | nothing = case eq of λ ()
... | just st with getConnThread st
...   | nothing = case just-injective eq of λ
  { refl → (λ ()) , λ _ → s≤s (m≤n⇒m≤1+n (m≤n⇒m≤1+n ≤-refl)) }
...   | just w = case just-injective eq of λ { refl → (λ ()) , λ _ → ≤-refl }
step-effect cm available requestCancellation (shutdownState (sendReady e w) snap rest ws) eq =
  case just-injective eq of λ { refl → (λ ()) , λ _ → ≤-refl }
step-effect cm available acknowledgeDelivery (shutdownState (awaitDelivery e w) snap rest ws) eq =
  case just-injective eq of λ { refl → (λ ()) , λ _ → ≤-refl }
step-effect cm available finishTraversal (shutdownState reading snap [] ws) eq =
  case just-injective eq of λ { refl → (λ ()) , λ _ → ≤-refl }
step-effect cm available finishClose (shutdownState awaitResults snap rest ws) eq with allAvailable available ws
... | false = case eq of λ ()
... | true = case just-injective eq of λ { refl → (λ ()) , λ _ → ≤-refl }
step-effect cm available captureSnapshot (shutdownState reading snap rest ws) ()
step-effect cm available captureSnapshot (shutdownState (sendReady e w) snap rest ws) ()
step-effect cm available captureSnapshot (shutdownState (awaitDelivery e w) snap rest ws) ()
step-effect cm available captureSnapshot (shutdownState awaitResults snap rest ws) ()
step-effect cm available captureSnapshot (shutdownState closed snap rest ws) ()
step-effect cm available readEntry (shutdownState initial snap rest ws) ()
step-effect cm available readEntry (shutdownState reading snap [] ws) ()
step-effect cm available readEntry (shutdownState (sendReady e w) snap rest ws) ()
step-effect cm available readEntry (shutdownState (awaitDelivery e w) snap rest ws) ()
step-effect cm available readEntry (shutdownState awaitResults snap rest ws) ()
step-effect cm available readEntry (shutdownState closed snap rest ws) ()
step-effect cm available requestCancellation (shutdownState initial snap rest ws) ()
step-effect cm available requestCancellation (shutdownState reading snap rest ws) ()
step-effect cm available requestCancellation (shutdownState (awaitDelivery e w) snap rest ws) ()
step-effect cm available requestCancellation (shutdownState awaitResults snap rest ws) ()
step-effect cm available requestCancellation (shutdownState closed snap rest ws) ()
step-effect cm available acknowledgeDelivery (shutdownState initial snap rest ws) ()
step-effect cm available acknowledgeDelivery (shutdownState reading snap rest ws) ()
step-effect cm available acknowledgeDelivery (shutdownState (sendReady e w) snap rest ws) ()
step-effect cm available acknowledgeDelivery (shutdownState awaitResults snap rest ws) ()
step-effect cm available acknowledgeDelivery (shutdownState closed snap rest ws) ()
step-effect cm available finishTraversal (shutdownState initial snap rest ws) ()
step-effect cm available finishTraversal (shutdownState reading snap (_ ∷ _) ws) ()
step-effect cm available finishTraversal (shutdownState (sendReady e w) snap rest ws) ()
step-effect cm available finishTraversal (shutdownState (awaitDelivery e w) snap rest ws) ()
step-effect cm available finishTraversal (shutdownState awaitResults snap rest ws) ()
step-effect cm available finishTraversal (shutdownState closed snap rest ws) ()
step-effect cm available finishClose (shutdownState initial snap rest ws) ()
step-effect cm available finishClose (shutdownState reading snap rest ws) ()
step-effect cm available finishClose (shutdownState (sendReady e w) snap rest ws) ()
step-effect cm available finishClose (shutdownState (awaitDelivery e w) snap rest ws) ()
step-effect cm available finishClose (shutdownState closed snap rest ws) ()

-- Accessibility applies to arbitrary sequences of actual coordinator steps.
after-capture : ∀ s → phase s ≢ initial → Acc _<_ (rank s) → Acc _≺_ s
after-capture s captured (acc lower) = acc λ where
  {t} (cm , available , a , eq) → case step-effect cm available a s eq of λ where
    (target , decreases) → after-capture t target (lower (decreases captured))

-- The first edge may capture an arbitrarily large, finite map. Its target
-- already has a finite bound, so there is no infinite coordinator execution.
coordinator-well-founded : WellFounded _≺_
coordinator-well-founded s = acc λ where
  {t} (cm , available , a , eq) → case step-effect cm available a s eq of λ where
    (captured , _) → after-capture t captured (<-wellFounded (rank t))

-- After capture, the rank bounds the length of any schedule, even one that
-- stops before the final wait. The final state's unused budget is retained.
execution-budget : ∀ {s as t} → phase s ≢ initial → Executes s as t →
  length as + rank t ≤ rank s
execution-budget captured done = ≤-refl
execution-budget captured (next {s = s} {a = a} {current = cm} {available = available} eq path)
  with step-effect cm available a s eq
... | captured′ , decreases =
  ≤-trans (s≤s (execution-budget captured′ path)) (decreases captured)

-- At fixed concrete inputs, report each local wait, malformed reference or
-- successful endpoint separately from an enabled coordinator transition.
data Blocked (cm : S.CMStore) (available : WorkerId → Bool) : State → Set where
  map-taken : ∀ {snap rest ws w} → S.mapCell cm ≡ S.taken w →
    Blocked cm available (shutdownState initial snap rest ws)
  missing-entry : ∀ {snap e es ws} → lookup e (S.entries cm) ≡ nothing →
    Blocked cm available (shutdownState reading snap (e ∷ es) ws)
  results-pending : ∀ {snap rest ws} → allAvailable available ws ≡ false →
    Blocked cm available (shutdownState awaitResults snap rest ws)
  completed : ∀ {snap rest ws} → Blocked cm available (shutdownState closed snap rest ws)

Enabled : S.CMStore → (WorkerId → Bool) → State → Set
Enabled cm available s = Σ Action (λ a → Σ State (λ t → step cm available a s ≡ just t))

-- A retained entry enables its late read whether or not it has a handler.
read-enabled : ∀ cm available snap e es ws st → lookup e (S.entries cm) ≡ just st →
  Enabled cm available (shutdownState reading snap (e ∷ es) ws)
read-enabled cm available snap e es ws st found = readEntry , next-state found
  where
  next-state : lookup e (S.entries cm) ≡ just st →
    Σ State (λ t → step cm available readEntry (shutdownState reading snap (e ∷ es) ws) ≡ just t)
  next-state eq rewrite eq with getConnThread st
  ... | nothing = _ , refl
  ... | just w = _ , refl

-- The delivery branch assesses the coordinator kernel. The actual runtime
-- supplies its physical receipt separately.
classify : ∀ cm available s → Blocked cm available s ⊎ Enabled cm available s
classify (S.cmStore (S.taken w) entries supply) available (shutdownState initial snap rest ws) =
  inj₁ (map-taken refl)
classify (S.cmStore (S.full m) entries supply) available (shutdownState initial snap rest ws) =
  inj₂ (captureSnapshot , _ , refl)
classify cm available (shutdownState reading snap [] ws) = inj₂ (finishTraversal , _ , refl)
classify cm available (shutdownState reading snap (e ∷ es) ws) with lookup e (S.entries cm) in entryEq
... | nothing = inj₁ (missing-entry entryEq)
... | just st = inj₂ (read-enabled cm available snap e es ws st entryEq)
classify cm available (shutdownState (sendReady e w) snap rest ws) =
  inj₂ (requestCancellation , _ , refl)
classify cm available (shutdownState (awaitDelivery e w) snap rest ws) =
  inj₂ (acknowledgeDelivery , _ , refl)
classify cm available s@(shutdownState awaitResults snap rest ws) with allAvailable available ws in ready
... | false = inj₁ (results-pending ready)
... | true = inj₂ (finishClose , _ , Wait.finish-computation cm available s refl ready)
classify cm available (shutdownState closed snap rest ws) = inj₁ completed

-- Each reported blocker disables the entire coordinator action family for
-- those inputs. Another actor can change the shared inputs between steps.
blocked-disabled : ∀ {cm available s} → Blocked cm available s →
  ∀ a → step cm available a s ≡ nothing
blocked-disabled (map-taken eq) captureSnapshot rewrite eq = refl
blocked-disabled (map-taken _) readEntry = refl
blocked-disabled (map-taken _) requestCancellation = refl
blocked-disabled (map-taken _) acknowledgeDelivery = refl
blocked-disabled (map-taken _) finishTraversal = refl
blocked-disabled (map-taken _) finishClose = refl
blocked-disabled (missing-entry _) captureSnapshot = refl
blocked-disabled (missing-entry eq) readEntry rewrite eq = refl
blocked-disabled (missing-entry _) requestCancellation = refl
blocked-disabled (missing-entry _) acknowledgeDelivery = refl
blocked-disabled (missing-entry _) finishTraversal = refl
blocked-disabled (missing-entry _) finishClose = refl
blocked-disabled (results-pending _) captureSnapshot = refl
blocked-disabled (results-pending _) readEntry = refl
blocked-disabled (results-pending _) requestCancellation = refl
blocked-disabled (results-pending _) acknowledgeDelivery = refl
blocked-disabled (results-pending _) finishTraversal = refl
blocked-disabled (results-pending eq) finishClose rewrite eq = refl
blocked-disabled completed captureSnapshot = refl
blocked-disabled completed readEntry = refl
blocked-disabled completed requestCancellation = refl
blocked-disabled completed acknowledgeDelivery = refl
blocked-disabled completed finishTraversal = refl
blocked-disabled completed finishClose = refl

-- The environment can supply a usable heap/result observation at every
-- reached coordinator state. Receipt still means delivery at the caller's
-- physical adapter. This assumption makes no claim about scheduler fairness.
ReadyInputs : State → Set
ReadyInputs s = ∀ {as t} → Executes s as t →
  Σ S.CMStore (λ cm → Σ (WorkerId → Bool) (λ available →
    Blocked cm available t → phase t ≡ closed))

-- Under that input contract no reached nonclosed coordinator state is stuck.
ready-or-closed : ∀ {s as t} → ReadyInputs s → Executes s as t →
  (phase t ≡ closed) ⊎ (Σ State (λ u → u ≺ t))
ready-or-closed {t = t} ready path with ready path
... | cm , available , blocked-closes with classify cm available t
...   | inj₁ blocked = inj₁ (blocked-closes blocked)
...   | inj₂ (a , u , eq) = inj₂ (u , cm , available , a , eq)

-- A maximal execution over the coordinator's explicit input relation has closed.
maximal-run-closes : ∀ {s as t} → ReadyInputs s → Executes s as t →
  (∀ u → ¬ (u ≺ t)) → phase t ≡ closed
maximal-run-closes ready path stopped with ready-or-closed ready path
... | inj₁ finished = finished
... | inj₂ (u , edge) = ⊥-elim (stopped u edge)

-- Re-evaluate inputs at each step. Accessibility ensures this construction
-- reaches the final wait and closes in finitely many coordinator steps.
completion-with-ready-inputs : ∀ s → ReadyInputs s →
  Σ (List Action) (λ as → Σ State (λ t → Executes s as t × (phase t ≡ closed)))
completion-with-ready-inputs s = finish s (coordinator-well-founded s)
  where
  finish : ∀ s → Acc _≺_ s → ReadyInputs s →
    Σ (List Action) (λ as → Σ State (λ t → Executes s as t × (phase t ≡ closed)))
  finish s (acc smaller) ready with ready-or-closed ready done
  ... | inj₁ finished = [] , s , done , finished
  ... | inj₂ (t , cm , available , a , eq)
    with finish t (smaller (cm , available , a , eq))
      (λ path → ready (next {a = a} {current = cm} {available = available} eq path))
  ...   | as , u , path , finished =
      a ∷ as , u , next {a = a} {current = cm} {available = available} eq path , finished
