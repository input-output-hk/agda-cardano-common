{-# OPTIONS --guardedness #-}

-- The post-callback relays scope can always advance up to completed return.
module ConnectionManagement.Properties.PoolRelaysProgress where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ; _,_)
open import Data.Unit using (⊤; tt)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym)
open import ConnectionManagement.Rules.PoolRelays

-- A cancellation snapshot keeps a real thread and advances past running.
Shape : State → Set
Shape (relaysState _ inside) = ⊤
Shape (relaysState _ finished) = ⊤
Shape (relaysState nothing cancelling) = ⊥
Shape (relaysState (just p) cancelling) = p ≢ running

-- Starting cancellation moves a running thread out of its normal phase.
requested-not-running : ∀ p → requestedPhase p ≢ running
requested-not-running running ()
requested-not-running cancelRequested ()
requested-not-running cancelDelivered ()
requested-not-running bodyUnwinding ()
requested-not-running bodyExited ()
requested-not-running resultAvailable ()
requested-not-running joined ()

-- Under a cancelling owner, no thread action can transition back to running.
no-run : ∀ a p → move a cancelling p ≢ just running
no-run beginFailure running ()
no-run beginFailure cancelRequested ()
no-run beginFailure cancelDelivered ()
no-run beginFailure bodyUnwinding ()
no-run beginFailure bodyExited ()
no-run beginFailure resultAvailable ()
no-run beginFailure joined ()
no-run bodyExit p with voidExit p
... | true = λ ()
... | false = λ ()
no-run publishResult running ()
no-run publishResult cancelRequested ()
no-run publishResult cancelDelivered ()
no-run publishResult bodyUnwinding ()
no-run publishResult bodyExited ()
no-run publishResult resultAvailable ()
no-run publishResult joined ()
no-run deliverCancel running ()
no-run deliverCancel cancelRequested ()
no-run deliverCancel cancelDelivered ()
no-run deliverCancel bodyUnwinding ()
no-run deliverCancel bodyExited ()
no-run deliverCancel resultAvailable ()
no-run deliverCancel joined ()
no-run join running ()
no-run join cancelRequested ()
no-run join cancelDelivered ()
no-run join bodyUnwinding ()
no-run join bodyExited ()
no-run join resultAvailable ()
no-run join joined ()

-- Every accepted relays step produces a well-shaped state.
step-shape : ∀ returned a r {r′} → step returned a r ≡ just r′ → Shape r′
step-shape returned a (relaysState t finished) ()
step-shape returned (threadAct a) (relaysState nothing inside) ()
step-shape returned (threadAct a) (relaysState nothing cancelling) ()
step-shape returned (threadAct a) (relaysState (just p) inside) eq with move a inside p
... | nothing = case eq of λ ()
... | just q = case just-injective eq of λ { refl → tt }
step-shape returned (threadAct a) (relaysState (just p) cancelling) eq with move a cancelling p in moved
... | nothing = case eq of λ ()
... | just q = case just-injective eq of λ { refl → λ { refl → no-run a p moved } }
step-shape true requestCancel (relaysState (just p) inside) refl = requested-not-running p
step-shape true requestCancel (relaysState nothing inside) ()
step-shape false requestCancel (relaysState t inside) ()
step-shape returned requestCancel (relaysState t cancelling) ()
step-shape true finish (relaysState nothing inside) refl = tt
step-shape true finish (relaysState (just p) inside) ()
step-shape false finish (relaysState t inside) ()
step-shape returned finish (relaysState (just joined) cancelling) refl = tt
step-shape returned finish (relaysState nothing cancelling) ()
step-shape returned finish (relaysState (just running) cancelling) ()
step-shape returned finish (relaysState (just cancelRequested) cancelling) ()
step-shape returned finish (relaysState (just cancelDelivered) cancelling) ()
step-shape returned finish (relaysState (just bodyUnwinding) cancelling) ()
step-shape returned finish (relaysState (just bodyExited) cancelling) ()
step-shape returned finish (relaysState (just resultAvailable) cancelling) ()

-- After the callback has returned, every nonfinished relays state has an
-- enabled operation, including physical delivery, result publication or join.
relays-enabled : ∀ r → Shape r → owner r ≢ finished →
  Σ Action (λ a → Σ State (λ r′ → step true a r ≡ just r′))
relays-enabled (relaysState t finished) valid open-state = ⊥-elim (open-state refl)
relays-enabled (relaysState nothing inside) valid open-state = finish , _ , refl
relays-enabled (relaysState (just p) inside) valid open-state = requestCancel , _ , refl
relays-enabled (relaysState nothing cancelling) () open-state
relays-enabled (relaysState (just running) cancelling) valid open-state = ⊥-elim (valid refl)
relays-enabled (relaysState (just cancelRequested) cancelling) valid open-state = threadAct deliverCancel , _ , refl
relays-enabled (relaysState (just cancelDelivered) cancelling) valid open-state = threadAct bodyExit , _ , refl
relays-enabled (relaysState (just bodyUnwinding) cancelling) valid open-state = threadAct bodyExit , _ , refl
relays-enabled (relaysState (just bodyExited) cancelling) valid open-state = threadAct publishResult , _ , refl
relays-enabled (relaysState (just resultAvailable) cancelling) valid open-state = threadAct join , _ , refl
relays-enabled (relaysState (just joined) cancelling) valid open-state = finish , _ , refl

module Combined {Inner InnerAction : Set}
  (innerStep : InnerAction → Inner → Maybe Inner) (returned : Inner → Bool) where

  open Outer innerStep returned

  -- Inner transitions preserve the inside state. Relays transitions produce
  -- the shape of the actual cancellation/join protocol.
  outer-shape : ∀ a s {t} → outerStep a s ≡ just t → Shape (relays t)
  outer-shape (innerAct a) (outer i (relaysState t inside)) eq with innerStep a i
  ... | nothing = case eq of λ ()
  ... | just u = case just-injective eq of λ { refl → tt }
  outer-shape (innerAct a) (outer i (relaysState t cancelling)) ()
  outer-shape (innerAct a) (outer i (relaysState t finished)) ()
  outer-shape (relaysAct a) (outer i r) eq with step (returned i) a r in taken
  ... | nothing = case eq of λ ()
  ... | just r′ = case just-injective eq of λ { refl → step-shape (returned i) a r taken }

  -- Start inside, even when no relays thread was allocated.
  reached-shape : ∀ i scheduled {as t} → Executes (outer i (initial scheduled)) as t → Shape (relays t)
  reached-shape i true done = tt
  reached-shape i false done = tt
  reached-shape i scheduled (next {s = s} {a = a} eq rest) = follow (outer-shape a s eq) rest
    where
    follow : ∀ {s as t} → Shape (relays s) → Executes s as t → Shape (relays t)
    follow valid done = valid
    follow valid (next {s = s} {a = a} eq rest) = follow (outer-shape a s eq) rest

  -- The actual outer dispatcher offers the next relays edge after return.
  after-return-enabled : ∀ i r → returned i ≡ true → Shape r → owner r ≢ finished →
    Σ OuterAction (λ a → Σ Outer (λ t → outerStep a (outer i r) ≡ just t))
  after-return-enabled i r ret valid open-state with relays-enabled r valid open-state
  ... | a , r′ , edge = relaysAct a , outer i r′ , lift-edge a edge
    where
    lift-edge : ∀ a {r′} → step true a r ≡ just r′ →
      outerStep (relaysAct a) (outer i r) ≡ just (outer i r′)
    lift-edge a eq rewrite ret | eq = refl
