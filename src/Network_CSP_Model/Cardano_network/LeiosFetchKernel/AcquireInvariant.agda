{-# OPTIONS --guardedness #-}

-- R:383-405 and R:684-699 broadcast inside the body and transaction callbacks.
-- README.md (A2, A5) describes cancellation and the nonblocking broadcast.
module Cardano_network.LeiosFetchKernel.AcquireInvariant where

open import Data.List using (_∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-identityʳ; +-suc)
open import Data.Product using (_×_; _,_)
open import Function.Base using () renaming (it to proved)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Cardano_network.LeiosFetchKernel.Acquire hiding (event; module Traces)
open Inst Masked using (event; module Traces)
open import Cardano_network.LeiosFetchKernel.AcquireWitness using (masked-happy-word; masked-happy-trace)

private
  -- A successful computation must satisfy its postcondition.
  data Checked (P : St → Set) : Maybe St → Set where
    instance
      disabled : Checked P nothing
      enabled : ∀ {s} → {{P s}} → Checked P (just s)

  -- An equation for a successful step exposes the certified state.
  target : ∀ {P r t} → Checked P r → r ≡ just t → P t
  target (enabled {{proof}}) refl = proof

  -- Check both peers, reducing peer-indexed record updates in each branch.
  record Both (P : Peer → Set) : Set where
    constructor both
    field at-peer : (p : Peer) → P p

  -- Check each phase so that the operational dispatch reduces.
  record Phases (P : Phase → Set) : Set where
    constructor phases
    field at-phase : (k : Phase) → P k

  instance
    -- Combine proof terms for the two peer choices.
    both-cases : ∀ {P} → {{P pa}} → {{P pb}} → Both P
    both-cases {{a}} {{b}} = both λ { pa → a; pb → b }

    -- Instantiate the phase motive at each constructor.
    phase-cases : ∀ {P} → {{P idle}} → {{P awaitB}} → {{P awaitT}} →
      {{P enteredB}} → {{P emittedB}} → {{P enteredT}} → {{P emittedT}} →
      {{P installedB}} → {{P installedT}} → {{P dead}} → Phases P
    phase-cases {{i}} {{ab}} {{at}} {{nb}} {{mb}} {{nt}} {{mt}} {{ib}} {{it}} {{d}} =
      phases λ { idle → i; awaitB → ab; awaitT → at
               ; enteredB → nb; emittedB → mb; enteredT → nt; emittedT → mt
               ; installedB → ib; installedT → it; dead → d }

  -- Apply a checked phase/peer table at the scheduler's actual phase and peer.
  select : ∀ {P : Phase → Peer → Set} →
    Phases (λ k → Both (P k)) → (k : Phase) (p : Peer) → P k p
  select table k = Both.at-peer (Phases.at-phase table k)

  -- Match a state's two ghost counters without inspecting its other fields.
  data Counters (b j : ℕ) : St → Set where
    instance
      counts : ∀ {e l a o} → Counters b j (st e l a o b j)

  -- Only a body emission contributes one to the body counter.
  body-next : Act → ℕ → ℕ
  body-next (acqEb _) = suc
  body-next _ = λ n → n

  -- Only a transaction emission contributes one to the transaction counter.
  txs-next : Act → ℕ → ℕ
  txs-next (acqTxs _) = suc
  txs-next _ = λ n → n

  -- Check each operation from an arbitrary source, including unreachable states.
  module CounterSteps (s : St) where
    -- All non-emitting operations preserve these two counts.
    Same : Maybe St → Set
    Same = Checked (Counters (nEb s) (nTxs s))

    -- A request changes a phase or is disabled.
    requests : ∀ l e → Phases (λ k → Both (λ p → Same (requestStep k l e p s)))
    requests (just _) _ = proved
    requests nothing noBody = proved
    requests nothing (bodyAcq zero) = proved
    requests nothing (bodyAcq (suc _)) = proved

    -- Entering the callback can save outstanding work but leaves both counts intact.
    enters : ∀ l e → Phases (λ k → Both (λ p → Same (enterStep k l e p s)))
    enters (just _) _ = proved
    enters nothing noBody = proved
    enters nothing (bodyAcq zero) = proved
    enters nothing (bodyAcq 1) = proved
    enters nothing (bodyAcq (suc (suc _))) = proved

    -- A successful body emission increments only the body count in every policy.
    bodies : ∀ m → Phases (λ k → Both (λ p →
      Checked (Counters (suc (nEb s)) (nTxs s)) (emitEbStep m k p s)))
    bodies AsBuilt = proved
    bodies Masked = proved
    bodies EmitAfter = proved

    -- A successful transaction emission increments only the transaction count.
    jobs : ∀ m → Phases (λ k → Both (λ p →
      Checked (Counters (nEb s) (suc (nTxs s))) (emitTxsStep m k p s)))
    jobs AsBuilt = proved
    jobs Masked = proved
    jobs EmitAfter = proved

    -- Installation only changes the phase, body state and lock.
    installs : ∀ m → Phases (λ k → Both (λ p → Same (installStep m k p s)))
    installs AsBuilt = proved
    installs Masked = proved
    installs EmitAfter = proved

    -- Restoring a lock's saved state never rolls the emission counters back.
    cancels : ∀ m l → Phases (λ k → Both (λ p → Same (cancelStep m k l p s)))
    cancels _ nothing = proved
    cancels AsBuilt (just (pa , _)) = proved
    cancels AsBuilt (just (pb , _)) = proved
    cancels EmitAfter (just (pa , _)) = proved
    cancels EmitAfter (just (pb , _)) = proved
    cancels Masked (just (pa , _)) = proved
    cancels Masked (just (pb , _)) = proved

    -- Select the counter equation for the chosen operation.
    count-step : ∀ m a → Checked (Counters (body-next a (nEb s)) (txs-next a (nTxs s)))
      (step m s a)
    count-step m (request p) = select (requests (lock s) (eb s)) (ph p s) p
    count-step m (enter p) = select (enters (lock s) (eb s)) (ph p s) p
    count-step m (acqEb p) = select (bodies m) (ph p s) p
    count-step m (acqTxs p) = select (jobs m) (ph p s) p
    count-step m (install p) = select (installs m) (ph p s) p
    count-step m (cancel p) = select (cancels m (lock s)) (ph p s) p

  -- Charging the head action to the state or to the word gives the same total.
  count-head : ∀ a w b j → body-next a b + nAcqEb w ≡ b + nAcqEb (a ∷ w) ×
    txs-next a j + nAcqTxs w ≡ j + nAcqTxs (a ∷ w)
  count-head (request _) w b j = refl , refl
  count-head (enter _) w b j = refl , refl
  count-head (acqEb _) w b j = sym (+-suc b (nAcqEb w)) , refl
  count-head (acqTxs _) w b j = refl , sym (+-suc j (nAcqTxs w))
  count-head (install _) w b j = refl , refl
  count-head (cancel _) w b j = refl , refl

-- In every mode, endpoint counters equal initial counts plus the emissions in the word.
count-run : ∀ {m s w t} → Run m s w t →
  nEb t ≡ nEb s + nAcqEb w × nTxs t ≡ nTxs s + nAcqTxs w
count-run {s = s} stop = sym (+-identityʳ (nEb s)) , sym (+-identityʳ (nTxs s))
count-run (internal () _)
count-run {m} {s} (visibleStep {a = a} {es = es} eq run)
  with target (CounterSteps.count-step s m a) eq | count-run run | count-head a es (nEb s) (nTxs s)
... | counts | b , j | hb , hj = trans b hb , trans j hj

private
  -- Phases outside the critical section never own the lock (I1).
  data Outside : Phase → Set where
    instance
      out-idle : Outside idle
      out-awaitB : Outside awaitB
      out-awaitT : Outside awaitT
      out-installedB : Outside installedB
      out-installedT : Outside installedT
      out-dead : Outside dead

  -- With a free lock the installed body state determines both counters (I3, I4).
  data Free : EbSt → ℕ → ℕ → Set where
    instance
      unacquired : Free noBody 0 0
      pending : ∀ {n} → Free (bodyAcq (suc n)) 1 0
      settled : Free (bodyAcq 0) 1 1

  -- The holder's phase determines the saved body state and both counters (I2–I4).
  data Held : Phase → EbSt → ℕ → ℕ → Set where
    instance
      entering-body : Held enteredB noBody 0 0
      emitted-body : Held emittedB noBody 1 0
      entering-job : Held enteredT (bodyAcq 1) 1 0
      emitted-job : Held emittedT (bodyAcq 1) 1 1

-- The lock is held exactly by the unique critical peer. Its saved state agrees
-- with the current body state, and the stage records the two exact counts.
data Inv : St → Set where
  instance
    free : ∀ {e a b n j} → {{Free e n j}} → {{Outside a}} → {{Outside b}} →
      Inv (st e nothing a b n j)
    held-a : ∀ {e a b n j} → {{Held a e n j}} → {{Outside b}} →
      Inv (st e (just (pa , e)) a b n j)
    held-b : ∀ {e a b n j} → {{Outside a}} → {{Held b e n j}} →
      Inv (st e (just (pb , e)) a b n j)

-- Initially no peer holds the lock and neither acquisition has been emitted.
inv-initial : Inv s₀
inv-initial = proved

private
  -- Present a state with the acting phase first for either scheduler choice.
  oriented : Peer → EbSt → Maybe (Peer × EbSt) → Phase → Phase → ℕ → ℕ → St
  oriented pa e l k o = st e l k o
  oriented pb e l k o = st e l o k

  -- The other peer retains its phase on every action.
  other : Peer → Peer
  other pa = pb
  other pb = pa

  -- Preservation for the six actions of a particular peer at a particular state.
  record Moves (s : St) (p : Peer) : Set where
    constructor moves
    field
      req-ok : Checked Inv (step Masked s (request p))
      enter-ok : Checked Inv (step Masked s (enter p))
      body-ok : Checked Inv (step Masked s (acqEb p))
      txs-ok : Checked Inv (step Masked s (acqTxs p))
      install-ok : Checked Inv (step Masked s (install p))
      cancel-ok : Checked Inv (step Masked s (cancel p))

  instance
    -- Check each operational result against the three invariant constructors.
    all-moves : ∀ {s p} → {{Checked Inv (step Masked s (request p))}} →
      {{Checked Inv (step Masked s (enter p))}} → {{Checked Inv (step Masked s (acqEb p))}} →
      {{Checked Inv (step Masked s (acqTxs p))}} → {{Checked Inv (step Masked s (install p))}} →
      {{Checked Inv (step Masked s (cancel p))}} → Moves s p
    all-moves {{r}} {{e}} {{b}} {{j}} {{i}} {{c}} = moves r e b j i c

  -- Only split the outside phase when it belongs to the acting peer.
  outside-cases : ∀ {P : Phase → Set} → {{P idle}} → {{P awaitB}} → {{P awaitT}} →
    {{P installedB}} → {{P installedT}} → {{P dead}} → ∀ {k} → Outside k → P k
  outside-cases {{i}} {{ab}} {{at}} {{ib}} {{it}} {{d}} = λ where
    out-idle → i
    out-awaitB → ab
    out-awaitT → at
    out-installedB → ib
    out-installedT → it
    out-dead → d

  -- The free-lock table depends on the actor's current phase.
  free-options : EbSt → Phase → ℕ → ℕ → Phase → Set
  free-options e o n j k = Both (λ p → Moves (oriented p e nothing k o n j) p)

  -- On a free lock the actor can request, discard a reply, take the lock, or cancel.
  free-moves : ∀ {o e n j} → {{Outside o}} → Free e n j → ∀ {k} → Outside k →
    free-options e o n j k
  free-moves {o} unacquired = outside-cases {free-options noBody o 0 0}
  free-moves {o} (pending {zero}) = outside-cases {free-options (bodyAcq 1) o 1 0}
  free-moves {o} (pending {suc n}) = outside-cases {free-options (bodyAcq (suc (suc n))) o 1 0}
  free-moves {o} settled = outside-cases {free-options (bodyAcq 0) o 1 1}

  -- The holder can emit or install at the proper stage. Its cancellation is disabled.
  holder-moves : ∀ {o e n j k} → {{Outside o}} → Held k e n j →
    Both (λ p → Moves (oriented p e (just (p , e)) k o n j) p)
  holder-moves entering-body = proved
  holder-moves emitted-body = proved
  holder-moves entering-job = proved
  holder-moves emitted-job = proved

  -- A nonholder can cancel itself without disturbing the holder or its saved state.
  nonholder-moves : ∀ {h e n j} → {{Held h e n j}} → ∀ {k} → Outside k →
    Both (λ p → Moves (oriented p e (just (other p , e)) k h n j) p)
  nonholder-moves {h} {e} {n} {j} =
    outside-cases {λ k → Both (λ p → Moves (oriented p e (just (other p , e)) k h n j) p)}

  -- Orient the step proof around the actor, carrying the other peer's evidence through.
  peer-moves : ∀ {s} → Inv s → (p : Peer) → Moves s p
  peer-moves (free {{f}} {{a}} {{b}}) pa = Both.at-peer (free-moves {{b}} f a) pa
  peer-moves (free {{f}} {{a}} {{b}}) pb = Both.at-peer (free-moves {{a}} f b) pb
  peer-moves (held-a {{h}} {{b}}) pa = Both.at-peer (holder-moves {{b}} h) pa
  peer-moves (held-a {{h}} {{b}}) pb = Both.at-peer (nonholder-moves {{h}} b) pb
  peer-moves (held-b {{a}} {{h}}) pa = Both.at-peer (nonholder-moves {{h}} a) pa
  peer-moves (held-b {{a}} {{h}}) pb = Both.at-peer (holder-moves {{a}} h) pb

-- Every successful masked transition preserves the stage, lock and count conditions.
inv-step : ∀ {s a t} → Inv s → step Masked s a ≡ just t → Inv t
inv-step {a = request p} i = target (Moves.req-ok (peer-moves i p))
inv-step {a = enter p} i = target (Moves.enter-ok (peer-moves i p))
inv-step {a = acqEb p} i = target (Moves.body-ok (peer-moves i p))
inv-step {a = acqTxs p} i = target (Moves.txs-ok (peer-moves i p))
inv-step {a = install p} i = target (Moves.install-ok (peer-moves i p))
inv-step {a = cancel p} i = target (Moves.cancel-ok (peer-moves i p))

private
  -- Induction carries the invariant to each endpoint of a masked run.
  inv-run : ∀ {s w t} → Inv s → Run Masked s w t → Inv t
  inv-run i stop = i
  inv-run i (internal () _)
  inv-run i (visibleStep {a = a} eq tail) = inv-run (inv-step {a = a} i eq) tail

  -- A free lock has zero or one of each emission according to its installed state.
  free-bounds : ∀ {e n j} → Free e n j → n ≤ 1 × j ≤ 1
  free-bounds unacquired = z≤n , z≤n
  free-bounds pending = s≤s z≤n , z≤n
  free-bounds settled = s≤s z≤n , s≤s z≤n

  -- Each stage of a callback satisfies the same bounds, including before installation.
  held-bounds : ∀ {k e n j} → Held k e n j → n ≤ 1 × j ≤ 1
  held-bounds entering-body = z≤n , z≤n
  held-bounds emitted-body = s≤s z≤n , z≤n
  held-bounds entering-job = s≤s z≤n , z≤n
  held-bounds emitted-job = s≤s z≤n , s≤s z≤n

  -- The stage's bounds apply regardless of which peer holds the lock.
  inv-bounds : ∀ {s} → Inv s → nEb s ≤ 1 × nTxs s ≤ 1
  inv-bounds (free {{f}}) = free-bounds f
  inv-bounds (held-a {{h}}) = held-bounds h
  inv-bounds (held-b {{_}} {{h}}) = held-bounds h

-- Every finite process trace from the masked initial state emits each acquisition at most once.
atMostOnce : ∀ {w P} → Sys Masked s₀ Traces.⟹∖√⟨ map event w ⟩ P →
  nAcqEb w ≤ 1 × nAcqTxs w ≤ 1
atMostOnce {w} trace with run-elim Masked {es = w} trace
... | t , run , _ with count-run run | inv-bounds (inv-run inv-initial run)
...   | body , txs | b≤1 , j≤1 = subst (_≤ 1) body b≤1 , subst (_≤ 1) txs j≤1

-- The bound applies to a trace that performs both acquisitions.
masked-happy-bound : nAcqEb masked-happy-word ≤ 1 × nAcqTxs masked-happy-word ≤ 1
masked-happy-bound = atMostOnce {w = masked-happy-word} masked-happy-trace
