{-# OPTIONS --guardedness #-}

module Cardano_network.LeiosFetchKernel.Decision.Liveness.ConcreteTrace where

open import Cardano_network.LeiosFetchKernel.Decision.Liveness.Concrete public
import Cardano_network.LeiosFetchKernel.Decision.Liveness.MachineParts as MachineParts
open import Data.Bool using (Bool; true; false; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; foldl)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-refl)
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.All as All
open import Data.Maybe using (just; nothing)
import Data.Nat as Nat
open Nat using (ℕ; suc; zero; _+_; _<_; _≤_)
open import Data.Nat.Properties using (≤-refl; <⇒≤; <-irrefl)
open import Level using (lift)
open import Relation.Nullary using (does)
open import Data.Product using (Σ-syntax; _,_)
open import Data.Unit using (tt)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)

open import Semantics.LTL.Fairness {E = Inst.Events} {I = Inst.Branches}
  using (WEnabled)
open import Semantics.LTL.Traces_Based {E = Inst.Events} {I = Inst.Branches}
  using (◇ᵗ-now; ◇ᵗ-later; drop)
open import Semantics.WeakBisim {E = Inst.Events} {I = Inst.Branches}
  using (_═[_]═►_; wev; τ*-refl; τ*-step)

-- Lift the native action without adding any silent moves.
visible : ∀ {s a t} → MachineStep s a t → Sys s ═[ ev (evl (event a)) ]═► Sys t
visible move = wev τ*-refl (Inst.visible-intro move) τ*-refl

-- The compiled machine has an empty scheduler choice type.
no-τ : ∀ {s t} → Sys s Inst.LTS.─[ Inst.LTS.τ ]─► t → ⊥
no-τ move with Inst.hidden-elim move
... | _ , () , _

-- A weak visible move consists of a single machine step.
weak-machine : ∀ {s a t} → Sys s ═[ ev (evl (event a)) ]═► t →
  Σ[ u ∈ St ] MachineStep s a u
weak-machine (wev (τ*-step first _) _ _) = ⊥-elim (no-τ first)
weak-machine (wev τ*-refl move after) with Inst.visible-elim move
... | u , eq , _ = u , eq

-- A computed absent successor proves weak disabledness of the class.
disabled : ∀ {s} {C : Event → Set} →
  (∀ a → C (event a) → machineStep s a ≡ nothing) →
  WEnabled C (Sys s) → ⊥
disabled none (evLabel _ Inst.operation a , _ , move , class)
  with weak-machine move
... | _ , eq with trans (sym (none a class)) eq
...   | ()

-- An exact action class is disabled when its one operation is absent.
exact-disabled : ∀ {s a} → machineStep s a ≡ nothing → WEnabled (Exact a) (Sys s) → ⊥
exact-disabled {s} {a} eq = disabled {s = s} {C = Exact a} λ { .a refl → eq }

-- Suspend the next frame of an observed execution.
delay : ∀ {t} → Trace ⊥ t → ∞Trace ⊥ t
force (delay tr) = tr

-- Observe a finite checked schedule in front of another trace.
prepend : ∀ {p q s w t} → CheckedRun p q s w t →
  Trace ⊥ (Sys t) → Trace ⊥ (Sys s)
prepend end tr = tr
prepend (next {a = a} move _ rest) tr =
  step (visible {a = a} move) (delay (prepend rest tr))

-- Restrict any observed prefix of the concatenation.
prefix-allowed : ∀ {p q s w t} (run : CheckedRun p q s w t)
  (tr : Trace ⊥ (Sys t)) → (∀ n → CheckedPrefix p q n t tr) →
  ∀ n → CheckedPrefix p q n s (prepend run tr)
prefix-allowed end tr allowed n = allowed n
prefix-allowed (next move ok rest) tr allowed zero = empty
prefix-allowed (next {a = a} move ok rest) tr allowed (suc n) =
  more {a = a} move ok (prefix-allowed rest tr allowed n)

-- Any finite prefix preserves weak fairness of a fair suffix.
prefix-fair : ∀ {p q s w t} {C : Event → Set} (run : CheckedRun p q s w t)
  (tr : Trace ⊥ (Sys t)) → FairW C tr → FairW C (prepend run tr)
prefix-fair end tr fair n = fair n
prefix-fair (next _ _ rest) tr fair zero =
  ◇ᵗ-later (prefix-fair rest tr fair zero)
prefix-fair (next _ _ rest) tr fair (suc n) =
  prefix-fair rest tr fair n

-- An acquisition-free checked prefix preserves absence of eventual acquisition.
prefix-no-acquisition : ∀ {s w t} (run : CheckedRun 7 0 s w t)
  (tr : Trace ⊥ (Sys t)) → All.All (λ a → AcqEb 7 a → ⊥) w →
  (◇ᵗ (atom (Fires (Acquisition 7))) tr → ⊥) →
  ◇ᵗ (atom (Fires (Acquisition 7))) (prepend run tr) → ⊥
prefix-no-acquisition end tr All.[] never later = never later
prefix-no-acquisition (next _ _ rest) tr (no All.∷ _) never (◇ᵗ-now fires) = no fires
prefix-no-acquisition (next _ _ rest) tr (_ All.∷ word) never (◇ᵗ-later future) =
  prefix-no-acquisition rest tr word never future

-- Fresh connection lifetimes are numbered above every peer that the fixtures use.
-- Haskell: withLeiosFetchPeer/register LF/Kernel.hs:272-284
fresh : ℕ → ℕ
fresh k = 10 + k

-- Boolean equality of a natural number with itself computes to true.
≡ᵇ-refl : ∀ n → (n Nat.≡ᵇ n) ≡ true
≡ᵇ-refl zero = refl
≡ᵇ-refl (suc n) = ≡ᵇ-refl n

-- Distinct lifetime numbers give distinct fresh lifetimes.
fresh-other : ∀ {k j} → k < j → fresh k ≢ fresh j
fresh-other k<j refl = <-irrefl refl k<j

-- Name the dispatcher's private bracket helpers.
module Parts = MachineParts.Parts ℕ ℕ Nat._≟_ Nat._≟_ (λ n → n) (λ _ → 5) 150 (λ _ → true) (λ _ → 3)

-- A single registered holder's exit unregisters the lifetime and signals the decision loop.
exit-registered : ∀ l s → Parts.holderCount l s ≡ 1 → Parts.registered l s ≡ true →
  Parts.exitBracket l s ≡ record (Parts.unregister l s)
    { holders = PeerMap.insert l 0 (holders s) ; ready = true }
exit-registered l s one reg =
  trans (exit-one l s one)
    (cong (λ b → record (if b then Parts.unregister l s else s)
      { holders = PeerMap.insert l 0 (holders s) ; ready = true }) reg)
  where
  -- With one holder the exit unregisters a registered lifetime.
  exit-one : ∀ l s → Parts.holderCount l s ≡ 1 →
    Parts.exitBracket l s ≡ record (if Parts.registered l s then Parts.unregister l s else s)
      { holders = PeerMap.insert l 0 (holders s) ; ready = true }
  exit-one l s one with Parts.holderCount l s | one
  ... | .1 | refl = refl

-- Peer churn: a fresh lifetime registers and unregisters, and the signalled decision loop runs once.
-- Haskell: withLeiosFetchPeer LF/Kernel.hs:261-294; leiosFetchDecisionLoop LF/Kernel.hs:536-611
module ChurnTail
  (base : St)
  (q-offers : PeerMap.lookup 0 (offers base) ≡ just [])
  (fresh-up : ∀ j → PeerMap.lookup (fresh j) (clientUp base) ≡ nothing)
  (fresh-ebs : ∀ j → PeerMap.lookup (fresh j) (requestedEbsPerPeer (out base)) ≡ nothing)
  where

  -- Holder counts after k churned lifetimes.
  H : ℕ → PeerMap.Map ℕ ℕ
  H zero = holders base
  H (suc k) = PeerMap.insert (fresh k) 0 (PeerMap.insert (fresh k) 1 (H k))

  -- Client flags after k churned lifetimes.
  C : ℕ → PeerMap.Map ℕ Bool
  C zero = clientUp base
  C (suc k) = PeerMap.insert (fresh k) true (C k)

  -- Offer tables after k churned lifetimes.
  F : ℕ → PeerMap.Map ℕ (List Offer)
  F zero = offers base
  F (suc k) = PeerMap.delete (fresh k) (F k)

  -- Byte balances after k churned lifetimes.
  B : ℕ → PeerMap.Map ℕ ℕ
  B zero = requestedBytes (out base)
  B (suc k) = PeerMap.delete (fresh k) (B k)

  -- Per-peer body indices after k churned lifetimes.
  E : ℕ → PeerMap.Map ℕ (List ℕ)
  E zero = requestedEbsPerPeer (out base)
  E (suc k) = PeerMap.delete (fresh k) (E k)

  -- Per-peer job indices after k churned lifetimes.
  J : ℕ → PeerMap.Map ℕ (PointMap.Map ℕ (List ℕ))
  J zero = requestedJobsPerPeer (out base)
  J (suc k) = PeerMap.delete (fresh k) (J k)

  -- Live requests after k churned lifetimes.
  Lv : ℕ → List Req
  Lv zero = live base
  Lv (suc k) = filterᵇ (λ r → not (does (fresh k Nat.≟ owner r))) (Lv k)

  -- Released requests after k churned lifetimes.
  Rl : ℕ → List Req
  Rl zero = released base
  Rl (suc k) = filterᵇ (λ r → does (fresh k Nat.≟ owner r)) (Lv k) ++ Rl k

  -- Request numbering after k decisions that charged nothing.
  N : ℕ → ℕ
  N zero = nextId base
  N (suc k) = N k + 0

  -- The cycle start: only Q registered, the decision thread idle, and nothing staged.
  S : ℕ → St
  S k = record base
    { out = record (out base)
        { requestedBytes = B k ; requestedEbsPerPeer = E k ; requestedJobsPerPeer = J k }
    ; registry = 0 ∷ [] ; holders = H k ; offers = F k ; ready = false ; deciding = false
    ; toPublish = [] ; dropsToPublish = [] ; clientUp = C k ; live = Lv k ; released = Rl k
    ; nextId = N k }

  -- After the fresh lifetime registers.
  R1 : ℕ → St
  R1 k = record (S k)
    { registry = 0 ∷ fresh k ∷ [] ; holders = PeerMap.insert (fresh k) 1 (H k)
    ; clientUp = PeerMap.insert (fresh k) true (C k) }

  -- After the fresh lifetime unregisters and signals the decision loop.
  R2 : ℕ → St
  R2 k = record (S (suc k)) { ready = true ; nextId = N k }

  -- After the decision thread consumes the signal.
  W : ℕ → St
  W k = record (R2 k) { ready = false ; deciding = true }

  -- A fresh lifetime number at or beyond k has no client flag yet.
  C-fresh : ∀ k j → k ≤ j → PeerMap.lookup (fresh j) (C k) ≡ nothing
  C-fresh zero j _ = fresh-up j
  C-fresh (suc k) j k<j =
    trans (PeerMap.lookup-alter-other (λ _ → just true) (fresh k) (fresh j) (C k) (fresh-other k<j))
      (C-fresh k j (<⇒≤ k<j))

  -- A fresh lifetime number at or beyond k has no body index yet.
  E-fresh : ∀ k j → k ≤ j → PeerMap.lookup (fresh j) (E k) ≡ nothing
  E-fresh zero j _ = fresh-ebs j
  E-fresh (suc k) j k<j =
    trans (PeerMap.lookup-alter-other (λ _ → nothing) (fresh k) (fresh j) (E k) (fresh-other k<j))
      (E-fresh k j (<⇒≤ k<j))

  -- Churn never changes Q's offers.
  F-q : ∀ k → PeerMap.lookup 0 (F k) ≡ just []
  F-q zero = q-offers
  F-q (suc k) = F-q k

  -- Churn never changes Q's client flag.
  C-q : ∀ k → PeerMap.lookup 0 (C k) ≡ PeerMap.lookup 0 (clientUp base)
  C-q zero = refl
  C-q (suc k) = C-q k

  -- Registering a fresh lifetime only extends the registry, holders and client flags.
  tick-reg : ∀ k → MachineStep (S k) (register (fresh k)) (R1 k)
  tick-reg k rewrite C-fresh k k ≤-refl = refl

  -- The registered fresh lifetime has exactly one bracket holder.
  holder-R1 : ∀ k → Parts.holderCount (fresh k) (R1 k) ≡ 1
  holder-R1 k rewrite PeerMap.lookup-alter-same (λ _ → just 1) (fresh k) (H k) = refl

  -- The fresh lifetime is registered after its registration.
  reg-R1 : ∀ k → Parts.registered (fresh k) (R1 k) ≡ true
  reg-R1 k rewrite ≡ᵇ-refl k = refl

  -- The exit guard holds, so the release runs the bracket exit.
  rel-guard : ∀ k → MachineStep (R1 k) (release (fresh k)) (Parts.exitBracket (fresh k) (R1 k))
  rel-guard k rewrite PeerMap.lookup-alter-same (λ _ → just 1) (fresh k) (H k) | ≡ᵇ-refl k = refl

  -- A fresh lifetime has no body index to walk.
  no-ebs : ∀ k → PeerMap.findWithDefault [] (fresh k) (E k) ≡ []
  no-ebs k rewrite E-fresh k k ≤-refl = refl

  -- Bulk cancellation of the fresh lifetime only deletes its own keys.
  remove-R1 : ∀ k → removePeerFromOutstanding (fresh k) (out (R1 k)) ≡ out (R2 k)
  remove-R1 k = cong (λ xs → record (out (R1 k))
    { requestedBytes = PeerMap.delete (fresh k) (B k)
    ; requestedEbPeers = foldl (Parts.dropEbPeer (fresh k)) (requestedEbPeers (out base)) xs
    ; requestedEbsPerPeer = PeerMap.delete (fresh k) (E k)
    ; requestedJobsPerPeer = PeerMap.delete (fresh k) (J k) }) (no-ebs k)

  -- Unregistering restores the registry, leaving only the cancelled outstanding state to compare.
  unreg-shape : ∀ k → record (Parts.unregister (fresh k) (R1 k))
    { holders = PeerMap.insert (fresh k) 0 (holders (R1 k)) ; ready = true } ≡
    record (R2 k) { out = removePeerFromOutstanding (fresh k) (out (R1 k)) }
  unreg-shape k rewrite ≡ᵇ-refl k = refl

  -- Unregistering the fresh lifetime restores the registry and records the release.
  unreg-R1 : ∀ k → record (Parts.unregister (fresh k) (R1 k))
    { holders = PeerMap.insert (fresh k) 0 (holders (R1 k)) ; ready = true } ≡ R2 k
  unreg-R1 k = trans (unreg-shape k) (cong (λ o → record (R2 k) { out = o }) (remove-R1 k))

  -- The first bracket exit unregisters the fresh lifetime and signals the decision loop.
  tick-rel : ∀ k → MachineStep (R1 k) (release (fresh k)) (R2 k)
  tick-rel k = trans (rel-guard k)
    (cong just (trans (exit-registered (fresh k) (R1 k) (holder-R1 k) (reg-R1 k)) (unreg-R1 k)))

  -- The signalled decision thread takes its lock.
  tick-wake : ∀ k → MachineStep (R2 k) wake (W k)
  tick-wake k = refl

  -- The decision charges nothing: only Q is registered and Q's offers are empty.
  churnDecision : Act
  churnDecision = decide (λ _ → just 9) (λ _ jobs → jobs) (λ _ → [])

  -- The empty decision returns to the next cycle start.
  tick-dec : ∀ k → MachineStep (W k) churnDecision (S (suc k))
  tick-dec k rewrite F-q k = refl

  -- The empty decision meets A3 through the forecast and R1 with Q's empty offers.
  allowed-dec : ∀ k → Allowed 7 0 (W k) churnDecision
  allowed-dec k rewrite F-q k = (9 , refl , fit9) , ↭-refl

  -- Observe the churn cycles forever.
  loop : ∀ k → Trace ⊥ (Sys (S k))

  -- Suspend the unregistering step.
  at-R1 : ∀ k → ∞Trace ⊥ (Sys (R1 k))

  -- Suspend the wake.
  at-R2 : ∀ k → ∞Trace ⊥ (Sys (R2 k))

  -- Suspend the decision.
  at-W : ∀ k → ∞Trace ⊥ (Sys (W k))

  -- Suspend the next cycle.
  at-next : ∀ k → ∞Trace ⊥ (Sys (S (suc k)))

  loop k = step (visible {a = register (fresh k)} (tick-reg k)) (at-R1 k)
  force (at-R1 k) = step (visible {a = release (fresh k)} (tick-rel k)) (at-R2 k)
  force (at-R2 k) = step (visible {a = wake} (tick-wake k)) (at-W k)
  force (at-W k) = step (visible {a = churnDecision} (tick-dec k)) (at-next k)
  force (at-next k) = loop (suc k)

  -- Every prefix from a cycle start is checked.
  allowed : ∀ k n → CheckedPrefix 7 0 n (S k) (loop k)

  -- Every prefix from the registered state is checked.
  allowed1 : ∀ k n → CheckedPrefix 7 0 n (R1 k) (force (at-R1 k))

  -- Every prefix from the signalled state is checked.
  allowed2 : ∀ k n → CheckedPrefix 7 0 n (R2 k) (force (at-R2 k))

  -- Every prefix from the locked state is checked.
  allowed3 : ∀ k n → CheckedPrefix 7 0 n (W k) (force (at-W k))

  allowed k zero = empty
  allowed k (suc n) = more {a = register (fresh k)} (tick-reg k) tt (allowed1 k n)
  allowed1 k zero = empty
  allowed1 k (suc n) = more {a = release (fresh k)} (tick-rel k) (λ ()) (allowed2 k n)
  allowed2 k zero = empty
  allowed2 k (suc n) = more {a = wake} (tick-wake k) tt (allowed3 k n)
  allowed3 k zero = empty
  allowed3 k (suc n) = more {a = churnDecision} (tick-dec k) (allowed-dec k) (allowed (suc k) n)

  -- Evidence that a class fires or is disabled within each cycle.
  Hit : (Event → Set) → Set₁
  Hit C = ∀ k → ◇ᵗ (atom (FiresOrDisabled C)) (loop k)

  -- Fairness from a cycle start.
  fair : ∀ {C : Event → Set} → Hit C → ∀ k → FairW C (loop k)

  -- Fairness from the registered state.
  fair1 : ∀ {C : Event → Set} → Hit C → ∀ k n →
    ◇ᵗ (atom (FiresOrDisabled C)) (drop n (force (at-R1 k)))

  -- Fairness from the signalled state.
  fair2 : ∀ {C : Event → Set} → Hit C → ∀ k n →
    ◇ᵗ (atom (FiresOrDisabled C)) (drop n (force (at-R2 k)))

  -- Fairness from the locked state.
  fair3 : ∀ {C : Event → Set} → Hit C → ∀ k n →
    ◇ᵗ (atom (FiresOrDisabled C)) (drop n (force (at-W k)))

  fair hit k zero = hit k
  fair hit k (suc n) = fair1 hit k n
  fair1 hit k zero = ◇ᵗ-later (◇ᵗ-later (◇ᵗ-later (hit (suc k))))
  fair1 hit k (suc n) = fair2 hit k n
  fair2 hit k zero = ◇ᵗ-later (◇ᵗ-later (hit (suc k)))
  fair2 hit k (suc n) = fair3 hit k n
  fair3 hit k zero = ◇ᵗ-later (hit (suc k))
  fair3 hit k (suc n) = fair hit (suc k) n

  -- A class disabled at every cycle start is hit at once.
  hit-disabled : ∀ {C : Event → Set} → (∀ k → WEnabled C (Sys (S k)) → ⊥) → Hit C
  hit-disabled never k = ◇ᵗ-now (inj₂ (never k))

  -- The wake fires in every cycle.
  hit-wake : Hit (Exact wake)
  hit-wake k = ◇ᵗ-later (◇ᵗ-later (◇ᵗ-now (inj₁ (lift refl))))

  -- The decision fires in every cycle.
  hit-decide : Hit Decision
  hit-decide k = ◇ᵗ-later (◇ᵗ-later (◇ᵗ-later (◇ᵗ-now (inj₁ (lift (_ , _ , _ , refl))))))

  -- Publication is disabled at every cycle start.
  hit-publish : Hit (Exact publish)
  hit-publish = hit-disabled λ k → exact-disabled {s = S k} {a = publish} refl

  -- Fairness on the churn loop when Q's own classes are disabled at every cycle start.
  churn-fair :
    (∀ k → machineStep (S k) (pop 0) ≡ nothing) →
    (∀ k → machineStep (S k) (send 0) ≡ nothing) →
    (∀ k → machineStep (S k) (reply 0) ≡ nothing) →
    (∀ k → WEnabled (ProcessBody 0 7) (Sys (S k)) → ⊥) →
    (∀ k → machineStep (S k) (writeDone 0 7) ≡ nothing) →
    (∀ k → WEnabled (Acquisition 7) (Sys (S k)) → ⊥) →
    Fairness 7 0 (loop 0)
  churn-fair pop-off send-off reply-off process-off write-off settle-off = record
    { fair-wake = fair hit-wake 0
    ; fair-decide = fair hit-decide 0
    ; fair-publish = fair hit-publish 0
    ; fair-pop = fair (hit-disabled λ k → exact-disabled {s = S k} {a = pop 0} (pop-off k)) 0
    ; fair-send = fair (hit-disabled λ k → exact-disabled {s = S k} {a = send 0} (send-off k)) 0
    ; fair-reply = fair (hit-disabled λ k → exact-disabled {s = S k} {a = reply 0} (reply-off k)) 0
    ; fair-process = fair (hit-disabled process-off) 0
    ; fair-write = fair (hit-disabled λ k → exact-disabled {s = S k} {a = writeDone 0 7} (write-off k)) 0
    ; fair-settle = fair (hit-disabled settle-off) 0
    }

  -- No cycle step settles point seven.
  no-acquisition : ∀ k → ◇ᵗ (atom (Fires (Acquisition 7))) (loop k) → ⊥

  -- No step from the registered state settles point seven.
  no-acquisition1 : ∀ k → ◇ᵗ (atom (Fires (Acquisition 7))) (force (at-R1 k)) → ⊥

  -- No step from the signalled state settles point seven.
  no-acquisition2 : ∀ k → ◇ᵗ (atom (Fires (Acquisition 7))) (force (at-R2 k)) → ⊥

  -- No step from the locked state settles point seven.
  no-acquisition3 : ∀ k → ◇ᵗ (atom (Fires (Acquisition 7))) (force (at-W k)) → ⊥

  no-acquisition k (◇ᵗ-now (_ , ()))
  no-acquisition k (◇ᵗ-later future) = no-acquisition1 k future
  no-acquisition1 k (◇ᵗ-now (_ , ()))
  no-acquisition1 k (◇ᵗ-later future) = no-acquisition2 k future
  no-acquisition2 k (◇ᵗ-now (_ , ()))
  no-acquisition2 k (◇ᵗ-later future) = no-acquisition3 k future
  no-acquisition3 k (◇ᵗ-now (_ , ()))
  no-acquisition3 k (◇ᵗ-later future) = no-acquisition (suc k) future

-- Pull all nine weak-fairness fields through a finite checked run.
fair-with-prefix : ∀ {s w t} (run : CheckedRun 7 0 s w t) (tr : Trace ⊥ (Sys t)) →
  Fairness 7 0 tr → Fairness 7 0 (prepend run tr)
fair-with-prefix run tr fair = record
  { fair-wake = prefix-fair run tr (FairClasses.fair-wake fair)
  ; fair-decide = prefix-fair run tr (FairClasses.fair-decide fair)
  ; fair-publish = prefix-fair run tr (FairClasses.fair-publish fair)
  ; fair-pop = prefix-fair run tr (FairClasses.fair-pop fair)
  ; fair-send = prefix-fair run tr (FairClasses.fair-send fair)
  ; fair-reply = prefix-fair run tr (FairClasses.fair-reply fair)
  ; fair-process = prefix-fair run tr (FairClasses.fair-process fair)
  ; fair-write = prefix-fair run tr (FairClasses.fair-write fair)
  ; fair-settle = prefix-fair run tr (FairClasses.fair-settle fair)
  }

-- Observe an acquisition that occurs in the finite checked prefix.
prefix-acquires : ∀ {s w t} (run : CheckedRun 7 0 s w t)
  (tr : Trace ⊥ (Sys t)) → Any (AcqEb 7) w →
  ◇ᵗ (atom (Fires (Acquisition 7))) (prepend run tr)
prefix-acquires end _ ()
prefix-acquires (next _ _ _) _ (here fires) = ◇ᵗ-now fires
prefix-acquires (next _ _ rest) tr (there later) =
  ◇ᵗ-later (prefix-acquires rest tr later)
