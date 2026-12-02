{-# OPTIONS --guardedness #-}

-- Successful termination and hiding over the same typed dispatcher actions.
open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module ConnectionManagement.CSP.BehavioralDispatcher
  (Configuration Action : Set)
  (advance : Action → Configuration → Maybe Configuration)
  (finished : Configuration → Bool)
  (finished-disabled : ∀ s → finished s ≡ true → ∀ a → advance a s ≡ nothing)
  (internal : Action → Bool) where

open import Data.Bool using (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Properties using (just-injective)
import Data.Maybe as Maybe
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Unit using (⊤; tt)
open import Function using (case_of_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Process_Trees using (AnyTypes; ExtI; PTree; react; ret; sil; deadlock)
open PTree using (force)
open import ConnectionManagement.CSP.Dispatcher Configuration Action advance
  using (Channel; action; channel-≟; Proc; label; Executes; done; next)
open import Semantics.LTS {E = Channel} {I = ExtI Channel}
  using (Event; evLabel; evl; √; ev; τ; _─[_]─►_; sRet; sVis; sSil; sTau; Diverges)
open import Semantics.Deadlock {E = Channel} {I = ExtI Channel}
  using (IsStuck; DeadlockFree; _⟹∖√⟨_⟩_; ∖√-refl; ∖√-ev; ∖√-τ)
open import Semantics.DivergenceFree {E = Channel} {I = ExtI Channel}
  using (DivergenceFree)
open import CSP.Operators channel-≟ using (EventSet; _∖_; viewV; viewT)
open EventSet
open import CSP.Laws.Traces.TraceLawsHide channel-≟
  using (Hide-keep; Hide-hidden; Hide-√; Hide-τ-elim; hτP; hτH; Hide-ev-elim; heV; he√)
open import CSP.Laws.Traces.TraceLawsParallelElim channel-≟ using (viewV-ev)

-- Tick appears only at machine completion. Every other offer is delegated.
Process : Configuration → Proc
Process s .force with finished s
... | true = ret tt
... | false = react
  (λ where (_ , action) a → case advance a s of λ where
    nothing → nothing
    (just t) → just (Process t))
  (λ _ _ → nothing)

-- Immediate visible lookup depends only on the step and the completion flag.
open-view : ∀ s a → finished s ≡ false →
  viewV (force (Process s)) (Action , action) a ≡ Maybe.map Process (advance a s)
open-view s a open-state rewrite open-state with advance a s
... | just t = refl
... | nothing = refl

force-closed : ∀ s → finished s ≡ true → force (Process s) ≡ ret tt
force-closed s closed rewrite closed = refl

-- The reacting node cannot return before completion.
open-no-return : ∀ s → finished s ≡ false → ¬ (force (Process s) ≡ ret tt)
open-no-return s open-state rewrite open-state = λ ()

-- Machine actions and raw visible edges agree before termination.
step-intro : ∀ {s t a} → advance a s ≡ just t → Process s ─[ ev (label a) ]─► Process t
step-intro {s} {t} {a} eq with finished s in closed
... | true with trans (sym (finished-disabled s closed a)) eq
...   | ()
step-intro {s} {t} {a} eq | false = viewV-ev refl
  (trans (open-view s a closed) (cong (Maybe.map Process) eq))

-- Read back the branch chosen by a visible transition.
edge-view : ∀ {s P} a → Process s ─[ ev (label a) ]─► P →
  viewV (force (Process s)) (Action , action) a ≡ just P
edge-view a (sVis forced br) = trans (cong (λ n → viewV n (Action , action) a) forced) br

-- Invert an ordinary Maybe lookup without relying on function equality.
mapped-step : ∀ s a {P} → Maybe.map Process (advance a s) ≡ just P →
  Σ Configuration (λ t → advance a s ≡ just t × P ≡ Process t)
mapped-step s a eq with advance a s
... | nothing = case eq of λ ()
... | just t = t , refl , sym (just-injective eq)

step-inv : ∀ {s P} a → Process s ─[ ev (label a) ]─► P →
  Σ Configuration (λ t → advance a s ≡ just t × P ≡ Process t)
step-inv {s} a edge with finished s in done-state
... | true = case trans (sym (cong (λ n → viewV n (Action , action) a)
    (force-closed s done-state))) (edge-view a edge) of λ ()
... | false = mapped-step s a (trans (sym (open-view s a done-state)) (edge-view a edge))

-- Silent behavior comes solely from the policy's hiding set.
not-sil : ∀ s P → ¬ (force (Process s) ≡ sil P)
not-sil s P forced with finished s
... | true = case forced of λ ()
... | false = case forced of λ ()

empty-τ-view : ∀ s (i : AnyTypes (ExtI Channel)) (a : proj₁ i) →
  viewT (force (Process s)) i a ≡ nothing
empty-τ-view s i a with finished s
... | true = refl
... | false = refl

no-τ : ∀ {s P} → ¬ (Process s ─[ τ ]─► P)
no-τ {s} (sSil forced) = not-sil s _ forced
no-τ {s} (sTau {i = i} {a = a} forced br) =
  case trans (sym (empty-τ-view s i a))
    (trans (cong (λ n → viewT n i a) forced) br) of λ ()

hideSet : EventSet
hideSet .mem (_ , action) a = internal a ≡ true
hideSet .dec (_ , action) a = internal a ≟ true

-- Keep completion, with internal actions silent and all other payloads intact.
Hidden : Configuration → Proc
Hidden s = Process s ∖ hideSet

-- Hiding preserves the successful end event independently of the policy.
completion-tick : ∀ {s} → finished s ≡ true → Hidden s ─[ ev (√ tt) ]─► deadlock
completion-tick {s} closed = Hide-√ hideSet (Process s) (force-closed s closed)

-- A hidden τ is exactly a selected machine action with a real successor.
τ-intro : ∀ {s t} a → internal a ≡ true → advance a s ≡ just t →
  Hidden s ─[ τ ]─► Hidden t
τ-intro {s} {t} a silent edge = Hide-hidden hideSet (Process s) {e = action} {a = a}
  silent (step-intro {s = s} {t = t} {a = a} edge)

record HiddenEdge (s : Configuration) (P : Proc) : Set₁ where
  constructor hidden-edge
  field
    actionTaken : Action
    successor : Configuration
    selected : internal actionTaken ≡ true
    executed : advance actionTaken s ≡ just successor
    residual : P ≡ Hidden successor
open HiddenEdge

τ-inv : ∀ {s P} → Hidden s ─[ τ ]─► P → HiddenEdge s P
τ-inv {s} edge with Hide-τ-elim hideSet (Process s) edge
... | hτP _ impossible _ = ⊥-elim (no-τ {s = s} impossible)
... | hτH {e = action} {a = a} _ silent raw refl with step-inv a raw
...   | t , taken , refl = hidden-edge a t silent taken refl

-- Projection preserves the endpoint and drops precisely the hidden labels.
project : List Action → List Event
project [] = []
project (a ∷ as) with internal a
... | true = project as
... | false = evLabel Action action a ∷ project as

reach : ∀ {s as t} → Executes s as t → Hidden s ⟹∖√⟨ project as ⟩ Hidden t
reach done = ∖√-refl
reach (next {s = s} {t = t} {a = a} edge rest) with internal a in silent
... | true = ∖√-τ (τ-intro a silent edge) (reach rest)
... | false = ∖√-ev (Hide-keep hideSet (Process s) {e = action} {a = a}
  (λ yes → case trans (sym silent) yes of λ ())
  (step-intro {s = s} {t = t} {a = a} edge)) (reach rest)

-- Every tick-free residual of the hidden process is a reached configuration.
reach-inv : ∀ {s es P} → Hidden s ⟹∖√⟨ es ⟩ P →
  Σ (List Action) (λ as → Σ Configuration (λ t → Executes s as t × P ≡ Hidden t))
reach-inv ∖√-refl = [] , _ , done , refl
reach-inv {s} (∖√-τ edge rest) with τ-inv {s = s} edge
... | hidden-edge a t _ taken refl with reach-inv {s = t} rest
...   | as , u , path , eq = a ∷ as , u , next {a = a} taken path , eq
reach-inv {s} (∖√-ev {e = evLabel _ action a} edge rest)
  with Hide-ev-elim hideSet (Process s) edge
... | heV _ _ raw with step-inv a raw
...   | t , taken , refl with reach-inv {s = t} rest
...     | as , u , path , eq = a ∷ as , u , next {a = a} taken path , eq

-- The machine obligation excludes successful completion and tests all actions.
BeforeCompletion : Configuration → Set
BeforeCompletion s = ∀ {as t} → Executes s as t →
  finished t ≡ false → ¬ (∀ a → advance a t ≡ nothing)

-- Hiding changes labels and preserves the existence of an outgoing action.
stuck-inv : ∀ {s} → IsStuck (Hidden s) →
  finished s ≡ false × (∀ a → advance a s ≡ nothing)
stuck-inv {s} stuck with finished s in closed
... | true = ⊥-elim (stuck (completion-tick {s = s} closed))
... | false = refl , disabled
  where
  disabled : ∀ a → advance a s ≡ nothing
  disabled a with advance a s in taken
  ... | nothing = refl
  ... | just t with internal a in silent
  ...   | true = ⊥-elim (stuck (τ-intro a silent taken))
  ...   | false = ⊥-elim (stuck (Hide-keep hideSet (Process s) {e = action} {a = a}
    (λ yes → case trans (sym silent) yes of λ ())
    (step-intro {s = s} {t = t} {a = a} taken)))

-- At a noncompleted state, all-disabled rules out visible and silent moves.
stuck-intro : ∀ {s} → finished s ≡ false → (∀ a → advance a s ≡ nothing) →
  IsStuck (Hidden s)
stuck-intro {s} open-state disabled {l = τ} edge with τ-inv {s = s} edge
... | hidden-edge a t silent taken eq = case trans (sym (disabled a)) taken of λ ()
stuck-intro {s} open-state disabled {l = ev (evl (evLabel _ action a))} edge
  with Hide-ev-elim hideSet (Process s) edge
... | heV _ _ raw with step-inv a raw
...   | t , taken , eq = case trans (sym (disabled a)) taken of λ ()
stuck-intro {s} open-state disabled {l = ev (√ _)} edge
  with Hide-ev-elim hideSet (Process s) edge
... | he√ returned = open-no-return s open-state returned

-- Exact characterization of deadlock freedom under any selected hiding set.
no-deadlock : ∀ {s} → BeforeCompletion s → DeadlockFree (Hidden s)
no-deadlock progress path stuck with reach-inv path
... | _ , t , reached , refl with stuck-inv stuck
...   | open-state , disabled = progress reached open-state disabled

no-deadlock-inv : ∀ {s} → DeadlockFree (Hidden s) → BeforeCompletion s
no-deadlock-inv free path open-state disabled = free (reach path) (stuck-intro open-state disabled)

-- A silent machine run keeps a real typed step on every infinite edge.
record SilentRun (s : Configuration) : Set where
  coinductive
  field
    destination : Configuration
    event : Action
    hidden : internal event ≡ true
    taken : advance event s ≡ just destination
    tail : SilentRun destination
open SilentRun

-- Convert an infinite hidden execution without fairness or compactness.
diverges : ∀ {s} → SilentRun s → Diverges (Hidden s)
diverges run .Diverges.next = Hidden (destination run)
diverges run .Diverges.step = τ-intro (event run) (hidden run) (taken run)
diverges run .Diverges.rest = diverges (tail run)

-- Invert the first hidden edge, then continue coinductively.
silent-run : ∀ {s} → Diverges (Hidden s) → SilentRun s
silent-run {s} chain .destination = successor (τ-inv {s = s} (Diverges.step chain))
silent-run {s} chain .event = actionTaken (τ-inv {s = s} (Diverges.step chain))
silent-run {s} chain .hidden = selected (τ-inv {s = s} (Diverges.step chain))
silent-run {s} chain .taken = executed (τ-inv {s = s} (Diverges.step chain))
silent-run {s} chain .tail = silent-run
  (subst Diverges (residual (τ-inv {s = s} (Diverges.step chain))) (Diverges.rest chain))

-- Lift the local divergence correspondence to every reached state.
no-livelock : ∀ {s} → (∀ {as t} → Executes s as t → ¬ SilentRun t) →
  DivergenceFree (Hidden s)
no-livelock progress path chain with reach-inv path
... | _ , _ , reached , refl = progress reached (silent-run chain)

no-livelock-inv : ∀ {s} → DivergenceFree (Hidden s) →
  ∀ {as t} → Executes s as t → ¬ SilentRun t
no-livelock-inv free path run = free (reach path) (diverges run)
