{-# OPTIONS --guardedness #-}

-- Patched main 2faf2f765. Finite scheduled observations at shutdown.
module ConnectionManagement.Properties.MainShutdownProgress where

open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)
open import ConnectionManagement.Domain using (WorkerId; EntryId)
open import Class.DecEq using (_≟_)
open import Data.List.Membership.DecPropositional {A = WorkerId} _≟_ using (_∈?_)
import ConnectionManagement.State as S
import ConnectionManagement.Store as Store
import ConnectionManagement.Rules.CMShutdown as CM
import ConnectionManagement.Rules.MainHandlerRegistry as R
open import ConnectionManagement.Properties.MainHandlerRegistry using (pending-at-boundary)

-- Queue capacity is suc k. An occupied queue stores the number of free slots.
-- Only occupancies reached from empty or supplied valid initial counts matter.
data Queue : Set where
  empty : Queue
  occupied : ℕ → Queue

-- The list is any finite scheduling order of the remaining notification writes
-- of the frozen producers. A successful drain requires a nonempty batch.
module Admissions (k : ℕ) where
  data Move : List WorkerId → Queue → List WorkerId → Queue → Set where
    first : ∀ {w ws} → Move (w ∷ ws) empty ws (occupied k)
    append : ∀ {w ws n} → Move (w ∷ ws) (occupied (suc n)) ws (occupied n)
    drain : ∀ {ws n} → Move ws (occupied n) ws empty

  -- Every choice of productive move terminates. A nonterminal state also
  -- has an enabled move, ruling out a stuck full queue. Only an empty queue
  -- can take the right-hand waitCatchSTM branch once the governor has exited.
  data Progress (After : Set) (ws : List WorkerId) (q : Queue) : Set where
    joined : ws ≡ [] → q ≡ empty → After → Progress After ws q
    advance : (Σ _ (λ rest → Σ _ (Move ws q rest))) →
      (∀ {rest next} → Move ws q rest next → Progress After rest next) → Progress After ws q

  all-schedules : ∀ {After} → After → ∀ ws → Progress After ws empty × (∀ n → Progress After ws (occupied n))
  all-schedules after [] = joined refl refl after , λ n →
    advance (_ , _ , drain) λ { drain → joined refl refl after }
  all-schedules {After} after (w ∷ ws) with all-schedules after ws
  ... | _ , tails = atEmpty , atOccupied
    where
    atEmpty : Progress After (w ∷ ws) empty
    atEmpty = advance (_ , _ , first) λ { first → tails k }

    atOccupied : ∀ n → Progress After (w ∷ ws) (occupied n)
    atOccupied zero = advance (_ , _ , drain) λ { drain → atEmpty }
    atOccupied (suc n) = advance (_ , _ , drain)
      λ { drain → atEmpty ; append → tails n }

-- Map traversal takes a snapshot of entry identities. Read captures a later
-- heap observation, so worker cleanup can change the value before inspection.
data Outcome : Set where
  normal forcingException : Outcome

module Finalizers (bindings : S.ConnMap)
  (Read : EntryId → S.EntryHeap → Set)
  (Delivery Result ForceFailure : WorkerId → Set)
  (read-entry : ∀ e → e ∈ CM.snapshotEntries bindings → Σ _ (λ heap → Read e heap ×
    Σ _ (λ st → Store.lookup e heap ≡ just st)))
  (force-send : ∀ w → Delivery w ⊎ ForceFailure w)
  (finish : ∀ w → Delivery w → Result w)
  where

  -- The collective wait runs only after all map sends. Forcing a bad handle
  -- exits traversal immediately and skips the remaining entries and map wait.
  data MapRun : List EntryId → List WorkerId → Outcome → Set where
    wait : ∀ {ws} → All Result ws → MapRun [] ws normal
    skip : ∀ {e es ws o h st} → Read e h → Store.lookup e h ≡ just st →
      CM.getConnThread st ≡ nothing → MapRun es ws o → MapRun (e ∷ es) ws o
    send : ∀ {e es ws o h st w} → Read e h → Store.lookup e h ≡ just st →
      CM.getConnThread st ≡ just w → Delivery w → MapRun es (w ∷ ws) o →
      MapRun (e ∷ es) ws o
    failed : ∀ {e es ws h st w} → Read e h → Store.lookup e h ≡ just st →
      CM.getConnThread st ≡ just w → ForceFailure w → MapRun (e ∷ es) ws forcingException

  waits : ∀ {ws} → All Delivery ws → All Result ws
  waits [] = []
  waits (d ∷ ds) = finish _ d ∷ waits ds

  traverse-map : ∀ es → All (λ e → e ∈ CM.snapshotEntries bindings) es → ∀ {ws} → All Delivery ws → Σ _ (MapRun es ws)
  traverse-map [] _ ds = normal , wait (waits ds)
  traverse-map (e ∷ es) (member ∷ members) ds with read-entry e member
  ... | h , observed , st , found with CM.getConnThread st in target
  ...   | nothing with traverse-map es members ds
  ...     | o , run = o , skip observed found target run
  traverse-map (e ∷ es) (member ∷ members) ds | h , observed , st , found | just w with force-send w
  ... | inj₂ err = forcingException , failed observed found target err
  ... | inj₁ d with traverse-map es members (d ∷ ds)
  ...   | o , run = o , send observed found target d run

  -- Both exits run the pending-registry sweep. Each concurrent branch has
  -- its own cancellation receipt and physical result before the outer join.
  shutdown : ∀ {start s} → Star R.Step R.initial start → Star R.Step start s →
    S.mapCell (R.cm start) ≡ S.full bindings →
    R.registering s ≡ [] →
    (∀ {w} → w ∈ R.results s → Result w) →
    (∀ {w} → w ∈ R.pendingHandles (R.results s) (R.registry s) → Delivery w) →
    Σ Outcome (λ o → MapRun (CM.snapshotEntries bindings) [] o ×
      (All (λ w → Delivery w × Result w) (R.pendingHandles (R.results s) (R.registry s)) ×
       (∀ {w} → w ∈ R.born s → Result w)))
  shutdown {start} {s} prefix during snapshot sealed published deliver with traverse-map (CM.snapshotEntries bindings)
    (Data.List.Relation.Unary.All.tabulate (λ member → member)) []
  ... | o , run = o , run , branches , complete
    where
    pending = R.pendingHandles (R.results s) (R.registry s)

    branches : All (λ w → Delivery w × Result w) pending
    branches = Data.List.Relation.Unary.All.tabulate λ member →
      let receipt = deliver member in receipt , finish _ receipt

    outside : ∀ w → w ∉ R.registering s
    outside w rewrite sealed = λ ()

    complete : ∀ {w} → w ∈ R.born s → Result w
    complete {w} birth with w ∈? R.results s
    ... | no missing = Data.Product.proj₂ (lookup branches
      (∈-filter⁺ (R.pending? (R.results s))
        (pending-at-boundary (prefix ◅◅ during) birth missing (outside w)) missing))
    ... | yes present = published present

  -- The frozen Async list is read after accept loops have joined. Its writes
  -- are projected in scheduler order. Once those writes have committed,
  -- each remaining admission tail must supply a normal or exceptional result.
  -- The continuation includes IG teardown before entry to the CM finalizer.
  server-shutdown : ∀ k (workers writes : List WorkerId) →
    All (λ w → w ∈ workers) writes →
    (WorkerResult : WorkerId → Set) →
    (tails : ∀ {w} → w ∈ workers → WorkerResult w) →
    ∀ {start s} → Star R.Step R.initial start → Star R.Step start s →
    S.mapCell (R.cm start) ≡ S.full bindings → R.registering s ≡ [] →
    (∀ {w} → w ∈ R.results s → Result w) →
    (∀ {w} → w ∈ R.pendingHandles (R.results s) (R.registry s) → Delivery w) →
    let After = All WorkerResult workers ×
          Σ Outcome (λ o → MapRun (CM.snapshotEntries bindings) [] o ×
            (All (λ w → Delivery w × Result w) (R.pendingHandles (R.results s) (R.registry s)) ×
             (∀ {w} → w ∈ R.born s → Result w)))
    in Admissions.Progress k After writes empty ×
       (∀ n → Admissions.Progress k After writes (occupied n))
  server-shutdown k workers writes owned WorkerResult tails prefix during snapshot
    sealed published deliver = Admissions.all-schedules k
      (Data.List.Relation.Unary.All.tabulate tails ,
       shutdown prefix during snapshot sealed published deliver) writes
