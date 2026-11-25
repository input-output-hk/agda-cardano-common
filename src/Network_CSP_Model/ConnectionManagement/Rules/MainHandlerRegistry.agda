{-# OPTIONS --guardedness #-}

-- Handler accounting for the CM registry in patched network 2faf2f765.
module ConnectionManagement.Rules.MainHandlerRegistry where

open import Data.List using (List; []; _∷_; filter)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Relation.Nullary using (Dec; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Class.DecEq using (_≟_)
open import ConnectionManagement.Domain using (WorkerId; inbound)
open import ConnectionManagement.State using
  (ConnMap; CMStore; cmStore; full; Lease; Admission; entries; key; child; unnegotiated)
open import ConnectionManagement.Store using (lookup)
import ConnectionManagement.Rules.CM as CM
open import Data.List.Membership.DecPropositional {A = WorkerId} _≟_ using (_∈?_)

-- The two lists of births and results retain observations by Async identity.
-- A registration in flight belongs to the parent in the masked fork section.
record State : Set where
  constructor state
  field
    cm : CMStore
    heldLease : Maybe Lease
    born registering registry results : List WorkerId
open State public

initial : State
initial = state (cmStore (full []) [] 0) nothing [] [] [] []

-- The registry transaction polls the old handles against one result snapshot.
pending? : ∀ rs w → Dec (w ∉ rs)
pending? rs w = ¬? (w ∈? rs)

pendingHandles : List WorkerId → List WorkerId → List WorkerId
pendingHandles rs = filter (pending? rs)

-- A parent discharges the obligation for the handle it just registered.
different? : (w v : WorkerId) → Dec (v ≢ w)
different? w v = ¬? (v ≟ w)

-- Map operations use the existing TMVar primitives. A publish can install a
-- map with a deleted or replaced binding. Restore uses the captured lease.
data MapStep : CMStore → Maybe Lease → CMStore → Maybe Lease → Set where
  takeMap : ∀ {w c l d} → CM.takeMap w c ≡ just (l , d) →
    MapStep c nothing d (just l)
  selectInbound : ∀ {c l d e} (request : Admission) →
    CM.selectInbound l request c ≡ just (CM.selected e d) → MapStep c (just l) d (just l)
  publishMap : ∀ {c l d} (m : ConnMap) → CM.putMap l m c ≡ just d →
    MapStep c (just l) d nothing
  restoreMap : ∀ {c l d} → CM.restoreMap l c ≡ just d →
    MapStep c (just l) d nothing
  writeCaptured : ∀ {e v c l d} → CM.writeCaptured e v c ≡ just d →
    MapStep c l d l

-- The masked section prevents abandoning a successful birth before the
-- non-retrying registry transaction. The child can already finish meanwhile.
data Step : State → State → Set where
  fork : ∀ {s} w → w ∉ born s → Step s
    (record s { born = w ∷ born s; registering = w ∷ registering s })
  register : ∀ {s} w → w ∈ registering s → Step s
    (record s { registering = filter (different? w) (registering s)
              ; registry = w ∷ pendingHandles (results s) (registry s) })
  publishResult : ∀ {s} w → w ∈ born s → w ∉ results s →
    Step s (record s { results = w ∷ results s })
  -- When the inbound fork fails before physical birth, exception recovery
  -- restores the saved map and leaves the preceding entry write in place.
  failInboundFork : ∀ {s l d e} (request : Admission) → heldLease s ≡ just l →
    lookup e (entries (cm s)) ≡ just (unnegotiated inbound (key request) (child request)) →
    child request ∉ born s → CM.restoreMap l (cm s) ≡ just d →
    Step s (record s { cm = d; heldLease = nothing })
  mapStep : ∀ {s d l} → MapStep (cm s) (heldLease s) d l →
    Step s (record s { cm = d; heldLease = l })
