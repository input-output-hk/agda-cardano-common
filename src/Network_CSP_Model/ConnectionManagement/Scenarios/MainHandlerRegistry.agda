{-# OPTIONS --guardedness #-}

-- A fork before map publication survives restoration of the saved empty map.
module ConnectionManagement.Scenarios.MainHandlerRegistry where

open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
open import ConnectionManagement.Domain using
  (EntryId; WorkerId; ident; connection; addr; ipv4; inbound)
open import ConnectionManagement.State using
  (Admission; admission; key; ConnMap; cmStore; full; taken; lease; mapCell; entries;
   unnegotiated; terminated; insertConnection; deleteConnection)
open import ConnectionManagement.Rules.MainHandlerRegistry
open import ConnectionManagement.Properties.MainHandlerRegistry using
  (pending-at-boundary; runs-retain-result)

private
  parent child successor : WorkerId
  parent = ident 0
  child = ident 1
  successor = ident 2

  request : Admission
  request = admission (connection (addr ipv4 0 3000) (addr ipv4 1 4000)) (ident 0) child 1

  entry : EntryId
  entry = ident 0

  -- Entry selection and rollback share the actual primitive lease.
  leased selected forked registered rolledBack : State
  leased = record initial { cm = cmStore (taken parent) [] 0
                          ; heldLease = just (lease parent []) }
  selected = record leased
    { cm = cmStore (taken parent) ((entry , unnegotiated inbound (key request) child) ∷ []) 1 }
  forked = record selected { born = child ∷ []; registering = child ∷ [] }
  registered = record forked { registering = []; registry = child ∷ [] }
  rolledBack = record registered
    { cm = cmStore (full []) (entries (cm registered)) 1
    ; heldLease = nothing }

  -- The physical child exists before the parent's registry transaction.
  toFork : Star Step initial forked
  toFork = mapStep (takeMap {w = parent} refl) ◅
           mapStep (selectInbound request refl) ◅
           fork child (λ ()) ◅ ε

  toRegistration : Star Step initial registered
  toRegistration = toFork ◅◅ (register child (here refl) ◅ ε)

  -- Exception after the fork helper returns restores only the map.
  toRollback : Star Step initial rolledBack
  toRollback = toRegistration ◅◅ (mapStep (restoreMap refl) ◅ ε)

-- The source exposes a parent-owned gap before registry insertion.
fork-before-registration : Star Step initial forked
fork-before-registration = toFork

forked-not-yet-registered : child ∉ registry forked
forked-not-yet-registered ()

-- The child has no map binding after rollback, yet its pending handle remains.
rollback-restores-empty-map : mapCell (cm rolledBack) ≡ full []
rollback-restores-empty-map = refl

rollback-keeps-pending-handler : child ∈ registry rolledBack
rollback-keeps-pending-handler = pending-at-boundary toRollback (here refl) (λ ()) (λ ())

private
  -- A successful admission can publish its entry before ordinary self-purge.
  liveMap : ConnMap
  liveMap = insertConnection (key request) entry []

  purged : State
  purged = record registered
    { cm = cmStore (full []) ((entry , terminated nothing) ∷ []) 1
    ; heldLease = nothing }

  toPurge : Star Step initial purged
  toPurge = toRegistration ◅◅
    (mapStep (publishMap liveMap refl) ◅
     mapStep (takeMap {w = child} refl) ◅
     mapStep (writeCaptured {e = entry} {v = terminated nothing} refl) ◅
     mapStep (publishMap (deleteConnection (key request) liveMap) refl) ◅ ε)

-- Removing a published binding also leaves the pending handle registered.
purge-keeps-pending-handler : child ∈ registry purged
purge-keeps-pending-handler = pending-at-boundary toPurge (here refl) (λ ()) (λ ())

private
  -- A later registration can reap the first handle after its Async result.
  finished nextFork reaped : State
  finished = record rolledBack { results = child ∷ [] }
  nextFork = record finished { born = successor ∷ born finished; registering = successor ∷ [] }
  reaped = record nextFork { registering = []; registry = successor ∷ [] }

  toReap : Star Step finished reaped
  toReap = fork successor (λ { (here ()) ; (there ()) }) ◅
           register successor (here refl) ◅ ε

-- Reaping the registry handle preserves the proof of physical completion.
reaps-after-result : Star Step rolledBack reaped
reaps-after-result = publishResult child (here refl) (λ ()) ◅ toReap

reaped-handler-absent : child ∉ registry reaped
reaped-handler-absent (here ())
reaped-handler-absent (there ())

reaped-handler-has-result : child ∈ results reaped
reaped-handler-has-result = runs-retain-result toReap (here refl)

-- A second accepted request has the same full key, its own socket and room
-- under its hard limit. Entry zero still names the first pending child.
open import ConnectionManagement.State using (lookupConnection; countIncoming)
open import ConnectionManagement.Store using (lookup)
open import ConnectionManagement.Rules.CMShutdown using (getConnThread)
open import Data.Maybe using (Maybe; _>>=_)
open import Relation.Nullary using (¬_)

private
  second = admission (key request) (ident 1) successor 2
  secondParent : WorkerId
  secondParent = ident 3

  live overwritten failed : State
  live = record registered { cm = cmStore (full liveMap) (entries (cm registered)) 1
                           ; heldLease = nothing }
  overwritten = record live
    { cm = cmStore (taken secondParent)
        ((entry , unnegotiated inbound (key second) successor) ∷ []) 1
    ; heldLease = just (lease secondParent liveMap) }
  failed = record overwritten
    { cm = cmStore (full liveMap) (entries (cm overwritten)) 1
    ; heldLease = nothing }

  toLive : Star Step initial live
  toLive = toRegistration ◅◅ (mapStep (publishMap liveMap refl) ◅ ε)

  unborn : successor ∉ born overwritten
  unborn (here ())
  unborn (there ())

-- The concrete CM count admits the second request at limit two.
before-second-count : countIncoming (entries (cm live)) liveMap ≡ just 1
before-second-count = refl

-- Selecting the saved binding overwrites the TVar without allocating an entry.
toOverwrite : Star Step live overwritten
toOverwrite = mapStep (takeMap {w = secondParent} refl) ◅
              mapStep (selectInbound second refl) ◅ ε

toFailed : Star Step initial failed
toFailed = toLive ◅◅ toOverwrite ◅◅
  (failInboundFork {e = entry} second refl refl unborn refl ◅ ε)

-- Follow the visible map binding and late-read the entry as shutdown does.
private
  target : State → Maybe WorkerId
  target s with mapCell (cm s)
  ... | taken _ = nothing
  ... | full m = lookupConnection (key second) m >>= λ e →
                 lookup e (entries (cm s)) >>= getConnThread

original-target : target live ≡ just child
original-target = refl

-- Physical ownership survives the rollback, even though its map target changed.
original-still-registered : child ∈ registry failed
original-still-registered = pending-at-boundary toFailed (here refl) (λ ()) (λ ())

-- The late read follows the restored binding to the unforked reference.
restored-target : target failed ≡ just successor
restored-target = refl

-- One key suffices to refute universal physical backing of map targets.
map-target-backing-refuted : ¬ (∀ {s w} → Star Step initial s →
                                 target s ≡ just w → w ∈ born s)
map-target-backing-refuted backed = unborn (backed toFailed restored-target)

-- Feed this same restored map to Stage 2. Only the born handler can receive
-- cancellation. Forcing the abandoned field takes the exceptional exit.
import Data.Nat
import ConnectionManagement.Properties.MainShutdownProgress as Progress
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Product using (Σ; _×_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import ConnectionManagement.Rules.CMShutdown as Close
import ConnectionManagement.State as S

private
  Observed : EntryId → S.EntryHeap → Set
  Observed e h = h ≡ entries (cm failed)

  late-read : ∀ e → e ∈ Close.snapshotEntries liveMap →
    Σ _ (λ h → Observed e h × Σ _ (λ st → lookup e h ≡ just st))
  late-read .entry (here refl) = _ , refl , _ , refl
  late-read _ (there ())

  -- This fixture chooses the successful cleanup observation for the old child.
  physical : WorkerId → Set
  physical w = w ∈ born failed

  force-or-fail : ∀ w → physical w ⊎ (w ∉ born failed)
  force-or-fail (ident 0) = inj₂ λ { (here ()) ; (there ()) }
  force-or-fail (ident 1) = inj₁ (here refl)
  force-or-fail (ident (Data.Nat.suc (Data.Nat.suc n))) =
    inj₂ λ { (here ()) ; (there ()) }

  data Finished : WorkerId → Set where
    old-finished : Finished child

  cleanup-finishes : ∀ w → physical w → Finished w
  cleanup-finishes _ (here refl) = old-finished
  cleanup-finishes _ (there ())

  module F = Progress.Finalizers liveMap Observed physical Finished
    (λ w → w ∉ born failed) late-read force-or-fail cleanup-finishes

  old-receipt : ∀ {w} → w ∈ pendingHandles (results failed) (registry failed) → physical w
  old-receipt (here refl) = here refl
  old-receipt (there ())

  finalized = F.shutdown toFailed ε refl refl (λ ()) old-receipt

-- The ordered finalizer preserves the forcing exception and sweeps the old child.
failed-map-outcome : proj₁ finalized ≡ Progress.forcingException
failed-map-outcome = refl

old-handler-swept : All (λ w → physical w × Finished w) (child ∷ [])
old-handler-swept = proj₁ (proj₂ (proj₂ finalized))
