{-# OPTIONS --guardedness #-}

-- The same at-capacity release under two admissible policies.
module ConnectionManagement.Scenarios.MainInboundLimit where

import Relation.Nullary
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (_≤_; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import ConnectionManagement.Domain
open import ConnectionManagement.State using (outboundDup; inboundIdle; terminated)
open import ConnectionManagement.Properties.MainInboundLimit

private
  k j : ConnectionKey
  k = connection (addr ipv4 0 3000) (addr ipv4 1 4000)
  j = connection (local k) (addr ipv4 2 4000)

  old = outboundDup k (ident 0) (ident 0) ticking
  next = inboundIdle k (ident 0) (ident 0) duplex
  other = inboundIdle j (ident 1) (ident 1) duplex
  dead = terminated nothing

  start self-pruned other-pruned : Rows
  start = (just k , old) ∷ (just j , other) ∷ []
  self-pruned = (just k , dead) ∷ (just j , other) ∷ []
  other-pruned = (just k , next) ∷ (just j , dead) ∷ []

  no-room : 2 ≤ 1 → 1 ≡ 0
  no-room (s≤s ())

-- Exact states distinguish an omitted survivor write even when it lowers count.
release-self : Step 1 start self-pruned
release-self = commit releaseTicking (replace refl)
  (prune refl (keep _ end)) no-room ≤-refl

release-other : Step 1 start other-pruned
release-other = commit releaseTicking (replace refl)
  (keep _ (prune refl end)) no-room ≤-refl

self-bound : count self-pruned ≤ 1
self-bound = runs-bound (release-self ◅ ε) ≤-refl

survivor-bound : count other-pruned ≤ 1
survivor-bound = runs-bound (release-other ◅ ε) ≤-refl

-- Compare the abstract victim choices with the executable diffusion selector.
-- Equal connection types here make the supplied scores decide which key wins.
import ConnectionManagement.Rules.Pruning as P
open import Data.Bool using (false)
open import Data.Integer using (ℤ; +_)
open import Data.Maybe using (Maybe; map)

private
  self = P.candidate k (ident 0) (ident 0) 2 false
  peer = P.candidate j (ident 1) (ident 1) 2 false
  editsFor : List ℤ → Maybe (List (EntryId × ConnectionManagement.State.ConnectionState))
  editsFor scores = map P.edits (P.makePlan 1 self next (peer ∷ []) scores)

plan-self : editsFor (+ 0 ∷ + 1 ∷ []) ≡ just ((ident 0 , dead) ∷ [])
plan-self = refl

plan-other : editsFor (+ 1 ∷ + 0 ∷ []) ≡
  just ((ident 1 , dead) ∷ (ident 0 , next) ∷ [])
plan-other = refl

-- Admit on the other key, then promote at the limit and prune the admission.
open import ConnectionManagement.State using (unnegotiated; duplexActive)
private
  one-outbound after-admit after-promote : Rows
  one-outbound = (just k , old) ∷ []
  accepted = unnegotiated inbound j (ident 1)
  after-admit = (just k , old) ∷ (just j , accepted) ∷ []
  after-promote = (just k , duplexActive k (ident 0) (ident 0)) ∷ (just j , dead) ∷ []

admit-then-promote : count after-promote ≤ 1
admit-then-promote = runs-bound {xs = one-outbound} {ys = after-promote}
  (admit {old = nothing} {ys = after-admit} ≤-refl (later _ (insert refl)) ◅
   commit (promoteDup {t = ticking}) (replace refl) (keep _ (prune refl end)) no-room ≤-refl ◅ ε)
  (Data.Nat.z≤n {n = 1})

-- Selecting no victim at capacity would leave two incoming connections.
insufficient-selection : Selection ((just k , next) ∷ (just j , other) ∷ []) 0
                                  ((just k , next) ∷ (just j , other) ∷ [])
insufficient-selection = keep-all _

no-victims-miss-limit : Relation.Nullary.¬ (count ((just k , next) ∷ (just j , other) ∷ []) ≤ 1)
no-victims-miss-limit (s≤s ())
