{-# OPTIONS --guardedness #-}

-- Revised behavioral dispatcher for the supervised peer monitors.
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; suc; _<_; s≤s)
open import ConnectionManagement.Domain using (ErrorId; HandleId; PeerConnectionId; JobId)
module ConnectionManagement.CSP.MainMonitorWait
  (isBearerClosed isIOManagerError : ErrorId → Bool)
  (canInitiate : HandleId → ℕ → Bool) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n)
open import Data.Product using (Σ; _,_; _×_; proj₁)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary using (¬_; yes; no)
open import Class.DecEq using (_≟_)
open import ConnectionManagement.Store using (Store; lookup)
import ConnectionManagement.PeerContext as Context
import ConnectionManagement.PeerSupervision as Supervision
import ConnectionManagement.Rules.PeerActions as Peer
import ConnectionManagement.CSP.SupervisedBehavior as Behavior
import ConnectionManagement.CSP.BehavioralDispatcher as Dispatch
open import Process_Trees using (ExtI)
module B = Behavior isBearerClosed isIOManagerError canInitiate
module O = B.O
private
  module C = Context isIOManagerError
  module PS = Supervision isIOManagerError

-- Outstanding observations within a monitoring call. A visible job step may
-- start a new call, so these lists are read anew at every state. No budget or
-- notification history is added to the runtime.
data Wait : Set where
  firstResult demotion loopExit : Wait

Observation = PeerConnectionId × Wait

-- The poll selecting a clean result installs a followup. An error advances
-- directly to Cooling. The cooling wait itself discharges only at Cold.
outstanding : PeerConnectionId → Peer.Status → Bool → List Observation → List Observation
outstanding r Peer.peerCold _ rest = (r , loopExit) ∷ rest
outstanding r Peer.peerCooling _ rest = (r , demotion) ∷ (r , loopExit) ∷ rest
outstanding r _ true rest = (r , demotion) ∷ (r , loopExit) ∷ rest
outstanding r _ false rest = (r , firstResult) ∷ (r , demotion) ∷ (r , loopExit) ∷ rest

-- Only observing physical monitors take pollResults. The lower dispatcher
-- still checks pool ownership, the caller, mux results and CM demotion.
pending : O.Outer → List Observation
pending s = collect (C.monitors ctx)
  where
  ctx = B.K.context (O.V.base (O.inner s))
  sub = C.subsystem ctx
  collect : Store JobId PS.Thread → List Observation
  collect [] = []
  collect ((_ , t) ∷ ts) with PS.pc t | lookup (PS.peerRef t) (C.SubContext.peers sub)
  ... | PS.observing | just p with lookup (PS.peerRef t) (C.SubContext.monitors sub)
  ...   | nothing = outstanding (PS.peerRef t) (Peer.status p) false (collect ts)
  ...   | just _ = outstanding (PS.peerRef t) (Peer.status p) true (collect ts)
  collect ((_ , t) ∷ ts) | _ | _ = collect ts

private
  sameWait : Wait → Wait → Bool
  sameWait firstResult firstResult = true
  sameWait demotion demotion = true
  sameWait loopExit loopExit = true
  sameWait _ _ = false

  same : Observation → Observation → Bool
  same (r , x) (q , y) with r ≟ q
  ... | yes _ = sameWait x y
  ... | no _ = false

-- A read commits when at least one of this peer's outstanding observations
-- has been discharged. Other peers' observations must be retained in order.
-- The length indices certify the bound independently of the caller identity.
open import Data.List using (length)
data Change (n : ℕ) : ℕ → Set where
  unchanged : ∀ {m} → n ≡ m → Change n m
  woke : ∀ {m} → m < n → Change n m
  retry : ∀ {m} → Change n m

retain : ∀ {n m} → Change n m → Change (suc n) (suc m)
retain (unchanged refl) = unchanged refl
retain (woke less) = woke (s≤s less)
retain retry = retry

discharge : ∀ {n m} → Change n m → Change (suc n) m
discharge (unchanged refl) = woke ≤-refl
discharge (woke less) = woke (m≤n⇒m≤1+n less)
discharge retry = retry

compareWaits : (r : PeerConnectionId) (before after : List Observation) →
  Change (length before) (length after)
compareWaits r [] [] = unchanged refl
compareWaits r [] (_ ∷ _) = retry
compareWaits r ((q , x) ∷ xs) [] with r ≟ q
... | yes _ = discharge (compareWaits r xs [])
... | no _ = retry
compareWaits r (t ∷ xs) (u ∷ ys) with same t u
... | true = retain (compareWaits r xs ys)
... | false with r ≟ proj₁ t
...   | yes _ = discharge (compareWaits r xs (u ∷ ys))
...   | no _ = retry

-- Re-reading an unchanged set of pending observations always retries,
-- independently of which worker supplied the read.
private
  same-refl : ∀ t → same t t ≡ true
  same-refl (r , x) with r ≟ r
  ... | no contra = ⊥-elim (contra refl)
  ... | yes _ with x
  ...   | firstResult = refl
  ...   | demotion = refl
  ...   | loopExit = refl

compare-unchanged : ∀ r xs → compareWaits r xs xs ≡ unchanged refl
compare-unchanged r [] = refl
compare-unchanged r (t ∷ xs) rewrite same-refl t | compare-unchanged r xs = refl

pollPeer : O.OuterAction → Maybe PeerConnectionId
pollPeer (O.innerAct (O.V.pollResults r _)) = just r
pollPeer _ = nothing

private
  wake : ∀ {n m} → Change n m → O.Outer → Maybe O.Outer
  wake (woke _) t = just t
  wake _ _ = nothing

-- Use precisely the existing monitorPolls alphabet. A refused underlying
-- action remains refused and every visible successor is passed through.
accept : Maybe PeerConnectionId → O.Outer → Maybe O.Outer → Maybe O.Outer
accept nothing s next = next
accept (just r) s nothing = nothing
accept (just r) s (just t) = wake (compareWaits r (pending s) (pending t)) t

step : O.OuterAction → O.Outer → Maybe O.Outer
step a s = accept (pollPeer a) s (O.outerStep a s)

-- A visible action has exactly the original refusal or successor.
visible-step : ∀ a s → pollPeer a ≡ nothing → step a s ≡ O.outerStep a s
visible-step a s visible rewrite visible = refl

-- A successful underlying read still waits if its inputs yield no new
-- monitor observation, even when unrelated runtime fields differ.
wait-unchanged : ∀ r s t → pending s ≡ pending t → accept (just r) s (just t) ≡ nothing
wait-unchanged r s t = same-inputs (pending s) (pending t)
  where
  same-inputs : ∀ xs ys → xs ≡ ys → wake (compareWaits r xs ys) t ≡ nothing
  same-inputs xs .xs refl rewrite compare-unchanged r xs = refl

closed : ∀ s → B.completed s ≡ true → ∀ a → step a s ≡ nothing
closed s finished a rewrite B.completed-disabled s finished a with pollPeer a
... | nothing = refl
... | just _ = refl

module H = Dispatch O.Outer O.OuterAction step B.completed closed B.monitorPolls

-- Each hidden label is exactly a poll. Pattern matching on the shared
-- observation also covers future visible constructors without hiding them.
hidden-poll : ∀ a → B.monitorPolls a ≡ true →
  Σ PeerConnectionId (λ r → pollPeer a ≡ just r)
hidden-poll (O.innerAct (O.V.pollResults r _)) refl = r , refl

private
  impossible : ∀ {t : O.Outer} → nothing ≡ just t → ⊥
  impossible ()

decreases : ∀ r s {next t} → accept (just r) s next ≡ just t →
  length (pending t) < length (pending s)
decreases r s {nothing} ()
decreases r s {just u} eq with compareWaits r (pending s) (pending u)
... | retry = ⊥-elim (impossible eq)
... | unchanged _ = ⊥-elim (impossible eq)
... | woke less with just-injective eq
...   | refl = less

no-silent-run : ∀ s → Acc _<_ (length (pending s)) → ¬ H.SilentRun s
no-silent-run s (acc smaller) chain with hidden-poll (H.SilentRun.event chain) (H.SilentRun.hidden chain)
... | r , isPoll = no-silent-run dest (smaller (decreases r s {next = O.outerStep a s} {t = dest} edge)) (H.SilentRun.tail chain)
  where
  a = H.SilentRun.event chain
  dest = H.SilentRun.destination chain
  edge : accept (just r) s (O.outerStep a s) ≡ just dest
  edge rewrite sym isPoll = H.SilentRun.taken chain

import ConnectionManagement.CSP.Dispatcher as Dispatcher
module Raw = Dispatcher O.Outer O.OuterAction step
open import Semantics.DivergenceFree {E = Raw.Channel} {I = ExtI Raw.Channel} using (DivergenceFree)

-- Visible steps may replenish waits. Every reachable residual nevertheless
-- has only finitely many outstanding observations in its next silent segment.
divergence-free : ∀ start → DivergenceFree (H.Hidden start)
divergence-free start = H.no-livelock λ { {t = t} _ → no-silent-run t (<-wellFounded _) }
