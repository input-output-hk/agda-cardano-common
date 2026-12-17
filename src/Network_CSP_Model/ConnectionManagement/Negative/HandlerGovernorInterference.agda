{-# OPTIONS --guardedness #-}

-- Retained preparation does not bypass cancellation, assertion or score guards.
module ConnectionManagement.Negative.HandlerGovernorInterference where

open import Data.List using (map; []; _∷_)
open import Data.Integer using (+_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
import Data.Maybe as Maybe
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Process_Trees
open import ConnectionManagement.Machine
open import ConnectionManagement.CSP.Process
open import ConnectionManagement.CSP.Correspondence using (refused-extension)
open import ConnectionManagement.CSP.HandlerGovernorInterference
import ConnectionManagement.CSP.InboundRelease as Release
import ConnectionManagement.CSP.RemoteState as Remote
import ConnectionManagement.CSP.Pruning as Prune
import ConnectionManagement.Rules.InboundRelease as R
import ConnectionManagement.Rules.RemoteState as RS
open import ConnectionManagement.Domain using (addr; ipv4; inbound; ident)
import ConnectionManagement.OutboundMachine as O
import ConnectionManagement.Rules.OutboundAcquire as A
import ConnectionManagement.Rules.OutboundCases as C
open import Semantics.Failures {E = Channel} {I = ExtI Channel} using (traces)

-- Pending cancellation must be delivered before release can return.
no-premature-release : ¬ traces (Process Release.requested)
  (map label (releaseStep R.returnToIG ∷ []))
no-premature-release = refused-extension {as = []} done Release.premature-return-refused
-- Self-pruning retained preparation, but the assertion phase still intervenes.
no-premature-prune-return : ¬ traces (Process Remote.p₁)
  (map label (remoteStep RS.returnToIG ∷ []))
no-premature-prune-return = refused-extension {as = []} done Remote.pruning-cannot-return
-- A scored transaction cannot be repeated using the preceding generation.
stale-pruning-refused : advance (remoteStep (RS.transactPruning 0 Prune.draws))
  (record Prune.multi { pruningGeneration = 1 }) ≡ nothing
stale-pruning-refused = refl
no-stale-pruning : ¬ traces (Process (record Prune.multi { pruningGeneration = 1 }))
  (map label (remoteStep (RS.transactPruning 0 Prune.draws) ∷ []))
no-stale-pruning = refused-extension {as = []} done stale-pruning-refused

-- Outbound selection and remote pruning share one draw counter (one stdGenVar).
-- Request for a peer absent from the map: the draw commits, the world is unchanged.
drawRequest : A.Request
drawRequest = A.acquireRequest (addr ipv4 9 3001) (ident 9) (ident 9) inbound nothing
-- Remote pruning fixture with one caller about to select.
beforeDraw : O.Configuration
beforeDraw = record (O.initial Prune.multi)
  { acquiring = (ident 9 , A.frame drawRequest A.selecting) ∷ [] }
-- The same fixture after the outbound selection consumed draw 0.
afterDraw : O.Configuration
afterDraw = O.setDrawGeneration 1 (record beforeDraw
  { acquiring = (ident 9 , A.frame drawRequest (A.count (A.complete (C.raised C.inboundNotFound)))) ∷ [] })
-- The outbound selection commits and advances the shared counter.
outbound-draw-commits : O.advance (O.acquire (ident 9) (A.select nothing)) beforeDraw ≡ just afterDraw
outbound-draw-commits = refl
-- Remote pruning cannot reuse ticket 0 after the outbound draw.
stale-ticket-after-outbound-draw : O.advance (O.inbound (remoteStep (RS.transactPruning 0 Prune.draws))) afterDraw ≡ nothing
stale-ticket-after-outbound-draw = refl
-- The fresh ticket 1 is accepted and advances the same counter to 2.
fresh-ticket-after-outbound-draw : Maybe.map O.drawGeneration
  (O.advance (O.inbound (remoteStep (RS.transactPruning 1 Prune.draws))) afterDraw) ≡ just 2
fresh-ticket-after-outbound-draw = refl
