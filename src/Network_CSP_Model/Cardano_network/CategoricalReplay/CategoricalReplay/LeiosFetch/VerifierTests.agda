{-# OPTIONS --safe #-}

-- Execute the unmodified generic verifier against explicit Fetch hint sequences.
module CategoricalReplay.LeiosFetch.VerifierTests where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_,_; Σ-syntax)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (does; toWitnessFalse)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import CategoricalCrypto.Channel.Core using (_⊗₀_)
import CategoricalCrypto.Machine.Trace as Generic
import Cardano_network.Replay.LeiosFetchSession as Fetch
import CategoricalReplay.LeiosFetch.Machine as Machine
import CategoricalReplay.LeiosFetch.Checkable as Checker
import CategoricalReplay.LeiosFetch.Tests as Examples

open Machine 2
open Checker 2
module V = Verify

-- Keep source rows unchanged when constructing explicit visible entries.
row : Fetch.E → V.Entry
row e = V.⟨_,_⟩ wire (event e)

silent : Hint → V.Entry
silent h = V.⟨_,_⟩ h internal

-- These booleans compute generic decisions, rather than handcrafted run proofs.
accepts : Fetch.St → V.Trace → Bool
accepts s es = does (V.validTrace? complete s es)

-- The generic structured error retains the first failing expanded entry.
errorPosition : ∀ {s es} → V.TraceErr s es → ℕ
errorPosition (V.here _) = 1
errorPosition (V.there _ err) = suc (errorPosition err)

failureAt : Fetch.St → V.Trace → Maybe ℕ
failureAt s es with V.verifyTrace s es
... | inj₁ err = just (errorPosition err)
... | inj₂ _ = nothing

client : V.Trace
client = map row Examples.clientEvents

server : V.Trace
server =
  row (Fetch.Recv , Fetch.MsgLeiosBlockRequest 1 10) ∷
  silent serve ∷
  row (Fetch.Send , Fetch.MsgLeiosBlock 1 1) ∷
  row (Fetch.Recv , Fetch.MsgLeiosDone) ∷ []

draining : V.Trace
draining =
  row (Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷
  silent drain ∷
  row (Fetch.Recv , Fetch.MsgLeiosBlock 2 1) ∷
  row (Fetch.Send , Fetch.MsgLeiosDone) ∷ []

thrown : V.Trace
thrown =
  row (Fetch.Recv , Fetch.MsgLeiosBlockRequest 1 10) ∷
  silent throw ∷ []

client-accepted : accepts clientInitial client ≡ true
client-accepted = refl

server-accepted : accepts serverInitial server ≡ true
server-accepted = refl

drain-accepted : accepts clientInitial draining ≡ true
drain-accepted = refl

-- Throw and service are distinct legal choices at the SAME busy server state.
throw-prefix-accepted : accepts serverInitial thrown ≡ true
throw-prefix-accepted = refl

-- A supplied hint sequence must account for the unlogged application service.
missing-service-rejected : accepts serverInitial (map row Examples.serverEvents) ≡ false
missing-service-rejected = refl

missing-service-position : failureAt serverInitial (map row Examples.serverEvents) ≡ just 2
missing-service-position = refl

-- A failed supplied expansion does not refute the unhinted log: server is accepted above.
wire-internal-rejected : accepts serverInitial (silent wire ∷ []) ≡ false
wire-internal-rejected = refl

service-on-client-rejected : accepts clientInitial (silent serve ∷ []) ≡ false
service-on-client-rejected = refl

throw-on-client-rejected : accepts clientInitial (silent throw ∷ []) ≡ false
throw-on-client-rejected = refl

drain-on-server-rejected : accepts serverInitial (silent drain ∷ []) ≡ false
drain-on-server-rejected = refl

-- An internal hint cannot be attached to a visible protocol row.
wrong-row-hint-rejected : accepts clientInitial
  (V.⟨_,_⟩ serve (event (Fetch.Send , Fetch.MsgLeiosDone)) ∷ []) ≡ false
wrong-row-hint-rejected = refl

-- The silent drain hint matters: checking a mismatching hash without it fails.
undrained-mismatch-rejected : accepts clientInitial (map row Examples.drainEvents) ≡ false
undrained-mismatch-rejected = refl

-- Three unanswered requests exceed the supplied client depth of two.
depth-rejected : accepts clientInitial
  (row (Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷
   row (Fetch.Send , Fetch.MsgLeiosBlockRequest 2 11) ∷
   row (Fetch.Send , Fetch.MsgLeiosBlockRequest 3 12) ∷ []) ≡ false
depth-rejected = refl

-- The existing bitmap/count guards are executed by the generic checker.
bitmap-count-rejected : accepts clientInitial
  (row (Fetch.Send , Fetch.MsgLeiosBlockTxsRequest 1 10 1 []) ∷ []) ≡ false
bitmap-count-rejected = refl

-- A real transaction request keeps the original bitmap decoding and FIFO count.
txClient : V.Trace
txClient =
  row (Fetch.Send , Fetch.MsgLeiosBlockTxsRequest 1 10 1 ((0 , 1) ∷ [])) ∷
  row (Fetch.Recv , Fetch.MsgLeiosBlockTxs 1 1) ∷
  row (Fetch.Send , Fetch.MsgLeiosDone) ∷ []

tx-client-accepted : accepts clientInitial txClient ≡ true
tx-client-accepted = refl

tx-count-mismatch-rejected : accepts clientInitial
  (row (Fetch.Send , Fetch.MsgLeiosBlockTxsRequest 1 10 1 ((0 , 1) ∷ [])) ∷
   row (Fetch.Recv , Fetch.MsgLeiosBlockTxs 2 1) ∷ []) ≡ false
tx-count-mismatch-rejected = refl

-- Draining forbids new requests even when the visible depth would permit one.
request-after-drain-rejected : accepts clientInitial
  (silent drain ∷ row (Fetch.Send , Fetch.MsgLeiosBlockRequest 1 10) ∷ []) ≡ false
request-after-drain-rejected = refl

-- A throw ends this server prefix: a later reply cannot be justified by it.
reply-after-throw-rejected : accepts serverInitial
  (row (Fetch.Recv , Fetch.MsgLeiosBlockRequest 1 10) ∷
   silent throw ∷ row (Fetch.Send , Fetch.MsgLeiosBlock 1 1) ∷ []) ≡ false
reply-after-throw-rejected = refl

-- Complete turns a computed error into a refutation of ALL runs with these hints.
missing-service-impossible : ¬ (Σ[ t ∈ Fetch.St ]
  V.ValidTrace serverInitial (map row Examples.serverEvents) t)
missing-service-impossible =
  toWitnessFalse {a? = V.validTrace? complete serverInitial (map row Examples.serverEvents)} tt

-- Exact output comparison unfolds only the opaque typed-channel representation.
opaque
  unfolding _⊗₀_

  outputEq : DecidableEquality (Generic.Output machine)
  outputEq (inj₁ e) (inj₁ f) with Fetch._≟E_ e f
  ... | Relation.Nullary.yes refl = Relation.Nullary.yes refl
  ... | Relation.Nullary.no neq = Relation.Nullary.no λ { refl → neq refl }

exact : Generic.Observation machine
exact = Generic.exactOutputs machine outputEq

-- Silent entries have a corresponding nothing expectation; visible rows echo E.
clientOutputs : List (Maybe (Generic.Output machine))
clientOutputs = map (λ e → just (output e)) Examples.clientEvents

serverOutputs : List (Maybe (Generic.Output machine))
serverOutputs =
  just (output (Fetch.Recv , Fetch.MsgLeiosBlockRequest 1 10)) ∷ nothing ∷
  just (output (Fetch.Send , Fetch.MsgLeiosBlock 1 1)) ∷
  just (output (Fetch.Recv , Fetch.MsgLeiosDone)) ∷ []

opaque
  unfolding outputEq

  client-outputs-pass : does (V.passing? complete exact clientInitial client clientOutputs) ≡ true
  client-outputs-pass = refl

  server-outputs-pass : does (V.passing? complete exact serverInitial server serverOutputs) ≡ true
  server-outputs-pass = refl

  missing-output-rejected : does (V.passing? complete exact clientInitial client []) ≡ false
  missing-output-rejected = refl

  wrong-output-rejected : does (V.passing? complete exact clientInitial client
    (nothing ∷ nothing ∷ nothing ∷ [])) ≡ false
  wrong-output-rejected = refl
