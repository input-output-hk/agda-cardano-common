{-# OPTIONS --safe #-}

-- Checking supplied Fetch hints; reconstruction of hints is a separate layer.
open import Data.Nat using (ℕ)

module CategoricalReplay.LeiosFetch.Checkable (k : ℕ) where

open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (_×_; _,_; proj₁; Σ-syntax)
open import Data.Maybe using (just; nothing)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst)
open import CategoricalCrypto.Channel.Core using (_⊗₀_)
import CategoricalCrypto.Machine.Trace as Trace
import Cardano_network.Replay.LeiosFetchSession as Fetch
import CategoricalReplay.LeiosFetch.Machine as FetchMachine

open FetchMachine k
module F = Fetch.Spec k

-- Visible moves are deterministic; hints distinguish the silent alternatives.
data Hint : Set where
  wire serve throw drain : Hint

-- The hint is read from the original transition, never from a proof in a log.
silentHint : ∀ {s t} → F._-τ→_ s t → Hint
silentHint F.sServe = serve
silentHint F.sThrow = throw
silentHint F.cStop = drain

hintOf : ∀ {s i} → Trace.Step machine s i → Hint
hintOf (Trace.step _ _ (event-step _)) = wire
hintOf (Trace.step _ _ (silent-step pr)) = silentHint pr

-- This is definitionally the StepWith field of the Checkable record below.
WithHint : Hint → Fetch.St → Trace.Input machine → Set
WithHint h s i = Σ[ x ∈ Trace.Step machine s i ] hintOf x ≡ h

-- Error reasons support future diagnostics; refutations justify completeness.
data Reason : Set where
  wrong-hint illegal-event service-disabled throw-disabled drain-disabled : Reason

record Error (h : Hint) (a : Action) (s : Fetch.St) : Set where
  constructor failure
  field
    reason     : Reason
    impossible : ¬ WithHint h s (input a)
open Error public

-- A constructor-shaped view retains the request needed by a silent server step.
data Busy : Fetch.St → Set where
  busy : ∀ {r} → Busy (Fetch.sBusy r)

busy? : ∀ s → Dec (Busy s)
busy? (Fetch.sBusy _) = yes busy
busy? (Fetch.cOpen _) = no λ ()
busy? (Fetch.cDrain _) = no λ ()
busy? Fetch.cClosed = no λ ()
busy? Fetch.sIdle = no λ ()
busy? (Fetch.sReady _) = no λ ()
busy? Fetch.sThrown = no λ ()
busy? Fetch.sClosed = no λ ()

-- Only an open client may choose the silent stop-and-drain transition.
data Open : Fetch.St → Set where
  opened : ∀ {q} → Open (Fetch.cOpen q)

open? : ∀ s → Dec (Open s)
open? (Fetch.cOpen _) = yes opened
open? (Fetch.cDrain _) = no λ ()
open? Fetch.cClosed = no λ ()
open? Fetch.sIdle = no λ ()
open? (Fetch.sBusy _) = no λ ()
open? (Fetch.sReady _) = no λ ()
open? Fetch.sThrown = no λ ()
open? Fetch.sClosed = no λ ()

-- Complete successor enumeration proves that an empty visible menu refutes a step.
no-event : ∀ {s e} → F.steps s e ≡ [] → ∀ {t} → ¬ F._-[_]→_ s e t
no-event {s} {e} eq {t} pr with
  subst (λ xs → t ∈ map proj₁ xs) eq (F.after-complete pr)
... | ()

-- Each visible constructor fixes the target, independently of guard proofs.
visible-unique : ∀ {s e t u} → F._-[_]→_ s e t → F._-[_]→_ s e u → t ≡ u
visible-unique (F.cSendBlockReq _) (F.cSendBlockReq _) = refl
visible-unique (F.cSendTxsReq _ _ _ _) (F.cSendTxsReq _ _ _ _) = refl
visible-unique (F.cRecvBlock _) (F.cRecvBlock _) = refl
visible-unique (F.cRecvTxs _ _) (F.cRecvTxs _ _) = refl
visible-unique F.cSendDone F.cSendDone = refl
visible-unique (F.cDrainBlock _) (F.cDrainBlock _) = refl
visible-unique (F.cDrainTxs _ _) (F.cDrainTxs _ _) = refl
visible-unique F.cDrainDone F.cDrainDone = refl
visible-unique F.sRecvBlockReq F.sRecvBlockReq = refl
visible-unique (F.sRecvTxsReq _ _) (F.sRecvTxsReq _ _) = refl
visible-unique F.sSendBlock F.sSendBlock = refl
visible-unique F.sSendTxs F.sSendTxs = refl
visible-unique F.sRecvDone F.sRecvDone = refl

-- Only proof code needs to inspect the opaque channel sum representation.
opaque
  unfolding _⊗₀_

  reject-wire-internal : ∀ {s} → ¬ WithHint wire s (input internal)
  reject-wire-internal (Trace.step _ _ (silent-step F.sServe) , ())
  reject-wire-internal (Trace.step _ _ (silent-step F.sThrow) , ())
  reject-wire-internal (Trace.step _ _ (silent-step F.cStop) , ())

  reject-event-hint : ∀ {h s e} → wire ≢ h → ¬ WithHint h s (input (event e))
  reject-event-hint neq (Trace.step _ _ (event-step _) , eq) = neq eq

  reject-event : ∀ {s e} → (∀ {t} → ¬ F._-[_]→_ s e t) →
                 ¬ WithHint wire s (input (event e))
  reject-event absent (Trace.step _ _ (event-step pr) , _) = absent pr

  reject-service : ∀ {s} → ¬ Busy s → ¬ WithHint serve s (input internal)
  reject-service absent (Trace.step _ _ (silent-step F.sServe) , refl) = absent busy

  reject-throw : ∀ {s} → ¬ Busy s → ¬ WithHint throw s (input internal)
  reject-throw absent (Trace.step _ _ (silent-step F.sThrow) , refl) = absent busy

  reject-drain : ∀ {s} → ¬ Open s → ¬ WithHint drain s (input internal)
  reject-drain absent (Trace.step _ _ (silent-step F.cStop) , refl) = absent opened

  -- This proves output/target uniqueness for arbitrary machine inputs.
  hinted-unique : ∀ {h i s} (x y : WithHint h s i) →
    (Trace.Step.out (proj₁ x) , Trace.Step.next (proj₁ x)) ≡
    (Trace.Step.out (proj₁ y) , Trace.Step.next (proj₁ y))
  hinted-unique (Trace.step _ _ (event-step pr) , refl)
                (Trace.step _ _ (event-step qr) , refl) with visible-unique pr qr
  ... | refl = refl
  hinted-unique (Trace.step _ _ (silent-step F.sServe) , refl)
                (Trace.step _ _ (silent-step F.sServe) , refl) = refl
  hinted-unique (Trace.step _ _ (silent-step F.sThrow) , refl)
                (Trace.step _ _ (silent-step F.sThrow) , refl) = refl
  hinted-unique (Trace.step _ _ (silent-step F.cStop) , refl)
                (Trace.step _ _ (silent-step F.cStop) , refl) = refl

-- Reuse the original proof-carrying visible menu; no Fetch guard is rewritten.
checkStep : ∀ h a s → Error h a s ⊎ WithHint h s (input a)
checkStep wire (event e) s with F.steps s e in eq
... | [] = inj₁ (failure illegal-event (reject-event (no-event eq)))
... | (t , pr) ∷ _ = inj₂ (Trace.step _ t (event-step pr) , refl)
checkStep serve (event _) _ = inj₁ (failure wrong-hint (reject-event-hint λ ()))
checkStep throw (event _) _ = inj₁ (failure wrong-hint (reject-event-hint λ ()))
checkStep drain (event _) _ = inj₁ (failure wrong-hint (reject-event-hint λ ()))
checkStep wire internal _ = inj₁ (failure wrong-hint reject-wire-internal)
checkStep serve internal s with busy? s
... | yes (busy {r}) = inj₂ (Trace.step nothing (Fetch.sReady r) (silent-step F.sServe) , refl)
... | no absent = inj₁ (failure service-disabled (reject-service absent))
checkStep throw internal s with busy? s
... | yes busy = inj₂ (Trace.step nothing Fetch.sThrown (silent-step F.sThrow) , refl)
... | no absent = inj₁ (failure throw-disabled (reject-throw absent))
checkStep drain internal s with open? s
... | yes (opened {q}) = inj₂ (Trace.step nothing (Fetch.cDrain q) (silent-step F.cStop) , refl)
... | no absent = inj₁ (failure drain-disabled (reject-drain absent))

-- These are instances of the unmodified categorical-crypto trace interface.
checkable : Trace.Checkable machine
checkable = record
  { Hint = Hint
  ; hintOf = hintOf
  ; Msg = Action
  ; embed = input
  ; Err = Error
  ; checkStep = checkStep
  }

complete : Trace.Complete machine checkable
complete = record { refute = impossible ; unique = hinted-unique }

-- Generic verification and output observations are available through this module.
module Verify = Trace.Verifier machine checkable

-- The observed log is obtained from supplied entries by deleting internal actions.
events : Verify.Trace → List Fetch.E
events [] = []
events (Verify.⟨_,_⟩ _ internal ∷ rest) = events rest
events (Verify.⟨_,_⟩ _ (event e) ∷ rest) = e ∷ events rest

opaque
  unfolding _⊗₀_

  -- Verification preserves every supplied visible row and introduces none.
  verified-observation : ∀ {s es t} (vt : Verify.ValidTrace s es t) →
    Observes (Verify.labels vt) (events es)
  verified-observation Verify.[] = empty
  verified-observation (Verify.ok∷ (Trace.step _ _ (silent-step _) , _) vt) =
    hide-silent (verified-observation vt)
  verified-observation (Verify.ok∷ (Trace.step _ _ (event-step _) , _) vt) =
    keep-event (verified-observation vt)

-- Every generic verifier success yields the original weak Fetch execution.
verified-sound : ∀ {s es t} → Verify.ValidTrace s es t →
  Original._⇒⟨_⟩_ s (events es) t
verified-sound vt = sound (Verify.toRun vt) (verified-observation vt)
