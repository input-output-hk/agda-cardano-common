{-# OPTIONS --guardedness #-}

-- An actual livelock in the existing legacy hiding policy. The bare Machine
-- exposes egress configuration before the handler adapter supplies its
-- one-shot phase guard.
module ConnectionManagement.CSP.HiddenProgress where

open import Data.List using ([])
open import Data.Maybe using (just; from-just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Process_Trees using (ExtI)
open import ConnectionManagement.Domain using (ident; duplex)
import ConnectionManagement.State as S
import ConnectionManagement.Machine as M
open import ConnectionManagement.CSP.Process using (Channel; channel-≟; Process; action)
open import ConnectionManagement.CSP.Correspondence using (step-intro)
open import ConnectionManagement.CSP.Hiding using (HiddenProcess; internalSet)
import ConnectionManagement.Rules.IGRegistration as IG
import ConnectionManagement.Rules.MuxEgress as Egress
import ConnectionManagement.Scenarios.Admission as Admission
open import CSP.Laws.Traces.TraceLawsHide channel-≟ using (Hide-keep; Hide-hidden)
open import Semantics.LTS {E = Channel} {I = ExtI Channel}
  using (τ; _─[_]─►_; Diverges)
open import Semantics.Deadlock {E = Channel} {I = ExtI Channel}
  using (∖√-τ; ∖√-ev; ∖√-refl)
open import Semantics.DivergenceFree {E = Channel} {I = ExtI Channel}
  using (DivergenceFree)

-- The diagnostic machine starts with no installed mux and no live admissions.
start : M.Configuration
start = M.initial S.responderMode (S.state Admission.emptyCM [] [] [] [] 0 [] [] [])

-- Installation is visible. Configuring the plain layout leaves the mux
-- pristine, making the same configuration eligible again.
install configure : M.Action
install = M.igStep (IG.installHandle (ident 0) (ident 0) Admission.key₀ [] duplex)
configure = M.igStep (IG.configureEgress (ident 0) Egress.plainLayout 16 1000 [])

installed configured : M.Configuration
installed = from-just (M.advance install start)
configured = from-just (M.advance configure installed)

-- Both states are reached by the diagnostic dispatcher from its initializer.
install-step : M.advance install start ≡ just installed
install-step = refl

configure-step : M.advance configure installed ≡ just configured
configure-step = refl

-- Repetition arises from the existing dispatch rule and hiding set.
repeatable : M.advance configure configured ≡ just configured
repeatable = refl

hidden-loop : HiddenProcess configured ─[ τ ]─► HiddenProcess configured
hidden-loop = Hide-hidden internalSet (Process configured) {e = action} {a = configure}
  refl (step-intro {c = configured} {c′ = configured} {a = configure} repeatable)

-- An infinite silent execution, witnessed coinductively.
hidden-diverges : Diverges (HiddenProcess configured)
hidden-diverges .Diverges.next = HiddenProcess configured
hidden-diverges .Diverges.step = hidden-loop
hidden-diverges .Diverges.rest = hidden-diverges

-- The loop is reachable after one visible installation and one silent setup.
hidden-not-divergence-free : ¬ DivergenceFree (HiddenProcess start)
hidden-not-divergence-free free = free
  (∖√-ev (Hide-keep internalSet (Process start) {e = action} {a = install}
      (λ ()) (step-intro {c = start} {c′ = installed} {a = install} install-step))
    (∖√-τ (Hide-hidden internalSet (Process installed) {e = action} {a = configure}
      refl (step-intro {c = installed} {c′ = configured} {a = configure} configure-step)) ∖√-refl))
  hidden-diverges
