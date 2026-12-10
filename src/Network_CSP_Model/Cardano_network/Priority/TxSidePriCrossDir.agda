{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Cardano network example — CROSS-DIRECTION regression for the
-- BlockFetch-over-LeiosFetch priority `bfOverLf`.
--
-- `TxSidePriOneLink`'s `p₀` runs both instances in direction `lo`.  Here
-- the one link runs BlockFetch on `lo` and LeiosFetch on `hi`
-- (`linkConfig = (lo , BlockFetch) ∷ (hi , LeiosFetch) ∷ []`).  Both
-- instances' `sndmsg`s go through the SAME per-link send arbiter
-- (`NetworkLink.Transmitterₗ l` accepts `sndmsg l d id` for every `d`), so
-- the order is link-wide and the priority must still bite:
--
--   * `crossBothBuffered` — both `Input` cells buffered, BF on `lo`, LF on `hi`.
--   * `cross-keeps-bf`     — BlockFetch's `sndmsg l₀ lo` is still offered.
--   * `cross-prunes-lf`    — LeiosFetch's `sndmsg l₀ hi` is NOT offered.
--   * `cross-lf-reappears` — after BlockFetch fires (`cross-bf-fires`),
--                            LeiosFetch's `sndmsg l₀ hi` is offered again.
--   * `cross-no-deadlock-*` — something is offered at both states.
--
-- Same route and caveats as `TxSidePriOneLink` (P1/P2/P3): a fully concrete
-- `Params` so `Priᶜ` reduces; hand-built representative states, not proven
-- reachable from `TxSideₗ-pri l₀`.
------------------------------------------------------------------------

open import Level using (0ℓ)
open import Data.Unit.Polymorphic using (⊤)
import Data.Unit as U
open import Data.Fin using (zero)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Function using (case_of_)

open import Process_Trees

open import Cardano_network.Params using (Params; uniqueCfg)
open import Cardano_network.Base
  using (N2N_BlockFetch; N2N_LeiosFetch; lo; hi; FromInitiator; OneTx; decOneTx)
open import Cardano_network.Priority.TxSidePriOneLink using (decEq⊤)

module Cardano_network.Priority.TxSidePriCrossDir where

-- `TxSidePriOneLink.p₀` with the one link running BlockFetch on `lo` and
-- LeiosFetch on `hi` (spelt out: record update `record p₀ { … }` does not
-- re-resolve `Params`' instance fields).
p₁ : Params
p₁ = record
  { Cookie   = U.⊤ ; Block  = U.⊤ ; LSlot = U.⊤
  ; VoterId  = U.⊤ ; VoteBlob = U.⊤
  ; Time     = U.⊤ ; Length = U.⊤
  ; time₀    = U.tt ; length₀ = U.tt
  ; numLinks = 1
  ; linkConfig = λ _ → (lo , N2N_BlockFetch) ∷ (hi , N2N_LeiosFetch) ∷ []
  ; linkConfig-unique = λ _ → uniqueCfg _
  ; decCookie = decEq⊤ ; decBlock = decEq⊤ ; decLSlot = decEq⊤
  ; decVoterId = decEq⊤ ; decVoteBlob = decEq⊤
  ; decTime = decEq⊤ ; decLength = decEq⊤
  ; EB = U.⊤ ; EBHash = U.⊤ ; decEB = decEq⊤ ; decEBHash = decEq⊤
  ; ebHash = λ _ → U.tt ; announcedEB = λ _ → nothing
  ; RbHash = U.⊤ ; decRbHash = decEq⊤ ; rbHash = λ b → b
  ; Tx = OneTx ; decTx = decOneTx ; TxHash = U.⊤ ; decTxHash = decEq⊤ ; txHash = λ _ → U.tt
  ; Size = U.⊤ ; decSize = decEq⊤ ; txSize = λ _ → U.tt
  ; slotOf = λ _ → U.tt }

open import Cardano_network.Data p₁
  using (Payload; DecEq-Payload; leiosFetch; MsgLFDone)
open import Cardano_network.Net p₁
  using (Net; Net-≟; Link; sndmsg; rcvack)
open import Cardano_network.Priority.BfOverLf p₁ using (bfOverLf)

open import CSP.Operators (Net-≟ {Payload})
  using (Output; _⦀_; Skip; Prefix₀)

open import Semantics.LTS      {E = Net Payload} {I = ExtI (Net Payload)}
  using (Event√; evl; evLabel; sVis; ev; _─[_]─►_)
open import Semantics.Refusals {E = Net Payload} {I = ExtI (Net Payload)} using (Offers)
open import CSP.Priority.Base    {0ℓ} {0ℓ} {Net Payload} using (FinBr)
open import CSP.Priority.Channel (Net-≟ {Payload}) using (Priᶜ)
open import CSP.Priority.Closure (Net-≟ {Payload}) using (finBr-prefix₀; finBr-Skip; finBr-⦀)
open import Cardano_network.Priority.NetworkLinkPri p₁ using (finBr-Output)

-- the sole link (`Fin 1`)
l₀ : Link
l₀ = zero

-- a concrete send payload (any inhabitant of the fully concrete `Payload`)
somePayload : Payload
somePayload = U.tt , FromInitiator , U.tt , leiosFetch MsgLFDone

-- BlockFetch send-buffered cell on direction `lo`
Pbf : PTree (Net Payload) (ExtI (Net Payload)) (⊤ {0ℓ})
Pbf = Output (sndmsg l₀ lo N2N_BlockFetch) somePayload (Prefix₀ (rcvack l₀ lo N2N_BlockFetch) Skip)

-- LeiosFetch send-buffered cell on the OTHER direction `hi`
Plf : PTree (Net Payload) (ExtI (Net Payload)) (⊤ {0ℓ})
Plf = Output (sndmsg l₀ hi N2N_LeiosFetch) somePayload (Prefix₀ (rcvack l₀ hi N2N_LeiosFetch) Skip)

-- the cross-direction contention state: both cells buffered, interleaved
crossBothBuffered : PTree (Net Payload) (ExtI (Net Payload)) (⊤ {0ℓ})
crossBothBuffered = Pbf ⦀ Plf

-- FinBr for `crossBothBuffered`
fb : FinBr crossBothBuffered
fb = finBr-⦀ (finBr-Output ⦃ DecEq-Payload ⦄ (finBr-prefix₀ finBr-Skip))
             (finBr-Output ⦃ DecEq-Payload ⦄ (finBr-prefix₀ finBr-Skip))

-- BlockFetch's `sndmsg` on `lo` (the dominating channel)
sBF : Event√ (⊤ {0ℓ})
sBF = evl (evLabel Payload (sndmsg l₀ lo N2N_BlockFetch) somePayload)

-- LeiosFetch's `sndmsg` on `hi` (dominated across directions)
sLF : Event√ (⊤ {0ℓ})
sLF = evl (evLabel Payload (sndmsg l₀ hi N2N_LeiosFetch) somePayload)

-- P1b (cross-direction): BlockFetch's `sndmsg l₀ lo` survives prioritisation.
cross-keeps-bf : Offers (Priᶜ bfOverLf crossBothBuffered fb) sBF
cross-keeps-bf = _ , sVis refl refl

-- P1a (cross-direction): LeiosFetch's `sndmsg l₀ hi` is pruned — its
-- dominator `sndmsg l₀ lo BlockFetch` is in `chan-supp fb`.
cross-prunes-lf : ¬ Offers (Priᶜ bfOverLf crossBothBuffered fb) sLF
cross-prunes-lf (_ , sVis {v = v} eqf br) with react-injective eqf
... | veq , _ =
  case subst (λ w → w (Payload , sndmsg l₀ hi N2N_LeiosFetch) somePayload ≡ just _)
             (sym veq) br of λ ()

-- BlockFetch's cell after its `sndmsg` hands off (offers only `rcvack`)
Pbf′ : PTree (Net Payload) (ExtI (Net Payload)) (⊤ {0ℓ})
Pbf′ = Prefix₀ (rcvack l₀ lo N2N_BlockFetch) Skip

-- the post-BF-step state: BlockFetch drained, LeiosFetch's cell untouched
crossBfDrained : PTree (Net Payload) (ExtI (Net Payload)) (⊤ {0ℓ})
crossBfDrained = Pbf′ ⦀ Plf

-- FinBr for `crossBfDrained`
fb′ : FinBr crossBfDrained
fb′ = finBr-⦀ (finBr-prefix₀ finBr-Skip) (finBr-Output ⦃ DecEq-Payload ⦄ (finBr-prefix₀ finBr-Skip))

-- the BlockFetch step out of `crossBothBuffered`, firing `sBF`
cross-bf-fires : crossBothBuffered ─[ ev sBF ]─► crossBfDrained
cross-bf-fires = sVis refl refl

-- P2 (cross-direction): with BlockFetch drained, LeiosFetch's `sndmsg l₀ hi`
-- is offered again — delayed, not lost.
cross-lf-reappears : Offers (Priᶜ bfOverLf crossBfDrained fb′) sLF
cross-lf-reappears = _ , sVis refl refl

-- P3 (cross-direction): the contended state still offers BlockFetch's `sndmsg`.
cross-no-deadlock-contended : Σ _ (Offers (Priᶜ bfOverLf crossBothBuffered fb))
cross-no-deadlock-contended = sBF , cross-keeps-bf

-- P3 (cross-direction): the drained state still offers LeiosFetch's `sndmsg`.
cross-no-deadlock-drained : Σ _ (Offers (Priᶜ bfOverLf crossBfDrained fb′))
cross-no-deadlock-drained = sLF , cross-lf-reappears
