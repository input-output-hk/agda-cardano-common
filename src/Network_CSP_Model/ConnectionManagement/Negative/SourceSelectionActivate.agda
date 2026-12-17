{-# OPTIONS --guardedness #-}

-- Eligible set, quota and clearing deadline in the source-configured run.
module ConnectionManagement.Negative.SourceSelectionActivate where
open import ConnectionManagement.Negative.FullConfiguredProfile
open import ConnectionManagement.Negative.FullConfiguredContractProfile using (module B)
import ConnectionManagement.Negative.FullConfiguredPromote as Prefix
import ConnectionManagement.Negative.FullConfiguredHot as Hot
import ConnectionManagement.Rules.OutboundGovernor as G
import ConnectionManagement.Subsystem as Sub
import ConnectionManagement.SourceInputs.Policy as Policy
import ConnectionManagement.SourceInputs.Ranking as Rank
import ConnectionManagement.SourceInputs.SourcePolicyOutbound6 as SourceHot
import ConnectionManagement.Scenarios.Admission as A
open import Data.Maybe using (map)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong)

-- The activation boundary uses the same source policy as the full outbound run.
current : Sub.Configuration
current = PS.machine (K.peers (V.base (Policy.runtime (B.runtime Prefix.s14))))
selectionInputs : List PeerAddr × ℕ
selectionInputs = G.eligible (Sub.now current) G.activate (Sub.privateState current) ,
  G.quota G.activate (Sub.privateState current)
source-inputs : selectionInputs ≡ (remote A.key₀ ∷ [] , 1)
source-inputs = refl

-- Selected list equals the fixture input for every policy ranking.
ranking-independent : ∀ less → Rank.pick less 1 (remote A.key₀ ∷ []) ≡ (remote A.key₀ ∷ [])
ranking-independent less = Rank.singleton less (remote A.key₀)

-- Therefore the real governor decision, not just set cardinality, is equal.
decision-independent : ∀ less →
  G.choose (Sub.now current) (Rank.pick less 1 (remote A.key₀ ∷ [])) (Sub.privateState current) ≡
  G.choose (Sub.now current) (remote A.key₀ ∷ []) (Sub.privateState current)
decision-independent less = cong (λ ps → G.choose (Sub.now current) ps (Sub.privateState current))
  (ranking-independent less)

-- The selected activation uses the pinned failure-clearing delay.
source-delay : Sub.clearFailDelay current ≡ 120
source-delay = refl

-- Check the actual configured dispatcher's successful completion edge.
source-completion-step :
  B.step Hot.a12 (SourceHot.configure Hot.s11) ≡ just (SourceHot.configure Hot.s12)
source-completion-step = refl

-- Observe the stored deadline after completion at time 3.
activated : Sub.Configuration
activated = PS.machine (K.peers (V.base (B.runtime (SourceHot.configure Hot.s12))))

completion-time : Sub.now activated ≡ 3
completion-time = refl

source-stored-deadline : map G.clearFailuresAt
  (lookup (remote A.key₀) (G.knownPeers (Sub.privateState activated))) ≡ just (just 123)
source-stored-deadline = refl
