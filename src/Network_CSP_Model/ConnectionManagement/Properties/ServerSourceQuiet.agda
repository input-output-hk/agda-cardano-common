{-# OPTIONS --guardedness #-}

-- The quiet-governor predicate of MachineQuiet, lifted through the
-- publication-unwind layer and every Server admission step.
open import ConnectionManagement.Domain using (ErrorId)
open import Data.Bool using (Bool)
module ConnectionManagement.Properties.ServerSourceQuiet (isBearerClosed : ErrorId → Bool) where

open import Data.Bool using (true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ; _×_; _,_; proj₂)
open import Data.Unit using (⊤; tt)
open import Function using (case_of_; id; const)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Class.DecEq using (_≟_)
open import ConnectionManagement.Domain hiding (worker; local; mux; job; entry)
open import ConnectionManagement.Store using (lookup)
import ConnectionManagement.State as Shared
import ConnectionManagement.Machine as Machine
import ConnectionManagement.OutboundMachine as O
import ConnectionManagement.Rules.Server as Admission
import ConnectionManagement.ServerAdmission as Server
import ConnectionManagement.MuxPublicationUnwind as Publication
import ConnectionManagement.Properties.MuxPublicationUnwind as PublicationFacts
import ConnectionManagement.Properties.MuxHandlerExit as ExitFacts
import ConnectionManagement.Properties.MachineQuiet as MQ

private
  module S = Server isBearerClosed
  module N = Publication isBearerClosed using (step; source)
  module PubF = PublicationFacts isBearerClosed using (step-projects)
  module ExitF = ExitFacts isBearerClosed using (machine)

QC : O.Configuration → Set
QC c = MQ.QuietCore (O.core c)

-- Publication-unwind steps change the source only by outbound-machine steps.
publication-quiet : ∀ a n {n′} → N.step a n ≡ just n′ → QC (N.source n) → QC (N.source n′)
publication-quiet a n eq q = MQ.outbound-exec-quiet (proj₂ (ExitF.machine (PubF.step-projects a n eq))) q

-- Server steps: worker metadata, world writes, or publication steps.
QS : S.State → Set
QS s = QC (S.source s)
fork-quiet : ∀ w req s {t} → S.forkAccepted w req s ≡ just t → QS s → QS t
fork-quiet w req s eq with S.accepting (S.stage s) | S.listenerOpen s |
  S.sameLimit req (S.workers s) | S.fresh w s | S.fresh (Shared.child req) s |
  w ≟ Shared.child req | lookup (Shared.socketRef req) (Shared.sockets (S.shared s))
... | true | true | true | true | true | no _ | nothing =
  case just-injective eq of λ { refl → λ q → q }
... | false | _ | _ | _ | _ | _ | _ = case eq of λ ()
... | true | false | _ | _ | _ | _ | _ = case eq of λ ()
... | true | true | false | _ | _ | _ | _ = case eq of λ ()
... | true | true | true | false | _ | _ | _ = case eq of λ ()
... | true | true | true | true | false | _ | _ = case eq of λ ()
... | true | true | true | true | true | yes _ | _ = case eq of λ ()
... | true | true | true | true | true | no _ | just _ = case eq of λ ()

inherit-quiet : ∀ a s {t} → S.inherit a s ≡ just t → QS s → QS t
inherit-quiet a s eq with S.allowed a s
... | false = case eq of λ ()
... | true with N.step a (S.base s) in advanced
...   | nothing = case eq of λ ()
...   | just n = case just-injective eq of λ { refl → publication-quiet a (S.base s) advanced }

-- Return, exception and result observations change only raw-worker metadata.
body-restore-quiet : ∀ w s {t} → S.restoreWorker w s ≡ just t → QS s → QS t
body-restore-quiet w s eq with lookup w (S.workers s)
... | nothing = case eq of λ ()
... | just worker with S.pc worker
...   | S.closePrefix Shared.bodyFailed (S.raised fault) with N.step (S.runMachine (Machine.admissionStep w Admission.restoreBody)) (S.base s) in actual
...     | nothing = case eq of λ ()
...     | just n = case just-injective eq of λ { refl → publication-quiet (S.runMachine (Machine.admissionStep w Admission.restoreBody)) (S.base s) actual }
body-restore-quiet w s eq | just worker | S.calling = case eq of λ ()
body-restore-quiet w s eq | just worker | S.closeDisconnected = case eq of λ ()
body-restore-quiet w s eq | just worker | S.closeException fault = case eq of λ ()
body-restore-quiet w s eq | just worker | S.closePrefix Shared.hardLimitReached result = case eq of λ ()
body-restore-quiet w s eq | just worker | S.closePrefix Shared.forbidden result = case eq of λ ()
body-restore-quiet w s eq | just worker | S.closePrefix Shared.forkFailed result = case eq of λ ()
body-restore-quiet w s eq | just worker | S.closePrefix Shared.bodyFailed S.returned = case eq of λ ()
body-restore-quiet w s eq | just worker | S.bodyExited result = case eq of λ ()
body-restore-quiet w s eq | just worker | S.resultAvailable result = case eq of λ ()

private
  -- A successful observation must preserve quietness. There is no obligation
  -- when the operation has no successor.
  Keeps : S.State → Maybe S.State → Set
  Keeps s nothing = ⊤
  Keeps s (just t) = QS s → QS t

  -- Specialise the observation to the successor named by the step equation.
  use-keep : ∀ s m {t} → Keeps s m → m ≡ just t → QS s → QS t
  use-keep s nothing _ ()
  use-keep s (just t) keep refl = keep

  -- The four worker observations depend on the same pair of program counters.
  record Observations (s : S.State) (normal prefix : Maybe S.State)
                      (prefixError : ErrorId → Maybe S.State)
                      (exception : S.Fault → Maybe S.State) : Set where
    constructor observations
    field
      on-return           : Keeps s normal
      on-prefix-return    : Keeps s prefix
      on-prefix-exception : ∀ err → Keeps s (prefixError err)
      on-exception        : ∀ fault → Keeps s (exception fault)
  open Observations

  -- An enabled operation changes only the worker, so id preserves quietness.
  -- A disabled operation gives tt. The last two fields ignore the error or fault.
  observations-quiet : ∀ w s → Observations s
    (S.observeReturn w s) (S.prefixReturned w s)
    (λ err → S.prefixException w err s) (λ fault → S.observeException w fault s)
  observations-quiet w s with lookup w (S.workers s) | lookup w (Shared.admissions (S.shared s))
  ... | just worker | just a with S.pc worker | Shared.pc a
  ...   | S.calling | Shared.completedHandshake (Shared.connected _) = observations id tt (const tt) (const tt)
  ...   | S.calling | Shared.completedHandshake (Shared.disconnected _) = observations id tt (const tt) (const tt)
  ...   | S.calling | Shared.acquireMap = observations tt tt (const tt) (const tt)
  ...   | S.calling | Shared.count _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.prepare _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.selectEntry _ _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.forkHandler _ _ _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.publish _ _ _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.reject _ _ = observations tt tt (const tt) (const tt)
  ...   | S.calling | Shared.closeSocket Shared.hardLimitReached = observations tt id (const tt) (const tt)
  ...   | S.calling | Shared.closeSocket Shared.forbidden = observations tt tt (const id) (const tt)
  ...   | S.calling | Shared.closeSocket Shared.forkFailed = observations tt tt (const id) (const tt)
  ...   | S.calling | Shared.closeSocket Shared.bodyFailed = observations tt tt (const tt) (const tt)
  ...   | S.calling | Shared.finished _ = observations tt tt (const tt) (const tt)
  ...   | S.calling | Shared.countPublished _ _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.awaitHandshake _ _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.commitHandshake _ _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.countHandshake _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.notifyInbound _ = observations tt tt (const tt) (const id)
  ...   | S.calling | Shared.returnHandshake _ = observations tt tt (const tt) (const tt)
  ...   | S.calling | Shared.impossibleHandshake = observations tt tt (const tt) (const id)
  ...   | S.closeDisconnected | _ = observations tt tt (const tt) (const tt)
  ...   | S.closeException _ | _ = observations tt tt (const tt) (const tt)
  ...   | S.closePrefix _ _ | _ = observations tt tt (const tt) (const tt)
  ...   | S.bodyExited _ | _ = observations tt tt (const tt) (const tt)
  ...   | S.resultAvailable _ | _ = observations tt tt (const tt) (const tt)
  observations-quiet w s | nothing | _ = observations tt tt (const tt) (const tt)
  observations-quiet w s | just _ | nothing = observations tt tt (const tt) (const tt)

-- A completed handshake changes only the worker state.
return-quiet : ∀ w s {t} → S.observeReturn w s ≡ just t → QS s → QS t
return-quiet w s =
  use-keep s (S.observeReturn w s) (on-return (observations-quiet w s))

-- A hard-limit return schedules a prefix close.
prefix-return-quiet : ∀ w s {t} → S.prefixReturned w s ≡ just t → QS s → QS t
prefix-return-quiet w s =
  use-keep s (S.prefixReturned w s) (on-prefix-return (observations-quiet w s))

-- A prefix error schedules a close carrying the error.
prefix-exception-quiet : ∀ w err s {t} → S.prefixException w err s ≡ just t → QS s → QS t
prefix-exception-quiet w err s =
  use-keep s (S.prefixException w err s) (on-prefix-exception (observations-quiet w s) err)

-- An observed exception records the fault in the worker.
exception-quiet : ∀ w err s {t} → S.observeException w err s ≡ just t → QS s → QS t
exception-quiet w err s =
  use-keep s (S.observeException w err s) (on-exception (observations-quiet w s) err)

result-quiet : ∀ w s {t} → S.publishWorkerResult w s ≡ just t → QS s → QS t
result-quiet w s eq with lookup w (S.workers s)
... | nothing = case eq of λ ()
... | just worker with S.pc worker
...   | S.bodyExited r = case just-injective eq of λ { refl → λ q → q }
...   | S.calling = case eq of λ ()
...   | S.closeDisconnected = case eq of λ ()
...   | S.closeException _ = case eq of λ ()
...   | S.closePrefix _ _ = case eq of λ ()
...   | S.resultAvailable _ = case eq of λ ()

enact-prefix-quiet : ∀ w worker result outcome s {t} → S.enactPrefixClose w worker result outcome s ≡ just t →
  QS s → QS t
enact-prefix-quiet w worker result nothing s eq with N.step
  (S.runMachine (Machine.admissionStep w Admission.close)) (S.base s) in advanced
... | nothing = case eq of λ ()
... | just n = case just-injective eq of λ { refl →
  publication-quiet (S.runMachine (Machine.admissionStep w Admission.close)) (S.base s) advanced }
enact-prefix-quiet w worker result (just err) s eq = case just-injective eq of λ { refl → λ q → q }
close-prefix-quiet : ∀ w worker failure result outcome s {t} →
  S.closePrefixWorker w worker failure result outcome s ≡ just t → QS s → QS t
close-prefix-quiet w worker failure result outcome s eq with S.prefixMatches w failure s
... | false = case eq of λ ()
... | true = enact-prefix-quiet w worker result outcome s eq
close-quiet : ∀ w outcome s {t} → S.closeWorker w outcome s ≡ just t → QS s → QS t
close-quiet w outcome s eq with lookup w (S.workers s)
... | nothing = case eq of λ ()
... | just worker with S.pc worker
...   | S.closeDisconnected = case just-injective eq of λ { refl → λ q → q }
...   | S.closeException err = case just-injective eq of λ { refl → λ q → q }
...   | S.closePrefix f r = close-prefix-quiet w worker f r outcome s eq
...   | S.calling = case eq of λ ()
...   | S.bodyExited _ = case eq of λ ()
...   | S.resultAvailable _ = case eq of λ ()




scope-parts : ∀ x s {t} → S.scopeAdvance x s ≡ just t →
  Σ S.ScopePlan (λ p → S.chooseScope x s ≡ just p × S.enactScope p s ≡ just t)
scope-parts x s eq with S.chooseScope x s
... | nothing = case eq of λ ()
... | just p = p , refl , eq
-- Socket-only scopes retain this observer; physical scopes use the old lift.
enact-scope-quiet : ∀ p s {t} → S.enactScope p s ≡ just t → QS s → QS t
enact-scope-quiet (S.scopePlan st keep ig nothing) s eq = case just-injective eq of λ { refl → λ q → q }
enact-scope-quiet (S.scopePlan st keep ig (just a)) s eq with N.step a (S.base s) in advanced
... | nothing = case eq of λ ()
... | just n = case just-injective eq of λ { refl → publication-quiet a (S.base s) advanced }
enact-scope-quiet (S.socketScopePlan st keep ig sock owner) s eq = case just-injective eq of λ { refl → λ q → q }
scope-quiet : ∀ x s {t} → S.scopeAdvance x s ≡ just t → QS s → QS t
scope-quiet x s eq with S.chooseScope x s
... | nothing = case eq of λ ()
... | just p = enact-scope-quiet p s eq
-- Pre-birth close preserves this observation.
fork-close-quiet : ∀ outcome s {t} → S.closeFailedFork outcome s ≡ just t → QS s → QS t
fork-close-quiet outcome s eq with S.failedForkSocket s
... | nothing = case eq of λ ()
... | just sock with S.isAcceptedSocket sock s
...   | false = case eq of λ ()
...   | true = case just-injective eq of λ { refl → λ q → q }

server-quiet : ∀ a s {t} → S.step a s ≡ just t → QS s → QS t
server-quiet (S.closeForkFailure outcome) s eq = fork-close-quiet outcome s eq
server-quiet (S.acceptedFork w req) s eq = fork-quiet w req s eq
server-quiet (S.workerRestore w) s eq = body-restore-quiet w s eq
server-quiet (S.run a) s eq = inherit-quiet a s eq
server-quiet (S.workerReturned w) s eq = return-quiet w s eq
server-quiet (S.workerPrefixReturned w) s eq = prefix-return-quiet w s eq
server-quiet (S.workerPrefixException w err) s eq = prefix-exception-quiet w err s eq
server-quiet (S.workerException w err) s eq = exception-quiet w err s eq
server-quiet (S.workerClose w outcome) s eq = close-quiet w outcome s eq
server-quiet (S.workerResult w) s eq = result-quiet w s eq
server-quiet (S.scope x) s eq = scope-quiet x s eq

