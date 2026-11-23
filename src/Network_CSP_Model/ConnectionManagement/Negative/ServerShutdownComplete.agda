{-# OPTIONS --guardedness #-}

-- SI5a on an actual run: the initialized scheduled-node close of
-- Negative/PoolRelays (the accepted server-return run lifted inside the relays
-- scope, then relays cancel, join and owner return) satisfies the general
-- shutdown certificate. Nothing about the run is asserted by hand.
module ConnectionManagement.Negative.ServerShutdownComplete where

open import Data.Bool using (true)
open import Data.Maybe using (just)
open import Relation.Nullary using (¬_)
open import Process_Trees using (ExtI)
open import ConnectionManagement.Negative.ServerPeers using (module Protocols)
import ConnectionManagement.Negative.PoolRelays as Relays
import ConnectionManagement.Negative.MuxPublicationInboundFixtures as I
import ConnectionManagement.Negative.GovernorPool as Prior
import ConnectionManagement.Rules.PoolRelays as RR
import ConnectionManagement.Properties.ServerShutdownComplete as SI5
import ConnectionManagement.CSP.SupervisedProgress as Progress
private
  module Done = Protocols.StartTrace.ScopedCM.Completion
  module Shutdown = SI5 I.bearerClosed Prior.classify
  module Certificate = Shutdown.Protocols Protocols.capability
  module Raw = Progress I.bearerClosed Prior.classify Protocols.capability

scheduled-close : Certificate.Complete true Done.serverFinished (just RR.joined)
scheduled-close = Certificate.complete Protocols.initializer Relays.Initialized.initialized-relays-close

open import Semantics.Deadlock {E = Raw.B.Channel} {I = ExtI Raw.B.Channel}
  using (HasDeadlock; DeadlockFree; hasDeadlock⇒¬deadlockFree)

-- A checked successful shutdown reaches a stuck raw CSP state because this
-- observation alphabet does not represent successful termination with tick.
abstract
  raw-completion-is-stuck :
    HasDeadlock (Raw.B.Process (Raw.O.outer Protocols.initial (RR.initial true)))
  raw-completion-is-stuck =
    Raw.finished-is-raw-deadlock Relays.Initialized.initialized-relays-close

  raw-not-deadlock-free :
    ¬ DeadlockFree (Raw.B.Process (Raw.O.outer Protocols.initial (RR.initial true)))
  raw-not-deadlock-free = hasDeadlock⇒¬deadlockFree raw-completion-is-stuck
