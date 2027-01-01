import UPProtocol.Thm.Safety.Checksum
import UPProtocol.Thm.Safety.EndToEndFFI
import UPProtocol.Thm.Safety.Isolation
import UPProtocol.Thm.Safety.PendingCleanup
import UPProtocol.Thm.Safety.ProtectedTopic
import UPProtocol.Thm.Safety.Replay
import UPProtocol.Thm.Safety.Startup
import UPProtocol.Thm.Safety.StrictMode
import UPProtocol.Thm.Safety.Timing
import UPProtocol.Thm.Safety.Trace
import UPProtocol.Thm.Safety.UUID
import UPProtocol.Thm.Safety.Watchdog

/-!
# Safety overlay — verified properties

## Main definitions
The `ModeLock` policy state machine, protected receiver, arrival monitor and owner cells.

## Main theorems
`reachable_locked_enforced` and `consumed_token_never_admitted` verify strict-mode lock
invariants. `freedom_from_interference` covers the installed receiver's resource accounting.
-/
