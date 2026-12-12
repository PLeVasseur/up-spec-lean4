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
import UPProtocol.Thm.Safety.Watchdog

/-!
# Safety overlay — verified properties

## Main definitions
The package, policy, monitor, protected topic and deferred return composition.

## Main theorems
See `UPProtocol.Thm.Safety.EndToEndFFI` for `freedom_from_interference`.

## up-spec References
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~1`
-/
