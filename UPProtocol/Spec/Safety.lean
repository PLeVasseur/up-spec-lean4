import UPProtocol.Spec.Safety.Checksum
import UPProtocol.Spec.Safety.EndToEndFFI
import UPProtocol.Spec.Safety.Isolation
import UPProtocol.Spec.Safety.PendingCleanup
import UPProtocol.Spec.Safety.ProtectedTopic
import UPProtocol.Spec.Safety.Replay
import UPProtocol.Spec.Safety.Startup
import UPProtocol.Spec.Safety.StrictMode
import UPProtocol.Spec.Safety.Timing
import UPProtocol.Spec.Safety.UUID
import UPProtocol.Spec.Safety.Watchdog

/-!
# Safety overlay — executable definitions

## Main definitions
`prepare` and `enterGroup` check setup and group storage. `installChecked` validates a
protected Publish receiver. `step` processes queue transfers, pull reports, takes and cleanup.
`generateId` is the safety profile's per-route message-ID generator.

## Main theorems
See `UPProtocol.Thm.Safety.EndToEndFFI` for `freedom_from_interference`.

## up-spec References
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~3`
* safety/requirements/up-rust/basics/uuid.adoc
  `def~ssr-ids-generator-input~2`
-/
