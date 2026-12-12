import UPProtocol.Thm.Basics.HeapClasses
import UPProtocol.Thm.Basics.Hex
import UPProtocol.Thm.Basics.Ledger
import UPProtocol.Thm.Basics.Ownership
import UPProtocol.Thm.Basics.Permits
import UPProtocol.Thm.Basics.Proto
import UPProtocol.Thm.Basics.Registry
import UPProtocol.Thm.Basics.Rpc
import UPProtocol.Thm.Basics.Startup
import UPProtocol.Thm.Basics.Status
import UPProtocol.Thm.Basics.Transition
import UPProtocol.Thm.Basics.UAttributes
import UPProtocol.Thm.Basics.UUID
import UPProtocol.Thm.Basics.UUri

/-!
# uProtocol Basics — machine-checked properties

## Main definitions
Addresses, identifiers, messages, invocation clocks, ownership, startup, permits and reports.

## Main theorems
See `UPProtocol.Thm.Basics` for round trips, transport validation, conservation and gap witnesses.

## up-spec References
W637, tree `92fa3d1590e9fcaf66719a35d1197ec89a2db983`.
basics/uri.adoc `dsn~uri-path-mapping~4`, basics/uuid.adoc `dsn~uuid-spec~2`,
basics/uattributes.adoc `def~umessage-send-validation-set~1`,
basics/ownership.adoc `req~sdk-owned-frame-held-not-reused~1`,
basics/resources/startup-memory.adoc `req~sdk-memory-within-region~1`,
basics/resources/heap-classes-and-permits.adoc `req~sdk-heap-route-class-checked~1`.
-/
