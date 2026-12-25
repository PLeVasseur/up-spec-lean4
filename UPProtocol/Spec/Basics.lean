import UPProtocol.Spec.Basics.Fields
import UPProtocol.Spec.Basics.HeapClasses
import UPProtocol.Spec.Basics.Hex
import UPProtocol.Spec.Basics.Identity
import UPProtocol.Spec.Basics.Ledger
import UPProtocol.Spec.Basics.Ownership
import UPProtocol.Spec.Basics.Permits
import UPProtocol.Spec.Basics.Registry
import UPProtocol.Spec.Basics.Rpc
import UPProtocol.Spec.Basics.Startup
import UPProtocol.Spec.Basics.Status
import UPProtocol.Spec.Basics.Transition
import UPProtocol.Spec.Basics.UAttributes
import UPProtocol.Spec.Basics.UUID
import UPProtocol.Spec.Basics.UUri

/-!
# uProtocol Basics — executable definitions

## Main definitions
Addresses, identifiers, messages, invocation clocks, ownership, startup, permits and reports.

## Main theorems
See `UPProtocol.Thm.Basics` for round trips, transport validation, conservation and gap witnesses.

## up-spec References
Sealed `up-spec` tree `44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`.
basics/uri.adoc `dsn~uri-path-mapping~4`, basics/uuid.adoc `dsn~uuid-spec~2`,
basics/uattributes.adoc `def~umessage-send-validation-set~2`,
basics/ownership.adoc `req~sdk-owned-frame-held-not-reused~3`,
basics/resources/startup-memory.adoc `req~sdk-memory-within-region~1`,
basics/resources/heap-classes-and-permits.adoc `req~sdk-heap-route-class-checked~2`.
-/
