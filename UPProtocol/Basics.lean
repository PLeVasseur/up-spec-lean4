import UPProtocol.Basics.UUri
import UPProtocol.Basics.UUID
import UPProtocol.Basics.UAttributes
import UPProtocol.Basics.Startup
import UPProtocol.Basics.Permits
import UPProtocol.Basics.HeapClasses
import UPProtocol.Basics.OwnershipAndResources

/-!
# uProtocol basics
The public model lives in `UPProtocol.Basics`. Start with `basics/uri.adoc`
(`dsn~uri-pattern-matching~4`), `basics/uuid.adoc` (`dsn~uuid-spec~2`) and
`basics/uattributes.adoc` (`def~umessage-send-validation-set~1`).
Resource proofs cover `basics/ownership.adoc` (`req~sdk-owned-frame-one-owner~1`),
`basics/resources/startup-memory.adoc` (`req~sdk-memory-sealed-permanent~1`) and
`basics/resources/heap-classes-and-permits.adoc` (`req~sdk-heap-route-class-checked~1`).
See `docs/01-basics.md` for actor boundaries, model choices and the trace index.
-/
