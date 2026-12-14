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
  `req~ssr-element-configurations~3`
-/

namespace UPProtocol.Safety.ElementConfigurations

/-- `req~ssr-element-configurations~3`: the package's compatibility statement must come from its
releaser and cover the configuration's exact component versions, never the package itself. -/
example (c : CompatRecord) (row : PackageRow) (parts : List Source) (id rev : Nat)
    (self : Source.package id rev ∈ c.components) :
    c.witnesses row parts (.package id rev) = false :=
  self_compat_not_witness c row parts _ self

/-- A supplier statement offered for an extension-released package. -/
private def supplierStatement : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [1] }

#guard supplierStatement.witnesses
    { id := 7, revision := 2, authority := some (.extension "x") } [.package 7 2, .part 8 3]
    (.package 7 2) = false

end UPProtocol.Safety.ElementConfigurations
