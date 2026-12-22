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
The setup and group reports, protected receiver, arrival monitor and owner cells.

## Main theorems
`report_fits` and `group_report_fits` bound logical report rows. `freedom_from_interference`
covers the installed receiver's resource accounting.

## up-spec References
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~3`
-/

namespace UPProtocol.Safety.ElementConfigurations

/-- `req~ssr-element-configurations~3`: the package's compatibility statement must come from its
releaser and cover the participating parts and contexts. Listing itself is disqualifying. -/
example (c : CompatRecord) (row : PackageRow) (parts : List Source) (id rev : Nat)
    (contexts : List Nat)
    (self : Source.package id rev ∈ c.components) :
    c.witnesses row parts (.package id rev) contexts = false :=
  self_compat_not_witness c row parts _ self contexts

/-- Supplier statement for part 8 revision 3 in context 1. -/
private def supplierStatement : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [1] }

private def coveredBySupplier (a : Authority) (revision context : Nat) : Bool :=
  supplierStatement.witnesses { id := 7, revision := 2, authority := some a }
    [.package 7 2, .part 8 revision] (.package 7 2) [context]

#guard coveredBySupplier .supported 3 1
#guard !coveredBySupplier (.extension "x") 3 1
#guard !coveredBySupplier .supported 4 1
#guard !coveredBySupplier .supported 3 2

end UPProtocol.Safety.ElementConfigurations
