import UPProtocolCI.Pins.Held
import UPProtocolCI.MutationGuards
import UPProtocolCI.Witnesses
import UPProtocolCI.BaselineDefects

/-!
# UPProtocolCI

The primary modules do not import these five CI modules. The CI root imports
four suites with 226 executable guards. Build them with `lake build UPProtocolCI`.
Warnings are errors in this library.

* `UPProtocolCI.Pins.Held` checks behavior for 94 protected targets and includes
  regression cases for mutations of protected declarations.
* `UPProtocolCI.MutationGuards` covers other mutations.
* `UPProtocolCI.Witnesses` checks behaviors preserved across repairs.
* `UPProtocolCI.BaselineDefects` checks corrected behavior in ten regression sections.
  The comments explain the old failures.

`scripts/ci_gate.py --check-all` checks the CI graph and replays the four suites.
-/
