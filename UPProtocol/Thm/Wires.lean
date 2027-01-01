import UPProtocol.Thm.Wires.Epoch
import UPProtocol.Thm.Wires.Identity
import UPProtocol.Thm.Wires.Lease
import UPProtocol.Thm.Wires.Native
import UPProtocol.Thm.Wires.Profile
import UPProtocol.Thm.Wires.Protobuf
import UPProtocol.Thm.Wires.Rpc
import UPProtocol.Thm.Wires.Serialized
import UPProtocol.Thm.Wires.Slots
import UPProtocol.Thm.Wires.Window
import UPProtocol.Thm.Wires.Xcdr
import UPProtocol.Thm.Wires.XcdrInterop

/-!
# Wire invariants and counterexamples

## Main definitions
Use Serialized.receiveValueChecked or Native.assess after route setup and metadata admission.

## Main theorems
See docs/03-wires.md for verification scopes, source findings and executable scenarios.

## up-spec References
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc (req~wire-e2e-common-profile-v1~1)
* up-l1/wires/e2e/replay-window.adoc (req~wire-e2e-replay-window~1)
* up-l1/wires/native/layout-and-abi.adoc (req~wire-native-agreement~3; header-only versus
  Value alignment boundary checked by `UPProtocol.Wires.Native.preflight` and its theorems)
* up-l1/wires/serialized/format-and-encoding.adoc (req~wire-serialized-one-format~1)
* up-l1/wires/xcdrv2/types-and-encoding-headers.adoc (req~wire-xcdr2-types~1)
-/
