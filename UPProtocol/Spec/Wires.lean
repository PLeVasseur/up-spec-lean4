import UPProtocol.Spec.Wires.Epoch
import UPProtocol.Spec.Wires.Identity
import UPProtocol.Spec.Wires.Lease
import UPProtocol.Spec.Wires.Native
import UPProtocol.Spec.Wires.Profile
import UPProtocol.Spec.Wires.Protobuf
import UPProtocol.Spec.Wires.Rpc
import UPProtocol.Spec.Wires.Serialized
import UPProtocol.Spec.Wires.Slots
import UPProtocol.Spec.Wires.Window
import UPProtocol.Spec.Wires.Xcdr
import UPProtocol.Spec.Wires.XcdrInterop

/-!
# Executable wire contracts

## Main definitions
Use Serialized.receiveValueChecked or Native.assess after route setup and metadata admission.
The checked receive refuses input beyond the inner input bound before any decoder runs; a
caller decoding an already judged receipt uses Serialized.decodeChecked, and a profile route
uses Profile.Wires.Serialized.receiveValueBoundedChecked.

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
