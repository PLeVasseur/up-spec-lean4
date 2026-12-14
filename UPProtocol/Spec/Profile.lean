import UPProtocol.Spec.Profile.Execution.Rpc
import UPProtocol.Spec.Profile.Transport.Iceoryx2
import UPProtocol.Spec.Profile.Transport.LoLa
import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Profile.Transport.Owned
import UPProtocol.Spec.Profile.Transport.ReturnBank
import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Profile.Transport.ZeroCopy
import UPProtocol.Spec.Profile.Wires.Identity
import UPProtocol.Spec.Profile.Wires.Native
import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Spec.Profile.Wires.Sender
import UPProtocol.Spec.Profile.Wires.Serialized

/-!
# Rust / ASIL-B Profile Layer above Neutral Transport, Wires and Execution

Vertical layering architecture (`L1`): every profile-specific refinement, Rust-safety
binding rule, role-bound sender, frame-and-timeout arbitration, native protection
composition, and protected RPC admission lives here — cleanly above the neutral
`Basics`, `Transport`, `Wires`, and `Execution` cores, and strictly below `Safety`.

## Main modules

* `UPProtocol.Spec.Profile.Transport.*` (`Metadata`, `Routes`, `Owned`, `ZeroCopy`,
  `LoLa`, `Iceoryx2`, `ReturnBank`)
* `UPProtocol.Spec.Profile.Wires.*` (`Identity`, `Sender`, `Rpc`, `Serialized`, `Native`)
* `UPProtocol.Spec.Profile.Execution.Rpc`
-/
