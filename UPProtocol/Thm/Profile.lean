import UPProtocol.Thm.Profile.Execution.Protobuf
import UPProtocol.Thm.Profile.Execution.Rpc
import UPProtocol.Thm.Profile.Transport.Iceoryx2
import UPProtocol.Thm.Profile.Transport.LoLa
import UPProtocol.Thm.Profile.Transport.Metadata
import UPProtocol.Thm.Profile.Transport.Owned
import UPProtocol.Thm.Profile.Transport.ReturnBank
import UPProtocol.Thm.Profile.Transport.Routes
import UPProtocol.Thm.Profile.Transport.ZeroCopy
import UPProtocol.Thm.Profile.Wires.Identity
import UPProtocol.Thm.Profile.Wires.Native
import UPProtocol.Thm.Profile.Wires.Rpc
import UPProtocol.Thm.Profile.Wires.Sender
import UPProtocol.Thm.Profile.Wires.Serialized

/-!
# Profile Layer theorems (Transport, Wires, Execution)

Aggregates all kernel-checked proofs for the `L1` Profile Layer above the neutral cores.
-/
