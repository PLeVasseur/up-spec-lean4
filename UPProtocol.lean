import UPProtocol.Thm.Safety.Custody
import UPProtocol.Thm.Safety.Deadlines
import UPProtocol.Thm.Safety.Publication
import UPProtocol.Thm.Basics.Envelope
import UPProtocol.Spec.Prelude
import UPProtocol.Thm.Prelude
import UPProtocol.Spec.Basics
import UPProtocol.Thm.Basics
import UPProtocol.Examples.Basics
import UPProtocol.Spec.Transport
import UPProtocol.Thm.Transport
import UPProtocol.Examples.Transport
import UPProtocol.Spec.Wires
import UPProtocol.Thm.Wires
import UPProtocol.Examples.Wires
import UPProtocol.Spec.Execution
import UPProtocol.Thm.Execution
import UPProtocol.Examples.Execution
import UPProtocol.Spec.Profile
import UPProtocol.Thm.Profile
import UPProtocol.Examples.Profile
import UPProtocol.Spec.Safety
import UPProtocol.Thm.Safety
import UPProtocol.Examples.Safety
import UPProtocol.Spec.Platform.Arch
import UPProtocol.Spec.Platform.Clock
import UPProtocol.Spec.Platform.Entropy
import UPProtocol.Spec.Platform.Memory
import UPProtocol.Spec.Platform.Ordering
import UPProtocol.Spec.Platform.Dma
import UPProtocol.Spec.Platform.Faults
import UPProtocol.Spec.Platform.Contract
import UPProtocol.Thm.Platform.Arch
import UPProtocol.Thm.Platform.Clock
import UPProtocol.Thm.Platform.Entropy
import UPProtocol.Thm.Platform.Memory
import UPProtocol.Thm.Platform.Ordering
import UPProtocol.Thm.Platform.Dma
import UPProtocol.Thm.Platform.Faults
import UPProtocol.Thm.Platform.Contract
import UPProtocol.Spec.Safety.RpcClock
import UPProtocol.Thm.Safety.RpcClock
import UPProtocol.Examples.Platform.Contract

/-!
# Eclipse uProtocol — Lean 4 Formal Specification & Verification Suite

The two Preludes and the Spec, Thm and Examples umbrellas for each domain bring the entire
project into scope. Stock `lake --no-cache --wfail build`, `up-lean-check spec-audit`,
`nanoda_bin`, and `lake check --from-export --paranoid` audit the compiled import graph,
layering, wire neutrality, computability, and kernel axioms.
The executable model, proofs and walkthroughs target the sealed Eclipse uProtocol specification
(`tree_oid: 44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`).
-/
