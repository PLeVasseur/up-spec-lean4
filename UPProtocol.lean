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

/-!
# Eclipse uProtocol — Lean 4 Formal Specification & Verification Suite

The two Preludes and the Spec, Thm and Examples umbrellas for each domain bring the entire
project into scope. `scripts/verify.sh` checks that this import closure covers every source
module and compares each direct edge with Lean's module headers. The executable model,
proofs and walkthroughs target the sealed Eclipse uProtocol specification
(`tree_oid: 44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`).
-/
