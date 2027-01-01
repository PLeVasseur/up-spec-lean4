-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.UUID

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.UUID`

Relocated from `UPProtocol.Thm.Basics.UUID` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

/-- Independent histories with different predecessors can collide on their next sample. -/
theorem issuer_collision :
    issue? [⟨1, 0, 0⟩] 1 3 42 = some ⟨3, 0, 42⟩ ∧
    issue? [⟨2, 7, 2⟩] 1 3 42 = some ⟨3, 0, 42⟩ := by decide

end Basics

end UPProtocol
