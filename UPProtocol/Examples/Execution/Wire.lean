-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Execution.Wire

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Execution.Wire`

Relocated from `UPProtocol.Thm.Execution.Wire` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Execution

/-- Exact lower and upper boundary pairs (`-1` vs `0`, `16` vs `17`) for `RawCode.toUCode?`. -/
theorem RawCode.toUCode?_boundaries :
    RawCode.toUCode? (-1) = none ∧
    RawCode.toUCode? 0 = some .ok ∧
    RawCode.toUCode? 16 = some .unauthenticated ∧
    RawCode.toUCode? 17 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Execution

end UPProtocol
