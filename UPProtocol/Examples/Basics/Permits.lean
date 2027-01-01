-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Permits

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Permits`

Relocated from `UPProtocol.Thm.Basics.Permits` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

namespace Heap

/-- Without an independent answer every dependent point of an unknown wait stays unknown. -/
theorem silent_dependents :
    Wait.silent.deadline = .unknown ∧ Wait.silent.dependency = .unknown := ⟨rfl, rfl⟩

/-- The example's two numeric bounds are derived from parameters, independent of measurement. -/
theorem peer_bounds :
    peers.active * peers.unitBytes = 1024 ∧ peers.limit * peers.unitBytes = 1280 ∧
    peers.reconnects = some 2 := by decide

/-- An established non-waiting operation has `.notApplicable` dependency evidence. -/
theorem wait_dependency_immediate : Wait.dependency .immediate = .notApplicable := rfl

/-- An unsupported operation has `.notApplicable` dependency evidence. -/
theorem wait_dependency_unsupported : Wait.dependency .unsupported = .notApplicable := rfl

end Heap

end Basics

end UPProtocol
