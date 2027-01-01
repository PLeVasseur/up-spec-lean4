-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Transport.Message

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Transport.Message`

Relocated from `UPProtocol.Thm.Transport.Message` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Transport

/-- Exact constructor table pinning all eight `UPriority` tags (`0..7`). -/
theorem priorityOfRaw?_table :
    priorityOfRaw? 0 = some .unspecified ∧
    priorityOfRaw? 1 = some .cs0 ∧
    priorityOfRaw? 2 = some .cs1 ∧
    priorityOfRaw? 3 = some .cs2 ∧
    priorityOfRaw? 4 = some .cs3 ∧
    priorityOfRaw? 5 = some .cs4 ∧
    priorityOfRaw? 6 = some .cs5 ∧
    priorityOfRaw? 7 = some .cs6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Transport

end UPProtocol
