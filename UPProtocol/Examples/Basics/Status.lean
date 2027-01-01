-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Status

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Status`

Relocated from `UPProtocol.Thm.Basics.Status` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

/-- Unrecognized signed numbers, including negative ones, are never a canonical code
(`req~ustatus-data-model-impl~4`). -/
theorem ucode?_unrecognized :
    (UStatus.mk 17 none []).ucode? = none ∧ (UStatus.mk (-1) none []).ucode? = none := by
  decide

end Basics

end UPProtocol
