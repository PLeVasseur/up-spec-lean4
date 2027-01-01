-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Fields

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Fields`

Relocated from `UPProtocol.Thm.Basics.Fields` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

/-- `Field.decEq` evaluates in the kernel through two levels of nesting: equal nested messages
decide `true`, a one-octet difference inside a nested `bytes` field decides `false`, and equal
field numbers of different kinds decide `false`. These are closed `rfl` proofs, so they hold
only because the mutual decision reduces structurally. -/
theorem Field.decEq_kernel_eval :
    @decide _ (Field.decEq (.message 1 [.scalar 2 3, .message 4 [.bytes 5 [6, 7]]])
        (.message 1 [.scalar 2 3, .message 4 [.bytes 5 [6, 7]]])) = true ∧
      @decide _ (Field.decEq (.message 1 [.scalar 2 3, .message 4 [.bytes 5 [6, 7]]])
        (.message 1 [.scalar 2 3, .message 4 [.bytes 5 [6, 8]]])) = false ∧
      @decide _ (Field.decEq (.fixed64 9 0) (.scalar 9 0)) = false :=
  ⟨rfl, rfl, rfl⟩

end Basics

end UPProtocol
