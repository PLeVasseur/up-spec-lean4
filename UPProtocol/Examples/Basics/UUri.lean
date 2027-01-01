-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.UUri

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.UUri`

Relocated from `UPProtocol.Thm.Basics.UUri` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

namespace UUri

/-- The option guidance rejects the wildcard service, method zero, the wildcard topic
and a reserved service, and accepts each partition's assignable edges. -/
theorem option_edges :
    described 65535 0 65535 = false ∧ described 65535 1 32768 = false ∧
    described 1 0 32768 = false ∧ described 1 1 65535 = false ∧
    described 4096 1 32768 = false ∧ described 0x7FFF 1 32768 = false ∧
    described 0 1 32768 ∧ described 0xFFF 0x7FFF 0xFFFE ∧ described 0x8000 1 32768 ∧
    described 0xFFFE 1 32768 ∧ hasCategory "MyService" = false := by decide

/-- Both successor versions fit uint32 but neither names a concrete major. -/
theorem version_exhaustion :
    256 < 2^32 ∧ version? 255 = none ∧ version? 256 = none ∧
    fromFields? "" 1 1 255 1 = some ⟨"", 1, 1, anyVersion, 1⟩ ∧
    fromFields? "" 1 1 256 1 = none := by decide

-- Concrete Stage 5 checks for `dsn~versioning-major-incompatible~2`
-- (basics/versioning.adoc:54–66,202–210).
#guard breakingSuccessor 1 = .bump 2

#guard breakingSuccessor 253 = .bump 254

#guard breakingSuccessor 254 = .newIdentity

#guard !releasedMajor 0 && releasedMajor 1 && releasedMajor 254 && !releasedMajor 255

#guard (version? 254).isSome && (version? 255).isNone

end UUri

end Basics

end UPProtocol
