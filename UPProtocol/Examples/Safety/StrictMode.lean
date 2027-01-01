-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.StrictMode

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.StrictMode`

Relocated from `UPProtocol.Thm.Safety.StrictMode` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

/-- The empty string names nothing. -/
@[simp] theorem nonBlank_empty : nonBlank "" = false := rfl

-- Boundary guards: empty, spaces, tabs/line breaks and mixed whitespace name nothing; a valid
-- name, and a valid name with surrounding whitespace, name something.
#guard !nonBlank "" && !nonBlank "   " && !nonBlank "\t\n" && !nonBlank " \t \r\n "

#guard nonBlank "plat-contract-v1" && nonBlank "  plat-contract-v1\t"

#guard !(Authority.extension "").valid && !(Authority.extension "   ").valid &&
  !(Authority.extension "\t\n").valid && (Authority.extension "composer-a").valid &&
  Authority.supported.valid && !Authority.gap.valid

/-- Fully named acknowledgement for the whitespace boundary guards. -/
private def namedAck : Ack :=
  { source := .part 8 3, id := 42, revision := 2, reference := "DEC-7",
    approver := "A. Approver", date := "2026-12-21" }

#guard namedAck.complete && !Ack.complete { namedAck with reference := " " } &&
  !Ack.complete { namedAck with approver := "\t" } &&
  !Ack.complete { namedAck with date := "\n" } &&
  !Ack.complete { namedAck with reference := "", approver := "", date := "" }

end Safety

end UPProtocol
