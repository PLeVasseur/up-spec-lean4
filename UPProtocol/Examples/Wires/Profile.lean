-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Profile

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Profile`

Relocated from `UPProtocol.Thm.Wires.Profile` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace E2E

-- Boundary tests for every header echo and response component
-- (`req~wire-e2e-common-refusal-by-name~1`).
private def sendErrOf {α : Type} : Except SendError α → Option SendError
  | .error e => some e
  | .ok _ => none

private def maxReply : Reply :=
  ⟨2^32 - 1, 2^32 - 1, ⟨2^48 - 1, 2^80 - 1⟩, 0, .ok, 0⟩

#guard (replyHeader maxReply (2^32 - 1)).isOk

#guard sendErrOf (replyHeader maxReply (2^32)) == some .extent

#guard sendErrOf (replyHeader { maxReply with server := 2^32 } 48) ==
  some (.fieldOutOfRange .serverDataID)

#guard sendErrOf (replyHeader { maxReply with client := 2^32 } 48) ==
  some (.fieldOutOfRange .clientSourceID)

#guard sendErrOf (replyHeader { maxReply with sent := ⟨2^48, 0⟩ } 48) ==
  some (.fieldOutOfRange .counter)

#guard sendErrOf (replyHeader { maxReply with sent := ⟨0, 2^80⟩ } 48) ==
  some (.fieldOutOfRange .incarnation)

#guard sendErrOf (replyHeader { maxReply with result := 256 } 48) ==
  some (.fieldOutOfRange .result)

#guard sendErrOf (replyHeader { maxReply with result := 1, status := .ok, refusal := 0 } 48) ==
  some (.fieldOutOfRange .status)

#guard sendErrOf (replyHeader { maxReply with result := 2, status := .aborted, refusal := 0 } 48) ==
  some (.fieldOutOfRange .refusalKind)

#guard sendErrOf (replyHeader { maxReply with result := 3, status := .aborted, refusal := 8 } 48) ==
  some (.fieldOutOfRange .refusalKind)

#guard (replyHeader { maxReply with result := 1, status := .unauthenticated, refusal := 0 } 48).isOk

#guard (replyHeader { maxReply with result := 3, status := .aborted, refusal := 7 } 48).isOk

#guard sendErrOf (checkResponseFields 1 17 0) == some (.fieldOutOfRange .status)

#guard sendErrOf (checkResponseFields 1 0x8001 0) == some (.fieldOutOfRange .status)

#guard sendErrOf (checkResponseFields 2 10 0) == some (.fieldOutOfRange .refusalKind)

#guard sendErrOf (checkResponseFields 3 10 8) == some (.fieldOutOfRange .refusalKind)

end E2E

end Wires

end UPProtocol
