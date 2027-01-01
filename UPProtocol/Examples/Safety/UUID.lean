-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.UUID

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.UUID`

Relocated from `UPProtocol.Thm.Safety.UUID` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

private def demo : SafetyIdIssuer := seedIssuer 7 ⟨0x2A5F00D0000000000F1, by omega⟩ ⟨100, by omega⟩

private def carried (outs : List IdOutcome) : List (Nat × Nat) :=
  outs.filterMap fun
    | .issued _ input => some (input.time.val, input.sequence.val)
    | .refused _ => none

-- Entry at 100, then unreadable, 101, backward 99, unreadable: carried times 100, 101, 99, 99
-- with four different sequence values, four distinct UUIDv7 IDs, last good time 99.
#guard
  let out := runIssuer demo [none, some 101, some 99, none]
  carried out.2 == [(100, 0), (101, 1), (99, 2), (99, 3)] &&
    out.1.lastGoodTime.val == 99 && out.1.seq64.val == 4 && !out.1.exhausted &&
    out.2.all (fun o => match o with
      | .issued id _ => id.isV7
      | .refused _ => false) &&
    (out.2.map fun o => match o with
      | .issued id _ => id.key
      | .refused _ => 0).eraseDups.length == 4

-- An out-of-range reading is not truncated: it carries the last good time.
#guard carried (runIssuer demo [some (2 ^ 48 + 5), some (2 ^ 48 - 1)]).2 ==
  [(100, 0), (2 ^ 48 - 1, 1)]

-- Period boundary: the last sequence value is admitted, then the same time, a fresh time and a
-- retry are all refused with no rollover, and each refusal is counted.
#guard
  let edge : SafetyIdIssuer := { demo with seq64 := ⟨2 ^ 64 - 1, by omega⟩ }
  let out := runIssuer edge [some 500, some 500, some 501, none]
  carried out.2 == [(500, 2 ^ 64 - 1)] &&
    out.2.drop 1 == [.refused .periodExhausted, .refused .periodExhausted,
      .refused .periodExhausted] &&
    out.1.exhausted && out.1.seq64.val == 2 ^ 64 - 1 && out.1.refusals.val == 3 &&
    out.1.lastGoodTime.val == 500

-- The refusal counter saturates at the unsigned 64-bit ceiling and never wraps.
#guard
  let full : SafetyIdIssuer :=
    { demo with exhausted := true, refusals := ⟨2 ^ 64 - 1, by omega⟩ }
  (runIssuer full [none, some 9]).1.refusals.val == 2 ^ 64 - 1

end Safety

end UPProtocol
