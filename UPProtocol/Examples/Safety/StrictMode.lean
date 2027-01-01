-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.StrictMode

/-!
# Executable ground tests for `UPProtocol.Thm.Safety.StrictMode`
-/

namespace UPProtocol.Safety.Examples.StrictMode

#guard selectMode true none == some .locked
#guard selectMode true (some .locked) == some .locked
#guard (selectMode true (some .off)).isNone
#guard (selectMode true (some .report)).isNone
#guard (selectMode true (some .enforce)).isNone

#guard selectMode false none == some .off
#guard selectMode false (some .off) == some .off
#guard selectMode false (some .report) == some .report
#guard selectMode false (some .enforce) == some .enforce
#guard (selectMode false (some .locked)).isNone

/-- Unlocked builds cannot forge `.locked` via deployment data. -/
theorem selectMode_unlocked_rejects_locked : selectMode false (some .locked) = none := rfl

#guard compatible true .locked && !compatible true .enforce &&
  !compatible true .report && !compatible true .off
#guard !compatible false .locked && compatible false .enforce &&
  compatible false .report && compatible false .off

end UPProtocol.Safety.Examples.StrictMode
