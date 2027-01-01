-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Publication

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.Publication`

Relocated from `UPProtocol.Thm.Safety.Publication` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Platform

#guard (beginPublish false ⟨0, 2⟩).1 == .failedPrecondition

#guard (beginPublish true ⟨0, 0xffffffff⟩).1 == .aborted

#guard (beginPublish true ⟨0xffffffff, 0xfffffffc⟩).1 == .resourceExhausted

#guard (beginPublish true ⟨1, 0xfffffffe⟩).1 == .invalidArgument

#guard (beginPublish true ⟨1, 0xfffffffc⟩).2 == some (⟨1, 0xfffffffd⟩, ⟨2, 2⟩)

#guard capture ⟨1, 2⟩ ⟨2, 2⟩ [] 99 0 0 true == (.aborted, [])

#guard capture ⟨1, 2⟩ ⟨1, 2⟩ [] 99 0 0 true == (.dataLoss, [])

#guard capture ⟨1, 2⟩ ⟨1, 2⟩ [⟨⟨1, 2⟩, ⟨1, 2⟩, [1]⟩] 1 1 0 true == (.outOfRange, [])

#guard let a : Stamp := ⟨1, 2⟩
       capture a a [⟨a, a, [1]⟩, ⟨a, a, [2]⟩] 2 2 3 true == (.ok, [1, 2, 0])

end Platform

end UPProtocol
