-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.PendingCleanup

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.PendingCleanup`

Relocated from `UPProtocol.Thm.Safety.PendingCleanup` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

-- Sub-run 4b needs a peer-failure ending that would release heap storage.
#guard releaseServiceTrigger true true .nonDropTransition (.peerFailureSharedHeapNone .peerDeath) ==
  some (.mandatoryReleaseService .nonDropTransition true)

#guard (releaseServiceTrigger true false .nonDropTransition
  (.peerFailureSharedHeapNone .peerRestart)).isNone

-- Sub-run 4a: native-related work, by lease drop or non-drop transition.
#guard releaseServiceTrigger true false .leaseDrop .nativeCaused ==
  some (.mandatoryReleaseService .leaseDrop false)

#guard (releaseServiceTrigger false true .leaseDrop .nativeWork).isNone

#guard (releaseServiceTrigger true true .leaseDrop .eligible).isNone

#guard asyncLayerRefuses [.waitingDependency] false && !asyncLayerRefuses [.waitingDependency] true

#guard !asyncLayerRefuses [] false

-- An approved unbounded wait of one executing cleanup item keeps its charge and waits; an
-- unnamed one is a contract failure.
#guard unboundedWaitPermitted .cleanupItem true && !unboundedWaitPermitted .workerLoop true

#guard (stepCell { partition := 0, route := 1, instanceId := 0, approved := [(.element, 0, 7)] } 0
  { stage := .executing, issued := 1 }
    (.confirm ⟨⟨0, 1, 0, [(.element, 0, 7)]⟩, 0, .element, 1⟩
    (.waits ⟨.element, 0, 7, false⟩))).2 == .waiting

#guard (stepCell { partition := 0, route := 1, instanceId := 0 } 0
  { stage := .executing, issued := 1 } (.confirm ⟨⟨0, 1, 0, []⟩, 0, .element, 1⟩
    (.waits ⟨.element, 0, 7, false⟩))).2 == .failed

end Safety

end UPProtocol
