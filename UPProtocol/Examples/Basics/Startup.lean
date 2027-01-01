-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Startup

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Startup`

Relocated from `UPProtocol.Thm.Basics.Startup` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

namespace Startup

section OriginRegressions

private def calmEnd : Heap.Ending := ⟨some false, some false⟩

private def calmPol : Heap.Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    calmEnd, calmEnd, calmEnd, some [1]⟩

private def regIntake : Intake := ⟨32, 4096, 16, true, false, true⟩

private def src998 : BackingSource := ⟨998, .declaredProvider 998, calmPol, calmPol⟩

private def src999 : BackingSource := ⟨999, .declaredProvider 999, calmPol, calmPol⟩

private def heapPol : OriginPolicy :=
  { staticOnly := false, heapSources := [], declaredProviders := [998, 999] }

private def regFrom (orig : Origin) : Region := ⟨1, 4096, 2048, 0, regIntake, orig⟩

-- Two traces requesting identical backing from providers 998 and 999 retain distinct
-- provenance in `recorded`; static-only rejects both; undeclared provider 777 is refused; a
-- returned region claiming an undeclared heap origin is never linked.
#guard
  let m998 := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ heapPol [src998, src999])
    [.beginOp 1, .request 1 10 998, .returned 10 998 (.region (regFrom (.declaredProvider 998))),
     .finish 10 false]).1
  let m999 := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ heapPol [src998, src999])
    [.beginOp 1, .request 1 10 999, .returned 10 999 (.region (regFrom (.declaredProvider 999))),
     .finish 10 false]).1
  let mStatic := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ { staticOnly := true } [src998])
    [.beginOp 1, .request 1 10 998]).1
  let mUndecl := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ heapPol [src998])
    [.beginOp 1, .request 1 10 777]).1
  let mSpoof := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ heapPol [src998])
    [.beginOp 1, .request 1 10 998, .returned 10 998 (.region (regFrom .undeclaredHeap)),
     .finish 10 false]).1
  recorded m998 != recorded m999 &&
    m998.history == [⟨10, 1, 998, .declaredProvider 998, some src998,
      some (regFrom (.declaredProvider 998)), .linked 1⟩] &&
    m999.history == [⟨10, 1, 999, .declaredProvider 999, some src999,
      some (regFrom (.declaredProvider 999)), .linked 1⟩] &&
    mStatic.pending.isEmpty && mUndecl.pending.isEmpty &&
    mSpoof.linked.regions.isEmpty && mSpoof.stage 1 == some .unlinked

private def demandOne : Load := { Load.zero with queued := 1 }

private def setupTrace : List Event :=
  [.beginOp 1, .request 1 10 998, .returned 10 998 (.region (regFrom (.declaredProvider 998))),
   .finish 10 false, .place ⟨1, 1, 4096, 256, 16, .queuedFrame⟩, .initialize 1,
   .beginOp 2, .place ⟨2, 1, 4352, 72, 16, .tableHeader⟩, .startSeal, .complete, .initialize 2]

/-- A configured initializer attains both reachability premises with a nonzero charge. -/
theorem configured_reachable :
    let m := (run (Memory.initial demandOne heapPol [src998]) setupTrace).1
    reachable m 1 ∧ reachable m 2 ∧ reservedBytes m.linked = 328 ∧ sufficient m demandOne := by
  decide

/-- Instantiate all three initializer theorems with two reachable placements after sealing. -/
theorem configured_intake_and_separation :
    let m := (run (Memory.initial demandOne heapPol [src998]) setupTrace).1
    (∃ o ∈ m.linked.objects, ∃ p ∈ m.linked.objects, o.id = 1 ∧ p.id = 2 ∧ separate o p) ∧
    (∃ o ∈ m.linked.objects, o.id = 1 ∧ ∃ r ∈ m.linked.regions, admitted r ∧ fits o r) ∧
    0 < reservedBytes m.linked ∧ reservedBytes m.linked ≤ placedBudget demandOne := by
  have h := configured_reachable
  exact ⟨initial_reachable_separate _ _ _ _ 1 2 (by decide) h.1 h.2.1,
    initial_reachable_intake _ _ _ _ 1 h.1, by rw [h.2.2.1]; decide,
    initial_budget demandOne heapPol [src998] setupTrace⟩

#guard let m := (run (Memory.initial demandOne) setupTrace).1
       !reachable m 1 && !reachable m 2 && reservedBytes m.linked == 0

-- A forbidden alias or ambiguous key cannot even create a pending intake.
#guard let start := fun sources => (run (Memory.initial demandOne heapPol sources)
         [.beginOp 1, .request 1 10 999]).1
       (start [{src998 with id := 999}]).pending.isEmpty &&
         (start [src999, {src999 with acquisition :=
           {calmPol with exhaustion := none}}]).pending.isEmpty

end OriginRegressions

/-- The default layout is a 64-bit target. -/
theorem layout_default : ({} : TargetLayout).ptrBits = 64 ∧
    ({} : TargetLayout).addressLimit = 2 ^ 64 ∧ ({} : TargetLayout).objectMax = 2 ^ 63 - 1 :=
  ⟨rfl, rfl, rfl⟩

private def grant32 : Intake := ⟨16, 4096, 16, true, false, true⟩

private def layout32 : TargetLayout := { ptrBits := 32 }

/-- 32 bytes at `0xfffffff0`: the exclusive end `0x100000010` is beyond a 32-bit target. -/
private def beyond32 : Region := ⟨1, 0xfffffff0, 32, 0, grant32, .staticNonHeap⟩

/-- 16 bytes at `0xfffffff0`: the exclusive end is exactly `2 ^ 32`. -/
private def edge32 : Region := ⟨1, 0xfffffff0, 16, 0, grant32, .staticNonHeap⟩

private def tail16 : Object := ⟨7, 1, 0xfffffff0, 16, 16, .other⟩

/-- Witness. The governed 64-bit checks accept a region and a placement whose end lies
beyond a 32-bit address space. The 32-bit layout refuses both, and still accepts the control
region ending exactly at `2 ^ 32`. -/
theorem bm04_32bit_witness :
    admitted beyond32 ∧ fits tail16 beyond32 ∧
      ¬ admittedOn layout32 beyond32 ∧ ¬ fitsOn layout32 tail16 beyond32 ∧
      admittedOn layout32 edge32 ∧ fitsOn layout32 tail16 edge32 ∧
      admittedOn {} beyond32 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The 32-bit single-extent cap is `2 ^ 31 - 1` bytes: a region one byte longer is refused
although it lies wholly below `2 ^ 32`. -/
theorem bm04_32bit_extent_cap :
    layout32.objectMax = 2147483647 ∧ layout32.addressLimit = 4294967296 ∧
      ¬ admittedOn layout32 ⟨1, 4096, 2147483648, 0, ⟨16, 2147483648, 16, true, false, true⟩,
        .staticNonHeap⟩ ∧
      admittedOn layout32 ⟨1, 4096, 2147483647, 0, ⟨16, 2147483648, 16, true, false, true⟩,
        .staticNonHeap⟩ :=
  ⟨by decide, by decide, by decide, by decide⟩

-- End to end on a 32-bit memory: a placement in the out-of-range region is refused as
-- `noSpace` and never becomes reachable; the same trace on the in-range control region is ready;
-- a returned out-of-range region is retained unlinked; entry refuses prelinked out-of-range
-- backing; the default 64-bit layout keeps every one of these traces as before.
#guard
  let start := fun (layout : TargetLayout) (r : Region) =>
    ({ linked := { budget := 64, regions := [r], layout } } : Memory)
  let place := [Event.beginOp 7, .place tail16, .initialize 7]
  let bad := (run (start layout32 beyond32) place).1
  let good := (run (start layout32 edge32) place).1
  let wide := (run (start {} beyond32) place).1
  bad.stage 7 == some .noSpace && !reachable bad 7 && bad.linked.objects.isEmpty &&
    reachable good 7 && reachable wide 7 &&
    !wellBacked (start layout32 beyond32).linked && wellBacked (start layout32 edge32).linked &&
    !sufficient (start layout32 beyond32) Load.zero

#guard
  let src : BackingSource := ⟨5, .staticNonHeap, calmPol, calmPol⟩
  let intake := fun (layout : TargetLayout) (r : Region) =>
    (run (Memory.initial ⟨1, 0, 0, 0, 0, 0, 0⟩ {} [src] layout)
      [.beginOp 1, .request 1 10 5, .returned 10 5 (.region r), .finish 10 false]).1
  let bad := intake layout32 beyond32
  let good := intake layout32 edge32
  let wide := intake {} beyond32
  bad.linked.regions.isEmpty && bad.stage 1 == some .unlinked &&
    bad.retained == [(10, beyond32)] &&
    bad.history.map (·.outcome) == [.retained 1] &&
    good.linked.regions == [edge32] && good.stage 1 == some .active &&
    wide.linked.regions == [beyond32] && bad.linked.layout == layout32

#guard OriginPolicy.permits {} .staticNonHeap

#guard !OriginPolicy.permits {} .undeclaredHeap

#guard OriginPolicy.permits { staticOnly := false, heapSources := [9] } (.heapSource 9)

end Startup

end Basics

end UPProtocol
