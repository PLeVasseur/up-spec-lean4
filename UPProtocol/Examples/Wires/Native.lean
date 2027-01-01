-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Native

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Native`

Relocated from `UPProtocol.Thm.Wires.Native` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace Native
open E2E

/-- The Stage-5 effective ceiling is exactly 8192 bytes. -/
theorem NativeProfile.v1_ceiling : NativeProfile.v1.ceiling = 8192 := by decide

private def geometry (n align : Nat) (spans : List Span) : Agreement :=
  let second := if n = 8 then Layout.field "word" 4 4 4 (.scalar .u32 1 4)
    else Layout.field "word" 8 8 8 (.scalar .u64 1 8)
  let layout := Layout.pair (.field "flag" 0 1 1 (.scalar .u8 1 1)) second
  let i := Identity.mk "Padded" n align layout "le64" true
  ⟨"RPC",i,i,0xf0e2,some ⟨i,0xf0e2,spans,"e2e-native-v1"⟩,1,⟨some 0xf0e2,[]⟩,
    .direct ⟨some 2,2,true,2⟩,none,none⟩

/-- Both layouts pass setup. Prose has 56 physical and 45 CRC bytes, vectors 128 and 49. -/
theorem profile_geometries :
    let prose := geometry 8 4 [⟨0,1⟩,⟨4,4⟩]
    let pair := geometry 64 64 [⟨0,1⟩,⟨8,8⟩]
    setup prose 48 = none ∧ setup pair 48 = none ∧
    extent prose 48 = 56 ∧ 40 + (meaningful prose 48 (List.replicate 56 0)).length = 45 ∧
    extent pair 48 = 128 ∧ 40 + (meaningful pair 48 (List.replicate 128 0)).length = 49 := by
  refine ⟨?_,?_,by decide⟩
  all_goals
    simp (disch := decide) [setup,setupFor,geometry,extent,offset,flatten,guard,completeFor,
      NativeProfile.v1,width,
      readable, List.mergeSort_of_pairwise, ite_eq_left, supportedHeader, eligiblePath,
      Trust.eligible] <;> decide

/-- Both replies pass integrity when only a byte in the alignment gap changes. -/
theorem excluded_gap_control :
    let a := geometry 64 64 [⟨0,1⟩,⟨8,8⟩]
    let bs := writeBE 28 0xd3bf92a1000000800001020304050102030405060708090a7bf89893 ++
      writeBE 20 0x030000000000000000000000aa31bec9a2aedfe4 ++ List.replicate 16 0 ++
      [0x11] ++ List.replicate 7 0 ++ writeBE 8 0x0807060504030201 ++ List.replicate 48 0
    let changed := bs.set 51 1
    setup a 48 = none ∧ bs ≠ changed ∧
      bs.take 40 ++ meaningful a 48 bs = changed.take 40 ++ meaningful a 48 changed ∧
      integrity .response bs (meaningful a 48 bs) true = true ∧
      integrity .response changed (meaningful a 48 changed) true = true := by
  exact ⟨profile_geometries.2.1, by decide +kernel⟩

/-- A sparse two-field Value of `size` bytes at `align`, released under profile name `name`. -/
private def sparseFrame (size align : Nat) (name : String) : Agreement :=
  let layout := Layout.pair (.field "flag" 0 1 1 (.scalar .u8 1 1))
    (.field "samples" 8 8 1 (.scalar .u8 8 8))
  let i := Identity.mk "Frame" size align layout "le64" true
  ⟨"Camera",i,i,0xf0e2,some ⟨i,0xf0e2,[⟨0,1⟩,⟨8,8⟩],name⟩,1,⟨some 0xf0e2,[]⟩,
    .direct ⟨some 2,2,true,2⟩,none,none⟩

/-- Illustrative 64 KiB automotive camera/lidar profile (not a Stage-5 profile). -/
private def camera64k : NativeProfile := ⟨"e2e-native-camera-64k", 65536⟩

/-- Illustrative caller profile whose cap (2^40) exceeds the 32-bit wire field. -/
private def huge40 : NativeProfile := ⟨"e2e-native-huge", 2^40⟩

/-- Custom-profile witness. A 65536-byte protected extent is accepted under a 64 KiB profile and
refused by Stage-5 `setup`. The release must name the selected profile: a `v1` release is refused
under the 64 KiB profile. On a `2^40` profile the clamp still accepts `E = wireU32Max` and refuses
`E = wireU32Max + 1`. -/
theorem setupFor_custom_profile_witness :
    extent (sparseFrame 65472 64 camera64k.name) 48 = 65536 ∧
    setupFor camera64k (sparseFrame 65472 64 camera64k.name) 48 = none ∧
    setup (sparseFrame 65472 64 camera64k.name) 48 = some ⟨"Camera", "Frame", .extent⟩ ∧
    setup (sparseFrame 65472 64 "e2e-native-v1") 48 = some ⟨"Camera", "Frame", .extent⟩ ∧
    setupFor camera64k (sparseFrame 65472 64 "e2e-native-v1") 48 =
      some ⟨"Camera", "Frame", .spans⟩ ∧
    extent (sparseFrame (wireU32Max - 48) 1 huge40.name) 48 = wireU32Max ∧
    setupFor huge40 (sparseFrame (wireU32Max - 48) 1 huge40.name) 48 = none ∧
    extent (sparseFrame (wireU32Max - 47) 1 huge40.name) 48 = wireU32Max + 1 ∧
    setupFor huge40 (sparseFrame (wireU32Max - 47) 1 huge40.name) 48 =
      some ⟨"Camera", "Frame", .extent⟩ := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, by decide, ?_, by decide, ?_⟩
  · simp (disch := decide) [setupFor, sparseFrame, camera64k, extent, offset, flatten, guard,
      completeFor, width, readable, List.mergeSort_of_pairwise, ite_eq_left, supportedHeader,
      eligiblePath, Trust.eligible, NativeProfile.ceiling, wireU32Max] <;> decide
  · exact setupFor_extent_refused _ _ 48 (by decide) rfl (by decide) (by decide) rfl (by decide)
  · exact setupFor_extent_refused _ _ 48 (by decide) rfl (by decide) (by decide) rfl (by decide)
  · simp (disch := decide) [setupFor, sparseFrame, camera64k, extent, offset, flatten, guard,
      completeFor, width, readable, List.mergeSort_of_pairwise, ite_eq_left, supportedHeader,
      eligiblePath, Trust.eligible, NativeProfile.ceiling, wireU32Max] <;> decide
  · simp (disch := decide) [setupFor, sparseFrame, huge40, extent, offset, flatten, guard,
      completeFor, width, readable, List.mergeSort_of_pairwise, ite_eq_left, supportedHeader,
      eligiblePath, Trust.eligible, NativeProfile.ceiling, wireU32Max] <;> decide
  · exact setupFor_extent_refused _ _ 48 (by decide) rfl (by decide) (by decide) rfl (by decide)

/-- A frame of the given length at the given base on the given agreement, with its writer. -/
private def at65 (a : Agreement) (base n : Nat) : Frame :=
  ⟨⟨List.replicate n 0, ⟨"s",1,1,1,1⟩, some 0, a.encoding, true⟩, base, n,
    some ⟨a.expected, a.peerGeneration, none⟩, 1, n, true, .owned⟩

/-- The prose geometry (`A = 4`, `E = 56`) on a direct and on a copy route. -/
private def boundary (p : Path) : Agreement := {geometry 8 4 [⟨0,1⟩,⟨4,4⟩] with path := p}

-- Direct header-only response at base 65: admitted to E2E verification.
#guard match preflight (.reply ⟨⟨1,1,1⟩, ⟨⟨.response,1,none,.explicitNone⟩, [], .unconfigured⟩,
    1, ⟨1,1⟩, 100, true, false, none, none⟩ ⟨1,1,1⟩)
    (boundary (.direct ⟨some 2,2,true,2⟩)) (at65 (boundary (.direct ⟨some 2,2,true,2⟩)) 65 48) with
  | .ok .headerOnly => true
  | _ => false

-- Copy-route header-only response into aligned copy storage 1024: admitted.
#guard match preflight (.reply ⟨⟨1,1,1⟩, ⟨⟨.response,1,none,.explicitNone⟩, [], .unconfigured⟩,
    1, ⟨1,1⟩, 100, true, false, none, none⟩ ⟨1,1,1⟩)
    (boundary (.copy 1024 128 true true)) (at65 (boundary (.copy 1024 128 true true)) 65 48) with
  | .ok .headerOnly => true
  | _ => false

-- Direct Value response at base 65: refused as a native-shape alignment failure.
#guard match preflight (.reply ⟨⟨1,1,1⟩, ⟨⟨.response,1,none,.explicitNone⟩, [], .unconfigured⟩,
    1, ⟨1,1⟩, 100, true, false, none, none⟩ ⟨1,1,1⟩)
    (boundary (.direct ⟨some 2,2,true,2⟩)) (at65 (boundary (.direct ⟨some 2,2,true,2⟩)) 65 56) with
  | .error .storage => true
  | _ => false

private def errOf {α : Type} : Except SendError α → Option SendError
  | .error e => some e
  | .ok _ => none

/-- The prose reply geometry (`A = 4`, `E = 56`), which passes protected setup. -/
private def prose : Agreement := geometry 8 4 [⟨0,1⟩,⟨4,4⟩]

private def value8 : Bytes := List.replicate 8 0

-- The named tuple check precedes body dispatch in the native producer.
#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 4, .ok, 0⟩ (some value8)) ==
  some (.fieldOutOfRange .result)

#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 1, .ok, 0⟩ none) == some (.fieldOutOfRange .status)

#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 2, .aborted, 0⟩ none) ==
  some (.fieldOutOfRange .refusalKind)

#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 1, .invalidArgument, 0⟩ (some value8)) ==
  some .response

#guard errOf (emitReply prose ⟨1, 1, ⟨0, 1⟩, 0, .ok, 0⟩ none) == some .response

#guard (emitReply prose ⟨1, 1, ⟨0, 1⟩, 0, .ok, 0⟩ (some value8)).isOk

-- The shared registry check refuses protected native setup when the native
-- identifier is reused as a serialized inner identifier; an unrelated registry is accepted.
#guard setup {prose with deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf0e2, 3, 2, none, none⟩)]⟩}
  48 == some ⟨"RPC", "Padded", .identifier⟩

#guard setup {prose with deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf001, 3, 2, none, none⟩)]⟩}
  48 == none

-- A definite 56-byte Value with no writer evidence on a copy route is refused by
-- the pre-copy admission itself; a header-only response with no writer is not.
private def noWriter (a : Agreement) (n : Nat) : Frame := {at65 a 4096 n with writer := none}

private def copyProse : Agreement := boundary (.copy 1024 128 true true)

private def replyMode : Mode := .reply ⟨⟨1,1,1⟩, ⟨⟨.response,1,none,.explicitNone⟩, [],
  .unconfigured⟩, 1, ⟨1,1⟩, 100, true, false, none, none⟩ ⟨1,1,1⟩

#guard match precopy replyMode copyProse (noWriter copyProse 56) with
  | .error .writer => true
  | _ => false

#guard match precopy replyMode copyProse (noWriter copyProse 48) with
  | .ok .header => true
  | _ => false

-- Setup checks use the largest Value on the route, even if a short reply would fit.
private def limitCase (n : Nat) : Agreement :=
  let i : Identity := ⟨"Extent", n, 8, .field "tag" 0 1 1 (.scalar .u8 1 1),
    "abi", true⟩
  { prose with
    expected := i, built := i
    release := some ⟨i,prose.encoding,[⟨0,1⟩],"e2e-native-v1"⟩ }

#guard [32, 48].all fun h =>
  let a := limitCase (8192 - h)
  extent a h == 8192 && (setup a h).isNone

#guard [8193, 8200, 2^64 + 48].all fun n =>
  let a := limitCase (n - 48)
  extent a 48 == n && setup a 48 == some ⟨"RPC", "Extent", .extent⟩

#guard [Path.direct ⟨some 1,2,false,2⟩, .direct ⟨none,2,false,2⟩, .direct ⟨some 3,2,true,1⟩,
    .copy 1024 56 false true, .copy 1024 56 true false, .copy 1024 48 true true,
    .copy 0 56 true true, .copy 1025 56 true true].all fun p =>
  setup (boundary p) 48 == some ⟨"RPC", "Padded", .path⟩

#guard setup {copyProse with copyService := some (2,1)} 48 == some ⟨"RPC", "Padded", .path⟩

#guard setup {copyProse with copyService := some (2,2)} 48 == none

#guard setup (boundary (.copy 1024 56 true true)) 48 == none

#guard (acquireRecords 32 ⟨0,8⟩ ⟨8,24⟩ true true).isSome

#guard (acquireRecords 31 ⟨0,8⟩ ⟨8,24⟩ true true).isNone

#guard (acquireRecords 7 ⟨0,8⟩ ⟨0,0⟩ true true).isNone

#guard (acquireRecords 32 ⟨0,8⟩ ⟨8,24⟩ true false).isNone

private def padded : Identity :=
  ⟨"Nested", 8, 4, .field "outer" 0 8 4
    (.pair (.field "flag" 0 1 1 (.scalar .u8 1 1))
      (.field "value" 4 4 4 (.scalar .u32 1 4))), "v1", true⟩

#guard emitNative padded (some [1,170,170,170,2,3,4,5]) == [1,0,0,0,2,3,4,5]

#guard emitNative padded (some [1,85,85,85,2,3,4,5]) == [1,0,0,0,2,3,4,5]

#guard emitNative padded (some [1]) == List.replicate 8 0

#guard !({ padded with alignment := 6 } : Identity).structured

#guard !({ padded with layout := .empty } : Identity).structured

#guard !({ padded with layout := .field "inner" 2 4 2 (.scalar .u32 1 4) } : Identity).structured

#guard let a := Layout.field "a" 0 4 4 (.scalar .u32 1 4)
       (footprint 8 4 (.pair a a)).isNone

-- Padding zeroing control for `emitReply`: differing caller padding bytes emit identical wire bytes.
#guard
  let agr : Agreement :=
    { route := "pad-reply", encoding := 0xf001, expected := padded, built := padded,
      path := .direct ⟨some 2, 1, false, 1⟩,
      peerGeneration := 1,
      deployment := ⟨some 0xf001, []⟩,
      release := some ⟨padded, 0xf001, [⟨0, 1⟩, ⟨4, 4⟩], NativeProfile.v1.name⟩,
      copyService := none }
  let r : Reply := ⟨0x12345678, 1, ⟨2, 3⟩, 0, .ok, 0⟩
  match emitReply agr r (some [1, 0xAA, 0xBB, 0xCC, 2, 3, 4, 5]),
        emitReply agr r (some [1, 0x00, 0x00, 0x00, 2, 3, 4, 5]) with
  | .ok a, .ok b => a == b
  | _, _ => false

end Native

end Wires

end UPProtocol
