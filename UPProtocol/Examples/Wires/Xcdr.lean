-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Xcdr

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Xcdr`

Relocated from `UPProtocol.Thm.Wires.Xcdr` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace XCDR2

-- Concrete Stage 5 `#guard` checks for `req~wire-xcdr2-alignment~2`:
-- `u64` after `u8` (cursor at 9) aligns to 12 (congruent to 4 mod 8, gap 3, not 7).
private def fU8 : Field := ⟨"b", .u8, [], false, none⟩

private def fU16 : Field := ⟨"h", .u16, [], false, none⟩

private def fU32 : Field := ⟨"w", .u32, [], false, none⟩

private def fU64 : Field := ⟨"q", .u64, [], false, none⟩

private def fU16Arr2 : Field := ⟨"a", .u16, [2], false, none⟩

#guard gap 9 fU64 == 3 && 8 + bodyLength 8 [fU8, fU64] == 20

-- Array of two `u16` after `u8` aligns to 2 (starts at offset 10, gap 1, total body 6, not 8).
#guard gap 9 fU16Arr2 == 1 && bodyLength 8 [fU8, fU16Arr2] == 6

-- Incoming residues mod 2 for `u16` and mod 4 for `u32`/`u64`.
#guard [0, 1].map (fun r => (8 + r + gap (8 + r) fU16) % 2) == [0, 0]

#guard [0, 1, 2, 3].map (fun r => (8 + r + gap (8 + r) fU32) % 4) == [0, 0, 0, 0]

#guard [0, 1, 2, 3].map (fun r => (8 + r + gap (8 + r) fU64) % 4) == [0, 0, 0, 0]

-- Concrete Stage 5 `#guard` checks for `req~wire-xcdr2-fewer-fields-defaulted~3`:
-- Shorter writer `[bool]` decoded into reader `[bool, u16(default=0x3412), u8(no default)]`.
private def fBool : Field := ⟨"flag", .boolean, [], true, none⟩

private def fDefU16 : Field := ⟨"def16", .u16, [], false, some [0x12, 0x34]⟩

private def fZeroU8 : Field := ⟨"z8", .u8, [], false, none⟩

private def evolEp : Endpoint :=
  { reader := [fBool, fDefU16, fZeroU8], alternatives := [[fBool]], maxSize := 64 }

private def okShortFrame : Bytes := [0, 9, 0, 3, 1, 0, 0, 0, 1, 0, 0, 0]

private def badBoolFrame : Bytes := [0, 9, 0, 3, 1, 0, 0, 0, 2, 0, 0, 0]

#guard decode evolEp okShortFrame == some [[1], [0x12, 0x34], [0]]

#guard decode evolEp badBoolFrame == none

/-- Empty schema matches empty value list. -/
theorem wellFormed_nil_nil : wellFormed [] [] = true := rfl

/-- Scalar index has row-major ordinal `0`. -/
theorem ordinal_scalar : ordinal Index.scalar = 0 := rfl

end XCDR2

end Wires

end UPProtocol
