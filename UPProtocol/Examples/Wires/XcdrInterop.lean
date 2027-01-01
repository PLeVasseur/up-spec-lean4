-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.XcdrInterop
import UPProtocol.Thm.Wires.XcdrInterop

/-!
# Executable vectors for interoperable OMG XCDR2 (`EV01`..`EV16` and `OE01`..`OE12`)

## Main definitions
* `EV01`..`EV16`: Surjective coverage of the 17 appendable evolution cases (`XE1`..`XE17`) in
  both `D_CDR2_BE` (`00 08`) and `D_CDR2_LE` (`00 09`).
* `OE01`..`OE12`: Interoperability extension vectors covering bounded open-suffix evolution,
  `@mutable` `PL_CDR2` (`00 0A`/`00 0B`) and swapped-header refusals, payload encoding
  negotiation, setup error precedence, NUL-counted UTF-8 strings, OMG IDL4 `@final` metadata
  envelopes (`UUID`, `UUri`, `UAttributes`), and 20-byte aliasing rejection.

## Main theorems
Universal proofs live in `UPProtocol.Thm.Wires.XcdrInterop`. Every check below uses plain
computable `#guard` evaluation.
-/

namespace UPProtocol.Wires.XcdrInterop.Examples

private def fI8 : XCDR2.Field := { name := "fI8", kind := .i8 }
private def fU8 : XCDR2.Field := { name := "fU8", kind := .u8 }
private def fI16 : XCDR2.Field := { name := "fI16", kind := .i16 }
private def fU16 : XCDR2.Field := { name := "fU16", kind := .u16 }
private def fI32 : XCDR2.Field := { name := "fI32", kind := .i32 }
private def fU32 : XCDR2.Field := { name := "fU32", kind := .u32 }
private def fI64 : XCDR2.Field := { name := "fI64", kind := .i64 }
private def fU64 : XCDR2.Field := { name := "fU64", kind := .u64 }
private def fF32 : XCDR2.Field := { name := "fF32", kind := .f32 }
private def fF64 : XCDR2.Field := { name := "fF64", kind := .f64 }
private def fBool : XCDR2.Field := { name := "fBool", kind := .boolean }
private def fArr : XCDR2.Field := { name := "fArr", kind := .u16, dimensions := [2] }

private def countF : XCDR2.Field := { name := "count", kind := .u32 }
private def flagF : XCDR2.Field := { name := "valid", kind := .boolean }
private def codeF : XCDR2.Field := { name := "code", kind := .u16 }

private def delimModes : List Xcdr2Mode := [.delimitedAppendableBe, .delimitedAppendableLe]
private def allModes : List Xcdr2Mode :=
  [.plainFinalBe, .plainFinalLe, .delimitedAppendableBe, .delimitedAppendableLe]

private def errOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

private def wordBytes (m : Xcdr2Mode) (w n : Nat) : Bytes :=
  writeWord m.endian w n

/-! ## EV01..EV16: Evolution vectors across both BE (`00 08`) and LE (`00 09`) -/

-- EV01 (XE1): Fieldless self round-trip; setup refuses unknown mandatory addition or omission.
#guard delimModes.all fun m =>
  let ep : InteropEndpoint := { reader := [], alternatives := [], maxSize := 16, mode := m }
  let frame := encodePayload m 16 [] []
  let addMand : InteropEndpoint :=
    { reader := [countF], alternatives := [[countF, { flagF with mandatory := true }]],
      maxSize := 32, mode := m }
  let omitMand : InteropEndpoint :=
    { reader := [countF, { flagF with mandatory := true }], alternatives := [[countF]],
      maxSize := 32, mode := m }
  (validateEndpoint ep).isOk &&
  frame == some (m.encapId ++ [0, 0, 0, 0, 0, 0]) &&
  frame.bind (fun bs => (decodePayload ep bs).toOption) == some [] &&
  errOf (validateEndpoint addMand) == some .incompatibleWriter &&
  errOf (validateEndpoint omitMand) == some .incompatibleWriter

-- EV02 (XE2): Mid-struct insert/remove, swap, rename, primitive change, array change refused.
#guard delimModes.all fun m =>
  let base : XCDR2.Schema := [countF, flagF, codeF]
  let badAlts : List XCDR2.Schema := [
    [countF, fU8, flagF, codeF],                                    -- mid-struct insert
    [countF, codeF],                                                -- mid-struct remove
    [flagF, countF, codeF],                                         -- swapped field order
    [countF, { flagF with name := "active" }, codeF],               -- renamed field
    [{ countF with kind := .i32 }, flagF, codeF],                   -- signedness change
    [{ countF with kind := .u64 }, flagF, codeF],                   -- width change
    [{ countF with kind := .f32 }, flagF, codeF],                   -- format change
    [countF, flagF, { codeF with dimensions := [2] }],              -- array dim change
    [countF, flagF, { codeF with kind := .i16 }]                    -- element type change
  ]
  badAlts.all fun alt =>
    let ep : InteropEndpoint := { reader := base, alternatives := [alt], maxSize := 64, mode := m }
    errOf (validateEndpoint ep) == some .incompatibleWriter

-- EV03 (XE3): Incompatible equal-body writer, fieldless for non-empty reader, ambiguous equal
-- extension lengths refused; same-list variant with different defaults/mandatory accepted.
#guard delimModes.all fun m =>
  let eqBad : InteropEndpoint :=
    { reader := [countF], alternatives := [[{ countF with kind := .i32 }]],
      maxSize := 32, mode := m }
  let emptyBad : InteropEndpoint :=
    { reader := [countF], alternatives := [[]], maxSize := 32, mode := m }
  let ambig : InteropEndpoint :=
    { reader := [fU8],
      alternatives := [
        [fU8, { fU8 with name := "b2" }, { fU8 with name := "b3" }],
        [fU8, { fU8 with name := "b2" }, { fBool with name := "b3" }]
      ],
      maxSize := 32, mode := m }
  let sameListDiffFlags : InteropEndpoint :=
    { reader := [countF, flagF],
      alternatives := [[{ countF with mandatory := true },
        { flagF with defaultBits := some [1] }]],
      maxSize := 32, mode := m }
  errOf (validateEndpoint eqBad) == some .incompatibleWriter &&
  errOf (validateEndpoint emptyBad) == some .incompatibleWriter &&
  errOf (validateEndpoint ambig) == some .ambiguousWriterLength &&
  (validateEndpoint sameListDiffFlags).isOk

-- Fixture XE-Unadmitted: U1 (4-byte body) and U2 (6-byte body, 16 B total matching 5 B & 8 B).
private def oldSchema : XCDR2.Schema := [countF, flagF]
private def extSchema : XCDR2.Schema := [countF, flagF, codeF]
private def u1Body (m : Xcdr2Mode) : Bytes := wordBytes m 4 0x0A0B0C0D
private def u2Body (m : Xcdr2Mode) : Bytes := wordBytes m 4 0x0A0B0C0D ++ [1, 0x55]
private def u1Frame (m : Xcdr2Mode) : Bytes := frameMode m (u1Body m)
private def u2Frame (m : Xcdr2Mode) : Bytes := frameMode m (u2Body m)

-- EV04 (XE4): Closed mode refuses U1 and U2; same-list differing defaults/mandatory admitted.
#guard delimModes.all fun m =>
  let ep : InteropEndpoint :=
    { reader := oldSchema, alternatives := [extSchema], maxSize := 32, mode := m }
  let altSame : XCDR2.Schema :=
    [{ countF with defaultBits := some [1, 2, 3, 4] }, { flagF with mandatory := true }]
  let sameEp : InteropEndpoint :=
    { reader := oldSchema, alternatives := [altSame], maxSize := 32, mode := m }
  errOf (decodePayload ep (u1Frame m)) == some .unadmittedWriter &&
  errOf (decodePayload ep (u2Frame m)) == some .unadmittedWriter &&
  (validateEndpoint sameEp).isOk

-- EV05 (XE5): No writer admission from payload bytes; positive setup control succeeds.
#guard delimModes.all fun m =>
  let closedEp : InteropEndpoint :=
    { reader := oldSchema, alternatives := [extSchema], maxSize := 32, mode := m }
  let u1Schema : XCDR2.Schema := [countF]
  let admittedEp : InteropEndpoint :=
    { reader := oldSchema, alternatives := [u1Schema, extSchema], maxSize := 32, mode := m }
  errOf (decodePayload closedEp (u1Frame m)) == some .unadmittedWriter &&
  errOf (decodePayload closedEp (u2Frame m)) == some .unadmittedWriter &&
  (decodePayload admittedEp (u1Frame m)).toOption == some [wordBytes m 4 0x0A0B0C0D, [0]]

-- EV06 (XE6): No writer admission from DHEADER; positive setup control succeeds.
#guard delimModes.all fun m =>
  let closedEp : InteropEndpoint :=
    { reader := oldSchema, alternatives := [extSchema], maxSize := 32, mode := m }
  let u2Schema : XCDR2.Schema := [countF, flagF, { fU8 with name := "tag" }]
  let admittedEp : InteropEndpoint :=
    { reader := oldSchema, alternatives := [u2Schema, extSchema], maxSize := 32, mode := m }
  errOf (decodePayload closedEp (u1Frame m)) == some .unadmittedWriter &&
  errOf (decodePayload closedEp (u2Frame m)) == some .unadmittedWriter &&
  (decodePayload admittedEp (u2Frame m)).toOption == some [wordBytes m 4 0x0A0B0C0D, [1]]

-- EV07 (XE7): Variant U2 shares 16-byte total frame length with 5 B and 8 B admitted bodies,
-- yet is refused because total frame length never admits a writer.
#guard delimModes.all fun m =>
  let ep : InteropEndpoint :=
    { reader := oldSchema, alternatives := [extSchema], maxSize := 32, mode := m }
  extentMode m oldSchema == 16 &&
  extentMode m extSchema == 16 &&
  (u2Frame m).length == 16 &&
  errOf (decodePayload ep (u2Frame m)) == some .unadmittedWriter

-- Fixture XE-Shorter: shared prefix [count, valid] + 11 primitives + 1 array (Variants A & B).
private def shortPrefix : XCDR2.Schema := [countF, flagF]
private def varASuffix : XCDR2.Schema :=
  [fI8, fU8, fI16, fU16, fI32, fU32, fI64, fU64, fF32, fF64, { fBool with name := "flag2" }, fArr]
private def varBSuffix (m : Xcdr2Mode) : XCDR2.Schema :=
  [{ fI8 with defaultBits := some [0xFE] },
   { fU8 with defaultBits := some [0x2A] },
   { fI16 with defaultBits := some (wordBytes m 2 0xFFF0) },
   { fU16 with defaultBits := some (wordBytes m 2 0x1234) },
   { fI32 with defaultBits := some (wordBytes m 4 0xFFFFFFF1) },
   { fU32 with defaultBits := some (wordBytes m 4 0x89ABCDEF) },
   { fI64 with defaultBits := some (wordBytes m 8 0xFFFFFFFFFFFFFFF2) },
   { fU64 with defaultBits := some (wordBytes m 8 0x0102030405060708) },
   { fF32 with defaultBits := some (wordBytes m 4 0x3F800000) },
   { fF64 with defaultBits := some (wordBytes m 8 0x3FF0000000000000) },
   { fBool with name := "flag2", defaultBits := some [1] },
   { fArr with defaultBits := some (wordBytes m 2 0x0011 ++ wordBytes m 2 0x0022) }]
private def varASchema : XCDR2.Schema := shortPrefix ++ varASuffix
private def varBSchema (m : Xcdr2Mode) : XCDR2.Schema := shortPrefix ++ varBSuffix m
private def shortVal (m : Xcdr2Mode) : XCDR2.Value := [wordBytes m 4 0x01020304, [1]]

-- EV08 (XE8): Shared prefix fields decode to exact encoded bits in both Variant A and Variant B.
#guard delimModes.all fun m =>
  let epA : InteropEndpoint :=
    { reader := varASchema, alternatives := [shortPrefix], maxSize := 128, mode := m }
  let epB : InteropEndpoint :=
    { reader := varBSchema m, alternatives := [shortPrefix], maxSize := 128, mode := m }
  match encodePayload m 128 shortPrefix (shortVal m) with
  | none => false
  | some bs =>
    match decodePayload epA bs, decodePayload epB bs with
    | .ok vA, .ok vB => vA.take 2 == shortVal m && vB.take 2 == shortVal m
    | _, _ => false

-- EV09 (XE9): Variant B populates every omitted field's exact declared non-trivial default.
#guard delimModes.all fun m =>
  let epB : InteropEndpoint :=
    { reader := varBSchema m, alternatives := [shortPrefix], maxSize := 128, mode := m }
  let expected := shortVal m ++ (varBSuffix m).map XCDR2.fallback
  match encodePayload m 128 shortPrefix (shortVal m) with
  | none => false
  | some bs => (decodePayload epB bs).toOption == some expected

-- EV10 (XE10): Variant A defaults every omitted integer (i8..u64) to all-zero bits (`0`).
#guard delimModes.all fun m =>
  let epA : InteropEndpoint :=
    { reader := varASchema, alternatives := [shortPrefix], maxSize := 128, mode := m }
  match encodePayload m 128 shortPrefix (shortVal m) with
  | none => false
  | some bs =>
    match decodePayload epA bs with
    | .ok v =>
      v[2]? == some [0] &&
      v[3]? == some [0] &&
      v[4]? == some [0, 0] &&
      v[5]? == some [0, 0] &&
      v[6]? == some [0, 0, 0, 0] &&
      v[7]? == some [0, 0, 0, 0] &&
      v[8]? == some (List.replicate 8 0) &&
      v[9]? == some (List.replicate 8 0)
    | .error _ => false

-- EV11 (XE11): Variant A defaults omitted `f32` and `f64` to `+0.0` (all zeros, never `-0.0`).
#guard delimModes.all fun m =>
  let epA : InteropEndpoint :=
    { reader := varASchema, alternatives := [shortPrefix], maxSize := 128, mode := m }
  match encodePayload m 128 shortPrefix (shortVal m) with
  | none => false
  | some bs =>
    match decodePayload epA bs with
    | .ok v =>
      v[10]? == some [0, 0, 0, 0] &&
      v[10]? != some (wordBytes m 4 0x80000000) &&
      v[11]? == some (List.replicate 8 0) &&
      v[11]? != some (wordBytes m 8 0x8000000000000000)
    | .error _ => false

-- EV12 (XE12): Variant A defaults omitted `boolean` to `false` (`[0x00]`).
#guard delimModes.all fun m =>
  let epA : InteropEndpoint :=
    { reader := varASchema, alternatives := [shortPrefix], maxSize := 128, mode := m }
  match encodePayload m 128 shortPrefix (shortVal m) with
  | none => false
  | some bs =>
    match decodePayload epA bs with
    | .ok v => v[12]? == some [0]
    | .error _ => false

-- EV13 (XE13): Variant A defaults every element of omitted array `[u16; 2]` to zero.
#guard delimModes.all fun m =>
  let epA : InteropEndpoint :=
    { reader := varASchema, alternatives := [shortPrefix], maxSize := 128, mode := m }
  match encodePayload m 128 shortPrefix (shortVal m) with
  | none => false
  | some bs =>
    match decodePayload epA bs with
    | .ok v => v[13]? == some [0, 0, 0, 0]
    | .error _ => false

-- Fixture XE-Longer: reader [count], longer writer [count, fF32, flag].
private def longerSchema : XCDR2.Schema := [countF, fF32, flagF]

-- EV14 (XE14): Longer writer skips extra fields; invalid skipped boolean `02` causes refusal.
#guard delimModes.all fun m =>
  let ep : InteropEndpoint :=
    { reader := [countF], alternatives := [longerSchema], maxSize := 32, mode := m }
  let goodVal : XCDR2.Value := [wordBytes m 4 0x11223344, wordBytes m 4 0x3F800000, [1]]
  match encodePayload m 32 longerSchema goodVal with
  | none => false
  | some goodFrame =>
    let badBoolFrame := goodFrame.set 16 2
    (decodePayload ep goodFrame).toOption == some [wordBytes m 4 0x11223344] &&
    errOf (decodePayload ep badBoolFrame) == some .invalidBoolean

-- EV15 (XE15 + XE16): Mutated skipped int/float/padding leaves decoded reader value unchanged
-- with zero materialized skipped values; bad skipped boolean `02` returns refusal & no value.
#guard delimModes.all fun m =>
  let ep : InteropEndpoint :=
    { reader := [countF], alternatives := [longerSchema], maxSize := 32, mode := m }
  let v1 : XCDR2.Value := [wordBytes m 4 0x11223344, wordBytes m 4 0x3F800000, [1]]
  let v2 : XCDR2.Value := [wordBytes m 4 0x11223344, wordBytes m 4 0x7FC01234, [0]]
  match encodePayload m 32 longerSchema v1, encodePayload m 32 longerSchema v2 with
  | some f1, some f2 =>
    let f2MutPad := ((f2.set 2 0xAA).set 3 0xFF).set 19 0x55
    let badBool := f1.set 16 2
    match decodePayload ep f1, decodePayload ep f2MutPad with
    | .ok r1, .ok r2 =>
      r1 == [wordBytes m 4 0x11223344] && r1 == r2 && r1.length == 1 &&
      (decodePayload ep badBool).toOption.isNone &&
      errOf (decodePayload ep badBool) == some .invalidBoolean
    | _, _ => false
  | _, _ => false

-- EV16 (XE17): No-other-default rule across all three sub-parts:
-- (a) full writer truncated/unadmitted/bad bool, (b) shorter writer bad shared bool,
-- (c) valid shorter writer on declared allocation failure (`UCode.resourceExhausted`).
#guard delimModes.all fun m =>
  let fullEp : InteropEndpoint :=
    { reader := extSchema, alternatives := [], maxSize := 32, mode := m }
  let shortEp : InteropEndpoint :=
    { reader := extSchema, alternatives := [shortPrefix], maxSize := 32, mode := m }
  let fullVal : XCDR2.Value := [wordBytes m 4 0x0A0B0C0D, [1], wordBytes m 2 0xBEEF]
  match encodePayload m 32 extSchema fullVal, encodePayload m 32 shortPrefix (shortVal m) with
  | some fFull, some fShort =>
    let truncMid := fFull.take 14
    let badBoolFull := fFull.set 12 2
    let badBoolShort := fShort.set 12 2
    let allocFail := readInteropPayload shortEp fShort false
    (decodePayload fullEp truncMid).toOption.isNone &&
    errOf (decodePayload fullEp (u2Frame m)) == some .unadmittedWriter &&
    errOf (decodePayload fullEp badBoolFull) == some .invalidBoolean &&
    errOf (decodePayload shortEp badBoolShort) == some .invalidBoolean &&
    errOf allocFail == some .allocationFailed &&
    DecodeError.allocationFailed.status == .resourceExhausted &&
    (readInteropPayload shortEp fShort true).toOption == some (shortVal m ++ [[0, 0]])
  | _, _ => false

/-! ## OE01..OE12: Interoperability extension vectors -/

-- OE01 & OE02: `.boundedOpenSuffix maxSkip` accepts unknown suffix at `skipLen = maxSkip`
-- (mutated suffix bytes yield identical prefix) and refuses `maxSkip + 1`.
#guard delimModes.all fun m =>
  let ep : InteropEndpoint :=
    { reader := [countF, flagF], alternatives := [], maxSize := 64, mode := m,
      evolution := .boundedOpenSuffix 4 }
  let pfx := XCDR2.pack 4 [countF, flagF] (shortVal m)
  let fExact1 := frameMode m (pfx ++ [0x01, 0x02, 0x03, 0x04])
  let fExact2 := frameMode m (pfx ++ [0xFF, 0xFE, 0xFD, 0xFC])
  let fOver := frameMode m (pfx ++ [0x01, 0x02, 0x03, 0x04, 0x05])
  (validateEndpoint ep).isOk &&
  (decodePayload ep fExact1).toOption == some (shortVal m) &&
  (decodePayload ep fExact2).toOption == some (shortVal m) &&
  errOf (decodePayload ep fOver) == some .unknownSuffixTooLong

-- OE03..OE05: `.boundedOpenSuffix` trailing optional omission, mandatory omission refusal,
-- and mid-gap/mid-field partial member refusal (with zero defaults).
#guard delimModes.all fun m =>
  let optEp : InteropEndpoint :=
    { reader := [countF, flagF, { codeF with defaultBits := some [0xAB, 0xCD] }],
      alternatives := [], maxSize := 64, mode := m, evolution := .boundedOpenSuffix 8 }
  let mandEp : InteropEndpoint :=
    { reader := [countF, flagF, { codeF with mandatory := true }],
      alternatives := [], maxSize := 64, mode := m, evolution := .boundedOpenSuffix 8 }
  let preBody := XCDR2.pack 4 [countF, flagF] (shortVal m)
  let badPreBool := preBody.set 4 2
  let midGapBody := preBody ++ [0x00]         -- stopped inside `codeF`'s 1-byte align-2 gap
  let midFieldBody := preBody ++ [0x00, 0x11] -- stopped mid-field inside `codeF` (2-byte u16)
  (decodePayload optEp (frameMode m preBody)).toOption == some (shortVal m ++ [[0xAB, 0xCD]]) &&
  errOf (decodePayload optEp (frameMode m badPreBool)) == some .invalidBoolean &&
  errOf (decodePayload mandEp (frameMode m preBody)) == some .missingMandatoryField &&
  errOf (decodePayload optEp (frameMode m midGapBody)) == some .partialMember &&
  errOf (decodePayload optEp (frameMode m midFieldBody)) == some .partialMember

-- OE05b: Under `.boundedOpenSuffix 0`, a declared longer alternative (`extraLen = 5 > maxSkip`)
-- decodes cleanly and still rejects invalid skipped boolean `02` with `.invalidBoolean`, while
-- an unknown suffix returns `.unknownSuffixTooLong` and an empty `dheader = 0` body on any
-- non-empty reader (including all-optional) returns `.unadmittedWriter`.
#guard delimModes.all fun m =>
  let epDecl : InteropEndpoint :=
    { reader := [countF], alternatives := [longerSchema], maxSize := 32, mode := m,
      evolution := .boundedOpenSuffix 0 }
  let epAllOpt : InteropEndpoint :=
    { reader := [flagF], alternatives := [], maxSize := 32, mode := m,
      evolution := .boundedOpenSuffix 4 }
  let goodVal : XCDR2.Value := [wordBytes m 4 0x11223344, wordBytes m 4 0x3F800000, [1]]
  let unkFrame := frameMode m (wordBytes m 4 0x11223344 ++ [0xAA])
  let emptyBodyFrame := frameMode m []
  match encodePayload m 32 longerSchema goodVal with
  | none => false
  | some goodFrame =>
    let badBoolFrame := goodFrame.set 16 2
    (validateEndpoint epDecl).isOk &&
    interopMaxInput epDecl == 20 &&
    (decodePayload epDecl goodFrame).toOption == some [wordBytes m 4 0x11223344] &&
    errOf (decodePayload epDecl badBoolFrame) == some .invalidBoolean &&
    errOf (decodePayload epDecl unkFrame) == some .unknownSuffixTooLong &&
    errOf (decodePayload epDecl emptyBodyFrame) == some .unadmittedWriter &&
    errOf (decodePayload epAllOpt emptyBodyFrame) == some .unadmittedWriter

-- OE06: `00 0A` (`PL_CDR2_BE`) and `00 0B` (`PL_CDR2_LE`) return `.unsupportedMutablePlCdr2`
-- across every mode and every envelope decoder.
#guard
  let mutBe : Bytes := [0x00, 0x0A, 0x00, 0x00, 0, 0, 0, 0]
  let mutLe : Bytes := [0x00, 0x0B, 0x00, 0x00, 0, 0, 0, 0]
  allModes.all (fun m =>
    let ep : InteropEndpoint := { reader := [], alternatives := [], maxSize := 32, mode := m }
    errOf (decodePayload ep mutBe) == some .unsupportedMutablePlCdr2 &&
    errOf (decodePayload ep mutLe) == some .unsupportedMutablePlCdr2) &&
  [Endian.big, Endian.little].all fun e =>
    errOf (decodeUuid e mutBe) == some .unsupportedMutablePlCdr2 &&
    errOf (decodeUuid e mutLe) == some .unsupportedMutablePlCdr2 &&
    errOf (decodeUri e mutBe) == some .unsupportedMutablePlCdr2 &&
    errOf (decodeUri e mutLe) == some .unsupportedMutablePlCdr2 &&
    errOf (decodeAttributes e mutBe) == some .unsupportedMutablePlCdr2 &&
    errOf (decodeAttributes e mutLe) == some .unsupportedMutablePlCdr2

-- OE07: Swapped-header Fixtures `XV-FixedLayout-A` (12 B) and `XV-FixedLayout-B` (16 B) return
-- `.encapsulationMismatch` across all 4 modes AND stay rejected by sealed `XCDR2.decode`.
private def xvFixedLayoutA : Bytes :=
  [0x06, 0x00, 0x00, 0x00, 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]
private def xvFixedLayoutB : Bytes :=
  [0x06, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
   0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]

#guard
  let sealedEp : XCDR2.Endpoint := ⟨[{ name := "wide", kind := .u64 }], [], 32⟩
  (XCDR2.decode sealedEp xvFixedLayoutA).isNone &&
  (XCDR2.decode sealedEp xvFixedLayoutB).isNone &&
  allModes.all fun m =>
    let ep : InteropEndpoint :=
      { reader := [{ name := "wide", kind := .u64 }], alternatives := [], maxSize := 32, mode := m }
    errOf (decodePayload ep xvFixedLayoutA) == some .encapsulationMismatch &&
    errOf (decodePayload ep xvFixedLayoutB) == some .encapsulationMismatch

-- OE08: Payload encoding negotiation (`3` JSON refused, `0` iff agreed, private `0xF000..0xFFFE`)
-- plus setup precedence (`emptyDimension` & `bodyTooLarge` before `invalidDefault`), IDL4 labels,
-- case-insensitive duplicates, `targetExtentLimit`, `memberCap`, and final-mode evolution refusal.
#guard
  !payloadEncodingValid 3 true && !payloadEncodingValid 3 false &&
  payloadEncodingValid 0 true && !payloadEncodingValid 0 false &&
  payloadEncodingValid 0xF010 false && !payloadEncodingValid 2 true &&
  !payloadEncodingValid 0xE000 true && !payloadEncodingValid 0xFFFF true &&
  errOf (validateSchema .delimitedAppendableLe 1024
    [{ name := "arr", kind := .boolean, dimensions := [0], defaultBits := some [2] }]) ==
    some .emptyDimension &&
  errOf (validateSchema .delimitedAppendableLe (2 ^ 33)
    [{ name := "huge", kind := .u8, dimensions := [2 ^ 32], defaultBits := some [0] },
     { name := "bad", kind := .boolean, defaultBits := some [2] }]) ==
    some .bodyTooLarge &&
  errOf (validateSchema .delimitedAppendableLe (2 ^ 33)
    [{ name := "big", kind := .u8, dimensions := [2 ^ 31] }] 268402688 (some (2 ^ 31 - 1))) ==
    some .extentExceedsTarget &&
  errOf (validateSchema .delimitedAppendableLe 64 [{ name := "1bad", kind := .u8 }]) ==
    some .invalidLabel &&
  errOf (validateSchema .delimitedAppendableLe 64
    [{ name := "Count", kind := .u8 }, { name := "count", kind := .u8 }]) ==
    some .duplicateLabel &&
  errOf (validateSchema .delimitedAppendableLe 64 [fU8, fI8] 1) == some .memberCapExceeded &&
  errOf (validateEndpoint
    { reader := [countF], alternatives := [[countF, flagF]], maxSize := 64,
      mode := .plainFinalLe }) == some .finalModeDisallowsEvolution &&
  errOf (validateEndpoint
    { reader := [countF], alternatives := [], maxSize := 64,
      mode := .plainFinalBe, evolution := .boundedOpenSuffix 4 }) ==
    some .finalModeDisallowsEvolution

-- OE09: OMG IDL4 `@final` `PLAIN_CDR2` `UUID` byte-exact BE (`00 06`) and LE (`00 07`) envelopes,
-- arbitrary `opt0` and `opt1 & 0xFC`.
private def sampleUuid : Basics.UUID :=
  ⟨Fin.ofNat (2 ^ 64) 0x0190123456787ABC, Fin.ofNat (2 ^ 64) 0x8DEF0123456789AB⟩

#guard
  let be := encodeUuid .big sampleUuid
  let le := encodeUuid .little sampleUuid
  be == [0, 6, 0, 0,
         0x01, 0x90, 0x12, 0x34, 0x56, 0x78, 0x7A, 0xBC,
         0x8D, 0xEF, 0x01, 0x23, 0x45, 0x67, 0x89, 0xAB] &&
  le == [0, 7, 0, 0,
         0xBC, 0x7A, 0x78, 0x56, 0x34, 0x12, 0x90, 0x01,
         0xAB, 0x89, 0x67, 0x45, 0x23, 0x01, 0xEF, 0x8D] &&
  be.length == 20 && le.length == 20 &&
  (decodeUuid .big ((be.set 2 0xFF).set 3 0xFC)).toOption == some sampleUuid &&
  (decodeUuid .little ((le.set 2 0xAA).set 3 0xF8)).toOption == some sampleUuid

-- OE10: OMG IDL4 `@final` `PLAIN_CDR2` `UUri` byte-exact BE (`00 06`) and LE (`00 07`) envelopes
-- (empty authority = 20 B with `opt1 = 0x02`, 1B and multibyte UTF-8, arbitrary internal/EOF pad,
-- and `decodeCheckedUri` rejecting malformed authorities and `instanceId = 0`).
private def emptyAuthUri : Basics.UUri := ⟨"", 0x1234, 0x0001, 0x02, 0x8001⟩
private def namedUri : Basics.UUri := ⟨"ecu.local", 0x1234, 0x0001, 0x01, 0x8001⟩
private def utf8Uri : Basics.UUri := ⟨"café", 0x0001, 0x0001, 0x01, 0x0001⟩

#guard
  let beEmpty := encodeUri .big emptyAuthUri
  let leEmpty := encodeUri .little emptyAuthUri
  let expectedBeEmpty : Bytes :=
    [0, 6, 0, 2,
     0, 0, 0, 1, 0,         -- string<128> "" (u32 1 + NUL)
     0,                     -- 1 B align-2 gap at relPos 5
     0x12, 0x34,            -- uint16 ue_type_id
     0x00, 0x01,            -- uint16 ue_instance_id
     0x02,                  -- uint8  ue_version_major
     0,                     -- 1 B align-2 gap at relPos 11
     0x80, 0x01,            -- uint16 resource_id
     0, 0]                  -- 2 B EOF pad (`opt1 = 0x02`)
  let expectedLeEmpty : Bytes :=
    [0, 7, 0, 2,
     1, 0, 0, 0, 0,
     0,
     0x34, 0x12,
     0x01, 0x00,
     0x02,
     0,
     0x01, 0x80,
     0, 0]
  let mutBe := (((expectedBeEmpty.set 2 0x77).set 3 0xFE).set 9 0xAA).set 15 0xBB |>.set 19 0xCC
  beEmpty == some expectedBeEmpty &&
  leEmpty == some expectedLeEmpty &&
  expectedBeEmpty.length == 20 &&
  (decodeUri .big mutBe).toOption == some emptyAuthUri &&
  decodeCheckedUri .big expectedBeEmpty == some emptyAuthUri &&
  (encodeUri .big namedUri).bind (fun bs => (decodeUri .big bs).toOption) == some namedUri &&
  (encodeUri .little namedUri).bind (fun bs => (decodeUri .little bs).toOption) == some namedUri &&
  (encodeUri .big utf8Uri).bind (fun bs => (decodeUri .big bs).toOption) == some utf8Uri &&
  (encodeUri .little utf8Uri).bind (fun bs => (decodeUri .little bs).toOption) == some utf8Uri &&
  (encodeUri .big utf8Uri).bind (decodeCheckedUri .big) == none &&
  (encodeUri .little ⟨"", 1, 0, 1, 1⟩).bind (decodeCheckedUri .little) == none

-- OE11: NUL-counted UTF-8 string negative controls in both BE and LE.
#guard [Endian.big, Endian.little].all fun e =>
  let zeroLen := writeWord e 4 0
  let noNul := writeWord e 4 2 ++ [0x41, 0x42]
  let interiorNul := writeWord e 4 3 ++ [0x41, 0x00, 0x00]
  let badUtf8 := writeWord e 4 2 ++ [0xFF, 0x00]
  let tooLong := writeWord e 4 5 ++ [0x61, 0x62, 0x63, 0x64, 0x00]
  let trunc := writeWord e 4 4 ++ [0x61, 0x00]
  errOf (decodeStringAt e 0 3 zeroLen) == some .invalidStringZeroLength &&
  errOf (decodeStringAt e 0 3 noNul) == some .invalidStringMissingNul &&
  errOf (decodeStringAt e 0 3 interiorNul) == some .invalidStringInteriorNul &&
  errOf (decodeStringAt e 0 3 badUtf8) == some .invalidStringUtf8 &&
  errOf (decodeStringAt e 0 3 tooLong) == some .stringTooLong &&
  errOf (decodeStringAt e 0 3 trunc) == some .truncated

-- OE12: OMG IDL4 `@final` `UAttributes` full 12-field round-trip (BE & LE), `@optional` `02`
-- refusal, `decodeCheckedAttributes` traceparent guard, 6-ID `EnvelopeIds` exclusivity,
-- and 20-byte former aliasing frame rejection.
private def sampleAttrs : DecodedAttributes :=
  { id := some sampleUuid
    kind := 1
    source := some namedUri
    sink := none
    priority := 2
    ttl := Fin.ofNat (2 ^ 32) 1000
    permissionLevel := none
    commstatus := none
    requestId := none
    token := none
    traceparent := some "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
    encoding := some (Fin.ofNat 65536 0xF010) }

private def fullAttrs : DecodedAttributes :=
  { sampleAttrs with
    kind := 3
    sink := some emptyAuthUri
    permissionLevel := some (Fin.ofNat (2 ^ 32) 7)
    commstatus := some (-1)
    requestId := some sampleUuid
    token := some "tok" }

private def formerAliasFrame20 : Bytes :=
  [0, 7, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def sampleEnvIds : EnvelopeIds :=
  { uuidBe := 0xF020, uuidLe := 0xF021, uriBe := 0xF022, uriLe := 0xF023,
    attributesBe := 0xF024, attributesLe := 0xF025 }

#guard
  let envDep : Rpc.Deployment :=
    ⟨some 0xF0E2, [(0xF005, ⟨0xF010, grammarPayload .delimitedAppendableLe, interopVersion,
      none, none⟩)]⟩
  let dupIds : EnvelopeIds := { sampleEnvIds with uriLe := sampleEnvIds.uuidLe }
  let poisonTrace : DecodedAttributes := { sampleAttrs with traceparent := some "bad-trace" }
  let badOptFrameBe := frameMode .plainFinalBe [0x02, 0, 0, 0]
  let badOptFrameLe := frameMode .plainFinalLe [0x02, 0, 0, 0]
  [Endian.big, Endian.little].all (fun e =>
    (encodeAttributes e sampleAttrs).bind (fun bs => (decodeAttributes e bs).toOption) ==
      some sampleAttrs &&
    (encodeAttributes e fullAttrs).bind (fun bs => (decodeAttributes e bs).toOption) ==
      some fullAttrs &&
    ((encodeAttributes e sampleAttrs).bind (decodeCheckedAttributes e · true)).isSome &&
    ((encodeAttributes e poisonTrace).bind (decodeCheckedAttributes e · true)).isNone) &&
  errOf (decodeAttributes .big badOptFrameBe) == some .invalidBoolean &&
  errOf (decodeAttributes .little badOptFrameLe) == some .invalidBoolean &&
  interopDeploymentValid envDep [] sampleEnvIds &&
  !interopDeploymentValid envDep [] dupIds &&
  (decodeUuid .little formerAliasFrame20).isOk &&
  errOf (decodeUri .little formerAliasFrame20) == some .invalidStringZeroLength &&
  errOf (decodeAttributes .little formerAliasFrame20) == some .truncated

-- Plain `@final` (`00 06` / `00 07`) payload round-trip + `Serialized.Composition` integration.
#guard
  let finBe : InteropEndpoint :=
    { reader := [countF, flagF], alternatives := [], maxSize := 16, mode := .plainFinalBe }
  let finLe : InteropEndpoint :=
    { reader := [countF, flagF], alternatives := [], maxSize := 16, mode := .plainFinalLe }
  let openLe : InteropEndpoint :=
    { reader := [countF, flagF], alternatives := [], maxSize := 32,
      mode := .delimitedAppendableLe, evolution := .boundedOpenSuffix 4 }
  let dep : Rpc.Deployment :=
    ⟨none, [(0xF030, ⟨0xF031, grammarPayload .delimitedAppendableLe, interopVersion,
      none, none⟩)]⟩
  let comp : Serialized.Composition XCDR2.Value :=
    ⟨interopPayloadContract openLe 0xF031 false false, dep, 0xF030, .topic, 52, 52,
      none, none, ⟨dep, [(0xF030, 52)], []⟩⟩
  (encodePayload .plainFinalBe 16 [countF, flagF] (shortVal .plainFinalBe)).bind
    (fun bs => (decodePayload finBe bs).toOption) == some (shortVal .plainFinalBe) &&
  (encodePayload .plainFinalLe 16 [countF, flagF] (shortVal .plainFinalLe)).bind
    (fun bs => (decodePayload finLe bs).toOption) == some (shortVal .plainFinalLe) &&
  interopMaxInput openLe == 20 &&
  Serialized.setup comp

-- Mode encapsulation IDs, 4-byte `@mutable` refusal, byte-4 origin max-4 alignment for 64-bit
-- scalars, leading-underscore IDL4 label refusal, and `EnvelopeIds` vs `dep.e2e` collision check.
#guard
  let e2eDep : Rpc.Deployment := ⟨some 0xF0E2, []⟩
  Xcdr2Mode.plainFinalBe.encapId == [0, 6] &&
  Xcdr2Mode.plainFinalLe.encapId == [0, 7] &&
  Xcdr2Mode.delimitedAppendableBe.encapId == [0, 8] &&
  Xcdr2Mode.delimitedAppendableLe.encapId == [0, 9] &&
  allModes.all (fun m =>
    let ep : InteropEndpoint := { reader := [], maxSize := 32, mode := m }
    errOf (decodePayload ep [0, 0x0A, 0, 0]) == some .unsupportedMutablePlCdr2 &&
    errOf (decodePayload ep [0, 0x0B, 0, 0]) == some .unsupportedMutablePlCdr2) &&
  alignGap 1 (alignOf (XCDR2.width .u64)) == 3 &&
  alignGap 5 (alignOf (XCDR2.width .u64)) == 3 &&
  alignGap 5 (alignOf (XCDR2.width .i64)) == 3 &&
  alignGap 5 (alignOf (XCDR2.width .f64)) == 3 &&
  XCDR2.bodyLength 4 [{ name := "b", kind := .u8 }, { name := "q", kind := .u64 }] == 12 &&
  XCDR2.bodyLength 0 [{ name := "b", kind := .u8 }, { name := "q", kind := .u64 }] == 12 &&
  errOf (validateSchema .delimitedAppendableLe 64 [{ name := "_bad", kind := .u8 }]) ==
    some .invalidLabel &&
  !interopDeploymentValid e2eDep [] { sampleEnvIds with uuidBe := 0xF0E2 }

end UPProtocol.Wires.XcdrInterop.Examples

/-! ## Relocated ground tests from `UPProtocol.Thm.Wires.XcdrInterop` -/

namespace UPProtocol

namespace Wires

namespace XcdrInterop

/-- `DecodeError.stringTooLong` maps to `UCode.resourceExhausted`, matching
`frameTooLarge` and `allocationFailed` for configured size-bound rejections. -/
theorem stringTooLong_status_resourceExhausted :
    DecodeError.stringTooLong.status = .resourceExhausted := rfl

#guard DecodeError.stringTooLong.status == .resourceExhausted

end XcdrInterop

end Wires

end UPProtocol
