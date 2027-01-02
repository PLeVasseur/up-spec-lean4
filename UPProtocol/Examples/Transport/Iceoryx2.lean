-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Transport.Iceoryx2

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Transport.Iceoryx2`

Relocated from `UPProtocol.Thm.Transport.Iceoryx2` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Transport

namespace Iceoryx2

/-- Without an explicit enclosing ceiling, neutral `checkLayout` accepts an aligned,
non-overlapping long-gap region (`M=P=1, A=8, offset=16, size=17`), whereas setting an
explicit enclosing bound `M + P + A - 1 = 9` rejects it. The limits are a coherent signed
8-bit target: the ceilings follow `addressMax := 255` as `127` and `128`. -/
theorem neutral_long_gap_accepted :
    let lim : Limits := { metadata := 1, payload := 1, alignment := 8, addressMax := 255 }
    lim.coherent = true ∧ lim.objectMax = 127 ∧ lim.alignmentMax = 128 ∧
    checkLayout lim 8 17 ⟨1, 16, 1, 8⟩ = none ∧
    checkLayout { lim with enclosingMax := some 9 } 8 17 ⟨1, 16, 1, 8⟩ = some .extent := by
  decide +kernel

/-- Regression (`def~up-transport-iceoryx2-receive-envelope~2`): narrowing only
`addressMax` to `255` now describes a signed 8-bit receiver. It refuses offset `128` and extent
`129`, separately and together, and accepts the last extent `127` and the alignment `128`. A
target that declares unsigned displacements is coherent with the ceiling `255` and accepts the
same layout. Restoring the former `2^63 - 1` ceiling by hand accepts it too, but that value is
not coherent. -/
theorem signed_width8_object_cap :
    let lim : Limits := { metadata := 1, payload := 1, alignment := 8, addressMax := 255 }
    let wide : Limits :=
      { metadata := 1, payload := 1, alignment := 8, addressMax := 255
        signedDisplacements := false }
    let hybrid : Limits := { lim with objectMax := 2^63 - 1, alignmentMax := 2^63 }
    -- Offset 128 with extent 129, offset 128 alone and extent 129 alone
    checkLayout lim 8 129 ⟨1, 128, 1, 8⟩ = some .width ∧
    checkLayout { lim with payload := 0 } 8 128 ⟨1, 128, 0, 8⟩ = some .width ∧
    checkLayout { lim with payload := 9 } 8 129 ⟨1, 120, 9, 8⟩ = some .width ∧
    -- Last accepted extent and alignment, first refused alignment
    checkLayout { lim with payload := 7 } 8 127 ⟨1, 120, 7, 8⟩ = none ∧
    checkLayout lim 128 0 ⟨0, 0, 0, 128⟩ = none ∧
    checkLayout { lim with alignmentMax := 127 } 128 0 ⟨0, 0, 0, 128⟩ = some .width ∧
    -- Declared unsigned displacements
    wide.coherent = true ∧ wide.objectMax = 255 ∧ wide.alignmentMax = 128 ∧
    checkLayout wide 8 129 ⟨1, 128, 1, 8⟩ = none ∧
    -- The former default pairing is reported as incoherent
    hybrid.coherent = false ∧ { lim with objectMax := 128 }.coherent = false ∧
    { lim with alignmentMax := 129 }.coherent = false ∧
    { wide with objectMax := 256 }.coherent = false ∧
    { lim with objectMax := 54, alignmentMax := 8 }.coherent = true ∧
    checkLayout hybrid 8 129 ⟨1, 128, 1, 8⟩ = none := by
  decide +kernel

/-- When `metadataRequired = true`, zero metadata length is rejected with `.extent`;
when `false`, zero metadata passes neutral geometry. -/
theorem metadata_required_rejects_zero :
    let lim : Limits := { metadata := 1, payload := 1, alignment := 8, addressMax := 255 }
    checkLayout lim 8 0 ⟨0, 0, 0, 8⟩ = none ∧
    checkLayout { lim with metadataRequired := true } 8 0 ⟨0, 0, 0, 8⟩ = some .extent := by
  decide +kernel

/-- Regression (`def~up-transport-iceoryx2-receive-envelope~2`):
tests equality and first overflow for `m`, `o`, `n`, `o + n`, and `a` under distinct
unsigned-address (`255`), single-object (`127`), and alignment (`8`) ceilings, preserves
legal high mappings above `objectMax` and empty-payload end alignment, and checks the
default 64-bit signed single-object ceiling (`2^63 - 1` vs `2^63`). -/
theorem object_and_alignment_ceiling_regression :
    let lim : Limits :=
      { metadata := 128, payload := 128, alignment := 8
        addressMax := 255, objectMax := 127, alignmentMax := 8 }
    let framed (h : Layout) (base size : Nat) : Frame :=
      { headerBase := 8, headerBytes := header .littleEndian h
        base, region := List.replicate size 0 }
    let lim64 : Limits := { metadata := 2^64 - 1, payload := 2^64 - 1, alignment := 8 }
    -- Equality and first overflow for `m`
    checkLayout lim 121 127 ⟨127, 127, 0, 8⟩ = none ∧
    checkLayout lim 121 127 ⟨128, 127, 0, 8⟩ = some .width ∧
    -- Equality and first overflow for `o` (including P017 witness at base 64, size 128)
    checkLayout lim 121 127 ⟨1, 127, 0, 8⟩ = none ∧
    check lim (framed ⟨1, 128, 0, 8⟩ 64 128) = some .width ∧
    -- Equality and first overflow for `n`
    checkLayout lim 128 127 ⟨0, 0, 127, 8⟩ = none ∧
    checkLayout lim 64 128 ⟨0, 0, 128, 8⟩ = some .width ∧
    -- Equality and first overflow for `o + n` with individual `o, n ≤ 127`
    checkLayout lim 128 127 ⟨1, 64, 63, 8⟩ = none ∧
    checkLayout lim 64 128 ⟨1, 64, 64, 8⟩ = some .width ∧
    -- Equality and first overflow for `a` (including P018 witness at base 56, size 8)
    extract lim (framed ⟨1, 8, 0, 8⟩ 56 8) = .ok ([0], 0) ∧
    extract lim (framed ⟨1, 8, 0, 16⟩ 56 8) = .error .width ∧
    -- Legal high mapping above `objectMax` and mapped-address overflow above `addressMax`
    checkLayout lim 128 127 ⟨1, 120, 7, 8⟩ = none ∧
    checkLayout lim 200 56 ⟨1, 48, 8, 8⟩ = some .extent ∧
    -- Preserved P019 long-gap empty payload end and misaligned end rejection
    check lim (framed ⟨1, 16, 0, 8⟩ 64 16) = none ∧
    check lim (framed ⟨1, 16, 0, 8⟩ 65 16) = some .mappedAddress ∧
    -- Default 64-bit signed single-object (`2^63 - 1`) and alignment (`2^63`) ceilings
    checkLayout lim64 9 (2^63 - 1) ⟨1, UInt64.ofNat (2^63 - 1), 0, 8⟩ = none ∧
    checkLayout lim64 8 (2^63) ⟨1, UInt64.ofNat (2^63), 0, 8⟩ = some .width ∧
    checkLayout lim64 8 (2^63) ⟨0, 0, UInt64.ofNat (2^63), 8⟩ = some .width ∧
    checkLayout lim64 (2^63) 0 ⟨0, 0, 0, UInt64.ofNat (2^63)⟩ = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Default signed 64-bit limits with one byte of metadata and payload and alignment 8. -/
private def wide : Limits := { metadata := 1, payload := 1, alignment := 8 }

/-- Default signed 64-bit limits admitting a 127-byte payload. -/
private def wide127 : Limits := { metadata := 8, payload := 127, alignment := 8 }

/-- Regression. The structure update `{ wide with addressMax := 255 }` keeps
`objectMax = 2^63 - 1` (incoherent) and its raw `checkLayout` still accepts offset 128 > 127,
but every checked entry refuses it with `.width`. The rebuilt `wide.withAddressMax 255` is
coherent and refuses offset 128; at 8 bits `o + n = 127` passes and `o + n = 128` is `.width`. -/
theorem width_update_regression :
    ({ wide with addressMax := 255 } : Limits).coherent = false ∧
    checkLayout { wide with addressMax := 255 } 8 129 ⟨1, 128, 1, 8⟩ = none ∧
    checkedLayout { wide with addressMax := 255 } 8 129 ⟨1, 128, 1, 8⟩ = some .width ∧
    (wide.withAddressMax 255).objectMax = 127 ∧
    checkLayout (wide.withAddressMax 255) 8 129 ⟨1, 128, 1, 8⟩ = some .width ∧
    checkedLayout (wide127.withAddressMax 255) 8 127 ⟨1, 120, 7, 8⟩ = none ∧
    checkedLayout (wide127.withAddressMax 255) 8 128 ⟨1, 120, 8, 8⟩ = some .width ∧
    (wide.withAddressMax (2^32 - 1)).objectMax = 2^31 - 1 ∧
    checkedLayout { wide with addressMax := 2^32 - 1 } 0 (2^31 + 8)
      ⟨1, UInt64.ofNat (2^31), 0, 8⟩ = some .width ∧
    checkedLayout (wide.withAddressMax (2^32 - 1)) 0 (2^31 + 8)
      ⟨1, UInt64.ofNat (2^31), 0, 8⟩ = some .width := by
  decide

/-! ### `SourceAccess`, finite drain, and strict one-past-MAX SHM sample checks -/

#guard match directBorrow .sourceAccess (some [1, 2]) with
  | .error .directBorrowRefused => true | _ => false
#guard match directBorrow .held (some [1, 2]) with
  | .ok (some [1, 2]) => true | _ => false
#guard match SourceCopyOutcome.torn.admitProtected (fun _ => true) with
  | .error .invalidE2eIntegrity => true | _ => false
#guard match copyOutPayload (some [1, 2, 3]) 3 .torn with
  | .error .invalidE2eIntegrity => true | _ => false
#guard match copyOutPayload (some [1, 2, 3]) 2 (.copied [1, 2, 3]) with
  | .error .destinationTooSmall => true | _ => false
#guard match copyOutPayload (some [1, 2, 3]) 3 (.copied [1, 2, 3]) with
  | .ok (some [1, 2, 3]) => true | _ => false
/-- Stock `iceoryx2` subscriber release reports `.sharedRelinquished` and claims neither
exclusive scrub nor confirmed physical pool return. -/
theorem iceoryx2ReleaseOutcome_honest :
    iceoryx2ReleaseOutcome = .sharedRelinquished ∧
      iceoryx2ReleaseOutcome.claimsExclusiveScrub = false ∧
      iceoryx2ReleaseOutcome.claimsPhysicalReturn = false := by
  decide +kernel

-- Finite-drain saturation, inclusive retirement cutoff at u64::MAX, empty vs malformed charging.
#guard
  let s0 : DrainState := { issued := drainEpochMax - 1, trackCap := 2, maxFrames := 1 }
  let (mMax, s1) := s0.issueMark
  let (mExhausted, s2) := s1.issueMark
  let sRet := s2.retireAll
  let (oEmpty, sE) := s1.poll mMax .empty
  let (oMal, sM) := sE.poll mMax .dequeuedMalformed
  let (oAfter, _) := sM.poll mMax .dequeuedValid
  mMax == ⟨drainEpochMax⟩ &&
    mExhausted == .exhausted && !s2.admitsMark mExhausted &&
    !sRet.admitsMark mMax && (sRet.poll mMax .dequeuedValid).1 == .refused &&
    oEmpty == .empty && sE.remainingFor mMax == some 1 &&
    oMal == .malformedDiscarded && sM.remainingFor mMax == some 0 &&
    oAfter == .refused

-- Strict one-past-MAX sample projection: 40-byte header at 2^64 - 40 is rejected; 2^64 - 48 fits.
#guard
  let lim : Limits := { metadata := 4, payload := 8, alignment := 8 }
  let okFrm : Frame :=
    ⟨drainEpochMax - 47, header .littleEndian ⟨4, 8, 4, 8⟩, 64, List.replicate 16 7⟩
  let topHdrFrm : Frame :=
    ⟨drainEpochMax - 39, header .littleEndian ⟨4, 8, 4, 8⟩, 64, List.replicate 16 7⟩
  let saSample : ShmSample := ⟨okFrm, 8, 4, 8, 42, .sourceAccess, true⟩
  let topSample : ShmSample := ⟨topHdrFrm, 8, 4, 8, 42, .held, true⟩
  match projectSample lim saSample with
  | .ok p =>
    let borrowRefused := match p.borrowSlice with
      | .error .directBorrowRefused => true | _ => false
    p.payloadBase == 72 && p.exclusive == false && borrowRefused &&
      (projectSample lim topSample).isOk == false
  | .error _ => false

namespace Shared

private def lim : Limits :=
  { metadata := 4, payload := 8, alignment := 4, addressMax := 255 }

private def frame : Frame := ⟨8,header .littleEndian ⟨1,4,4,4⟩,244,List.replicate 8 0⟩

#guard sharedLayout lim frame [(⟨8,120⟩,.littleEndian)]

#guard !sharedLayout lim frame [(⟨8,121⟩,.littleEndian)]

#guard !sharedLayout lim frame [(⟨8,120⟩,.bigEndian)]

#guard !mappedAt lim ⟨0,8,0,4⟩ 8 ⟨8,248⟩

#guard !mappedAt lim ⟨0,4,0,4⟩ 8 ⟨8,12⟩

private def sent := offerCredit ⟨3,0,[],0⟩ 2 1 1 .queued

#guard (offerCredit sent 4 1 1 .queued).lost == 1

#guard (physicalReturn sent ⟨3,2,0⟩).rows.length == 1

#guard (physicalReturn (peerDied sent 2) ⟨3,2,0⟩).rows == []

private def examplePool : Pool := ⟨1,sent,1,1,1,0,false⟩

private def narrow : Limits := {metadata := 1,payload := 2,alignment := 1,addressMax := 65535}

private def nearTop (base : Nat) : Frame := ⟨8,header .littleEndian ⟨1,1,2,1⟩,base,[1,2,3]⟩

private def deliver (a b : Nat) :=
  broadcast {examplePool with capacity := 2} 1 narrow (nearTop a) [(3,⟨8,b⟩,.littleEndian)]

#guard (deliver 65532 65532).isSome

#guard (deliver 65533 65532).isNone && (deliver 65532 65533).isNone

#guard (deliver 65534 65532).isNone && (deliver 65532 65534).isNone

private def credit : Token := ⟨3,2,0⟩

#guard (transferCredit examplePool 2 credit false).map (·.bank.rows) == some [(credit,.borrowed)]

#guard transferCredit examplePool 1 credit true == none

#guard ((transferCredit examplePool 2 credit true).bind
  (fun p => transferCredit p 2 credit true)).isNone

#guard reserveStatus examplePool 8 4 8 false == some (false,false)

#guard reserveStatus examplePool 8 4 8 true == some (false,true)

#guard reserveStatus examplePool 9 4 8 true == none

#guard (broadcast {examplePool with capacity := 2} 1 lim frame
  [(2,⟨8,120⟩,.littleEndian),(3,⟨8,120⟩,.littleEndian)]).map
    (fun p => (p.bank.lost,p.bank.rows.length)) == some (1,2)

-- Shared pool regression guards: producer death freezes pool; history updates before fanout and
-- rejects wedged `history == capacity`; frozen pool permits borrowing queued samples; self-peer
-- rejected and `.tx` loan transitioned to `.returning` on broadcast.
#guard
  let p0 : Pool := ⟨1, ⟨3, 0, [], 0⟩, 2, 1, 1, 1, false⟩
  let m2 : Mapping := ⟨8, 120⟩
  let m3 : Mapping := ⟨8, 128⟩
  -- Producer death freezes pool.
  let i1Ok := match broadcast p0 1 lim frame [] with
    | some p1 =>
      let dead := p1.peerDied 1
      dead.frozen && (broadcast dead 1 lim frame []).isNone
    | none => false
  -- History reserved before fanout on full bank; history == capacity rejected.
  let i2Ok := match broadcast p0 1 lim frame [(2, m2, .littleEndian), (3, m3, .littleEndian)] with
    | some p1 =>
      p1.bank.rows.length == 2 && p1.bank.lost == 1 &&
        !(p1.bank.rows.filter fun x => x.1.peer == 1 && x.2 == .history).isEmpty &&
        (broadcast { p0 with capacity := 1, history := 1 } 1 lim frame []).isNone &&
        (broadcast p1 1 lim frame []).isNone
    | none => false
  -- Frozen pool still permits subscriber borrow of already-queued credit.
  let i3Ok := match broadcast { p0 with history := 0 } 1 lim frame [(2, m2, .littleEndian)] with
    | some p1 =>
      let pf := { p1 with frozen := true }
      (transferCredit pf 2 ⟨3, 2, 0⟩ false).isSome
    | none => false
  -- Self-peer rejected; `.tx` loan retired to `.returning` on broadcast.
  let pTx : Pool := { p0 with bank := offerCredit p0.bank 1 2 1 .tx }
  let i4Ok := (broadcast p0 1 lim frame [(1, m2, .littleEndian)]).isNone &&
    match broadcast pTx 1 lim frame [] with
    | some p1 =>
      p1.bank.rows.lookup ⟨3, 1, 0⟩ == some .returning &&
        !(p1.bank.rows.any fun x => x.2 == .tx)
    | none => false
  i1Ok && i2Ok && i3Ok && i4Ok

end Shared

end Iceoryx2

end Transport

end UPProtocol
