-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Lease

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Lease`

Relocated from `UPProtocol.Thm.Wires.Lease` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace Native
open E2E

/-- (`req~wire-native-idle-waits-wake-safe~1`): an idle wait still observes shutdown. -/
theorem idle_shutdown_observed : advance .idle .shutdown = .cancelled := by
  simp [advance, Wait.live]

variable {m : Mode} {a : Agreement} {f : Frame}

-- Stage 5 `req~wire-native-deadline-acceptance-events~4`: distinct nested waits vs enclosing op.
private def liveEnclosing : Wait := .bounded ⟨50, some 10⟩ (some ⟨200, some 100⟩)

private def expiredEnclosing : Wait := .bounded ⟨50, some 60⟩ (some ⟨200, some 100⟩)

-- A timely shutdown notice leaves a bounded wait pending (equality
-- included); cancel, terminal failure, peer loss and expiry still end it; idle observes it.
#guard advance liveEnclosing .shutdown == .pending

#guard advance (.bounded ⟨10, some 10⟩ none) .shutdown == .pending

#guard advance expiredEnclosing .shutdown == .expired

#guard advance (.bounded ⟨10, none⟩ none) .shutdown == .expired

#guard advance .idle .shutdown == .cancelled

#guard settle (settle .pending liveEnclosing .shutdown) liveEnclosing .cancel == .cancelled

#guard settle (settle .pending liveEnclosing .shutdown) liveEnclosing .sendFailure == .failed

#guard settle (settle .pending liveEnclosing .shutdown) liveEnclosing .peerLoss == .reportedLoss

#guard settle (settle .pending liveEnclosing .shutdown) liveEnclosing .accepted == .success

#guard settle (settle .pending liveEnclosing .shutdown) expiredEnclosing .wake == .expired

#guard settleNested .pending liveEnclosing .expired == .failed

#guard settleNested .pending liveEnclosing .cancelled == .cancelled

#guard settleNested .pending liveEnclosing .success == .pending

#guard settleNested .pending expiredEnclosing .expired == .expired

#guard settleNested .cancelled liveEnclosing .success == .cancelled

#guard settleNested .expired liveEnclosing .expired == .expired

-- Padding-only differences never cause `readField` to fail.
private def padLayout : Layout := .field "val" 0 2 2 (.scalar .u16 1 2)

private def padIdent : Identity := ⟨"PadU16", 4, 2, padLayout, "le64", true⟩

private def padAgr : Agreement :=
  ⟨"r", padIdent, padIdent, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩,
    .direct ⟨some 2, 2, true, 2⟩, none, none⟩

private def padSrc : RawSource := ⟨"pub.example", 1, 1, 1, 0x8001⟩

private def padFrame (p0 p1 : Octet) : Frame :=
  ⟨⟨[11, 0, p0, p1], padSrc, none, 0xf0e2, true⟩, 64, 4,
    some ⟨padIdent, 1, none⟩, 7, 4, true, .owned⟩

private def padLoanA := (borrow .plain padAgr (padFrame 0x00 0x00) .idle).loan

private def padLoanB := (borrow .plain padAgr (padFrame 0xAA 0x55) .idle).loan

#guard padLoanA.isSome && padLoanB.isSome

#guard (padLoanA.bind fun (vA, _) => padLoanB.bind fun (_, lB) =>
  readField vA lB ["val"] 0) == some ⟨.u16, 11⟩

#guard (padLoanB.bind fun (vB, _) => padLoanA.bind fun (_, lA) =>
  readField vB lA ["val"] 0) == some ⟨.u16, 11⟩

-- `borrow` threads response age (`created=10, ttl=9` at `wall=20, D=20`).
private def ageKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩

private def ageSrc : RawSource := ⟨"srv.example", 1, 1, 1, 1⟩

private def agePlan : Plan := ⟨ageKey, [⟨"srv", ageSrc, ageKey, .unconfigured⟩], .unconfigured⟩

private def ageClient : Rpc.Client :=
  { tenure := ⟨1, 42, 0⟩, plan := agePlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }

private def ageFrame : Frame :=
  ⟨⟨List.replicate 52 0, ageSrc, none, 0xf0e2, true⟩, 64, 52,
    some ⟨padIdent, 1, none⟩, 1, 52, true, .owned⟩

private def agedAcq :=
  borrow (.reply ageClient ⟨1, 42, 0⟩) padAgr ageFrame
    (.bounded ⟨10, some 10⟩ (some ⟨20, some 20⟩)) (some 10) (some 9)

#guard agedAcq.loan.isNone

#guard match agedAcq.report.outcome with | .error .responseAge => true | _ => false

#guard agedAcq.report.client.map (·.call.openCall) == some true

#guard agedAcq.report.client.bind Rpc.Update.timeout == none

-- A mismatched built layout fails both `prepareRoute` and `writeOnce`.
private def badBuiltIdent : Identity := {padIdent with size := 8}

private def badSetupAgr : Agreement := {padAgr with built := badBuiltIdent}

#guard (prepareRoute badSetupAgr 0 .zeroCopy).toOption.isNone

#guard (writeOnce (.granted .zeroCopy 4) badSetupAgr 0 [11, 0, 0, 0]).isNone

#guard (prepareRoute padAgr 0 .zeroCopy).toOption.isSome

#guard (writeOnce (.granted .zeroCopy 4) padAgr 0 [11, 0, 0, 0]).bind transmit == some (.sent 0)

-- The arrival is judged before any copy; a copy-route image is
-- made only after the pre-copy admission and is never replaced by caller bytes.
private def u16Ident : Identity := ⟨"U16", 2, 2, .field "val" 0 2 2 (.scalar .u16 1 2), "le", true⟩

private def u16Agr (p : Path) : Agreement :=
  ⟨"r", u16Ident, u16Ident, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, p, none, none⟩

private def copyA : Agreement := u16Agr (.copy 1024 64 true true)

private def directA : Agreement := u16Agr (.direct ⟨some 2, 2, true, 2⟩)

private def u16Frame (bs : Bytes) (gen : Nat := 7) (w : Option Writer := some ⟨u16Ident, 1, none⟩) :
    Frame :=
  ⟨⟨bs, padSrc, none, 0xf0e2, true⟩, 64, 64, w, gen, bs.length, true, .owned⟩

private def copyAcq := borrow .plain copyA (u16Frame [7, 0]) .idle

-- A valid copy acquisition reads 7 from its single private image, one payload copy, no staging.
#guard (copyAcq.loan.bind fun (v, l) => readField v l ["val"] 0) == some ⟨.u16, 7⟩

#guard copyAcq.copies == [2] && copyAcq.staging == [] && copyAcq.image.isSome

-- Mutating the shared source afterwards changes nothing read through the retained lease.
#guard ((borrow .plain copyA (u16Frame [99, 0]) .idle).loan.bind fun (vMut, _) =>
  copyAcq.loan.bind fun (_, l) => readField vMut l ["val"] 0) == some ⟨.u16, 7⟩

-- A short (one-byte) arrival is refused before any copy, and no caller can substitute bytes.
#guard (borrow .plain copyA (u16Frame [99]) .idle).loan.isNone

#guard (borrow .plain copyA (u16Frame [99]) .idle).copies == []

#guard (borrow .plain copyA (u16Frame [99]) .idle).image.isNone

-- A direct lease holds exactly the arrival bytes; no image, no copy.
#guard ((borrow .plain directA (u16Frame [7, 0]) .idle).loan.any fun (_, l) => l.bytes == [7, 0])

#guard (borrow .plain directA (u16Frame [7, 0]) .idle).copies == []

#guard (borrow .plain directA (u16Frame [7, 0]) .idle).image.isNone

-- A lease of another storage generation reads nothing.
#guard ((borrow .plain copyA (u16Frame [7, 0] 8) .idle).loan.bind fun (vOther, _) =>
  copyAcq.loan.bind fun (_, l) => readField vOther l ["val"] 0) == none

-- Wrong writer generation and missing writer: refused before any copy.
#guard (borrow .plain copyA (u16Frame [7, 0] 7 (some ⟨u16Ident, 2, none⟩)) .idle).loan.isNone

#guard (borrow .plain copyA (u16Frame [7, 0] 7 (some ⟨u16Ident, 2, none⟩)) .idle).copies == []

#guard match (borrow .plain copyA (u16Frame [7, 0] 7 none) .idle).report.outcome with
  | .error .writer => true
  | _ => false

#guard (borrow .plain copyA (u16Frame [7, 0] 7 none) .idle).copies == []

-- A protected `A = 2` route refuses forwarding address 1 even under transport
-- alignment 1, accepts aligned address 2, and keeps the transport-specific failures.
private def protU16 : Agreement :=
  { directA with release := some ⟨u16Ident, 0xf0e2, [⟨0, 2⟩], "e2e-native-v1"⟩ }

#guard setup protU16 48 == none

#guard (prepareRoute protU16 48 (.forwarding 1 1 true)).toOption.isNone

#guard (prepareRoute protU16 48 (.forwarding 2 1 true)).toOption.isSome

#guard (prepareRoute protU16 48 (.forwarding 2 4 true)).toOption.isNone

#guard (prepareRoute protU16 48 (.forwarding 2 2 false)).toOption.isNone

#guard (prepareRoute protU16 48 (.forwarding 2 0 true)).toOption.isNone

#guard (writeOnce (.granted (.forwarding 1 1 true) 50) protU16 48 (List.replicate 50 0)).isNone

#guard ((writeOnce (.granted (.forwarding 2 1 true) 50) protU16 48 (List.replicate 50 0)).bind
  transmit) == some (.sent 1)

-- Unprotected forwarding keeps the transport-only rule.
#guard (prepareRoute directA 0 (.forwarding 1 1 true)).toOption.isSome

-- Late and failed observations apply even when the inner operation succeeds or stays pending.
#guard [Progress.pending, .success].all fun p =>
  settleNested .pending expiredEnclosing p == .expired &&
  settleNested .pending (.bounded ⟨10,some 10⟩ (some ⟨20,none⟩)) p == .expired &&
  settleNested .success expiredEnclosing p == .success &&
  settleNested .pending (.bounded ⟨10,some 10⟩ none) p == .pending

-- SL8. Only trust varies across these direct views of the same aligned, initialized Value.
private def directRead (t : Trust) : Option Word :=
  (borrow .plain (u16Agr (.direct t)) (u16Frame [7,0]) .idle).loan.bind fun (v,l) =>
    readField v l ["val"] 0

#guard directRead ⟨some 2,2,true,2⟩ == some ⟨.u16,7⟩

#guard directRead ⟨some 3,2,true,2⟩ == some ⟨.u16,7⟩

#guard directRead ⟨some 3,2,false,1⟩ == some ⟨.u16,7⟩

#guard (directRead ⟨some 1,2,false,2⟩).isNone

#guard (directRead ⟨none,2,false,2⟩).isNone

#guard (directRead ⟨some 3,2,true,1⟩).isNone

#guard (directRead ⟨some 2,2,true,3⟩).isNone

-- Shared records must fit. The copy mechanism tolerates racing writers, a direct view cannot.
private def racingRead (a : Agreement) (size : Nat) : Option Word := do
  let records ← acquireRecords size ⟨0,8⟩ ⟨8,24⟩ true true
  let f := {u16Frame [7,0] with exclusive := false, records}
  let (v,l) ← (borrow .plain a f .idle).loan
  readField v l ["val"] 0

#guard (racingRead directA 32).isNone && racingRead copyA 32 == some ⟨.u16,7⟩

#guard (racingRead copyA 31).isNone

#guard (borrow .plain copyA {u16Frame [7,0] with base := 1024} .idle).image.isNone

#guard (borrow .plain copyA {u16Frame [7,0] with initialized := 1} .idle).image.isNone

#guard copyAcq.loan.any fun (v,l) =>
  let d := release l false
  let done := release d true
  d.owner == .deferred && (readField v d ["val"] 0).isNone && release d false == d &&
    done.owner == .returned && release done false == done && release done true == done &&
    (readField v done ["val"] 0).isNone

private def writerRefusal (w : Option Writer) : Bool :=
  let acq := borrow .plain copyA (u16Frame [7,0] 7 w) .idle
  let counts := fun (_ : String) => 6
  match acq.report.outcome, acq.report.plainWriter with
  | .error .writer, some d =>
    d.route == copyA.route && d.post counts copyA.route == 7 && d.post counts "other" == 6 &&
    d.owner == .deferred && acq.report.charge.isNone && acq.image.isNone &&
    acq.copies.isEmpty && acq.loan.isNone
  | _, _ => false

#guard writerRefusal none

#guard writerRefusal (some ⟨{u16Ident with abi := "other"},1,none⟩)

#guard writerRefusal (some ⟨{u16Ident with typeID := "other"},1,none⟩)

#guard writerRefusal (some ⟨{u16Ident with typeID := "other", abi := "other"},1,none⟩)

private def copyResponse := {protU16 with path := copyA.path}

private def emptyResponse : Agreement :=
  let i : Identity := ⟨"Empty",0,16,.empty,"le",true⟩
  { copyResponse with
    expected := i, built := i,
    release := some ⟨i,0xf0e2,[],"e2e-native-v1"⟩ }

private def replyRow (result kind : Nat) : Reply :=
  ⟨(deriveID ageKey ageSrc).getD 0,1,⟨0,1⟩,result,if result = 0 then .ok else .aborted,kind⟩

private def threeRows := [replyRow 1 0, replyRow 2 4, replyRow 3 5]

private def liveReply := Mode.reply ageClient ageClient.tenure

private def atDeadline : Wait := .bounded ⟨9,some 9⟩ (some ⟨20,some 20⟩)

private def replyFrame (a : Agreement) (r : Reply) (body : Option Bytes) : Frame :=
  let bs := (emitReply a r body).toOption.getD []
  let writer := if body.isSome then some (Writer.mk a.expected 1 none) else none
  ⟨⟨bs, ageSrc, some (Int32.ofNat r.status.toNat), a.encoding, true⟩,
    65, 64, writer, 7, bs.length, false, .owned⟩

private def headerRoundTrip (a : Agreement) (r : Reply) : Bool :=
  let f := replyFrame a r none
  let path := Transport.forwarding 16 1 true
  let acq := borrow liveReply a f atDeadline
  let maxSize := extent a 48
  let shape := if r.result = 1 then Shape.failed else
    if r.result = 2 then .finalControl else .advisoryControl
  let wr := writeOnce (.granted path maxSize) a 48 f.packet.bytes
  (prepareRoute a 48 path).isOk && f.packet.bytes.length == 48 &&
    wr == some (.initialized path f.packet.bytes ⟨.headerOnly, List.range 48, [], []⟩) &&
    wr.bind transmit == some (.sent 1) && acq.report.outcome.toOption == some shape &&
    acq.report.charge.isNone && acq.report.plainWriter.isNone && acq.loan.isNone &&
    acq.image.isSome && acq.staging ++ acq.copies == [48]

#guard extent copyResponse 48 == 50 && threeRows.all (headerRoundTrip copyResponse)

#guard extent emptyResponse 48 == 48 && threeRows.all (headerRoundTrip emptyResponse)

#guard setup copyResponse 1 == some ⟨"r", "U16", .header⟩

#guard !(prepareRoute copyResponse 1 (.forwarding 2 1 true)).isOk

#guard (writeOnce (.granted (.forwarding 2 1 true) 4) copyResponse 1 [0,0,7,0]).isNone

#guard (writeOnce (.granted .owned 48) copyResponse 48
  (replyFrame copyResponse (replyRow 1 0) none).packet.bytes).isNone

#guard (writeOnce (.granted .owned 50) copyResponse 48
  ((replyFrame copyResponse (replyRow 1 0) none).packet.bytes.set 29 4)).isNone

private def alignedReply : Agreement :=
  let i : Identity := ⟨"Padded",8,4,.pair (.field "a" 0 1 1 (.scalar .u8 1 1))
    (.field "b" 4 4 4 (.scalar .u32 1 4)),"le",true⟩
  {copyResponse with
    expected := i,built := i,
    release := some ⟨i,0xf0e2,[⟨0,1⟩,⟨4,4⟩],"e2e-native-v1"⟩}

private def inspectFixture (a : Agreement) (f : Frame) :=
  let n := (deriveID ageKey ageSrc).getD 0
  Replay.Checked.inspectReply (.native ⟨a,ageClient,ageClient.tenure,f,⟨9,some 9⟩⟩)
    ⟨n,[n]⟩ ⟨1,⟨0,1⟩,f.packet.outer⟩ f.packet.bytes 7 7 20 20 false

private def paddedFrame := replyFrame alignedReply (replyRow 0 0) (some [1,0,0,0,2,3,4,5])

#guard inspectFixture alignedReply paddedFrame == some (0,some [1,0,0,0,2,3,4,5])

#guard inspectFixture alignedReply
  {paddedFrame with packet.bytes := paddedFrame.packet.bytes.set 50 123} ==
    some (0,some [1,0,0,0,2,3,4,5])

#guard let bs := paddedFrame.packet.bytes
       let bad := bs.take 40 ++ writeBE 8 (crc (bs.take 40 ++ bs.drop 48)).toNat ++ bs.drop 48
       inspectFixture alignedReply {paddedFrame with packet.bytes := bad} == none

#guard inspectFixture emptyResponse (replyFrame emptyResponse (replyRow 0 0) (some [])) ==
  some (0,some [])

#guard threeRows.all fun r =>
  inspectFixture emptyResponse (replyFrame emptyResponse r none) == some (r.result,none)

private def validResponse := replyFrame copyResponse (replyRow 0 0) (some [7,0])

private def validTie := replyFrame emptyResponse (replyRow 0 0) (some [])

#guard [validResponse, validTie].all fun f =>
  let a := if f.packet.bytes.length == 48 then emptyResponse else copyResponse
  let wr := writeOnce (.granted .owned (extent a 48)) a 48 f.packet.bytes
  (wr.any fun tx => match tx with
    | .initialized _ bs part => part.branch == .value && bs.length == extent a 48
    | _ => false) && wr.bind transmit == some (.sent 1) &&
  (borrow liveReply a f atDeadline).loan.isSome

#guard ((borrow liveReply copyResponse validResponse atDeadline).loan.bind fun (v,l) =>
  readField v l ["val"] 0) == some ⟨.u16,7⟩

private def badIdentifier (a : Agreement) (f : Frame) : Bool :=
  [ {f.packet with encoding := a.encoding + 1}, {f.packet with present := false} ].all fun p =>
    let acq := borrow liveReply a {f with packet := p} atDeadline
    acq.image.isNone && acq.loan.isNone && acq.staging.isEmpty && acq.copies.isEmpty &&
      acq.report.charge == some (Rpc.debit ageKey .unprotected)

#guard badIdentifier copyResponse validResponse && badIdentifier emptyResponse validTie

#guard [copyResponse, emptyResponse].all fun a =>
  threeRows.all fun r => badIdentifier a (replyFrame a r none)

-- Distinguish an acquired writer failure from a private header tie and a later CRC failure.
#guard (let acq := borrow liveReply copyResponse {validResponse with writer := none} atDeadline
  acq.report.charge == some (Rpc.debit ageKey .writer) && acq.report.plainWriter.isNone &&
    acq.image.isNone && acq.copies.isEmpty && acq.loan.isNone)

#guard (let acq := borrow liveReply emptyResponse {validTie with writer := none} atDeadline
  acq.report.charge == some (Rpc.debit ageKey .writer) && acq.report.plainWriter.isNone &&
    acq.staging == [48] && acq.copies.isEmpty && acq.loan.isNone)

#guard (let f := validResponse
  let torn := {f with packet := {f.packet with bytes := f.packet.bytes.set 48 8}}
  let acq := borrow liveReply copyResponse torn atDeadline
  acq.report.charge == some (Rpc.debit ageKey (.wire .corrupt)) && acq.copies == [50] &&
    acq.loan.isNone)

namespace W0DPadding

/-- A 32-bit `reading` at offset 4 of an 8-byte value: bytes 0 to 3 are padding. -/
private def padIdent : Identity :=
  ⟨"Pad", 8, 4, .field "reading" 4 4 4 (.scalar .u32 1 4), "abi", true⟩

private def padAgr : Agreement :=
  ⟨"pad", padIdent, padIdent, 0xf0e2, none, 1, ⟨some 0xf0e2, []⟩, .copy 1024 64 true true,
    none, none⟩

/-- NP1 regression: two images differing only in their four padding bytes compare equal,
although their raw bytes differ; a change to the readable field or the length compares
unequal. -/
theorem padding_only_regression :
    sameReadable .plain padAgr [9, 0, 0, 0, 1, 2, 3, 4] [0xff, 0xff, 0xff, 0xff, 1, 2, 3, 4] =
      true ∧
    ([9, 0, 0, 0, 1, 2, 3, 4] : Bytes) ≠ [0xff, 0xff, 0xff, 0xff, 1, 2, 3, 4] ∧
    sameReadable .plain padAgr [9, 0, 0, 0, 1, 2, 3, 4] [9, 0, 0, 0, 1, 2, 3, 5] = false ∧
    sameReadable .plain padAgr [9, 0, 0, 0, 1, 2, 3, 4] [9, 0, 0, 0, 1, 2, 3, 4, 0] = false := by
  decide +kernel

end W0DPadding

#guard rangesOverlap (0x1000, 0) (0x1000, 0) &&
  rangesOverlap (0x1000, 0) (0x1000, 8) &&
  !rangesOverlap (0x1000, 0) (0x1001, 0) &&
  !rangesOverlap (0x1000, 4) (0x1004, 0)

namespace Checked
open E2E

private def members : List Member := [⟨"x",.u8,1⟩,⟨"wide",.u64,1⟩]

#guard expandFields 99 4 members 0 [] ==
  some ([⟨["x"],.u8,⟨0,1⟩⟩,⟨["wide"],.u64,⟨4,8⟩⟩],12)

#guard (expandFields 99 8 members 0 []).map Prod.snd == some 16

#guard expandFields 99 4 [⟨"x",.u8,1⟩,⟨"r#x",.u8,1⟩] 0 [] == none

#guard memberName "r#gen" == some "gen" && memberName "x.y" == none

#guard !rangeOK 255 256 0 0 && rangeOK 255 255 1 1

#guard !copyOK 255 254 4 4 4 4 4 && !copyOK 255 4 254 4 4 4 1

#guard copyOK 255 4 8 4 4 4 4 && !copyOK 255 4 7 4 4 4 1

#guard branchFor (some .request) 48 (List.replicate 48 0) == none

#guard branchFor none 0 [] == some .value

#guard memberName "expect" == some "expect" && memberName "aé" == none

#guard memberName "'a" == none && memberName "a#" == none

end Checked

end Native

end Wires

end UPProtocol
