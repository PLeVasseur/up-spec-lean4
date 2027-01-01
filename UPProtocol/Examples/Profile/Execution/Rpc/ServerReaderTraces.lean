-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Bounded serialized reader traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering checked bounded-reader debits, snapshot reader guards,
and crossed-reader refusal behavior inside and beyond inner input bounds.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Examples.Profile.Execution.Rpc.Common

section ServerTraces
open UPProtocol.Wires

set_option maxRecDepth 9000 in
private def oneOctet (alloc : Bool) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let f : Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  {rpcBytes .request 64 128 alloc with inner := Serialized.bytesContractUpTo f 1}

set_option maxRecDepth 9000 in
private def readerRefusal (body : UPProtocol.Wires.Bytes) (available : Bool)
    (why : UPProtocol.Wires.Rpc.Failure) (cause : ServerRefusalCause) : Bool :=
  let d := oneOctet true
  let m := server .record (.serialized d)
  let bs := requestBytes rId body
  let req := {srv with protection := none, payload := some (.serialized d.outer bs available)}
  let first := acceptAt m req
  let retry := acceptAt first {srv with id := 17} 106
  m.receiver.any fun rx =>
    let j := UPProtocol.Profile.Wires.Serialized.receiveValueBoundedChecked d rx.current
      ⟨rawFields pSrc,bs,true,true⟩ d.outer true available
    let q := screenServer (some 105) m.receiver m.plain req
    (match j.readback with | some (.error e) => e == why | _ => false) &&
    j.charge.map (·.cause) == some why && j.charge.map (·.counter) == some (.element why) &&
    q.decision == ⟨.decodeFailed,some cause,.invalidArgument⟩ &&
    first.ingress.totalServerRefusals == 1 && first.ingress.serverDecodeRefusals == 1 &&
    first.ingress.serverInvalidInput == (if cause == .invalidInput then 1 else 0) &&
    first.ingress.serverAllocationFailed == (if cause == .allocationFailed then 1 else 0) &&
    first.routeFaults pMeth (.server cause) == 1 &&
    first.routeFaults pMeth (.server .decode) == 0 &&
    first.dispatched.isEmpty && first.returns.charged == [(0,.server pMeth req.id)] &&
    first.serverAnswers.map ServerAnswer.tag == [some rTag] &&
    first.serverAnswers.map (·.response.code) == [some 3] &&
    retry.serverAnswers.map ServerAnswer.wireRefusal == [none,some (.advisory,.repeated)]

set_option maxRecDepth 9000 in
/-- At a fresh stamp, a malformed input wins even if the storage site is unavailable.
Every run agrees with the checked bounded receipt, returns one owner and refuses a retry as
repeated. -/
theorem checked_reader_debits :
    readerRefusal [42,43] true .invalidInput .invalidInput = true ∧
    readerRefusal [42] false .allocationFailed .allocationFailed = true ∧
    readerRefusal [42,43] false .invalidInput .invalidInput = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private def snapshotRead (body : UPProtocol.Wires.Bytes) (available : Bool)
    (expected : ServerDecision) : Bool :=
  let d := oneOctet false
  let m := server .record (.serialized d)
  let bs := requestBytes rId body
  let p := Payload.serialized d.outer bs available
  m.receiver.any fun rx =>
    let x := rx.snapshot ⟨rId,[rId,altId]⟩
    let req := {srv with protection := some x, payload := some p}
    let check := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      let input := UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨rawFields pSrc,bs,true,true⟩ d.outer true available
      checkedReplyState rx.responder rx.current input req (some 105)
    let q := screenServer (some 105) m.receiver m.plain req
    let actual := acceptAt m req
    requestWire x p == .ok && serverCheck (some 105) req == expected &&
    q.decision == expected && check d == some (saveReply req) &&
    (if expected.verdict == .admitted then actual.dispatched == [0] &&
       (check {d with inner.decode := fun _ => none}).isNone
     else actual.dispatched.isEmpty && actual.ingress.serverInvalidInput == 1 &&
       (check (rpcBytes .request 64 128)).isNone &&
       check {d with inner.decode := fun _ => some [1]} == check d)

set_option maxRecDepth 9000 in
/-- Storage availability cannot override a type limit or reject a nonallocating read.
An unbounded decoder cannot authorize the over-bound image. Beyond the inner input bound the
checked receive never consults a decoder, so a relabeled, always-successful decoder reaches
exactly the installed `.invalidInput` refusal and cannot authorize it either. On the in-bound
image a relabeled decoder that disagrees with the installed reader is refused by the snapshot
guard. -/
theorem snapshot_checked_reader :
    snapshotRead [1,2] true ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ = true ∧
    snapshotRead [1] false ⟨.admitted,none,.silent⟩ = true ∧
    serverCheck (some 105) {plainSrv with payload := some (.serialized 0 [1] false)} =
      ⟨.decodeFailed,some .decode,.invalidArgument⟩ := by decide +kernel

set_option maxRecDepth 9000 in
/-- Equal descriptor fields and equal InvalidArgument rows still leave distinct causes on an
in-bound image. The installed reader accepts the octet and then lacks storage. A relabeled reader
rejects it before allocation, so the snapshot guard refuses the relabeled observation. -/
theorem crossed_reader_same_row :
    let d := oneOctet true
    let other := {d with inner.decode := fun _ => none}
    let bs := requestBytes rId [1]
    let p := Payload.serialized d.outer bs false
    let src := rawFields pSrc
    let obs := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨src,bs,true,true⟩ d.outer true false
    ((server .record (.serialized d)).receiver.any fun rx =>
      let x := rx.snapshot ⟨rId,[rId,altId]⟩
      let req := {srv with protection := some x, payload := some p}
      let check := fun k => checkedReplyState rx.responder rx.current (obs k) req (some 105)
      sameInput src x.wire p (obs other) &&
      boundedRead rx.current (obs d) ==
        some ⟨.decodeFailed,some .allocationFailed,.invalidArgument⟩ &&
      boundedRead rx.current (obs other) ==
        some ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ &&
      check d == some (saveReply req) && (check other).isNone) = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- Companion: beyond the inner input bound the installed reader and a relabeled,
always-successful reader read back the same `.invalidInput` refusal, so the snapshot guard
admits both observations with the same saved reply and neither decoder is consulted. -/
theorem crossed_reader_over_bound_same_refusal :
    let d := oneOctet true
    let other := {d with inner.decode := fun _ => some [1]}
    let bs := requestBytes rId [1,2]
    let p := Payload.serialized d.outer bs false
    let src := rawFields pSrc
    let obs := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨src,bs,true,true⟩ d.outer true false
    ((server .record (.serialized d)).receiver.any fun rx =>
      let x := rx.snapshot ⟨rId,[rId,altId]⟩
      let req := {srv with protection := some x, payload := some p}
      let check := fun k => checkedReplyState rx.responder rx.current (obs k) req (some 105)
      sameInput src x.wire p (obs other) &&
      boundedRead rx.current (obs d) == some ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ &&
      boundedRead rx.current (obs other) == boundedRead rx.current (obs d) &&
      check d == some (saveReply req) && check other == check d) = true := by decide +kernel

end ServerTraces

end Rpc

end Execution

end Profile

end UPProtocol
