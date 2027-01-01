-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Native-wire client and server traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering native shape/agreement checks, value evidence gates,
server native agreement, preflight-before-replay ordering, physical containment, and plain native
endpoints.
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

private theorem agreement_ok : Native.setup agreement 48 = none := agreementOkWitness.down

set_option maxRecDepth 9000 in
/-- RN9. At H=48, A=8, N=16 the two permitted extents are 48 and 64.
The first failed check on each copy wins its debit. Expiry reports the second failure. -/
theorem shape_agreement_then_expiry :
    let first := sendTo nativeCall (nativeEv (image pMeth (List.replicate 56 0) false))
    let next := sendTo first (nativeEv (image pMeth (List.replicate 64 0) false)) 103
    let seen := stepProfile next (.both 111) (.act 0 0 .observe)
    (first.slots 0).bind ProfileSlot.lastOrdinary = some (.payload (.native .shape)) ∧
    next.ingress.nativeShape = 1 ∧ next.ingress.nativeAgreement = 1 ∧
    next.routeFaults pMeth (.client .nativeShape) = 1 ∧
    next.routeFaults pMeth (.client .nativeAgreement) = 1 ∧
    next.ingress.totalClientRefusals = 2 ∧ next.ingress.wireCorrupt = 0 ∧
    next.ingress.unprotectedResponses = 0 ∧ pOutcome next = none ∧
    (seen.slots 0).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload (.native .agreement)))) := by
  decide +kernel

set_option maxRecDepth 9000 in
/-- The missing Value check is post-wire and counts as shape, never E2E. -/
theorem unchecked_value_stays_open :
    let bytes := pReply 0 0 0 valueBody
    let failed := sendTo nativeCall (nativeEv (image pMeth bytes true {}))
    let success := sendTo failed (nativeEv (image pMeth bytes true)) 103
    pOutcome failed = none ∧ failed.ingress.nativeShape = 1 ∧
    failed.ingress.totalClientRefusals = 1 ∧
    (failed.slots 0).bind ProfileSlot.lastOrdinary = some (.payload (.native .unchecked)) ∧
    pOutcome success = some (.delivered { code := 0, bytes := some (innerBytes valueBody) }) := by
  decide +kernel

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Sender in
private theorem screen_success (rx : Receiver) (req : ServerRequest) (n : Numbers)
    (p : Payload) (input : RequestInput)
    (obs : rx.codec.input req.source p = some input)
    (matchRole : corresponding rx.responder rx.current.table.plan.key = true)
    (verified : screenRequest rx.current input = some (p.bytes,none)) :
    (screenWire rx req n p).decision.cause = none := by
  obtain ⟨tag,ht,hb,hr⟩ : ∃ tag, checkRequest rx.responder rx.current input = some tag ∧
      tag.val = p.bytes ∧ tag.required = none := by
    unfold checkRequest
    rw [dite_eq_left matchRole]
    split
    · rename_i b row h
      rw [verified] at h
      cases h
      exact ⟨_,rfl,rfl,rfl⟩
    · rename_i h
      rw [verified] at h
      cases h
  simp [screenWire,obs,ht,hb,hr,mandated,matchesRow]

set_option maxRecDepth 9000 in
private def goodFrame : Native.Frame :=
  let bs := requestBytes rId valueBody
  { packet := ⟨bs,rawFields pSrc,some 0,0xf002,true⟩, base := 8, capacity := 64
    writer := some { identity := layout, generation := 7 }
    generation := 7, initialized := bs.length, exclusive := true, records := .owned }

set_option maxRecDepth 9000 in
private def activeNative : Receiver :=
  { (startReceiver nativeCodec true).get (by decide +kernel) with codec := nativeCodec }

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Native UPProtocol.Profile.Wires.Sender in
private theorem native_ok :
    let p := Payload.native goodFrame completeChecks
    let input := RequestInput.native context19 agreement goodFrame (fun _ => true) .stable []
    screenRequest activeNative.current input = some (p.bytes,none) := by
  have enabled : setupNativeProfile context19 agreement 48 = none := by
    rw [setupNativeProfile,agreement_ok]
    decide +kernel
  have kind : activeNative.current.table.plan.key.kind = .request := by decide +kernel
  let p := Payload.native goodFrame completeChecks
  let input := RequestInput.native context19 agreement goodFrame (fun _ => true) .stable []
  have ok : (match screenRequest activeNative.current input with
      | some (bs,none) => bs == p.bytes
      | _ => false) = true := by
    simp only [input,screenRequest,transition,admitFrame,precheck,ProfileMode.core,
      UPProtocol.Wires.Native.header,kind,ite_true,enabled]
    decide +kernel
  split at ok
  · rename_i bs he
    change screenRequest activeNative.current input = some (p.bytes,none)
    rw [he]
    rw [beq_iff_eq.mp ok]
  · contradiction

set_option maxRecDepth 9000 in
private theorem good_native (req : ServerRequest)
    (hsrc : req.source = pSrc) (hm : req.method = pMeth)
    (hp : req.payload = some (.native goodFrame completeChecks)) :
    (screenProtected activeNative req).decision.cause = none := by
  have hrole : activeNative.responder.role.sender = rawFields pMeth := by decide +kernel
  have hn : bindSource activeNative.current.table.plan (rawFields pSrc) =
      .bound ⟨rId,[rId,altId]⟩ := by decide +kernel
  have hpre : serverPreflight (activeNative.snapshot ⟨rId,[rId,altId]⟩)
      pSrc (.native goodFrame completeChecks) = none := by decide +kernel
  have henc : activeNative.codec.composition.encoding =
      (Payload.native goodFrame completeChecks).encoding := by decide +kernel
  have success := screen_success activeNative req ⟨rId,[rId,altId]⟩
    (.native goodFrame completeChecks) _ rfl (by decide +kernel) native_ok
  have hf : req.payload.filter Payload.present = some (.native goodFrame completeChecks) := by
    rw [hp]; rfl
  simp [screenProtected,hsrc,hm,hrole,hn,hf,henc,hpre,success]

set_option maxRecDepth 9000 in
/-- An unestablished native writer stops before replay. The same stamp with complete
checks then dispatches from the still-fresh checked table. -/
theorem server_native_agreement :
    let bad := { srv with
      protection := some xNative
      payload := some (image pSrc (requestBytes rId valueBody) false) }
    let good := { bad with payload := some (.native goodFrame completeChecks) }
    let m := acceptAt { method := some (pMeth,.record), receiver := some activeNative } bad
    let accepted := acceptAt m good
    m.ingress.serverNativeAgreement = 1 ∧ m.ingress.totalServerRefusals = 1 ∧
    m.serverAnswers = [] ∧ m.dispatched = [] ∧ accepted.dispatched = [0] := by
  intro bad good m accepted
  have result : m.ingress.serverNativeAgreement = 1 ∧
      m.ingress.totalServerRefusals = 1 ∧ m.serverAnswers = [] ∧ m.dispatched = [] ∧
      m.method = some (pMeth,.record) ∧ m.handler.isSome = false ∧
      m.receiver = some activeNative := by
    have hrole : activeNative.responder.role.sender = rawFields pMeth := by decide +kernel
    have hn : bindSource activeNative.current.table.plan (rawFields pSrc) =
        .bound ⟨rId,[rId,altId]⟩ := by decide +kernel
    have hpre : serverPreflight (activeNative.snapshot ⟨rId,[rId,altId]⟩) pSrc
        (image pSrc (requestBytes rId valueBody) false) = some .nativeAgreement := by
      decide +kernel
    have henc : activeNative.codec.composition.encoding =
        (image pSrc (requestBytes rId valueBody) false).encoding := by decide +kernel
    have hf : bad.payload.filter Payload.present =
        some (image pSrc (requestBytes rId valueBody) false) := rfl
    have hsrc : bad.source = pSrc := rfl
    have hmeth : bad.method = pMeth := rfl
    have hstart : bad.createdAt = 100 := rfl
    have httl : bad.ttl = 10 := rfl
    have hmem : activeNative.admitsSource pSrc = true := by decide +kernel
    simp [m,acceptAt,stepProfile,ClockSample.both,ClockSample.normalize,closeAllDue,
      serverAdmitChecked,capacityDrop,
      serverAdmit,screenServer,requestTimeCheck,hmem,screenProtected,hmeth,hsrc,hstart,httl,
      hrole,hn,hf,henc,hpre,earlyScreen,refuseRequest,IngressCounters.recordServerRefusal,
      IngressCounters.totalServerRefusals, IngressCounters.serverDecodeRefusals]
  obtain ⟨ha,hb,hc,hd,hm,hh,hs⟩ := result
  refine ⟨ha,hb,hc,hd,?_⟩
  have start : good.createdAt = 100 := rfl
  have ttl : good.ttl = 10 := rfl
  have meth : good.method = pMeth := rfl
  have id : good.id = 0 := rfl
  have ok := good_native good rfl rfl rfl
  have src : good.source = pSrc := rfl
  have hmem : activeNative.admitsSource pSrc = true := by decide +kernel
  simp [accepted,acceptAt,stepProfile,ClockSample.both,ClockSample.normalize,closeAllDue,
    serverAdmitChecked,capacityDrop,
    serverAdmit,hm,meth,hs,screenServer,requestTimeCheck,src,hmem,ttl,start,ok,hh,hd,id]

set_option maxRecDepth 9000 in
/-- Incomplete preflight evidence is silent even with a damaged CRC or a held sender.
There is one refusal, one owner submission and no competing debit. -/
theorem native_request_before_replay :
    let bad := { completeChecks with addressChecked := false }
    let run := fun held bytes =>
      let p := image pSrc bytes true bad
      let req := { srv with
        protection := some xNative, payload := some p }
      let t := acceptAt (server .record nativeCodec true false held) req
      t.ingress.serverNativeShape == 1 && t.ingress.totalServerRefusals == 1 &&
        t.routeFaults pMeth (.server .nativeShape) == 1 && t.serverAnswers.isEmpty &&
        t.dispatched.isEmpty && t.returns.charged == [(0,.server pMeth 0)]
    let bs := requestBytes rId valueBody
    let damaged := List.replicate 64 0
    run false bs = true ∧ run true bs = true ∧
    run false damaged = true ∧ run true damaged = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- Acquired records consume the first 16 bytes. The 64-byte image cannot fit the
64-byte allocation. A valid CRC, broken CRC and a range crossing all stop at shape. -/
theorem native_physical_containment :
    let frame := fun src bs =>
      ({ packet := ⟨bs,rawFields src,some 0,0xf002,true⟩, base := 64, capacity := 64
         writer := some ⟨layout,7,none⟩, generation := 7, initialized := 64, exclusive := true
         records := .acquired 64 ⟨0,4⟩ ⟨4,12⟩ true true rfl (by decide) } : Native.Frame)
    let f := frame pMeth (pReply 0 0 0 valueBody)
    let broken := { f with packet.bytes := List.replicate 64 0 }
    let outside := { f with records := .owned, base := 4040 }
    let tr := sendTo (sendTo (sendTo nativeCall (nativeEv (.native f completeChecks)))
      (nativeEv (.native broken {}))) (nativeEv (.native outside completeChecks))
    let req := { srv with
      protection := some xNative
      payload := some (.native (frame pSrc (requestBytes rId valueBody)) completeChecks) }
    let denied := acceptAt (server .record nativeCodec) req
    tr.ingress.nativeShape = 3 ∧ tr.ingress.totalClientRefusals = 3 ∧ pOutcome tr = none ∧
    denied.ingress.serverNativeShape = 1 ∧ denied.ingress.totalServerRefusals = 1 ∧
    denied.dispatched = [] ∧ denied.serverAnswers = [] := by decide +kernel

set_option maxRecDepth 9000 in
/-- Plain native admission on both paths checks the configured layout and writer.
Missing writer evidence cannot be overridden by supplied flags. -/
theorem plain_native_both_endpoints :
    let plain := PlainWire.native agreement context19
    let call := pBase pInv none { plain }
    let rejected := sendTo call (nativeEv (image pMeth valueBody false))
    let accepted := sendTo rejected (nativeEv (image pMeth valueBody true)) 104
    let req := fun w c => { plainSrv with payload := some (image pSrc valueBody w c) }
    let bad := acceptAt (plainServer plain) (req false completeChecks)
    let bad2 := acceptAt bad (req false { completeChecks with writerChecked := false })
    let ok := acceptAt bad2 (req true completeChecks)
    rejected.ingress.nativeAgreement = 1 ∧ pOutcome rejected = none ∧
    pOutcome accepted = some (.delivered {code := 0, bytes := some (innerBytes valueBody)}) ∧
    accepted.ingress.totalClientRefusals = 1 ∧ bad2.ingress.serverNativeAgreement = 2 ∧
    bad2.ingress.totalServerRefusals = 2 ∧ bad2.dispatched = [] ∧
    bad2.serverAnswers.map (·.response.code) = [some 3,some 3] ∧ ok.dispatched = [0] := by
  decide +kernel

end ServerTraces

end Rpc

end Execution

end Profile

end UPProtocol
