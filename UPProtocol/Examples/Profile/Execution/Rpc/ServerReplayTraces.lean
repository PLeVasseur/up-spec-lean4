-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Server replay, duplicate advisory, and sender membership traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering checked duplicate advisories, named vs raw sender
membership, forbidden-body ordering, delivered duplicate finality, and mixed declared senders.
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
/-- A real checked table before and after the same request. The duplicate's mandated
row is advisory, its exact tag survives handoff, and a crossed snapshot yields no tag. -/
private def checkedDuplicate : Bool :=
  let src := rawFields pSrc
  let dest := rawFields pMeth
  let key : RouteKey := ⟨.request,1,some dest,.explicitNone⟩
  let plan : Plan := ⟨key,[⟨"client",src,key,.unconfigured⟩],.unconfigured⟩
  let role : UPProtocol.Profile.Wires.Sender.SendingRole :=
    ⟨"server",⟨.response,1,none,.explicitNone⟩,dest,.unconfigured⟩
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none,[(0xf001,⟨0xf002,2,1,none,none⟩)]⟩
  let d : Serialized.Composition UPProtocol.Wires.Bytes :=
    ⟨Serialized.bytesContract ⟨.raw,0xf002,1,false,false⟩,dep,0xf001,.request,64,64,
      none,none,⟨dep,[(0xf001,64)],[]⟩⟩
  (UPProtocol.Profile.Wires.Rpc.rustTable plan (fun _ => .counter) ⟨.asil,.e2e,.locked⟩
    (fun _ => ⟨2,by decide,by decide⟩)).toOption.any fun t =>
  (UPProtocol.Profile.Wires.Sender.openBoundResponder role none).toOption.any fun r =>
  let id := (deriveID key src).getD 0
  let bytes := requestBytes id [42]
  let input : UPProtocol.Profile.Wires.Sender.RequestInput :=
    .serialized d ⟨src,bytes,true,true⟩ d.outer true true
  let joined := UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.transact t.table id (stamp bytes)).table (.step id (stamp bytes) t.checked)
  let cell := joined.table.cells id
  let snap : ServerWire :=
    ⟨.serialized d,⟨id,[id]⟩,joined.table.policy id,cell.state,cell.held,
      cell.first,cell.retiredHigh⟩
  let req := { srv with protection := some snap, payload := some (requestPayload id) }
  let m : ProfileSystem := {
    method := some (pMeth,.record)
    receiver := some ⟨r,joined,.serialized d⟩ }
  let tr := acceptAt m req
  (checkedReplyState r t input req (some 105)).isNone &&
    checkedReplyState r joined input req (some 105) == some (saveReply req) &&
    tr.dispatched.isEmpty && tr.serverAnswers.map ServerAnswer.tag == [some ⟨id,⟨2,3⟩⟩] &&
    tr.serverAnswers.map ServerAnswer.wireRefusal == [some (.advisory,.repeated)]

set_option maxRecDepth 9000 in
/-- Checked duplicate request emits a mandatory advisory refusal with preserved tag. -/
theorem checked_duplicate_advisory : checkedDuplicate = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- The declared name and its raw empty-host alias derive the same ID. Only the former
is declared. Neither an old copy nor a failed age read can bypass the membership refusal.
A forged cached number cannot admit an ID outside the plan: it is refused as undeclared. -/
theorem named_only_rejects_raw :
    let base := pBase pProtInv
    let raw := { pOk with rawSource := pBare }
    let refused := fun e =>
      let tr := sendTo base e
      pOutcome tr == none && tr.ingress.undeclaredSource == 1 &&
        tr.ingress.totalClientRefusals == 1 && tr.ingress.wireExpired == 0 &&
        tr.ingress.wallClockInvalid == 0 && tr.routeFaults pMeth (.client .undeclaredSource) == 1
    let forged := { pCfg with numbers := ⟨5,[5]⟩ }
    let crossed := sendTo (pBase pProtInv none { protection := some forged })
      (pEv pAns (pReply 0 0 0 [1] pTag 5))
    bindSource pPlan (rawFields pMeth) = .bound pCfg.numbers ∧
    deriveID pPlan.key (rawFields pBare) = some pCfg.numbers.expected ∧
    bindSource pPlan (rawFields pBare) = .undeclaredSource ∧
    refused raw = true ∧ refused { raw with responseCreatedAt := 1 } = true ∧
    refused { raw with ageRead := .separate none } = true ∧
    crossed.ingress.undeclaredId = 1 ∧ crossed.ingress.identityMismatch = 0 ∧
    pOutcome crossed = none := by decide +kernel

set_option maxRecDepth 9000 in
/-- A forbidden body with a valid CRC and undeclared ID is corrupt before ID lookup.
That same cause is visible at timeout. -/
theorem serialized_forbidden_body_first :
    let id := pCfg.numbers.expected ^^^ 1
    let bs := pReply 1 3 0 [42] pTag id
    let ev := pEv { pAns with body := none, code := some 3 } bs
    let tr := sendTo (pBase pProtInv) ev
    let seen := stepProfile tr (.both 111) (.act 0 0 .observe)
    integrity .response bs [42] true = true ∧ classifyID pCfg.numbers id = some .undeclaredID ∧
    tr.ingress.wireCorrupt = 1 ∧ tr.ingress.totalClientRefusals = 1 ∧
    tr.routeFaults pMeth (.client .wireCorrupt) = 1 ∧
    (tr.slots 0).bind ProfileSlot.lastOrdinary = some (.payload .wireCorrupt) ∧
    (seen.slots 0).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload .wireCorrupt))) := by decide +kernel

set_option maxRecDepth 9000 in
/-- A real delivery, completion and duplicate. Stale, incompatible and absent caller
snapshots all yield the same mandatory advisory, even with a new message identity. -/
theorem delivered_duplicate_never_final :
    let m := serverComplete (acceptAt (server .record) srv) (.success [42])
    let forged := { xWire with
      policy := { policy with increasing := true, strict := true }
      state := .synced ⟨4,Replay.start 3,4,none⟩, first := some 4 }
    let test := fun req =>
      let t := acceptAt m req 106
      t.dispatched == [0] && t.ingress.serverWireRefusals == 1 &&
        t.routeFaults pMeth (.server (.wireKind .repeated)) == 1 &&
        t.serverAnswers.map ServerAnswer.tag == [some rTag,some rTag] &&
        t.serverAnswers.map ServerAnswer.wireRefusal == [none,some (.advisory,.repeated)]
    (serverCheck (some 106) { srv with protection := some forged }).reply =
      .wireRefusal .final .older ∧
    test srv = true ∧ test { srv with protection := some forged } = true ∧
    test { srv with id := 7, protection := none } = true := by decide +kernel

set_option maxRecDepth 9000 in
private def mixedSender (other : Locality) : Bool := Id.run do
  let raw := rawFields pBare
  let q : Plan := { pPlan with senders := [
    ⟨"server",raw,pPlan.key,.name "b"⟩,
    ⟨"explicit",rawFields {pMeth with host := "other"},
      {pPlan.key with locality := other},.unconfigured⟩] }
  let .bound ns := bindSource q raw | return false
  let cfg := { pCfg with plan := q, numbers := ns }
  let m := pBase pProtInv none {protection := some cfg}
  let ev := { pEv pAns (pReply 0 0 0 [1] pTag ns.expected) with rawSource := pBare }
  let crossed := {cfg with numbers := ⟨5,[5]⟩}
  let bad := pBase pProtInv none {protection := some crossed}
  let age := sendTo bad {ev with ageRead := .separate none}
  let id := sendTo bad ev
  let t := sendTo m ev
  return pOutcome t == pDelivOk && t.ingress.totalClientRefusals == 0 &&
    age.ingress.wallClockInvalid == 1 && age.ingress.undeclaredSource == 0 &&
    id.ingress.identityMismatch == 0 && pOutcome id == pDelivOk

set_option maxRecDepth 9000 in
/-- An unrelated explicit sender can use either locality. A crossed cached number cannot refuse
membership, suppress an age failure or refuse the correctly identified reply. -/
theorem mixed_declared_sender :
    mixedSender (.named "b") = true ∧ mixedSender .explicitNone = true := by
  constructor <;> decide +kernel

end ServerTraces

end Rpc

end Execution

end Profile

end UPProtocol
