-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Physical extent limit, echo precedence, and reader-expiry traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering response and request physical extent bounds,
echo-field precedence on expiry, and serialized reader allocation refusal priority.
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
private def serialCall (d : Serialized.Composition UPProtocol.Wires.Bytes) : ProfileSystem :=
  pBase pProtInv none { protection := some { pCfg with wire := .serialized d } }

set_option maxRecDepth 9000 in
private def serialValue (n : Nat) : ArrivalEvidence :=
  let bs := List.replicate n 1
  pEv { pAns with body := some (innerBytes bs) } (pReply 0 0 0 bs)

set_option maxRecDepth 9000 in
/-- A physical limit smaller than B is inclusive. The very same 65-byte packet succeeds
on a wider deployment. A damaged, oversized frame is still charged only to encoding. -/
theorem response_physical_limit :
    let small := serialCall (rpcBytes .response 64 128)
    let wide := serialCall (rpcBytes .response 65 128)
    let big := serialValue 17
    let t := sendTo small big
    let damaged := sendTo small {big with outer := some (.serialized 0xf001
      ((pReply 0 0 0 (List.replicate 17 1) pTag 77).set 48 2) false)}
    (pOutcome (sendTo small (serialValue 16))).isSome = true ∧
    (pOutcome (sendTo wide big)).isSome = true ∧ pOutcome t = none ∧
    t.ingress.totalClientRefusals = 1 ∧ t.ingress.encoding = 1 ∧
    t.routeFaults pMeth (.client .encoding) = 1 ∧
    (t.slots 0).bind ProfileSlot.lastOrdinary = some (.payload .encoding) ∧
    damaged.ingress.encoding = 1 ∧ damaged.ingress.totalClientRefusals = 1 ∧
    pOutcome (sendTo t pOk 103) = pDelivOk := by decide +kernel

set_option maxRecDepth 9000 in
/-- Extent dominates both expected and alternate declared IDs. Silence preserves the
original stamp for a shorter retry, and a wider receiver accepts the original packet. -/
theorem request_physical_limit :
    let small := server .record (.serialized (rpcBytes .request 64 128))
    let wide := server .record (.serialized (rpcBytes .request 65 128))
    let request := fun id body =>
      { srv with payload := some (.serialized 0xf001 (requestBytes id body) true) }
    let big := fun id => request id (List.replicate 17 1)
    let refused := fun id =>
      let t := acceptAt small (big id)
      t.ingress.serverEncoding == 1 && t.ingress.totalServerRefusals == 1 &&
        t.routeFaults pMeth (.server .encoding) == 1 && t.returns.next == 1 &&
        t.serverAnswers.isEmpty && t.dispatched.isEmpty
    refused rId = true ∧ refused altId = true ∧
    (acceptAt (acceptAt small (big rId)) (request rId valueBody) 106).dispatched = [0] ∧
    (acceptAt wide (big rId)).dispatched = [0] := by decide +kernel

set_option maxRecDepth 9000 in
private def exactFailure (t : ProfileSystem) (why : PayloadFailure) : Bool :=
  let seen := stepProfile t (.both 111) (.act 0 0 .observe)
  pOutcome t == none && t.ingress.totalClientRefusals == 1 &&
    t.routeFaults pMeth (.client why.toCause) == 1 &&
    (t.slots 0).bind ProfileSlot.lastOrdinary == some (.payload why) &&
    (seen.slots 0).bind ProfileSlot.observedReason ==
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload why)))

set_option maxRecDepth 9000 in
/-- The shared echo debit never erases the first failing field. Echo precedes status. -/
theorem exact_echo_to_expiry :
    let fail := fun tag => sendTo (pBase pProtInv) (pEv pAns (pReply 0 0 0 [1] tag))
    let both := pEv { pAns with code := some 3 } (pReply 0 0 0 [1] ⟨5,⟨3,4⟩⟩)
    exactFailure (fail ⟨5,⟨2,3⟩⟩) .misaddressed = true ∧
    exactFailure (fail ⟨4,⟨2,4⟩⟩) .stale = true ∧
    exactFailure (fail ⟨4,⟨3,3⟩⟩) .wrongCall = true ∧
    exactFailure (fail ⟨5,⟨3,4⟩⟩) .misaddressed = true ∧
    exactFailure (sendTo (pBase pProtInv) both) .misaddressed = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- Reader availability matters only at a declared allocation site. A verified advisory
retains expiry priority over a later exact reader refusal. -/
theorem serialized_reader_to_expiry :
    let m := serialCall (rpcBytes .response 64 64 true)
    let unavailable := some (Payload.serialized 0xf001 (pReply 0 0 0 [1]) false)
    let ev := { pOk with outer := unavailable, response := {pAns with body := none} }
    let t := sendTo m ev
    let a := sendTo (sendTo m (pAdv 5)) ev 103
    let done := stepProfile a (.both 111) (.act 0 0 .observe)
    exactFailure t .allocationFailed = true ∧ t.ingress.allocationFailed = 1 ∧
    t.ingress.wireCorrupt = 0 ∧ pOutcome (sendTo m pOk) = pDelivOk ∧
    pOutcome (sendTo (pBase pProtInv) {pOk with outer := unavailable}) = pDelivOk ∧
    (a.slots 0).bind ProfileSlot.lastOrdinary = some (.payload .allocationFailed) ∧
    (done.slots 0).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.verifiedAdvisory 5)) := by decide +kernel

end ServerTraces

end Rpc

end Execution

end Profile

end UPProtocol
