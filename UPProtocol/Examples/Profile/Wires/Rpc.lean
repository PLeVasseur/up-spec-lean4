-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Wires.Rpc

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Wires.Rpc`

Relocated from `UPProtocol.Thm.Profile.Wires.Rpc` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Wires

namespace Rpc
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Rpc

private def sampleLim : Limit := ⟨2, by decide, by decide⟩

private def strictOf (r : Route) (s : ClientStart) (a : StrictApplicability) : Option Bool :=
  (rustPolicy r s a sampleLim).toOption.map Policy.strict

#guard strictOf .request .counter ⟨.asil, .e2e, .enforce⟩ == some true

#guard strictOf .request .counter ⟨.asil, .e2e, .locked⟩ == some true

#guard strictOf .request .counter ⟨.asil, .e2e, .off⟩ == some false

#guard strictOf .request .counter ⟨.asil, .e2e, .report⟩ == some false

#guard strictOf .request .counter ⟨.qm, .e2e, .enforce⟩ == some false

#guard strictOf .request .counter ⟨.qm, .e2e, .locked⟩ == some false

#guard strictOf .request .counter ⟨.asil, .unprotected, .locked⟩ == some false

#guard strictOf .topic .nonIncreasing ⟨.asil, .e2e, .locked⟩ == some false

#guard [ClientStart.missing, .nonIncreasing, .increasing].all fun s =>
  (strictOf .request s ⟨.asil, .e2e, .locked⟩).isNone

-- Stage 5 `req~ssr-wait-returns~5` boundary checks for `arbitrateStep`:
private def sampleWaitKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩

private def sampleWaitPlan : Plan := ⟨sampleWaitKey, [], .unconfigured⟩

private def sampleWaitClient : Client :=
  { tenure := ⟨1, 9, 0⟩, plan := sampleWaitPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 100 }

#guard (arbitrateStep (α := Unit) sampleWaitClient (some 100) .timer).call.openCall == true

#guard (arbitrateStep (α := Unit) sampleWaitClient (some 100) .timer).timeout == none

#guard (arbitrateStep (α := Unit) sampleWaitClient (some 101) .timer).call.openCall == false

#guard (arbitrateStep (α := Unit) sampleWaitClient (some 101) .timer).timeout == some .deadline

#guard (arbitrateStep (α := Unit) sampleWaitClient none .timer).call.openCall == false

#guard (arbitrateStep (α := Unit) sampleWaitClient none .timer).timeout == some .deadline

#guard (arbitrateStep (α := Unit) {sampleWaitClient with openCall := false}
    (some 105) .timer).timeout == none

#guard (arbitrateStep (α := Unit) {sampleWaitClient with openCall := false}
    none .timer).timeout == none

#guard profileTime 100 ⟨some 99, some 88, some 10, true⟩ == .responseAged

#guard profileTime 100 ⟨some 99, none, some 10, true⟩ == .responseAged

#guard profileTime 100 ⟨some 99, some 88, none, true⟩ == .responseAged

#guard profileTime 100 ⟨some 99, none, none, true⟩ == .responseAged

#guard profileTime 100 ⟨some 99, none, some 0, true⟩ == .onTime

#guard profileTime 100 ⟨some 101, none, none, true⟩ == .callExpired

#guard (decideTenure sampleWaitClient ⟨⟨1, 8, 0⟩, true, true⟩).toOption.isNone

/-- A missed operation bound with no matched TTL, with a zero TTL, or with a
positive TTL and a creation instant is named `operationExpired`. A positive TTL without a
creation instant is `responseAged` with or without the operation fault, and call expiry and a
failed clock still come first. -/
theorem operation_precedence_regression :
    profileTime 2000 ⟨some 50, some 10, none, false⟩ = .operationExpired ∧
    profileTime 2000 ⟨some 50, none, none, false⟩ = .operationExpired ∧
    profileTime 2000 ⟨some 50, none, some 0, false⟩ = .operationExpired ∧
    profileTime 2000 ⟨some 50, some 10, some 100, false⟩ = .operationExpired ∧
    profileTime 2000 ⟨some 50, none, some 100, false⟩ = .responseAged ∧
    profileTime 2000 ⟨some 50, none, some 100, true⟩ = .responseAged ∧
    profileTime 2000 ⟨some 50, some 10, none, true⟩ = .responseAged ∧
    profileTime 2000 ⟨some 500, some 10, some 100, false⟩ = .responseAged ∧
    profileTime 2000 ⟨some 2001, some 10, none, false⟩ = .callExpired ∧
    profileTime 2000 ⟨none, some 10, none, false⟩ = .clockFailed := by
  decide

private def requestKey : RouteKey := ⟨.request,1,some ⟨"srv",1,1,1,1⟩,.explicitNone⟩

private def customer : RawSource := ⟨"client",2,1,1,0⟩

private def requests : Plan :=
  ⟨requestKey,[⟨"user",customer,requestKey,.unconfigured⟩],.unconfigured⟩

private def locked (decl : ClientStart) :=
  rustTable requests (fun _ => decl) ⟨.asil,.e2e,.locked⟩ (fun _ => sampleLim)

#guard [ClientStart.missing,.nonIncreasing,.increasing].all fun decl =>
  match locked decl with
  | .error .forbidden => true
  | _ => false

#guard match rustTable {requests with senders := []} (fun _ => .counter)
    ⟨.asil,.e2e,.locked⟩ (fun _ => sampleLim) with
  | .error .forbidden => true
  | _ => false

private def sendRequest (t : Table) (start n : Nat) :=
  let id := (deriveID requestKey customer).getD 0
  let sender : E2E.Sender := ⟨.ofNat 32 id,.ofNat 48 start,0,n+1,true⟩
  receive t ⟨customer,(finish sender true (some [])).2.toOption.getD [],true,true⟩

#guard (locked .counter).toOption.any fun t =>
  let first := sendRequest t.table 10 0
  let old := [0,1,2].foldl (fun r n => sendRequest r.table 5 n) first
  match first.stage,old.stage with
  | .committed accepted,.committed blocked =>
    accepted.refusal.isNone && blocked.refusal == some .older
  | _,_ => false

#guard match decideTenure sampleWaitClient ⟨sampleWaitClient.tenure,true,false⟩ with
  | .error .peerMismatch => true
  | _ => false

#guard match decideTenure sampleWaitClient ⟨⟨1,8,0⟩,true,true⟩ with
  | .error .unrelated => true
  | _ => false

end Rpc

end Wires

end Profile

end UPProtocol
