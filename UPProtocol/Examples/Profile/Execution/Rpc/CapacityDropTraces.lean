-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Execution.Rpc

/-!
# Server capacity-drop and control-detail traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering busy-handler capacity drops with retry admission
and control-row detail decoding checks.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc

section CapacityDropTraces
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Sender

set_option maxRecDepth 9000 in
private def busyMethod : Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }

set_option maxRecDepth 9000 in
private def busyCaller : Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }

set_option maxRecDepth 9000 in
private def busyKey : RouteKey := ⟨.request, 1, some (rawFields busyMethod), .explicitNone⟩

set_option maxRecDepth 9000 in
private def busyComp (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }

set_option maxRecDepth 9000 in
private def busyCallerId : Nat := (deriveID busyKey (rawFields busyCaller)).getD 0

set_option maxRecDepth 9000 in
private def busyReceiver : Option Receiver := do
  let role : SendingRole :=
    ⟨"srv", ⟨.response, 1, none, .explicitNone⟩, rawFields busyMethod, .unconfigured⟩
  let responder ← (openBoundResponder role none).toOption
  let caller : Relation := ⟨"cli", rawFields busyCaller, busyKey, .unconfigured⟩
  let table ← (rustTable ⟨busyKey, [caller], .unconfigured⟩ (fun _ => .counter)
    ⟨.asil, .e2e, .locked⟩ (fun _ => ⟨2, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized (busyComp .request)⟩

set_option maxRecDepth 9000 in
/-- A fresh protected request with message ID `id` and E2E counter `counter`. -/
private def busyRequest (id counter : Nat) : ServerRequest :=
  let sender : E2E.Sender := ⟨.ofNat 32 busyCallerId, 10, 11, counter, false⟩
  { id := id, method := busyMethod, source := busyCaller, createdAt := 100, ttl := 20,
    protection := busyReceiver.map (·.snapshot ⟨busyCallerId, [busyCallerId]⟩),
    payload := some (.serialized (busyComp .request).outer
      ((Serialized.sendProtected (busyComp .request) sender [1] true).2.toOption.getD []) true) }

set_option maxRecDepth 9000 in
/-- Request 1 (counter 2) arrives while the handler runs request 0 (counter 1)
and is dropped with `RESOURCE_EXHAUSTED`. The drop commits no replay state, so after the handler
completes the same request is admitted and dispatched, with no wire refusal answer. Replay
protection is intact: the already delivered counter 1 is still refused as repeated. The governed
`serverAdmit`, called directly, keeps the held behaviour and refuses the retry. -/
theorem busy_drop_retry_regression :
    let m0 := stepProfile { receiver := busyReceiver } (.both 100) (.register busyMethod .record)
    let m1 := stepProfile m0 (.both 101) (.serverAdmit (busyRequest 0 1) true)
    let m2 := stepProfile m1 (.both 101) (.serverAdmit (busyRequest 1 2) true)
    let m3 := stepProfile m2 (.both 102) (.serverComplete (.success [42]) true)
    let m4 := stepProfile m3 (.both 102) (.serverAdmit (busyRequest 1 2) true)
    let replay := stepProfile m3 (.both 102) (.serverAdmit (busyRequest 2 1) true)
    let raw := serverAdmit (stepProfile (serverAdmit m1 (busyRequest 1 2) true).2 (.both 102)
      (.serverComplete (.success [42]) true)) (busyRequest 1 2) true
    m1.dispatched = [0] ∧ m2.dispatched = [0] ∧ m2.refusals = [.resourceExhausted] ∧
    m2.ingress = m1.ingress ∧ m3.handler.isNone = true ∧
    m4.dispatched = [0, 1] ∧ m4.handler.isSome = true ∧
    m4.refusals = [.resourceExhausted] ∧ m4.serverAnswers.map (·.wireRefusal) = [none] ∧
    replay.dispatched = [0] ∧
    replay.serverAnswers.map (·.wireRefusal) = [none, some (.advisory, .repeated)] ∧
    raw.1 = .wireRefused (.refused .advisory .repeated) := by
  decide +kernel

end CapacityDropTraces

#guard [2,3].all fun row =>
  (readDetail (fun _ => none) 16 row (some [0xff])).isNone &&
    (readDetail (fun _ => none) 16 row (some [])).isNone

end Rpc

end Execution

end Profile

end UPProtocol
