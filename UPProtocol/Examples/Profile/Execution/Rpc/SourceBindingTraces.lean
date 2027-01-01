-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Execution.Rpc

/-!
# Source binding and plain diagnostic regressions for `UPProtocol.Thm.Profile.Execution.Rpc`

Executable ground checks for source-binding precedence and plain client error diagnostics.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc

section SourceBindingTraces
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Sender

set_option maxRecDepth 9000 in
private def orderKey : RouteKey := ⟨.request, 1, some ⟨"ecusrv", 1, 1, 1, 1⟩, .named "ecusrv"⟩

set_option maxRecDepth 9000 in
private def orderComp : UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    { native := none, serialized := [(0xF010, ⟨0xF001, Codec.raw.grammar, 1, none, none⟩)] }
  { inner :=
      { valid := true, encoding := 0xF001, grammar := Codec.raw.grammar, version := 1,
        minimum := 0, maximum := some 16, maxInput := some 16, grammarMax := some 16,
        allocateWrite := false, allocateRead := false, encode := fun bs => some bs,
        decode := fun bs => some bs, binding := ⟨0xF001, Codec.raw.grammar, 1⟩ }
    deployment := dep, outer := 0xF010, kind := .request, maxExtent := 100, routeBound := 100,
    policy := { deployment := dep, ceilings := [(0xF010, 100)] } }

set_option maxRecDepth 9000 in
private def orderReceiver : Option Receiver := do
  let role : SendingRole :=
    ⟨"srv", ⟨.response, 1, none, .named "ecusrv"⟩, ⟨"ecusrv", 1, 1, 1, 1⟩, .name "ecusrv"⟩
  let responder ← (openBoundResponder role none).toOption
  let plan : Plan :=
    { key := orderKey
      senders := [⟨"cli", ⟨"ecucli", 2, 1, 1, 0⟩, orderKey, .name "ecucli"⟩]
      configured := .name "ecusrv" }
  let table ← (rustTable plan (fun _ => .counter) ⟨.qm, .e2e, .off⟩
    (fun _ => ⟨1, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized orderComp⟩

set_option maxRecDepth 9000 in
/-- A request to the protected method from the given source authority. -/
private def orderRequest (host : String) (payload : Option Payload) : ServerRequest :=
  { id := 1, method := ⟨"ecusrv", 1, 1, 1, 1⟩, source := ⟨host, 2, 1, 1, 0⟩, createdAt := 10,
    ttl := 100, payload := payload }

set_option maxRecDepth 9000 in
private def orderDecision (host : String) (payload : Option Payload) : Option ServerDecision :=
  orderReceiver.map fun rx =>
    (screenServer (some 20) (some rx) (.serialized 0) (orderRequest host payload)).decision

-- A declared sender whose authority `BAD/HOST` binds no numbers. An absent
-- payload is `unprotected` (`UNAUTHENTICATED`) and a corrupt E2E image is `corrupt`
-- (`DATA_LOSS`), exactly as for the bindable sender `ecucli`; neither is the `INVALID_ARGUMENT`
-- encoding refusal. An oversized image is still the route preflight. Authority normalization
-- does not reduce in the kernel, so this fixture is evaluated; the order itself is proved
-- for every receiver in `unprotected_precedes_source_binding` and `unbound_source_decision`.
set_option maxRecDepth 9000 in
#guard
  let corrupt := some (Payload.serialized 0xF010 (List.replicate 48 0) true)
  let oversize := some (Payload.serialized 0xF010 (List.replicate 200 0) true)
  orderReceiver.isSome &&
    orderReceiver.map (·.admitsSource ⟨"BAD/HOST", 2, 1, 1, 0⟩) == some true &&
    orderDecision "ecucli" none == some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" none == some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" (some (.serialized 0xF011 [] true)) ==
      some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" corrupt ==
      some ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩ &&
    orderDecision "ecucli" corrupt == some ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩ &&
    orderDecision "BAD/HOST" oversize == some ⟨.preflightFailed, some .encoding, .silent⟩ &&
    ServerAdmitVerdict.unprotected.localCode == .unauthenticated &&
    (ServerAdmitVerdict.wireRefused .corrupt).localCode == .dataLoss &&
    ServerAdmitVerdict.preflightFailed.localCode == .invalidArgument

end SourceBindingTraces

private def plainFailure (parsed : Option ReceivedStatus) (body : Option Bytes) :
    ArrivalEvidence :=
  { response :=
      { id := 2, reqid := 1, source := ⟨"ecusrv", 1, 1, 1, 1⟩, sink := ⟨"ecucli", 2, 1, 1, 0⟩,
        ttl := 0, priority := .cs4, code := some 3, body := body, parsed := parsed }
    responseCreatedAt := 10, outer := none }

private def plainCall : Request :=
  { id := 1, start := 0, method := ⟨"ecusrv", 1, 1, 1, 1⟩, source := ⟨"ecucli", 2, 1, 1, 0⟩,
    ttl := 200, priority := .cs4, payload := none, protectedRoute := false }

/-- The plain client path. A non-OK response without a body completes on its
status alone, and one that fabricates a diagnostic its body does not carry is refused as
corrupt. -/
theorem plain_error_diagnostic_regression :
    let binding : Binding := { exactReceivers := false, protection := none, plain := .serialized 0 }
    checkPlain binding plainCall (plainFailure none none) (some 20) = .terminal ∧
    checkPlain binding plainCall
      (plainFailure (some ⟨3, some "forged", [[0xDE, 0xAD]]⟩) none) (some 20) =
        .refused .wireCorrupt := by
  decide

end Rpc

end Execution

end Profile

end UPProtocol
