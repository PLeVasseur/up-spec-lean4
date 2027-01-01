-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Wires.Identity

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Wires.Identity`

Relocated from `UPProtocol.Thm.Profile.Wires.Identity` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Wires

namespace Identity
open UPProtocol.Wires.E2E

private def sampleKey : RouteKey := ⟨.publish, 0x8001, none, .explicitNone⟩

private def sampleSrc : RawSource := ⟨"pub.example", 1, 1, 1, 0x8001⟩

private def receiverLabelledSender : Relation :=
  ⟨"receiver", sampleSrc, {sampleKey with locality := .missing}, .unconfigured⟩

private def publisherLabelledSender : Relation :=
  ⟨"publisher", sampleSrc, {sampleKey with locality := .missing}, .unconfigured⟩

#guard match validateReceiving
    ⟨"sub-role", ⟨sampleKey, [receiverLabelledSender], .unconfigured⟩⟩ with
  | .error iss =>
      iss.receivingRole == "sub-role" &&
      iss.sendingRole == some "receiver" &&
      iss.origin == .senderRelation "receiver" &&
      iss.sender == some sampleSrc &&
      iss.problem == .missingLocality
  | .ok _ => false

#guard match validateReceiving
    ⟨"sub-role", ⟨sampleKey, [publisherLabelledSender], .unconfigured⟩⟩ with
  | .error iss =>
      iss.receivingRole == "sub-role" &&
      iss.sendingRole == some "publisher" &&
      iss.origin == .senderRelation "publisher" &&
      iss.problem == .missingLocality
  | .ok _ => false

#guard match validateReceiving
    ⟨"sub-role", ⟨{sampleKey with locality := .missing},
      [publisherLabelledSender], .unconfigured⟩⟩ with
  | .error iss =>
      iss.receivingRole == "sub-role" &&
      iss.sendingRole == none &&
      iss.origin == .receiver &&
      iss.problem == .missingLocality
  | .ok _ => false

private def emptyRel (n : Nat) : Relation :=
  ⟨"source", ⟨"", n, 1, 1, 0x8001⟩, sampleKey, .unconfigured⟩

private def sharedFault (rs : List Relation) (loc : Locality) (cause : Problem) : Bool :=
  let plan : Plan := ⟨sampleKey, rs, .unconfigured⟩
  (validate plan).isOk &&
    match validateReceiving ⟨"R", {plan with key.locality := loc}⟩ with
    | .ok _ => false
    | .error e => e.origin == .receiver && e.receivingRole == "R" && e.sendingRole.isNone &&
        e.affectedSenders == rs.map Relation.sender && e.problem == cause

#guard sharedFault [emptyRel 1, emptyRel 2] .missing .missingLocality

#guard sharedFault [emptyRel 2, emptyRel 1] .missing .missingLocality

#guard sharedFault [emptyRel 2, emptyRel 1] (.named "") .invalidLocality

#guard sharedFault [] .missing .missingLocality

#guard match validateReceiving
    ⟨"R", ⟨sampleKey, [emptyRel 1, receiverLabelledSender], .unconfigured⟩⟩ with
  | .error e => e.affectedSenders == [sampleSrc] && e.origin == .senderRelation "receiver"
  | .ok _ => false

private def emptySink (kind : UMessageType) (resource dest : Nat) : Bool :=
  let k : RouteKey := ⟨kind,resource,some ⟨"",1,1,1,dest⟩,.explicitNone⟩
  match validateReceiving ⟨"R",⟨k,[],.name "local"⟩⟩ with
  | .error e => e.origin == .receiver && e.receivingRole == "R" && e.route == k &&
      e.affectedSenders.isEmpty && e.problem == .authorityMismatch
  | .ok _ => false

#guard emptySink .request 1 1 && emptySink .notification 0x8001 0

end Identity

end Wires

end Profile

end UPProtocol
