-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Identity

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Identity`

Relocated from `UPProtocol.Thm.Wires.Identity` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace E2E

private def emptyReqKey : RouteKey :=
  ⟨.request, 1, some ⟨"", 1, 1, 1, 1⟩, .explicitNone⟩

private def emptyNotifKey : RouteKey :=
  ⟨.notification, 0x8001, some ⟨"", 1, 1, 1, 0⟩, .explicitNone⟩

private def explicitReqKey : RouteKey :=
  ⟨.request, 1, some ⟨"svc.example", 1, 1, 1, 1⟩, .explicitNone⟩

private def enableError (p : Plan) : Option Issue :=
  match enable p with
  | .error e => some e
  | .ok _ => none

private def validateError (p : Plan) : Option Issue :=
  match validate p with
  | .error e => some e
  | .ok _ => none

private def agreeResult (c : Configured) (d : Locality) : Sum Problem Bool :=
  match authorityAgreement c d with
  | .error e => .inl e
  | .ok b => .inr b

-- Request zero-sender regressions and matching control.
#guard enableError ⟨emptyReqKey, [], .name "node"⟩ ==
  some ⟨emptyReqKey, "receiver", none, .authorityMismatch, []⟩

#guard enableError ⟨{emptyReqKey with locality := .named "node"}, [], .unconfigured⟩ ==
  some ⟨{emptyReqKey with locality := .named "node"}, "receiver", none, .authorityMismatch, []⟩

#guard enableError ⟨emptyReqKey, [], .name "Bad Name"⟩ ==
  some ⟨emptyReqKey, "receiver", none, .invalidConfiguration, []⟩

#guard (enable ⟨emptyReqKey, [], .unconfigured⟩).toOption.map Enabled.ids == some []

-- Notification zero-sender regressions and matching control.
#guard enableError ⟨emptyNotifKey, [], .name "node"⟩ ==
  some ⟨emptyNotifKey, "receiver", none, .authorityMismatch, []⟩

#guard enableError ⟨{emptyNotifKey with locality := .named "node"}, [], .unconfigured⟩ ==
  some ⟨{emptyNotifKey with locality := .named "node"}, "receiver", none, .authorityMismatch, []⟩

#guard enableError ⟨emptyNotifKey, [], .name ""⟩ ==
  some ⟨emptyNotifKey, "receiver", none, .invalidConfiguration, []⟩

#guard (enable ⟨{emptyNotifKey with locality := .named "node"}, [],
  .name "node"⟩).toOption.map Enabled.ids == some []

-- Explicit-only fixed sink with zero senders leaves local authority agreement inactive.
#guard (enable ⟨explicitReqKey, [], .name "node"⟩).toOption.map Enabled.ids == some []

private def pubKey : RouteKey := ⟨.publish, 0x8001, none, .explicitNone⟩

private def srcA : RawSource := ⟨"", 1, 1, 1, 0x8001⟩

private def srcB : RawSource := ⟨"", 2, 1, 1, 0x8001⟩

private def srcExp : RawSource := ⟨"pub.example", 3, 1, 1, 0x8001⟩

private def relA : Relation := ⟨"sender-a", srcA, pubKey, .unconfigured⟩

private def relB : Relation := ⟨"receiver", srcB, pubKey, .unconfigured⟩

private def relExp : Relation := ⟨"explicit", srcExp, pubKey, .unconfigured⟩

-- Shared receiver faults retain all affected declared senders in both relation orders;
-- empty-source receiver authority faults retain all and only empty-authority senders;
-- single-relation faults retain only the offending sender.
#guard validateError ⟨{pubKey with locality := .missing}, [relA, relB], .unconfigured⟩ ==
  some ⟨{pubKey with locality := .missing}, "receiver", some srcA,
    .missingLocality, [srcA, srcB]⟩

#guard validateError ⟨{pubKey with locality := .missing}, [relB, relA], .unconfigured⟩ ==
  some ⟨{pubKey with locality := .missing}, "receiver", some srcB,
    .missingLocality, [srcB, srcA]⟩

#guard validateError ⟨{pubKey with locality := .named ""}, [relB, relA], .unconfigured⟩ ==
  some ⟨{pubKey with locality := .named ""}, "receiver", some srcB,
    .invalidLocality, [srcB, srcA]⟩

#guard validateError ⟨pubKey, [relExp, relA, relB], .name "node"⟩ ==
  some ⟨pubKey, "receiver", some srcA, .authorityMismatch, [srcA, srcB]⟩

#guard validateError ⟨pubKey, [relA, {relB with key := {pubKey with locality := .missing}}],
  .unconfigured⟩ ==
  some ⟨pubKey, "receiver", some srcB, .missingLocality, [srcB]⟩

-- Legacy Configured.ofLocality + authorityAgreement across absent, invalid and named configs.
#guard agreeResult (Configured.ofLocality .missing) .explicitNone == .inr true

#guard agreeResult (Configured.ofLocality .explicitNone) .explicitNone == .inr true

#guard agreeResult (Configured.ofLocality (.named "")) .explicitNone == .inl .invalidConfiguration

#guard agreeResult (Configured.ofLocality (.named "Bad Name")) (.named "local.example") ==
  .inl .invalidConfiguration

#guard agreeResult (Configured.ofLocality (.named "local.example")) (.named "local.example") ==
  .inr true

#guard agreeResult (Configured.ofLocality (.named "local.example")) .explicitNone == .inr false

end E2E

end Wires

end UPProtocol
