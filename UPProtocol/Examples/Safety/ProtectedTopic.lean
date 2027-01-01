-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.ProtectedTopic

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.ProtectedTopic`

Relocated from `UPProtocol.Thm.Safety.ProtectedTopic` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

-- Concrete guards separating configured deployment authorities from declared
-- localities on an empty-source named-locality channel:
private def lrc85Base : Channel :=
  { source := { authorityName := "", typeId := 0x1234, instanceId := 1, major := 1,
                resourceId := 0x8001 },
    resource := 0x8001,
    locality := .named "publisher.example",
    peer := .named "publisher.example",
    dataId := 0x75B13AE9,
    maxInner := 8,
    formats := ⟨0xf001, 0xf002, 0xf003, [0xf004], true⟩,
    increasing := true,
    limit := 2,
    receiverConfigured := .unconfigured,
    peerConfigured := .unconfigured }

-- Unconfigured receiver on empty-source named-locality channel is refused as authorityMismatch.
#guard match checkChannel lrc85Base with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" && iss.sendingRole.isNone &&
        iss.problem == .authorityMismatch
  | _ => false

-- Matching receiver authority + unconfigured publisher is refused as publisher authorityMismatch.
#guard match checkChannel { lrc85Base with receiverConfigured := .name "publisher.example" } with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" &&
        iss.sendingRole == some "publisher" && iss.problem == .authorityMismatch
  | _ => false

-- Both configured authorities matching their own declarations, differing localities -> conflict.
#guard match checkChannel { lrc85Base with
    locality := .named "a.example", receiverConfigured := .name "a.example",
    peer := .explicitNone, peerConfigured := .unconfigured } with
  | .error (.receivingPlanRefused iss) =>
      iss.receivingRole == "protected-topic-receiver" &&
        iss.sendingRole == some "publisher" && iss.problem == .localityConflict
  | _ => false

-- Matching both configured authorities to their agreeing named localities succeeds.
#guard channelReady { lrc85Base with
  receiverConfigured := .name "publisher.example",
  peerConfigured := .name "publisher.example" }

-- Explicit non-empty source with differing contexts passes without requiring locality equality.
#guard channelReady { lrc85Base with
  source := { lrc85Base.source with authorityName := "publisher.example" },
  locality := .explicitNone, receiverConfigured := .unconfigured,
  peer := .named "other.example", peerConfigured := .name "other.example" }

/-- Exact 16-bit boundary pair: `65535` succeeds and `65536` is rejected. -/
theorem carriedId_boundary_pair :
    carriedId 65535 = some ⟨65535, by omega⟩ ∧ carriedId 65536 = none :=
  ⟨rfl, rfl⟩

-- ProtectedTopic `.inner` counter & non-UUIDv7 expiry controls:
#guard
  let badId : Basics.UUID := ⟨0x000000014000, 0x8000000000000001⟩ -- version 4, not v7
  let env : Envelope :=
    { attributes := { kind := .publish, id := some badId, ttl := ⟨1000, by decide⟩ },
      metadataBytes := 0, payload := none }
  let envNoId : Envelope :=
    { attributes := { kind := .publish, id := none, ttl := ⟨1000, by decide⟩ },
      metadataBytes := 0, payload := none }
  !badId.isV7 && expiry env (some 0) == some .expired &&
    expiry envNoId (some 0) == some .expired &&
    let b : Block := { header := List.replicate 24 0, tag := 0, payload := [2, 9] }
    let out := deliver lrc85Base {} b
    out.error == some .inner && out.history.refused .inner == .exact 1

end Safety

end UPProtocol
