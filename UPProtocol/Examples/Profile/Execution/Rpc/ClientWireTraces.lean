-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Client wire, membership, diagnostic, and advisory traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering peer-tie ordering, sender membership, TTL/age checks,
wire refusal boundaries, protected diagnostics, and advisory observations.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Examples.Profile.Execution.Rpc.Common

section MoreTraces

set_option maxRecDepth 6000 in
private def pMember : Binding :=
  let decl : Relation := ⟨"server",rawFields pBare,pPlan.key,.name "b"⟩
  { pBinding with protection := some { pCfg with plan := { pPlan with senders := [decl] } } }

set_option maxRecDepth 6000 in
/-- Both half-pair adapter inputs are invalid. Neither full-pair mismatch can write a
diagnostic or reach age or membership. A complete match succeeds. -/
theorem defeats_wrong_inc_and_order :
    let tied := pBase pProtInv (some peer)
    let good := { pOk with peer := some peer }
    let wrongId := { pOk with
      peer := some ⟨pSrc,7⟩, rawSource := pBare
      ageRead := .separate none }
    let badInc := { pOk with peer := some ⟨pMeth,8⟩ }
    let afterWrong := sendTo tied badInc
    let afterDue := stepProfile afterWrong (.both 111) .closeDue
    let afterId := sendTo tied wrongId
    (parsePeer none (some 7)).toOption = none ∧
    (parsePeer (some pMeth) none).toOption = none ∧
    (parsePeer (some pMeth) (some 7)).toOption = some (some peer) ∧
    (afterWrong.slots 0).bind ProfileSlot.lastOrdinary = none ∧
    afterWrong.ingress.peerTieMismatch = 1 ∧ afterId.ingress.peerTieMismatch = 1 ∧
    afterId.ingress.totalClientRefusals = 1 ∧
    (afterId.slots 0).bind ProfileSlot.lastOrdinary = none ∧
    (afterDue.slots 0).bind ProfileSlot.timeoutDiag = some .deadline ∧
    pOutcome (sendTo tied good) = pDelivOk := by decide +kernel

set_option maxRecDepth 6000 in
/-- Only configured authority completion may change the raw source. Exact membership comes
from the matched method. Excluded senders get a single owner handoff before any age read. -/
theorem sender_and_membership_order :
    let raw := { pOk with rawSource := pBare }
    let bad := { raw with rawSource := { pBare with resource := 2 } }
    let accepted := pBase pProtInv none pMember
    let mismatch := sendTo accepted bad
    let fail := sendTo (pBase pProtInv) { raw with ageRead := .separate none }
    let returned := stepInstant fail (.both 104) [.returnFrame 0,.returnFrame 0]
    pOutcome (sendTo accepted raw) = pDelivOk ∧ pOutcome mismatch = none ∧
    mismatch.ingress.unrelatedResponses = 1 ∧
    (mismatch.slots 0).bind ProfileSlot.lastOrdinary = none ∧
    fail.ingress.undeclaredSource = 1 ∧ fail.ingress.totalClientRefusals = 1 ∧
    fail.ingress.wallClockInvalid = 0 ∧
    (fail.slots 0).bind ProfileSlot.lastOrdinary = some (.preWire .membership) ∧
    fail.returns.charged = [(0,.client pMeth 1)] ∧ returned.returns.charged = [] ∧
    returned.returns.released = [(0,.client pMeth 1)] := by decide +kernel

set_option maxRecDepth 6000 in
/-- The age clock can fail independently. The deadline clock still applies to TTL-zero copies. -/
theorem zero_ttl_and_single_header_ttl :
    let base := pBase pInv
    let z := { pPlain with response := { pAns with ttl := 0 }, ageRead := .separate none }
    let old := sendTo base { pPlain with responseCreatedAt := 90 }
    let dead := stepProfile base (.wallFailed 102) (.deliver 0 0 z)
    let refused := sendTo base { z with outer := some (.serialized 0 [] false) }
    pOutcome (sendTo base z) = pDelivOk ∧ pOutcome old = none ∧ old.ingress.wireExpired = 1 ∧
    (old.slots 0).bind ProfileSlot.lastOrdinary = some (.preWire .wireExpired) ∧
    pOutcome dead = pExpired ∧ dead.ingress.deadlineClockFailures = 1 ∧
    dead.ingress.lateResponses = 1 ∧ dead.ingress.wireExpired = 0 ∧
    refused.ingress.wireCorrupt = 1 ∧ refused.ingress.wireExpired = 0 := by decide +kernel

set_option maxRecDepth 6000 in
/-- Failure of the age sample refuses the frame and leaves a later copy eligible. -/
theorem separate_age_read_reachable :
    let failed := sendTo (pBase pProtInv) { pOk with ageRead := .separate none }
    pOutcome failed = none ∧ failed.ingress.wallClockInvalid = 1 ∧
    failed.ingress.deadlineClockFailures = 0 ∧
    (failed.slots 0).bind ProfileSlot.lastOrdinary = some (.preWire .wallClockInvalid) ∧
    pOutcome (sendTo failed pOk 103) = pDelivOk := by decide +kernel

set_option maxRecDepth 6000 in
/-- Plain failure, permitted absence, missing payload and present wire failure are distinct.
The protected path rejects a valid CRC with the wrong status or request tag. -/
theorem plain_wire_refusal_and_protected_mismatch_rejected :
    let plain := pBase pInv
    let prot := pBase pProtInv
    let corrupt := sendTo plain { pPlain with outer := some (.serialized 0 [1] false) }
    let missing := sendTo plain (pAbsent 0)
    let enc := sendTo plain { pPlain with outer := some (.serialized 1 [1] true) }
    let mis := sendTo prot (pEv pAns (pReply 2 10 1 []))
    let echo := sendTo prot (pEv pAns (pReply 0 0 0 [1] ⟨4,⟨3,3⟩⟩))
    let fake := sendTo prot { pOk with response := { pAns with body := some [2] } }
    let noHeader := sendTo prot (pAbsent 0)
    pOutcome corrupt = none ∧ corrupt.ingress.wireCorrupt = 1 ∧
    pOutcome missing = none ∧ missing.ingress.missingPayload = 1 ∧ enc.ingress.encoding = 1 ∧
    pOutcome (sendTo (pBase { pInv with allowAbsentPayload := true }) (pAbsent 0)) =
      some (.delivered { code := 0 }) ∧
    pOutcome (sendTo plain (pAbsent (-7))) = some (.delivered { code := -7 }) ∧
    pOutcome mis = none ∧ mis.ingress.statusMismatch = 1 ∧ echo.ingress.echoMismatch = 1 ∧
    pOutcome fake = none ∧ fake.ingress.wireCorrupt = 1 ∧
    noHeader.ingress.unprotectedResponses = 1 ∧
    (noHeader.slots 0).bind ProfileSlot.lastOrdinary = some (.unprotected 0) := by
  decide +kernel

set_option maxRecDepth 6000 in
/-- Illegal status and control combinations cannot be supplied by a verdict.
The bytes below have a correct CRC even on the invalid rows. -/
theorem protected_out_of_range_rejected :
    let base := pBase pProtInv
    let st17 := pEv { pAns with code := some 17 } (pReply 1 17 0 [])
    let neg := pEv { pAns with code := some (-1) } (pReply 1 65535 0 [])
    let bad := [pFinal 8, pAdv 0, pAdv 8, st17, neg]
    validRefusalKind 8 = false ∧ validRefusalKind 7 = true ∧ validRefusalKind 0 = false ∧
    bad.all (fun e =>
      let m := sendTo base e
      (pOutcome m).isNone && m.ingress.wireCorrupt == 1 &&
        ((m.slots 0).bind ProfileSlot.lastAdvisory).isNone) = true ∧
    pOutcome (sendTo base (pFinal 7)) =
      some (.delivered { code := 10, finalRefusalKind := some 7 }) ∧
    pOutcome (sendTo (pBase pInv) st17) = some (.delivered { code := 17, bytes := some [1] }) := by
  decide +kernel

set_option maxRecDepth 6000 in
private def diagnostic (d : ReceivedStatus) : ArrivalEvidence :=
  let bs := UPProtocol.Wires.Protobuf.status d.toBasics
  pEv { pAns with code := some 3, body := some bs, parsed := some d }
    (pReply 1 3 0 (bs.map UInt8.toBitVec))

set_option maxRecDepth 6000 in
/-- Header-only failure is valid. Missing and wrong-encoding outer responses never run
verification. A diagnostic must be parsed from the exact retained body. -/
theorem protected_diagnostics_bound_to_response :
    let cfg := { pCfg with wire := .serialized (rpcBytes .response 64 64 false true) }
    let details := pBase pProtInv none { protection := some cfg }
    let d3 : ReceivedStatus := ⟨3,some "bad arg",[]⟩
    let d7 : ReceivedStatus := ⟨7,some "perm denied",[]⟩
    let injected := { (diagnostic d3) with
      response := { (diagnostic d3).response with parsed := some d7 } }
    let rejected := sendTo details injected
    let base := pBase pProtInv
    let empty := pEv { pAns with code := some 3, body := none } (pReply 1 3 0 [])
    let forged := { empty with response := { empty.response with parsed := some d3 } }
    let absent := sendTo base (pAbsent 3)
    let wrong := sendTo base { empty with outer := some (.serialized 1 (pReply 1 3 0 []) true) }
    pOutcome rejected = none ∧ rejected.ingress.wireCorrupt = 1 ∧
    pOutcome (sendTo details (diagnostic d3)) = some (.delivered
      ⟨3,some (UPProtocol.Wires.Protobuf.status d3.toBasics),some d3,none,none⟩) ∧
    pOutcome (sendTo details (diagnostic d7)) = some (.delivered
      ⟨3,some (UPProtocol.Wires.Protobuf.status d7.toBasics),none,some d7,none⟩) ∧
    pOutcome (sendTo base empty) = some (.delivered { code := 3 }) ∧
    pOutcome (sendTo base forged) = none ∧ absent.ingress.unprotectedResponses = 1 ∧
    wrong.ingress.unprotectedResponses = 1 ∧ pOutcome wrong = none ∧ pOutcome absent = none ∧
    pOutcome (sendTo base { (pFinal 7) with outer := none }) = none ∧
    ((sendTo base { (pAdv 3) with outer := none }).slots 0).bind
      ProfileSlot.lastAdvisory = none := by decide +kernel

set_option maxRecDepth 6000 in
/-- Two caller outputs survive subsequent refusal and expiry. -/
theorem advisories_and_observation :
    let m := stepInstant (pBase pProtInv) (.both 103)
      [.deliver 0 0 (pAdv 3), .act 0 0 .observe, .deliver 0 0 (pAdv 5),
        .act 0 0 .observe, .deliver 0 0 (pAbsent 16)]
    let seen := stepProfile m (.both 111) (.act 0 0 .observe)
    let failed := stepProfile m (.wallFailed 104) (.act 0 0 .observe)
    pOutcome m = none ∧
    (m.slots 0).map ProfileSlot.advisories =
      some [(.outOfWindow,pAborted),(.contended,pAborted)] ∧
    (seen.slots 0).bind ProfileSlot.observed =
      some (ProfileDelivery.ofUCode .deadlineExceeded) ∧
    (seen.slots 0).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.verifiedAdvisory 5)) ∧
    (failed.slots 0).bind ProfileSlot.observedReason =
      some (.expiry .clockReadFailed (.verifiedAdvisory 5)) := by decide +kernel

end MoreTraces

end Rpc

end Execution

end Profile

end UPProtocol
