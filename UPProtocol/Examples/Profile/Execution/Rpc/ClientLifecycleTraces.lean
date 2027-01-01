-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Client lifecycle, ledger, and tenure boundary traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering peer-loss reports, invocation validation, competing
terminal orders, unified fault ledgers, empty instants, retained image controls, and tenures.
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
/-- Exact zero applies to this handoff only. Peer loss and zero reports commit named errors.
Reports for earlier generations and substitutes are inert. -/
theorem reports_and_peer_loss :
    let exactBase := pBase pProtInv (some peer) { pBinding with exactReceivers := true }
    let ordinary := pBase pProtInv (some peer)
    let report := fun m gen event => stepProfile m (.both 103) (.act 0 gen (.report event))
    let absent := report exactBase 0 (.exact 0 0)
    let lost := report ordinary 0 (.peerFailure peer)
    let during := sendTo ordinary { (pAbsent 10) with
      peer := some peer
      lostDuringCheck := some peer }
    let ok := { pOk with peer := some peer }
    let seen := stepProfile absent (.both 104) (.act 0 0 .observe)
    let keep := report (sendTo exactBase ok) 0 (.exact 0 0)
    (seen.slots 0).bind ProfileSlot.observedReason = some (.localFailure .noServer) ∧
    (seen.slots 0).bind ProfileSlot.observed = some (ProfileDelivery.ofUCode .unavailable) ∧
    (lost.slots 0).bind ProfileSlot.localFailure = some .peerLost ∧
    (during.slots 0).bind ProfileSlot.localFailure = some .peerLost ∧
    during.ingress.unprotectedResponses = 1 ∧
    (sendTo during ok 104).ingress.lateResponses = 1 ∧
    (sendTo lost ok 104).ingress.lateResponses = 1 ∧
    (sendTo absent ok 104).ingress.lateResponses = 1 ∧ pOutcome keep = pDelivOk ∧
    pOutcome (report ordinary 0 (.exact 0 0)) = none ∧
    pOutcome (report exactBase 0 (.estimate 0)) = none ∧
    pOutcome (report exactBase 0 (.exact 0 1)) = none ∧
    pOutcome (report exactBase 0 (.exact 1 0)) = none ∧
    pOutcome (report exactBase 1 (.exact 0 0)) = none ∧
    pOutcome (report ordinary 0 (.restart ⟨pMeth,6⟩)) = none ∧
    (report ordinary 0 (.restart ⟨pMeth,8⟩)).ingress.totalClientRefusals = 0 ∧
    ((report ordinary 0 (.restart ⟨pMeth,8⟩)).slots 0).bind ProfileSlot.localFailure =
      some .peerLost ∧
    pOutcome (report ordinary 0 (.peerFailure ⟨pMeth,8⟩)) = none := by decide +kernel

set_option maxRecDepth 6000 in
/-- TTL zero, method validation and rounded range failure remain distinct before traffic. -/
theorem named_validation_failure :
    let check := fun inv => stepProfile (pBase inv) (.both 101) (.act 0 0 .observe)
    let zero := check { pInv with micros := 0 }
    let bad := check { pInv with method := pSrc }
    let large := check { pInv with micros := 4294967295001 }
    let small := check { pInv with micros := 1 }
    (zero.slots 0).bind ProfileSlot.observed = some (ProfileDelivery.ofUCode .invalidArgument) ∧
    (zero.slots 0).bind ProfileSlot.observedReason = some (.localFailure .zeroTtl) ∧
    (bad.slots 0).bind ProfileSlot.observedReason = some (.localFailure .method) ∧
    (large.slots 0).bind ProfileSlot.observedReason = some (.localFailure .ttlRange) ∧
    zero.traffic = [] ∧ bad.traffic = [] ∧ large.traffic = [] ∧
    small.traffic.map Request.ttl = [1] := by decide +kernel

set_option maxRecDepth 6000 in
/-- At equality the earlier of abandonment and acceptance wins. Both abandon actions
consume the lease. Only a completed return pass and an ended call permit reuse. -/
theorem competing_terminal_orders :
    let m := pBase pProtInv
    let abandon := ProfileEvent.act 0 0 (.abandon pAll)
    let accept := ProfileEvent.deliver 0 0 pOk
    let a := stepInstant m (.both 110) [abandon,accept]
    let b := stepInstant m (.both 110) [accept,abandon]
    let later := stepProfile b (.both 111) (.invoke 0 pInv)
    pOutcome a = some .abandoned ∧ a.ingress.lateResponses = 1 ∧
    pOutcome b = pDelivOk ∧ (a.slots 0).map slotAvailable = some true ∧
    (b.slots 0).map slotAvailable = some true ∧ later.next = 2 := by decide +kernel

set_option maxRecDepth 6000 in
/-- Single entry and unified ledger: every arrival enters through `deliver` -> `deliverIngress`,
and each refusal debits exactly its own cause, flat and route-keyed. -/
theorem single_entry_and_unified_ledger :
    let s0 := pBase pProtInv
    let lateSys := stepProfile s0 (ClockSample.both 111) .closeDue
    let afterLate := stepProfile lateSys (ClockSample.both 112) (.deliver 0 0 pOk)
    let unprotSys := stepProfile s0 (ClockSample.both 102)
      (.deliver 0 0 (pAbsent 16))
    let unrelEv : ArrivalEvidence :=
      { response := { pAns with reqid := 99 }, responseCreatedAt := 101,
        outer := pOk.outer }
    let unrelSys := stepProfile s0 (ClockSample.both 102) (.deliver 0 0 unrelEv)
    afterLate.ingress.lateResponses = 1 ∧
    afterLate.ingress.totalClientRefusals = 1 ∧
    afterLate.routeFaults pMeth (.client .late) = 1 ∧
    afterLate.routeFaults pMeth (.client .unprotected) = 0 ∧
    unprotSys.ingress.unprotectedResponses = 1 ∧
    unprotSys.ingress.totalClientRefusals = 1 ∧
    unprotSys.routeFaults pMeth (.client .unprotected) = 1 ∧
    unrelSys.ingress.unrelatedResponses = 1 ∧
    unrelSys.ingress.totalClientRefusals = 1 := by decide +kernel

set_option maxRecDepth 6000 in
/-- Saturating route-keyed fault observation: with an exact ghost total already at
`2^32 − 1`, a further late response raises the exact total to `2^32` while the observed counter
stays at `2^32 − 1`; below the ceiling an increment is observed. -/
theorem fault_observation_saturates :
    let s0 := stepProfile (pBase pProtInv) (ClockSample.both 111) .closeDue
    let full := { s0 with routeFaults := fun _ _ => faultCeiling }
    let afterFull := stepProfile full (ClockSample.both 112) (.deliver 0 0 pOk)
    let afterLow := stepProfile s0 (ClockSample.both 112) (.deliver 0 0 pOk)
    afterFull.routeFaults pMeth (.client .late) = 2 ^ 32 ∧
    faultObservation afterFull pMeth (.client .late) = 2 ^ 32 - 1 ∧
    faultObservation afterLow pMeth (.client .late) = 1 := by decide +kernel

set_option maxRecDepth 6000 in
/-- Empty-instant regression: `stepInstant _ clk []` keeps a pending call at
`D = 110` pending, expires it at `111`, debits a failed wall read (`wallFailed 105`) once with zero
frame charges, is idempotent under repeated identical samples, and ensures recovery at wall `109`
never revives either expired call. -/
theorem empty_instant_regression :
    let s1 := pBase pProtInv
    let at110 := stepInstant s1 (ClockSample.both 110) []
    let at111 := stepInstant s1 (ClockSample.both 111) []
    let at111Again := stepInstant at111 (ClockSample.both 111) []
    let revAfter111 := stepInstant at111 (ClockSample.both 109) [.deliver 0 0 pOk]
    let fail105 := stepInstant s1 (ClockSample.wallFailed 105) []
    let fail105Again := stepInstant fail105 (ClockSample.wallFailed 105) []
    let revAfterFail := stepInstant fail105 (ClockSample.both 109) [.deliver 0 0 pOk]
    pOutcome at110 = none ∧
    pOutcome at111 = pExpired ∧
    (at111.slots 0).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (at111.slots 0).bind ProfileSlot.logicalClosedAt = some 110 ∧
    at111.ingress.totalClientRefusals = 0 ∧
    at111Again = at111 ∧
    pOutcome revAfter111 = pExpired ∧ revAfter111.ingress.lateResponses = 1 ∧
    pOutcome fail105 = pExpired ∧
    (fail105.slots 0).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    fail105.ingress.deadlineClockFailures = 1 ∧
    fail105.ingress.totalClientRefusals = 0 ∧
    fail105.routeFaults pMeth .deadlineClockFailure = 1 ∧
    fail105Again = fail105 ∧
    pOutcome revAfterFail = pExpired ∧ revAfterFail.ingress.lateResponses = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    by simpa [stepInstant] using closeAllDue_idem _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simpa [stepInstant] using closeAllDue_idem _ _,
    ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 6000 in
/-- Distinguish valid empty success data from an empty or absent physical image. The CRC
check rejects a modified result even if the outer status still agrees. -/
theorem retained_image_controls :
    let base := pBase pProtInv
    let empty := pEv { pAns with body := some [] } (pReply 0 0 0 [])
    let fake := pEv { pAns with body := some [] } []
    let forged := pEv pAborted ((pReply 3 10 5 []).set 29 2)
    let first := sendTo base forged
    let twice := sendTo first forged 103
    pOutcome (sendTo base empty) = some (.delivered { code := 0, bytes := some [] }) ∧
    (sendTo base fake).ingress.wireCorrupt = 1 ∧
    (sendTo base { empty with outer := none }).ingress.unprotectedResponses = 1 ∧
    pOutcome twice = none ∧ twice.ingress.wireCorrupt = 2 ∧
    twice.routeFaults pMeth (.client .wireCorrupt) = 2 ∧
    twice.returns.charged = [(1,.client pMeth 1),(0,.client pMeth 1)] := by decide +kernel

set_option maxRecDepth 6000 in
/-- Each pending call expires once. Recovery and repeated failures cannot double count. -/
theorem two_pending_failed_read :
    let start := stepInstant {} (.both 100) [.invoke 0 pInv,.invoke 1 pInv]
    let failed := stepInstant start (.wallFailed 101) [.closeDue,.closeDue]
    let again := stepProfile failed (.wallFailed 102) .closeDue
    pOutcome again = pExpired ∧ (again.slots 1).bind ProfileSlot.outcome = pExpired ∧
    again.ingress.deadlineClockFailures = 2 ∧ again.ingress.totalClientRefusals = 0 ∧
    again.routeFaults pMeth .deadlineClockFailure = 2 := by decide +kernel

set_option maxRecDepth 6000 in
/-- A valid-looking copy cannot start an unsent or reused tenure. -/
theorem transfer_boundary :
    let openCall := stepProfile {} (.both 100) (.invoke 0 pProtInv none pBinding)
    let before := sendTo openCall pOk
    let pre := stepProfile before (.both 103) (.act 0 0 (.submit .ok))
    let win := sendTo pre pOk 104
    let next := stepInstant win (.both 105) [.act 0 0 (.abandon pAll), .invoke 0 pInv]
    let late := sendTo next pOk 106
    before.ingress.preSendResponses = 1 ∧ pOutcome before = none ∧
    pOutcome win = pDelivOk ∧ late.ingress.lateResponses = 1 ∧ pOutcome late = none ∧
    (late.slots 0).bind ProfileSlot.lastOrdinary = none := by decide +kernel

end MoreTraces

end Rpc

end Execution

end Profile

end UPProtocol
