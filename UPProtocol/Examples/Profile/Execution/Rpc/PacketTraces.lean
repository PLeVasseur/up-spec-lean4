-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Packet, deadline, clock-domain, and owner-release traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering CRC packet delivery, deadline equality orderings,
clock-read failures and rollback, expiry diagnostic precedence, and owner release.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Examples.Profile.Execution.Rpc.Common

#guard pOutcome (sendTo (pBase pProtInv) pOk) == pDelivOk

set_option maxRecDepth 6000 in
/-- CRC-checked response completes the call. -/
theorem checked_packet_success : pOutcome (sendTo (pBase pProtInv) pOk) = pDelivOk := by
  decide +kernel

section PacketTraces

set_option maxRecDepth 6000 in
/-- All six timer orderings plus a split batch on one pending no-peer call. -/
theorem deadline_equality_all_orders :
    let s1 := pBase pProtInv
    let c := ClockSample.both 110
    let timer : ProfileEvent := .act 0 0 .closeDeadline
    let ok : ProfileEvent := .deliver 0 0 pOk
    let empty := stepInstant s1 c []
    let timersOnly := stepInstant s1 c [.closeDue, timer]
    let refused := stepInstant s1 c [timer, .deliver 0 0 (pAbsent 0), .closeDue]
    let advisory := stepInstant s1 c [.closeDue, .deliver 0 0 (pAdv 3), timer]
    let cancel := stepInstant s1 c [.closeDue, timer, .act 0 0 (.abandon {})]
    let o1 := stepInstant s1 c [.closeDue, timer, ok]
    let o2 := stepInstant s1 c [timer, .closeDue, ok]
    let o3 := stepInstant s1 c [ok, .closeDue, timer]
    let o4 := stepInstant s1 c [ok, timer, .closeDue]
    let o5 := stepInstant s1 c [timer, ok, .closeDue]
    let o6 := stepInstant s1 c [.closeDue, ok, timer]
    let splitBatch := stepInstant (stepInstant s1 c [timer]) c [.closeDue, ok]
    let after := stepInstant empty (ClockSample.both 111) []
    pOutcome empty = none ∧ pOutcome timersOnly = none ∧
    pOutcome refused = none ∧ pOutcome advisory = none ∧
    (advisory.slots 0).bind ProfileSlot.lastAdvisory = some 3 ∧
    pOutcome cancel = some .abandoned ∧
    pOutcome o1 = pDelivOk ∧ pOutcome o2 = pDelivOk ∧ pOutcome o3 = pDelivOk ∧
    pOutcome o4 = pDelivOk ∧ pOutcome o5 = pDelivOk ∧ pOutcome o6 = pDelivOk ∧
    pOutcome splitBatch = pDelivOk ∧
    (o1.slots 0).bind ProfileSlot.logicalClosedAt = some 110 ∧
    pOutcome after = pExpired ∧
    (after.slots 0).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (after.slots 0).bind ProfileSlot.timeoutDiag = some .deadline := by decide +kernel

set_option maxRecDepth 6000 in
/-- Clock domains, all on full
`stepProfile` executions:
1. A failed wall read with a rolled-back monotonic value (99 after 100) expires the pending call,
   counts one deadline-clock failure and no frame refusal; later recovery cannot revive it and the
   recovered success counts as late.
2. A failed wall read with a valid monotonic value does the same.
3. An ordinary wall-clock backward adjustment while monotonic advances is NOT rollback.
4. A rolled-back monotonic value with a readable wall is a failed monotonic read: the step still
   runs (the success is accepted), and `monoNow` is not rolled back.
5. Abandon at `D + 1` still commits `DeadlineExceeded`. -/
theorem clock_domains_failed_read_and_rollback :
    let s1 := pBase pProtInv
    let rollFail := stepProfile s1 ⟨some 99, none⟩ .closeDue
    let recovered := stepProfile rollFail (ClockSample.both 106) (.deliver 0 0 pOk)
    let failedRead := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let wallAdjust := stepProfile (stepProfile s1 (ClockSample.both 105)
      (.deliver 0 0 (pAbsent 14))) ⟨some 106, some 102⟩ (.deliver 0 0 pOk)
    let monoBack := stepProfile s1 ⟨some 99, some 103⟩ (.deliver 0 0 pOk)
    let dueClosed := stepProfile s1 (ClockSample.both 111) (.act 0 0 (.abandon {}))
    pOutcome rollFail = pExpired ∧
    (rollFail.slots 0).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    rollFail.ingress.deadlineClockFailures = 1 ∧
    rollFail.ingress.totalClientRefusals = 0 ∧
    rollFail.routeFaults pMeth .deadlineClockFailure = 1 ∧
    pOutcome recovered = pExpired ∧ recovered.ingress.lateResponses = 1 ∧
    pOutcome failedRead = pExpired ∧ failedRead.ingress.deadlineClockFailures = 1 ∧
    failedRead.ingress.wireExpired = 0 ∧ failedRead.ingress.wallClockInvalid = 0 ∧
    pOutcome wallAdjust = pDelivOk ∧
    pOutcome monoBack = pDelivOk ∧ monoBack.monoNow = 100 ∧
    pOutcome dueClosed = pExpired := by decide +kernel

set_option maxRecDepth 6000 in
/-- A failed clock still serves the caller: after a clock-failure expiry, observe
with a still-unreadable wall serves the committed result (no observation time); cleanup and
lease drop with unreadable wall make the slot reusable. After a good-sample success, observation
and cleanup, a lease drop with a failed sample frees the lease. A concurrent failed deadline read
is ordered before an arrival in the same step: the call expires and the arrival counts as late,
with no frame refusal. -/
theorem clock_failure_still_serves_caller :
    let s1 := pBase pProtInv
    let failed := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let obs := stepProfile failed (ClockSample.wallFailed 106) (.act 0 0 .observe)
    let cleaned := stepProfile obs (ClockSample.wallFailed 107) (.act 0 0 (.cleanup pAll))
    let dropped := stepProfile cleaned (ClockSample.wallFailed 108) (.act 0 0 .dropLease)
    let good := runProfile [(ClockSample.both 100, .invoke 0 pProtInv none pBinding),
      (ClockSample.both 100, .act 0 0 (.submit .ok)),
      (ClockSample.both 102, .deliver 0 0 pOk),
      (ClockSample.both 103, .act 0 0 .observe),
      (ClockSample.both 104, .act 0 0 (.cleanup pAll))]
    let goodDrop := stepProfile good (ClockSample.wallFailed 105) (.act 0 0 .dropLease)
    let concurrent := stepProfile s1 (ClockSample.wallFailed 105) (.deliver 0 0 pOk)
    (obs.slots 0).bind ProfileSlot.observed =
      some (ProfileDelivery.ofUCode .deadlineExceeded) ∧
    (obs.slots 0).bind ProfileSlot.observedAt = none ∧
    (cleaned.slots 0).map ProfileSlot.owned = some [] ∧
    (dropped.slots 0).map slotAvailable = some true ∧
    (goodDrop.slots 0).map ProfileSlot.leaseHeld = some false ∧
    (goodDrop.slots 0).map slotAvailable = some true ∧
    pOutcome concurrent = pExpired ∧ concurrent.ingress.lateResponses = 1 ∧
    concurrent.ingress.wallClockInvalid = 0 ∧ concurrent.ingress.wireExpired = 0 := by
  decide +kernel

set_option maxRecDepth 6000 in
/-- Expiry diagnostic precedence: an advisory followed by an ordinary refusal and
then a failed clock read names the advisory, with cause `clockReadFailed`; the same history
expiring strictly after `D` names the same advisory. With only an ordinary refusal, a failed read
names that refusal; with no history, expiry alone. -/
theorem expiry_diagnostic_precedence_trace :
    let s1 := pBase pProtInv
    let hist := stepProfile (stepProfile s1 (ClockSample.both 102) (.deliver 0 0 (pAdv 5)))
      (ClockSample.both 103) (.deliver 0 0 (pAbsent 16))
    let viaClock := stepProfile hist (ClockSample.wallFailed 104) .closeDue
    let viaDeadline := stepProfile hist (ClockSample.both 111) .closeDue
    let ordOnly := stepProfile (stepProfile s1 (ClockSample.both 102)
      (.deliver 0 0 (pAbsent 16))) (ClockSample.wallFailed 104) .closeDue
    let bare := stepProfile s1 (ClockSample.wallFailed 104) .closeDue
    (viaClock.slots 0).bind ProfileSlot.timeoutDiag = some (.verifiedAdvisory 5) ∧
    (viaClock.slots 0).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    (viaDeadline.slots 0).bind ProfileSlot.timeoutDiag = some (.verifiedAdvisory 5) ∧
    (viaDeadline.slots 0).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (ordOnly.slots 0).bind ProfileSlot.timeoutDiag =
      some (.ordinaryRefusal (.unprotected 16)) ∧
    (bare.slots 0).bind ProfileSlot.timeoutDiag = some .deadline := by decide +kernel

set_option maxRecDepth 6000 in
/-- Owner release follows use state: a cleanup naming all owners ready on a
pending call frees nothing, and a later result still completes it. After delivery and before
observation with a live lease, only request storage is freed; result and callback storage stay
charged until observation. The slot is reusable only after the lease drops. -/
theorem owner_release_follows_use_state :
    let s1 := pBase pProtInv
    let early := stepProfile s1 (ClockSample.both 101) (.act 0 0 (.cleanup pAll))
    let done := stepProfile early (ClockSample.both 102) (.deliver 0 0 pOk)
    let partly := stepProfile done (ClockSample.both 103) (.act 0 0 (.cleanup pAll))
    let lateArr := stepProfile partly (ClockSample.both 104) (.deliver 0 0 pOk)
    let observed := stepProfile lateArr (ClockSample.both 105) (.act 0 0 .observe)
    let full := stepProfile observed (ClockSample.both 106) (.act 0 0 (.cleanup pAll))
    let reuse := stepProfile full (ClockSample.both 107) (.act 0 0 .dropLease)
    (early.slots 0).map ProfileSlot.owned = some [.request, .result, .callback] ∧
    pOutcome done = pDelivOk ∧
    (partly.slots 0).map ProfileSlot.owned = some [.result, .callback] ∧
    lateArr.ingress.lateResponses = 1 ∧
    (lateArr.slots 0).map ProfileSlot.owned = some [.result, .callback] ∧
    (full.slots 0).map ProfileSlot.owned = some [] ∧
    (full.slots 0).map slotAvailable = some false ∧
    (reuse.slots 0).map slotAvailable = some true := by decide +kernel

end PacketTraces

end Rpc

end Execution

end Profile

end UPProtocol
