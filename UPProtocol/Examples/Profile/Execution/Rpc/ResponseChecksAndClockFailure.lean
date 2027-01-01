-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Response checks, clock-failure keying, and pending lease-drop traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering stale sender caches, plain encoding width bounds,
resolved-method clock-failure keying, and pending lease drops.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Examples.Profile.Execution.Rpc.Common

section ResponseChecksAndClockFailure

/-- Differential trace. A stale cached sender set no longer refuses a reply from the
declared sender with the derived ID (formerly a false `identityMismatch`). A reply carrying an
ID outside the plan's declared set is still refused as undeclared, and the undeclared raw alias
is still refused for membership, whatever the cache holds
(`req~ssr-e2e-undeclared-id-refused~1`). -/
theorem stale_numbers_no_false_identity_refusal :
    let stale := pBase pProtInv none { protection := some { pCfg with numbers := ⟨5,[5]⟩ } }
    let good := sendTo stale pOk
    let other := sendTo stale (pEv pAns (pReply 0 0 0 [1] pTag 5))
    let alias := sendTo stale { pOk with rawSource := pBare }
    pOutcome good = pDelivOk ∧ good.ingress.totalClientRefusals = 0 ∧
    good.ingress.identityMismatch = 0 ∧
    pOutcome other = none ∧ other.ingress.undeclaredId = 1 ∧
    other.ingress.identityMismatch = 0 ∧
    pOutcome alias = none ∧ alias.ingress.undeclaredSource = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Concrete trace. The checked adapter refuses
`65536` and keeps the opaque top value `65535`. A route selecting `65535` delivers a matching
payload and refuses one tagged `65536` as an encoding mismatch. -/
theorem plain_encoding_width :
    let top := pBase pInv none { plain := .serialized 65535 }
    let wide := sendTo top { pPlain with outer := some (.serialized 65536 [1] true) }
    PlainWire.serialized? 65536 = none ∧
    (PlainWire.serialized? 65535).map PlainWire.encoding = some 65535 ∧
    pOutcome (sendTo top { pPlain with outer := some (.serialized 65535 [1] true) }) =
      pDelivOk ∧
    pOutcome wide = none ∧ wide.ingress.encoding = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Concrete trace. A call to the empty-host alias of the method
resolves to the method. A tied encoding refusal and the later failed wall read count under the
same resolved method, never under the alias. The expiry counts once and adds no frame refusal,
and a repeated failure on the now terminal slot changes nothing. -/
theorem clock_failure_keyed_by_resolved_method :
    let s := sendTo (pBase { pInv with method := pBare, localAuthority := "b" })
      { pPlain with outer := some (.serialized 1 [1] true) }
    let t := stepProfile s (.wallFailed 106) .closeDue
    let again := stepProfile t (.wallFailed 107) .closeDue
    resolveLocal "b" pBare = pMeth ∧
    pOutcome t = pExpired ∧ t.ingress.encoding = 1 ∧ t.ingress.totalClientRefusals = 1 ∧
    t.ingress.deadlineClockFailures = 1 ∧
    faultObservation t pMeth (.client .encoding) = 1 ∧
    faultObservation t pMeth .deadlineClockFailure = 1 ∧
    faultObservation t pBare .deadlineClockFailure = 0 ∧
    again.ingress.deadlineClockFailures = 1 ∧
    faultObservation again pMeth .deadlineClockFailure = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end ResponseChecksAndClockFailure

private def cancelInvocation : Invocation :=
  { source := ⟨"client", 1, 1, 1, 0⟩, method := ⟨"server", 2, 1, 1, 1⟩, micros := 10000,
    payload := some [1], protectedRoute := false }

private def cancelResponse : ArrivalEvidence :=
  { response :=
      ⟨1, 0, cancelInvocation.method, cancelInvocation.source, 10, .cs4, some 0, some [9], none⟩
    responseCreatedAt := 101
    rawSource := cancelInvocation.method
    outer := some (.serialized 0 [9] true)
    ageRead := .sameAsDeadline }

private def cancelPass : Pass := { ready := [.request, .result, .callback] }

/-- A lease drop at 101 on the call pending since 100 cancels it: the response
arriving at 102 is counted late and never becomes the outcome, nothing is observable, and the
slot is reusable only as an abandoned call whose owners were released. Control: without the
drop the same response is delivered at 102 and observed at 103, and the slot is not reusable
while the lease is held. -/
theorem pending_lease_drop_regression :
    let m0 := stepInstant {} (.both 100)
      [.invoke 0 cancelInvocation none {}, .act 0 0 (.submit .ok)]
    let m1 := stepProfile m0 (.both 101) (.act 0 0 .dropLease)
    let m2 := stepProfile m1 (.both 102) (.deliver 0 0 cancelResponse)
    let m3 := stepInstant m2 (.both 103)
      [.act 0 0 .observe, .act 0 0 (.cleanup cancelPass)]
    let c2 := stepProfile m0 (.both 102) (.deliver 0 0 cancelResponse)
    let c3 := stepInstant c2 (.both 103)
      [.act 0 0 .observe, .act 0 0 (.cleanup cancelPass)]
    (m1.slots 0).map (fun s => (s.leaseHeld, s.outcome)) = some (false, some .abandoned) ∧
    (m2.slots 0).map (·.outcome) = some (some .abandoned) ∧
    m2.ingress.lateResponses = 1 ∧ m1.ingress.lateResponses = 0 ∧
    (m3.slots 0).map (fun s => (s.observed.isSome, s.owned, slotAvailable s)) =
      some (false, [], true) ∧
    c2.ingress.lateResponses = 0 ∧
    (c2.slots 0).map (fun s => (s.leaseHeld, s.outcome == some .abandoned,
      s.outcome.isSome)) = some (true, false, true) ∧
    (c3.slots 0).map (fun s => (s.observed.isSome, slotAvailable s)) =
      some (true, false) := by
  decide +kernel

end Rpc

end Execution

end Profile

end UPProtocol
