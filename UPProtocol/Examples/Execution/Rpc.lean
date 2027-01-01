-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Execution.Rpc

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Execution.Rpc`

Relocated from `UPProtocol.Thm.Execution.Rpc` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Execution

namespace Rpc

private def w4Src : Uri := ⟨"a", 5, 1, 1, 0⟩

private def w4Meth : Uri := ⟨"b", 7, 1, 1, 1⟩

private def w4Inv : Invocation := { method := w4Meth, source := w4Src, micros := 10000 }

private def w4Ans : Response :=
  ⟨1, 0, w4Meth, w4Src, 10, .cs4, some (RawCode.ofUCode .ok), some [1], none⟩

private def passes : Prerequisites := ⟨true, true, true, true⟩

private def req (prot : Bool) : Request :=
  ⟨0, 100, w4Meth, w4Src, 10, .cs4, none, prot, false⟩

private def sentCall (prot : Bool) : Slot :=
  drive (beginCall 0 0 100 { w4Inv with protectedRoute := prot }) 0 100 (.submit .ok)

private def packet (r : Request) (t : Nat) (a : Response) (outer : Outer) (wire : ResponseWire) :
    Arrival :=
  let c : ResponseCopy := ⟨1, a, outer, some 100, some t⟩
  ⟨c, ⟨r, 0, t, c, passes, wire⟩⟩

private def receipt (t : Nat) : RequestReceipt :=
  ⟨req false, t, passes, .absent, true, false, .unchecked, false⟩

private def aborted : Response := { w4Ans with code := some 10 }

private def protectedReply (t : Nat) (w : ResponseWire) : Action :=
  let c : ResponseCopy := ⟨t, aborted, .header, some 100, some t⟩
  .response ⟨c, ⟨req true, 0, t, c, passes, w⟩⟩

/--  (`lateCancel`, `latePoll`, `otherSlot`):
for a call created at 100 with TTL 10, abandoning at 111 commits `DeadlineExceeded` (with
`dropped = true` recorded independently), polling at 111 commits `DeadlineExceeded`, and
invoking in the other slot at 111 closes slot `false` with `DeadlineExceeded`. -/
theorem defeats_late_cancel_and_other_slot :
    let started := drive (beginCall 0 0 100 w4Inv) 0 100 (.submit .ok)
    let afterAbandon := drive started 0 111 (.abandon {})
    let afterPoll := drive started 0 111 .poll
    let sys := run [(100, .invoke false w4Inv), (111, .invoke true w4Inv)]
    afterAbandon.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    afterAbandon.dropped = true ∧
    afterPoll.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    ((sys.slots false).map Slot.outcome) =
      some (some (.delivered (Delivery.ofUCode .deadlineExceeded))) := by decide

/--  (`unknownCode`):
received unrecognized signed 32-bit statuses `17` and `-1` propagate intact through `consume`
and `drive` without collapsing to `Ok` or `Unknown`, while mismatched decoded details are exposed
separately in `mismatchedDetails`. -/
theorem unknown_signed_codes_reach_caller :
    let started := drive (beginCall 0 0 100 w4Inv) 0 100 (.submit .ok)
    let r17 : Response := { w4Ans with code := some 17 }
    let rNeg : Response :=
      { w4Ans with
        code := some (-1)
        parsed := some { code := 14, message := some "mismatch" } }
    RawCode.toUCode? (17 : RawCode) = none ∧
    RawCode.toUCode? (-1 : RawCode) = none ∧
    (drive started 0 101 (.response (packet (req false) 101 r17 .plain .unchecked))).outcome =
      some (.delivered ⟨17, some [1], none, none, none, none⟩) ∧
    (drive started 0 101 (.response (packet (req false) 101 rNeg .plain .unchecked))).outcome =
      some (.delivered ⟨-1, some [1], none, some { code := 14, message := some "mismatch" },
        none, none⟩) := by decide

/--  (`fakeAdvisory`, `noAdvisoryTag`):
a refused/unprotected arrival NEVER populates `advisory`; an admitted non-terminal `.advisory k`
keeps the call pending and wins `timeoutReason`; and an admitted `.finalRefusal k` terminates
with `Aborted` AND `finalRefusalKind = some k`, distinct from an ordinary `.terminal` `Aborted`. -/
theorem advisory_refusal_and_final_tag_distinct :
    let pinv := { w4Inv with protectedRoute := true }
    let ps := drive (beginCall 0 0 100 pinv) 0 100 (.submit .ok)
    let unprot := packet (req true) 101 aborted .plain .unchecked
    let advResp := packet (req true) 101 aborted .header (.advisory .aborted 7)
    let finalResp := packet (req true) 101 aborted .header (.final .aborted 2)
    let ordAborted := packet (req true) 101 aborted .header (.ordinary .aborted)
    (drive ps 0 101 (.response unprot)).advisory = none ∧
    (drive ps 0 101 (.response unprot)).outcome = none ∧
    (drive ps 0 101 (.response unprot)).refused = 1 ∧
    (drive ps 0 101 (.response advResp)).advisory = some 7 ∧
    (drive ps 0 101 (.response advResp)).outcome = none ∧
    timeoutReason (drive ps 0 101 (.response advResp)) = .advisory 7 ∧
    (drive ps 0 101 (.response finalResp)).outcome =
      some (.delivered { code := RawCode.ofUCode .aborted, finalRefusalKind := some 2 }) ∧
    (drive ps 0 101 (.response ordAborted)).outcome =
      some (.delivered
        { code := RawCode.ofUCode .aborted
          bytes := some [1]
          finalRefusalKind := none }) := by decide

/--  (`lateHandler`):
transport receipt is explicit and checks request TTL; a request created at 100 with TTL 10
cannot be admitted at 112 (refused with `DeadlineExceeded`) nor dispatched without prior timely
receipt, whereas timely receipt at 105 admits dispatch. -/
theorem explicit_transport_receipt_blocks_late_dispatch :
    let lateNoRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (112, .dispatch 0)]
    let lateRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (112, .receive 0 (receipt 112)), (112, .dispatch 0)]
    let timelyRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (105, .receive 0 (receipt 105)), (108, .dispatch 0)]
    lateNoRecv.dispatched = [] ∧
    lateRecv.dispatched = [] ∧
    lateRecv.refusals = [.deadlineExceeded, .notFound] ∧
    timelyRecv.dispatched = [0] := by decide

/-- An admitted advisory followed by an ordinary refusal and then a failed deadline-clock read
still names the advisory in `timeoutReason` while recording `clockFailed = true`; without an
advisory, a prior ordinary refusal survives `.clockFailed` intact. -/
theorem clockFailed_advisory_and_refusal_trace :
    let pinv := { w4Inv with protectedRoute := true }
    let ps := drive (beginCall 0 0 100 pinv) 0 100 (.submit .ok)
    let advResp := protectedReply 101 (.advisory .aborted 5)
    let ordRef := protectedReply 102 (.rejected .unauthenticated)
    let sAdv := drive (drive (drive ps 0 101 advResp) 0 102 ordRef) 0 103 .clockFailed
    let sRef := drive (drive ps 0 102 ordRef) 0 103 .clockFailed
    sAdv.clockFailed = true ∧
    sAdv.outcome = some (.delivered { code := 4, timeout := some (.advisory 5) }) ∧
    timeoutReason sAdv = .advisory 5 ∧
    sRef.clockFailed = true ∧
    sRef.outcome = some (.delivered { code := 4, timeout := some (.refused .unauthenticated) }) ∧
    timeoutReason sRef = .refused .unauthenticated := by decide

/-- Missing required success bytes, including a missing protected header, keep the call open.
A permitted plain absence, a present empty value and a plain error without bytes all pass. -/
theorem payload_admission_trace :
    let missing := { w4Ans with code := none, body := none }
    let optional := { req false with allowAbsentPayload := true }
    let caller := drive (beginCall 0 0 100 { w4Inv with allowAbsentPayload := true })
      0 100 (.submit .ok)
    let take := fun (s : Slot) (x : Arrival) => (drive s 0 101 (.response x)).outcome
    let plain := take (sentCall false)
    let protectedTake := take (sentCall true)
    plain (packet (req false) 101 missing .absent .unchecked) = none ∧
    plain (packet (req false) 101 w4Ans .plain .unchecked) = none ∧
    protectedTake (packet (req true) 101 missing .absent (.ordinary .ok)) = none ∧
    protectedTake (packet (req true) 101 w4Ans .plain (.ordinary .ok)) = none ∧
    protectedTake (packet (req true) 101 w4Ans .header .unchecked) = none ∧
    take caller (packet optional 101 missing .absent .unchecked) =
      some (.delivered (Delivery.ofUCode .ok)) ∧
    plain (packet (req false) 101 { missing with body := some [] } .plain .plainChecked) =
      some (.delivered { code := 0, bytes := some [] }) ∧
    plain (packet (req false) 101 { missing with code := some (-1) } .absent .unchecked) =
      some (.delivered { code := -1 }) := by decide

/-- A wrong status, a fabricated kind, and an advisory outside the closed range all fail
independently, even with a matching request, header and fresh response. -/
theorem invalid_refusal_trace :
    let apply := fun a w => drive (sentCall true) 0 101
      (.response (packet (req true) 101 a .header w))
    let refused := fun (s : Slot) => s.outcome.isNone && s.advisory.isNone && s.refused == 1
    refused (apply w4Ans (.final .aborted 2)) ∧
    refused (apply w4Ans (.final .aborted 999)) ∧
    refused (apply aborted (.final .aborted 999)) ∧
    refused (apply aborted (.advisory .aborted 0)) ∧
    refused (apply aborted (.advisory .aborted 8)) ∧
    refused (apply aborted (.final .internal 2)) ∧
    refused (apply aborted (.ordinary .internal)) ∧
    refused (apply { w4Ans with code := some 17 } (.ordinary .unknown)) ∧
    (apply { w4Ans with code := none } (.ordinary .ok)).outcome =
      some (.delivered { code := 0, bytes := some [1] }) := by decide

/-- Changing only one binding leaves the pre-tie slot untouched, including its callback.
The unchanged packet can still complete that same tenure. -/
theorem rejects_unbound_evidence :
    let s := drive (sentCall false) 0 101 (.register 3)
    let x := packet (req false) 101 w4Ans .plain .plainChecked
    let rx := fun a => drive s 0 101 (.response a)
    let e := x.evidence
    let c := x.packet
    rx { x with evidence := { e with request := req true } } = s ∧
    rx { x with evidence := { e with tenure := 1 } } = s ∧
    rx { x with evidence := { e with sample := 102 } } = s ∧
    rx { x with packet := { c with serial := 2 } } = s ∧
    rx { x with packet := { c with response := { w4Ans with body := some [] } } } = s ∧
    rx { x with packet := { c with ageRead := some 102 } } = s ∧
    rx { x with evidence := { e with gates := { passes with peer := false } } } = s ∧
    (rx x).outcome = some (.delivered (consume w4Ans)) := by
  decide +kernel

/-- A tied positive-TTL packet needs both wall inputs. Zero skips age, but never waives
the independent caller deadline or positive request timeout. -/
theorem independent_age_and_acceptance :
    let take := fun t ttl born readAt member =>
      let c : ResponseCopy := ⟨3, { w4Ans with ttl }, .plain, born, readAt⟩
      let e := ResponseEvidence.mk (req false) 0 t c { passes with member } .plainChecked
      drive (sentCall false) 0 t (.response ⟨c, e⟩)
    let success := some (End.delivered (consume w4Ans))
    (take 101 1 none (some 100) true).outcome = none ∧
    (take 101 1 (some 99) none true).outcome = none ∧
    (take 101 1 (some 99) (some 101) true).outcome = none ∧
    (take 101 1 none none false).lastRefusal = some .ageUnavailable ∧
    (take 110 1 (some 99) (some 100) true).outcome = success ∧
    (take 110 0 none none true).outcome = success ∧
    (take 111 0 none none true).outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    (prepare 0 100 { w4Inv with micros := 0 }).toOption = none := by decide

/-- Competing failures stop at the first gate. A false decode flag is inapplicable only
when no application bytes are present. A different request or receipt time cannot pass. -/
theorem request_gate_precedence :
    let r := { req true with payload := some [7], method := { w4Meth with host := "" } }
    let fail := fun t (e : RequestReceipt) => requestFailure r t { e with receivedAt := t }
    let e : RequestReceipt := ⟨r, 101, passes, .header, false, false, .rejected, false⟩
    let checked := { e with preflight := true }
    let verified := { checked with wire := .verified }
    fail 111 { e with gates := ⟨false, false, false, false⟩ } = some .invalidArgument ∧
    fail 111 { e with gates := ⟨true, false, false, false⟩ } = some .failedPrecondition ∧
    fail 111 { e with gates := ⟨true, true, false, false⟩ } = some .unauthenticated ∧
    fail 111 { e with gates := ⟨true, true, true, false⟩ } = some .permissionDenied ∧
    fail 111 e = some .deadlineExceeded ∧ fail 101 e = some .invalidArgument ∧
    fail 101 checked = some .unauthenticated ∧ fail 101 verified = some .dataLoss ∧
    fail 101 { verified with decoded := true } = none ∧
    requestFailure r 102 { verified with decoded := true } = some .failedPrecondition ∧
    requestFailure r 101 (receipt 101) = some .failedPrecondition ∧
    requestFailure (req false) 101 { receipt 101 with allowAbsent := false } =
      some .invalidArgument ∧
    requestFailure (req false) 101 (receipt 101) = none := by decide

private def internalTrace (e : RequestReceipt) (x : Arrival) : System :=
  run [(100, .register w4Meth .record), (100, .invoke false { w4Inv with protectedRoute := true }),
    (100, .act false 0 (.submit .ok)), (100, .receive 0 e), (100, .dispatch 0),
    (100, .complete (.failure { code := .internal } false) .ok 100),
    (101, .deliver false 0 1 x),
    (102, .act false 0 .observe)]

/-- Internally generated Internal has no application body. Its dispatch needs server evidence,
and its observation still needs a verified header on precisely the reply handed off. -/
theorem internal_reply_needs_both_checks :
    let e : RequestReceipt := ⟨req true, 100, passes, .header, true, true, .verified, false⟩
    let a := { w4Ans with code := some 13, body := none }
    let x := packet (req true) 101 a .header (.ordinary .internal)
    let readBack := fun y => ((internalTrace e y).slots false).bind Slot.observed
    (internalTrace (receipt 100) x).dispatched = [] ∧
    (internalTrace { e with outer := .absent } x).dispatched = [] ∧
    (internalTrace { e with wire := .unchecked } x).dispatched = [] ∧
    (internalTrace e x).dispatched = [0] ∧
    (internalTrace e x).replies = [⟨a, 100, .internal⟩] ∧
    readBack (packet (req true) 101 a .absent (.ordinary .internal)) = none ∧
    readBack (packet (req true) 101 a .header .unchecked) = none ∧
    readBack (packet (req true) 101 w4Ans .header (.ordinary .ok)) = none ∧
    readBack x = some (Delivery.ofUCode .internal) := by decide

private def bothExpiryObservations (s : Slot) : Option Delivery × Option Delivery :=
  ((drive s 0 111 .observe).observed, (drive (drive s 0 106 .clockFailed) 0 107 .observe).observed)

/-- Both expiry edges expose the latest advisory, else the latest ordinary refusal, else
no refusal. Later ordinary failures cannot replace an advisory or conceal the deadline. -/
theorem observed_timeout_causes :
    let s := sentCall true
    let advance := fun t u w => drive t 0 u (protectedReply u w)
    let advised := advance (advance s 101 (.advisory .aborted 1)) 102 (.advisory .aborted 7)
    let later := advance advised 103 (.rejected .unauthenticated)
    let ordinary := advance (advance s 101 (.rejected .corrupt)) 102 (.rejected .unauthenticated)
    let adv : Delivery := { code := 4, timeout := some (.advisory 7) }
    let last : Delivery := { code := 4, timeout := some (.refused .unauthenticated) }
    let silent := Delivery.ofUCode .deadlineExceeded
    bothExpiryObservations later = (some adv, some adv) ∧
    bothExpiryObservations ordinary = (some last, some last) ∧
    bothExpiryObservations s = (some silent, some silent) ∧
    (progress { later with now := 111 } (req true) none).outcome =
      some (.delivered adv) := by decide

/-- Loss before, at and after commitment preserves the protocol result and charges.
An explicit abandonment instead runs the release pass. -/
theorem loss_and_abandonment_trace :
    let s := drive (sentCall false) 0 100 (.register 9)
    let p : Pass := { ready := [.request, .result, .callback] }
    let lost := drive s 0 101 .lose
    let early := drive lost 0 111 .poll
    let during := drive s 0 111 .lose
    let after := drive (drive s 0 111 .poll) 0 112 .lose
    let expired := some (End.delivered (Delivery.ofUCode .deadlineExceeded))
    let cleanup := fun t => drive (drive t 0 112 .observe) 0 113 (.cleanup p)
    let received := drive lost 0 102 (.response (packet (req false) 102 w4Ans .plain .plainChecked))
    let abandoned := drive s 0 101 (.abandon p)
    lost.outcome = none ∧ lost.reg = none ∧ (drive lost 0 102 (.register 10)).reg = none ∧
    (drive lost 0 102 (.abandon p)).owned = s.owned ∧
    received.outcome = some (.delivered (consume w4Ans)) ∧ received.wakes = [] ∧
    [early, during, after].all (fun t => t.forgotten && t.outcome == expired &&
      (cleanup t).observed.isNone && (cleanup t).owned == s.owned && !available (cleanup t)) ∧
    abandoned.outcome = some .abandoned ∧ available abandoned := by decide

private def localMethod : Uri := { w4Meth with host := "" }

private def localRequest : Request := { req true with method := localMethod, payload := some [7] }

private def localReceipt : RequestReceipt :=
  ⟨localRequest, 100, passes, .header, false, true, .verified, true⟩

private def localSent : System :=
  let i := { w4Inv with method := localMethod, protectedRoute := true, payload := some [7] }
  run [(100, .register localMethod .record), (100, .invoke false i),
    (100, .act false 0 (.submit .ok))]

private def localReceived := step localSent 100 (.receive 0 localReceipt)

private def completedAt (created : Nat) :=
  step (step localReceived 100 (.dispatch 0)) 100
    (.complete (.failure { code := .aborted } false) .ok created)

private def localAnswer : Response := { aborted with source := localMethod, body := none }

private def arrivalAt (wire : ResponseWire) (wall : Option Nat := some 102) (serial : Nat := 1)
    (created : Option Nat := some 100) (member := true) : Arrival :=
  let c : ResponseCopy := ⟨serial, localAnswer, .header, created, wall⟩
  ⟨c, ⟨localRequest, 0, 102, c, { passes with member }, wire⟩⟩

private def direct (m : System) (x : Arrival) := step m 102 (.act false 0 (.response x))

private def routed (x : Arrival) (created : Nat := 100) :=
  step (completedAt created) 102 (.deliver false 0 1 x)

private def readAt (m : System) (t : Nat) : Option Delivery :=
  ((step m t (.act false 0 .observe)).slots false).bind Slot.observed

private def timeoutPair (m : System) :=
  (readAt m 111, readAt (step m 103 (.act false 0 .clockFailed)) 104)

private def bothTimeouts (reason : TimeoutReason) :=
  let d : Delivery := { code := 4, timeout := some reason }
  (some d, some d)

/-- One bodyless application Aborted cannot be relabeled as either refusal class
by delivery or by re-presenting the same local reply to the direct ingress. Independent
verified refusal answers retain their final or advisory semantics. -/
theorem ordinary_aborted_is_bound :
    let m := completedAt 100
    let ordinary := arrivalAt (.ordinary .aborted)
    let final := arrivalAt (.final .aborted 1)
    let advisory := arrivalAt (.advisory .aborted 1)
    let refused := bothTimeouts (.refused .inconsistentEvidence)
    m.dispatched = [0] ∧ m.replies = [⟨localAnswer, 100, .aborted⟩] ∧
    readAt (routed ordinary) 103 = some { code := 10 } ∧
    readAt (routed final) 103 = none ∧ readAt (routed advisory) 103 = none ∧
    timeoutPair (routed final) = refused ∧ timeoutPair (routed advisory) = refused ∧
    timeoutPair (direct m final) = refused ∧ timeoutPair (direct m advisory) = refused ∧
    readAt (direct localSent final) 103 = some { code := 10, finalRefusalKind := some 1 } ∧
    timeoutPair (direct localSent advisory) = bothTimeouts (.advisory 1) := by decide +kernel

/-- The creation timestamp, ingress age read and acceptance sample are independent.
Both entry points keep the same age refusal. An unrelated timestamp cannot extend the TTL. -/
theorem internal_response_clocks :
    let fresh := arrivalAt (.ordinary .aborted) (some 101)
    let old := arrivalAt (.ordinary .aborted) (some 111)
    let remote := arrivalAt (.ordinary .aborted) (some 910) 1 (some 900)
    let expired := bothTimeouts (.refused .responseExpired)
    let missing := bothTimeouts (.refused .ageUnavailable)
    let ok := some (Delivery.ofUCode .aborted)
    readAt (routed fresh) 103 = ok ∧ readAt (direct localSent fresh) 103 = ok ∧
    timeoutPair (routed old) = expired ∧ timeoutPair (direct localSent old) = expired ∧
    ((routed old).slots false).map Slot.refused = some 1 ∧
    timeoutPair (routed (arrivalAt (.ordinary .aborted) none)) = missing ∧
    timeoutPair (routed (arrivalAt (.ordinary .aborted) (some 101) 1 none)) = missing ∧
    readAt (routed remote 900) 103 = ok ∧
    (routed remote).refusals = [.failedPrecondition] ∧ readAt (routed remote) 103 = none := by
  decide +kernel

/-- An empty protected source needs membership before age. A fully named protected
source bypasses lookup even when no membership proof was supplied. -/
theorem applicable_membership_before_age :
    let bad := arrivalAt (.ordinary .aborted) (some 111) 1 (some 100) false
    let named := packet (req true) 102 aborted .header (.ordinary .aborted)
    let bypass := { named with evidence :=
      { named.evidence with gates := { passes with member := false } } }
    timeoutPair (direct localSent bad) = bothTimeouts (.refused .undeclaredSource) ∧
    timeoutPair (routed bad) = bothTimeouts (.refused .undeclaredSource) ∧
    (drive (sentCall true) 0 102 (.response bypass)).outcome =
      some (.delivered (consume aborted)) := by decide +kernel

/-- Both expiry paths name the last ordinary cause. A later ordinary failure
updates refusal history without displacing an admitted advisory. -/
theorem distinct_observed_refusals :
    let mismatch := arrivalAt (.ordinary .internal)
    let corrupt := arrivalAt (.final .aborted 8)
    let unknown := arrivalAt (.ordinary .aborted) (member := false)
    let advised := direct localSent (arrivalAt (.advisory .aborted 1) (serial := 2))
    let later := direct advised mismatch
    let ordinary := direct (direct localSent mismatch) (arrivalAt (.final .aborted 8) (serial := 2))
    timeoutPair (direct localSent mismatch) = bothTimeouts (.refused .statusMismatch) ∧
    timeoutPair (direct localSent corrupt) = bothTimeouts (.refused .corrupt) ∧
    timeoutPair (direct localSent unknown) = bothTimeouts (.refused .undeclaredSource) ∧
    timeoutPair ordinary = bothTimeouts (.refused .corrupt) ∧
    (later.slots false).bind Slot.lastRefusal = some .statusMismatch ∧
    timeoutPair later = bothTimeouts (.advisory 1) ∧
    wireClass (req true) (packet (req true) 102 w4Ans .header .unchecked).packet
      (.final .aborted 1) = .refused .statusMismatch ∧
    wireClass (req true) (packet (req true) 102 w4Ans .header .unchecked).packet
      (.final .aborted 8) = .refused .corrupt := by decide +kernel

/-- A replay, including one that changes verdict, is inert. A second physical
copy at the same sample counts independently and a fresh valid retry can complete. -/
theorem per_copy_refusal_count :
    let bad := arrivalAt (.ordinary .internal)
    let first := direct localSent bad
    let same := direct first bad
    let other := direct first (arrivalAt (.ordinary .internal) (serial := 2))
    let ok := arrivalAt (.ordinary .aborted)
    (first.slots false).map Slot.refused = some 1 ∧
    (same.slots false).map Slot.refused = some 1 ∧ same.slots false = first.slots false ∧
    (other.slots false).map Slot.refused = some 2 ∧
    (other.slots false).map Slot.processed =
      some [(2, some .statusMismatch), (1, some .statusMismatch)] ∧
    (direct first ok).slots false = first.slots false ∧
    readAt (direct first (arrivalAt (.ordinary .aborted) (serial := 2))) 103 =
      some { code := 10 } := by decide +kernel

/-- A duplicate request copy still fails its own first gate. Neither failed nor
successful later copies can replace the first receipt or dispatch a second handler. -/
theorem check_each_request_copy :
    let bad := { localReceipt with gates := { passes with envelope := false } }
    let failed := step localReceived 100 (.receive 0 bad)
    let later := step failed 101 (.receive 0 { localReceipt with receivedAt := 101 })
    let done := step (step later 101 (.dispatch 0)) 101 (.complete (.success []) .ok 103)
    let again := step (step done 102 (.receive 0 { localReceipt with receivedAt := 102 }))
      102 (.dispatch 0)
    requestFailure localRequest 100 bad = some .invalidArgument ∧
    (step localSent 100 (.receive 0 bad)).refusals = [.invalidArgument] ∧
    failed.refusals = [.invalidArgument] ∧ failed.received = [localReceipt] ∧
    later.refusals = [.invalidArgument, .failedPrecondition] ∧ later.received = [localReceipt] ∧
    again.received = [localReceipt] ∧ again.dispatched = [0] ∧ again.handler = none := by
  decide +kernel

private def namedServer : Uri := ⟨"server-a.example", 0x8000, 1, 1, 1⟩

private def namedClient : Uri := ⟨"client-a.example", 0x8002, 1, 1, 0⟩

private def rawServer := { namedServer with host := "" }

private def namedRequest : Request :=
  ⟨0, 0, namedServer, namedClient, 100, .cs4, none, true, false⟩

private def issued (host : String) : System :=
  let i : Invocation := {
    method := namedServer, source := namedClient, micros := 100000
    protectedRoute := true, localAuthority := host }
  run [(0, .invoke false i), (0, .act false 0 (.submit .ok))]

private def incoming (u : Uri) (w : ResponseWire) (t : Nat := 40) (n : Nat := 8)
    (id : Nat := 3) : Arrival :=
  let a : Response := ⟨id, 0, u, namedClient, 100, .cs4, some 10, none, none⟩
  let c : ResponseCopy := ⟨n, a, .header, some 20, some t⟩
  ⟨c, ⟨namedRequest, 0, t, c, { passes with member := false }, w⟩⟩

private def at40 (m : System) (x : Arrival) := step m 40 (.act false 0 (.response x))

private def observedPair (m : System) :=
  (readAt m 101, readAt (step m 41 (.act false 0 .clockFailed)) 42)

private def history (m : System) :=
  ((m.slots false).map Slot.refused, (m.slots false).bind Slot.lastRefusal)

#guard resolveLocal namedServer.host rawServer == namedServer

#guard resolveLocal "*" rawServer == rawServer

#guard resolveLocal "Server-A.example" rawServer == rawServer

/-- The named-only method sees a tied raw empty sender at 40 ms. Membership
refuses it before the unchecked wire. Advice at 20 ms outranks this refusal at expiry. -/
theorem configured_local_membership :
    let m := issued namedServer.host
    let x := incoming rawServer .unchecked
    let tiedSlot := (closeAllDue m 40).slots false
    let refused := at40 m x
    let advised := step m 20 (.act false 0 (.response
      (incoming namedServer (.advisory .aborted 5) 20 7)))
    let later := at40 advised x
    let good := incoming namedServer (.ordinary .aborted) 40 9
    tiedSlot.bind Slot.request = some namedRequest ∧
    tiedSlot.map (fun s => tied s namedRequest x) = some true ∧
    x.packet.response.source = rawServer ∧ x.evidence.checked = x.packet ∧
    history refused = (some 1, some .undeclaredSource) ∧ readAt refused 40 = none ∧
    history (at40 refused x) = history refused ∧
    observedPair refused = bothTimeouts (.refused .undeclaredSource) ∧
    history later = history refused ∧ observedPair later = bothTimeouts (.advisory 5) ∧
    readAt (at40 refused good) 40 = some { code := 10 } ∧
    readAt (at40 m good) 40 = some { code := 10 } := by decide +kernel

/-- Without the configured name there is no tie. Neither aliases, wildcard addresses,
changed numeric fields nor evidence checked on the resolved copy can acquire the tie. -/
theorem configured_correlation_controls :
    let m := issued namedServer.host
    let x := incoming rawServer .unchecked
    let y := incoming namedServer .unchecked
    let inert := fun sys a => (at40 sys a).slots false = (closeAllDue sys 40).slots false
    inert (issued "") x ∧ inert (issued "other.example") x ∧ inert (issued "*") x ∧
    inert m (incoming { namedServer with host := "other.example" } .unchecked) ∧
    inert m (incoming { rawServer with host := "*" } .unchecked) ∧
    inert m (incoming { rawServer with resource := 2 } .unchecked) ∧
    inert m { x with evidence := y.evidence } ∧
    inert m { x with evidence := { x.evidence with tenure := 1 } } ∧
    history (at40 m y) = (some 1, some .failedPrecondition) := by decide +kernel

/-- A real queued reply uses the same address context on both paths. A passing raw
membership check reaches the wire. A refusal cannot inherit a prior corrupt verdict. -/
theorem queued_raw_membership :
    let e : RequestReceipt := ⟨namedRequest, 0, passes, .header, false, true, .verified, true⟩
    let m := step (step (step (step (issued namedServer.host) 0 (.register namedServer .record))
      0 (.receive 0 e)) 0 (.dispatch 0)) 20 (.complete (.failure { code := .aborted } false) .ok 20)
    let x := incoming rawServer (.ordinary .aborted) 40 8 1
    let permitted := { x with evidence := { x.evidence with gates := passes } }
    let prior := step m 20 (.act false 0 (.response
      (incoming namedServer (.rejected .corrupt) 20 7)))
    let refused := step prior 40 (.deliver false 0 1 x)
    history (at40 m x) = (some 1, some .undeclaredSource) ∧
    history prior = (some 1, some .corrupt) ∧
    refused.refusals = [] ∧ history refused = (some 2, some .undeclaredSource) ∧
    observedPair refused = bothTimeouts (.refused .undeclaredSource) ∧
    readAt (step m 40 (.deliver false 0 1 permitted)) 40 = some { code := 10 } := by
  decide +kernel

private def alterReply (x : Arrival) (a : Response) : Arrival :=
  let c := { x.packet with response := a }
  ⟨c, { x.evidence with checked := c }⟩

private def wrongOuter (serial : Nat := 1) (code : Option RawCode := some 0) :=
  alterReply (arrivalAt (.ordinary .aborted) (serial := serial)) { localAnswer with code }

#guard history (routed (wrongOuter 1)) == (some 1, some .statusMismatch)

#guard history (routed (wrongOuter 1 none)) == (some 1, some .statusMismatch)

#guard history (routed (wrongOuter 1 (some (-1)))) == (some 1, some .statusMismatch)

/-- The same ordinary Aborted handoff with explicit outer OK is refused once
on either entry. Both expiry paths name it, including after an earlier age refusal. -/
theorem queued_outer_status_mismatch :
    let m := completedAt 100
    let x := wrongOuter 1
    let a := direct m x
    let b := routed x
    let mismatch := bothTimeouts (.refused .statusMismatch)
    let stale := routed (arrivalAt (.ordinary .aborted) (some 111))
    let mixed := direct stale (wrongOuter 2)
    let retry := arrivalAt (.ordinary .aborted) (some 101) 3
    a.refusals = [] ∧ b.refusals = [] ∧
    history a = (some 1, some .statusMismatch) ∧ history b = history a ∧
    readAt a 103 = none ∧ readAt b 103 = none ∧
    timeoutPair a = mismatch ∧ timeoutPair b = mismatch ∧
    (direct b x).slots false = b.slots false ∧
    history stale = (some 1, some .responseExpired) ∧
    history mixed = (some 2, some .statusMismatch) ∧ timeoutPair mixed = mismatch ∧
    readAt (direct mixed retry) 103 = some { code := 10 } ∧
    readAt (step a 102 (.deliver false 0 1 retry)) 103 = some { code := 10 } := by
  decide +kernel

/-- A changed outer status cannot hide an earlier failure or substitute a payload. -/
theorem queued_outer_controls :
    let x := wrongOuter 1
    let wire := fun w => { x with evidence := { x.evidence with wire := w } }
    let age := alterReply (arrivalAt (.ordinary .aborted) (some 111)) x.packet.response
    let ok := arrivalAt (.ordinary .aborted)
    let forged := alterReply ok { localAnswer with body := some [9] }
    history (routed age) = (some 1, some .responseExpired) ∧
    history (routed (wire (.rejected .identityMismatch))) = (some 1, some .identityMismatch) ∧
    history (routed (wire (.rejected .undeclaredID))) = (some 1, some .undeclaredID) ∧
    history (routed (wire (.rejected .echoMismatch))) = (some 1, some .echoMismatch) ∧
    history (routed (wire (.advisory .aborted 5))) = (some 1, some .inconsistentEvidence) ∧
    history (routed (wire (.final .aborted 5))) = (some 1, some .inconsistentEvidence) ∧
    (routed forged).refusals = [.failedPrecondition] ∧
    (direct (completedAt 100) forged).refusals = [.failedPrecondition] ∧
    readAt (routed forged) 103 = none := by decide +kernel

#guard RefusalCause.identityMismatch != RefusalCause.undeclaredID

#guard RefusalCause.undeclaredID != RefusalCause.undeclaredSource

/-- A declared wrong server and an undeclared ID remain distinct all the way
to observation. Each fresh copy counts once. A later valid reply can still complete. -/
theorem data_id_refusal_history :
    let m := issued namedServer.host
    let wrong := incoming namedServer (.rejected .identityMismatch)
    let unknown := incoming namedServer (.rejected .undeclaredID) 40 9
    let a := at40 m wrong
    let b := at40 a unknown
    let advised := step m 20 (.act false 0 (.response
      (incoming namedServer (.advisory .aborted 5) 20 7)))
    let later := at40 (at40 advised wrong) unknown
    let ok := incoming namedServer (.ordinary .aborted) 40 10
    history a = (some 1, some .identityMismatch) ∧
    observedPair a = bothTimeouts (.refused .identityMismatch) ∧
    history b = (some 2, some .undeclaredID) ∧
    (b.slots false).map Slot.processed =
      some [(9, some .undeclaredID), (8, some .identityMismatch)] ∧
    observedPair b = bothTimeouts (.refused .undeclaredID) ∧
    (at40 b unknown).slots false = b.slots false ∧
    history later = history b ∧ observedPair later = bothTimeouts (.advisory 5) ∧
    readAt (at40 a ok) 40 = some { code := 10 } ∧
    readAt (at40 b ok) 40 = some { code := 10 } := by decide +kernel

/-- A second issuer may reuse the first issuer's ID on another request.
Direct ingress succeeds. The unrelated local queue cannot supply a delivery for it. -/
theorem reply_id_scoped_to_request :
    let other : Uri := ⟨"other", 8, 1, 1, 1⟩
    let i := { w4Inv with method := other, protectedRoute := true, payload := some [7] }
    let m := step (step (completedAt 100) 100 (.invoke true i)) 100 (.act true 1 (.submit .ok))
    let r := { localRequest with id := 2, method := other }
    let a := { localAnswer with reqid := 2, source := other, code := some 0, body := some [9] }
    let c : ResponseCopy := ⟨32, a, .header, some 100, some 101⟩
    let x : Arrival := ⟨c, ⟨r, 1, 102, c, passes, .ordinary .ok⟩⟩
    let ok := step m 102 (.act true 1 (.response x))
    m.replies = [⟨localAnswer, 100, .aborted⟩] ∧ m.traffic = [localRequest, r] ∧
    (step m 102 (.deliver true 1 1 x)).refusals = [.notFound] ∧
    ok.refusals = [] ∧ ((step ok 103 (.act true 1 .observe)).slots true).bind Slot.observed =
      some { code := 0, bytes := some [9] } := by decide +kernel

-- Serialized response, server 21, echo 40 and (1,1), ordinary Aborted.
-- The CRC-64/XZ covers the first 40 octets followed by [8,10]. The verifier runs
-- separately from this neutral model. Only the trimmed payload reaches Response.
private def diagnosticFrame : Bytes :=
  [0, 0, 0, 21, 0, 0, 0, 50, 0, 0, 0, 0, 0, 1, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 40, 3, 1, 0, 10,
   0, 0, 0, 0, 0, 0, 0, 0, 207, 196, 140, 66, 60, 80, 35, 49, 8, 10]

private def diagnosticBody := diagnosticFrame.drop 48

private def diagnosticError : Status := { code := .aborted }

private def diagnosticRequest := { namedRequest with payload := some [7] }

/-- Fixture status codec: a single-entry registration in the private-use range `0xF000`
(`basics/payload_encoding_registry.adoc`). It represents only the aborted status, its writer is
the constant `[8, 10]` and its reader accepts exactly those octets, so the conjuncts stated
against it fix the frame body and nothing more. The neutral model is codec-parametric: the
same trace under the real Protobuf registration is the single statement
`UPProtocol.Profile.Execution.Protobuf.queued_diagnostic_protobuf`, and the octets themselves are
`UPProtocol.Wires.Protobuf.aborted_status_vector`. -/
private def diagnosticCodec : UPProtocol.Basics.StatusCodec :=
  ⟨0xF000, fun s => s == diagnosticError.toReceived.toBasics, fun _ => [8, 10],
    fun bs => if bs == [8, 10] then some diagnosticError.toReceived.toBasics else none, []⟩

private def diagnosticQueueWith (c : UPProtocol.Basics.StatusCodec) : System :=
  let i : Invocation := {
    method := namedServer, source := namedClient, micros := 100000, payload := some [7]
    protectedRoute := true, localAuthority := namedServer.host }
  let e : RequestReceipt := ⟨diagnosticRequest, 1, passes, .header, false, true, .verified, true⟩
  runFrom { statusCodec := c }
    [(0, .register namedServer .record), (0, .invoke false i), (0, .act false 0 (.submit .ok)),
    (1, .receive 0 e), (2, .dispatch 0), (20, .complete (.failure diagnosticError true) .ok 20)]

private def diagnosticQueue : System := diagnosticQueueWith diagnosticCodec

private def diagnosticCopy (code : RawCode) (parsed : Option ReceivedStatus := none)
    (serial : Nat := 5) : Arrival :=
  let a : Response :=
    ⟨1, 0, namedServer, namedClient, 100, .cs4, some code, some diagnosticBody, parsed⟩
  let c : ResponseCopy := ⟨serial, a, .header, some 20, some 40⟩
  ⟨c, ⟨diagnosticRequest, 0, 40, c, passes, .ordinary .aborted⟩⟩

private def diagnosticRaw : Arrival :=
  let x := diagnosticCopy 10
  let a := alterReply x { x.packet.response with source := rawServer }
  let e := { a.evidence with gates := { passes with member := false }, wire := .unchecked }
  { a with evidence := e }

private def deliverDiagnostic (x : Arrival) := step diagnosticQueue 40 (.deliver false 0 1 x)

private def pendingDiagnostic (m : System) (why : RefusalCause) : Bool :=
  m.refusals.isEmpty && (m.slots false).any (fun s =>
    s.outcome.isNone && s.advisory.isNone && s.processed == [(5, some why)]) &&
    history m == (some 1, some why) && observedPair m == bothTimeouts (.refused why)

#guard diagnosticFrame.length == 50 && diagnosticBody == [8, 10]

#guard pendingDiagnostic (deliverDiagnostic (diagnosticCopy 0)) .statusMismatch

#guard pendingDiagnostic (at40 diagnosticQueue (diagnosticCopy 0)) .statusMismatch

#guard pendingDiagnostic (deliverDiagnostic diagnosticRaw) .undeclaredSource

#guard pendingDiagnostic (at40 diagnosticQueue diagnosticRaw) .undeclaredSource

#guard readAt (deliverDiagnostic (diagnosticCopy 10)) 40 ==
  some { code := 10, bytes := some [8, 10] }

/-- The fixture codec's checked writer yields the frame body `[8, 10]` and its reader accepts it
(true by construction of `diagnosticCodec`; the real-codec statement is
`UPProtocol.Profile.Execution.Protobuf.queued_diagnostic_protobuf`). The absence of a receiver
decode does not mask an outer mismatch or a failed raw membership check. Each ingress counts
one refusal and names it on strict expiry at 101 or failed clock at 41. -/
theorem queued_diagnostic_refusals :
    let x := diagnosticCopy 0
    let y := diagnosticRaw
    let sent := (diagnosticCopy 10 (some diagnosticError.toReceived)).packet.response
    diagnosticError.write? diagnosticCodec = some diagnosticBody ∧
    diagnosticCodec.read? diagnosticBody = some diagnosticError.toReceived.toBasics ∧
    diagnosticQueue.replies = [⟨sent, 20, .aborted⟩] ∧
    pendingDiagnostic (deliverDiagnostic x) .statusMismatch ∧
    pendingDiagnostic (at40 diagnosticQueue x) .statusMismatch ∧
    pendingDiagnostic (deliverDiagnostic y) .undeclaredSource ∧
    pendingDiagnostic (at40 diagnosticQueue y) .undeclaredSource := by decide +kernel

/-- Acceptance preserves the actual receiver view. Replaying the refused serial with
corrected status is inert. A fresh copy with matching details can complete the call. -/
theorem queued_diagnostic_delivery :
    let x := diagnosticCopy 10
    let bytesOnly : Delivery := { code := 10, bytes := some [8, 10] }
    let prior := deliverDiagnostic (diagnosticCopy 0)
    let retry := diagnosticCopy 10 (some diagnosticError.toReceived) 6
    readAt (deliverDiagnostic x) 40 = some bytesOnly ∧
    readAt (at40 diagnosticQueue x) 40 = some bytesOnly ∧
    (at40 prior x).slots false = prior.slots false ∧
    readAt (at40 prior retry) 40 =
      some { bytesOnly with details := some diagnosticError.toReceived } := by
  decide +kernel

/-- Omission grants no permission to replace bytes, assert a conflicting decode, use
another copy's evidence or promote an ordinary handler error to an advisory. -/
theorem queued_diagnostic_controls :
    let x := diagnosticCopy 10
    let altered := alterReply x { x.packet.response with body := some [8, 3] }
    let conflict := diagnosticCopy 10 (some { code := 3 })
    let invented := diagnosticCopy 10 (some { code := 10, message := some "extra" })
    let detailed := diagnosticCopy 10 (some diagnosticError.toReceived)
    let stale := { x with evidence := detailed.evidence }
    let forged := { x with evidence := { x.evidence with wire := .advisory .aborted 5 } }
    (deliverDiagnostic altered).refusals = [.failedPrecondition] ∧
    (at40 diagnosticQueue altered).refusals = [.failedPrecondition] ∧
    (deliverDiagnostic conflict).refusals = [.failedPrecondition] ∧
    (at40 diagnosticQueue conflict).refusals = [.failedPrecondition] ∧
    (deliverDiagnostic invented).refusals = [.failedPrecondition] ∧
    (deliverDiagnostic stale).slots false = (closeAllDue diagnosticQueue 40).slots false ∧
    pendingDiagnostic (deliverDiagnostic forged) .inconsistentEvidence := by decide +kernel

/-- The packaged observations hold for the fixture codec. -/
theorem queued_diagnostic_holds_fixture : queuedDiagnosticHolds diagnosticCodec = true := by
  decide +kernel

/-- Fixture fieldless serialization: an eight-octet frame, nonempty as in formats whose empty
message still carries a header. -/
private def framedEmpty : Bytes := [0, 9, 0, 0, 0, 0, 0, 0]

/-- Fixture registration in the private-use range `0xF001` (`basics/payload_encoding_registry.adoc`)
representing no status detail, whose fieldless message is `framedEmpty`. -/
private def framedCodec : UPProtocol.Basics.StatusCodec :=
  { UPProtocol.Basics.StatusCodec.unsupported with encoding := 0xF001, encodeEmpty := framedEmpty }

/-- A fieldless method served under codec `c`: register `.empty`, invoke, submit, receive,
dispatch and complete with handler bytes `[99]`, which the codec's `encodeEmpty` replaces. -/
private def fieldlessQueue (c : UPProtocol.Basics.StatusCodec) : System :=
  let i : Invocation := {
    method := namedServer, source := namedClient, micros := 100000, payload := some [7]
    protectedRoute := true, localAuthority := namedServer.host }
  let e : RequestReceipt := ⟨diagnosticRequest, 1, passes, .header, false, true, .verified, true⟩
  runFrom { statusCodec := c }
    [(0, .register namedServer .empty), (0, .invoke false i), (0, .act false 0 (.submit .ok)),
    (1, .receive 0 e), (2, .dispatch 0), (20, .complete (.success [99]) .ok 20)]

/-- A successful copy of the fieldless reply carrying `body`. -/
private def fieldlessCopy (body : Option Bytes) : Arrival :=
  let a : Response :=
    ⟨1, 0, namedServer, namedClient, 100, .cs4, some (RawCode.ofUCode .ok), body, none⟩
  let c : ResponseCopy := ⟨5, a, .header, some 20, some 40⟩
  ⟨c, ⟨diagnosticRequest, 0, 40, c, passes, .ordinary .ok⟩⟩

/-- A codec whose fieldless message is nonempty is respected end to end: the
provider queues exactly `framedEmpty`, the caller receives it as a present OK payload, and the
zero-length body or an absent body is refused as a substitution of the queued reply. -/
theorem fieldless_framed_codec_delivered :
    fieldlessObserved framedCodec (some framedEmpty) =
      ([some framedEmpty], some { code := 0, bytes := some framedEmpty }, []) ∧
    fieldlessObserved framedCodec (some []) = ([some framedEmpty], none, [.failedPrecondition]) ∧
    fieldlessObserved framedCodec none = ([some framedEmpty], none, [.failedPrecondition]) := by
  decide +kernel

namespace HammerFixA1

private def inv1 : Invocation :=
  { source := ⟨"client", 1, 1, 1, 0⟩, method := ⟨"server", 2, 1, 1, 1⟩, micros := 10000
    payload := some [1], protectedRoute := false }

private def inv2 : Invocation := { inv1 with payload := some [2] }

private def answer (r : Request) : Arrival :=
  let resp : Response := ⟨1, r.id, r.method, r.source, 10, .cs4, some 0, some [9], none⟩
  let copy : ResponseCopy := ⟨0, resp, .plain, some 101, some 102⟩
  { packet := copy
    evidence := { request := r, tenure := 0, sample := 102, checked := copy
                  gates := ⟨true, true, true, true⟩, wire := .plainChecked } }

private def allPass : Pass := { ready := [.request, .result, .callback] }

/-- Regression: after observe and cleanup with the handle still
held the slot is not available, so the second invoke is refused with `ResourceExhausted` and
tenure 0 survives. -/
theorem h1_07_held_handle_regression :
    let m0 := step {} 100 (.invoke false inv1)
    let m1 := step m0 100 (.act false 0 (.submit .ok))
    let r0 := ((m1.slots false).bind Slot.request).getD
      ⟨0, 100, inv1.method, inv1.source, 10, .cs4, some [1], false, false⟩
    let m2 := step m1 102 (.act false 0 (.response (answer r0)))
    let m3 := step m2 103 (.act false 0 .observe)
    let m4 := step m3 103 (.act false 0 (.cleanup allPass))
    let m5 := step m4 104 (.invoke false inv2)
    (m4.slots false).map (fun s => (s.tenure, s.dropped, s.observed.isSome, available s)) =
      some (0, false, true, false) ∧
    (m5.slots false).map (fun s => s.tenure) = some 0 ∧
    m5.refusals = [.resourceExhausted] := by
  decide +kernel

/-- Control: once the caller gives the handle up after delivery, the slot is reused at once. -/
theorem h1_07_dropped_reuse_control :
    let m0 := step {} 100 (.invoke false inv1)
    let m1 := step m0 100 (.act false 0 (.submit .ok))
    let r0 := ((m1.slots false).bind Slot.request).getD
      ⟨0, 100, inv1.method, inv1.source, 10, .cs4, some [1], false, false⟩
    let m2 := step m1 102 (.act false 0 (.response (answer r0)))
    let m3 := step m2 103 (.act false 0 (.abandon allPass))
    let m4 := step m3 104 (.invoke false inv2)
    (m4.slots false).map (fun s => s.tenure) = some 1 ∧ m4.refusals = [] := by
  decide +kernel

end HammerFixA1

end Rpc

end Execution

end UPProtocol
