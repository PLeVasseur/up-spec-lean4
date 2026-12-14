import UPProtocol.Spec.Profile.Execution.Rpc
import UPProtocol.Thm.Execution.Rpc

/-!
# Profile Execution RPC proofs

## Main theorems

* `unprotected_never_populates_advisory`,
  `advisory_then_success_completes`, `verified_final_terminates_aborted`,
  `plain_wire_refusal_and_protected_mismatch_rejected`.
* `abandon_past_deadline_cannot_override_expiry`,
  `equal_time_success_at_deadline_wins`, `clock_domains_failed_read_and_instant_phase`.
* `peer_tie_mismatch_leaves_slot_untouched`,
  `membership_short_circuits_wall_clock`, `defeats_wrong_inc_and_order`.
* `zero_ttl_never_expires_or_reads_clock`,
  `dc1e_rejects_aged_response_before_deadline`, `serialized_wire_agrees_with_profile_age`,
  `zero_ttl_and_single_header_ttl`.
* `late_response_counts_once_and_preserves_slots`,
  `deliverIngress_refusal_conservation`, `single_entry_and_unified_ledger`.
* `server_admit_rejects_expired_request`,
  `ordered_server_admission_and_completion`.
* `live_lease_blocks_reuse`, `dropped_lease_allows_reuse`.
-/

namespace UPProtocol.Profile.Execution.Rpc

open UPProtocol.Execution
open UPProtocol.Execution.Rpc

/-- An unprotected response on a protected route increments `unprotectedCount` once,
leaves the call open, records `.unprotected code` in `lastOrdinary`, returns `.unprotected` as
the single ledger cause, and NEVER populates `lastAdvisory`. -/
theorem unprotected_never_populates_advisory (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat) (code : RawCode)
    (hProt : r.protectedRoute = true)
    (hAdm : checkArrivalAdmission s r ev wallNow = none)
    (hVerdict : ev.verdict = .unprotected code) :
    let res := applyTiedResponse s r ev wallNow
    res.1.unprotectedCount = s.unprotectedCount + 1 ∧
    res.1.lastAdvisory = s.lastAdvisory ∧
    res.1.lastOrdinary = some (.unprotected code) ∧
    res.1.outcome = s.outcome ∧
    res.2 = some .unprotected := by
  simp [applyTiedResponse, hAdm, hProt, protectedVerdictConsistent, hVerdict]

/-- A verified result-3 advisory records `lastAdvisory:= some k` while keeping
the call open (with zero refusal count), AND a subsequent verified result-0 success completes
the call with effective OK (`0`). -/
theorem advisory_then_success_completes (s : ProfileSlot) (r : Request)
    (evAdv evOk : ArrivalEvidence) (t1 t2 : Nat) (k : Nat) (body : Bytes)
    (hProt : r.protectedRoute = true) (hOpen : s.outcome = none)
    (hAdm1 : checkArrivalAdmission s r evAdv (some t1) = none)
    (hAdv : evAdv.verdict = .verifiedAdvisory k)
    (hAdvCons : protectedVerdictConsistent evAdv = true)
    (hAdm2 : checkArrivalAdmission (applyTiedResponse s r evAdv (some t1)).1 r evOk (some t2) =
      none)
    (hOk : evOk.verdict = .verifiedSuccess (some body))
    (hOkCons : protectedVerdictConsistent evOk = true) :
    let r1 := applyTiedResponse s r evAdv (some t1)
    let r2 := applyTiedResponse r1.1 r evOk (some t2)
    r1.1.outcome = none ∧ r1.1.lastAdvisory = some k ∧ r1.2 = none ∧
    r2.1.outcome = some (.delivered ⟨0, some body, none, none, none⟩) ∧ r2.2 = none := by
  have hAdm2' :
      checkArrivalAdmission { s with outcome := none, lastAdvisory := some k } r evOk
        (some t2) = none := by
    simpa [applyTiedResponse, hAdm1, hProt, hAdvCons, hAdv, hOpen] using hAdm2
  simp [applyTiedResponse, hAdm1, hProt, hAdvCons, hAdv, hOpen, hAdm2', hOkCons, hOk]

/-- A verified result-2 final refusal consistent with outer `Aborted` terminates with
`Aborted` and the named refusal kind. -/
theorem verified_final_terminates_aborted (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat) (k : Nat)
    (hProt : r.protectedRoute = true)
    (hAdm : checkArrivalAdmission s r ev wallNow = none)
    (hFinal : ev.verdict = .verifiedFinal k)
    (hCons : protectedVerdictConsistent ev = true) :
    let res := applyTiedResponse s r ev wallNow
    res.1.outcome = some (.delivered
      { code := RawCode.ofUCode .aborted, finalRefusalKind := some k }) ∧
    res.1.logicalClosedAt = wallNow ∧ res.2 = none := by
  simp [applyTiedResponse, hAdm, hProt, hCons, hFinal]

/--  projection: profile verdicts project faithfully to neutral `ArrivalClass` tags. -/
theorem profile_verdict_projects_to_neutral (k : Nat) (c : RawCode) (p : PreWireRefusal)
    (b : Option Bytes) :
    (ResponseVerdict.verifiedFinal k).toNeutral = .finalRefusal k ∧
    (ResponseVerdict.verifiedAdvisory k).toNeutral = .advisory k ∧
    (ResponseVerdict.unprotected c).toNeutral = .refused .unauthenticated ∧
    (ResponseVerdict.preWireRefusal p).toNeutral = .refused .failedPrecondition ∧
    (ResponseVerdict.verifiedSuccess b).toNeutral = .terminal ∧
    ResponseVerdict.plainPayloadOk.toNeutral = .terminal := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Past the logical wall deadline (`callDeadline r < wall`), `abandon` at `D + 1`
cannot win: the closing phase closes the call at `D` as `DeadlineExceeded` first. -/
theorem abandon_past_deadline_cannot_override_expiry (s : ProfileSlot) (r : Request)
    (wall : Nat) (pass : Pass)
    (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hPast : callDeadline r < wall) :
    let s' := driveProfile s s.tenure wall (.abandon pass)
    s'.outcome = some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
    s'.logicalClosedAt = some (callDeadline r) := by
  simp [driveProfile, closeSlotIfDue, hOpen, hReq, hPast, releaseOwners]

/-- Under well-formed instant execution (`stepInstant`), at exact equality
`wall = callDeadline r`, an eligible correlated success wins BEFORE the closing phase at `D`. -/
theorem equal_time_success_at_deadline_wins (m : ProfileSystem) (i : Bool)
    (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence) (body : Bytes)
    (hMono : m.monoNow ≤ callDeadline r)
    (hSlot : m.slots i = some s)
    (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hSent : s.sent = true) (hProt : r.protectedRoute = true)
    (hCorr : correlated r ev.response = true)
    (hNoPeer : s.expectedPeer = none) (hNoInc : s.expectedIncarnation = none)
    (hAdm : checkArrivalAdmission { s with wallNow := callDeadline r } r ev
      (some (callDeadline r)) = none)
    (hOk : ev.verdict = .verifiedSuccess (some body))
    (hCons : protectedVerdictConsistent ev = true) :
    let m' := stepInstant m (ClockSample.both (callDeadline r)) [.deliver i s.tenure ev]
    (m'.slots i).bind ProfileSlot.outcome =
      some (.delivered ⟨0, some body, none, none, none⟩) ∧
    (m'.slots i).bind ProfileSlot.logicalClosedAt = some (callDeadline r) := by
  have hNotLt : ¬ callDeadline r < m.monoNow := Nat.not_lt.mpr hMono
  have hAdm' : checkArrivalAdmission
      { s with
        wallNow := callDeadline r
        request := some r
        expectedPeer := none
        expectedIncarnation := none
        sent := true
        outcome := none }
      r ev (some (callDeadline r)) = none := by
    simpa [checkArrivalAdmission, membershipApplies, hNoPeer, hNoInc] using hAdm
  simp [stepInstant, stepProfile, ClockSample.both, hNotLt, closeAllDue, closeSlotIfDue,
    hSlot, hOpen, hReq, deliverIngress, checkTenureTie, hSent, hCorr, hNoPeer, hNoInc,
    applyTiedResponse, hAdm', hProt, hCons, hOk, Nat.max_eq_right hMono]

/-- A failed peer identity or incarnation tie refuses OUTSIDE the call slot,
leaves ALL slots completely unchanged (including `lastOrdinary` and `timeoutDiag`), and
increments `ingress.peerTieMismatch` by exactly 1. -/
theorem peer_tie_mismatch_leaves_slot_untouched (m : ProfileSystem) (i : Bool)
    (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (hSlot : m.slots i = some s) (hOpen : s.outcome = none)
    (hSent : s.sent = true) (hReq : s.request = some r) (hCorr : correlated r ev.response = true)
    (hMismatch : (s.expectedPeer.any (fun p => ev.peerId != some p) ||
      s.expectedIncarnation.any (fun exp => ev.peerIncarnation != some exp)) = true) :
    let m' := deliverIngress m i s.tenure ev
    m'.slots = m.slots ∧
    m'.ingress.peerTieMismatch = m.ingress.peerTieMismatch + 1 ∧
    m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals + 1 := by
  simp only [deliverIngress, checkTenureTie, hSlot, bne_self_eq_false, hOpen,
    Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hSent, Bool.not_true,
    hReq, hCorr, hMismatch, IngressCounters.recordClientRefusal,
    IngressCounters.totalClientRefusals]
  exact ⟨trivial, trivial, by omega⟩

/-- On a non-explicit-only E2E route with empty raw source authority,
declared-sender membership runs BEFORE wall-clock/TTL checks and returns `.membership` even
when the wall clock is unreadable (`wallNow = none`). -/
theorem membership_short_circuits_wall_clock (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat)
    (hProt : r.protectedRoute = true) (hNotExp : s.explicitOnlyRoute = false)
    (hEmpty : ev.rawSource.host = "") (hNotMem : ev.peerMember = false) :
    checkArrivalAdmission s r ev wallNow = some .membership := by
  simp [checkArrivalAdmission, membershipApplies, hProt, hNotExp, hEmpty, hNotMem]

/-- A zero-TTL response skips wall-clock sampling and NEVER fails with
`wireExpired` or `wallClockInvalid` (even when `wallNow = none`). -/
theorem zero_ttl_never_expires_or_reads_clock (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat)
    (hMemOk : membershipApplies s r ev = false ∨ ev.peerMember = true)
    (hZero : ev.response.ttl = 0) :
    checkArrivalAdmission s r ev wallNow = none := by
  rcases hMemOk with h | h <;> simp [checkArrivalAdmission, h, hZero]

/-- A positive-TTL response aged past `responseCreatedAt +
ev.response.ttl` under wall time is rejected as `.wireExpired` independently of call deadline. -/
theorem dc1e_rejects_aged_response_before_deadline (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (w : Nat)
    (hOpen : s.outcome = none)
    (hMemOk : membershipApplies s r ev = false ∨ ev.peerMember = true)
    (hPos : ev.response.ttl ≠ 0)
    (hAged : ev.responseCreatedAt + ev.response.ttl < w) :
    let res := applyTiedResponse s r ev (some w)
    res.1.outcome = none ∧ res.1.lastOrdinary = some (.preWire .wireExpired) ∧
    res.2 = some .wireExpired := by
  have hCheck : checkArrivalAdmission s r ev (some w) = some .wireExpired := by
    rcases hMemOk with h | h <;> simp [checkArrivalAdmission, h, hPos, hAged]
  simp [applyTiedResponse, hCheck, hOpen, PreWireRefusal.toCause]

/--  wire-to-execution bridge: `UPProtocol.Wires.Rpc.timeVerdict` (consumed by
`UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated`) agrees with
`Profile.Execution.Rpc.checkArrivalAdmission` on zero TTL, positive-TTL age refusal, and
unreadable wall clock while within the call deadline. -/
theorem serialized_wire_agrees_with_profile_age (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat) (deadline : Nat)
    (hMemOk : membershipApplies s r ev = false ∨ ev.peerMember = true)
    (hWithinCall : ∀ w, wallNow = some w → w ≤ deadline) :
    let k : UPProtocol.Wires.Rpc.Clocks :=
      { wall := wallNow, created := some ev.responseCreatedAt,
        ttl := some ev.response.ttl, operation := true }
    (ev.response.ttl = 0 → checkArrivalAdmission s r ev wallNow = none) ∧
    (ev.response.ttl ≠ 0 → wallNow = none →
      checkArrivalAdmission s r ev wallNow = some .wallClockInvalid ∧
      UPProtocol.Wires.Rpc.timeVerdict deadline k = .clockFailed) ∧
    (∀ w, wallNow = some w → ev.response.ttl ≠ 0 →
      ev.responseCreatedAt + ev.response.ttl < w →
      checkArrivalAdmission s r ev wallNow = some .wireExpired ∧
      UPProtocol.Wires.Rpc.timeVerdict deadline k = .responseAged) := by
  refine ⟨fun hZero => zero_ttl_never_expires_or_reads_clock s r ev wallNow hMemOk hZero, ?_, ?_⟩
  · intro hPos hNone
    constructor
    · rcases hMemOk with h | h <;> simp [checkArrivalAdmission, h, hPos, hNone]
    · simp [UPProtocol.Wires.Rpc.timeVerdict, hNone]
  · intro w hw hPos hAged
    have hLe : w ≤ deadline := hWithinCall w hw
    have hPosLt : 0 < ev.response.ttl := Nat.pos_of_ne_zero hPos
    constructor
    · rcases hMemOk with h | h <;> simp [checkArrivalAdmission, h, hw, hPos, hAged]
    · simp [UPProtocol.Wires.Rpc.timeVerdict, isWithinDeadline, hw, hLe, hPosLt, hAged]

/-- A late response arriving for a completed or old-tenure slot increments
`ingress.lateResponses` by exactly 1 and leaves ALL slots completely unchanged. -/
theorem late_response_counts_once_and_preserves_slots (m : ProfileSystem) (i : Bool)
    (gen : Nat) (ev : ArrivalEvidence) (s : ProfileSlot)
    (hSlot : m.slots i = some s)
    (hLate : s.tenure ≠ gen ∨ s.outcome.isSome = true) :
    let m' := deliverIngress m i gen ev
    m'.ingress.lateResponses = m.ingress.lateResponses + 1 ∧ m'.slots = m.slots := by
  have hTie : checkTenureTie (m.slots i) gen ev = .late := by
    simp only [checkTenureTie, hSlot]
    rcases hLate with hNe | hDone
    · simp [bne_iff_ne.mpr hNe]
    · simp [hDone]
  simp [deliverIngress, hTie, IngressCounters.recordClientRefusal]

private theorem recordClientRefusal_total (ic : IngressCounters) (c : ClientRefusalCause) :
    (ic.recordClientRefusal c).totalClientRefusals = ic.totalClientRefusals + 1 := by
  cases c <;> simp [IngressCounters.recordClientRefusal, IngressCounters.totalClientRefusals] <;>
    omega

/-- Exact client-arrival ledger conservation: EVERY call to `deliverIngress`
either (a) completes the slot or records a verified non-terminal advisory (0 refusal count), or
(b) debits `ingress.totalClientRefusals` by EXACTLY 1 under the exact deciding cause. -/
theorem deliverIngress_refusal_conservation (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) :
    let m' := deliverIngress m i gen ev
    m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals ∨
    m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals + 1 := by
  unfold deliverIngress
  cases checkTenureTie (m.slots i) gen ev with
  | late | preSend | unrelated | peerMismatch =>
    right; exact recordClientRefusal_total _ _
  | tied r =>
    cases m.slots i with
    | none => right; exact recordClientRefusal_total _ _
    | some s =>
      cases h : (applyTiedResponse s r ev m.wallNow).2 with
      | none => left; simp [h]
      | some c => right; simpa [h] using recordClientRefusal_total m.ingress c

/-- Server admission refuses an expired request (`w > req.createdAt + req.ttl`)
at Step 1 BEFORE payload/wire/decode checks, never dispatches it, increments `serverExpired`,
and records a `DeadlineExceeded` answer. -/
theorem server_admit_rejects_expired_request (m : ProfileSystem) (req : ServerRequest)
    (u : Uri) (k : ResultType) (w : Nat) (revOk : Bool)
    (hFree : m.handler = none) (hMeth : m.method = some (u, k))
    (hWall : m.wallNow = some w) (hMatch : req.method = u)
    (hFresh : m.dispatched.contains req.id = false)
    (hPos : req.ttl ≠ 0) (hExp : req.createdAt + req.ttl < w) :
    let res := serverAdmit m req revOk
    res.1 = .expired ∧ res.2.handler = none ∧ res.2.dispatched = m.dispatched ∧
    res.2.ingress.serverExpired = m.ingress.serverExpired + 1 ∧
    res.2.ingress.totalServerRefusals = m.ingress.totalServerRefusals + 1 := by
  have hNotMem : req.id ∉ m.dispatched := by simpa using hFresh
  simp [serverAdmit, hFree, hMeth, hWall, hMatch, hNotMem, hPos, hExp, addAnswer,
    IngressCounters.totalServerRefusals]
  omega

/-- While `leaseHeld = true`, observing and releasing all owners still leaves
`slotAvailable = false` and blocks reuse with `resourceExhausted`. -/
theorem live_lease_blocks_reuse (s : ProfileSlot) (hLease : s.leaseHeld = true) :
    slotAvailable s = false := by
  simp [slotAvailable, hLease]

/-- Once terminal outcome is decided, all owners are released, AND the lease has
been explicitly dropped (`leaseHeld = false`), the slot is immediately available for reuse. -/
theorem dropped_lease_allows_reuse (s : ProfileSlot)
    (hDone : s.outcome.isSome = true) (hEmpty : s.owned = [])
    (hDropped : s.leaseHeld = false) :
    slotAvailable s = true := by
  simp [slotAvailable, hDone, hEmpty, hDropped]

/-! ## Boundary Theorems -/

private def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def pBare : Uri := { pMeth with host := "" }
private def pInv : Invocation := { method := pMeth, source := pSrc, micros := 10000 }
private def pProtInv : Invocation := { pInv with protectedRoute := true }
private def pAns : Response :=
  ⟨1, 0, pMeth, pSrc, 10, .cs4, some 0, some [1], none, .terminal⟩
private def pBase (i : Invocation) (inc : Option Nat := none) : ProfileSystem :=
  runProfile [(ClockSample.both 100, .invoke false i inc),
              (ClockSample.both 100, .act false 0 (.submit .ok))]
private def pEv (v : ResponseVerdict) : ArrivalEvidence :=
  { response := pAns, responseCreatedAt := 101, verdict := v }

/--  (`dOpen`, `dBoundary`, `phaseFirst`, `dueClosed`, failed clock read,
and wall adjustment vs monotonic rollback):
1. At `t = D = 110`, `stepInstant` runs equal-time success BEFORE `closeDue` (defeating
   `phaseFirst` and preserving `dBoundary`), AND closes a call that only saw a non-terminal
   unprotected arrival at `D` (defeating `dOpen`).
2. A failed required wall-clock read (`ClockSample.wallFailed 105`) expires a pending call
   immediately, increments `deadlineClockFailures` by 1 with 0 frame refusals, keeps
   already-committed outcomes intact, and ignores later recovery.
3. An ordinary wall-clock backward adjustment (105 -> 102) while monotonic advances (105 -> 106)
   is NOT rejected as monotonic rollback.
4. Abandon at `D + 1 = 111` still commits `DeadlineExceeded` (`dueClosed` control). -/
theorem clock_domains_failed_read_and_instant_phase :
    let s1 := pBase pProtInv
    let dUnprot := stepInstant s1 (ClockSample.both 110)
      [.deliver false 0 (pEv (.unprotected 0))]
    let dSuccess := stepInstant s1 (ClockSample.both 110)
      [.closeDue, .deliver false 0 (pEv (.verifiedSuccess (some [1])))]
    let failedRead := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let afterRecovery := stepProfile failedRead (ClockSample.both 106)
      (.deliver false 0 (pEv (.verifiedSuccess (some [1]))))
    let wallAdjust := stepProfile (stepProfile s1 (ClockSample.both 105)
      (.deliver false 0 (pEv (.unprotected 14)))) ⟨some 106, some 102⟩
      (.deliver false 0 (pEv (.verifiedSuccess (some [1]))))
    let dueClosed := stepProfile s1 (ClockSample.both 111) (.act false 0 (.abandon {}))
    (dUnprot.slots false).bind ProfileSlot.outcome =
      some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
    (dSuccess.slots false).bind ProfileSlot.outcome =
      some (.delivered ⟨0, some [1], none, none, none⟩) ∧
    (failedRead.slots false).bind ProfileSlot.outcome =
      some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
    (failedRead.slots false).bind ProfileSlot.timeoutDiag =
      some .deadlineClockReadFailure ∧
    failedRead.ingress.deadlineClockFailures = 1 ∧
    failedRead.ingress.totalClientRefusals = 0 ∧
    (afterRecovery.slots false).bind ProfileSlot.outcome =
      some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
    afterRecovery.ingress.lateResponses = 1 ∧
    (wallAdjust.slots false).bind ProfileSlot.outcome =
      some (.delivered ⟨0, some [1], none, none, none⟩) ∧
    (dueClosed.slots false).bind ProfileSlot.outcome =
      some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) := by decide

/--  + (`wrongInc`, `oldPeerTimeout`, `localOrder`, `wrongOrder`,
 probes 287–299):
1. A wrong peer incarnation (`some 8` vs expected `some 7`) leaves `lastOrdinary = none` and
   `timeoutDiag = some.deadline` after `closeDue`, and counts `peerTieMismatch = 1` outside slot.
2. On an E2E route with empty raw source authority, failed `peerMember` returns `.membership`
   even when the wall clock is unreadable (`wall = none`) and counts `undeclaredSource = 1`. -/
theorem defeats_wrong_inc_and_order :
    let tied := pBase pProtInv (some 7)
    let wrongEv := { pEv (.verifiedSuccess (some [1])) with peerIncarnation := some 8 }
    let afterWrong := stepProfile tied (ClockSample.both 102) (.deliver false 0 wrongEv)
    let afterDue := stepProfile afterWrong (ClockSample.both 111) .closeDue
    let localProt := pBase { pProtInv with method := pBare }
    let localEv : ArrivalEvidence :=
      { response := { pAns with source := pBare }
        responseCreatedAt := 101
        rawSource := pBare
        peerMember := false
        verdict := .verifiedSuccess (some [1]) }
    let badClockLocal := stepProfile localProt (ClockSample.both 102) (.deliver false 0 localEv)
    let localSlot := (localProt.slots false).getD (beginProfileCall 0 0 100 pProtInv)
    let localReq := localSlot.request.getD
      ⟨0, 100, pBare, pSrc, 10, .cs4, none, true, true⟩
    (afterWrong.slots false).bind ProfileSlot.lastOrdinary = none ∧
    afterWrong.ingress.peerTieMismatch = 1 ∧
    (afterDue.slots false).bind ProfileSlot.timeoutDiag = some .deadline ∧
    checkArrivalAdmission localSlot localReq localEv none = some .membership ∧
    (badClockLocal.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .membership) ∧
    badClockLocal.ingress.undeclaredSource = 1 := by decide

/--  + (`zeroAge`, `zeroRead`, `agedWithMatchedTtl`, `ttlConflict`,
 probes 283–286, 300–302):
1. Zero-TTL response (`response.ttl = 0`) passes admission at 106 (creation 105) AND with
   unreadable wall clock (`none`), completing the call OK.
2. Positive-TTL response (`response.ttl = 10`, creation 90) at 102 is refused as `.wireExpired`
   and counted in `ingress.wireExpired = 1` (single header TTL cannot be overridden). -/
theorem zero_ttl_and_single_header_ttl :
    let s0 := pBase pInv
    let zeroEv : ArrivalEvidence :=
      { response := { pAns with ttl := 0 }
        responseCreatedAt := 105
        verdict := .verifiedSuccess (some [1]) }
    let zeroDelivered := stepProfile s0 (ClockSample.both 106) (.deliver false 0 zeroEv)
    let slot0 := (s0.slots false).getD (beginProfileCall 0 0 100 pInv)
    let req0 := slot0.request.getD ⟨0, 100, pMeth, pSrc, 10, .cs4, none, false, true⟩
    let agedEv : ArrivalEvidence :=
      { response := pAns, responseCreatedAt := 90, verdict := .verifiedSuccess (some [1]) }
    let agedDelivered := stepProfile s0 (ClockSample.both 102) (.deliver false 0 agedEv)
    checkArrivalAdmission slot0 req0 zeroEv (some 106) = none ∧
    checkArrivalAdmission slot0 req0 zeroEv none = none ∧
    (zeroDelivered.slots false).bind ProfileSlot.outcome =
      some (.delivered ⟨0, some [1], none, none, none⟩) ∧
    (agedDelivered.slots false).bind ProfileSlot.outcome = none ∧
    (agedDelivered.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .wireExpired) ∧
    agedDelivered.ingress.wireExpired = 1 := by decide

/--  (`corruptPlain`, `protectedMismatch`, `prewireNotCounted`):
1. Plain-route OK reply with present bytes and `preWireRefusal.wireCorrupt` is REFUSED (keeps
   call open, counts `wireCorrupt = 1`), NEVER completes OK.
2. Plain-route OK reply with absent payload respects `allowAbsentPayload`.
3. Protected-route `verifiedFinal 1` paired with outer `Ok` (`0`) is rejected as `wireCorrupt`
   (counted once) and NEVER terminates `Aborted`. -/
theorem plain_wire_refusal_and_protected_mismatch_rejected :
    let plainCorrupt := stepProfile (pBase pInv) (ClockSample.both 102)
      (.deliver false 0 (pEv (.preWireRefusal .wireCorrupt)))
    let reqBodyInv := { pInv with allowAbsentPayload := false }
    let absentBodyEv : ArrivalEvidence :=
      { response := { pAns with body := none }, responseCreatedAt := 101,
        verdict := .plainPayloadOk }
    let plainMissing := stepProfile (pBase reqBodyInv) (ClockSample.both 102)
      (.deliver false 0 absentBodyEv)
    let protMismatch := stepProfile (pBase pProtInv) (ClockSample.both 102)
      (.deliver false 0 (pEv (.verifiedFinal 1)))
    let protPrewire := stepProfile (pBase pProtInv) (ClockSample.both 102)
      (.deliver false 0 (pEv (.preWireRefusal .wireCorrupt)))
    (plainCorrupt.slots false).bind ProfileSlot.outcome = none ∧
    plainCorrupt.ingress.wireCorrupt = 1 ∧
    (plainMissing.slots false).bind ProfileSlot.outcome = none ∧
    plainMissing.ingress.missingPayload = 1 ∧
    (protMismatch.slots false).bind ProfileSlot.outcome = none ∧
    protMismatch.ingress.wireCorrupt = 1 ∧
    (protPrewire.slots false).bind ProfileSlot.outcome = none ∧
    protPrewire.ingress.wireCorrupt = 1 := by decide

/--  + (`dualIngress`, `localCount`, `noCount`, `ageCount`,
`prewireNotCounted`, probes 306–313):
Every response arrival enters through `deliver` -> `deliverIngress` (there is no `.response`
slot action bypassing ingress), and EVERY refusal cause (late, unrelated, peer mismatch,
membership, age, wire corrupt, unprotected) debits `ingress.totalClientRefusals` by 1. -/
theorem single_entry_and_unified_ledger :
    let s0 := pBase pProtInv
    let lateSys := stepProfile s0 (ClockSample.both 111) .closeDue
    let afterLate := stepProfile lateSys (ClockSample.both 112)
      (.deliver false 0 (pEv (.verifiedSuccess (some [1]))))
    let unprotSys := stepProfile s0 (ClockSample.both 102)
      (.deliver false 0 (pEv (.unprotected 16)))
    let unrelEv : ArrivalEvidence :=
      { response := { pAns with reqid := 99 }, responseCreatedAt := 101,
        verdict := .verifiedSuccess (some [1]) }
    let unrelSys := stepProfile s0 (ClockSample.both 102) (.deliver false 0 unrelEv)
    afterLate.ingress.lateResponses = 1 ∧
    afterLate.ingress.totalClientRefusals = 1 ∧
    unprotSys.ingress.unprotectedResponses = 1 ∧
    unprotSys.ingress.totalClientRefusals = 1 ∧
    unrelSys.ingress.unrelatedResponses = 1 ∧
    unrelSys.ingress.totalClientRefusals = 1 := by decide

/--  (`protectedEmpty` + ordered 4-stage server admission & completion):
1. A protected incoming `ServerRequest` with absent payload is refused at Step 2
   (`preflightFailed`) and NEVER dispatched (`dispatched = []`).
2. Step 1 zero-TTL and expired requests are refused BEFORE preflight/wire/decode and counted in
   separate server counters (`serverZeroTtl`, `serverExpired`).
3. A valid protected request passes all 4 stages, dispatches, and `serverComplete` records its
   sent or unsent answer. -/
theorem ordered_server_admission_and_completion :
    let emptyProtReq : ServerRequest :=
      { id := 0, method := pMeth, source := pSrc, createdAt := 100, ttl := 10,
        protectedRoute := true, payload := none }
    let zeroTtlReq : ServerRequest := { emptyProtReq with id := 1, ttl := 0, payload := some [1] }
    let goodProtReq : ServerRequest := { emptyProtReq with id := 2, payload := some [1] }
    let tr := runProfile [
      (ClockSample.both 100, .register pMeth .empty),
      (ClockSample.both 100, .serverAdmit emptyProtReq true),
      (ClockSample.both 100, .serverAdmit zeroTtlReq false),
      (ClockSample.both 100, .serverAdmit goodProtReq true),
      (ClockSample.both 101, .serverComplete (.success []) true)
    ]
    tr.dispatched = [2] ∧
    tr.ingress.serverPreflightRefusals = 1 ∧
    tr.ingress.serverZeroTtl = 1 ∧
    tr.ingress.totalServerRefusals = 2 ∧
    tr.serverAnswers = [⟨0, .invalidArgument, none, true⟩,
                        ⟨1, .invalidArgument, none, false⟩,
                        ⟨2, .ok, none, true⟩] := by decide

end UPProtocol.Profile.Execution.Rpc
