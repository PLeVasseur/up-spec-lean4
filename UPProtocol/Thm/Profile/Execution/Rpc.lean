import UPProtocol.Spec.Profile.Execution.Rpc
import UPProtocol.Thm.Execution.Rpc
import UPProtocol.Spec.Wires.Window

/-!
# Profile Execution RPC proofs

## Main theorems

* Protected verdicts: `unprotected_never_populates_advisory`, `advisory_then_success_completes`,
  `verified_final_terminates_aborted`, `refusalKind_ofNat_iff`, `checkProtected_closed_ranges`,
  `protected_ordinary_diagnostics_from_response`, `protected_diagnostics_bound_to_response`,
  `wire_refusal_kinds_are_closed`,
  `plain_wire_refusal_and_protected_mismatch_rejected`, `protected_out_of_range_rejected`.
* Strict deadline: `closeSlotIfDue_not_due`, `closeDue_at_or_before_deadline_keeps_pending`,
  `timer_at_or_before_deadline_keeps_pending`, `timer_step_keeps_pending`,
  `timers_at_or_before_deadline_keep_pending`, `abandon_past_deadline_cannot_override_expiry`,
  `closeAllDue_idem`, `empty_instant_closes`, `stepInstant_append`,
  `equal_time_success_at_deadline_wins`, `deadline_equality_all_orders`,
  `empty_instant_regression`.
* Clocks: `normalize_wellFormed`, `normalize_keeps_wall`, `normalize_of_wellFormed`,
  `failed_wall_read_expires_pending`, `driveProfileUnclocked_committed_actions`,
  `clock_domains_failed_read_and_rollback`, `clock_failure_still_serves_caller`.
* Diagnostics: `timeoutDiagnostic_advisory_precedence`, `both_expiry_paths_same_diagnostic`,
  `expiry_diagnostic_precedence_trace`.
* Owners: `releaseOwners_pending_keeps_all`, `owner_release_follows_use_state`,
  `live_lease_blocks_reuse`, `dropped_lease_allows_reuse`.
* Ties and ages: `peer_tie_mismatch_leaves_slot_untouched`, `membership_short_circuits_wall_clock`,
  `defeats_wrong_inc_and_order`, `zero_ttl_never_expires_or_reads_clock`,
  `dc1e_rejects_aged_response_before_deadline`, `serialized_wire_agrees_with_profile_age`,
  `zero_ttl_and_single_header_ttl`, `separate_age_read_reachable`.
* Ledgers: `recordClientRefusal_exact`, `applyTiedResponse_accept`, `applyTiedResponse_refuse`,
  `deliverIngress_ledger_exact`, `deliverIngress_route_ledger_exact`,
  `deliverIngress_refusal_conservation`, `late_response_counts_once_and_preserves_slots`,
  `single_entry_and_unified_ledger`.
* Saturation: `saturate_le_ceiling`, `saturate_stays_saturated`, `saturate_no_lost_increment`,
  `bumpFault_exact`, `fault_observation_saturates`.
* Server: `serverCheck_table`, `serverCheck_table_expired_and_fresh_control`,
  `serverAdmit_refusal_exact` (including its silent-refusal clause),
  `server_admit_rejects_expired_request`, `ordered_server_admission_and_completion`,
  `server_refusal_answers_table`.
-/

namespace UPProtocol.Profile.Execution.Rpc

open UPProtocol.Execution
open UPProtocol.Execution.Rpc

/-! ## Protected verdicts and closed ranges -/

/-- `RefusalKind.ofNat?` decodes exactly the seven defined kinds 1 through 7 and inverts
`RefusalKind.toNat`. -/
theorem refusalKind_ofNat_iff (k : Nat) :
    validRefusalKind k = true ↔ 1 ≤ k ∧ k ≤ 7 := by
  constructor
  · intro h
    unfold validRefusalKind at h
    match k, h with
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => omega
  · rintro ⟨h1, h7⟩
    unfold validRefusalKind
    match k, h1, h7 with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl

/-- Every refusal kind encodes into 1–7 and decodes back to itself. -/
theorem refusalKind_toNat_range (k : RefusalKind) :
    1 ≤ k.toNat ∧ k.toNat ≤ 7 ∧ RefusalKind.ofNat? k.toNat = some k := by
  cases k <;> decide

/-- A protected verdict admitted by `checkProtected` carries only Profile 1 values: a final or
advisory kind decodes the claimed byte 32 into 1–7, and an ordinary failure status lies in
1–16 and equals the outer `commstatus`. -/
theorem checkProtected_closed_ranges (ev : ArrivalEvidence) :
    (∀ k, ev.verdict = .verifiedFinal k → ∀ c, checkProtected ev = some c →
      ∃ kind, c = .final kind ∧ RefusalKind.ofNat? k = some kind) ∧
    (∀ k, ev.verdict = .verifiedAdvisory k → ∀ c, checkProtected ev = some c →
      ∃ kind, c = .advisory kind ∧ RefusalKind.ofNat? k = some kind) ∧
    (∀ st b p, ev.verdict = .verifiedOrdinaryFailure st b p → ∀ c, checkProtected ev = some c →
      validProtectedStatus st = true ∧ st ≠ 0 ∧ ev.response.code = some st ∧
        ev.response.body = b ∧ ev.response.parsed = p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hv c hc
    simp only [checkProtected, hv] at hc
    split at hc
    · cases hk : RefusalKind.ofNat? k with
      | none => simp [hk] at hc
      | some kind => exact ⟨kind, by simp [hk] at hc; exact hc.symm, rfl⟩
    · cases hc
  · intro k hv c hc
    simp only [checkProtected, hv] at hc
    split at hc
    · cases hk : RefusalKind.ofNat? k with
      | none => simp [hk] at hc
      | some kind => exact ⟨kind, by simp [hk] at hc; exact hc.symm, rfl⟩
    · cases hc
  · intro st b p hv c hc
    simp only [checkProtected, hv] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
      exact ⟨h.1.1.1.2, h.1.1.1.1, h.1.1.2, h.1.2, h.2⟩
    · cases hc

/-- Every protected ordinary-failure diagnostic delivered through `deliverIngress` originates in
`ev.response.parsed`; absent `ev.response.parsed` yields no diagnostics. -/
theorem protected_ordinary_diagnostics_from_response (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) (s : ProfileSlot) (r : Request) (st : RawCode) (b : Option Bytes)
    (p : Option ReceivedStatus) (d : ProfileDelivery)
    (hSlot : m.slots i = some s) (hOpen : s.outcome = none)
    (hTie : checkTenureTie (m.slots i) gen ev = .tied r) (hProt : r.protectedRoute = true)
    (hVerdict : ev.verdict = .verifiedOrdinaryFailure st b p)
    (hOut : ((deliverIngress m i gen ev).slots i).bind ProfileSlot.outcome = some (.delivered d)) :
    p = ev.response.parsed ∧ b = ev.response.body ∧ ev.response.code = some st ∧
    (∀ diag, d.details = some diag → ev.response.parsed = some diag) ∧
    (∀ diag, d.mismatchedDetails = some diag → ev.response.parsed = some diag) ∧
    (ev.response.parsed = none → d.details = none ∧ d.mismatchedDetails = none) := by
  have hDel : ((deliverIngress m i gen ev).slots i) =
      some (applyTiedResponse s r ev m.wallNow).1 := by
    unfold deliverIngress
    rw [hTie, hSlot]
    dsimp only
    cases (applyTiedResponse s r ev m.wallNow).2 <;> simp [recordClient]
  rw [hDel] at hOut
  simp only [Option.bind_some] at hOut
  unfold applyTiedResponse at hOut
  cases hAdm : checkArrivalAdmission s r ev m.wallNow with
  | some pre => simp [hAdm, hOpen] at hOut
  | none =>
    simp only [hAdm, hProt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOut
    cases hChk : checkProtected ev with
    | none => simp [hChk, hOpen] at hOut
    | some cp =>
      have hClosed := (checkProtected_closed_ranges ev).2.2 st b p hVerdict cp hChk
      have hCp : cp = .ordinaryFailure st b ev.response.parsed := by
        simp only [checkProtected, hVerdict] at hChk
        split at hChk
        · cases hChk; rfl
        · cases hChk
      subst hCp
      simp only [hChk] at hOut
      cases hOut
      refine ⟨hClosed.2.2.2.2.symm, hClosed.2.2.2.1.symm, hClosed.2.2.1, ?_, ?_, ?_⟩
      · intro diag hd
        cases hp : ev.response.parsed with
        | none => simp [hp] at hd
        | some v =>
          simp only [hp, Option.filter_some] at hd
          split at hd
          · cases hd; rfl
          · cases hd
      · intro diag hd
        cases hp : ev.response.parsed with
        | none => simp [hp] at hd
        | some v =>
          simp only [hp, Option.filter_some] at hd
          split at hd
          · cases hd; rfl
          · cases hd
      · intro hp; simp [hp]

/-- Projection against the neutral wire model: every nonzero byte-32 kind that
`UPProtocol.Wires.Replay.refusalKind` assigns is one of the seven closed kinds, and each named
wire cause maps to the same-named `RefusalKind`. (Kind `0` marks the undeclared-ID
`InvalidArgument` answer, which carries no refusal kind.) -/
theorem wire_refusal_kinds_are_closed (c : UPProtocol.Wires.Replay.Cause) (k : Nat)
    (h : UPProtocol.Wires.Replay.refusalKind c = some k) (hk : k ≠ 0) :
    validRefusalKind k = true ∧
    (UPProtocol.Wires.Replay.refusalKind .stale = some RefusalKind.stale.toNat ∧
     UPProtocol.Wires.Replay.refusalKind .duplicate = some RefusalKind.repeated.toNat ∧
     UPProtocol.Wires.Replay.refusalKind .outOfWindow = some RefusalKind.outOfWindow.toNat ∧
     UPProtocol.Wires.Replay.refusalKind .belowFloor = some RefusalKind.belowFloor.toNat ∧
     UPProtocol.Wires.Replay.refusalKind .contended = some RefusalKind.contended.toNat ∧
     UPProtocol.Wires.Replay.refusalKind .retired = some RefusalKind.retired.toNat ∧
     UPProtocol.Wires.Replay.refusalKind .older = some RefusalKind.older.toNat) := by
  refine ⟨?_, by decide⟩
  unfold UPProtocol.Wires.Replay.refusalKind at h
  split at h <;> cases h <;> first | decide | exact absurd rfl hk

/-- Post-tie admission depends on the slot only through `explicitOnlyRoute`. -/
theorem checkArrivalAdmission_congr (s s' : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (w : Option Nat) (h : s.explicitOnlyRoute = s'.explicitOnlyRoute) :
    checkArrivalAdmission s r ev w = checkArrivalAdmission s' r ev w := by
  simp [checkArrivalAdmission, membershipApplies, h]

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
  simp [applyTiedResponse, hAdm, hProt, checkProtected, hVerdict]

/-- A checked result-3 advisory records `lastAdvisory := some kind.toNat` while keeping the call
open (no refusal count), AND a subsequent checked result-0 success completes the call with
effective OK (`0`). -/
theorem advisory_then_success_completes (s : ProfileSlot) (r : Request)
    (evAdv evOk : ArrivalEvidence) (t1 t2 : Nat) (kind : RefusalKind) (body : Bytes)
    (hProt : r.protectedRoute = true) (hOpen : s.outcome = none)
    (hAdm1 : checkArrivalAdmission s r evAdv (some t1) = none)
    (hAdv : checkProtected evAdv = some (.advisory kind))
    (hAdm2 : checkArrivalAdmission s r evOk (some t2) = none)
    (hOk : checkProtected evOk = some (.success (some body))) :
    let r1 := applyTiedResponse s r evAdv (some t1)
    let r2 := applyTiedResponse r1.1 r evOk (some t2)
    r1.1.outcome = none ∧ r1.1.lastAdvisory = some kind.toNat ∧ r1.2 = none ∧
    r2.1.outcome = some (.delivered ⟨0, some body, none, none, none⟩) ∧ r2.2 = none := by
  have h1 : applyTiedResponse s r evAdv (some t1) =
      ({ s with lastAdvisory := some kind.toNat }, none) := by
    simp [applyTiedResponse, hAdm1, hProt, hAdv]
  have hAdm2' :
      checkArrivalAdmission { s with lastAdvisory := some kind.toNat } r evOk (some t2) =
        none := by
    rw [checkArrivalAdmission_congr { s with lastAdvisory := some kind.toNat } s r evOk _ rfl]
    exact hAdm2
  have h2 : applyTiedResponse { s with lastAdvisory := some kind.toNat } r evOk (some t2) =
      ({ s with lastAdvisory := some kind.toNat,
                outcome := some (.delivered ⟨0, some body, none, none, none⟩),
                logicalClosedAt := some t2 }, none) := by
    unfold applyTiedResponse
    rw [hAdm2']
    simp [hProt, hOk]
  simp only [h1, h2]
  simp [hOpen]

/-- A checked result-2 final refusal terminates with `Aborted` and the named refusal kind, whose
byte-32 value lies in 1–7. -/
theorem verified_final_terminates_aborted (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat) (kind : RefusalKind)
    (hProt : r.protectedRoute = true)
    (hAdm : checkArrivalAdmission s r ev wallNow = none)
    (hFinal : checkProtected ev = some (.final kind)) :
    let res := applyTiedResponse s r ev wallNow
    res.1.outcome = some (.delivered
      { code := RawCode.ofUCode .aborted, finalRefusalKind := some kind.toNat }) ∧
    res.1.logicalClosedAt = wallNow ∧ res.2 = none ∧
    1 ≤ kind.toNat ∧ kind.toNat ≤ 7 := by
  have hk := refusalKind_toNat_range kind
  simp [applyTiedResponse, hAdm, hProt, hFinal, hk.1, hk.2.1]

/-- Tag projection only (by reflexivity): profile verdicts project to neutral `ArrivalClass`
tags. This is NOT a trace refinement of the neutral client. -/
theorem profile_verdict_projects_to_neutral (k : Nat) (c : RawCode) (p : PreWireRefusal)
    (b : Option Bytes) :
    (ResponseVerdict.verifiedFinal k).toNeutral = .finalRefusal k ∧
    (ResponseVerdict.verifiedAdvisory k).toNeutral = .advisory k ∧
    (ResponseVerdict.unprotected c).toNeutral = .refused .unauthenticated ∧
    (ResponseVerdict.preWireRefusal p).toNeutral = .refused .failedPrecondition ∧
    (ResponseVerdict.verifiedSuccess b).toNeutral = .terminal ∧
    ResponseVerdict.plainPayloadOk.toNeutral = .terminal := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Strict deadline -/

/-- Strict expiry: at `wall ≤ D` the closer never changes the outcome of a slot. -/
theorem closeSlotIfDue_not_due (s : ProfileSlot) (r : Request) (wall : Nat)
    (hReq : s.request = some r) (hLe : wall ≤ callDeadline r) :
    (closeSlotIfDue s wall).outcome = s.outcome := by
  have hNot : ¬ callDeadline r < wall := Nat.not_lt.mpr hLe
  unfold closeSlotIfDue
  cases s.outcome <;> simp [hReq, hNot]

/-- A `closeDue` event at any readable `wall ≤ D` leaves a pending call pending. -/
theorem closeDue_at_or_before_deadline_keeps_pending (m : ProfileSystem) (i : Bool)
    (s : ProfileSlot) (r : Request) (w : Nat)
    (hSlot : m.slots i = some s) (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hLe : w ≤ callDeadline r) :
    ((stepProfile m (ClockSample.both w) .closeDue).slots i).bind ProfileSlot.outcome =
      none := by
  have hNot : ¬ callDeadline r < w := Nat.not_lt.mpr hLe
  simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both, hSlot,
    closeSlotIfDue, hReq, hOpen, hNot]

/-- A timer wakeup (`closeDeadline`) at any `wall ≤ D` leaves a pending call pending. -/
theorem timer_at_or_before_deadline_keeps_pending (s : ProfileSlot) (r : Request) (w : Nat)
    (hReq : s.request = some r) (hOpen : s.outcome = none) (hLe : w ≤ callDeadline r) :
    (driveProfile s s.tenure w .closeDeadline).outcome = none ∧
    (driveProfile s s.tenure w .closeDeadline).timerDelivered = true := by
  have hNot : ¬ callDeadline r < w := Nat.not_lt.mpr hLe
  simp [driveProfile, driveSettled, drivePending, closeSlotIfDue, hReq, hOpen, hNot]

/-- Nonterminal timer events: the `closeDue` wakeup and the `closeDeadline` slot action. -/
def ProfileEvent.isTimer : ProfileEvent → Bool
  | .closeDue => true
  | .act _ _ .closeDeadline => true
  | _ => false

/-- One timer event at readable `wall ≤ D` keeps a pending call with request `r` pending. -/
theorem timer_step_keeps_pending (m : ProfileSystem) (i : Bool) (r : Request) (w : Nat)
    (e : ProfileEvent) (he : e.isTimer = true) (hLe : w ≤ callDeadline r)
    (h : ∃ s, m.slots i = some s ∧ s.request = some r ∧ s.outcome = none) :
    ∃ s, (stepProfile m (ClockSample.both w) e).slots i = some s ∧ s.request = some r ∧
      s.outcome = none := by
  obtain ⟨s, hSlot, hReq, hOpen⟩ := h
  have hNot : ¬ callDeadline r < w := Nat.not_lt.mpr hLe
  have hClose : closeSlotIfDue s w = { s with wallNow := w } := by
    simp [closeSlotIfDue, hReq, hOpen, hNot]
  cases e with
  | closeDue =>
    exact ⟨{ s with wallNow := w },
      by simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both, hSlot, hClose],
      hReq, hOpen⟩
  | act j gen a =>
    cases a
    case closeDeadline =>
      by_cases hj : j = i
      · subst hj
        by_cases hg : gen = s.tenure
        · subst hg
          exact ⟨{ s with wallNow := w, timerDelivered := true },
            by simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both, hSlot,
              driveProfile, driveSettled, drivePending, closeSlotIfDue, hReq, hOpen, hNot],
            hReq, hOpen⟩
        · exact ⟨{ s with wallNow := w },
            by simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both, hSlot,
              driveProfile, closeSlotIfDue, hReq, hOpen, hNot, hg],
            hReq, hOpen⟩
      · exact ⟨{ s with wallNow := w },
          by cases hmj : m.slots j <;>
            simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both, hSlot,
              hClose, hmj, Ne.symm hj],
          hReq, hOpen⟩
    all_goals simp [ProfileEvent.isTimer] at he
  | _ => simp [ProfileEvent.isTimer] at he

/-- Pending preservation through ANY prefix of timer events at a readable `wall ≤ D`, in any
order and number (`04:RPC-01`): no timer form can expire a call at `wall = D`. -/
theorem timers_at_or_before_deadline_keep_pending (es : List ProfileEvent)
    (hT : ∀ e ∈ es, e.isTimer = true) (m : ProfileSystem) (i : Bool) (r : Request) (w : Nat)
    (hLe : w ≤ callDeadline r)
    (h : ∃ s, m.slots i = some s ∧ s.request = some r ∧ s.outcome = none) :
    ∃ s, (stepInstant m (ClockSample.both w) es).slots i = some s ∧ s.request = some r ∧
      s.outcome = none := by
  induction es generalizing m with
  | nil =>
    simpa [stepInstant] using timer_step_keeps_pending m i r w .closeDue rfl hLe h
  | cons e es ih =>
    cases es with
    | nil =>
      simpa [stepInstant] using timer_step_keeps_pending m i r w e (hT e List.mem_cons_self) hLe h
    | cons e2 es2 =>
      have hStep : stepInstant m (ClockSample.both w) (e :: e2 :: es2) =
          stepInstant (stepProfile m (ClockSample.both w) e) (ClockSample.both w) (e2 :: es2) :=
        rfl
      rw [hStep]
      exact ih (fun e' he' => hT e' (List.mem_cons_of_mem _ he')) _
        (timer_step_keeps_pending m i r w e (hT e List.mem_cons_self) hLe h)

/-- Past the logical wall deadline (`callDeadline r < wall`), `abandon` at `D + 1` cannot win:
the call expires at `D` as `DeadlineExceeded` first. -/
theorem abandon_past_deadline_cannot_override_expiry (s : ProfileSlot) (r : Request)
    (wall : Nat) (pass : Pass)
    (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hPast : callDeadline r < wall) :
    let s' := driveProfile s s.tenure wall (.abandon pass)
    s'.outcome = some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
    s'.logicalClosedAt = some (callDeadline r) ∧
    s'.expiryCause = some .deadlinePassed := by
  simp [driveProfile, driveSettled, driveDelivered, closeSlotIfDue, hOpen, hReq,
    hPast, releaseOwners]

private theorem closeSlotIfDue_idem (s : ProfileSlot) (w : Nat) :
    closeSlotIfDue (closeSlotIfDue s w) w = closeSlotIfDue s w := by
  unfold closeSlotIfDue
  cases s.outcome with
  | some _ => simp
  | none =>
    cases s.request with
    | none => simp
    | some r =>
      by_cases hlt : callDeadline r < w
      · simp [hlt]
      · simp [hlt]

private theorem expireIndex_monoNow (x : ProfileSystem) (i : Bool) :
    (expireIndexOnClockFailure x i).monoNow = x.monoNow := by
  unfold expireIndexOnClockFailure
  cases x.slots i with
  | none => rfl
  | some s => dsimp only; cases s.outcome <;> cases s.request <;> rfl

private theorem expireIndex_wallNow (x : ProfileSystem) (i : Bool) :
    (expireIndexOnClockFailure x i).wallNow = x.wallNow := by
  unfold expireIndexOnClockFailure
  cases x.slots i with
  | none => rfl
  | some s => dsimp only; cases s.outcome <;> cases s.request <;> rfl

private theorem closeAllDue_monoNow (m : ProfileSystem) (clk : ClockSample) :
    (closeAllDue m (clk.normalize m.monoNow)).monoNow =
      match (clk.normalize m.monoNow).mono with
      | some mn => max m.monoNow mn
      | none => m.monoNow := by
  unfold closeAllDue
  cases (clk.normalize m.monoNow).wall with
  | some _ => rfl
  | none => dsimp only; rw [expireIndex_monoNow, expireIndex_monoNow]; rfl

private theorem normalize_after_closeAllDue (m : ProfileSystem) (clk : ClockSample) :
    let m' := closeAllDue m (clk.normalize m.monoNow)
    (match (clk.normalize m'.monoNow).mono with
     | some mn => max m'.monoNow mn
     | none => m'.monoNow) = m'.monoNow := by
  dsimp only
  rw [closeAllDue_monoNow]
  cases hm : clk.mono with
  | none => simp [ClockSample.normalize, hm]
  | some mn =>
    by_cases hle : m.monoNow ≤ mn
    · have hmax : max m.monoNow mn = mn := Nat.max_eq_right hle
      have hnorm : (clk.normalize m.monoNow).mono = some mn := by
        simp [ClockSample.normalize, hm, hle]
      rw [hnorm]
      dsimp only
      rw [hmax]
      have hnorm2 : (clk.normalize mn).mono = some mn := by
        simp [ClockSample.normalize, hm]
      rw [hnorm2]
      simp
    · have hnorm : (clk.normalize m.monoNow).mono = none := by
        simp [ClockSample.normalize, hm, Option.filter, hle]
      rw [hnorm]
      dsimp only
      rw [hnorm]

private theorem expireIndex_other_closed (m : ProfileSystem) (i j : Bool) (hne : i ≠ j)
    (h : ∀ s r, m.slots j = some s → s.outcome = none → s.request ≠ some r) :
    ∀ s r, (expireIndexOnClockFailure m i).slots j = some s → s.outcome = none →
      s.request ≠ some r := by
  intro s r hs ho
  unfold expireIndexOnClockFailure at hs
  cases hi : m.slots i with
  | none => rw [hi] at hs; exact h s r hs ho
  | some si =>
    cases hoi : si.outcome <;> cases hri : si.request <;> simp [hi, hoi, hri, hne.symm] at hs
    all_goals exact h s r hs ho

private theorem expireIndex_noop_of_closed (m : ProfileSystem) (i : Bool)
    (h : ∀ s r, m.slots i = some s → s.outcome = none → s.request ≠ some r) :
    expireIndexOnClockFailure m i = m := by
  unfold expireIndexOnClockFailure
  cases hi : m.slots i with
  | none => rfl
  | some s =>
    dsimp only
    cases ho : s.outcome with
    | some _ => rfl
    | none =>
      cases hr : s.request with
      | none => rfl
      | some r => exact absurd hr (h s r hi ho)

private theorem expireIndex_closes_self (m : ProfileSystem) (i : Bool) :
    ∀ s r, (expireIndexOnClockFailure m i).slots i = some s → s.outcome = none →
      s.request ≠ some r := by
  intro s r hs ho
  unfold expireIndexOnClockFailure at hs
  cases hi : m.slots i with
  | none => simp [hi] at hs
  | some si =>
    cases hoi : si.outcome <;> cases hri : si.request <;>
      simp [hi, hoi, hri, expireSlotOnClockFailure] at hs
    · subst hs; simp [hri]
    · subst hs; simp at ho
    · subst hs; simp [hoi] at ho
    · subst hs; simp [hoi] at ho

/-- Repeated closure under the same clock sample is idempotent on slots, dual clocks,
failure counters, and route ledgers. -/
theorem closeAllDue_idem (m : ProfileSystem) (clk : ClockSample) :
    stepProfile (stepProfile m clk .closeDue) clk .closeDue = stepProfile m clk .closeDue := by
  simp only [stepProfile]
  have hMono := normalize_after_closeAllDue m clk
  let t := closeAllDue m (clk.normalize m.monoNow)
  change closeAllDue t (clk.normalize t.monoNow) = t
  cases hw : clk.wall with
  | some w =>
    have hw1 : (clk.normalize m.monoNow).wall = some w := hw
    have hw2 : (clk.normalize t.monoNow).wall = some w := hw
    have hSlots : (fun i => (t.slots i).map (fun s => closeSlotIfDue s w)) = t.slots := by
      funext i
      dsimp only [t, closeAllDue]
      rw [hw1]
      dsimp only
      cases m.slots i with
      | none => rfl
      | some s => simp [closeSlotIfDue_idem]
    have hWall : t.wallNow = some w := by
      dsimp only [t, closeAllDue]; rw [hw1]
    have hBase : ∀ (x : ProfileSystem) (n : Nat), n = x.monoNow → x.wallNow = some w →
        (fun i => (x.slots i).map (fun s => closeSlotIfDue s w)) = x.slots →
        { x with
          monoNow := n, wallNow := some w,
          slots := fun i => (x.slots i).map (fun s => closeSlotIfDue s w) } = x := by
      intro x n hn hwx hsx
      cases x
      simp only at hn hwx hsx ⊢
      simp [hn, hwx, hsx]
    unfold closeAllDue
    rw [hw2]
    dsimp only
    cases hm : (clk.normalize t.monoNow).mono with
    | none => exact hBase t _ rfl hWall hSlots
    | some mn =>
      have hM : max t.monoNow mn = t.monoNow := by
        change (match (clk.normalize t.monoNow).mono with
          | some mn => max t.monoNow mn | none => t.monoNow) = t.monoNow at hMono
        rw [hm] at hMono; exact hMono
      exact hBase t _ hM hWall hSlots
  | none =>
    have hw1 : (clk.normalize m.monoNow).wall = none := hw
    have hw2 : (clk.normalize t.monoNow).wall = none := hw
    have hWall : t.wallNow = none := by
      dsimp only [t, closeAllDue]
      rw [hw1]
      dsimp only
      rw [expireIndex_wallNow, expireIndex_wallNow]
    have hF : ∀ s r, t.slots false = some s → s.outcome = none → s.request ≠ some r := by
      dsimp only [t, closeAllDue]
      rw [hw1]
      exact expireIndex_other_closed _ true false (by decide) (expireIndex_closes_self _ false)
    have hT : ∀ s r, t.slots true = some s → s.outcome = none → s.request ≠ some r := by
      dsimp only [t, closeAllDue]
      rw [hw1]
      exact expireIndex_closes_self _ true
    have hBase : ∀ (x : ProfileSystem) (n : Nat), n = x.monoNow → x.wallNow = none →
        { x with monoNow := n, wallNow := none } = x := by
      intro x n hn hwx; cases x; simp only at hn hwx ⊢; simp [hn, hwx]
    unfold closeAllDue
    rw [hw2]
    dsimp only
    cases hm : (clk.normalize t.monoNow).mono with
    | none =>
      rw [hBase t _ rfl hWall, expireIndex_noop_of_closed t false hF,
        expireIndex_noop_of_closed t true hT]
    | some mn =>
      have hM : max t.monoNow mn = t.monoNow := by
        change (match (clk.normalize t.monoNow).mono with
          | some mn => max t.monoNow mn | none => t.monoNow) = t.monoNow at hMono
        rw [hm] at hMono; exact hMono
      rw [hBase t _ hM hWall, expireIndex_noop_of_closed t false hF,
        expireIndex_noop_of_closed t true hT]

private theorem stepProfile_closeDue_left (m : ProfileSystem) (clk : ClockSample)
    (e : ProfileEvent) :
    stepProfile (stepProfile m clk .closeDue) clk e = stepProfile m clk e := by
  have hIdem : closeAllDue (closeAllDue m (clk.normalize m.monoNow))
      (clk.normalize (closeAllDue m (clk.normalize m.monoNow)).monoNow) =
      closeAllDue m (clk.normalize m.monoNow) := closeAllDue_idem m clk
  unfold stepProfile
  dsimp only
  rw [hIdem]

private theorem driveSettled_preserves_closed_wall (s : ProfileSlot) (w : Nat) (a : ProfileAction)
    (hClosed : closeSlotIfDue s w = s) :
    closeSlotIfDue (driveSettled s (some w) a) w = driveSettled s (some w) a := by
  have hWall : s.wallNow = w := by
    have := congrArg ProfileSlot.wallNow hClosed
    unfold closeSlotIfDue at this
    cases ho : s.outcome <;> cases hr : s.request <;> simp [ho, hr] at this
    · exact this.symm
    · split at this <;> simp at this <;> exact this.symm
    · exact this.symm
    · exact this.symm
  have hDone : ∀ s' : ProfileSlot, s'.outcome.isSome = true → s'.wallNow = w →
      closeSlotIfDue s' w = s' := by
    intro s' ho' hw'
    cases s' with
    | mk _ wn _ _ _ _ _ _ _ _ out _ _ _ _ _ _ _ _ _ =>
      cases out with
      | none => simp at ho'
      | some _ => simp only at hw'; simp [closeSlotIfDue, hw']
  unfold driveSettled
  cases ho : s.outcome with
  | some endSt =>
    cases endSt with
    | delivered d =>
      cases a with
      | observe =>
        dsimp only [driveDelivered]
        split <;> exact hDone _ (by simp [ho]) (by simp [hWall])
      | dropLease => exact hDone _ (by simp [driveDelivered, ho]) (by simp [driveDelivered, hWall])
      | abandon pass =>
        exact hDone _ (by simp [driveDelivered, releaseOwners, ho])
          (by simp [driveDelivered, releaseOwners, hWall])
      | cleanup pass =>
        exact hDone _ (by simp [driveDelivered, releaseOwners, ho])
          (by simp [driveDelivered, releaseOwners, hWall])
      | closeDeadline =>
        exact hDone _ (by simp [driveDelivered, ho]) (by simp [driveDelivered, hWall])
      | submit _ =>
        exact hDone _ (by simp [driveDelivered, ho]) (by simp [driveDelivered, hWall])
    | abandoned =>
      cases a <;>
        exact hDone _ (by simp [driveAbandoned, releaseOwners, ho])
          (by simp [driveAbandoned, releaseOwners, hWall])
    | lost => exact hClosed
  | none =>
    cases hr : s.request with
    | none => exact hClosed
    | some r =>
      have hNotLt : ¬ callDeadline r < w := by
        intro hlt
        have := congrArg ProfileSlot.outcome hClosed
        simp [closeSlotIfDue, ho, hr, hlt] at this
      cases a with
      | submit code =>
        dsimp only [drivePending]
        split
        · exact hClosed
        · split
          · simp [closeSlotIfDue, ho, hr, hNotLt, hWall]
          · simp [closeSlotIfDue, hWall]
      | closeDeadline => simp [drivePending, closeSlotIfDue, ho, hr, hNotLt, hWall]
      | abandon pass => simp [drivePending, releaseOwners, closeSlotIfDue, hWall]
      | dropLease => simp [drivePending, closeSlotIfDue, ho, hr, hNotLt, hWall]
      | cleanup pass => simp [drivePending, releaseOwners, closeSlotIfDue, ho, hr, hNotLt, hWall]
      | observe => exact hClosed

private theorem driveSettled_preserves_unclocked (s : ProfileSlot) (a : ProfileAction)
    (hClosed : ∀ r, s.outcome = none → s.request ≠ some r) :
    ∀ r, (driveSettled s none a).outcome = none → (driveSettled s none a).request ≠ some r := by
  unfold driveSettled
  cases ho : s.outcome with
  | some endSt =>
    cases endSt with
    | delivered d =>
      cases a <;> simp [driveDelivered, releaseOwners, ho]
      split <;> simp [ho]
    | abandoned => cases a <;> simp [driveAbandoned, releaseOwners, ho]
    | lost => intro r h; simp [ho] at h
  | none =>
    cases hr : s.request with
    | none => intro r _ h; simp [hr] at h
    | some r0 => exact absurd hr (hClosed r0 ho)

private theorem applyTiedResponse_preserves_closed_wall (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (w : Nat) (hClosed : closeSlotIfDue s w = s) :
    closeSlotIfDue (applyTiedResponse s r ev (some w)).1 w =
      (applyTiedResponse s r ev (some w)).1 := by
  have hWall : s.wallNow = w := by
    have := congrArg ProfileSlot.wallNow hClosed
    unfold closeSlotIfDue at this
    cases ho : s.outcome <;> cases hr : s.request <;> simp [ho, hr] at this
    · exact this.symm
    · split at this <;> simp at this <;> exact this.symm
    · exact this.symm
    · exact this.symm
  have hSame : ∀ (s' : ProfileSlot),
      s'.wallNow = w → s'.outcome = s.outcome → s'.request = s.request →
      closeSlotIfDue s' w = s' := by
    intro s' hw' ho' hr'
    have hNotDue : ∀ r0, s.outcome = none → s.request = some r0 → ¬ callDeadline r0 < w := by
      intro r0 h1 h2 hlt
      have := congrArg ProfileSlot.outcome hClosed
      simp [closeSlotIfDue, h1, h2, hlt] at this
    unfold closeSlotIfDue
    cases h1 : s'.outcome with
    | some _ => cases s'; simp_all
    | none =>
      cases h2 : s'.request with
      | none => cases s'; simp_all
      | some r0 =>
        have hnd := hNotDue r0 (ho'.symm.trans h1) (hr'.symm.trans h2)
        cases s'; simp_all
  have hDone : ∀ s' : ProfileSlot, s'.outcome.isSome = true → s'.wallNow = w →
      closeSlotIfDue s' w = s' := by
    intro s' ho' hw'
    cases s' with
    | mk _ wn _ _ _ _ _ _ _ _ out _ _ _ _ _ _ _ _ _ =>
      cases out with
      | none => simp at ho'
      | some _ => simp only at hw'; simp [closeSlotIfDue, hw']
  unfold applyTiedResponse
  cases checkArrivalAdmission s r ev (some w) with
  | some pre => exact hSame _ hWall rfl rfl
  | none =>
    dsimp only
    split
    · split
      · exact hDone _ rfl hWall
      · generalize ev.response.body = ob
        cases ob with
        | none =>
          by_cases ha : r.allowAbsentPayload
          · simp only [ha, ↓reduceIte]; exact hDone _ rfl hWall
          · simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact hSame _ hWall rfl rfl
        | some b =>
          generalize ev.verdict = v
          cases v with
          | preWireRefusal _ => exact hSame _ hWall rfl rfl
          | plainPayloadOk => exact hDone _ rfl hWall
          | verifiedSuccess body =>
            dsimp only
            split
            · exact hDone _ rfl hWall
            · exact hSame _ hWall rfl rfl
          | unprotected _ | verifiedFinal _ | verifiedAdvisory _ | verifiedOrdinaryFailure _ _ _ =>
            exact hSame _ hWall rfl rfl
    · cases checkProtected ev with
      | none => exact hSame _ hWall rfl rfl
      | some cp =>
        cases cp with
        | preWire _ | unprotected _ | advisory _ => exact hSame _ hWall rfl rfl
        | final _ | ordinaryFailure _ _ _ | success _ => exact hDone _ rfl hWall

private theorem beginProfileCall_closed (tenure id w : Nat) (i : Invocation)
    (inc : Option Nat) (peer : Option Uri) (expOnly : Bool) :
    closeSlotIfDue (beginProfileCall tenure id w i inc peer expOnly) w =
      beginProfileCall tenure id w i inc peer expOnly := by
  unfold beginProfileCall
  cases hp : prepare id w i with
  | error code => simp [closeSlotIfDue]
  | ok r =>
    have hPos : 0 < r.ttl := (prepared id w i r hp).1
    have hStart : r.start = w := by
      simp [prepare] at hp
      split at hp <;> simp_all
      subst hp; rfl
    have hNotLt : ¬ callDeadline r < w := by
      unfold callDeadline; omega
    simp [closeSlotIfDue, hNotLt]

private theorem serverAdmit_preserves_clock_slots (m : ProfileSystem) (req : ServerRequest)
    (revOk : Bool) :
    (serverAdmit m req revOk).2.monoNow = m.monoNow ∧
    (serverAdmit m req revOk).2.wallNow = m.wallNow ∧
    (serverAdmit m req revOk).2.slots = m.slots := by
  unfold serverAdmit
  split
  · exact ⟨rfl, rfl, rfl⟩
  · cases m.method with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some uk =>
      dsimp only
      split
      · exact ⟨rfl, rfl, rfl⟩
      · cases (serverCheck m.wallNow req).cause with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some c =>
          dsimp only
          cases (serverCheck m.wallNow req).reply <;> cases revOk <;>
            simp [emitReply, addAnswer]

private theorem serverComplete_preserves_clock_slots (m : ProfileSystem) (res : Finish)
    (revOk : Bool) :
    (serverComplete m res revOk).monoNow = m.monoNow ∧
    (serverComplete m res revOk).wallNow = m.wallNow ∧
    (serverComplete m res revOk).slots = m.slots := by
  unfold serverComplete
  cases m.handler with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some rk =>
    cases res with
    | success _ => exact ⟨rfl, rfl, rfl⟩
    | failure err _ => dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

private theorem deliverIngress_preserves_clock (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) :
    (deliverIngress m i gen ev).monoNow = m.monoNow ∧
    (deliverIngress m i gen ev).wallNow = m.wallNow := by
  unfold deliverIngress
  cases checkTenureTie (m.slots i) gen ev <;> (try exact ⟨rfl, rfl⟩)
  cases m.slots i with
  | none => exact ⟨rfl, rfl⟩
  | some s =>
    dsimp only
    cases (applyTiedResponse s _ ev m.wallNow).2 <;> exact ⟨rfl, rfl⟩

private theorem stepProfile_closeDue_right (m : ProfileSystem) (clk : ClockSample)
    (e : ProfileEvent) :
    stepProfile (stepProfile m clk e) clk .closeDue = stepProfile m clk e := by
  have hMonoT := normalize_after_closeAllDue m clk
  let t := closeAllDue m (clk.normalize m.monoNow)
  have hRes : ∀ (m1 : ProfileSystem),
      m1.monoNow = t.monoNow → m1.wallNow = clk.wall →
      (∀ w, clk.wall = some w → ∀ i s, m1.slots i = some s → closeSlotIfDue s w = s) →
      (clk.wall = none → ∀ i s r, m1.slots i = some s → s.outcome = none → s.request ≠ some r) →
      stepProfile m1 clk .closeDue = m1 := by
    intro m1 hM hW hSW hSN
    simp only [stepProfile]
    have hM' : (match (clk.normalize m1.monoNow).mono with
        | some mn => max m1.monoNow mn | none => m1.monoNow) = m1.monoNow := by
      rw [hM]; exact hMonoT
    cases hw : clk.wall with
    | some w =>
      have hw2 : (clk.normalize m1.monoNow).wall = some w := hw
      have hSlots : (fun i => (m1.slots i).map (fun s => closeSlotIfDue s w)) = m1.slots := by
        funext i
        cases hs : m1.slots i with
        | none => rfl
        | some s => simp [hSW w hw i s hs]
      unfold closeAllDue
      rw [hw2]
      cases m1
      simp only at hM' hW hSlots ⊢
      simp [hW, hw, hSlots]
      exact hM'
    | none =>
      have hw2 : (clk.normalize m1.monoNow).wall = none := hw
      have hBase : ∀ n, n = m1.monoNow → { m1 with monoNow := n, wallNow := none } = m1 := by
        intro n hn; cases m1; simp only at hW hn ⊢; simp [hn, hW, hw]
      unfold closeAllDue
      rw [hw2]
      dsimp only
      cases hm : (clk.normalize m1.monoNow).mono with
      | none =>
        rw [hBase _ rfl,
          expireIndex_noop_of_closed m1 false (hSN hw false),
          expireIndex_noop_of_closed m1 true (hSN hw true)]
      | some mn =>
        simp only [hm] at hM'
        rw [hBase _ hM',
          expireIndex_noop_of_closed m1 false (hSN hw false),
          expireIndex_noop_of_closed m1 true (hSN hw true)]
  have hTW : t.wallNow = clk.wall := by
    dsimp only [t, closeAllDue]
    cases hw : clk.wall with
    | some w => simp [ClockSample.normalize, hw]
    | none =>
      simp only [ClockSample.normalize, hw]
      have hExpW : ∀ (x : ProfileSystem) (i : Bool),
          (expireIndexOnClockFailure x i).wallNow = x.wallNow := by
        intro x i; unfold expireIndexOnClockFailure
        cases x.slots i with
        | none => rfl
        | some s => dsimp only; cases s.outcome <;> cases s.request <;> rfl
      rw [hExpW, hExpW]
  have hTSW : ∀ w, clk.wall = some w → ∀ i s, t.slots i = some s → closeSlotIfDue s w = s := by
    intro w hw i s hs
    dsimp only [t, closeAllDue] at hs
    simp only [ClockSample.normalize, hw] at hs
    cases hm : m.slots i with
    | none => simp [hm] at hs
    | some s0 =>
      simp only [hm, Option.map_some, Option.some.injEq] at hs
      subst hs
      exact closeSlotIfDue_idem s0 w
  have hTSN : clk.wall = none → ∀ i s r, t.slots i = some s → s.outcome = none →
      s.request ≠ some r := by
    intro hw i s r hs ho
    dsimp only [t, closeAllDue] at hs
    simp only [ClockSample.normalize, hw] at hs
    cases i
    · exact expireIndex_other_closed _ true false (by decide)
        (expireIndex_closes_self _ false) s r hs ho
    · exact expireIndex_closes_self _ true s r hs ho
  apply hRes
  · cases e with
    | invoke i args expInc expPeer expOnly =>
      simp only [stepProfile]
      cases t.wallNow with
      | none => rfl
      | some _ => dsimp only; split <;> rfl
    | act i gen a =>
      simp only [stepProfile]
      cases t.slots i <;> rfl
    | closeDue => rfl
    | register u k =>
      simp only [stepProfile]
      split
      · rfl
      · split <;> rfl
    | serverAdmit req revOk => exact (serverAdmit_preserves_clock_slots t req revOk).1
    | serverComplete res revOk => exact (serverComplete_preserves_clock_slots t res revOk).1
    | deliver i gen ev => exact (deliverIngress_preserves_clock t i gen ev).1
  · cases e with
    | invoke i args expInc expPeer expOnly =>
      simp only [stepProfile]
      cases htw : t.wallNow with
      | none => simp [htw, ← hTW]
      | some val => simp only [htw, ← hTW]; split <;> rfl
    | act i gen a =>
      simp only [stepProfile]
      cases t.slots i <;> exact hTW
    | closeDue => exact hTW
    | register u k =>
      simp only [stepProfile]
      split <;> (try split) <;> exact hTW
    | serverAdmit req revOk =>
      exact (serverAdmit_preserves_clock_slots t req revOk).2.1.trans hTW
    | serverComplete res revOk =>
      exact (serverComplete_preserves_clock_slots t res revOk).2.1.trans hTW
    | deliver i gen ev =>
      exact (deliverIngress_preserves_clock t i gen ev).2.trans hTW
  · intro w hw i s hs
    have htw : t.wallNow = some w := hTW.trans hw
    cases e with
    | invoke j args expInc expPeer expOnly =>
      simp only [stepProfile] at hs
      rw [show (closeAllDue m (clk.normalize m.monoNow)).wallNow = some w from htw] at hs
      dsimp only at hs
      split at hs
      · by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          exact beginProfileCall_closed _ _ w args expInc expPeer expOnly
        · simp only [beq_iff_eq, hij, ↓reduceIte] at hs
          exact hTSW w hw i s hs
      · exact hTSW w hw i s hs
    | act j gen a =>
      simp only [stepProfile] at hs
      cases hj : t.slots j with
      | none =>
        rw [show (closeAllDue m (clk.normalize m.monoNow)).slots j = none from hj] at hs
        exact hTSW w hw i s hs
      | some sj =>
        rw [show (closeAllDue m (clk.normalize m.monoNow)).slots j = some sj from hj,
            show (closeAllDue m (clk.normalize m.monoNow)).wallNow = some w from htw] at hs
        dsimp only at hs
        by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          have hsc := hTSW w hw i sj hj
          unfold driveProfile
          split
          · exact hsc
          · rw [hsc]; exact driveSettled_preserves_closed_wall sj w a hsc
        · simp only [beq_iff_eq, hij, ↓reduceIte] at hs
          exact hTSW w hw i s hs
    | closeDue => exact hTSW w hw i s hs
    | register u k =>
      simp only [stepProfile] at hs
      split at hs
      · exact hTSW w hw i s hs
      · split at hs <;> exact hTSW w hw i s hs
    | serverAdmit req revOk =>
      change (serverAdmit t req revOk).2.slots i = some s at hs
      rw [(serverAdmit_preserves_clock_slots t req revOk).2.2] at hs
      exact hTSW w hw i s hs
    | serverComplete res revOk =>
      change (serverComplete t res revOk).slots i = some s at hs
      rw [(serverComplete_preserves_clock_slots t res revOk).2.2] at hs
      exact hTSW w hw i s hs
    | deliver j gen ev =>
      change (deliverIngress t j gen ev).slots i = some s at hs
      unfold deliverIngress at hs
      rw [htw] at hs
      cases ht : checkTenureTie (t.slots j) gen ev with
      | late | preSend | unrelated | peerMismatch =>
        rw [ht] at hs; exact hTSW w hw i s hs
      | tied r =>
        rw [ht] at hs
        cases hj : t.slots j with
        | none => rw [hj] at hs; exact hTSW w hw i s hs
        | some sj =>
          rw [hj] at hs
          dsimp only at hs
          have hs' : (if i == j then some (applyTiedResponse sj r ev (some w)).1
              else t.slots i) = some s := by
            cases h2 : (applyTiedResponse sj r ev (some w)).2 with
            | none => rw [h2] at hs; exact hs
            | some cause => rw [h2] at hs; exact hs
          by_cases hij : i = j
          · subst hij
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs'
            subst hs'
            exact applyTiedResponse_preserves_closed_wall sj r ev w (hTSW w hw i sj hj)
          · simp only [beq_iff_eq, hij, ↓reduceIte] at hs'
            exact hTSW w hw i s hs'
  · intro hw i s r hs ho
    have htw : t.wallNow = none := hTW.trans hw
    cases e with
    | invoke j args expInc expPeer expOnly =>
      simp only [stepProfile] at hs
      rw [show (closeAllDue m (clk.normalize m.monoNow)).wallNow = none from htw] at hs
      exact hTSN hw i s r hs ho
    | act j gen a =>
      simp only [stepProfile] at hs
      cases hj : t.slots j with
      | none =>
        rw [show (closeAllDue m (clk.normalize m.monoNow)).slots j = none from hj] at hs
        exact hTSN hw i s r hs ho
      | some sj =>
        rw [show (closeAllDue m (clk.normalize m.monoNow)).slots j = some sj from hj,
            show (closeAllDue m (clk.normalize m.monoNow)).wallNow = none from htw] at hs
        dsimp only at hs
        by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          unfold driveProfileUnclocked at ho ⊢
          by_cases hg : gen != sj.tenure
          · simp only [hg, ↓reduceIte] at ho ⊢
            exact hTSN hw i sj r hj ho
          · simp only [hg] at ho ⊢
            have hEx : (expireSlotOnClockFailure sj).1 = sj := by
              unfold expireSlotOnClockFailure
              cases hos : sj.outcome with
              | some _ => rfl
              | none =>
                cases hrs : sj.request with
                | none => rfl
                | some r0 => exact absurd hrs (hTSN hw i sj r0 hj hos)
            rw [hEx] at ho ⊢
            exact driveSettled_preserves_unclocked sj a (fun r0 h0 => hTSN hw i sj r0 hj h0) r ho
        · simp only [beq_iff_eq, hij, ↓reduceIte] at hs
          exact hTSN hw i s r hs ho
    | closeDue => exact hTSN hw i s r hs ho
    | register u k =>
      simp only [stepProfile] at hs
      split at hs
      · exact hTSN hw i s r hs ho
      · split at hs <;> exact hTSN hw i s r hs ho
    | serverAdmit req revOk =>
      change (serverAdmit t req revOk).2.slots i = some s at hs
      rw [(serverAdmit_preserves_clock_slots t req revOk).2.2] at hs
      exact hTSN hw i s r hs ho
    | serverComplete res revOk =>
      change (serverComplete t res revOk).slots i = some s at hs
      rw [(serverComplete_preserves_clock_slots t res revOk).2.2] at hs
      exact hTSN hw i s r hs ho
    | deliver j gen ev =>
      change (deliverIngress t j gen ev).slots i = some s at hs
      unfold deliverIngress at hs
      cases ht : checkTenureTie (t.slots j) gen ev with
      | late | preSend | unrelated | peerMismatch =>
        rw [ht] at hs; exact hTSN hw i s r hs ho
      | tied r0 =>
        -- Impossible under wall = none because no open slot has `request = some r0`.
        cases hj : t.slots j with
        | none => simp [checkTenureTie, hj] at ht
        | some sj =>
          simp only [checkTenureTie, hj] at ht
          split at ht
          · cases ht
          · split at ht
            · cases ht
            · cases hrj : sj.request with
              | none => simp [hrj] at ht
              | some r1 =>
                rename_i hNotLate _
                have hOpen : sj.outcome = none := by
                  cases hos : sj.outcome with
                  | none => rfl
                  | some _ => simp [hos] at hNotLate
                exact absurd hrj (hTSN hw j sj r1 hj hOpen)

/-- Splitting or merging equal-time batches never changes the result, including empty prefixes
and empty suffixes. -/
theorem stepInstant_append (m : ProfileSystem) (clk : ClockSample)
    (a b : List ProfileEvent) :
    stepInstant m clk (a ++ b) = stepInstant (stepInstant m clk a) clk b := by
  cases a with
  | nil =>
    cases b with
    | nil =>
      simp only [List.nil_append, stepInstant]
      exact (closeAllDue_idem m clk).symm
    | cons e es =>
      simp only [List.nil_append, stepInstant, List.foldl_cons]
      rw [stepProfile_closeDue_left]
  | cons e es =>
    cases b with
    | nil =>
      simp only [List.append_nil, stepInstant]
      induction es generalizing m e with
      | nil => exact (stepProfile_closeDue_right m clk e).symm
      | cons e2 es2 ih =>
        simp only [List.foldl_cons]
        exact ih (stepProfile m clk e) e2
    | cons e' es' =>
      simp only [List.cons_append, stepInstant, List.foldl_cons, List.foldl_append]

/-- At exact equality `wall = callDeadline r`, an eligible correlated checked success commits
at `D` (timely, `req~ssr-rpc-ttl-end-names-cause~2`), whatever the monotonic reading (a
stepped-back monotonic value is only a failed monotonic read). -/
theorem equal_time_success_at_deadline_wins (m : ProfileSystem) (i : Bool)
    (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence) (body : Bytes)
    (hSlot : m.slots i = some s)
    (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hSent : s.sent = true) (hProt : r.protectedRoute = true)
    (hCorr : correlated r ev.response = true)
    (hNoPeer : s.expectedPeer = none) (hNoInc : s.expectedIncarnation = none)
    (hAdm : checkArrivalAdmission { s with wallNow := callDeadline r } r ev
      (some (callDeadline r)) = none)
    (hOk : checkProtected ev = some (.success (some body))) :
    let m' := stepInstant m (ClockSample.both (callDeadline r)) [.deliver i s.tenure ev]
    (m'.slots i).bind ProfileSlot.outcome =
      some (.delivered ⟨0, some body, none, none, none⟩) ∧
    (m'.slots i).bind ProfileSlot.logicalClosedAt = some (callDeadline r) := by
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
  simp [stepInstant, stepProfile, ClockSample.both, ClockSample.normalize, closeAllDue,
    closeSlotIfDue, hSlot, hOpen, hReq, deliverIngress, checkTenureTie, hSent, hCorr, hNoPeer,
    hNoInc, applyTiedResponse, hAdm', hProt, hOk]

/-! ## Clock samples -/

/-- The checked constructor always yields a well-formed sample. -/
theorem normalize_wellFormed (n : Nat) (clk : ClockSample) :
    (clk.normalize n).wellFormed n = true := by
  cases h : clk.mono with
  | none => simp [ClockSample.normalize, ClockSample.wellFormed, h]
  | some mn =>
    simp [ClockSample.normalize, ClockSample.wellFormed, h]

/-- Normalization never hides a failed wall read: the wall reading is unchanged. -/
theorem normalize_keeps_wall (n : Nat) (clk : ClockSample) :
    (clk.normalize n).wall = clk.wall := rfl

/-- A well-formed sample is unchanged by normalization. -/
theorem normalize_of_wellFormed (n : Nat) (clk : ClockSample)
    (h : clk.wellFormed n = true) : clk.normalize n = clk := by
  cases clk with
  | mk mono wall =>
    cases hm : mono with
    | none => simp [ClockSample.normalize]
    | some mn =>
      simp [ClockSample.wellFormed, hm] at h
      simp [ClockSample.normalize, h]

/-- On a failed required wall read, whatever the monotonic reading (including one that steps
back), a still-pending call expires with cause `clockReadFailed`, its refusal diagnostic is
`timeoutDiagnostic`, and exactly one deadline-clock failure is counted for it. -/
theorem failed_wall_read_expires_pending (m : ProfileSystem) (s : ProfileSlot) (r : Request)
    (raw : ClockSample) (hWall : raw.wall = none)
    (hSlot : m.slots false = some s) (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hOther : m.slots true = none) :
    let m' := stepProfile m raw .closeDue
    (m'.slots false).bind ProfileSlot.outcome =
      some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
    (m'.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    (m'.slots false).bind ProfileSlot.timeoutDiag = some (timeoutDiagnostic s) ∧
    m'.ingress.deadlineClockFailures = m.ingress.deadlineClockFailures + 1 ∧
    m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals := by
  simp [stepProfile, closeAllDue, ClockSample.normalize, hWall, expireIndexOnClockFailure,
    hSlot, hOpen, hReq, hOther, expireSlotOnClockFailure, IngressCounters.totalClientRefusals]

/-- An empty instant observes its clock sample: strictly past `D` a pending call expires with
`deadlinePassed` at `D`, and on a failed required wall-clock read it expires with
`clockReadFailed`, counting one deadline-clock failure and zero frame refusals. -/
theorem empty_instant_closes (m : ProfileSystem) (s : ProfileSlot) (r : Request)
    (hSlot : m.slots false = some s) (hReq : s.request = some r) (hOpen : s.outcome = none) :
    (∀ clk w, clk.wall = some w → callDeadline r < w →
      let m' := stepInstant m clk []
      (m'.slots false).bind ProfileSlot.outcome =
        some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
      (m'.slots false).bind ProfileSlot.logicalClosedAt = some (callDeadline r) ∧
      (m'.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
      (m'.slots false).bind ProfileSlot.timeoutDiag = some (timeoutDiagnostic s)) ∧
    (∀ clk, clk.wall = none → m.slots true = none →
      let m' := stepInstant m clk []
      (m'.slots false).bind ProfileSlot.outcome =
        some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
      (m'.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
      (m'.slots false).bind ProfileSlot.timeoutDiag = some (timeoutDiagnostic s) ∧
      m'.ingress.deadlineClockFailures = m.ingress.deadlineClockFailures + 1 ∧
      m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals) := by
  refine ⟨?_, ?_⟩
  · intro clk w hWall hPast
    simp [stepInstant, stepProfile, closeAllDue, ClockSample.normalize, hWall, hSlot,
      closeSlotIfDue, hReq, hOpen, hPast]
  · intro clk hWall hOther
    simpa [stepInstant] using
      failed_wall_read_expires_pending m s r clk hWall hSlot hReq hOpen hOther

/-- Actions on a committed outcome need no wall value: with the wall clock unreadable, observe
serves the committed result, a lease drop frees the lease, a timer wakeup is delivered, and a
cleanup pass releases exactly what it would release with a readable clock. -/
theorem driveProfileUnclocked_committed_actions (s : ProfileSlot) (d : ProfileDelivery)
    (hDone : s.outcome = some (.delivered d)) (hLease : s.leaseHeld = true) :
    (driveProfileUnclocked s s.tenure .observe).observed = some d ∧
    (driveProfileUnclocked s s.tenure .observe).observedAt = none ∧
    (driveProfileUnclocked s s.tenure .dropLease).leaseHeld = false ∧
    (driveProfileUnclocked s s.tenure .closeDeadline).timerDelivered = true ∧
    ∀ p, driveProfileUnclocked s s.tenure (.cleanup p) = releaseOwners s p := by
  simp [driveProfileUnclocked, driveSettled, driveDelivered, expireSlotOnClockFailure,
    hDone, hLease]

/-! ## Expiry diagnostics -/

/-- An admitted advisory takes precedence over any ordinary refusal, before or after it. -/
theorem timeoutDiagnostic_advisory_precedence (s : ProfileSlot) (k : Nat)
    (h : s.lastAdvisory = some k) :
    timeoutDiagnostic s = .verifiedAdvisory k := by
  simp [timeoutDiagnostic, h]

/-- Both expiry paths name the same refusal diagnostic; only `expiryCause` differs. -/
theorem both_expiry_paths_same_diagnostic (s : ProfileSlot) (r : Request) (wall : Nat)
    (hReq : s.request = some r) (hOpen : s.outcome = none) (hPast : callDeadline r < wall) :
    (closeSlotIfDue s wall).timeoutDiag = some (timeoutDiagnostic s) ∧
    (expireSlotOnClockFailure s).1.timeoutDiag = some (timeoutDiagnostic s) ∧
    (closeSlotIfDue s wall).expiryCause = some .deadlinePassed ∧
    (expireSlotOnClockFailure s).1.expiryCause = some .clockReadFailed := by
  simp [closeSlotIfDue, expireSlotOnClockFailure, hReq, hOpen, hPast]

/-! ## Owner release -/

/-- While a call is pending, no cleanup pass, whatever readiness it claims, frees any owner. -/
theorem releaseOwners_pending_keeps_all (s : ProfileSlot) (p : Pass)
    (hOpen : s.outcome = none) :
    (releaseOwners s p).owned = s.owned ∧ (releaseOwners s p).released = s.released := by
  have hIn : ∀ o, ownerInUse s o = true := by
    intro o; cases o <;> simp [ownerInUse, hOpen]
  have hReady : (gatedPass s p).ready = [] := by simp [gatedPass, hIn]
  simp [releaseOwners, clean, Pass.canFree, hReady]

/-- While `leaseHeld = true`, `slotAvailable = false` and reuse is blocked. -/
theorem live_lease_blocks_reuse (s : ProfileSlot) (hLease : s.leaseHeld = true) :
    slotAvailable s = false := by
  simp [slotAvailable, hLease]

/-- Once a terminal outcome is decided, all owners are released, AND the lease has been
explicitly dropped, the slot is available for reuse. -/
theorem dropped_lease_allows_reuse (s : ProfileSlot)
    (hDone : s.outcome.isSome = true) (hEmpty : s.owned = [])
    (hDropped : s.leaseHeld = false) :
    slotAvailable s = true := by
  simp [slotAvailable, hDone, hEmpty, hDropped]

/-! ## Ties and response age -/

/-- A failed peer identity or incarnation tie refuses OUTSIDE the call slot, leaves ALL slots
unchanged (including `lastOrdinary` and `timeoutDiag`), and increments `peerTieMismatch` by
exactly 1. -/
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
    hReq, hCorr, hMismatch, recordClient, IngressCounters.recordClientRefusal,
    IngressCounters.totalClientRefusals]
  exact ⟨trivial, trivial, by omega⟩

/-- On a non-explicit-only E2E route with empty raw source authority, declared-sender
membership runs BEFORE any response-age read and returns `.membership` even when the wall clock
is unreadable. -/
theorem membership_short_circuits_wall_clock (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat)
    (hProt : r.protectedRoute = true) (hNotExp : s.explicitOnlyRoute = false)
    (hEmpty : ev.rawSource.host = "") (hNotMem : ev.peerMember = false) :
    checkArrivalAdmission s r ev wallNow = some .membership := by
  simp [checkArrivalAdmission, membershipApplies, hProt, hNotExp, hEmpty, hNotMem]

/-- A zero-TTL response skips the response-age read and NEVER fails with `wireExpired` or
`wallClockInvalid` (even when the wall clock is unreadable). -/
theorem zero_ttl_never_expires_or_reads_clock (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat)
    (hMemOk : membershipApplies s r ev = false ∨ ev.peerMember = true)
    (hZero : ev.response.ttl = 0) :
    checkArrivalAdmission s r ev wallNow = none := by
  rcases hMemOk with h | h <;> simp [checkArrivalAdmission, h, hZero]

/-- A positive-TTL response aged past `responseCreatedAt + ev.response.ttl` under its age read
is rejected as `.wireExpired` independently of call deadline. -/
theorem dc1e_rejects_aged_response_before_deadline (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (w : Nat)
    (hOpen : s.outcome = none) (hAge : ev.ageRead = .sameAsDeadline)
    (hMemOk : membershipApplies s r ev = false ∨ ev.peerMember = true)
    (hPos : ev.response.ttl ≠ 0)
    (hAged : ev.responseCreatedAt + ev.response.ttl < w) :
    let res := applyTiedResponse s r ev (some w)
    res.1.outcome = none ∧ res.1.lastOrdinary = some (.preWire .wireExpired) ∧
    res.2 = some .wireExpired := by
  have hCheck : checkArrivalAdmission s r ev (some w) = some .wireExpired := by
    rcases hMemOk with h | h <;>
      simp [checkArrivalAdmission, ArrivalEvidence.ageWall, hAge, h, hPos, hAged]
  simp [applyTiedResponse, hCheck, hOpen, PreWireRefusal.toCause]

/-- Wire-to-execution bridge: `UPProtocol.Wires.Rpc.timeVerdict` agrees with
`checkArrivalAdmission` (age read = deadline sample) on zero TTL (both accept within the call
deadline), positive-TTL age refusal, and unreadable wall clock. -/
theorem serialized_wire_agrees_with_profile_age (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat) (deadline : Nat)
    (hAge : ev.ageRead = .sameAsDeadline)
    (hMemOk : membershipApplies s r ev = false ∨ ev.peerMember = true)
    (hWithinCall : ∀ w, wallNow = some w → w ≤ deadline) :
    let k : UPProtocol.Wires.Rpc.Clocks :=
      { wall := wallNow, created := some ev.responseCreatedAt,
        ttl := some ev.response.ttl, operation := true }
    (ev.response.ttl = 0 → checkArrivalAdmission s r ev wallNow = none ∧
      ∀ w, wallNow = some w → UPProtocol.Wires.Rpc.timeVerdict deadline k = .onTime) ∧
    (ev.response.ttl ≠ 0 → wallNow = none →
      checkArrivalAdmission s r ev wallNow = some .wallClockInvalid ∧
      UPProtocol.Wires.Rpc.timeVerdict deadline k = .clockFailed) ∧
    (∀ w, wallNow = some w → ev.response.ttl ≠ 0 →
      ev.responseCreatedAt + ev.response.ttl < w →
      checkArrivalAdmission s r ev wallNow = some .wireExpired ∧
      UPProtocol.Wires.Rpc.timeVerdict deadline k = .responseAged) := by
  refine ⟨fun hZero => ⟨zero_ttl_never_expires_or_reads_clock s r ev wallNow hMemOk hZero, ?_⟩,
    ?_, ?_⟩
  · intro w hw
    have hLe : w ≤ deadline := hWithinCall w hw
    simp [UPProtocol.Wires.Rpc.timeVerdict, isWithinDeadline, hw, hLe, hZero]
  · intro hPos hNone
    constructor
    · rcases hMemOk with h | h <;>
        simp [checkArrivalAdmission, ArrivalEvidence.ageWall, hAge, h, hPos, hNone]
    · simp [UPProtocol.Wires.Rpc.timeVerdict, hNone]
  · intro w hw hPos hAged
    have hLe : w ≤ deadline := hWithinCall w hw
    have hPosLt : 0 < ev.response.ttl := Nat.pos_of_ne_zero hPos
    constructor
    · rcases hMemOk with h | h <;>
        simp [checkArrivalAdmission, ArrivalEvidence.ageWall, hAge, h, hw, hPos, hAged]
    · simp [UPProtocol.Wires.Rpc.timeVerdict, isWithinDeadline, hw, hLe, hPosLt, hAged]

/-! ## Ledgers -/

/-- Recording a client refusal increments exactly the chosen bucket; every other bucket is
unchanged. -/
theorem recordClientRefusal_exact (ic : IngressCounters) (c c' : ClientRefusalCause) :
    ClientRefusalCause.count (ic.recordClientRefusal c) c' =
      ClientRefusalCause.count ic c' + if c' = c then 1 else 0 := by
  cases c <;> cases c' <;>
    simp [IngressCounters.recordClientRefusal, ClientRefusalCause.count]

private theorem recordClientRefusal_total (ic : IngressCounters) (c : ClientRefusalCause) :
    (ic.recordClientRefusal c).totalClientRefusals = ic.totalClientRefusals + 1 := by
  cases c <;> simp [IngressCounters.recordClientRefusal, IngressCounters.totalClientRefusals] <;>
    omega

/-- Acceptance (zero refusal increments) happens only when the tied call commits an outcome or
records a verified advisory. -/
theorem applyTiedResponse_accept (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (w : Option Nat) (h : (applyTiedResponse s r ev w).2 = none) :
    (applyTiedResponse s r ev w).1.outcome.isSome = true ∨
    (applyTiedResponse s r ev w).1.lastAdvisory.isSome = true := by
  unfold applyTiedResponse at h ⊢
  dsimp only at h ⊢
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all

/-- A refused tied response never changes the call outcome. -/
theorem applyTiedResponse_refuse (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (w : Option Nat) (c : ClientRefusalCause) (h : (applyTiedResponse s r ev w).2 = some c) :
    (applyTiedResponse s r ev w).1.outcome = s.outcome := by
  unfold applyTiedResponse at h ⊢
  dsimp only at h ⊢
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all

/-- Exact flat-ledger effect of an arrival: unchanged on acceptance, otherwise exactly one
increment under the deciding cause `arrivalCause` (all other buckets stable by
`recordClientRefusal_exact`). -/
theorem deliverIngress_ledger_exact (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) :
    (deliverIngress m i gen ev).ingress =
      match arrivalCause m i gen ev with
      | none => m.ingress
      | some c => m.ingress.recordClientRefusal c := by
  unfold deliverIngress arrivalCause
  cases checkTenureTie (m.slots i) gen ev with
  | late | preSend | unrelated | peerMismatch => rfl
  | tied r =>
    cases m.slots i with
    | none => rfl
    | some s =>
      cases h : (applyTiedResponse s r ev m.wallNow).2 <;> simp [h, recordClient]

/-- Exact route-keyed effect of an arrival: exactly one `(route, cause)` cell is incremented on
refusal, none on acceptance. -/
theorem deliverIngress_route_ledger_exact (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) :
    (deliverIngress m i gen ev).routeFaults =
      match arrivalCause m i gen ev with
      | none => m.routeFaults
      | some c => bumpFault m.routeFaults ev.response.source (.client c) := by
  unfold deliverIngress arrivalCause
  cases checkTenureTie (m.slots i) gen ev with
  | late | preSend | unrelated | peerMismatch => rfl
  | tied r =>
    cases m.slots i with
    | none => rfl
    | some s =>
      cases h : (applyTiedResponse s r ev m.wallNow).2 <;> simp [h, recordClient]

/-- Aggregate corollary: every arrival changes `totalClientRefusals` by 0 (acceptance) or 1. -/
theorem deliverIngress_refusal_conservation (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) :
    let m' := deliverIngress m i gen ev
    m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals ∨
    m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals + 1 := by
  simp only [deliverIngress_ledger_exact]
  cases arrivalCause m i gen ev with
  | none => left; rfl
  | some c => right; exact recordClientRefusal_total _ _

/-- A late response for a completed or old-tenure slot increments `lateResponses` by exactly 1
and leaves ALL slots unchanged (`req~ssr-peer-rpc-late-counted~1`). -/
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
  simp [deliverIngress, hTie, recordClient, IngressCounters.recordClientRefusal]

/-! ## Saturating fault observation -/

/-- The observable fault counter never exceeds `2^32 − 1`. -/
theorem saturate_le_ceiling (n : Nat) : saturate n ≤ faultCeiling := Nat.min_le_right _ _

/-- A saturated counter stays saturated under further increments. -/
theorem saturate_stays_saturated (n : Nat) (h : saturate n = faultCeiling) :
    saturate (n + 1) = faultCeiling := by
  unfold saturate at *; omega

/-- No increment is lost below saturation. -/
theorem saturate_no_lost_increment (n : Nat) (h : saturate n < faultCeiling) :
    saturate (n + 1) = saturate n + 1 := by
  unfold saturate at *; omega

/-- Bumping a cell increments exactly that `(route, cause)` cell. -/
theorem bumpFault_exact (f : Uri → FaultCause → Nat) (u u' : Uri) (c c' : FaultCause) :
    bumpFault f u c u' c' = f u' c' + if u' = u ∧ c' = c then 1 else 0 := by
  unfold bumpFault; split <;> simp

/-! ## Server -/

/-- The server response table (`rpc-server-refusals-and-sets.adoc`), stated on `serverCheck`:
expired and clock-unreadable requests get no answer on any route; E2E pre-wire refusals (zero
TTL, no E2E header, protected-native preflight), corrupt and identity-mismatch requests get no
answer; non-E2E zero TTL and payload admission, non-corrupt undeclared data ID and decode
failures answer `InvalidArgument`; other wire refusals answer with their class unchanged.
Freshness is scoped only to the fresh refusal arms so the expiry arm is nonvacuously
instantiable at `w > req.createdAt + req.ttl`. -/
theorem serverCheck_table (w : Nat) (req : ServerRequest) (hPos : req.ttl ≠ 0) :
    (serverCheck none req).reply = .silent ∧
    (w > req.createdAt + req.ttl →
      serverCheck (some w) req = ⟨.expired, some .expired, .silent⟩) ∧
    ((serverCheck (some 0) { req with ttl := 0 }).reply =
      if req.protectedRoute then .silent else .invalidArgument) ∧
    (¬ w > req.createdAt + req.ttl → req.protectedRoute = true →
      (req.payload.isNone || !req.payloadNamesE2e) = true →
      serverCheck (some w) req = ⟨.unprotected, some .unprotected, .silent⟩) ∧
    (¬ w > req.createdAt + req.ttl → req.protectedRoute = true → req.payload.isSome = true →
      req.payloadNamesE2e = true → req.preflightOk = false →
      serverCheck (some w) req = ⟨.preflightFailed, some .preflight, .silent⟩) ∧
    (¬ w > req.createdAt + req.ttl → req.protectedRoute = false → req.preflightOk = false →
      serverCheck (some w) req = ⟨.preflightFailed, some .preflight, .invalidArgument⟩) ∧
    (¬ w > req.createdAt + req.ttl → ∀ v, req.protectedRoute = true → req.payload.isSome = true →
      req.payloadNamesE2e = true → req.preflightOk = true → req.wireVerdict = v →
      (v = .corrupt → (serverCheck (some w) req).reply = .silent) ∧
      (v = .identityMismatch → (serverCheck (some w) req).reply = .silent) ∧
      (v = .undeclaredDataId → (serverCheck (some w) req).reply = .invalidArgument) ∧
      (∀ cls k, v = .refused cls k →
        serverCheck (some w) req =
          ⟨.wireRefused (.refused cls k), some (.wireKind k), .wireRefusal cls k⟩)) := by
  have hPos' : (req.ttl == 0) = false := by simpa using hPos
  refine ⟨by simp [serverCheck, hPos'], fun hExp => by simp [serverCheck, hPos', hExp], ?_,
    ?_, ?_, ?_, ?_⟩
  · cases req.protectedRoute <;> simp [serverCheck]
  · intro hFresh hP hU; simp [serverCheck, hPos', hFresh, hP, hU]
  · intro hFresh hP hS hE hF
    have hU : (req.payload.isNone || !req.payloadNamesE2e) = false := by
      cases hp : req.payload <;> simp_all
    simp [serverCheck, hPos', hFresh, hP, hU, hF]
  · intro hFresh hP hF; simp [serverCheck, hPos', hFresh, hP, hF]
  · intro hFresh v hP hS hE hF hV
    have hU : (req.payload.isNone || !req.payloadNamesE2e) = false := by
      cases hp : req.payload <;> simp_all
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hv; simp [serverCheck, hPos', hFresh, hP, hU, hF, hV, hv]
    · intro hv; simp [serverCheck, hPos', hFresh, hP, hU, hF, hV, hv]
    · intro hv; simp [serverCheck, hPos', hFresh, hP, hU, hF, hV, hv]
    · intro cls k hv; simp [serverCheck, hPos', hFresh, hP, hU, hF, hV, hv]

/-- Recording a server refusal adds exactly one to the server total. -/
theorem recordServerRefusal_total (ic : IngressCounters) (c : ServerRefusalCause) :
    (ic.recordServerRefusal c).totalServerRefusals = ic.totalServerRefusals + 1 := by
  cases c <;> simp [IngressCounters.recordServerRefusal, IngressCounters.totalServerRefusals] <;>
    omega

/-- Emitting a reply never dispatches, never touches the route ledger, and never adds a request
count (an unsent answer is counted only in `serverUnsentAnswers`). -/
theorem emitReply_preserves (m : ProfileSystem) (id : Nat) (rep : ServerReply) (cs : Bool) :
    (emitReply m id rep cs).handler = m.handler ∧
    (emitReply m id rep cs).dispatched = m.dispatched ∧
    (emitReply m id rep cs).routeFaults = m.routeFaults ∧
    (emitReply m id rep cs).ingress.totalServerRefusals = m.ingress.totalServerRefusals := by
  cases rep <;> cases cs <;>
    simp [emitReply, addAnswer, IngressCounters.totalServerRefusals]

/-- A refused request is counted exactly once under its cause (flat and route-keyed), is never
dispatched, and a silent refusal records NO answer
(`req~ssr-peer-rpc-expired-not-answered~1`, `req~ssr-peer-rpc-pre-e2e-not-answered~1`). -/
theorem serverAdmit_refusal_exact (m : ProfileSystem) (req : ServerRequest)
    (u : Uri) (k : ResultType) (revOk : Bool) (c : ServerRefusalCause)
    (hFree : m.handler = none) (hMeth : m.method = some (u, k)) (hMatch : req.method = u)
    (hFresh : m.dispatched.contains req.id = false)
    (hCause : (serverCheck m.wallNow req).cause = some c) :
    let res := serverAdmit m req revOk
    res.1 = (serverCheck m.wallNow req).verdict ∧
    res.2.handler = none ∧ res.2.dispatched = m.dispatched ∧
    res.2.ingress.totalServerRefusals = m.ingress.totalServerRefusals + 1 ∧
    res.2.routeFaults = bumpFault m.routeFaults req.method (.server c) ∧
    ((serverCheck m.wallNow req).reply = .silent → res.2.serverAnswers = m.serverAnswers) := by
  have hNotMem : req.id ∉ m.dispatched := by simpa using hFresh
  have hEq : serverAdmit m req revOk =
      ((serverCheck m.wallNow req).verdict,
        emitReply { m with
          refusals := m.refusals ++ [(serverCheck m.wallNow req).verdict.localCode]
          ingress := m.ingress.recordServerRefusal c
          routeFaults := bumpFault m.routeFaults req.method (.server c) }
          req.id (serverCheck m.wallNow req).reply revOk) := by
    simp [serverAdmit, hFree, hMeth, hMatch, hNotMem, hCause]
  dsimp only
  rw [hEq]
  obtain ⟨h1, h2, h3, h4⟩ := emitReply_preserves
    { m with
      refusals := m.refusals ++ [(serverCheck m.wallNow req).verdict.localCode]
      ingress := m.ingress.recordServerRefusal c
      routeFaults := bumpFault m.routeFaults req.method (.server c) }
    req.id (serverCheck m.wallNow req).reply revOk
  refine ⟨rfl, by rw [h1]; exact hFree, h2, ?_, h3, fun hS => by simp [hS, emitReply]⟩
  rw [h4]
  exact recordServerRefusal_total _ _

/-- Server admission refuses an expired request (`w > req.createdAt + req.ttl`) at check 1,
never dispatches it, increments `serverExpired`, and records NO answer. -/
theorem server_admit_rejects_expired_request (m : ProfileSystem) (req : ServerRequest)
    (u : Uri) (k : ResultType) (w : Nat) (revOk : Bool)
    (hFree : m.handler = none) (hMeth : m.method = some (u, k))
    (hWall : m.wallNow = some w) (hMatch : req.method = u)
    (hFresh : m.dispatched.contains req.id = false)
    (hPos : req.ttl ≠ 0) (hExp : req.createdAt + req.ttl < w) :
    let res := serverAdmit m req revOk
    res.1 = .expired ∧ res.2.handler = none ∧ res.2.dispatched = m.dispatched ∧
    res.2.serverAnswers = m.serverAnswers ∧
    res.2.ingress.serverExpired = m.ingress.serverExpired + 1 ∧
    res.2.ingress.totalServerRefusals = m.ingress.totalServerRefusals + 1 := by
  have hNotMem : req.id ∉ m.dispatched := by simpa using hFresh
  simp [serverAdmit, serverCheck, hFree, hMeth, hWall, hMatch, hNotMem, hPos, hExp, emitReply,
    IngressCounters.recordServerRefusal, IngressCounters.totalServerRefusals]
  omega

/-! ## Concrete traces -/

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
private def pAborted : Response := { pAns with code := some (RawCode.ofUCode .aborted) }
private def pAdv (k : Nat) : ArrivalEvidence :=
  { response := pAborted, responseCreatedAt := 101, verdict := .verifiedAdvisory k }
private def pOk : ArrivalEvidence := pEv (.verifiedSuccess (some [1]))
private def pAll : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots false).bind ProfileSlot.outcome
private def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)
private def pExpired : Option ProfileEnd :=
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))

/-- Strict deadline at `D = 110` (`04:RPC-01`, `05:E05-05`): with both timer forms
(`closeDue` event and `closeDeadline` action) in every order, an empty, refused or advisory call
stays pending at `D`; cancellation at `D` wins; an admissible completion at `D` wins in every
order and in split or merged batches. The call expires at `D + 1`. -/
theorem deadline_equality_all_orders :
    let s1 := pBase pProtInv
    let c := ClockSample.both 110
    let timer : ProfileEvent := .act false 0 .closeDeadline
    let ok : ProfileEvent := .deliver false 0 pOk
    let empty := stepInstant s1 c []
    let timersOnly := stepInstant s1 c [.closeDue, timer]
    let refused := stepInstant s1 c [timer, .deliver false 0 (pEv (.unprotected 0)), .closeDue]
    let advisory := stepInstant s1 c [.closeDue, .deliver false 0 (pAdv 3), timer]
    let cancel := stepInstant s1 c [.closeDue, timer, .act false 0 (.abandon {})]
    let o1 := stepInstant s1 c [.closeDue, timer, ok]
    let o2 := stepInstant s1 c [timer, .closeDue, ok]
    let o3 := stepInstant s1 c [ok, .closeDue, timer]
    let o4 := stepInstant (stepInstant s1 c [timer]) c [.closeDue, ok]
    let after := stepInstant empty (ClockSample.both 111) []
    pOutcome empty = none ∧ pOutcome timersOnly = none ∧
    pOutcome refused = none ∧ pOutcome advisory = none ∧
    (advisory.slots false).bind ProfileSlot.lastAdvisory = some 3 ∧
    pOutcome cancel = some .abandoned ∧
    pOutcome o1 = pDelivOk ∧ pOutcome o2 = pDelivOk ∧ pOutcome o3 = pDelivOk ∧
    pOutcome o4 = pDelivOk ∧
    (o1.slots false).bind ProfileSlot.logicalClosedAt = some 110 ∧
    pOutcome after = pExpired ∧
    (after.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (after.slots false).bind ProfileSlot.timeoutDiag = some .deadline := by decide

/-- Clock domains (`04:RPC-06`, `04:RPC-07`, `05:E05-06`, `05:E05-19`), all on full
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
    let recovered := stepProfile rollFail (ClockSample.both 106) (.deliver false 0 pOk)
    let failedRead := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let wallAdjust := stepProfile (stepProfile s1 (ClockSample.both 105)
      (.deliver false 0 (pEv (.unprotected 14)))) ⟨some 106, some 102⟩ (.deliver false 0 pOk)
    let monoBack := stepProfile s1 ⟨some 99, some 103⟩ (.deliver false 0 pOk)
    let dueClosed := stepProfile s1 (ClockSample.both 111) (.act false 0 (.abandon {}))
    pOutcome rollFail = pExpired ∧
    (rollFail.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    rollFail.ingress.deadlineClockFailures = 1 ∧
    rollFail.ingress.totalClientRefusals = 0 ∧
    rollFail.routeFaults pMeth .deadlineClockFailure = 1 ∧
    pOutcome recovered = pExpired ∧ recovered.ingress.lateResponses = 1 ∧
    pOutcome failedRead = pExpired ∧ failedRead.ingress.deadlineClockFailures = 1 ∧
    failedRead.ingress.wireExpired = 0 ∧ failedRead.ingress.wallClockInvalid = 0 ∧
    pOutcome wallAdjust = pDelivOk ∧
    pOutcome monoBack = pDelivOk ∧ monoBack.monoNow = 100 ∧
    pOutcome dueClosed = pExpired := by decide

/-- A failed clock still serves the caller (`04:RPC-06`): after a clock-failure expiry, observe
with a still-unreadable wall serves the committed result (no observation time); cleanup and
lease drop with unreadable wall make the slot reusable. After a good-sample success, observation
and cleanup, a lease drop with a failed sample frees the lease. A concurrent failed deadline read
is ordered before an arrival in the same step: the call expires and the arrival counts as late,
with no frame refusal (`05:E05-19`). -/
theorem clock_failure_still_serves_caller :
    let s1 := pBase pProtInv
    let failed := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let obs := stepProfile failed (ClockSample.wallFailed 106) (.act false 0 .observe)
    let cleaned := stepProfile obs (ClockSample.wallFailed 107) (.act false 0 (.cleanup pAll))
    let dropped := stepProfile cleaned (ClockSample.wallFailed 108) (.act false 0 .dropLease)
    let good := runProfile [(ClockSample.both 100, .invoke false pProtInv),
      (ClockSample.both 100, .act false 0 (.submit .ok)),
      (ClockSample.both 102, .deliver false 0 pOk),
      (ClockSample.both 103, .act false 0 .observe),
      (ClockSample.both 104, .act false 0 (.cleanup pAll))]
    let goodDrop := stepProfile good (ClockSample.wallFailed 105) (.act false 0 .dropLease)
    let concurrent := stepProfile s1 (ClockSample.wallFailed 105) (.deliver false 0 pOk)
    (obs.slots false).bind ProfileSlot.observed =
      some (ProfileDelivery.ofUCode .deadlineExceeded) ∧
    (obs.slots false).bind ProfileSlot.observedAt = none ∧
    (cleaned.slots false).map ProfileSlot.owned = some [] ∧
    (dropped.slots false).map slotAvailable = some true ∧
    (goodDrop.slots false).map ProfileSlot.leaseHeld = some false ∧
    (goodDrop.slots false).map slotAvailable = some true ∧
    pOutcome concurrent = pExpired ∧ concurrent.ingress.lateResponses = 1 ∧
    concurrent.ingress.wallClockInvalid = 0 ∧ concurrent.ingress.wireExpired = 0 := by decide

/-- Expiry diagnostic precedence (`04:RPC-05`): an advisory followed by an ordinary refusal and
then a failed clock read names the advisory, with cause `clockReadFailed`; the same history
expiring strictly after `D` names the same advisory. With only an ordinary refusal, a failed read
names that refusal; with no history, expiry alone. -/
theorem expiry_diagnostic_precedence_trace :
    let s1 := pBase pProtInv
    let hist := stepProfile (stepProfile s1 (ClockSample.both 102) (.deliver false 0 (pAdv 5)))
      (ClockSample.both 103) (.deliver false 0 (pEv (.unprotected 16)))
    let viaClock := stepProfile hist (ClockSample.wallFailed 104) .closeDue
    let viaDeadline := stepProfile hist (ClockSample.both 111) .closeDue
    let ordOnly := stepProfile (stepProfile s1 (ClockSample.both 102)
      (.deliver false 0 (pEv (.unprotected 16)))) (ClockSample.wallFailed 104) .closeDue
    let bare := stepProfile s1 (ClockSample.wallFailed 104) .closeDue
    (viaClock.slots false).bind ProfileSlot.timeoutDiag = some (.verifiedAdvisory 5) ∧
    (viaClock.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    (viaDeadline.slots false).bind ProfileSlot.timeoutDiag = some (.verifiedAdvisory 5) ∧
    (viaDeadline.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (ordOnly.slots false).bind ProfileSlot.timeoutDiag =
      some (.ordinaryRefusal (.unprotected 16)) ∧
    (bare.slots false).bind ProfileSlot.timeoutDiag = some .deadline := by decide

/-- Owner release follows use state (`04:RPC-09`): a cleanup naming all owners ready on a
pending call frees nothing, and a later result still completes it. After delivery and before
observation with a live lease, only request storage is freed; result and callback storage stay
charged until observation. The slot is reusable only after the lease drops. -/
theorem owner_release_follows_use_state :
    let s1 := pBase pProtInv
    let early := stepProfile s1 (ClockSample.both 101) (.act false 0 (.cleanup pAll))
    let done := stepProfile early (ClockSample.both 102) (.deliver false 0 pOk)
    let partly := stepProfile done (ClockSample.both 103) (.act false 0 (.cleanup pAll))
    let lateArr := stepProfile partly (ClockSample.both 104) (.deliver false 0 pOk)
    let observed := stepProfile lateArr (ClockSample.both 105) (.act false 0 .observe)
    let full := stepProfile observed (ClockSample.both 106) (.act false 0 (.cleanup pAll))
    let reuse := stepProfile full (ClockSample.both 107) (.act false 0 .dropLease)
    (early.slots false).map ProfileSlot.owned = some [.request, .result, .callback] ∧
    pOutcome done = pDelivOk ∧
    (partly.slots false).map ProfileSlot.owned = some [.result, .callback] ∧
    lateArr.ingress.lateResponses = 1 ∧
    (lateArr.slots false).map ProfileSlot.owned = some [.result, .callback] ∧
    (full.slots false).map ProfileSlot.owned = some [] ∧
    (full.slots false).map slotAvailable = some false ∧
    (reuse.slots false).map slotAvailable = some true := by decide

/-- Wrong incarnation and membership ordering:
1. A wrong peer incarnation leaves `lastOrdinary = none` and, after expiry, `timeoutDiag =
   some .deadline`; it counts `peerTieMismatch = 1` outside the slot.
2. On an E2E route with empty raw source authority, failed `peerMember` returns `.membership`
   even when the wall clock is unreadable and counts `undeclaredSource = 1`. -/
theorem defeats_wrong_inc_and_order :
    let tied := pBase pProtInv (some 7)
    let wrongEv := { pOk with peerIncarnation := some 8 }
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

/-- Single header TTL:
1. A zero-TTL response passes admission with a readable or unreadable wall clock and completes.
2. A positive-TTL response (TTL 10, creation 90) at 102 is refused as `.wireExpired`. -/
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
    pOutcome zeroDelivered = pDelivOk ∧
    pOutcome agedDelivered = none ∧
    (agedDelivered.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .wireExpired) ∧
    agedDelivered.ingress.wireExpired = 1 := by decide

/-- Separate response-age read (`04:RPC-08`): with a successful deadline read, a membership
failure is refused without any age read; a member response whose own age read fails is refused
as `wallClockInvalid` while the tied call stays open (so a tied open slot with an unreadable frame
clock is reachable), and a later timely success still completes the call. -/
theorem separate_age_read_reachable :
    let localProt := pBase { pProtInv with method := pBare }
    let memFail : ArrivalEvidence :=
      { response := { pAns with source := pBare }, responseCreatedAt := 101, rawSource := pBare,
        peerMember := false, verdict := .verifiedSuccess (some [1]), ageRead := .separate none }
    let afterMem := stepProfile localProt (ClockSample.both 102) (.deliver false 0 memFail)
    let s1 := pBase pProtInv
    let ageFail := { pOk with ageRead := .separate none }
    let afterAge := stepProfile s1 (ClockSample.both 102) (.deliver false 0 ageFail)
    let later := stepProfile afterAge (ClockSample.both 103) (.deliver false 0 pOk)
    afterMem.ingress.undeclaredSource = 1 ∧ afterMem.ingress.wallClockInvalid = 0 ∧
    pOutcome afterAge = none ∧ afterAge.ingress.wallClockInvalid = 1 ∧
    afterAge.ingress.deadlineClockFailures = 0 ∧
    (afterAge.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .wallClockInvalid) ∧
    pOutcome later = pDelivOk := by decide

/-- Plain and protected wire refusals:
1. Plain-route OK reply with present bytes and `preWireRefusal.wireCorrupt` is refused.
2. Plain-route OK reply with absent payload respects `allowAbsentPayload`.
3. Protected `verifiedFinal 1` paired with outer `Ok` is rejected as `wireCorrupt`. -/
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
    pOutcome plainCorrupt = none ∧ plainCorrupt.ingress.wireCorrupt = 1 ∧
    pOutcome plainMissing = none ∧ plainMissing.ingress.missingPayload = 1 ∧
    pOutcome protMismatch = none ∧ protMismatch.ingress.wireCorrupt = 1 ∧
    pOutcome protPrewire = none ∧ protPrewire.ingress.wireCorrupt = 1 := by decide

/-- Profile 1 closed ranges on full executions (`04:RPC-04`, `05:E05-07`): on a protected route
a final refusal claiming kind 8, an advisory claiming kind 0, and an ordinary failure claiming
status 17 or −1 are refused as `wireCorrupt` with the call kept open; a final kind 7 is admitted
as `Aborted` with kind 7. On a plain route the unknown status 17 survives verbatim. -/
theorem protected_out_of_range_rejected :
    let s1 := pBase pProtInv
    let final8 := stepProfile s1 (ClockSample.both 102)
      (.deliver false 0 { pAdv 0 with verdict := .verifiedFinal 8 })
    let adv0 := stepProfile s1 (ClockSample.both 102) (.deliver false 0 (pAdv 0))
    let st17 : ArrivalEvidence :=
      { response := { pAns with code := some 17 }, responseCreatedAt := 101,
        verdict := .verifiedOrdinaryFailure 17 (some [1]) none }
    let ord17 := stepProfile s1 (ClockSample.both 102) (.deliver false 0 st17)
    let stNeg : ArrivalEvidence :=
      { response := { pAns with code := some (-1) }, responseCreatedAt := 101,
        verdict := .verifiedOrdinaryFailure (-1) (some [1]) none }
    let ordNeg := stepProfile s1 (ClockSample.both 102) (.deliver false 0 stNeg)
    let final7 := stepProfile s1 (ClockSample.both 102)
      (.deliver false 0 { pAdv 0 with verdict := .verifiedFinal 7 })
    let plain17 := stepProfile (pBase pInv) (ClockSample.both 102) (.deliver false 0 st17)
    validRefusalKind 8 = false ∧ validRefusalKind 7 = true ∧ validRefusalKind 0 = false ∧
    pOutcome final8 = none ∧ final8.ingress.wireCorrupt = 1 ∧
    pOutcome adv0 = none ∧ (adv0.slots false).bind ProfileSlot.lastAdvisory = none ∧
    pOutcome ord17 = none ∧ ord17.ingress.wireCorrupt = 1 ∧
    pOutcome ordNeg = none ∧
    pOutcome final7 = some (.delivered
      { code := RawCode.ofUCode .aborted, finalRefusalKind := some 7 }) ∧
    pOutcome plain17 = some (.delivered ⟨17, some [1], none, none, none⟩) := by decide

/-- Single entry and unified ledger: every arrival enters through `deliver` -> `deliverIngress`,
and each refusal debits exactly its own cause, flat and route-keyed. -/
theorem single_entry_and_unified_ledger :
    let s0 := pBase pProtInv
    let lateSys := stepProfile s0 (ClockSample.both 111) .closeDue
    let afterLate := stepProfile lateSys (ClockSample.both 112) (.deliver false 0 pOk)
    let unprotSys := stepProfile s0 (ClockSample.both 102)
      (.deliver false 0 (pEv (.unprotected 16)))
    let unrelEv : ArrivalEvidence :=
      { response := { pAns with reqid := 99 }, responseCreatedAt := 101,
        verdict := .verifiedSuccess (some [1]) }
    let unrelSys := stepProfile s0 (ClockSample.both 102) (.deliver false 0 unrelEv)
    afterLate.ingress.lateResponses = 1 ∧
    afterLate.ingress.totalClientRefusals = 1 ∧
    afterLate.routeFaults pMeth (.client .late) = 1 ∧
    afterLate.routeFaults pMeth (.client .unprotected) = 0 ∧
    unprotSys.ingress.unprotectedResponses = 1 ∧
    unprotSys.ingress.totalClientRefusals = 1 ∧
    unprotSys.routeFaults pMeth (.client .unprotected) = 1 ∧
    unrelSys.ingress.unrelatedResponses = 1 ∧
    unrelSys.ingress.totalClientRefusals = 1 := by decide

/-- Saturating route-keyed fault observation (`05:E05-15`): with an exact ghost total already at
`2^32 − 1`, a further late response raises the exact total to `2^32` while the observed counter
stays at `2^32 − 1`; below the ceiling an increment is observed. -/
theorem fault_observation_saturates :
    let s0 := stepProfile (pBase pProtInv) (ClockSample.both 111) .closeDue
    let full := { s0 with routeFaults := fun _ _ => faultCeiling }
    let afterFull := stepProfile full (ClockSample.both 112) (.deliver false 0 pOk)
    let afterLow := stepProfile s0 (ClockSample.both 112) (.deliver false 0 pOk)
    afterFull.routeFaults pMeth (.client .late) = 2 ^ 32 ∧
    faultObservation afterFull pMeth (.client .late) = 2 ^ 32 - 1 ∧
    faultObservation afterLow pMeth (.client .late) = 1 := by decide

/-- Ordered server admission and completion:
1. A protected request with absent payload has no E2E header: counted in its own
   `serverUnprotected` counter (not the E2E counter), never dispatched, NO answer.
2. A protected zero-TTL request is refused at check 1 with NO answer.
3. A valid protected request passes all checks, dispatches, and `serverComplete` records its
   answer. -/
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
    tr.ingress.serverUnprotected = 1 ∧
    tr.ingress.serverWireRefusals = 0 ∧
    tr.ingress.serverZeroTtl = 1 ∧
    tr.ingress.totalServerRefusals = 2 ∧
    tr.ingress.serverUnsentAnswers = 0 ∧
    tr.serverAnswers = [⟨2, .ok, none, true⟩] := by decide

/-- Full server response table on executions (`04:RPC-02`, `04:RPC-03`, `05:E05-04`,
`05:E05-07`): expired and clock-unreadable requests, protected zero TTL, a non-E2E encoding on an
E2E route, a failed protected-native preflight, corrupt and identity-mismatch requests get NO
answer; a plain zero-TTL request gets `InvalidArgument` (unsent here, counted once as its own
event, not as a second request count); a non-corrupt undeclared data ID and a post-E2E decode
failure get `InvalidArgument`; `stale` advisory and `older` final refusals answer `Aborted`
with their class and kind unchanged. Every refusal is counted exactly once under its cause. -/
theorem server_refusal_answers_table :
    let base : ServerRequest :=
      { id := 0, method := pMeth, source := pSrc, createdAt := 100, ttl := 10,
        protectedRoute := true, payload := some [1] }
    let tr := runProfile [
      (ClockSample.both 100, .register pMeth .record),
      (ClockSample.both 120, .serverAdmit base true),
      (⟨some 121, none⟩, .serverAdmit { base with id := 1 } true),
      (ClockSample.both 105, .serverAdmit { base with id := 2, ttl := 0 } true),
      (ClockSample.both 105, .serverAdmit { base with id := 3, payloadNamesE2e := false } true),
      (ClockSample.both 105, .serverAdmit { base with id := 4, preflightOk := false } true),
      (ClockSample.both 105, .serverAdmit { base with id := 5, wireVerdict := .corrupt } true),
      (ClockSample.both 105,
        .serverAdmit { base with id := 6, wireVerdict := .identityMismatch } true),
      (ClockSample.both 105,
        .serverAdmit { base with id := 7, protectedRoute := false, ttl := 0 } false),
      (ClockSample.both 105,
        .serverAdmit { base with id := 8, wireVerdict := .undeclaredDataId } true),
      (ClockSample.both 105,
        .serverAdmit { base with id := 9, wireVerdict := .refused .advisory .stale } true),
      (ClockSample.both 105,
        .serverAdmit { base with id := 10, wireVerdict := .refused .final .older } true),
      (ClockSample.both 105, .serverAdmit { base with id := 11, decodeOk := false } true)
    ]
    tr.dispatched = [] ∧
    tr.serverAnswers = [⟨7, .invalidArgument, none, false⟩,
                        ⟨8, .invalidArgument, none, true⟩,
                        ⟨9, .aborted, some (.advisory, .stale), true⟩,
                        ⟨10, .aborted, some (.final, .older), true⟩,
                        ⟨11, .invalidArgument, none, true⟩] ∧
    tr.ingress.serverExpired = 1 ∧ tr.ingress.serverClockInvalid = 1 ∧
    tr.ingress.serverZeroTtl = 2 ∧ tr.ingress.serverUnprotected = 1 ∧
    tr.ingress.serverPreflightRefusals = 1 ∧ tr.ingress.serverWireCorrupt = 1 ∧
    tr.ingress.serverWireIdentityMismatch = 1 ∧ tr.ingress.serverWireUndeclaredId = 1 ∧
    tr.ingress.serverWireRefusals = 2 ∧ tr.ingress.serverDecodeRefusals = 1 ∧
    tr.ingress.totalServerRefusals = 12 ∧ tr.ingress.serverUnsentAnswers = 1 ∧
    tr.routeFaults pMeth (.server (.wireKind .stale)) = 1 := by decide

/-- Empty-instant regression (`E01` / `ODD-B-B01`): `stepInstant _ clk []` keeps a pending call at
`D = 110` pending, expires it at `111`, debits a failed wall read (`wallFailed 105`) once with zero
frame charges, is idempotent under repeated identical samples, and ensures recovery at wall `109`
never revives either expired call. -/
theorem empty_instant_regression :
    let s1 := pBase pProtInv
    let at110 := stepInstant s1 (ClockSample.both 110) []
    let at111 := stepInstant s1 (ClockSample.both 111) []
    let at111Again := stepInstant at111 (ClockSample.both 111) []
    let revAfter111 := stepInstant at111 (ClockSample.both 109) [.deliver false 0 pOk]
    let fail105 := stepInstant s1 (ClockSample.wallFailed 105) []
    let fail105Again := stepInstant fail105 (ClockSample.wallFailed 105) []
    let revAfterFail := stepInstant fail105 (ClockSample.both 109) [.deliver false 0 pOk]
    pOutcome at110 = none ∧
    pOutcome at111 = pExpired ∧
    (at111.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (at111.slots false).bind ProfileSlot.logicalClosedAt = some 110 ∧
    at111.ingress.totalClientRefusals = 0 ∧
    at111Again = at111 ∧
    pOutcome revAfter111 = pExpired ∧ revAfter111.ingress.lateResponses = 1 ∧
    pOutcome fail105 = pExpired ∧
    (fail105.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    fail105.ingress.deadlineClockFailures = 1 ∧
    fail105.ingress.totalClientRefusals = 0 ∧
    fail105.routeFaults pMeth .deadlineClockFailure = 1 ∧
    fail105Again = fail105 ∧
    pOutcome revAfterFail = pExpired ∧ revAfterFail.ingress.lateResponses = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by simpa [stepInstant] using closeAllDue_idem _ _,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by simpa [stepInstant] using closeAllDue_idem _ _,
    by decide, by decide⟩

/-- Nonvacuous instantiation of `serverCheck_table` (`E02` / `B06`): at creation `100`, TTL `10`,
and `w = 111` the table itself proves silence (`ServerReply.silent`); at fresh `w = 110` it proves
the preflight refusal arm; and `serverAdmit_refusal_exact` confirms one refusal with no dispatch
and no answer at `w = 111`. -/
theorem serverCheck_table_expired_and_fresh_control :
    let req : ServerRequest :=
      { id := 0, method := pMeth, source := pSrc, createdAt := 100, ttl := 10,
        protectedRoute := true, payload := some [1], preflightOk := false }
    let m : ProfileSystem :=
      { wallNow := some 111, method := some (pMeth, .record) }
    (serverCheck (some 111) req = ⟨.expired, some .expired, .silent⟩) ∧
    (serverCheck (some 110) req = ⟨.preflightFailed, some .preflight, .silent⟩) ∧
    let res := serverAdmit m req true
    res.1 = .expired ∧ res.2.handler = none ∧ res.2.dispatched = [] ∧
    res.2.ingress.totalServerRefusals = 1 ∧ res.2.serverAnswers = [] := by
  dsimp only
  let req : ServerRequest :=
    { id := 0, method := pMeth, source := pSrc, createdAt := 100, ttl := 10,
      protectedRoute := true, payload := some [1], preflightOk := false }
  let m : ProfileSystem := { wallNow := some 111, method := some (pMeth, .record) }
  have hExp : serverCheck (some 111) req = ⟨.expired, some .expired, .silent⟩ :=
    (serverCheck_table 111 req (by decide)).2.1 (by decide)
  have hFresh : serverCheck (some 110) req = ⟨.preflightFailed, some .preflight, .silent⟩ :=
    (serverCheck_table 110 req (by decide)).2.2.2.2.1 (by decide) rfl rfl rfl rfl
  have hAdm := serverAdmit_refusal_exact m req pMeth .record true .expired
    rfl rfl rfl rfl (by simp [m, hExp])
  refine ⟨hExp, hFresh, ?_, hAdm.2.1, hAdm.2.2.1, hAdm.2.2.2.1, hAdm.2.2.2.2.2 (by simp [m, hExp])⟩
  simpa [m, hExp] using hAdm.1

/-- Protected ordinary-failure diagnostics regression (`E03` / `ODD-B-B13`) through
`deliverIngress`:
1. Absent `response.parsed` with an injected parsed diagnostic in the verdict is refused as
   `wireCorrupt` and keeps the call open.
2. Authentic matched diagnostic status (`3` vs `3`) populates `details` only.
3. Authentic mismatched diagnostic status (`7` vs `3`) populates `mismatchedDetails` only.
4. No-body response (`body = none`) delivers neither `details` nor `mismatchedDetails`. -/
theorem protected_diagnostics_bound_to_response :
    let s1 := pBase pProtInv
    let d3 : ReceivedStatus := ⟨3, some "bad arg", []⟩
    let d7 : ReceivedStatus := ⟨7, some "perm denied", []⟩
    let respBase : Response := { pAns with code := some 3, body := some [1], parsed := none }
    let injected : ArrivalEvidence :=
      { response := respBase, responseCreatedAt := 101,
        verdict := .verifiedOrdinaryFailure 3 (some [1]) (some d3) }
    let matched : ArrivalEvidence :=
      { response := { respBase with parsed := some d3 }, responseCreatedAt := 101,
        verdict := .verifiedOrdinaryFailure 3 (some [1]) (some d3) }
    let mismatched : ArrivalEvidence :=
      { response := { respBase with parsed := some d7 }, responseCreatedAt := 101,
        verdict := .verifiedOrdinaryFailure 3 (some [1]) (some d7) }
    let noBody : ArrivalEvidence :=
      { response := { respBase with body := none, parsed := some d3 }, responseCreatedAt := 101,
        verdict := .verifiedOrdinaryFailure 3 none (some d3) }
    let rInj := deliverIngress s1 false 0 injected
    let rMat := deliverIngress s1 false 0 matched
    let rMis := deliverIngress s1 false 0 mismatched
    let rNoB := deliverIngress s1 false 0 noBody
    pOutcome rInj = none ∧ rInj.ingress.wireCorrupt = 1 ∧
    pOutcome rMat = some (.delivered ⟨3, some [1], some d3, none, none⟩) ∧
    rMat.ingress.totalClientRefusals = 0 ∧
    pOutcome rMis = some (.delivered ⟨3, some [1], none, some d7, none⟩) ∧
    rMis.ingress.totalClientRefusals = 0 ∧
    pOutcome rNoB = some (.delivered ⟨3, none, none, none, none⟩) ∧
    rNoB.ingress.totalClientRefusals = 0 := by decide

end UPProtocol.Profile.Execution.Rpc
