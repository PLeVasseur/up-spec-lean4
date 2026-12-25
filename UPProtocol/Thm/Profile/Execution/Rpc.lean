import UPProtocol.Spec.Profile.Execution.Rpc
import UPProtocol.Thm.Execution.Rpc
import UPProtocol.Spec.Wires.Window
import UPProtocol.Thm.Profile.Wires.Native
import UPProtocol.Thm.Profile.Wires.Serialized

/-!
# Profile Execution RPC proofs

## Main theorems

* Protected verdicts: `unprotected_never_populates_advisory`, `advisory_then_success_completes`,
  `verified_final_terminates_aborted`, `refusalKind_ofNat_iff`, `checkProtected_closed_ranges`,
  `protected_ordinary_diagnostics_from_response`, `protected_diagnostics_bound_to_response`,
  `wire_refusal_kinds_are_closed`, `serialized_refusal_projection`, `response_physical_limit`,
  `mixed_declared_sender`, `exact_echo_to_expiry`, `serialized_reader_to_expiry`,
  `plain_wire_refusal_and_protected_mismatch_rejected`, `protected_out_of_range_rejected`.
* The equality result specializes to a still-pending, checked no-peer call.
  The exact one-failure clock result assumes only the false slot is occupied.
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
  `server_admit_rejects_expired_request`, `server_admit_undeclared_source_first`,
  `server_admit_zero_ttl`, `ordered_server_admission_and_completion`,
  `server_refusal_answers_table`, `serialized_server_limit`, `request_physical_limit`,
  `live_reader_refusal_exact`, `checked_reader_debits`, `snapshot_checked_reader`,
  `checked_reply_projection`, `crossed_reader_rejected`, `crossed_reader_same_row`.
* Method identity: `client_authority_setup`, `tied_route_fault`, `tied_source_presentations`,
  `distinct_tied_routes`, `setup_response_route_exact`, `beginProfileCall_route`,
  `validation_failure_named`, `tuple_mismatch_named`, `tied_route_present`,
  `deliverIngress_response_ledger_exact`,
  `tied_route_postTo`, `response_route_conservation`, `named_authority_refusal`,
  `receiving_role_setup_diagnostics`, `misbound_receiving_setup_diagnostics`.
* Native response setup: `setupIssue_eq_setupNativeProfile`, `native_setup_refused`,
  `setup_refusal_no_request`, `native_response_setup_refused`.
* Fresh response IDs: `AnswerStep.fresh`, `stepProfile_fresh`, `runProfile_fresh`,
  `stepInstant_fresh`, `runProfileInstants_fresh`, `runProfile_answer_ids_unique`,
  `serverAdmit_wire_exact`.
* adapter order: `serialized_corrupt_first_any_sender`,
  `serialized_ceiling_any_sender`, `serialized_unbound_undeclared`,
  `serialized_unbound_declared_mismatch`.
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

/-- A protected acceptance is the output of verification on this exact present packet,
never a separate caller-provided verdict. -/
theorem protected_packet_bound (cfg : Protection) (r : Request) (ev : ArrivalEvidence)
    (wall : Option Nat) (v : ResponseVerdict)
    (h : checkProtected cfg r ev wall = v)
    (ok : v = .terminal ∨ (∃ k, v = .final k) ∨ ∃ k, v = .advisory k) :
    ∃ p w, ev.outer = some p ∧ p.present = true ∧ p.encoding = cfg.wire.encoding ∧
      verifyResponse cfg ev p = .ok w ∧
      checkedRow r (arrivalCopy ev .header wall 0) w = v := by
  unfold checkProtected at h
  split at h
  · subst v; simp at ok
  · rename_i p hp
    split at h
    · subst v; simp at ok
    · rename_i hg
      split at h
      · subst v; simp at ok
      · rename_i w hw
        simp at hg
        exact ⟨p, w, hp, hg.1, hg.2, hw, h⟩

/-- Kinds are closed, and a terminal protected response must have the exact status of
an ordinary row admitted by neutral RPC. -/
theorem checkProtected_closed_ranges (cfg : Protection) (r : Request) (ev : ArrivalEvidence)
    (wall : Option Nat) (hr : r.protectedRoute = true) :
    (∀ k, checkProtected cfg r ev wall = .final k ∨
      checkProtected cfg r ev wall = .advisory k → 1 ≤ k.toNat ∧ k.toNat ≤ 7) ∧
    (checkProtected cfg r ev wall = .terminal →
      ∃ st, ev.response.code.getD 0 = RawCode.ofUCode st ∧
        validProtectedStatus (ev.response.code.getD 0) = true) := by
  refine ⟨fun k _ => ⟨(refusalKind_toNat_range k).1, (refusalKind_toNat_range k).2.1⟩, ?_⟩
  intro ht
  obtain ⟨p,w,_,_,_,_,hw⟩ := protected_packet_bound cfg r ev wall .terminal ht (.inl rfl)
  have ordinary : ∃ st, ev.response.code.getD 0 = RawCode.ofUCode st := by
    unfold checkedRow at hw
    split at hw
    · rename_i h
      cases w <;> simp [wireClass, hr, arrivalCopy] at h
      · split at h
        · exact ⟨_, by assumption⟩
        · cases h
      all_goals split at h <;> (try split at h) <;> contradiction
    · generalize RefusalKind.ofNat? _ = o at hw; cases o <;> cases hw
    · generalize RefusalKind.ofNat? _ = o at hw; cases o <;> cases hw
    all_goals cases hw
  obtain ⟨st,hs⟩ := ordinary
  exact ⟨st, hs, by rw [hs]; cases st <;> decide⟩

/-- Every protected control returned by the checked row has effective Aborted status,
including the advisory case. This premise is derived from the wire, never a caller assertion. -/
theorem protected_control_status (cfg : Protection) (r : Request) (ev : ArrivalEvidence)
    (wall : Option Nat) (k : RefusalKind) (hr : r.protectedRoute = true)
    (v : ResponseVerdict) (checked : checkProtected cfg r ev wall = v)
    (control : v = .final k ∨ v = .advisory k) :
    ev.response.code = some (RawCode.ofUCode .aborted) := by
  have ok : v = .terminal ∨ (∃ i, v = .final i) ∨ ∃ i, v = .advisory i := by
    rcases control with h | h
    · exact .inr (.inl ⟨k,h⟩)
    · exact .inr (.inr ⟨k,h⟩)
  obtain ⟨_,w,_,_,_,_,row⟩ := protected_packet_bound cfg r ev wall v checked ok
  have mark : ∃ n, wireClass r (arrivalCopy ev .header wall 0) w = .finalRefusal n ∨
      wireClass r (arrivalCopy ev .header wall 0) w = .advisory n := by
    unfold checkedRow at row
    split at row
    all_goals first
      | exact ⟨_, .inl (by assumption)⟩
      | exact ⟨_, .inr (by assumption)⟩
      | rw [← row] at control; simp at control
  obtain ⟨n,h⟩ := mark
  have status : ev.response.code.getD 0 = RawCode.ofUCode .aborted := by
    cases w <;> simp [wireClass, hr, arrivalCopy, validRefusal] at h
    all_goals
      split at h <;> (try split at h) <;> (try split at h) <;> simp_all
  cases he : ev.response.code with
  | none => rw [he] at status; exact absurd status (by decide)
  | some c => rw [he] at status; exact congrArg some status

/-- No asserted code can override an absent outer packet. -/
theorem absent_before_wire (cfg : Protection) (r : Request) (ev : ArrivalEvidence)
    (w : Option Nat) (h : ev.outer = none) :
    checkProtected cfg r ev w = .unprotected := by simp [checkProtected, h]

/-- Wrong encoding never reaches verification. -/
theorem wrong_encoding_before_wire (cfg : Protection) (r : Request) (ev : ArrivalEvidence)
    (w : Option Nat) (p : Payload) (h : ev.outer = some p)
    (wrong : p.encoding ≠ cfg.wire.encoding) :
    checkProtected cfg r ev w = .unprotected := by simp [checkProtected, h, wrong]

/-- Every delivered protected ordinary error comes through the correlated, sent tenure.
The verified retained packet supplies the actual bytes and both diagnostic projections. -/
theorem protected_ordinary_diagnostics_from_response (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) (s : ProfileSlot) (r : Request) (cfg : Protection)
    (d : ProfileDelivery) (hslot : m.slots i = some s) (hopen : s.outcome = none)
    (hremote : ((deliverIngress m i gen ev).slots i).bind ProfileSlot.localFailure ≠
        some .peerLost)
    (htie : checkTenureTie (m.slots i) gen ev = .tied r)
    (hr : r.protectedRoute = true) (hcfg : s.binding.protection = some cfg)
    (herr : ev.response.code.getD 0 ≠ 0)
    (ht : checkProtected cfg r ev m.wallNow = .terminal)
    (hout : ((deliverIngress m i gen ev).slots i).bind ProfileSlot.outcome =
      some (.delivered d)) :
    (∃ p w, ev.outer = some p ∧ p.present = true ∧ p.encoding = cfg.wire.encoding ∧
      verifyResponse cfg ev p = .ok w ∧ checkedRow r (arrivalCopy ev .header m.wallNow 0) w =
        .terminal) ∧
    d.code = ev.response.code.getD 0 ∧ d.bytes = ev.response.body ∧
    d.details = (consume ev.response).details ∧
    d.mismatchedDetails = (consume ev.response).mismatchedDetails ∧
    (∀ diag, d.details = some diag → ev.response.parsed = some diag) ∧
    (∀ diag, d.mismatchedDetails = some diag → ev.response.parsed = some diag) ∧
    (ev.response.parsed = none → d.details = none ∧ d.mismatchedDetails = none) := by
  have hcheck : responseCheck s r ev m.wallNow = .terminal := by
    simp [responseCheck, hr, hcfg, ht]
  have houtcome : d = deliveryOf ev.response := by
    unfold deliverIngress at hout hremote
    rw [htie,hslot] at hout hremote
    cases ha : checkArrivalAdmission s r ev m.wallNow with
    | none =>
      cases hl : ev.lostDuringCheck with
      | none =>
        simp [applyTiedResponse,ha,hcheck,settleClaim,hl] at hout
        exact hout.symm
      | some peer =>
        by_cases he : s.expectedPeer = some peer <;>
          simp [applyTiedResponse,ha,hcheck,settleClaim,hl,applyReport,he] at hout <;>
          exact hout.symm
    | some a =>
      cases hl : ev.lostDuringCheck with
      | none => simp [applyTiedResponse,ha,settleClaim,hl,recordClient,hopen] at hout
      | some peer =>
        by_cases he : s.expectedPeer = some peer
        · by_cases hreq : s.request.isNone
          · simp [applyTiedResponse,ha,settleClaim,hl,recordClient,hopen,applyReport,
              he,hreq] at hout
          · simp [applyTiedResponse,ha,settleClaim,hl,recordClient,hopen,applyReport,
              he,hreq] at hremote
        · simp [applyTiedResponse,ha,settleClaim,hl,recordClient,hopen,applyReport,he] at hout
  subst d
  refine ⟨protected_packet_bound cfg r ev _ _ ht (.inl rfl), ?_⟩
  simp [deliveryOf,consume,herr]
  all_goals grind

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

/-- The immutable binding supplies the sender plan. -/
theorem checkArrivalAdmission_congr (s s' : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (w : Option Nat) (h : s.binding = s'.binding) :
    checkArrivalAdmission s r ev w = checkArrivalAdmission s' r ev w := by
  simp [checkArrivalAdmission, membershipApplies, peerMember, h]

/-- Missing protection has its own debit, never an advisory. -/
theorem unprotected_never_populates_advisory (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (w : Option Nat)
    (ha : checkArrivalAdmission s r ev w = none)
    (hu : responseCheck s r ev w = .unprotected) :
    let res := applyTiedResponse s r ev w
    res.1.lastAdvisory = s.lastAdvisory ∧ res.1.outcome = s.outcome ∧
      res.1.lastOrdinary = some (.unprotected (ev.response.code.getD 0)) ∧
      res.1.unprotectedCount = s.unprotectedCount + 1 ∧ res.2 = some .unprotected := by
  simp [applyTiedResponse, ha, hu]

/-- At two independently sampled times an advisory keeps the call open and an actual OK
with these bytes completes it. Neither event incurs a refusal debit. -/
theorem advisory_then_success_completes (s : ProfileSlot) (r : Request)
    (a b : ArrivalEvidence) (t₁ t₂ : Nat) (k : RefusalKind) (body : Bytes)
    (hr : r.protectedRoute = true) (hopen : s.outcome = none)
    (ha : checkArrivalAdmission s r a (some t₁) = none)
    (hv : responseCheck s r a (some t₁) = .advisory k)
    (hb : checkArrivalAdmission s r b (some t₂) = none)
    (ht : responseCheck s r b (some t₂) = .terminal)
    (hok : b.response.code.getD 0 = 0) (hbytes : b.response.body = some body) :
    let first := applyTiedResponse s r a (some t₁)
    let second := applyTiedResponse first.1 r b (some t₂)
    first.1.outcome = none ∧ first.1.lastAdvisory = some k.toNat ∧ first.2 = none ∧
    first.1.advisories = s.advisories ++ [(k,a.response)] ∧
    second.1.outcome = some (.delivered ⟨0,some body,none,none,none⟩) ∧
    second.1.logicalClosedAt = some t₂ ∧ second.2 = none ∧
    second.1.lastAdvisory = some k.toNat := by
  let middle := { s with
    lastAdvisory := some k.toNat
    advisories := s.advisories ++ [(k,a.response)] }
  have h1 : applyTiedResponse s r a (some t₁) = (middle, none) := by
    simp [applyTiedResponse,ha,hv,middle]
  have h2 := (checkArrivalAdmission_congr middle s r b (some t₂) rfl).trans hb
  have h3 : responseCheck middle r b (some t₂) = .terminal := by
    simpa [responseCheck,hr,middle] using ht
  dsimp only
  rw [h1]
  simp [applyTiedResponse,h2,h3,deliveryOf,consume,hok,hbytes]
  <;> simp [middle,hopen]

/-- A verified final row with Aborted commits its own kind immediately. -/
theorem verified_final_terminates_aborted (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (w : Option Nat) (k : RefusalKind)
    (ha : checkArrivalAdmission s r ev w = none)
    (hv : responseCheck s r ev w = .final k)
    (hr : r.protectedRoute = true) :
    let d := deliveryOf ev.response (some k.toNat)
    (applyTiedResponse s r ev w).1.outcome = some (.delivered d) ∧
      d.code = RawCode.ofUCode .aborted ∧ d.finalRefusalKind = some k.toNat ∧
      (applyTiedResponse s r ev w).1.logicalClosedAt = w ∧
      (applyTiedResponse s r ev w).2 = none ∧ 1 ≤ k.toNat ∧ k.toNat ≤ 7 := by
  have hc : ev.response.code = some (RawCode.ofUCode .aborted) := by
    unfold responseCheck at hv
    simp only [hr, ↓reduceIte] at hv
    split at hv
    · contradiction
    · exact protected_control_status _ _ _ _ k hr _ hv (.inl rfl)
  simp [applyTiedResponse, ha, hv, deliveryOf, consume, hc,
    show RawCode.ofUCode .aborted ≠ 0 by decide,
    (refusalKind_toNat_range k).1, (refusalKind_toNat_range k).2.1]

/-- Tag projection after admission. This is not a trace refinement. -/
theorem profile_verdict_projects_to_neutral (k : RefusalKind) :
    (ResponseVerdict.final k).toNeutral = .finalRefusal k.toNat ∧
    (ResponseVerdict.advisory k).toNeutral = .advisory k.toNat ∧
    ResponseVerdict.unprotected.toNeutral = .refused .unprotected ∧
    ResponseVerdict.terminal.toNeutral = .terminal := by
  exact ⟨rfl,rfl,rfl,rfl⟩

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
order and number: no timer form can expire a call at `wall = D`. -/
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

private theorem report_preserves_closed_wall (s : ProfileSlot) (w : Nat)
    (report : BindingReport) (hc : closeSlotIfDue s w = s) :
    closeSlotIfDue (applyReport s (some w) report) w = applyReport s (some w) report := by
  have hw : s.wallNow = w := by
    have := congrArg ProfileSlot.wallNow hc
    unfold closeSlotIfDue at this
    split at this
    · split at this <;> exact this.symm
    · exact this.symm
  unfold applyReport
  dsimp only
  split
  · exact hc
  · split
    · exact hc
    · simp [closeSlotIfDue, hw]

private theorem settled_preserves_closed_wall (s : ProfileSlot) (ev : ArrivalEvidence) (w : Nat)
    (hc : closeSlotIfDue s w = s) :
    closeSlotIfDue (settleClaim s ev (some w)) w = settleClaim s ev (some w) := by
  unfold settleClaim
  split
  · exact hc
  · exact report_preserves_closed_wall _ _ _ hc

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
    cases h : s'.outcome with
    | none => simp [h] at ho'
    | some _ => cases s'; simp_all [closeSlotIfDue]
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
      | report _ | submit _ =>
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
      | report event => exact report_preserves_closed_wall s w event hClosed
      | submit code =>
        dsimp only [drivePending]
        split
        · exact hClosed
        · split
          · simp [closeSlotIfDue, ho, hr, hNotLt, hWall]
          · simp [closeSlotIfDue, hWall]
      | closeDeadline => simp [drivePending, closeSlotIfDue, ho, hr, hNotLt, hWall]
      | abandon pass => simp [drivePending, releaseOwners, closeSlotIfDue, hWall]
      | dropLease => simp [drivePending, closeSlotIfDue, hWall]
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
    cases h : s'.outcome with
    | none => simp [h] at ho'
    | some _ => cases s'; simp_all [closeSlotIfDue]
  unfold applyTiedResponse
  cases checkArrivalAdmission s r ev (some w) with
  | some pre => exact hSame _ hWall rfl rfl
  | none =>
    cases responseCheck s r ev (some w) with
    | refused _ | unprotected | advisory _ => exact hSame _ hWall rfl rfl
    | final _ | terminal => exact hDone _ rfl hWall

private theorem beginProfileCall_closed (tenure id w : Nat) (i : Invocation)
    (peer : Option PeerTie) (binding : Binding) :
    closeSlotIfDue (beginProfileCall tenure id w i peer binding) w =
      beginProfileCall tenure id w i peer binding := by
  unfold beginProfileCall
  dsimp only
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
    dsimp only
    split <;> simp [closeSlotIfDue, hNotLt]

private theorem serverAdmit_preserves_clock_slots (m : ProfileSystem) (req : ServerRequest)
    (revOk : Bool) :
    (serverAdmit m req revOk).2.monoNow = m.monoNow ∧
    (serverAdmit m req revOk).2.wallNow = m.wallNow ∧
    (serverAdmit m req revOk).2.slots = m.slots := by
  unfold serverAdmit
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only
      split
      · dsimp only [refuseRequest]
        split
        · exact ⟨rfl,rfl,rfl⟩
        · unfold emitReply
          split
          · exact ⟨rfl,rfl,rfl⟩
          · dsimp only
            split <;> cases revOk <;> exact ⟨rfl,rfl,rfl⟩
      · split
        · exact ⟨rfl,rfl,rfl⟩
        · split <;> exact ⟨rfl,rfl,rfl⟩

private theorem serverAdmitChecked_preserves_clock_slots (m : ProfileSystem)
    (req : ServerRequest) (revOk : Bool) :
    (serverAdmitChecked m req revOk).2.monoNow = m.monoNow ∧
    (serverAdmitChecked m req revOk).2.wallNow = m.wallNow ∧
    (serverAdmitChecked m req revOk).2.slots = m.slots := by
  unfold serverAdmitChecked
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact serverAdmit_preserves_clock_slots m req revOk

private theorem serverComplete_preserves_clock_slots (m : ProfileSystem) (res : Finish)
    (revOk : Bool) :
    (serverComplete m res revOk).monoNow = m.monoNow ∧
    (serverComplete m res revOk).wallNow = m.wallNow ∧
    (serverComplete m res revOk).slots = m.slots := by
  unfold serverComplete
  split
  · exact ⟨rfl,rfl,rfl⟩
  · dsimp only
    split <;> exact ⟨rfl,rfl,rfl⟩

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
    | invoke i args expPeer binding =>
      simp only [stepProfile]
      cases t.wallNow with
      | none => rfl
      | some _ => dsimp only; split <;> rfl
    | act i gen a =>
      simp only [stepProfile]
      cases t.slots i <;> rfl
    | returnFrame _ | closeDue => rfl
    | register u k =>
      simp only [stepProfile]
      split
      · rfl
      · split <;> rfl
    | serverAdmit req revOk => exact (serverAdmitChecked_preserves_clock_slots t req revOk).1
    | serverComplete res revOk => exact (serverComplete_preserves_clock_slots t res revOk).1
    | deliver i gen ev => exact (deliverIngress_preserves_clock t i gen ev).1
  · cases e with
    | invoke i args expPeer binding =>
      simp only [stepProfile]
      cases htw : t.wallNow with
      | none => simp [htw, ← hTW]
      | some val => simp only [htw, ← hTW]; split <;> rfl
    | act i gen a =>
      simp only [stepProfile]
      cases t.slots i <;> exact hTW
    | returnFrame _ | closeDue => exact hTW
    | register u k =>
      simp only [stepProfile]
      split <;> (try split) <;> exact hTW
    | serverAdmit req revOk =>
      exact (serverAdmitChecked_preserves_clock_slots t req revOk).2.1.trans hTW
    | serverComplete res revOk =>
      exact (serverComplete_preserves_clock_slots t res revOk).2.1.trans hTW
    | deliver i gen ev =>
      exact (deliverIngress_preserves_clock t i gen ev).2.trans hTW
  · intro w hw i s hs
    have htw : t.wallNow = some w := hTW.trans hw
    cases e with
    | invoke j args expPeer binding =>
      simp only [stepProfile] at hs
      rw [show (closeAllDue m (clk.normalize m.monoNow)).wallNow = some w from htw] at hs
      dsimp only at hs
      split at hs
      · by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          exact beginProfileCall_closed _ _ w args expPeer binding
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
    | returnFrame _ | closeDue => exact hTSW w hw i s hs
    | register u k =>
      simp only [stepProfile] at hs
      split at hs
      · exact hTSW w hw i s hs
      · split at hs <;> exact hTSW w hw i s hs
    | serverAdmit req revOk =>
      change (serverAdmitChecked t req revOk).2.slots i = some s at hs
      rw [(serverAdmitChecked_preserves_clock_slots t req revOk).2.2] at hs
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
          have hs' : (if i == j then
              some (settleClaim (applyTiedResponse sj r ev (some w)).1 ev (some w))
              else t.slots i) = some s := by
            cases h2 : (applyTiedResponse sj r ev (some w)).2 with
            | none => rw [h2] at hs; exact hs
            | some cause => rw [h2] at hs; exact hs
          by_cases hij : i = j
          · subst hij
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs'
            subst hs'
            apply settled_preserves_closed_wall
            exact applyTiedResponse_preserves_closed_wall sj r ev w (hTSW w hw i sj hj)
          · simp only [beq_iff_eq, hij, ↓reduceIte] at hs'
            exact hTSW w hw i s hs'
  · intro hw i s r hs ho
    have htw : t.wallNow = none := hTW.trans hw
    cases e with
    | invoke j args expPeer binding =>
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
    | returnFrame _ | closeDue => exact hTSN hw i s r hs ho
    | register u k =>
      simp only [stepProfile] at hs
      split at hs
      · exact hTSN hw i s r hs ho
      · split at hs <;> exact hTSN hw i s r hs ho
    | serverAdmit req revOk =>
      change (serverAdmitChecked t req revOk).2.slots i = some s at hs
      rw [(serverAdmitChecked_preserves_clock_slots t req revOk).2.2] at hs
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

/-- One still-pending no-peer call with an admitted terminal at D wins over timers. -/
theorem equal_time_success_at_deadline_wins (m : ProfileSystem) (i : Bool)
    (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (hSlot : m.slots i = some s) (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hSent : s.sent = true) (hNoPeer : s.expectedPeer = none)
    (hCorr : sourcesMatch s r ev = true)
    (hClaim : claimedFor { s with wallNow := callDeadline r } r s.tenure ev = true)
    (hAdm : checkArrivalAdmission s r ev (some (callDeadline r)) = none)
    (hOk : responseCheck s r ev (some (callDeadline r)) = .terminal) :
    let m' := stepInstant m (ClockSample.both (callDeadline r)) [.deliver i s.tenure ev]
    (m'.slots i).bind ProfileSlot.outcome = some (.delivered (deliveryOf ev.response)) ∧
    (m'.slots i).bind ProfileSlot.logicalClosedAt = some (callDeadline r) := by
  have hClose : closeSlotIfDue s (callDeadline r) = { s with wallNow := callDeadline r } := by
    simp [closeSlotIfDue, hReq, hOpen]
  have tie : checkTenureTie (some { s with wallNow := callDeadline r }) s.tenure ev =
      .tied r := by
    have hc : sourcesMatch { s with wallNow := callDeadline r } r ev = true := hCorr
    simp [hOpen, hSent, hReq, hNoPeer] at hClaim hc
    simp [checkTenureTie, hOpen, hSent, hReq, hNoPeer, hClaim, hc]
  have ha : checkArrivalAdmission { s with wallNow := callDeadline r } r ev
      (some (callDeadline r)) = none := hAdm
  have hv : responseCheck { s with wallNow := callDeadline r } r ev
      (some (callDeadline r)) = .terminal := hOk
  have hc : ∀ y : ProfileSlot, y.outcome.isSome = true →
      settleClaim y ev (some (callDeadline r)) = y := by
    intro y done
    unfold settleClaim
    split
    · rfl
    · unfold applyReport
      dsimp only
      split <;> simp [done]
  simp [stepInstant, stepProfile, ClockSample.both, ClockSample.normalize, closeAllDue,
      hSlot, hClose, deliverIngress, tie, applyTiedResponse, ha, hv, hc]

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
back), a single pending call in the false slot with the other slot empty expires with cause
`clockReadFailed`. Its refusal diagnostic is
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
`clockReadFailed`. The exact single-failure count assumes the other slot is empty. -/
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

/-- A completed slot with no charged owners is reusable after lease consumption by either
abandonment or a separate drop. -/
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
    (hSent : s.sent = true) (hReq : s.request = some r)
    (hSource : sourcesMatch s r ev = true)
    (hMismatch : s.expectedPeer.any (fun p => ev.peer != some p) = true) :
    let m' := deliverIngress m i s.tenure ev
    m'.slots = m.slots ∧
    m'.ingress.peerTieMismatch = m.ingress.peerTieMismatch + 1 ∧
    m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals + 1 := by
  simp only [deliverIngress, checkTenureTie, hSlot, bne_self_eq_false, hOpen,
    Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hSent, Bool.not_true,
    hReq, hSource, hMismatch, recordClient, IngressCounters.recordClientRefusal,
    IngressCounters.totalClientRefusals]
  exact ⟨trivial, trivial, by omega⟩

/-- On every E2E route with empty raw source authority, declared-sender
membership runs BEFORE any response-age read and returns `.membership` even when the wall clock
is unreadable. -/
theorem membership_short_circuits_wall_clock (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat)
    (hProt : r.protectedRoute = true)
    (hEmpty : ev.rawSource.host = "") (hNotMem : peerMember s r ev = false) :
    checkArrivalAdmission s r ev wallNow = some .membership := by
  simp [checkArrivalAdmission, membershipApplies, hProt, hEmpty, hNotMem]

/-- A zero-TTL response skips the response-age read and NEVER fails with `wireExpired` or
`wallClockInvalid` (even when the wall clock is unreadable). -/
theorem zero_ttl_never_expires_or_reads_clock (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat)
    (hMemOk : membershipApplies s r ev = false ∨ peerMember s r ev = true)
    (hZero : ev.response.ttl = 0) :
    checkArrivalAdmission s r ev wallNow = none := by
  rcases hMemOk with h | h <;> simp [checkArrivalAdmission, h, hZero]

/-- A positive-TTL response aged past `responseCreatedAt + ev.response.ttl` under its age read
is rejected as `.wireExpired` independently of call deadline. -/
theorem dc1e_rejects_aged_response_before_deadline (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (w : Nat)
    (hOpen : s.outcome = none) (hAge : ev.ageRead = .sameAsDeadline)
    (hMemOk : membershipApplies s r ev = false ∨ peerMember s r ev = true)
    (hPos : ev.response.ttl ≠ 0)
    (hAged : ev.responseCreatedAt + ev.response.ttl < w) :
    let res := applyTiedResponse s r ev (some w)
    res.1.outcome = none ∧ res.1.lastOrdinary = some (.preWire .wireExpired) ∧
    res.2 = some .wireExpired := by
  have hCheck : checkArrivalAdmission s r ev (some w) = some .wireExpired := by
    rcases hMemOk with h | h <;>
      simp [checkArrivalAdmission, ArrivalEvidence.ageWall, hAge, h, hPos, hAged]
  simp [applyTiedResponse, hCheck, hOpen, AdmissionFailure.toCause]

/-- Wire-to-execution bridge: `UPProtocol.Wires.Rpc.timeVerdict` agrees with
`checkArrivalAdmission` (age read = deadline sample) on zero TTL (both accept within the call
deadline), positive-TTL age refusal, and unreadable wall clock. -/
theorem serialized_wire_agrees_with_profile_age (s : ProfileSlot) (r : Request)
    (ev : ArrivalEvidence) (wallNow : Option Nat) (deadline : Nat)
    (hAge : ev.ageRead = .sameAsDeadline)
    (hMemOk : membershipApplies s r ev = false ∨ peerMember s r ev = true)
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
  split <;> (try split) <;> simp_all

/-- A refused tied response never changes the call outcome. -/
theorem applyTiedResponse_refuse (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (w : Option Nat) (c : ClientRefusalCause) (h : (applyTiedResponse s r ev w).2 = some c) :
    (applyTiedResponse s r ev w).1.outcome = s.outcome := by
  unfold applyTiedResponse at h ⊢
  split <;> (try split) <;> simp_all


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

/-- Successful setup retains the submitted request and installs exactly its resolved method
and the checked receiving plan. Plain calls cannot acquire an incidental protected plan. -/
theorem setup_response_route_exact (name : String) (r : Request) (b : Binding)
    (route : ResponseRoute) (ok : setupResponseRoute name r b = .ok route) :
    route.method = resolveLocal name r.method ∧
    route.plan = (if r.protectedRoute then b.protection.map Protection.plan else none) := by
  cases hr : r.protectedRoute <;> cases hb : b.protection <;>
    simp [setupResponseRoute, hr, hb] at ok ⊢
  all_goals repeat' first | cases ok | split at ok
  all_goals exact ⟨rfl, rfl⟩

/-- Reading the slot after setup yields both the original request and a route built from
its own immutable inputs. A failed setup cannot leave an accounting identity behind. -/
theorem beginProfileCall_route (tenure id w : Nat) (i : Invocation) (peer : Option PeerTie)
    (b : Binding) :
    let s := beginProfileCall tenure id w i peer b
    s.responseRoute = s.request.map fun r =>
      ⟨resolveLocal i.localAuthority r.method,
        if r.protectedRoute then b.protection.map Protection.plan else none⟩ := by
  unfold beginProfileCall
  dsimp only
  cases prepare id w i with
  | error => rfl
  | ok r =>
    dsimp only
    cases h : setupResponseRoute i.localAuthority r b with
    | error => rfl
    | ok key =>
      obtain ⟨hm, hp⟩ := setup_response_route_exact _ _ _ _ h
      cases key
      simp_all

open UPProtocol.Wires.E2E UPProtocol.Profile.Wires.Identity in
/-- Every plan refusal reaches setup with its receiving role, origin, sending role, offending
and affected senders and exact cause, including an authority mismatch. Validation runs before
any comparison with the invocation tuple, so the diagnostic is the role-preserving issue of
`validateReceiving` for every plan problem, never a generic setup failure
(`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`,
`req~ssr-e2e-receiving-contexts-refusal-named~1`). -/
theorem validation_failure_named (name : String) (r : Request) (b : Binding)
    (p : Protection) (issue : Issue) (protectedCall : r.protectedRoute = true)
    (bound : b.protection = some p) (failure : validate p.plan = .error issue) :
    setupResponseRoute name r b =
      .error (.receivingRole ⟨issue.route, p.role, (issueOrigin p.plan).sendingRole,
        issue.sender, issue.problem, issueOrigin p.plan, issue.affectedSenders⟩) := by
  have hv : validateReceiving ⟨p.role, p.plan⟩ = .error ⟨issue.route, p.role,
      (issueOrigin p.plan).sendingRole, issue.sender, issue.problem, issueOrigin p.plan,
      issue.affectedSenders⟩ := by
    unfold validateReceiving
    split
    · rename_i ids h
      simp [failure] at h
    · rename_i iss h
      simp only [failure, Except.error.injEq] at h
      subst h
      rfl
  simp [setupResponseRoute, protectedCall, bound, hv]
  rfl

open UPProtocol.Profile.Wires.Identity in
/-- An internally valid receiving declaration bound to another method, kind, resource or fixed
sink is refused at setup with the named `tupleIssue`: the receiving role, the receiver origin,
the first declared sender, every affected declared sender and `routeMismatch`
(`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`). -/
theorem tuple_mismatch_named (name : String) (r : Request) (b : Binding) (p : Protection)
    (protectedCall : r.protectedRoute = true) (bound : b.protection = some p)
    (valid : (validateReceiving ⟨p.role, p.plan⟩).toOption.isSome = true)
    (mismatch : tupleMismatch r p = true) :
    setupResponseRoute name r b = .error (.receivingRole (tupleIssue p)) := by
  cases hv : validateReceiving ⟨p.role, p.plan⟩ with
  | error e => simp [hv, Except.toOption] at valid
  | ok v =>
    simp [setupResponseRoute, protectedCall, bound, hv, mismatch]
    rfl

/-- Every tie has a saved route, including a plain call. Earlier failures select none. -/
theorem tied_route_present (slot : Option ProfileSlot) (g : Nat) (ev : ArrivalEvidence)
    (r : Request) (tie : checkTenureTie slot g ev = .tied r) :
    ∃ route, slot.bind ProfileSlot.responseRoute = some route := by
  cases slot with
  | none => cases tie
  | some s =>
    cases h : s.responseRoute with
    | some route => exact ⟨route, h⟩
    | none =>
      simp [checkTenureTie, claimedFor, h] at tie
      repeat' first | cases tie | split at tie

/-- Exact method totals. A tie selects the saved method. Untied failures retain the
presented address. Acceptance leaves every total alone. -/
theorem deliverIngress_route_ledger_exact (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) :
    (deliverIngress m i gen ev).routeFaults =
      match arrivalCause m i gen ev with
      | none => m.routeFaults
      | some c =>
        let key := arrivalRoute (m.slots i) (checkTenureTie (m.slots i) gen ev)
        bumpFault m.routeFaults ((key.map ResponseRoute.method).getD ev.response.source)
          (.client c) := by
  unfold deliverIngress arrivalCause
  cases checkTenureTie (m.slots i) gen ev with
  | late | preSend | unrelated | peerMismatch => rfl
  | tied r =>
    cases m.slots i with
    | none => rfl
    | some s =>
      cases h : (applyTiedResponse s r ev m.wallNow).2 <;> simp [h, recordClient]

/-- The finer ledger changes only at the exact tied route and deciding cause. In
particular an untied refusal never increments a receiving plan's own counters. -/
theorem deliverIngress_response_ledger_exact (m : ProfileSystem) (i : Bool) (g : Nat)
    (ev : ArrivalEvidence) (q : ResponseRoute) (why : ClientRefusalCause) :
    (deliverIngress m i g ev).responseFaults q why = m.responseFaults q why +
      if arrivalRoute (m.slots i) (checkTenureTie (m.slots i) g ev) = some q ∧
         arrivalCause m i g ev = some why then 1 else 0 := by
  unfold deliverIngress arrivalCause
  cases checkTenureTie (m.slots i) g ev with
  | late | preSend | unrelated | peerMismatch => simp [recordClient, arrivalRoute]
  | tied r =>
    cases m.slots i with
    | none => simp [recordClient, arrivalRoute]
    | some s =>
      cases h : (applyTiedResponse s r ev m.wallNow).2 <;> simp [h, recordClient]
      split <;> simp_all [eq_comm]

/-- A refused tie increments exactly one plan and method cell, one corresponding method
total, and no others. The packet's source and ID alone determine the return owner. -/
theorem tied_route_fault (m : ProfileSystem) (i : Bool) (g : Nat) (ev : ArrivalEvidence)
    (r : Request) (c : ClientRefusalCause) (route q : ResponseRoute) (why : ClientRefusalCause)
    (tie : checkTenureTie (m.slots i) g ev = .tied r)
    (saved : (m.slots i).bind ProfileSlot.responseRoute = some route)
    (refused : arrivalCause m i g ev = some c) :
    let t := deliverIngress m i g ev
    t.responseFaults q why = m.responseFaults q why +
      (if q = route ∧ why = c then 1 else 0) ∧
    (∀ u k, t.routeFaults u k = m.routeFaults u k +
      if u = route.method ∧ k = .client c then 1 else 0) ∧
    t.returns = m.returns.submit (.client ev.response.source ev.response.id) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [deliverIngress_response_ledger_exact, refused, tie]
    simp [arrivalRoute, saved, eq_comm]
  · intro u k
    rw [deliverIngress_route_ledger_exact, refused, tie]
    simp [arrivalRoute, saved, bumpFault]
    split <;> simp
  · unfold deliverIngress
    unfold arrivalCause at refused
    rw [tie] at refused ⊢
    cases hs : m.slots i with
    | none => rfl
    | some s =>
      simp only [hs] at refused
      simp [refused, recordClient]

open UPProtocol.Wires.Rpc UPProtocol.Wires.E2E in
/-- For the membership and allocation bins the bounded execution projection agrees with
one wire posting on every plan, even where distinct declarations have the same key.
The wire ledger is a comparison model. Execution never posts the frame twice. -/
theorem tied_route_postTo (m : ProfileSystem) (i : Bool) (g : Nat) (ev : ArrivalEvidence)
    (r : Request) (u : Uri) (p q : Plan) (allocation : Bool)
    (tie : checkTenureTie (m.slots i) g ev = .tied r)
    (saved : (m.slots i).bind ProfileSlot.responseRoute = some ⟨u, some p⟩)
    (refused : arrivalCause m i g ev =
      some (if allocation then .allocationFailed else .undeclaredSource)) :
    let c := if allocation then ClientRefusalCause.allocationFailed else .undeclaredSource
    let why := if allocation then Failure.allocationFailed else .membership
    let bin := counterFor why
    let projected : Ledger := fun plan k b =>
      if k = plan.key ∧ b = bin then saturate (m.responseFaults ⟨u, some plan⟩ c) else 0
    saturate ((deliverIngress m i g ev).responseFaults ⟨u, some q⟩ c) =
      postTo projected p (debit p.key why) q q.key bin := by
  dsimp only
  rw [deliverIngress_response_ledger_exact, refused, tie]
  by_cases same : q = p
  · subst q
    simp [arrivalRoute, saved, postTo, post, debit, saturate, UPProtocol.Wires.Replay.sat,
      faultCeiling]
    omega
  · simp [arrivalRoute, saved, postTo, debit, same, Ne.symm same]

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


section WireBridge
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Native
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Wires.Native
open UPProtocol.Wires.Serialized

/-- Old or closed generation is one execution debit. Neither transport reopens the
call, touches payload data, or supplies an additional frame charge. If the wire call is itself
due at that instant it expires by the timer alone; otherwise it is left exactly as it was. -/
theorem late_dispositions_agree {α : Type} (m : ProfileSystem) (i : Bool) (gen : Nat)
    (ev : ArrivalEvidence) (s : ProfileSlot) (c : UPProtocol.Wires.Rpc.Client) (tie : ResponseTie)
    (d : UPProtocol.Wires.Serialized.Composition α) (p : UPProtocol.Wires.Rpc.Packet)
    (k : UPProtocol.Wires.Rpc.Clocks)
    (ctx : ProfileContext) (a : Agreement) (f : Frame)
    (slot : m.slots i = some s) (binding : c.tenure.generation = s.tenure)
    (seen : tie.observed.generation = gen) (pending : c.openCall = s.outcome.isNone)
    (late : s.tenure ≠ gen ∨ s.outcome.isSome = true) :
    let sr := receiveReplyArbitrated c tie d p k true
    let nr := (assessCopy ctx (.reply c tie) a f k.wall).1
    let h := deliverIngress m i gen ev
    let kept : UPProtocol.Wires.Rpc.Update :=
      if callDue c k.wall then UPProtocol.Wires.Rpc.step (α := Unit) c k.wall .timer
      else {call := c}
    sr.tieDebit = some .late ∧ sr.charge = none ∧ sr.gates = [] ∧ sr.update = kept ∧
    nr.tieDebit = some .late ∧ nr.charge = none ∧ nr.gates = [] ∧ nr.client = some kept ∧
    h.ingress.lateResponses = m.ingress.lateResponses + 1 ∧ h.slots = m.slots := by
  have ex : checkTenureTie (m.slots i) gen ev = .late := by
    simp only [checkTenureTie, slot]
    rcases late with ne | done
    · simp [bne_iff_ne.mpr ne]
    · simp [done]
  have counted : (deliverIngress m i gen ev).ingress.lateResponses =
      m.ingress.lateResponses + 1 ∧ (deliverIngress m i gen ev).slots = m.slots := by
    simp [deliverIngress, ex, recordClient, IngressCounters.recordClientRefusal]
  cases due : callDue c k.wall with
  | true =>
    simp only [receiveReplyArbitrated, assessCopy, assessRoute, transition, due, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, counted⟩
  | false =>
    have wire : decideTenure c tie = .error .late := by
      apply ended_or_reused
      rcases late with ne | done
      · right; rw [binding,seen]; exact Ne.symm ne
      · left; rw [pending]; cases ho : s.outcome <;> simp_all
    have sr := serialized_failed_tie c tie d p k true .late due wire
    have nr := failed_tie_zero_reads ctx c tie a f k.wall (fun _ => true) none none .stable
      .late due wire
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨sr.1,sr.2.1,sr.2.2.1,sr.2.2.2.2,nr.2.2.2.2.1,nr.2.2.2.1,
      nr.2.2.2.2.2.1,nr.2.2.1,counted⟩

/-- Matched age evidence, including explicit zero, never takes the omitted-age path. -/
theorem profile_time_for_response (ev : ArrivalEvidence) (wallNow : Option Nat) (deadline : Nat) :
    let k : UPProtocol.Wires.Rpc.Clocks :=
      ⟨wallNow,some ev.responseCreatedAt,some ev.response.ttl,true⟩
    profileTime deadline k = UPProtocol.Wires.Rpc.timeVerdict deadline k := by
  apply profile_time_agrees
  cases ht : ev.response.ttl <;> simp [UPProtocol.Wires.Rpc.Clocks.ageDecided]


end WireBridge

section DueBridge
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Native
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Wires.Native
open UPProtocol.Wires.Serialized

/-- A due call gets one and the same disposition in both wire profiles and in the execution
layer, whoever sent the arriving frame. At an instant strictly after `D`, or with a failed wall
read, the call expires first; the frame is then one `late` debit, with no membership count, no
frame debit and no change to the cause the wire call names. The execution statement is for a
single pending call in the false slot with the other slot empty. -/
theorem due_dispositions_agree {α : Type} (m : ProfileSystem) (gen : Nat)
    (ev : ArrivalEvidence) (s : ProfileSlot) (r : Request) (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (d : UPProtocol.Wires.Serialized.Composition α)
    (p : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (ctx : ProfileContext) (a : Agreement) (f : Frame) (raw : ClockSample)
    (slot : m.slots false = some s) (other : m.slots true = none)
    (request : s.request = some r) (pendingSlot : s.outcome = none)
    (open_ : c.openCall = true) (deadline : c.deadline = callDeadline r)
    (instant : raw.wall = k.wall) (due : ∀ t, k.wall = some t → callDeadline r < t) :
    let sr := receiveReplyArbitrated c tie d p k true
    let nr := (assessCopy ctx (.reply c tie) a f k.wall).1
    let h := stepProfile m raw (.deliver false gen ev)
    sr.tieDebit = some .late ∧ sr.charge = none ∧ sr.gates = [] ∧
    sr.update.call.openCall = false ∧ sr.update.call.last = c.last ∧
    nr.tieDebit = some .late ∧ nr.charge = none ∧ nr.gates = [] ∧
    h.ingress.lateResponses = m.ingress.lateResponses + 1 ∧
    h.ingress.undeclaredSource = m.ingress.undeclaredSource ∧
    (h.slots false).bind ProfileSlot.outcome =
      some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) := by
  have wireDue : callDue c k.wall = true := by
    rw [call_due_iff]
    exact ⟨open_, fun t at_ => deadline ▸ due t at_⟩
  have sr := receive_reply_arbitrated_due_expires_first c tie d p k true wireDue
  have nr := due_reply_expires_first ctx c tie a f k.wall (fun _ => true) none none .stable
    wireDue
  refine ⟨sr.1, sr.2.2.1, sr.2.1, sr.2.2.2.2.1, sr.2.2.2.2.2.1, nr.2.2.2.1, nr.2.2.2.2.1,
    nr.2.2.2.2.2.1, ?_⟩
  cases wall : k.wall with
  | none =>
    have failed : raw.wall = none := instant.trans wall
    simp [stepProfile, closeAllDue, ClockSample.normalize, failed, expireIndexOnClockFailure,
      slot, other, request, pendingSlot, expireSlotOnClockFailure, deliverIngress,
      checkTenureTie, recordClient, IngressCounters.recordClientRefusal]
  | some t =>
    have read : raw.wall = some t := instant.trans wall
    have late := due t wall
    simp [stepProfile, closeAllDue, ClockSample.normalize, read, slot, closeSlotIfDue, request,
      pendingSlot, late, deliverIngress, checkTenureTie, recordClient,
      IngressCounters.recordClientRefusal]

end DueBridge

/-- End-to-end zero TTL exclusion, independent of protection, later checks or a lost peer. -/
theorem zero_ttl_never_debited (m : ProfileSystem) (i : Bool) (g : Nat)
    (ev : ArrivalEvidence) (zero : ev.response.ttl = 0) (route : Uri) :
    let t := deliverIngress m i g ev
    t.ingress.wireExpired = m.ingress.wireExpired ∧
    t.routeFaults route (.client .wireExpired) = m.routeFaults route (.client .wireExpired) := by
  have later : ∀ why : PayloadFailure, why.toCause ≠ .wireExpired := by
    intro why
    cases why <;> simp [PayloadFailure.toCause]
    split <;> simp
  have no : arrivalCause m i g ev ≠ some .wireExpired := by
    unfold arrivalCause
    split <;> try simp
    split
    · simp
    · simp only [applyTiedResponse, checkArrivalAdmission, zero, beq_self_eq_true, ↓reduceIte]
      split
      · rename_i pre heq
        split at heq <;> cases heq
        simp [AdmissionFailure.toCause]
      · split <;> simp [later]
  dsimp only
  rw [deliverIngress_ledger_exact, deliverIngress_route_ledger_exact]
  cases h : arrivalCause m i g ev with
  | none => simp
  | some c =>
    have ne : ClientRefusalCause.wireExpired ≠ c := by
      intro he
      exact no (he ▸ h)
    exact ⟨by simpa [ClientRefusalCause.count, ne] using
      recordClientRefusal_exact m.ingress c .wireExpired,
      by simp [bumpFault, ne]⟩

/-- Even a failed peer tie leaves every call record intact. -/
theorem peer_mismatch_inert (m : ProfileSystem) (i : Bool) (g : Nat) (ev : ArrivalEvidence)
    (h : checkTenureTie (m.slots i) g ev = .peerMismatch) :
    (deliverIngress m i g ev).slots = m.slots := by simp [deliverIngress, h, recordClient]

/-- A failed check with an already detected failure of this peer commits immediately. -/
theorem refused_with_peer_loss (s : ProfileSlot) (ev : ArrivalEvidence) (w : Option Nat)
    (p : PeerTie) (bound : s.expectedPeer = some p) (req : s.request.isSome)
    (pending : s.outcome = none) (lost : ev.lostDuringCheck = some p) :
    (settleClaim s ev w).localFailure = some .peerLost ∧
    (settleClaim s ev w).outcome = some (.delivered (ProfileDelivery.ofUCode .unavailable)) := by
  cases h : s.request <;> simp_all [settleClaim, applyReport]

/-- Earlier terminal commitments stand even on an eligible binding failure report. -/
theorem report_preserves_winner (s : ProfileSlot) (w : Option Nat) (e : BindingReport)
    (h : s.outcome.isSome = true) : applyReport s w e = s := by
  unfold applyReport
  dsimp only
  split <;> simp [h]

/-- All ordered server branches, including the decode step after successful E2E.
Neither handler capacity nor availability of the reverse route occurs in these gates. -/
theorem serverCheck_table (w : Nat) (req : ServerRequest) :
    (req.ttl = 0 → serverCheck (some w) req =
      ⟨.zeroTtl, some .zeroTtl, if req.protection.isSome then .silent else .invalidArgument⟩) ∧
    (req.ttl ≠ 0 → serverCheck none req = ⟨.invalidClock, some .clockInvalid, .silent⟩) ∧
    (req.ttl ≠ 0 → req.createdAt + req.ttl < w →
      serverCheck (some w) req = ⟨.expired, some .expired, .silent⟩) ∧
    (req.ttl ≠ 0 → w ≤ req.createdAt + req.ttl →
      serverCheck (some w) req = serverPayloadCheck req) ∧
    (∀ x, req.protection = some x →
      (req.payload.filter Payload.present = none →
        serverPayloadCheck req = ⟨.unprotected, some .unprotected, .silent⟩) ∧
      ∀ p, req.payload.filter Payload.present = some p →
        (p.encoding ≠ x.wire.encoding →
          serverPayloadCheck req = ⟨.unprotected, some .unprotected, .silent⟩) ∧
        (p.encoding = x.wire.encoding →
          (∀ c, serverPreflight x req.source p = some c →
            serverPayloadCheck req = ⟨.preflightFailed, some c, .silent⟩) ∧
          (serverPreflight x req.source p = none →
            serverPayloadCheck req = serverWireCheck x p))) ∧
    (∀ x p, serverWireCheck x p = match requestWire x p with
      | .ok => protectedDecode x.wire p
      | .corrupt => ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩
      | .identityMismatch => ⟨.wireRefused .identityMismatch, some .wireIdentityMismatch, .silent⟩
      | .undeclaredDataId =>
        ⟨.wireRefused .undeclaredDataId, some .wireUndeclaredId, .invalidArgument⟩
      | .refused cls k => ⟨.wireRefused (.refused cls k), some (.wireKind k), .wireRefusal cls k⟩) ∧
    (∀ d id bs available, protectedDecode (.serialized d) (.serialized id bs available) =
      if bs.length > d.branchMax d.inner.effectiveMaxInput then
        ⟨.decodeFailed, some .invalidInput, .invalidArgument⟩
      else match d.inner.decode (bs.drop (UPProtocol.Wires.E2E.headerSize d.kind)) with
      | none => ⟨.decodeFailed, some .invalidInput, .invalidArgument⟩
      | some _ => if d.inner.allocateRead && !available then
          ⟨.decodeFailed, some .allocationFailed, .invalidArgument⟩
        else ⟨.admitted, none, .silent⟩) ∧
    (∀ id bs, serverDecodeCheck (.serialized id bs false) =
      ⟨.decodeFailed, some .decode, .invalidArgument⟩) ∧
    (req.protection = none → serverPayloadCheck req =
      match req.payload.filter Payload.present with
      | none => if req.allowAbsent then ⟨.admitted, none, .silent⟩
        else ⟨.preflightFailed, some .missingPayload, .invalidArgument⟩
      | some p => if p.encoding != req.plain.encoding then
          ⟨.preflightFailed, some .encoding, .invalidArgument⟩
        else serverPlainDecode req.plain req.source p) := by
  refine ⟨fun h => by simp [serverCheck, h], fun h => by simp [serverCheck, h],
    fun h he => by simp [serverCheck, h, he],
    fun h he => by simp [serverCheck, h, Nat.not_lt.mpr he],
    ?_, ?_, ?_, by intros; rfl, ?_⟩
  · intro x hx
    refine ⟨fun h => by simp [serverPayloadCheck, hx, h], ?_⟩
    intro p hp
    refine ⟨fun ne => by simp [serverPayloadCheck, hx, hp, ne], ?_⟩
    intro e
    exact ⟨fun c h => by simp [serverPayloadCheck, hx, hp, e, h],
      fun h => by simp [serverPayloadCheck, hx, hp, e, h]⟩
  · intro x p
    unfold serverWireCheck
    cases requestWire x p <;> rfl
  · intro d id bs available
    simp only [protectedDecode, UPProtocol.Wires.Serialized.decodeChecked,
      UPProtocol.Wires.Serialized.decodeBody]
    by_cases hb : bs.length > d.branchMax d.inner.effectiveMaxInput
    · simp only [hb, ↓reduceIte]
      rfl
    · simp only [hb, ↓reduceIte]
      cases d.inner.decode (bs.drop (UPProtocol.Wires.E2E.headerSize d.kind)) with
      | none => rfl
      | some _ => simp only; split <;> rfl
  · intro h
    simp [serverPayloadCheck, h]
    cases req.payload.filter Payload.present <;> rfl

section CheckedResponder
open UPProtocol.Profile.Wires.Sender (BoundResponder RequestInput checkRequest)
open UPProtocol.Profile.Wires.Rpc (RustTable)

/-- A failed wire check can never authorize a protected reply. -/
theorem no_tag_no_reply (r : BoundResponder) (t : RustTable) (input : RequestInput)
    (req : ServerRequest) (wall : Option Nat) (h : checkRequest r t input = none) :
    checkedReplyState r t input req wall = none := by
  simp [checkedReplyState, h]
  intros
  split
  · split <;> rfl
  · rfl

/-- Both the installed and supplied observations must authorize these exact bytes and
the prescribed row. Their bounded reads must agree even for errors with identical rows.
Only fields from the installed request enter the saved state. -/
theorem checked_reply_projection (r : BoundResponder) (t : RustTable) (input : RequestInput)
    (req : ServerRequest) (wall : Option Nat) (saved : ReplyState)
    (ok : checkedReplyState r t input req wall = some saved) :
    saved = saveReply req ∧ ∃ tag p, checkRequest r t input = some tag ∧ req.payload = some p ∧
      tag.val = p.bytes ∧ matchesRow (serverCheck wall req) tag.required = true ∧
      ∃ x installed actual, req.protection = some x ∧
        x.wire.input req.source p = some installed ∧ checkRequest r t installed = some actual ∧
        actual.val = p.bytes ∧ matchesRow (serverCheck wall req) actual.required = true ∧
        boundedRead t input = boundedRead t installed := by
  rcases hx : req.protection with _ | x
  · simp [checkedReplyState,hx] at ok
  rcases hp : req.payload with _ | p
  · simp [checkedReplyState,hx,hp] at ok
  rcases hi : x.wire.input req.source p with _ | installed
  · simp [checkedReplyState,hx,hp,hi] at ok
  rcases ha : checkRequest r t installed with _ | actual
  · simp [checkedReplyState,hx,hp,hi,ha] at ok
  rcases ht : checkRequest r t input with _ | tag
  · simp [checkedReplyState,hx,hp,hi,ha,ht] at ok
  simp [checkedReplyState,hx,hp,hi,ha,ht,guard] at ok
  iterate 7
    split at ok
    case isFalse => cases ok
    simp only [Option.bind_some] at ok
  rename_i installedRow suppliedRow eq
  cases ok
  exact ⟨rfl,tag,p,rfl,rfl,suppliedRow.1,suppliedRow.2,x,installed,actual,rfl,hi,ha,
    installedRow.1,installedRow.2,eq⟩

/-- Even identical descriptors and matching response rows cannot mask a different checked
reader disposition for the observed bytes. -/
theorem crossed_reader_rejected (r : BoundResponder) (t : RustTable) (input : RequestInput)
    (req : ServerRequest) (wall : Option Nat) (x : ServerWire) (p : Payload)
    (installed : RequestInput) (hx : req.protection = some x) (hp : req.payload = some p)
    (hi : x.wire.input req.source p = some installed)
    (ne : boundedRead t input ≠ boundedRead t installed) :
    checkedReplyState r t input req wall = none := by
  cases h : checkedReplyState r t input req wall with
  | none => rfl
  | some saved =>
    obtain ⟨_,_,p',_,hp',_,_,x',installed',_,hx',hi',_,_,_,eq⟩ :=
      checked_reply_projection r t input req wall saved h
    rw [hx] at hx'
    rw [hp] at hp'
    cases hx'
    cases hp'
    rw [hi] at hi'
    cases hi'
    exact (ne eq).elim

/-- The execution-level responder holds no native copy
custody of its own, so every native observation it reconstructs carries the explicit empty
live-destination ledger, and copy-destination exclusion is not exercised at this layer. A Rust
responder that holds copy leases must pass its real live ledger in `RequestInput.native`
(screened by `Sender.screenRequest`) or receive through `Native.receiveCopyIssued`. -/
theorem composition_input_ledger_empty (c : Composition) :
    ∀ src p i, c.input src p = some i → RequestInput.ledger i = [] := by
  intro src p i h
  cases c <;> cases p <;> simp [Composition.input] at h <;> subst h <;> rfl

end CheckedResponder

/-! ## Source binding order on the protected server, and plain error diagnostics -/

section SourceBindingOrder
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Sender (BoundResponder RequestInput checkRequest)
open UPProtocol.Profile.Wires.Rpc (RustTable)

/-- The route-fixed preflight is the protected preflight of every snapshot of that route. -/
theorem serverPreflight_wire (x : ServerWire) (src : Uri) (p : Payload) :
    serverPreflight x src p = x.wire.preflight src p := rfl

/-- The route-fixed preflight of a serialized route: only a serialized image of a set-up request
composition within the outer ceiling passes; anything else is the `encoding` refusal. -/
theorem wire_preflight_serialized
    (d : UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes) (src : Uri) (enc : Nat)
    (bs : UPProtocol.Wires.Bytes) (available : Bool) (f : UPProtocol.Wires.Native.Frame)
    (checks : UPProtocol.Profile.Wires.Native.ValueEvidence) :
    Composition.preflight (.serialized d) src (.serialized enc bs available) =
      (if !UPProtocol.Wires.Serialized.setup d || d.kind != .request ||
          bs.length > d.outerCeiling then some .encoding else none) ∧
    Composition.preflight (.serialized d) src (.native f checks) = some .encoding :=
  ⟨rfl, rfl⟩

/-- The route-fixed preflight of a native route, branch by branch: another payload kind or
another sender is `nativeShape`; an unestablished writer is `nativeAgreement`; every other
native failure is `nativeShape`; and an admitted frame passes only with complete evidence. -/
theorem wire_preflight_native (a : UPProtocol.Wires.Native.Agreement)
    (ctx : UPProtocol.Profile.Wires.Native.ProfileContext)
    (ok : UPProtocol.Wires.Native.setup a 48 = none) (src : Uri) (enc : Nat)
    (bs : UPProtocol.Wires.Bytes) (available : Bool) (f : UPProtocol.Wires.Native.Frame)
    (checks : UPProtocol.Profile.Wires.Native.ValueEvidence) :
    Composition.preflight (.native a ctx ok) src (.serialized enc bs available) =
      some .nativeShape ∧
    (f.packet.sender ≠ rawFields src →
      Composition.preflight (.native a ctx ok) src (.native f checks) = some .nativeShape) ∧
    (f.packet.sender = rawFields src →
      (nativePreflight ctx a f ok false = .error .agreement →
        Composition.preflight (.native a ctx ok) src (.native f checks) =
          some .nativeAgreement) ∧
      (∀ why, nativePreflight ctx a f ok false = .error why → why ≠ .agreement →
        Composition.preflight (.native a ctx ok) src (.native f checks) = some .nativeShape) ∧
      (∀ shape, nativePreflight ctx a f ok false = .ok shape →
        Composition.preflight (.native a ctx ok) src (.native f checks) =
          if checks.complete then none else some .nativeShape)) := by
  refine ⟨rfl, fun other => ?_, fun same => ⟨fun bad => ?_, fun why bad named => ?_,
    fun shape good => ?_⟩⟩
  · simp [Composition.preflight, other]
  · simp [Composition.preflight, same, bad]
  · cases why <;> first
      | exact absurd rfl named
      | simp [Composition.preflight, same, bad]
  · simp [Composition.preflight, same, good]

/-- A request image that fails the composition's integrity test is corrupt on the wire,
whatever numbers are bound for its source. -/
theorem requestWire_not_intact (x : ServerWire) (p : Payload)
    (bad : x.wire.intact p = false) : requestWire x p = .corrupt := by
  unfold Composition.intact at bad
  unfold requestWire
  simp only [bad, Bool.not_false, ↓reduceIte]

/-- On a protected route, past the undeclared-source and TTL gates, the protected screen is the
whole decision. -/
private theorem screenServer_protected (wall : Option Nat) (rx : Receiver) (plain : PlainWire)
    (req : ServerRequest) (declared : rx.admitsSource req.source = true)
    (timely : requestTimeCheck wall true req = none) :
    screenServer wall (some rx) plain req = screenProtected rx req := by
  simp [screenServer, declared, timely]

/-- A declared sender is never the undeclared-source admission. -/
private theorem declared_not_undeclared (p : Plan) (s : RawSource) (declared : member p s = true) :
    bindSource p s ≠ .undeclaredSource := by
  unfold bindSource
  simp only [declared, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

/-- An absent payload on a protected route is `unprotected` (`UNAUTHENTICATED`) whether or not
the source binds numbers. Malformed source metadata cannot rename it. -/
theorem unprotected_precedes_source_binding (wall : Option Nat) (rx : Receiver)
    (plain : PlainWire) (req : ServerRequest) (declared : rx.admitsSource req.source = true)
    (timely : requestTimeCheck wall true req = none)
    (method : rx.responder.role.sender = rawFields req.method)
    (enabled : bindSource rx.current.table.plan (rawFields req.source) ≠ .setup)
    (absent : req.payload.filter Payload.present = none) :
    (screenServer wall (some rx) plain req).decision =
      ⟨.unprotected, some .unprotected, .silent⟩ ∧
    (screenServer wall (some rx) plain req).decision.verdict.localCode = .unauthenticated ∧
    (screenServer wall (some rx) plain req).next = some rx := by
  have member : member rx.current.table.plan (rawFields req.source) = true := declared
  rw [screenServer_protected wall rx plain req declared timely]
  unfold screenProtected
  cases bound : bindSource rx.current.table.plan (rawFields req.source) with
  | undeclaredSource => exact absurd bound (declared_not_undeclared _ _ member)
  | setup => exact absurd bound enabled
  | invalidMetadata => simp [method, absent, earlyScreen, ServerAdmitVerdict.localCode]
  | bound n => simp [method, absent, earlyScreen, ServerAdmitVerdict.localCode]

/-- A present payload under another encoding is equally `unprotected` ahead of the source's
numerical binding. -/
theorem other_encoding_precedes_source_binding (wall : Option Nat) (rx : Receiver)
    (plain : PlainWire) (req : ServerRequest) (p : Payload)
    (declared : rx.admitsSource req.source = true)
    (timely : requestTimeCheck wall true req = none)
    (method : rx.responder.role.sender = rawFields req.method)
    (enabled : bindSource rx.current.table.plan (rawFields req.source) ≠ .setup)
    (present : req.payload.filter Payload.present = some p)
    (other : p.encoding ≠ rx.codec.composition.encoding) :
    (screenServer wall (some rx) plain req).decision =
      ⟨.unprotected, some .unprotected, .silent⟩ ∧
    (screenServer wall (some rx) plain req).next = some rx := by
  have member : member rx.current.table.plan (rawFields req.source) = true := declared
  rw [screenServer_protected wall rx plain req declared timely]
  unfold screenProtected
  cases bound : bindSource rx.current.table.plan (rawFields req.source) with
  | undeclaredSource => exact absurd bound (declared_not_undeclared _ _ member)
  | setup => exact absurd bound enabled
  | invalidMetadata => simp [method, present, other, earlyScreen]
  | bound n => simp [method, present, other, earlyScreen]

/-- The decision for a declared sender whose source binds no numbers, on a present payload of
the route's protected encoding. The image is judged first, in the wire's own order: the
route-fixed preflight, then integrity, then an undeclared Data-ID. Only an intact frame with a
declared Data-ID ends as the source-metadata refusal. Every case is silent, keeps the receiver
and saves no tag. -/
theorem unbound_source_decision (wall : Option Nat) (rx : Receiver) (plain : PlainWire)
    (req : ServerRequest) (p : Payload) (declared : rx.admitsSource req.source = true)
    (timely : requestTimeCheck wall true req = none)
    (method : rx.responder.role.sender = rawFields req.method)
    (unbound : bindSource rx.current.table.plan (rawFields req.source) = .invalidMetadata)
    (present : req.payload.filter Payload.present = some p)
    (encoded : p.encoding = rx.codec.composition.encoding) :
    let q := screenServer wall (some rx) plain req
    q.next = some rx ∧ q.saved.tag = none ∧ q.decision.reply = .silent ∧
    (∀ c, rx.codec.composition.preflight req.source p = some c →
      q.decision = ⟨.preflightFailed, some c, .silent⟩) ∧
    (rx.codec.composition.preflight req.source p = none →
      (rx.codec.composition.intact p = false →
        q.decision = ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩ ∧
        q.decision.verdict.localCode = .dataLoss) ∧
      (rx.codec.composition.intact p = true →
        ((unboundFault rx.current.table.plan (field p.bytes 0 4)).isSome = true →
          q.decision = ⟨.wireRefused .undeclaredDataId, some .wireUndeclaredId, .silent⟩) ∧
        ((unboundFault rx.current.table.plan (field p.bytes 0 4)).isSome = false →
          q.decision = ⟨.preflightFailed, some .encoding, .silent⟩))) := by
  intro q
  have shape : q = screenProtected rx req :=
    screenServer_protected wall rx plain req declared timely
  rw [shape]
  unfold screenProtected
  simp only [method, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, unbound, present, encoded]
  cases pre : rx.codec.composition.preflight req.source p with
  | some c => simp [earlyScreen]
  | none =>
    cases whole : rx.codec.composition.intact p with
    | false => simp [earlyScreen, ServerAdmitVerdict.localCode]
    | true =>
      cases named : (unboundFault rx.current.table.plan (field p.bytes 0 4)).isSome <;>
        simp [earlyScreen]

end SourceBindingOrder

/-- A non-OK plain response is admitted on its status alone exactly when its diagnostic
projection is the one read from its retained body; otherwise it is refused as corrupt. -/
theorem checkPlain_error_status (binding : Binding) (r : Request) (ev : ArrivalEvidence)
    (wall : Option Nat) (failed : ev.response.code.getD 0 ≠ 0) :
    checkPlain binding r ev wall =
      if ev.response.parsed = parsedDetail ev.response.body then .terminal
      else .refused .wireCorrupt := by
  unfold checkPlain
  simp only [bne_iff_ne, ne_eq, failed, not_false_eq_true, ↓reduceIte, beq_iff_eq]

/-- An absent payload never refuses a non-OK plain response: with no body and no diagnostic the
status alone completes the call (`req~rpc-nonprotected-error-admission~1`). -/
theorem checkPlain_error_without_payload (binding : Binding) (r : Request)
    (ev : ArrivalEvidence) (wall : Option Nat) (failed : ev.response.code.getD 0 ≠ 0)
    (empty : ev.response.body = none) (plain : ev.response.parsed = none) :
    checkPlain binding r ev wall = .terminal := by
  rw [checkPlain_error_status binding r ev wall failed]
  simp [empty, plain, parsedDetail]

/-- A diagnostic projection that the retained body does not carry is refused as corrupt and
never delivered. -/
theorem checkPlain_fabricated_diagnostic (binding : Binding) (r : Request)
    (ev : ArrivalEvidence) (wall : Option Nat) (failed : ev.response.code.getD 0 ≠ 0)
    (forged : ev.response.parsed ≠ parsedDetail ev.response.body) :
    checkPlain binding r ev wall = .refused .wireCorrupt := by
  rw [checkPlain_error_status binding r ev wall failed]
  simp [forged]

section SourceBindingTraces
set_option maxRecDepth 9000

open UPProtocol.Wires.E2E
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Sender

private def orderKey : RouteKey := ⟨.request, 1, some ⟨"ecusrv", 1, 1, 1, 1⟩, .named "ecusrv"⟩

private def orderComp : UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    { native := none, serialized := [(0xF010, ⟨0xF001, Codec.raw.grammar, 1, none, none⟩)] }
  { inner :=
      { valid := true, encoding := 0xF001, grammar := Codec.raw.grammar, version := 1,
        minimum := 0, maximum := some 16, maxInput := some 16, grammarMax := some 16,
        allocateWrite := false, allocateRead := false, encode := fun bs => some bs,
        decode := fun bs => some bs, binding := ⟨0xF001, Codec.raw.grammar, 1⟩ }
    deployment := dep, outer := 0xF010, kind := .request, maxExtent := 100, routeBound := 100,
    policy := { deployment := dep, ceilings := [(0xF010, 100)] } }

private def orderReceiver : Option Receiver := do
  let role : SendingRole :=
    ⟨"srv", ⟨.response, 1, none, .named "ecusrv"⟩, ⟨"ecusrv", 1, 1, 1, 1⟩, .name "ecusrv"⟩
  let responder ← (openBoundResponder role none).toOption
  let plan : Plan :=
    { key := orderKey
      senders := [⟨"cli", ⟨"ecucli", 2, 1, 1, 0⟩, orderKey, .name "ecucli"⟩]
      configured := .name "ecusrv" }
  let table ← (rustTable plan (fun _ => .counter) ⟨.qm, .e2e, .off⟩
    (fun _ => ⟨1, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized orderComp⟩

/-- A request to the protected method from the given source authority. -/
private def orderRequest (host : String) (payload : Option Payload) : ServerRequest :=
  { id := 1, method := ⟨"ecusrv", 1, 1, 1, 1⟩, source := ⟨host, 2, 1, 1, 0⟩, createdAt := 10,
    ttl := 100, payload := payload }

private def orderDecision (host : String) (payload : Option Payload) : Option ServerDecision :=
  orderReceiver.map fun rx =>
    (screenServer (some 20) (some rx) (.serialized 0) (orderRequest host payload)).decision

-- A declared sender whose authority `BAD/HOST` binds no numbers. An absent
-- payload is `unprotected` (`UNAUTHENTICATED`) and a corrupt E2E image is `corrupt`
-- (`DATA_LOSS`), exactly as for the bindable sender `ecucli`; neither is the `INVALID_ARGUMENT`
-- encoding refusal. An oversized image is still the route preflight. Authority normalization
-- does not reduce in the kernel, so this fixture is evaluated; the order itself is proved
-- for every receiver in `unprotected_precedes_source_binding` and `unbound_source_decision`.
#guard
  let corrupt := some (Payload.serialized 0xF010 (List.replicate 48 0) true)
  let oversize := some (Payload.serialized 0xF010 (List.replicate 200 0) true)
  orderReceiver.isSome &&
    orderReceiver.map (·.admitsSource ⟨"BAD/HOST", 2, 1, 1, 0⟩) == some true &&
    orderDecision "ecucli" none == some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" none == some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" (some (.serialized 0xF011 [] true)) ==
      some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" corrupt ==
      some ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩ &&
    orderDecision "ecucli" corrupt == some ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩ &&
    orderDecision "BAD/HOST" oversize == some ⟨.preflightFailed, some .encoding, .silent⟩ &&
    ServerAdmitVerdict.unprotected.localCode == .unauthenticated &&
    (ServerAdmitVerdict.wireRefused .corrupt).localCode == .dataLoss &&
    ServerAdmitVerdict.preflightFailed.localCode == .invalidArgument

end SourceBindingTraces

private def plainFailure (parsed : Option ReceivedStatus) (body : Option Bytes) :
    ArrivalEvidence :=
  { response :=
      { id := 2, reqid := 1, source := ⟨"ecusrv", 1, 1, 1, 1⟩, sink := ⟨"ecucli", 2, 1, 1, 0⟩,
        ttl := 0, priority := .cs4, code := some 3, body := body, parsed := parsed }
    responseCreatedAt := 10, outer := none }

private def plainCall : Request :=
  { id := 1, start := 0, method := ⟨"ecusrv", 1, 1, 1, 1⟩, source := ⟨"ecucli", 2, 1, 1, 0⟩,
    ttl := 200, priority := .cs4, payload := none, protectedRoute := false }

/-- The plain client path. A non-OK response without a body completes on its
status alone, and one that fabricates a diagnostic its body does not carry is refused as
corrupt. -/
theorem plain_error_diagnostic_regression :
    let binding : Binding := { exactReceivers := false, protection := none, plain := .serialized 0 }
    checkPlain binding plainCall (plainFailure none none) (some 20) = .terminal ∧
    checkPlain binding plainCall
      (plainFailure (some ⟨3, some "forged", [[0xDE, 0xAD]]⟩) none) (some 20) =
        .refused .wireCorrupt := by
  decide

/-- The wire supplies both the bit and the kind using the same history, stamp and cause. -/
theorem classifier_exact (x : ServerWire) (tag : UPProtocol.Wires.E2E.Stamp)
    (why : UPProtocol.Wires.Replay.Cause)
    (final : Bool) (k : RefusalKind)
    (h : UPProtocol.Profile.Wires.Rpc.profileAnswer x.policy x.slot tag why =
      .control final k.toNat) :
    classifyRefusal x tag why = .refused (if final then .final else .advisory) k := by
  simp [classifyRefusal, h, (refusalKind_toNat_range k).2.2]

/-- No access to the held sender slot can produce a final refusal. -/
theorem contention_is_advisory (x : ServerWire) (tag : UPProtocol.Wires.E2E.Stamp)
    (route : x.policy.route = .request) (eligible : UPProtocol.Wires.Replay.eligible x.policy)
    (held : x.held.isSome) :
    judgeRequest x tag = .refused .advisory .contended := by
  simp [judgeRequest, route, eligible, held]
  apply classifier_exact x tag .contended false .contended
  simp [UPProtocol.Profile.Wires.Rpc.profileAnswer, UPProtocol.Wires.Rpc.answer, route,
    UPProtocol.Wires.Replay.refusalKind, UPProtocol.Profile.Wires.Rpc.rustFinal,
    UPProtocol.Wires.Rpc.undeliverable, RefusalKind.toNat]
  split <;> rfl

/-- All flat request causes are disjoint from unsent answer events. -/
theorem recordServerRefusal_total (ic : IngressCounters) (c : ServerRefusalCause) :
    (ic.recordServerRefusal c).totalServerRefusals = ic.totalServerRefusals + 1 := by
  cases c <;> simp [IngressCounters.recordServerRefusal, IngressCounters.totalServerRefusals,
    IngressCounters.serverDecodeRefusals] <;>
    omega

/-- A refusal reply cannot release the owner, dispatch, or add another request count. -/
theorem emitReply_preserves (m : ProfileSystem) (saved : ReplyState) (id : Nat)
    (rep : ServerReply) (cs : Bool) :
    let t := emitReply m saved id rep cs
    t.handler = m.handler ∧ t.dispatched = m.dispatched ∧
    t.routeFaults = m.routeFaults ∧ t.returns = m.returns ∧
    t.ingress.totalServerRefusals = m.ingress.totalServerRefusals := by
  unfold emitReply
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · cases rep <;> cases cs <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Wire class, kind, tag and all reply fields reach the emitted answer unchanged. -/
theorem emitReply_wire (m : ProfileSystem) (s : ReplyState) (ticket : Nat)
    (cls : RefusalClass) (k : RefusalKind) (send : Bool)
    (submitted : m.returns.charged.contains (ticket, .server s.method s.reqId) = true) :
    (emitReply m s ticket (.wireRefusal cls k) send).serverAnswers = m.serverAnswers ++
      [⟨⟨m.answerFor s.reqId,s.reqId,s.method,s.destination,s.ttl,s.priority,
        some (RawCode.ofUCode .aborted),none,none⟩,s.tag,some (cls,k),send,some ticket⟩] := by
  cases send <;> simp only [emitReply, submitted, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, addAnswer]

/-- The handler may already be occupied. Refusal posts once before dispatch and charges
one owner even for a silent decision or an unsendable answer. -/
theorem serverAdmit_refusal_exact (m : ProfileSystem) (req : ServerRequest)
    (u : Uri) (k : ResultType) (revOk : Bool) (c : ServerRefusalCause)
    (hMeth : m.method = some (u,k)) (hMatch : req.method = u)
    (hCause : (screenServer m.wallNow m.receiver m.plain req).decision.cause = some c) :
    let res := serverAdmit m req revOk
    res.1 = (screenServer m.wallNow m.receiver m.plain req).decision.verdict ∧
    res.2.handler = m.handler ∧ res.2.dispatched = m.dispatched ∧
    res.2.ingress.totalServerRefusals = m.ingress.totalServerRefusals + 1 ∧
    res.2.routeFaults = bumpFault m.routeFaults req.method (.server c) ∧
    res.2.returns = m.returns.submit (.server req.method req.id) ∧
    ((screenServer m.wallNow m.receiver m.plain req).decision.reply = .silent →
      res.2.serverAnswers = m.serverAnswers) := by
  subst u
  unfold serverAdmit
  rw [hMeth]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hCause]
  generalize screenServer m.wallNow m.receiver m.plain req = q
  obtain ⟨d,saved,rx⟩ := q
  dsimp only
  unfold refuseRequest
  dsimp only
  cases h : d.reply with
  | silent => simp [recordServerRefusal_total]
  | invalidArgument | wireRefusal =>
    generalize ht : ({ m with
      method := some (req.method,k)
      receiver := rx
      refusals := m.refusals ++ [d.verdict.localCode]
      ingress := m.ingress.recordServerRefusal c
      routeFaults := bumpFault m.routeFaults req.method (.server c)
      returns := m.returns.submit (.server req.method req.id) } : ProfileSystem) = t
    have facts := emitReply_preserves t saved m.returns.next d.reply revOk
    rw [h, ← ht] at facts
    subst t
    obtain ⟨hh,hd,hr,ho,hc⟩ := facts
    exact ⟨True.intro,hh,hd,hc.trans (recordServerRefusal_total _ _),hr,ho,by simp⟩

/-- Expired requests remain silent even at full handler occupancy. Expiry is claimed only
for a request that passed the prerequisite raw declared-sender membership of any installed
protected receiver. -/
theorem server_admit_rejects_expired_request (m : ProfileSystem) (req : ServerRequest)
    (u : Uri) (k : ResultType) (w : Nat) (revOk : Bool)
    (hMeth : m.method = some (u,k)) (hWall : m.wallNow = some w) (hMatch : req.method = u)
    (hMember : m.receiver.all (·.admitsSource req.source) = true)
    (hPos : req.ttl ≠ 0) (hExp : req.createdAt + req.ttl < w) :
    let res := serverAdmit m req revOk
    res.1 = .expired ∧ res.2.handler = m.handler ∧ res.2.dispatched = m.dispatched ∧
    res.2.serverAnswers = m.serverAnswers ∧
    res.2.ingress.serverExpired = m.ingress.serverExpired + 1 ∧
    res.2.ingress.totalServerRefusals = m.ingress.totalServerRefusals + 1 := by
  have hm : (m.receiver.any fun x => !x.admitsSource req.source) = false := by
    cases h : m.receiver <;> simp_all
  simp [serverAdmit, screenServer, earlyScreen, hMeth, hWall, hMatch, hm, requestTimeCheck, hPos,
    hExp, refuseRequest, IngressCounters.recordServerRefusal, IngressCounters.totalServerRefusals,
    IngressCounters.serverDecodeRefusals]
  omega

/-- An installed protected receiver applies its raw declared-sender membership first. An
undeclared caller is refused silently and counted once as `undeclaredSource`, whatever its TTL
and whatever the wall clock reads, with no TTL check or TTL cause, no answer and an unchanged
receiver (`req~ssr-peer-rpc-prerequisites-first~1`, `req~ssr-e2e-undeclared-source-counted~1`,
`req~ssr-e2e-undeclared-source-no-ttl-cause~1`, `req~ssr-e2e-undeclared-source-no-ttl-check~1`). -/
theorem server_admit_undeclared_source_first (m : ProfileSystem) (req : ServerRequest)
    (u : Uri) (k : ResultType) (rx : Receiver) (revOk : Bool)
    (hMeth : m.method = some (u,k)) (hMatch : req.method = u) (hRx : m.receiver = some rx)
    (hOut : rx.admitsSource req.source = false) :
    let res := serverAdmit m req revOk
    res.1 = .undeclaredSource ∧ res.2.handler = m.handler ∧ res.2.dispatched = m.dispatched ∧
    res.2.serverAnswers = m.serverAnswers ∧ res.2.receiver = m.receiver ∧
    res.2.ingress.serverUndeclaredSource = m.ingress.serverUndeclaredSource + 1 ∧
    res.2.ingress.serverZeroTtl = m.ingress.serverZeroTtl ∧
    res.2.ingress.serverClockInvalid = m.ingress.serverClockInvalid ∧
    res.2.ingress.serverExpired = m.ingress.serverExpired ∧
    res.2.ingress.totalServerRefusals = m.ingress.totalServerRefusals + 1 ∧
    res.2.routeFaults = bumpFault m.routeFaults req.method (.server .undeclaredSource) ∧
    res.2.returns = m.returns.submit (.server req.method req.id) := by
  simp [serverAdmit, screenServer, earlyScreen, hMeth, hMatch, hRx, hOut, undeclared,
    refuseRequest, IngressCounters.recordServerRefusal, IngressCounters.totalServerRefusals,
    IngressCounters.serverDecodeRefusals]
  omega

/-- A zero-TTL request that passed every prerequisite is refused once under `zeroTtl`, before
any payload check. The receiver, its checked history and the handler are unchanged. A protected
route answers nothing. A plain route answers `InvalidArgument` under the next fresh response ID
(`req~ssr-qos-rpc-ttl-zero-server~2`, `req~ssr-qos-rpc-ttl-zero-cause-named~1`,
`req~ssr-peer-rpc-undecodable-answered~2`). -/
theorem server_admit_zero_ttl (m : ProfileSystem) (req : ServerRequest) (u : Uri)
    (k : ResultType) (revOk : Bool) (hMeth : m.method = some (u,k)) (hMatch : req.method = u)
    (hMember : m.receiver.all (·.admitsSource req.source) = true) (hZero : req.ttl = 0) :
    let res := serverAdmit m req revOk
    res.1 = .zeroTtl ∧ res.2.receiver = m.receiver ∧ res.2.handler = m.handler ∧
    res.2.dispatched = m.dispatched ∧
    res.2.ingress.serverZeroTtl = m.ingress.serverZeroTtl + 1 ∧
    res.2.ingress.totalServerRefusals = m.ingress.totalServerRefusals + 1 ∧
    res.2.returns = m.returns.submit (.server req.method req.id) ∧
    ((m.receiver.isSome || req.protection.isSome) = true →
      res.2.serverAnswers = m.serverAnswers) ∧
    (m.receiver = none → req.protection = none →
      res.2.serverAnswers = m.serverAnswers ++
        [⟨⟨m.answerFor req.id, req.id, req.method, req.source, req.ttl, req.priority,
          some (RawCode.ofUCode .invalidArgument), none, none⟩, none, none, revOk,
          some m.returns.next⟩]) := by
  subst hMatch
  cases hr : m.receiver with
  | none =>
    cases hp : req.protection <;> cases revOk <;>
      simp [serverAdmit, screenServer, earlyScreen, hMeth, hr, hp, requestTimeCheck, hZero,
        refuseRequest, emitReply, Returns.submit, addAnswer, ProfileSystem.answerFor,
        ProfileSystem.answerIndex, ProfileSystem.freshAnswerId,
        IngressCounters.recordServerRefusal, IngressCounters.totalServerRefusals,
        IngressCounters.serverDecodeRefusals] <;> omega
  | some rx =>
    have hin : rx.admitsSource req.source = true := by simpa [hr] using hMember
    simp [serverAdmit, screenServer, earlyScreen, hMeth, hr, hin, requestTimeCheck, hZero,
      refuseRequest, Returns.submit, IngressCounters.recordServerRefusal,
      IngressCounters.totalServerRefusals, IngressCounters.serverDecodeRefusals]
    omega

/-! ## Fresh server response IDs -/

/-- Issued response IDs are distinct and all below the next fresh ID. -/
def AnswerIdsFresh (m : ProfileSystem) : Prop :=
  (m.serverAnswers.map (·.response.id)).Nodup ∧
    ∀ a ∈ m.serverAnswers, a.response.id < m.freshAnswerId ∧ a.response.id ≠ a.response.reqid

/-- A step either leaves the answer history and allocator alone or adds one answer under the
current fresh ID and advances the allocator. -/
def AnswerStep (m m' : ProfileSystem) : Prop :=
  (m'.serverAnswers = m.serverAnswers ∧ m'.answerNext = m.answerNext) ∨
    ∃ a : ServerAnswer, m'.serverAnswers =
        m.serverAnswers ++ [{ a with response.id := m.answerFor a.response.reqid }] ∧
      m'.answerNext = m.answerIndex a.response.reqid + 1

theorem answer_separated (m : ProfileSystem) (req : Nat) :
    m.answerFor req ≠ req ∧ m.freshAnswerId ≤ m.answerFor req ∧
      m.answerFor req < 2 * (m.answerIndex req + 1) + 1 := by
  unfold ProfileSystem.answerFor ProfileSystem.answerIndex ProfileSystem.freshAnswerId
  split <;> rename_i h <;> simp [Nat.beq_eq] at h <;> omega

/-- A step of either kind keeps response IDs distinct and below the allocator. -/
theorem AnswerStep.fresh {m m' : ProfileSystem} (h : AnswerStep m m')
    (f : AnswerIdsFresh m) : AnswerIdsFresh m' := by
  obtain ⟨nd, lt⟩ := f
  rcases h with ⟨ha, hn⟩ | ⟨a, ha, hn⟩
  · refine ⟨ha ▸ nd, ?_⟩
    intro x hx
    simp only [ProfileSystem.freshAnswerId, hn] at lt ⊢
    exact lt x (ha ▸ hx)
  · obtain ⟨ne, lo, hi⟩ := answer_separated m a.response.reqid
    simp only [ProfileSystem.freshAnswerId] at lo
    simp only [AnswerIdsFresh, ha, List.map_append, List.map_cons, List.map_nil,
      ProfileSystem.freshAnswerId, hn] at lt ⊢
    refine ⟨List.nodup_append.mpr ⟨nd, by simp, ?_⟩, ?_⟩
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have := lt b hb
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have bound := lt x hx
        exact ⟨by omega, bound.2⟩
      · simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨hi, ne⟩

/-- Leaving the answer history alone is a step. -/
theorem AnswerStep.refl (m : ProfileSystem) : AnswerStep m m := Or.inl ⟨rfl, rfl⟩

/-- A prefix that leaves answers and allocator alone composes with any step. -/
theorem AnswerStep.of_same {m t u : ProfileSystem}
    (hs : t.serverAnswers = m.serverAnswers ∧ t.answerNext = m.answerNext)
    (h : AnswerStep t u) : AnswerStep m u := by
  rcases h with ⟨ha, hn⟩ | ⟨a, ha, hn⟩
  · exact Or.inl ⟨ha.trans hs.1, hn.trans hs.2⟩
  · refine Or.inr ⟨a, ?_, ?_⟩
    · rw [ha, hs.1]
      simp [ProfileSystem.answerFor, ProfileSystem.answerIndex, ProfileSystem.freshAnswerId, hs.2]
    · rw [hn]
      simp [ProfileSystem.answerIndex, ProfileSystem.freshAnswerId, hs.2]

/-- `addAnswer` is the allocating step. -/
theorem addAnswer_step (m : ProfileSystem) (a : ServerAnswer) : AnswerStep m (addAnswer m a) :=
  Or.inr ⟨a, rfl, rfl⟩

/-- A refusal reply allocates at most one fresh ID. -/
theorem emitReply_step (m : ProfileSystem) (saved : ReplyState) (ticket : Nat)
    (reply : ServerReply) (canSend : Bool) :
    AnswerStep m (emitReply m saved ticket reply canSend) := by
  unfold emitReply
  split
  · exact .refl m
  · cases reply <;> cases canSend <;> first
      | exact .refl m
      | exact addAnswer_step _ _
      | exact Or.inr ⟨_, rfl, rfl⟩

/-- A counted refusal allocates at most one fresh ID. -/
theorem refuseRequest_step (m : ProfileSystem) (req : ServerRequest) (d : ServerDecision)
    (fields : ReplyState) (cause : ServerRefusalCause) (send : Bool) :
    AnswerStep m (refuseRequest m req d fields cause send) := by
  unfold refuseRequest
  dsimp only
  split
  · exact .refl m
  · exact AnswerStep.of_same ⟨rfl, rfl⟩ (emitReply_step _ _ _ _ _)

/-- Server admission allocates at most one fresh ID. -/
theorem serverAdmit_step (m : ProfileSystem) (req : ServerRequest) (send : Bool) :
    AnswerStep m (serverAdmit m req send).2 := by
  unfold serverAdmit unavailable
  split
  · exact .refl m
  · split
    · exact .refl m
    · dsimp only
      split
      · exact AnswerStep.of_same ⟨rfl, rfl⟩ (refuseRequest_step _ _ _ _ _ _)
      · split
        · exact .refl m
        · split
          · exact .refl m
          · exact .refl m

/-- Checked server admission allocates at most one fresh ID; a capacity drop allocates none. -/
theorem serverAdmitChecked_step (m : ProfileSystem) (req : ServerRequest) (send : Bool) :
    AnswerStep m (serverAdmitChecked m req send).2 := by
  unfold serverAdmitChecked
  split
  · exact .refl m
  · exact serverAdmit_step m req send

/-- Handler completion allocates at most one fresh ID. -/
theorem serverComplete_step (m : ProfileSystem) (result : Finish) (send : Bool) :
    AnswerStep m (serverComplete m result send) := by
  unfold serverComplete
  split
  · exact .refl m
  · dsimp only
    split
    · exact .refl m
    · exact AnswerStep.of_same ⟨rfl, rfl⟩ (addAnswer_step _ _)

/-- Clock-failure expiry leaves the answer history alone. -/
theorem expireIndex_same (m : ProfileSystem) (i : Bool) :
    (expireIndexOnClockFailure m i).serverAnswers = m.serverAnswers ∧
      (expireIndexOnClockFailure m i).answerNext = m.answerNext := by
  unfold expireIndexOnClockFailure
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- Applying the step's clock sample leaves the answer history alone. -/
theorem closeAllDue_same (m : ProfileSystem) (clk : ClockSample) :
    (closeAllDue m clk).serverAnswers = m.serverAnswers ∧
      (closeAllDue m clk).answerNext = m.answerNext := by
  unfold closeAllDue
  cases clk.wall with
  | some w => exact ⟨rfl, rfl⟩
  | none =>
    exact ⟨(expireIndex_same _ true).1.trans (expireIndex_same _ false).1,
      (expireIndex_same _ true).2.trans (expireIndex_same _ false).2⟩

/-- Client arrivals leave the server answer history alone. -/
theorem deliverIngress_same (m : ProfileSystem) (i : Bool) (g : Nat) (ev : ArrivalEvidence) :
    (deliverIngress m i g ev).serverAnswers = m.serverAnswers ∧
      (deliverIngress m i g ev).answerNext = m.answerNext := by
  simp only [deliverIngress]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp [recordClient]

/-- Every external event is a step. -/
theorem stepProfile_step (m : ProfileSystem) (clk : ClockSample) (e : ProfileEvent) :
    AnswerStep m (stepProfile m clk e) := by
  have base := closeAllDue_same m (clk.normalize m.monoNow)
  unfold stepProfile
  generalize closeAllDue m (clk.normalize m.monoNow) = t at base
  apply AnswerStep.of_same base
  cases e with
  | returnFrame => exact .refl t
  | invoke =>
    dsimp only
    split
    · exact .refl t
    · split <;> exact .refl t
  | act i g a =>
    dsimp only
    split
    · exact .refl t
    · exact .refl t
  | closeDue => exact .refl t
  | register =>
    dsimp only
    split
    · exact .refl t
    · split <;> exact .refl t
  | serverAdmit req send => exact serverAdmitChecked_step t req send
  | serverComplete res send => exact serverComplete_step t res send
  | deliver i g ev =>
    have := deliverIngress_same t i g ev
    exact Or.inl this

/-- Every external event preserves fresh response IDs. -/
theorem stepProfile_fresh (m : ProfileSystem) (clk : ClockSample) (e : ProfileEvent)
    (f : AnswerIdsFresh m) : AnswerIdsFresh (stepProfile m clk e) :=
  (stepProfile_step m clk e).fresh f

/-- The empty system has issued no response. -/
theorem empty_fresh : AnswerIdsFresh {} := ⟨List.nodup_nil, by simp⟩

/-- Folding fresh-preserving events preserves fresh response IDs. -/
theorem foldl_fresh {α : Type} (f : ProfileSystem → α → ProfileSystem)
    (hf : ∀ m x, AnswerIdsFresh m → AnswerIdsFresh (f m x)) :
    ∀ (xs : List α) (m : ProfileSystem), AnswerIdsFresh m → AnswerIdsFresh (xs.foldl f m)
  | [], _, h => h
  | x :: xs, m, h => foldl_fresh f hf xs _ (hf m x h)

/-- Every finite trace from the empty system has fresh response IDs. -/
theorem runProfile_fresh (es : List (ClockSample × ProfileEvent)) :
    AnswerIdsFresh (runProfile es) :=
  foldl_fresh _ (fun m e h => stepProfile_fresh m e.1 e.2 h) es {} empty_fresh

/-- An instant preserves fresh response IDs. -/
theorem stepInstant_fresh (m : ProfileSystem) (clk : ClockSample) (es : List ProfileEvent)
    (f : AnswerIdsFresh m) : AnswerIdsFresh (stepInstant m clk es) := by
  unfold stepInstant
  split
  · exact stepProfile_fresh _ _ _ f
  · exact foldl_fresh _ (fun m e h => stepProfile_fresh m clk e h) es m f

/-- Every finite instant trace has fresh response IDs. -/
theorem runProfileInstants_fresh (is : List (ClockSample × List ProfileEvent)) :
    AnswerIdsFresh (runProfileInstants is) :=
  foldl_fresh _ (fun m e h => stepInstant_fresh m e.1 e.2 h) is {} empty_fresh

/-- Every reachable trace gives distinct server emissions distinct response IDs
(`dsn~up-attributes-id~3`). -/
theorem runProfile_answer_ids_unique (es : List (ClockSample × ProfileEvent)) :
    ((runProfile es).serverAnswers.map (·.response.id)).Nodup :=
  (runProfile_fresh es).1

/-! ## Response route setup -/

open UPProtocol.Profile.Wires.Native in
/-- The response composition check is the full native profile setup on the exact context,
agreement and 48-byte header. -/
theorem setupIssue_eq_setupNativeProfile (a : UPProtocol.Wires.Native.Agreement)
    (ctx : ProfileContext) (h : UPProtocol.Wires.Native.setup a 48 = none) :
    (Composition.native a ctx h).setupIssue = setupNativeProfile ctx a 48 := by
  simp only [Composition.setupIssue, setupNativeProfile, h]
  cases recordChecks ctx a 48 <;> rfl

open UPProtocol.Profile.Wires.Identity in
/-- With a valid receiving declaration, a native composition whose profile setup fails is
refused at setup under its typed cause, before any request can leave
(`req~ssr-integrity-lower-writer-refused~1`, `req~ssr-e2e-native-identifier-refused~1`). -/
theorem native_setup_refused (name : String) (r : Request) (b : Binding) (p : Protection)
    (iss : UPProtocol.Profile.Wires.Native.ProfileSetupIssue)
    (protectedCall : r.protectedRoute = true) (bound : b.protection = some p)
    (method : p.method = r.method) (kind : p.plan.key.kind = .response)
    (resource : p.plan.key.resource = r.method.resource.toNat) (sink : p.plan.key.sink = none)
    (valid : (validateReceiving ⟨p.role, p.plan⟩).toOption.isSome = true)
    (bad : p.wire.setupIssue = some iss) :
    setupResponseRoute name r b = .error (.nativeSetup iss) := by
  cases hv : validateReceiving ⟨p.role, p.plan⟩ with
  | error e => simp [hv, Except.toOption] at valid
  | ok v =>
    simp [setupResponseRoute, tupleMismatch, protectedCall, bound, method, kind, resource, sink,
      hv, bad, show (UMessageType.response != UMessageType.response) = false from rfl]
    rfl

/-- A setup refusal leaves no request in the slot, so no submission can hand one off. The
slot is closed with `InvalidArgument` and keeps the typed cause for observation. -/
theorem setup_refusal_no_request (tenure id w : Nat) (i : Invocation) (peer : Option PeerTie)
    (b : Binding) (r : Request) (why : LocalFailure) (ok : prepare id w i = .ok r)
    (fail : setupResponseRoute i.localAuthority r b = .error why) :
    let s := beginProfileCall tenure id w i peer b
    s.request = none ∧ !s.sent ∧ s.localFailure = some why ∧
      s.outcome = some (.delivered (ProfileDelivery.ofUCode .invalidArgument)) := by
  simp [beginProfileCall, ok, fail]


/-! ## Retained packet fixtures -/

open UPProtocol.Wires.E2E

private def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def pBare : Uri := { pMeth with host := "" }
private def pInv : Invocation := { method := pMeth, source := pSrc, micros := 10000 }
private def pProtInv : Invocation := { pInv with protectedRoute := true, localAuthority := "b" }
private def pAns : Response :=
  ⟨1, 0, pMeth, pSrc, 10, .cs4, some 0, some [1], none⟩
private def pPlan : Plan :=
  let key : RouteKey := ⟨.response,1,none,.named "b"⟩
  ⟨key,[⟨"server",rawFields pMeth,key,.name "b"⟩],.name "b"⟩
private def pTag : RequestTag := ⟨4,⟨2,3⟩⟩
private def rpcBytes (kind : Kind) (cap bound : Nat) (alloc detail : Bool := false) :
    UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let raw : UPProtocol.Wires.Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  let err := if detail then some raw else none
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    ⟨none,[(0xf001,⟨0xf002,2,1,err.map (·.grammarId),none⟩)]⟩
  ⟨UPProtocol.Wires.Serialized.bytesContract raw,dep,0xf001,kind,cap,bound,
    err,none,⟨dep,[(0xf001,cap)],[]⟩⟩
private def pWire : Composition := .serialized (rpcBytes .response 64 64)
private def pCfg : Protection := ⟨pMeth,"client",pPlan,⟨952193790,[952193790]⟩,pTag,pWire⟩
private def pBinding : Binding := { protection := some pCfg }
private def pBase (i : Invocation) (peer : Option PeerTie := none)
    (binding : Binding := pBinding) : ProfileSystem :=
  runProfile [(.both 100, .invoke false i peer binding), (.both 100, .act false 0 (.submit .ok))]
private def withCRC (head body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  head ++ UPProtocol.Wires.writeBE 8 (crc (head ++ body)).toNat ++ body
private def pReply (row status kind : Nat) (body : UPProtocol.Wires.Bytes)
    (tag : RequestTag := pTag) (server : Nat := 952193790) : UPProtocol.Wires.Bytes :=
  let be := UPProtocol.Wires.writeBE
  withCRC (be 4 server ++ be 4 (48 + body.length) ++ be 6 tag.sent.counter ++
    be 10 tag.sent.incarnation ++ be 4 tag.client ++ [3] ++ be 1 row ++ be 2 status ++
    be 1 kind ++ List.replicate 7 0) body
private def pEv (response : Response) (packet : UPProtocol.Wires.Bytes) : ArrivalEvidence :=
  { response, responseCreatedAt := 101, outer := some (.serialized 0xf001 packet true) }
private def pAbsent (code : RawCode) : ArrivalEvidence :=
  { response := { pAns with code := some code, body := none }, responseCreatedAt := 101,
    outer := none }
private def pAborted : Response := { pAns with code := some 10, body := none }
private def pAdv (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 3 10 k [])
private def pFinal (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 2 10 k [])
private def pOk : ArrivalEvidence := pEv pAns (pReply 0 0 0 [1])
private def pPlain : ArrivalEvidence :=
  { response := pAns, responseCreatedAt := 101, outer := some (.serialized 0 [1] true) }
private def pAll : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots false).bind ProfileSlot.outcome
private def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)
private def pExpired : Option ProfileEnd :=
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
private def sendTo (m : ProfileSystem) (e : ArrivalEvidence) (w : Nat := 102) : ProfileSystem :=
  stepProfile m (.both w) (.deliver false 0 e)

#guard pOutcome (sendTo (pBase pProtInv) pOk) == pDelivOk

set_option maxRecDepth 6000 in
/-- CRC-checked response completes the call. -/
theorem checked_packet_success : pOutcome (sendTo (pBase pProtInv) pOk) = pDelivOk := by
  decide +kernel

section PacketTraces
set_option maxRecDepth 6000

/-- All six timer orderings plus a split batch on one pending no-peer call. -/
theorem deadline_equality_all_orders :
    let s1 := pBase pProtInv
    let c := ClockSample.both 110
    let timer : ProfileEvent := .act false 0 .closeDeadline
    let ok : ProfileEvent := .deliver false 0 pOk
    let empty := stepInstant s1 c []
    let timersOnly := stepInstant s1 c [.closeDue, timer]
    let refused := stepInstant s1 c [timer, .deliver false 0 (pAbsent 0), .closeDue]
    let advisory := stepInstant s1 c [.closeDue, .deliver false 0 (pAdv 3), timer]
    let cancel := stepInstant s1 c [.closeDue, timer, .act false 0 (.abandon {})]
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
    (advisory.slots false).bind ProfileSlot.lastAdvisory = some 3 ∧
    pOutcome cancel = some .abandoned ∧
    pOutcome o1 = pDelivOk ∧ pOutcome o2 = pDelivOk ∧ pOutcome o3 = pDelivOk ∧
    pOutcome o4 = pDelivOk ∧ pOutcome o5 = pDelivOk ∧ pOutcome o6 = pDelivOk ∧
    pOutcome splitBatch = pDelivOk ∧
    (o1.slots false).bind ProfileSlot.logicalClosedAt = some 110 ∧
    pOutcome after = pExpired ∧
    (after.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (after.slots false).bind ProfileSlot.timeoutDiag = some .deadline := by decide +kernel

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
    let recovered := stepProfile rollFail (ClockSample.both 106) (.deliver false 0 pOk)
    let failedRead := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let wallAdjust := stepProfile (stepProfile s1 (ClockSample.both 105)
      (.deliver false 0 (pAbsent 14))) ⟨some 106, some 102⟩ (.deliver false 0 pOk)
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
    pOutcome dueClosed = pExpired := by decide +kernel

/-- A failed clock still serves the caller: after a clock-failure expiry, observe
with a still-unreadable wall serves the committed result (no observation time); cleanup and
lease drop with unreadable wall make the slot reusable. After a good-sample success, observation
and cleanup, a lease drop with a failed sample frees the lease. A concurrent failed deadline read
is ordered before an arrival in the same step: the call expires and the arrival counts as late,
with no frame refusal. -/
theorem clock_failure_still_serves_caller :
    let s1 := pBase pProtInv
    let failed := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let obs := stepProfile failed (ClockSample.wallFailed 106) (.act false 0 .observe)
    let cleaned := stepProfile obs (ClockSample.wallFailed 107) (.act false 0 (.cleanup pAll))
    let dropped := stepProfile cleaned (ClockSample.wallFailed 108) (.act false 0 .dropLease)
    let good := runProfile [(ClockSample.both 100, .invoke false pProtInv none pBinding),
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
    concurrent.ingress.wallClockInvalid = 0 ∧ concurrent.ingress.wireExpired = 0 := by
  decide +kernel

/-- Expiry diagnostic precedence: an advisory followed by an ordinary refusal and
then a failed clock read names the advisory, with cause `clockReadFailed`; the same history
expiring strictly after `D` names the same advisory. With only an ordinary refusal, a failed read
names that refusal; with no history, expiry alone. -/
theorem expiry_diagnostic_precedence_trace :
    let s1 := pBase pProtInv
    let hist := stepProfile (stepProfile s1 (ClockSample.both 102) (.deliver false 0 (pAdv 5)))
      (ClockSample.both 103) (.deliver false 0 (pAbsent 16))
    let viaClock := stepProfile hist (ClockSample.wallFailed 104) .closeDue
    let viaDeadline := stepProfile hist (ClockSample.both 111) .closeDue
    let ordOnly := stepProfile (stepProfile s1 (ClockSample.both 102)
      (.deliver false 0 (pAbsent 16))) (ClockSample.wallFailed 104) .closeDue
    let bare := stepProfile s1 (ClockSample.wallFailed 104) .closeDue
    (viaClock.slots false).bind ProfileSlot.timeoutDiag = some (.verifiedAdvisory 5) ∧
    (viaClock.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    (viaDeadline.slots false).bind ProfileSlot.timeoutDiag = some (.verifiedAdvisory 5) ∧
    (viaDeadline.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (ordOnly.slots false).bind ProfileSlot.timeoutDiag =
      some (.ordinaryRefusal (.unprotected 16)) ∧
    (bare.slots false).bind ProfileSlot.timeoutDiag = some .deadline := by decide +kernel

/-- Owner release follows use state: a cleanup naming all owners ready on a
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
    (reuse.slots false).map slotAvailable = some true := by decide +kernel

end PacketTraces
section MoreTraces
set_option maxRecDepth 6000

private def peer : PeerTie := ⟨pMeth,7⟩
private def pMember : Binding :=
  let decl : Relation := ⟨"server",rawFields pBare,pPlan.key,.name "b"⟩
  { pBinding with protection := some { pCfg with plan := { pPlan with senders := [decl] } } }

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
    (afterWrong.slots false).bind ProfileSlot.lastOrdinary = none ∧
    afterWrong.ingress.peerTieMismatch = 1 ∧ afterId.ingress.peerTieMismatch = 1 ∧
    afterId.ingress.totalClientRefusals = 1 ∧
    (afterId.slots false).bind ProfileSlot.lastOrdinary = none ∧
    (afterDue.slots false).bind ProfileSlot.timeoutDiag = some .deadline ∧
    pOutcome (sendTo tied good) = pDelivOk := by decide +kernel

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
    (mismatch.slots false).bind ProfileSlot.lastOrdinary = none ∧
    fail.ingress.undeclaredSource = 1 ∧ fail.ingress.totalClientRefusals = 1 ∧
    fail.ingress.wallClockInvalid = 0 ∧
    (fail.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .membership) ∧
    fail.returns.charged = [(0,.client pMeth 1)] ∧ returned.returns.charged = [] ∧
    returned.returns.released = [(0,.client pMeth 1)] := by decide +kernel

/-- The age clock can fail independently. The deadline clock still applies to TTL-zero copies. -/
theorem zero_ttl_and_single_header_ttl :
    let base := pBase pInv
    let z := { pPlain with response := { pAns with ttl := 0 }, ageRead := .separate none }
    let old := sendTo base { pPlain with responseCreatedAt := 90 }
    let dead := stepProfile base (.wallFailed 102) (.deliver false 0 z)
    let refused := sendTo base { z with outer := some (.serialized 0 [] false) }
    pOutcome (sendTo base z) = pDelivOk ∧ pOutcome old = none ∧ old.ingress.wireExpired = 1 ∧
    (old.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .wireExpired) ∧
    pOutcome dead = pExpired ∧ dead.ingress.deadlineClockFailures = 1 ∧
    dead.ingress.lateResponses = 1 ∧ dead.ingress.wireExpired = 0 ∧
    refused.ingress.wireCorrupt = 1 ∧ refused.ingress.wireExpired = 0 := by decide +kernel

/-- Failure of the age sample refuses the frame and leaves a later copy eligible. -/
theorem separate_age_read_reachable :
    let failed := sendTo (pBase pProtInv) { pOk with ageRead := .separate none }
    pOutcome failed = none ∧ failed.ingress.wallClockInvalid = 1 ∧
    failed.ingress.deadlineClockFailures = 0 ∧
    (failed.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .wallClockInvalid) ∧
    pOutcome (sendTo failed pOk 103) = pDelivOk := by decide +kernel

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
    (noHeader.slots false).bind ProfileSlot.lastOrdinary = some (.unprotected 0) := by
  decide +kernel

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
        ((m.slots false).bind ProfileSlot.lastAdvisory).isNone) = true ∧
    pOutcome (sendTo base (pFinal 7)) =
      some (.delivered { code := 10, finalRefusalKind := some 7 }) ∧
    pOutcome (sendTo (pBase pInv) st17) = some (.delivered { code := 17, bytes := some [1] }) := by
  decide +kernel

private def diagnostic (d : ReceivedStatus) : ArrivalEvidence :=
  let bs := UPProtocol.Wires.Protobuf.status d.toBasics
  pEv { pAns with code := some 3, body := some bs, parsed := some d }
    (pReply 1 3 0 (bs.map UInt8.toBitVec))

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
    ((sendTo base { (pAdv 3) with outer := none }).slots false).bind
      ProfileSlot.lastAdvisory = none := by decide +kernel

/-- Two caller outputs survive subsequent refusal and expiry. -/
theorem advisories_and_observation :
    let m := stepInstant (pBase pProtInv) (.both 103)
      [.deliver false 0 (pAdv 3), .act false 0 .observe, .deliver false 0 (pAdv 5),
        .act false 0 .observe, .deliver false 0 (pAbsent 16)]
    let seen := stepProfile m (.both 111) (.act false 0 .observe)
    let failed := stepProfile m (.wallFailed 104) (.act false 0 .observe)
    pOutcome m = none ∧
    (m.slots false).map ProfileSlot.advisories =
      some [(.outOfWindow,pAborted),(.contended,pAborted)] ∧
    (seen.slots false).bind ProfileSlot.observed =
      some (ProfileDelivery.ofUCode .deadlineExceeded) ∧
    (seen.slots false).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.verifiedAdvisory 5)) ∧
    (failed.slots false).bind ProfileSlot.observedReason =
      some (.expiry .clockReadFailed (.verifiedAdvisory 5)) := by decide +kernel

/-- Exact zero applies to this handoff only. Peer loss and zero reports commit named errors.
Reports for earlier generations and substitutes are inert. -/
theorem reports_and_peer_loss :
    let exactBase := pBase pProtInv (some peer) { pBinding with exactReceivers := true }
    let ordinary := pBase pProtInv (some peer)
    let report := fun m gen event => stepProfile m (.both 103) (.act false gen (.report event))
    let absent := report exactBase 0 (.exact 0 0)
    let lost := report ordinary 0 (.peerFailure peer)
    let during := sendTo ordinary { (pAbsent 10) with
      peer := some peer
      lostDuringCheck := some peer }
    let ok := { pOk with peer := some peer }
    let seen := stepProfile absent (.both 104) (.act false 0 .observe)
    let keep := report (sendTo exactBase ok) 0 (.exact 0 0)
    (seen.slots false).bind ProfileSlot.observedReason = some (.localFailure .noServer) ∧
    (seen.slots false).bind ProfileSlot.observed = some (ProfileDelivery.ofUCode .unavailable) ∧
    (lost.slots false).bind ProfileSlot.localFailure = some .peerLost ∧
    (during.slots false).bind ProfileSlot.localFailure = some .peerLost ∧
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
    ((report ordinary 0 (.restart ⟨pMeth,8⟩)).slots false).bind ProfileSlot.localFailure =
      some .peerLost ∧
    pOutcome (report ordinary 0 (.peerFailure ⟨pMeth,8⟩)) = none := by decide +kernel

/-- TTL zero, method validation and rounded range failure remain distinct before traffic. -/
theorem named_validation_failure :
    let check := fun inv => stepProfile (pBase inv) (.both 101) (.act false 0 .observe)
    let zero := check { pInv with micros := 0 }
    let bad := check { pInv with method := pSrc }
    let large := check { pInv with micros := 4294967295001 }
    let small := check { pInv with micros := 1 }
    (zero.slots false).bind ProfileSlot.observed = some (ProfileDelivery.ofUCode .invalidArgument) ∧
    (zero.slots false).bind ProfileSlot.observedReason = some (.localFailure .zeroTtl) ∧
    (bad.slots false).bind ProfileSlot.observedReason = some (.localFailure .method) ∧
    (large.slots false).bind ProfileSlot.observedReason = some (.localFailure .ttlRange) ∧
    zero.traffic = [] ∧ bad.traffic = [] ∧ large.traffic = [] ∧
    small.traffic.map Request.ttl = [1] := by decide +kernel

/-- At equality the earlier of abandonment and acceptance wins. Both abandon actions
consume the lease. Only a completed return pass and an ended call permit reuse. -/
theorem competing_terminal_orders :
    let m := pBase pProtInv
    let abandon := ProfileEvent.act false 0 (.abandon pAll)
    let accept := ProfileEvent.deliver false 0 pOk
    let a := stepInstant m (.both 110) [abandon,accept]
    let b := stepInstant m (.both 110) [accept,abandon]
    let later := stepProfile b (.both 111) (.invoke false pInv)
    pOutcome a = some .abandoned ∧ a.ingress.lateResponses = 1 ∧
    pOutcome b = pDelivOk ∧ (a.slots false).map slotAvailable = some true ∧
    (b.slots false).map slotAvailable = some true ∧ later.next = 2 := by decide +kernel

/-- Single entry and unified ledger: every arrival enters through `deliver` -> `deliverIngress`,
and each refusal debits exactly its own cause, flat and route-keyed. -/
theorem single_entry_and_unified_ledger :
    let s0 := pBase pProtInv
    let lateSys := stepProfile s0 (ClockSample.both 111) .closeDue
    let afterLate := stepProfile lateSys (ClockSample.both 112) (.deliver false 0 pOk)
    let unprotSys := stepProfile s0 (ClockSample.both 102)
      (.deliver false 0 (pAbsent 16))
    let unrelEv : ArrivalEvidence :=
      { response := { pAns with reqid := 99 }, responseCreatedAt := 101,
        outer := pOk.outer }
    let unrelSys := stepProfile s0 (ClockSample.both 102) (.deliver false 0 unrelEv)
    afterLate.ingress.lateResponses = 1 ∧
    afterLate.ingress.totalClientRefusals = 1 ∧
    afterLate.routeFaults pMeth (.client .late) = 1 ∧
    afterLate.routeFaults pMeth (.client .unprotected) = 0 ∧
    unprotSys.ingress.unprotectedResponses = 1 ∧
    unprotSys.ingress.totalClientRefusals = 1 ∧
    unprotSys.routeFaults pMeth (.client .unprotected) = 1 ∧
    unrelSys.ingress.unrelatedResponses = 1 ∧
    unrelSys.ingress.totalClientRefusals = 1 := by decide +kernel

/-- Saturating route-keyed fault observation: with an exact ghost total already at
`2^32 − 1`, a further late response raises the exact total to `2^32` while the observed counter
stays at `2^32 − 1`; below the ceiling an increment is observed. -/
theorem fault_observation_saturates :
    let s0 := stepProfile (pBase pProtInv) (ClockSample.both 111) .closeDue
    let full := { s0 with routeFaults := fun _ _ => faultCeiling }
    let afterFull := stepProfile full (ClockSample.both 112) (.deliver false 0 pOk)
    let afterLow := stepProfile s0 (ClockSample.both 112) (.deliver false 0 pOk)
    afterFull.routeFaults pMeth (.client .late) = 2 ^ 32 ∧
    faultObservation afterFull pMeth (.client .late) = 2 ^ 32 - 1 ∧
    faultObservation afterLow pMeth (.client .late) = 1 := by decide +kernel

/-- Empty-instant regression: `stepInstant _ clk []` keeps a pending call at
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
  refine ⟨?_, ?_, ?_, ?_, ?_,
    by simpa [stepInstant] using closeAllDue_idem _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simpa [stepInstant] using closeAllDue_idem _ _,
    ?_, ?_⟩ <;> decide +kernel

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

/-- Each pending call expires once. Recovery and repeated failures cannot double count. -/
theorem two_pending_failed_read :
    let start := stepInstant {} (.both 100) [.invoke false pInv,.invoke true pInv]
    let failed := stepInstant start (.wallFailed 101) [.closeDue,.closeDue]
    let again := stepProfile failed (.wallFailed 102) .closeDue
    pOutcome again = pExpired ∧ (again.slots true).bind ProfileSlot.outcome = pExpired ∧
    again.ingress.deadlineClockFailures = 2 ∧ again.ingress.totalClientRefusals = 0 ∧
    again.routeFaults pMeth .deadlineClockFailure = 2 := by decide +kernel

/-- A valid-looking copy cannot start an unsent or reused tenure. -/
theorem transfer_boundary :
    let openCall := stepProfile {} (.both 100) (.invoke false pProtInv none pBinding)
    let before := sendTo openCall pOk
    let pre := stepProfile before (.both 103) (.act false 0 (.submit .ok))
    let win := sendTo pre pOk 104
    let next := stepInstant win (.both 105) [.act false 0 (.abandon pAll), .invoke false pInv]
    let late := sendTo next pOk 106
    before.ingress.preSendResponses = 1 ∧ pOutcome before = none ∧
    pOutcome win = pDelivOk ∧ late.ingress.lateResponses = 1 ∧ pOutcome late = none ∧
    (late.slots false).bind ProfileSlot.lastOrdinary = none := by decide +kernel

end MoreTraces

section ServerTraces
set_option maxRecDepth 9000

open UPProtocol.Wires

/-- The server never makes a native decision at decode. Even a free sender cannot reach
replay with incomplete Value evidence. The statement quantifies over held slots as well. -/
theorem native_evidence_before_wire (x : ServerWire) (src : Uri) (f : Native.Frame)
    (a : Native.Agreement) (ctx : UPProtocol.Profile.Wires.Native.ProfileContext)
    (setup : Native.setup a 48 = none) (hw : x.wire = .native a ctx setup)
    (ev : UPProtocol.Profile.Wires.Native.ValueEvidence) (incomplete : ev.complete = false) :
    (serverPreflight x src (.native f ev) = some .nativeShape ∨
     serverPreflight x src (.native f ev) = some .nativeAgreement) ∧
    serverDecodeCheck (.native f ev) = ⟨.admitted, none, .silent⟩ := by
  refine ⟨?_,rfl⟩
  simp only [serverPreflight,hw,incomplete]
  split
  · exact Or.inl rfl
  · cases nativePreflight ctx a f setup false with
    | ok b => exact Or.inl rfl
    | error e => cases e <;> simp

/-- For a protected receiver the event cannot select replay state or policy. Even a
missing request-side projection cannot turn this into a plain arrival. -/
theorem live_snapshot_independent (rx : Receiver) (req : ServerRequest) (wall : Option Nat)
    (plain : PlainWire) (x : Option ServerWire) :
    screenServer wall (some rx) plain { req with protection := x } =
      screenServer wall (some rx) plain req := by
  cases req
  rfl

open UPProtocol.Profile.Wires.Sender in
/-- The checked, current duplicate row fixes the decision and tag for any caller projection.
It can neither dispatch again nor yield a final decision. -/
theorem current_duplicate_advisory (rx : Receiver) (req : ServerRequest) (n : Numbers)
    (p : Payload) (input : RequestInput) (tag : UPProtocol.Profile.Wires.Sender.RequestTag
      rx.responder) (obs : rx.codec.input req.source p = some input)
    (checked : checkRequest rx.responder rx.current input = some tag)
    (same : tag.val = p.bytes) (row : tag.required = some ⟨3,.aborted,2⟩) :
    let q := screenWire rx req n p
    q.decision = ⟨.wireRefused (.refused .advisory .repeated), some (.wireKind .repeated),
      .wireRefusal .advisory .repeated⟩ ∧
    q.saved.tag = some ⟨field p.bytes 0 4,stamp p.bytes⟩ := by
  simp [screenWire,obs,checked,same,row,mandated,matchesRow,RefusalKind.ofNat?,
    RefusalKind.toNat, show (UCode.aborted == UCode.aborted) = true by decide]

/-- Each mandatory control reaches the response list exactly once even at capacity, after
return submission. The handler's caller-supplied snapshot contributes no authorization. -/
theorem serverAdmit_wire_exact (m : ProfileSystem) (req : ServerRequest) (k : ResultType)
    (send : Bool) (cls : RefusalClass) (kind : RefusalKind) (saved : ReplyState)
    (next : Option Receiver) (matched : m.method = some (req.method,k))
    (screen : screenServer m.wallNow m.receiver m.plain req =
      ⟨⟨.wireRefused (.refused cls kind), some (.wireKind kind), .wireRefusal cls kind⟩,
        saved,next⟩)
    (method : saved.method = req.method) (ident : saved.reqId = req.id) :
    let result := (serverAdmit m req send).2
    result.dispatched = m.dispatched ∧ result.handler = m.handler ∧
    result.answerNext = m.answerIndex req.id + 1 ∧
    result.serverAnswers = m.serverAnswers ++
      [⟨⟨m.answerFor req.id,req.id,req.method,saved.destination,saved.ttl,saved.priority,
        some (RawCode.ofUCode .aborted),none,none⟩,saved.tag,some (cls,kind),send,
        some m.returns.next⟩] := by
  cases send <;>
    simp [serverAdmit,matched,screen,refuseRequest,emitReply,Returns.submit,ident,method,
      addAnswer,ProfileSystem.answerFor,ProfileSystem.answerIndex,ProfileSystem.freshAnswerId]

private def layout : Native.Identity := ⟨"value",16,8,.scalar .u64 2 16,"abi",true⟩
private def agreement : Native.Agreement :=
  { route := "method", expected := layout, built := layout, encoding := 0xf002
    release := some ⟨layout,0xf002,[⟨0,16⟩],"e2e-native-v1"⟩
    peerGeneration := 7, deployment := ⟨some 0xf002,[]⟩
    path := .direct ⟨some 2,2,false,2⟩, copyService := none }
private theorem agreement_ok : Native.setup agreement 48 = none := by
  simp (disch := decide) [Native.setup, Native.setupFor, agreement, layout, Native.extent,
    Native.offset, Native.flatten, guard, Native.completeFor, Native.NativeProfile.v1,
    Native.width, Native.readable,
    List.mergeSort_of_pairwise, ite_eq_left, Native.supportedHeader, Native.eligiblePath,
    Native.Trust.eligible] <;> decide

private def context19 : UPProtocol.Profile.Wires.Native.ProfileContext :=
  { record := ⟨UPProtocol.Profile.Wires.Native.profileName,0xf002,some 0xf002⟩
    domain := .rustOnly, ports := ⟨2,some 2,2,some .oneWay,false⟩, addressLimit := 4096
    peerWriter := some ⟨layout,7,none⟩ }
private def completeChecks : UPProtocol.Profile.Wires.Native.ValueEvidence :=
  ⟨true,true,true,true,true,true⟩
private def image (src : Uri) (bs : UPProtocol.Wires.Bytes) (writer : Bool)
    (checks : UPProtocol.Profile.Wires.Native.ValueEvidence := completeChecks) : Payload :=
  .native
    { packet := ⟨bs,rawFields src,some 0,0xf002,true⟩, base := 8, capacity := 64
      writer := if writer then some { identity := layout, generation := 7 } else none
      generation := 7, initialized := bs.length, exclusive := true, records := .owned } checks
private def nativeCall : ProfileSystem :=
  let cfg := { pCfg with wire := .native agreement context19 agreement_ok }
  pBase pProtInv none { protection := some cfg }
private def valueBody : UPProtocol.Wires.Bytes := List.replicate 16 1
private def nativeEv (p : Payload) : ArrivalEvidence :=
  { pOk with
    response := { pAns with body := some (innerBytes valueBody) }
    outer := some p }

/-- RN9. At H=48, A=8, N=16 the two permitted extents are 48 and 64.
The first failed check on each copy wins its debit. Expiry reports the second failure. -/
theorem shape_agreement_then_expiry :
    let first := sendTo nativeCall (nativeEv (image pMeth (List.replicate 56 0) false))
    let next := sendTo first (nativeEv (image pMeth (List.replicate 64 0) false)) 103
    let seen := stepProfile next (.both 111) (.act false 0 .observe)
    (first.slots false).bind ProfileSlot.lastOrdinary = some (.payload (.native .shape)) ∧
    next.ingress.nativeShape = 1 ∧ next.ingress.nativeAgreement = 1 ∧
    next.routeFaults pMeth (.client .nativeShape) = 1 ∧
    next.routeFaults pMeth (.client .nativeAgreement) = 1 ∧
    next.ingress.totalClientRefusals = 2 ∧ next.ingress.wireCorrupt = 0 ∧
    next.ingress.unprotectedResponses = 0 ∧ pOutcome next = none ∧
    (seen.slots false).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload (.native .agreement)))) := by
  decide +kernel

/-- The missing Value check is post-wire and counts as shape, never E2E. -/
theorem unchecked_value_stays_open :
    let bytes := pReply 0 0 0 valueBody
    let failed := sendTo nativeCall (nativeEv (image pMeth bytes true {}))
    let success := sendTo failed (nativeEv (image pMeth bytes true)) 103
    pOutcome failed = none ∧ failed.ingress.nativeShape = 1 ∧
    failed.ingress.totalClientRefusals = 1 ∧
    (failed.slots false).bind ProfileSlot.lastOrdinary = some (.payload (.native .unchecked)) ∧
    pOutcome success = some (.delivered { code := 0, bytes := some (innerBytes valueBody) }) := by
  decide +kernel

private def rKey : RouteKey := ⟨.request,1,some (rawFields pMeth),.explicitNone⟩
private def rId : Nat := 2432509981
private def altId : Nat := 3237291388
private def rTag : RequestTag := ⟨rId,⟨2,3⟩⟩
private def serialCodec : RequestCodec :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none,[(0xf001,⟨0xf002,2,1,none,none⟩)]⟩
  .serialized ⟨Serialized.bytesContract ⟨.raw,0xf002,1,false,true⟩,dep,0xf001,.request,64,64,
      none,none,⟨dep,[(0xf001,64)],[]⟩⟩
private def nativeCodec : RequestCodec := .native agreement context19 agreement_ok
private def startReceiver (wire : RequestCodec) (strict : Bool) : Option Receiver := do
  let dest := rawFields pMeth
  let other := rawFields { pSrc with host := "alternate" }
  let plan : Plan := ⟨rKey,[⟨"client",rawFields pSrc,rKey,.unconfigured⟩,
    ⟨"other",other,rKey,.unconfigured⟩],.unconfigured⟩
  let role : UPProtocol.Profile.Wires.Sender.SendingRole :=
    ⟨"server",⟨.response,1,none,.explicitNone⟩,dest,.unconfigured⟩
  let t ← (UPProtocol.Profile.Wires.Rpc.rustTable plan
    (fun _ => if strict then .counter else .nonIncreasing)
    ⟨.asil,.e2e,if strict then .locked else .off⟩ (fun _ => ⟨2,by decide,by decide⟩)).toOption
  let r ← (UPProtocol.Profile.Wires.Sender.openBoundResponder role none).toOption
  return ⟨r,t,wire⟩
private def preparedReceiver (rx : Receiver) (older held : Bool) : Receiver :=
  let t := rx.current
  let s : Stamp := ⟨3,4⟩
  let start := if older then UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.transact t.table rId s).table (.step rId s t.checked) else t
  let lock := UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.acquire start.table rId s).table (.lock rId s start.checked)
  { rx with current := if held then lock else start }
private def server (kind : ResultType := .record) (wire : RequestCodec := serialCodec)
    (strict : Bool := true) (older held : Bool := false) : ProfileSystem :=
  let rx := (startReceiver wire strict).map (preparedReceiver · older held)
  stepProfile { receiver := rx } (.both 100) (.register pMeth kind)
private def plainServer (wire : PlainWire := .serialized 0) : ProfileSystem :=
  stepProfile { plain := wire } (.both 100) (.register pMeth .record)
private def policy : Replay.Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩
private def xWire : ServerWire :=
  ⟨.serialized (rpcBytes .request 64 64 true),⟨rId,[rId,altId]⟩,policy,.init,none,none,none⟩
private def xNative : ServerWire := { xWire with wire := .native agreement context19 agreement_ok }
private def requestBytes (id : Nat) (body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  withCRC (originHeader ⟨BitVec.ofNat 32 id,2,0,3⟩ (BitVec.ofNat 32 (48 + body.length)) true) body
private def requestPayload (id : Nat := rId) (decoded : Bool := true) : Payload :=
  .serialized 0xf001 (requestBytes id [42]) decoded
private def srv : ServerRequest :=
  { id := 0, method := pMeth, source := pSrc, createdAt := 100, ttl := 10
    protection := some xWire, payload := some (requestPayload rId) }
private def plainSrv : ServerRequest :=
  { srv with protection := none, payload := some (.serialized 0 [42] true) }
private def acceptAt (m : ProfileSystem) (req : ServerRequest) (w : Nat := 105)
    (send : Bool := true) : ProfileSystem :=
  stepProfile m (.both w) (.serverAdmit req send)

#guard let t := acceptAt (plainServer (.serialized 0)) { plainSrv with id := 1, ttl := 0 }
       let u := acceptAt t { plainSrv with id := 5, ttl := 0 }
       let v := acceptAt u { plainSrv with id := 7 }
       let z := stepProfile v (.both 105) (.serverComplete (.success [42]))
       z.serverAnswers.map (fun a => (a.response.reqid, a.response.id)) ==
         [(1,3), (5,7), (7,9)]

/-- Absence and an undeclared encoding are unprotected on both compositions.
Present zero bytes must reach the applicable shape or header gate. -/
theorem protected_request_empty :
    let ns := { srv with protection := some xNative, payload := some (image pSrc [] false) }
    let ss := { srv with payload := some (.serialized 0xf001 [] true) }
    let serial := stepInstant (server .record) (.both 105)
      [.serverAdmit { srv with payload := none },
       .serverAdmit { srv with payload := plainSrv.payload }, .serverAdmit ss]
    let t := stepInstant { serial with receiver := startReceiver nativeCodec true } (.both 105)
      [.serverAdmit { ns with payload := none },
       .serverAdmit { ns with payload := plainSrv.payload }, .serverAdmit ns]
    t.dispatched = [] ∧ t.serverAnswers = [] ∧ t.ingress.serverUnprotected = 4 ∧
    t.ingress.serverNativeShape = 1 ∧ t.ingress.serverWireCorrupt = 1 ∧
    t.ingress.totalServerRefusals = 6 ∧ t.returns.charged.length = 6 := by decide +kernel

/-- Absent and TTL-zero protected requests remain silent. An admitted handler echoes
the client tag and serializes the declared Empty result to a present zero-length body. -/
theorem ordered_server_admission_and_completion :
    let tr := stepInstant (server .empty) (.both 105)
      [.serverAdmit { srv with payload := none }, .serverAdmit { srv with ttl := 0 } false,
       .serverAdmit { srv with id := 2 }, .serverComplete (.success [3])]
    tr.dispatched = [2] ∧ tr.ingress.serverUnprotected = 1 ∧
    tr.ingress.serverWireRefusals = 0 ∧ tr.ingress.serverZeroTtl = 1 ∧
    tr.ingress.totalServerRefusals = 2 ∧ tr.ingress.serverUnsentAnswers = 0 ∧
    tr.serverAnswers = [⟨⟨1,2,pMeth,pSrc,10,.cs4,some 0,some [],none⟩,
      some rTag,none,true,none⟩] ∧ tr.answerNext = 1 := by decide +kernel

/-- Matched checks precede capacity on both free and occupied handlers. -/
theorem busy_and_free_admission :
    let m := server .record
    let plain := plainServer (.serialized 0)
    let busy := acceptAt m { srv with id := 3 }
    let occupied := acceptAt plain { plainSrv with id := 3 }
    let zero := { plainSrv with id := 7, ttl := 0 }
    let check := fun st pt =>
      let z := acceptAt pt zero
      let expired := acceptAt st srv 111
      let p := acceptAt st { srv with ttl := 0 }
      z.ingress.serverZeroTtl == 1 && z.serverAnswers.map (·.response.code) == [some 3] &&
        expired.ingress.serverExpired == 1 && expired.serverAnswers.isEmpty &&
        p.ingress.serverZeroTtl == 1 && p.serverAnswers.isEmpty
    check m plain = true ∧ check busy occupied = true ∧ (acceptAt m srv).dispatched = [0] ∧
    (acceptAt busy srv).dispatched = [3] ∧
    (acceptAt busy srv).serverAnswers.map ServerAnswer.wireRefusal =
      [some (.advisory,.repeated)] ∧
    (acceptAt occupied plainSrv).dispatched = [3] ∧
    (acceptAt occupied plainSrv).refusals = [.resourceExhausted] ∧
    (acceptAt occupied plainSrv).ingress.totalServerRefusals = 0 := by decide +kernel

/-- Each control uses actual replay history. Contention on an otherwise final older
request is advisory. The occupied-slot test supplies no finality flag. -/
theorem server_refusal_answers_table :
    let expired := acceptAt (server .record) srv 120
    let clock := stepProfile expired (.wallFailed 121) (.serverAdmit srv)
    let first := stepInstant clock (.both 105)
      [.serverAdmit { srv with ttl := 0 }, .serverAdmit { srv with payload := plainSrv.payload },
       .serverAdmit { srv with payload := some (.serialized 0xf001 [] true) },
       .serverAdmit { srv with payload := some (requestPayload altId) }]
    let n := acceptAt (server .record nativeCodec) { srv with
      protection := some xNative, payload := some (image pSrc (List.replicate 56 0) false) }
    let plain := acceptAt (plainServer (.serialized 0)) { plainSrv with ttl := 0 } 105 false
    let tr := stepInstant first (.both 105)
      [.serverAdmit { srv with payload := some (requestPayload 9) },
       .serverAdmit { srv with payload := some (requestPayload rId false) }]
    let stale := acceptAt (server .record serialCodec false true) srv
    let final := acceptAt (server .record serialCodec true true) srv
    let held := acceptAt (server .record serialCodec true true true) srv
    let states := [plain,tr,n,stale,final,held]
    let answers := states.flatMap ProfileSystem.serverAnswers
    states.flatMap ProfileSystem.dispatched = [] ∧
    tr.ingress.serverExpired = 1 ∧ tr.ingress.serverClockInvalid = 1 ∧
    tr.ingress.serverZeroTtl = 1 ∧ plain.ingress.serverZeroTtl = 1 ∧
    tr.ingress.serverUnprotected = 1 ∧ n.ingress.serverNativeShape = 1 ∧
    tr.ingress.serverWireCorrupt = 1 ∧ tr.ingress.serverWireIdentityMismatch = 1 ∧
    tr.ingress.serverWireUndeclaredId = 1 ∧ tr.ingress.serverDecodeRefusals = 1 ∧
    ([stale,final,held].all (fun m => m.ingress.serverWireRefusals == 1)) = true ∧
    (states.map (·.ingress.totalServerRefusals)).sum = 13 ∧
    plain.ingress.serverUnsentAnswers = 1 ∧
    stale.routeFaults pMeth (.server (.wireKind .stale)) = 1 ∧
    answers.map (·.response.code) = [some 3,some 3,some 3,some 10,some 10,some 10] ∧
    answers.map ServerAnswer.sent = [false,true,true,true,true,true] ∧
    answers.map ServerAnswer.wireRefusal =
      [none,none,none,some (.advisory,.stale),some (.final,.older),some (.advisory,.contended)] ∧
    answers.map ServerAnswer.tag =
      [none,some ⟨9,⟨2,3⟩⟩,some rTag,some rTag,some rTag,some rTag] := by decide +kernel

/-- Control on both sides of the age cutoff. Missing and wrongly encoded plain payloads
have independent refusal bins. -/
theorem serverCheck_table_expired_and_fresh_control :
    let req := { plainSrv with payload := none }
    let fresh := acceptAt (plainServer (.serialized 0)) req 110
    let old := acceptAt (plainServer (.serialized 0)) req 111
    let wrong := acceptAt fresh { plainSrv with payload := some (requestPayload rId) }
    old.ingress.serverExpired = 1 ∧ old.serverAnswers = [] ∧ old.dispatched = [] ∧
    fresh.ingress.serverMissingPayload = 1 ∧ wrong.ingress.serverEncoding = 1 ∧
    wrong.ingress.totalServerRefusals = 2 ∧ wrong.serverAnswers.length = 2 := by decide +kernel

/-- Reply construction uses the saved identity and tag after submission. An unsent reply
does not release a charge. Replaying completion cannot release it twice. -/
theorem refusal_owner_and_reply :
    let dst := { pSrc with host := "alternate" }
    let req := { srv with
      id := 17, source := dst, priority := .cs6, ttl := 23
      payload := some (requestPayload altId false) }
    let sent := acceptAt (server .record) req 104 false
    let done := stepInstant sent (.both 106) [.returnFrame 0,.returnFrame 0]
    sent.returns.charged = [(0,.server pMeth 17)] ∧ sent.returns.released = [] ∧
    sent.serverAnswers = [⟨⟨1,17,pMeth,dst,23,.cs6,some 3,none,none⟩,
      some ⟨altId,⟨2,3⟩⟩,none,false,some 0⟩] ∧
    done.serverAnswers = sent.serverAnswers ∧ done.returns.charged = [] ∧
    done.returns.released = [(0,.server pMeth 17)] ∧
    done.ingress.totalServerRefusals = 1 ∧ done.ingress.serverUnsentAnswers = 1 := by
  decide +kernel

/-- Record bytes and a matched handler diagnostic travel through the neutral typed writer. -/
theorem handler_results_preserved :
    let start := acceptAt (server .record) { srv with priority := .cs5, ttl := 24 }
    let ok := serverComplete start (.success [7,9])
    let err : Status := { code := .invalidArgument, message := some "bad" }
    let bad := serverComplete start (.failure err true)
    ok.serverAnswers = [⟨⟨1,0,pMeth,pSrc,24,.cs5,some 0,some [7,9],none⟩,
      some rTag,none,true,none⟩] ∧
    bad.serverAnswers = [⟨⟨1,0,pMeth,pSrc,24,.cs5,some 3,
      err.write? UPProtocol.Wires.Protobuf.statusCodec,
      some err.toReceived⟩,some rTag,none,true,none⟩] := by decide +kernel

open UPProtocol.Profile.Wires.Sender in
private theorem screen_success (rx : Receiver) (req : ServerRequest) (n : Numbers)
    (p : Payload) (input : RequestInput)
    (obs : rx.codec.input req.source p = some input)
    (matchRole : corresponding rx.responder rx.current.table.plan.key = true)
    (verified : screenRequest rx.current input = some (p.bytes,none)) :
    (screenWire rx req n p).decision.cause = none := by
  obtain ⟨tag,ht,hb,hr⟩ : ∃ tag, checkRequest rx.responder rx.current input = some tag ∧
      tag.val = p.bytes ∧ tag.required = none := by
    unfold checkRequest
    rw [dite_eq_left matchRole]
    split
    · rename_i b row h
      rw [verified] at h
      cases h
      exact ⟨_,rfl,rfl,rfl⟩
    · rename_i h
      rw [verified] at h
      cases h
  simp [screenWire,obs,ht,hb,hr,mandated,matchesRow]

private def goodFrame : Native.Frame :=
  let bs := requestBytes rId valueBody
  { packet := ⟨bs,rawFields pSrc,some 0,0xf002,true⟩, base := 8, capacity := 64
    writer := some { identity := layout, generation := 7 }
    generation := 7, initialized := bs.length, exclusive := true, records := .owned }

private def activeNative : Receiver :=
  { (startReceiver nativeCodec true).get (by decide +kernel) with codec := nativeCodec }

open UPProtocol.Profile.Wires.Native UPProtocol.Profile.Wires.Sender in
private theorem native_ok :
    let p := Payload.native goodFrame completeChecks
    let input := RequestInput.native context19 agreement goodFrame (fun _ => true) .stable []
    screenRequest activeNative.current input = some (p.bytes,none) := by
  have enabled : setupNativeProfile context19 agreement 48 = none := by
    rw [setupNativeProfile,agreement_ok]
    decide +kernel
  have kind : activeNative.current.table.plan.key.kind = .request := by decide +kernel
  let p := Payload.native goodFrame completeChecks
  let input := RequestInput.native context19 agreement goodFrame (fun _ => true) .stable []
  have ok : (match screenRequest activeNative.current input with
      | some (bs,none) => bs == p.bytes
      | _ => false) = true := by
    simp only [input,screenRequest,transitionChecked,admitFrameChecked,precheck,ProfileMode.core,
      UPProtocol.Wires.Native.header,kind,ite_true,enabled]
    decide +kernel
  split at ok
  · rename_i bs he
    change screenRequest activeNative.current input = some (p.bytes,none)
    rw [he]
    rw [beq_iff_eq.mp ok]
  · contradiction

private theorem good_native (req : ServerRequest)
    (hsrc : req.source = pSrc) (hm : req.method = pMeth)
    (hp : req.payload = some (.native goodFrame completeChecks)) :
    (screenProtected activeNative req).decision.cause = none := by
  have hrole : activeNative.responder.role.sender = rawFields pMeth := by decide +kernel
  have hn : bindSource activeNative.current.table.plan (rawFields pSrc) =
      .bound ⟨rId,[rId,altId]⟩ := by decide +kernel
  have hpre : serverPreflight (activeNative.snapshot ⟨rId,[rId,altId]⟩)
      pSrc (.native goodFrame completeChecks) = none := by decide +kernel
  have henc : activeNative.codec.composition.encoding =
      (Payload.native goodFrame completeChecks).encoding := by decide +kernel
  have success := screen_success activeNative req ⟨rId,[rId,altId]⟩
    (.native goodFrame completeChecks) _ rfl (by decide +kernel) native_ok
  have hf : req.payload.filter Payload.present = some (.native goodFrame completeChecks) := by
    rw [hp]; rfl
  simp [screenProtected,hsrc,hm,hrole,hn,hf,henc,hpre,success]
/-- An unestablished native writer stops before replay. The same stamp with complete
checks then dispatches from the still-fresh checked table. -/
theorem server_native_agreement :
    let bad := { srv with
      protection := some xNative
      payload := some (image pSrc (requestBytes rId valueBody) false) }
    let good := { bad with payload := some (.native goodFrame completeChecks) }
    let m := acceptAt { method := some (pMeth,.record), receiver := some activeNative } bad
    let accepted := acceptAt m good
    m.ingress.serverNativeAgreement = 1 ∧ m.ingress.totalServerRefusals = 1 ∧
    m.serverAnswers = [] ∧ m.dispatched = [] ∧ accepted.dispatched = [0] := by
  intro bad good m accepted
  have result : m.ingress.serverNativeAgreement = 1 ∧
      m.ingress.totalServerRefusals = 1 ∧ m.serverAnswers = [] ∧ m.dispatched = [] ∧
      m.method = some (pMeth,.record) ∧ m.handler.isSome = false ∧
      m.receiver = some activeNative := by
    have hrole : activeNative.responder.role.sender = rawFields pMeth := by decide +kernel
    have hn : bindSource activeNative.current.table.plan (rawFields pSrc) =
        .bound ⟨rId,[rId,altId]⟩ := by decide +kernel
    have hpre : serverPreflight (activeNative.snapshot ⟨rId,[rId,altId]⟩) pSrc
        (image pSrc (requestBytes rId valueBody) false) = some .nativeAgreement := by
      decide +kernel
    have henc : activeNative.codec.composition.encoding =
        (image pSrc (requestBytes rId valueBody) false).encoding := by decide +kernel
    have hf : bad.payload.filter Payload.present =
        some (image pSrc (requestBytes rId valueBody) false) := rfl
    have hsrc : bad.source = pSrc := rfl
    have hmeth : bad.method = pMeth := rfl
    have hstart : bad.createdAt = 100 := rfl
    have httl : bad.ttl = 10 := rfl
    have hmem : activeNative.admitsSource pSrc = true := by decide +kernel
    simp [m,acceptAt,stepProfile,ClockSample.both,ClockSample.normalize,closeAllDue,
      serverAdmitChecked,capacityDrop,
      serverAdmit,screenServer,requestTimeCheck,hmem,screenProtected,hmeth,hsrc,hstart,httl,
      hrole,hn,hf,henc,hpre,earlyScreen,refuseRequest,IngressCounters.recordServerRefusal,
      IngressCounters.totalServerRefusals, IngressCounters.serverDecodeRefusals]
  obtain ⟨ha,hb,hc,hd,hm,hh,hs⟩ := result
  refine ⟨ha,hb,hc,hd,?_⟩
  have start : good.createdAt = 100 := rfl
  have ttl : good.ttl = 10 := rfl
  have meth : good.method = pMeth := rfl
  have id : good.id = 0 := rfl
  have ok := good_native good rfl rfl rfl
  have src : good.source = pSrc := rfl
  have hmem : activeNative.admitsSource pSrc = true := by decide +kernel
  simp [accepted,acceptAt,stepProfile,ClockSample.both,ClockSample.normalize,closeAllDue,
    serverAdmitChecked,capacityDrop,
    serverAdmit,hm,meth,hs,screenServer,requestTimeCheck,src,hmem,ttl,start,ok,hh,hd,id]

/-- A real checked table before and after the same request. The duplicate's mandated
row is advisory, its exact tag survives handoff, and a crossed snapshot yields no tag. -/
private def checkedDuplicate : Bool :=
  let src := rawFields pSrc
  let dest := rawFields pMeth
  let key : RouteKey := ⟨.request,1,some dest,.explicitNone⟩
  let plan : Plan := ⟨key,[⟨"client",src,key,.unconfigured⟩],.unconfigured⟩
  let role : UPProtocol.Profile.Wires.Sender.SendingRole :=
    ⟨"server",⟨.response,1,none,.explicitNone⟩,dest,.unconfigured⟩
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none,[(0xf001,⟨0xf002,2,1,none,none⟩)]⟩
  let d : Serialized.Composition UPProtocol.Wires.Bytes :=
    ⟨Serialized.bytesContract ⟨.raw,0xf002,1,false,false⟩,dep,0xf001,.request,64,64,
      none,none,⟨dep,[(0xf001,64)],[]⟩⟩
  (UPProtocol.Profile.Wires.Rpc.rustTable plan (fun _ => .counter) ⟨.asil,.e2e,.locked⟩
    (fun _ => ⟨2,by decide,by decide⟩)).toOption.any fun t =>
  (UPProtocol.Profile.Wires.Sender.openBoundResponder role none).toOption.any fun r =>
  let id := (deriveID key src).getD 0
  let bytes := requestBytes id [42]
  let input : UPProtocol.Profile.Wires.Sender.RequestInput :=
    .serialized d ⟨src,bytes,true,true⟩ d.outer true true
  let joined := UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.transact t.table id (stamp bytes)).table (.step id (stamp bytes) t.checked)
  let cell := joined.table.cells id
  let snap : ServerWire :=
    ⟨.serialized d,⟨id,[id]⟩,joined.table.policy id,cell.state,cell.held,
      cell.first,cell.retiredHigh⟩
  let req := { srv with protection := some snap, payload := some (requestPayload id) }
  let m : ProfileSystem := {
    method := some (pMeth,.record)
    receiver := some ⟨r,joined,.serialized d⟩ }
  let tr := acceptAt m req
  (checkedReplyState r t input req (some 105)).isNone &&
    checkedReplyState r joined input req (some 105) == some (saveReply req) &&
    tr.dispatched.isEmpty && tr.serverAnswers.map ServerAnswer.tag == [some ⟨id,⟨2,3⟩⟩] &&
    tr.serverAnswers.map ServerAnswer.wireRefusal == [some (.advisory,.repeated)]

theorem checked_duplicate_advisory : checkedDuplicate = true := by decide +kernel

/-- The declared name and its raw empty-host alias derive the same ID. Only the former
is declared. Neither an old copy nor a failed age read can bypass the membership refusal.
A forged cached number cannot admit an ID outside the plan: it is refused as undeclared. -/
theorem named_only_rejects_raw :
    let base := pBase pProtInv
    let raw := { pOk with rawSource := pBare }
    let refused := fun e =>
      let tr := sendTo base e
      pOutcome tr == none && tr.ingress.undeclaredSource == 1 &&
        tr.ingress.totalClientRefusals == 1 && tr.ingress.wireExpired == 0 &&
        tr.ingress.wallClockInvalid == 0 && tr.routeFaults pMeth (.client .undeclaredSource) == 1
    let forged := { pCfg with numbers := ⟨5,[5]⟩ }
    let crossed := sendTo (pBase pProtInv none { protection := some forged })
      (pEv pAns (pReply 0 0 0 [1] pTag 5))
    bindSource pPlan (rawFields pMeth) = .bound pCfg.numbers ∧
    deriveID pPlan.key (rawFields pBare) = some pCfg.numbers.expected ∧
    bindSource pPlan (rawFields pBare) = .undeclaredSource ∧
    refused raw = true ∧ refused { raw with responseCreatedAt := 1 } = true ∧
    refused { raw with ageRead := .separate none } = true ∧
    crossed.ingress.undeclaredId = 1 ∧ crossed.ingress.identityMismatch = 0 ∧
    pOutcome crossed = none := by decide +kernel

/-- Incomplete preflight evidence is silent even with a damaged CRC or a held sender.
There is one refusal, one owner submission and no competing debit. -/
theorem native_request_before_replay :
    let bad := { completeChecks with addressChecked := false }
    let run := fun held bytes =>
      let p := image pSrc bytes true bad
      let req := { srv with
        protection := some xNative, payload := some p }
      let t := acceptAt (server .record nativeCodec true false held) req
      t.ingress.serverNativeShape == 1 && t.ingress.totalServerRefusals == 1 &&
        t.routeFaults pMeth (.server .nativeShape) == 1 && t.serverAnswers.isEmpty &&
        t.dispatched.isEmpty && t.returns.charged == [(0,.server pMeth 0)]
    let bs := requestBytes rId valueBody
    let damaged := List.replicate 64 0
    run false bs = true ∧ run true bs = true ∧
    run false damaged = true ∧ run true damaged = true := by decide +kernel

/-- Acquired records consume the first 16 bytes. The 64-byte image cannot fit the
64-byte allocation. A valid CRC, broken CRC and a range crossing all stop at shape. -/
theorem native_physical_containment :
    let frame := fun src bs =>
      ({ packet := ⟨bs,rawFields src,some 0,0xf002,true⟩, base := 64, capacity := 64
         writer := some ⟨layout,7,none⟩, generation := 7, initialized := 64, exclusive := true
         records := .acquired 64 ⟨0,4⟩ ⟨4,12⟩ true true rfl (by decide) } : Native.Frame)
    let f := frame pMeth (pReply 0 0 0 valueBody)
    let broken := { f with packet.bytes := List.replicate 64 0 }
    let outside := { f with records := .owned, base := 4040 }
    let tr := sendTo (sendTo (sendTo nativeCall (nativeEv (.native f completeChecks)))
      (nativeEv (.native broken {}))) (nativeEv (.native outside completeChecks))
    let req := { srv with
      protection := some xNative
      payload := some (.native (frame pSrc (requestBytes rId valueBody)) completeChecks) }
    let denied := acceptAt (server .record nativeCodec) req
    tr.ingress.nativeShape = 3 ∧ tr.ingress.totalClientRefusals = 3 ∧ pOutcome tr = none ∧
    denied.ingress.serverNativeShape = 1 ∧ denied.ingress.totalServerRefusals = 1 ∧
    denied.dispatched = [] ∧ denied.serverAnswers = [] := by decide +kernel

/-- A forbidden body with a valid CRC and undeclared ID is corrupt before ID lookup.
That same cause is visible at timeout. -/
theorem serialized_forbidden_body_first :
    let id := pCfg.numbers.expected ^^^ 1
    let bs := pReply 1 3 0 [42] pTag id
    let ev := pEv { pAns with body := none, code := some 3 } bs
    let tr := sendTo (pBase pProtInv) ev
    let seen := stepProfile tr (.both 111) (.act false 0 .observe)
    integrity .response bs [42] true = true ∧ classifyID pCfg.numbers id = some .undeclaredID ∧
    tr.ingress.wireCorrupt = 1 ∧ tr.ingress.totalClientRefusals = 1 ∧
    tr.routeFaults pMeth (.client .wireCorrupt) = 1 ∧
    (tr.slots false).bind ProfileSlot.lastOrdinary = some (.payload .wireCorrupt) ∧
    (seen.slots false).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload .wireCorrupt))) := by decide +kernel

/-- Plain native admission on both paths checks the configured layout and writer.
Missing writer evidence cannot be overridden by supplied flags. -/
theorem plain_native_both_endpoints :
    let plain := PlainWire.native agreement context19
    let call := pBase pInv none { plain }
    let rejected := sendTo call (nativeEv (image pMeth valueBody false))
    let accepted := sendTo rejected (nativeEv (image pMeth valueBody true)) 104
    let req := fun w c => { plainSrv with payload := some (image pSrc valueBody w c) }
    let bad := acceptAt (plainServer plain) (req false completeChecks)
    let bad2 := acceptAt bad (req false { completeChecks with writerChecked := false })
    let ok := acceptAt bad2 (req true completeChecks)
    rejected.ingress.nativeAgreement = 1 ∧ pOutcome rejected = none ∧
    pOutcome accepted = some (.delivered {code := 0, bytes := some (innerBytes valueBody)}) ∧
    accepted.ingress.totalClientRefusals = 1 ∧ bad2.ingress.serverNativeAgreement = 2 ∧
    bad2.ingress.totalServerRefusals = 2 ∧ bad2.dispatched = [] ∧
    bad2.serverAnswers.map (·.response.code) = [some 3,some 3] ∧ ok.dispatched = [0] := by
  decide +kernel

/-- A real delivery, completion and duplicate. Stale, incompatible and absent caller
snapshots all yield the same mandatory advisory, even with a new message identity. -/
theorem delivered_duplicate_never_final :
    let m := serverComplete (acceptAt (server .record) srv) (.success [42])
    let forged := { xWire with
      policy := { policy with increasing := true, strict := true }
      state := .synced ⟨4,Replay.start 3,4,none⟩, first := some 4 }
    let test := fun req =>
      let t := acceptAt m req 106
      t.dispatched == [0] && t.ingress.serverWireRefusals == 1 &&
        t.routeFaults pMeth (.server (.wireKind .repeated)) == 1 &&
        t.serverAnswers.map ServerAnswer.tag == [some rTag,some rTag] &&
        t.serverAnswers.map ServerAnswer.wireRefusal == [none,some (.advisory,.repeated)]
    (serverCheck (some 106) { srv with protection := some forged }).reply =
      .wireRefusal .final .older ∧
    test srv = true ∧ test { srv with protection := some forged } = true ∧
    test { srv with id := 7, protection := none } = true := by decide +kernel

/-- Every checked serialized error survives the adapter, whether or not the sender binds:
the wire judgment itself orders corruption, the physical ceiling, the undeclared Data-ID and
the identity mismatch (`req~wire-e2e-corrupt-first~1`,
`req~wire-e2e-undeclared-before-mismatch~1`). Neither the wire reader nor its reported cause
depends on an extra execution clock sample. -/
theorem serialized_refusal_projection (s : ProfileSlot) (r : Request) (cfg : Protection)
    (ev : ArrivalEvidence) (d : Serialized.Composition UPProtocol.Wires.Bytes)
    (pkt : UPProtocol.Wires.Rpc.Packet) (available : Bool) (why : UPProtocol.Wires.Rpc.Failure)
    (failed : Serialized.checkReply (wireClient s r cfg) d pkt available = .error why) :
    verifySerialized cfg ev d pkt available = .error (PayloadFailure.ofWire why) := by
  let c : UPProtocol.Wires.Rpc.Client :=
    { tenure := ⟨cfg.method.resource.toNat,ev.response.reqid,0⟩, deadline := 0
      plan := cfg.plan, clientID := cfg.tag.client, sent := cfg.tag.sent }
  have actual : Serialized.checkReply c d pkt available = .error why := failed
  unfold c at actual
  simp only [verifySerialized, actual]
  cases why <;> try rfl
  rename_i fault
  cases fault <;> rfl

/-- An oversized serialized request stops before replay, independently of bytes or reader. -/
theorem serialized_server_limit (x : ServerWire) (src : Uri)
    (d : Serialized.Composition UPProtocol.Wires.Bytes) (enc : Nat)
    (bs : UPProtocol.Wires.Bytes) (available : Bool)
    (installed : x.wire = .serialized d) (over : bs.length > d.outerCeiling) :
    serverPreflight x src (.serialized enc bs available) = some .encoding := by
  simp [serverPreflight, installed, over]

private def mixedSender (other : Locality) : Bool := Id.run do
  let raw := rawFields pBare
  let q : Plan := { pPlan with senders := [
    ⟨"server",raw,pPlan.key,.name "b"⟩,
    ⟨"explicit",rawFields {pMeth with host := "other"},
      {pPlan.key with locality := other},.unconfigured⟩] }
  let .bound ns := bindSource q raw | return false
  let cfg := { pCfg with plan := q, numbers := ns }
  let m := pBase pProtInv none {protection := some cfg}
  let ev := { pEv pAns (pReply 0 0 0 [1] pTag ns.expected) with rawSource := pBare }
  let crossed := {cfg with numbers := ⟨5,[5]⟩}
  let bad := pBase pProtInv none {protection := some crossed}
  let age := sendTo bad {ev with ageRead := .separate none}
  let id := sendTo bad ev
  let t := sendTo m ev
  return pOutcome t == pDelivOk && t.ingress.totalClientRefusals == 0 &&
    age.ingress.wallClockInvalid == 1 && age.ingress.undeclaredSource == 0 &&
    id.ingress.identityMismatch == 0 && pOutcome id == pDelivOk

/-- An unrelated explicit sender can use either locality. A crossed cached number cannot refuse
membership, suppress an age failure or refuse the correctly identified reply. -/
theorem mixed_declared_sender :
    mixedSender (.named "b") = true ∧ mixedSender .explicitNone = true := by
  constructor <;> decide +kernel

private def serialCall (d : Serialized.Composition UPProtocol.Wires.Bytes) : ProfileSystem :=
  pBase pProtInv none { protection := some { pCfg with wire := .serialized d } }

private def serialValue (n : Nat) : ArrivalEvidence :=
  let bs := List.replicate n 1
  pEv { pAns with body := some (innerBytes bs) } (pReply 0 0 0 bs)

/-- A physical limit smaller than B is inclusive. The very same 65-byte packet succeeds
on a wider deployment. A damaged, oversized frame is still charged only to encoding. -/
theorem response_physical_limit :
    let small := serialCall (rpcBytes .response 64 128)
    let wide := serialCall (rpcBytes .response 65 128)
    let big := serialValue 17
    let t := sendTo small big
    let damaged := sendTo small {big with outer := some (.serialized 0xf001
      ((pReply 0 0 0 (List.replicate 17 1) pTag 77).set 48 2) false)}
    (pOutcome (sendTo small (serialValue 16))).isSome = true ∧
    (pOutcome (sendTo wide big)).isSome = true ∧ pOutcome t = none ∧
    t.ingress.totalClientRefusals = 1 ∧ t.ingress.encoding = 1 ∧
    t.routeFaults pMeth (.client .encoding) = 1 ∧
    (t.slots false).bind ProfileSlot.lastOrdinary = some (.payload .encoding) ∧
    damaged.ingress.encoding = 1 ∧ damaged.ingress.totalClientRefusals = 1 ∧
    pOutcome (sendTo t pOk 103) = pDelivOk := by decide +kernel

/-- Extent dominates both expected and alternate declared IDs. Silence preserves the
original stamp for a shorter retry, and a wider receiver accepts the original packet. -/
theorem request_physical_limit :
    let small := server .record (.serialized (rpcBytes .request 64 128))
    let wide := server .record (.serialized (rpcBytes .request 65 128))
    let request := fun id body =>
      { srv with payload := some (.serialized 0xf001 (requestBytes id body) true) }
    let big := fun id => request id (List.replicate 17 1)
    let refused := fun id =>
      let t := acceptAt small (big id)
      t.ingress.serverEncoding == 1 && t.ingress.totalServerRefusals == 1 &&
        t.routeFaults pMeth (.server .encoding) == 1 && t.returns.next == 1 &&
        t.serverAnswers.isEmpty && t.dispatched.isEmpty
    refused rId = true ∧ refused altId = true ∧
    (acceptAt (acceptAt small (big rId)) (request rId valueBody) 106).dispatched = [0] ∧
    (acceptAt wide (big rId)).dispatched = [0] := by decide +kernel

private def exactFailure (t : ProfileSystem) (why : PayloadFailure) : Bool :=
  let seen := stepProfile t (.both 111) (.act false 0 .observe)
  pOutcome t == none && t.ingress.totalClientRefusals == 1 &&
    t.routeFaults pMeth (.client why.toCause) == 1 &&
    (t.slots false).bind ProfileSlot.lastOrdinary == some (.payload why) &&
    (seen.slots false).bind ProfileSlot.observedReason ==
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload why)))

/-- The shared echo debit never erases the first failing field. Echo precedes status. -/
theorem exact_echo_to_expiry :
    let fail := fun tag => sendTo (pBase pProtInv) (pEv pAns (pReply 0 0 0 [1] tag))
    let both := pEv { pAns with code := some 3 } (pReply 0 0 0 [1] ⟨5,⟨3,4⟩⟩)
    exactFailure (fail ⟨5,⟨2,3⟩⟩) .misaddressed = true ∧
    exactFailure (fail ⟨4,⟨2,4⟩⟩) .stale = true ∧
    exactFailure (fail ⟨4,⟨3,3⟩⟩) .wrongCall = true ∧
    exactFailure (fail ⟨5,⟨3,4⟩⟩) .misaddressed = true ∧
    exactFailure (sendTo (pBase pProtInv) both) .misaddressed = true := by decide +kernel

/-- Reader availability matters only at a declared allocation site. A verified advisory
retains expiry priority over a later exact reader refusal. -/
theorem serialized_reader_to_expiry :
    let m := serialCall (rpcBytes .response 64 64 true)
    let unavailable := some (Payload.serialized 0xf001 (pReply 0 0 0 [1]) false)
    let ev := { pOk with outer := unavailable, response := {pAns with body := none} }
    let t := sendTo m ev
    let a := sendTo (sendTo m (pAdv 5)) ev 103
    let done := stepProfile a (.both 111) (.act false 0 .observe)
    exactFailure t .allocationFailed = true ∧ t.ingress.allocationFailed = 1 ∧
    t.ingress.wireCorrupt = 0 ∧ pOutcome (sendTo m pOk) = pDelivOk ∧
    pOutcome (sendTo (pBase pProtInv) {pOk with outer := unavailable}) = pDelivOk ∧
    (a.slots false).bind ProfileSlot.lastOrdinary = some (.payload .allocationFailed) ∧
    (done.slots false).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.verifiedAdvisory 5)) := by decide +kernel

open UPProtocol.Profile.Wires.Sender in
/-- A declared ID with a checked reader refusal keeps its precise cause and commits its
stamp, even though the response row alone cannot distinguish the two reader failures. -/
theorem live_reader_refusal_exact (rx : Receiver) (req : ServerRequest) (n : Numbers)
    (p : Payload) (input : RequestInput) (tag : UPProtocol.Profile.Wires.Sender.RequestTag
      rx.responder) (obs : rx.codec.input req.source p = some input)
    (checked : checkRequest rx.responder rx.current input = some tag)
    (same : tag.val = p.bytes) (row : tag.required = some ⟨1,.invalidArgument,0⟩)
    (declared : field p.bytes 0 4 ∈ n.declared) (c : ServerRefusalCause)
    (read : boundedRead rx.current input = some ⟨.decodeFailed,some c,.invalidArgument⟩) :
    let q := screenWire rx req n p
    q.decision = ⟨.decodeFailed,some c,.invalidArgument⟩ ∧
    q.saved.tag = some ⟨field p.bytes 0 4,stamp p.bytes⟩ ∧
    q.next = some (rx.advance p.bytes) := by
  simp [screenWire,obs,checked,same,row,mandated,matchesRow,declared,read,
    show (UCode.invalidArgument == UCode.invalidArgument) = true by decide]

private def oneOctet (alloc : Bool) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let f : Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  {rpcBytes .request 64 128 alloc with inner := Serialized.bytesContractUpTo f 1}

private def readerRefusal (body : UPProtocol.Wires.Bytes) (available : Bool)
    (why : UPProtocol.Wires.Rpc.Failure) (cause : ServerRefusalCause) : Bool :=
  let d := oneOctet true
  let m := server .record (.serialized d)
  let bs := requestBytes rId body
  let req := {srv with protection := none, payload := some (.serialized d.outer bs available)}
  let first := acceptAt m req
  let retry := acceptAt first {srv with id := 17} 106
  m.receiver.any fun rx =>
    let j := UPProtocol.Profile.Wires.Serialized.receiveValueBoundedChecked d rx.current
      ⟨rawFields pSrc,bs,true,true⟩ d.outer true available
    let q := screenServer (some 105) m.receiver m.plain req
    (match j.readback with | some (.error e) => e == why | _ => false) &&
    j.charge.map (·.cause) == some why && j.charge.map (·.counter) == some (.element why) &&
    q.decision == ⟨.decodeFailed,some cause,.invalidArgument⟩ &&
    first.ingress.totalServerRefusals == 1 && first.ingress.serverDecodeRefusals == 1 &&
    first.ingress.serverInvalidInput == (if cause == .invalidInput then 1 else 0) &&
    first.ingress.serverAllocationFailed == (if cause == .allocationFailed then 1 else 0) &&
    first.routeFaults pMeth (.server cause) == 1 &&
    first.routeFaults pMeth (.server .decode) == 0 &&
    first.dispatched.isEmpty && first.returns.charged == [(0,.server pMeth req.id)] &&
    first.serverAnswers.map ServerAnswer.tag == [some rTag] &&
    first.serverAnswers.map (·.response.code) == [some 3] &&
    retry.serverAnswers.map ServerAnswer.wireRefusal == [none,some (.advisory,.repeated)]

/-- At a fresh stamp, a malformed input wins even if the storage site is unavailable.
Every run agrees with the checked bounded receipt, returns one owner and refuses a retry as
repeated. -/
theorem checked_reader_debits :
    readerRefusal [42,43] true .invalidInput .invalidInput = true ∧
    readerRefusal [42] false .allocationFailed .allocationFailed = true ∧
    readerRefusal [42,43] false .invalidInput .invalidInput = true := by
  decide +kernel

private def snapshotRead (body : UPProtocol.Wires.Bytes) (available : Bool)
    (expected : ServerDecision) : Bool :=
  let d := oneOctet false
  let m := server .record (.serialized d)
  let bs := requestBytes rId body
  let p := Payload.serialized d.outer bs available
  m.receiver.any fun rx =>
    let x := rx.snapshot ⟨rId,[rId,altId]⟩
    let req := {srv with protection := some x, payload := some p}
    let check := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      let input := UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨rawFields pSrc,bs,true,true⟩ d.outer true available
      checkedReplyState rx.responder rx.current input req (some 105)
    let q := screenServer (some 105) m.receiver m.plain req
    let actual := acceptAt m req
    requestWire x p == .ok && serverCheck (some 105) req == expected &&
    q.decision == expected && check d == some (saveReply req) &&
    (if expected.verdict == .admitted then actual.dispatched == [0] &&
       (check {d with inner.decode := fun _ => none}).isNone
     else actual.dispatched.isEmpty && actual.ingress.serverInvalidInput == 1 &&
       (check (rpcBytes .request 64 128)).isNone &&
       check {d with inner.decode := fun _ => some [1]} == check d)

/-- Storage availability cannot override a type limit or reject a nonallocating read.
An unbounded decoder cannot authorize the over-bound image. Beyond the inner input bound the
checked receive never consults a decoder, so a relabeled, always-successful decoder reaches
exactly the installed `.invalidInput` refusal and cannot authorize it either. On the in-bound
image a relabeled decoder that disagrees with the installed reader is refused by the snapshot
guard. -/
theorem snapshot_checked_reader :
    snapshotRead [1,2] true ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ = true ∧
    snapshotRead [1] false ⟨.admitted,none,.silent⟩ = true ∧
    serverCheck (some 105) {plainSrv with payload := some (.serialized 0 [1] false)} =
      ⟨.decodeFailed,some .decode,.invalidArgument⟩ := by decide +kernel

/-- Equal descriptor fields and equal InvalidArgument rows still leave distinct causes on an
in-bound image. The installed reader accepts the octet and then lacks storage. A relabeled reader
rejects it before allocation, so the snapshot guard refuses the relabeled observation. -/
theorem crossed_reader_same_row :
    let d := oneOctet true
    let other := {d with inner.decode := fun _ => none}
    let bs := requestBytes rId [1]
    let p := Payload.serialized d.outer bs false
    let src := rawFields pSrc
    let obs := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨src,bs,true,true⟩ d.outer true false
    ((server .record (.serialized d)).receiver.any fun rx =>
      let x := rx.snapshot ⟨rId,[rId,altId]⟩
      let req := {srv with protection := some x, payload := some p}
      let check := fun k => checkedReplyState rx.responder rx.current (obs k) req (some 105)
      sameInput src x.wire p (obs other) &&
      boundedRead rx.current (obs d) ==
        some ⟨.decodeFailed,some .allocationFailed,.invalidArgument⟩ &&
      boundedRead rx.current (obs other) ==
        some ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ &&
      check d == some (saveReply req) && (check other).isNone) = true := by decide +kernel

/-- Companion: beyond the inner input bound the installed reader and a relabeled,
always-successful reader read back the same `.invalidInput` refusal, so the snapshot guard
admits both observations with the same saved reply and neither decoder is consulted. -/
theorem crossed_reader_over_bound_same_refusal :
    let d := oneOctet true
    let other := {d with inner.decode := fun _ => some [1]}
    let bs := requestBytes rId [1,2]
    let p := Payload.serialized d.outer bs false
    let src := rawFields pSrc
    let obs := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨src,bs,true,true⟩ d.outer true false
    ((server .record (.serialized d)).receiver.any fun rx =>
      let x := rx.snapshot ⟨rId,[rId,altId]⟩
      let req := {srv with protection := some x, payload := some p}
      let check := fun k => checkedReplyState rx.responder rx.current (obs k) req (some 105)
      sameInput src x.wire p (obs other) &&
      boundedRead rx.current (obs d) == some ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ &&
      boundedRead rx.current (obs other) == boundedRead rx.current (obs d) &&
      check d == some (saveReply req) && check other == check d) = true := by decide +kernel

/-- Companion, universal form: beyond the inner input bound the reply-boundary readback
of a serialized request is that of the decoder-parametric checked receive at every decoder
`dec`, and it is either absent (no accepted replay) or the `.invalidInput` refusal. -/
theorem boundedRead_over_bound_decoder_free {α : Type}
    (t : UPProtocol.Profile.Wires.Rpc.RustTable) (d : Serialized.Composition α)
    (a : UPProtocol.Wires.Replay.Arrival) (enc : Nat) (present available : Bool)
    (hb : a.payload.length > d.branchMax d.inner.effectiveMaxInput)
    (dec : UPProtocol.Wires.Bytes → Except UPProtocol.Wires.Rpc.Failure α) :
    let A := { a with formatOK := a.formatOK && decide (a.payload.length ≤ d.outerCeiling) }
    let r := boundedRead t (.serialized d a enc present available)
    r = (UPProtocol.Wires.Serialized.receiveValueCheckedWith dec d t.table A enc
        present).readback.map serverReadDecision ∧
      (r = none ∨ r = some ⟨.decodeFailed, some .invalidInput, .invalidArgument⟩) := by
  have hb' : ({ a with formatOK := a.formatOK && decide (a.payload.length ≤ d.outerCeiling) } :
      UPProtocol.Wires.Replay.Arrival).payload.length > d.branchMax d.inner.effectiveMaxInput := hb
  simp only [boundedRead, UPProtocol.Profile.Wires.Serialized.receiveValueBoundedChecked,
    UPProtocol.Wires.Serialized.receiveValueChecked,
    UPProtocol.Wires.Serialized.receiveValueCheckedWith, hb', ↓reduceIte]
  split
  · split <;> simp [serverReadDecision]
  · simp

/-- Companion: the protected decode refuses a retained image beyond the inner input bound
as `.invalidInput` before the inner decoder runs. -/
theorem protectedDecode_over_bound (d : Serialized.Composition UPProtocol.Wires.Bytes)
    (id : Nat) (bs : UPProtocol.Wires.Bytes) (available : Bool)
    (hb : bs.length > d.branchMax d.inner.effectiveMaxInput) :
    protectedDecode (.serialized d) (.serialized id bs available) =
      ⟨.decodeFailed, some .invalidInput, .invalidArgument⟩ := by
  simp [protectedDecode, UPProtocol.Wires.Serialized.decodeChecked, hb, serverReadDecision]

private def sameRoute (m : ProfileSystem) (ev : ArrivalEvidence) (c : ClientRefusalCause) :
    Bool :=
  let bare := {ev with rawSource := pBare, response := {ev.response with source := pBare}}
  let full := {ev with rawSource := pBare}
  let a := sendTo m bare
  let b := sendTo a full 103
  (m.slots false).any fun s => s.request.any fun r =>
    r.method == pMeth && checkTenureTie (m.slots false) 0 bare == .tied r &&
    checkTenureTie (a.slots false) 0 full == .tied r &&
    a.routeFaults pMeth (.client c) == 1 && b.routeFaults pMeth (.client c) == 2 &&
    b.routeFaults pBare (.client c) == 0 && b.ingress.totalClientRefusals == 2 &&
    b.returns.next == 2 && pOutcome b == none

/-- A bare and a locally qualified view of one raw sender charge one method, both on
a membership miss and on a reader failure after a successful membership check. -/
theorem tied_source_presentations :
    let q := {pPlan with senders := [⟨"server",rawFields pBare,pPlan.key,.name "b"⟩]}
    let d := rpcBytes .response 64 91 true
    let cfg := {pCfg with plan := q, wire := .serialized d}
    let ev := {pOk with response := {pAns with body := none}
                        outer := some (.serialized d.outer (pReply 0 0 0 [1]) false)}
    sameRoute (pBase pProtInv) {pOk with ageRead := .separate none} .undeclaredSource = true ∧
    sameRoute (pBase pProtInv none {protection := some cfg}) ev .allocationFailed = true := by
  decide +kernel

/-- Two calls see the same empty source. Their distinct submitted methods each receive
their own membership debit, with no shared debit under the bare source. -/
theorem distinct_tied_routes :
    let u := {pMeth with host := "c"}
    let k := {pPlan.key with locality := .named "c"}
    let q : Plan := ⟨k,[⟨"other",rawFields u,k,.name "c"⟩],.name "c"⟩
    (match bindSource q (rawFields u) with
    | .bound ns =>
      let cfg := {pCfg with method := u, plan := q, numbers := ns}
      let inv := {pProtInv with method := u, localAuthority := "c"}
      let m := stepInstant (pBase pProtInv) (.both 101)
        [.invoke true inv none {protection := some cfg},.act true 1 (.submit .ok)]
      let e := {pOk with response := {pAns with source := pBare},rawSource := pBare}
      let f := {e with response := {e.response with reqid := 2,id := 5}}
      let a := stepInstant m (.both 103) [.deliver false 0 e,.deliver true 1 f]
      m.traffic.map Request.method == [pMeth,u] && a.ingress.undeclaredSource == 2 &&
      faultObservation a pBare (.client .undeclaredSource) == 0 &&
      faultObservation a pMeth (.client .undeclaredSource) == 1 &&
      faultObservation a u (.client .undeclaredSource) == 1
    | _ => false) = true := by decide +kernel

private def localPlan (loc : Locality) : Plan :=
  let k := {pPlan.key with locality := loc}
  let c := Configured.ofLocality loc
  ⟨k,[⟨"server",rawFields pBare,k,c⟩],c⟩

private def localCall (name : String) : Bool :=
  let q := localPlan (.named name)
  match bindSource q (rawFields pBare) with
  | .bound ns =>
    let cfg := {pCfg with plan := q,numbers := ns}
    let m := pBase pProtInv none {protection := some cfg}
    let ev := {pEv pAns (pReply 0 0 0 [1] pTag ns.expected) with rawSource := pBare}
    let a := sendTo m ev
    if name == "b" then
      deriveID q.key (rawFields pMeth) == some ns.expected && m.traffic.length == 1 &&
      pOutcome a == pDelivOk && a.ingress.totalClientRefusals == 0
    else
      deriveID q.key (rawFields pMeth) != some ns.expected && m.traffic.isEmpty &&
      (m.slots false).bind ProfileSlot.request == none &&
      (m.slots false).bind ProfileSlot.localFailure == some .authorityMismatch &&
      pOutcome m == some (.delivered (ProfileDelivery.ofUCode .invalidArgument)) &&
      pOutcome a == pOutcome m && a.ingress.lateResponses == 1
  | _ => false

/-- An internally valid sender plan cannot give an empty sender a second authority.
Explicit-only declarations are exempt. Absence agrees only with explicit none. -/
theorem client_authority_setup :
    localCall "b" = true ∧ localCall "c" = true ∧
    clientAuthorityAgrees "c" pPlan = true ∧
    clientAuthorityAgrees "" (localPlan .explicitNone) = true ∧
    clientAuthorityAgrees "b" (localPlan .explicitNone) = false ∧
    clientAuthorityAgrees "" (localPlan (.named "b")) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

#guard !clientAuthorityAgrees "*" (localPlan .explicitNone)

#guard clientAuthorityAgrees "[2001:db8::1]" (localPlan (.named "[2001:0db8:0:0:0:0:0:1]"))

private def localConfig (host : String) (bare declared : Bool) (tag : RequestTag) :
    Option Protection := do
  let full := {pBare with host}
  let src := if declared then pBare else full
  let key := {pPlan.key with locality := .named host}
  let plan : Plan := ⟨key,[⟨"server",rawFields src,key,.name host⟩],.name host⟩
  let .bound numbers := bindSource plan (rawFields src) | none
  return {pCfg with method := if bare then pBare else full, plan, numbers, tag
                    wire := .serialized (rpcBytes .response 64 64 true)}

private def refusedFrame (cfg : Protection) (id : Nat) : ArrivalEvidence :=
  let packet := pReply 0 0 0 [1] cfg.tag cfg.numbers.expected
  {pOk with rawSource := pBare
            response := {pAns with source := pBare, body := none, reqid := id, id := id + 1}
            outer := some (.serialized 0xf001 packet false)}

private def checkedCharge (m : ProfileSystem) (i : Bool) (gen : Nat) (ev : ArrivalEvidence) :
    Option Rpc.Charge := do
  let s ← m.slots i
  let r ← s.request
  let cfg ← s.binding.protection
  guard (checkTenureTie (some s) gen ev == .tied r)
  let .serialized d := cfg.wire | none
  let some (.serialized enc bs ready) := ev.outer | none
  let j := UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated
    (wireClient s r cfg) (responseTie s gen ev) d
    ⟨bs,rawFields ev.rawSource,ev.response.code,enc,true⟩
    ⟨some 102,some 101,some 10,true⟩ ready
  j.charge

private def responsePair (declared samePlan : Bool) : Bool := Id.run do
  let u := if samePlan then pMeth else {pMeth with host := "c"}
  let some a := localConfig "b" true declared pTag | return false
  let some b := localConfig u.host (!samePlan) declared ⟨9,⟨17,4⟩⟩ | return false
  let i := {pProtInv with method := pBare}
  let j := {pProtInv with method := b.method, localAuthority := u.host}
  let m := stepInstant {} (.both 100)
    [.invoke false i none {protection := some a}, .act false 0 (.submit .ok),
     .invoke true j none {protection := some b}, .act true 1 (.submit .ok)]
  let e := refusedFrame a 0
  let f := refusedFrame b 2
  let some x := checkedCharge m false 0 e | return false
  let some y := checkedCharge m true 1 f | return false
  let wire := Rpc.postTo (Rpc.postTo (fun _ _ _ => 0) a.plan x) b.plan y
  let why := if declared then Rpc.Failure.allocationFailed else .membership
  let c := if declared then ClientRefusalCause.allocationFailed else .undeclaredSource
  let t := stepInstant m (.both 102) [.deliver false 0 e, .deliver true 1 f]
  let total := if samePlan then 2 else 1
  let agrees := fun method plan =>
    t.responseFaults ⟨method, some plan⟩ c == total &&
    wire plan plan.key (Rpc.counterFor why) == total &&
    faultObservation t method (.client c) == total
  return (a.plan == b.plan) == samePlan && (a.numbers == b.numbers) == samePlan &&
    x == Rpc.debit a.plan.key why && y == Rpc.debit b.plan.key why &&
    m.traffic.map Request.method == [pBare, if samePlan then pMeth else pBare] &&
    agrees pMeth a.plan && agrees u b.plan && t.routeFaults pBare (.client c) == 0 &&
    t.ingress.totalClientRefusals == 2 && c.count t.ingress == 2 &&
    t.returns.charged == [(1,.client pBare 3),(0,.client pBare 1)]

/-- Two bare requests to b and c select distinct plans. Bare and qualified requests to b
share one plan. Both cases use the actual wire charges for the same two received frames. -/
theorem response_route_conservation :
    responsePair false false = true ∧ responsePair true false = true ∧
    responsePair false true = true ∧ responsePair true true = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

private def setupRefusal (cfg : Option Protection) (why : LocalFailure) : Bool :=
  let m := stepProfile (pBase pProtInv none {protection := cfg}) (.both 101)
    (.act false 0 .observe)
  m.traffic.isEmpty && (m.slots false).any fun s =>
    s.request.isNone && s.responseRoute.isNone && !s.sent &&
    s.observed == some (ProfileDelivery.ofUCode .invalidArgument) &&
    s.observedReason == some (.localFailure why)

open UPProtocol.Profile.Wires.Identity in
/-- The observed setup refusal is the exact role-preserving issue of the response plan. -/
private def roleRefusal (cfg : Protection) (problem : Problem) : Bool :=
  match validateReceiving ⟨cfg.role, cfg.plan⟩ with
  | .error issue =>
    issue.problem == problem && issue.receivingRole == cfg.role && issue.origin == .receiver &&
      issue.affectedSenders == cfg.plan.senders.map Relation.sender &&
      setupRefusal (some cfg) (.receivingRole issue)
  | .ok _ => false

private def setupConflict (loc : Locality) : Bool := Id.run do
  let q := localPlan loc
  let bad := {q with configured := .name "b"}
  let .bound numbers := bindSource q (rawFields pBare) | return false
  let .error issue := validate bad | return false
  let cfg := {pCfg with plan := q, numbers}
  return (validate q).isOk && issue.problem == .authorityMismatch &&
    issue.role == "receiver" && issue.affectedSenders == [rawFields pBare] &&
    roleRefusal {cfg with plan := bad} .authorityMismatch &&
    setupRefusal (some cfg) .authorityMismatch

/-- A refused response plan is observed as a receiving-role refusal naming the client role,
the receiver origin, the affected sender and the cause, with no traffic. Disagreement of the
invocation with an internally valid plan is the separate authority mismatch. -/
theorem named_authority_refusal :
    setupConflict .explicitNone = true ∧ setupConflict (.named "c") = true ∧
    setupRefusal none .wireSetup = true ∧
    roleRefusal {pCfg with plan := localPlan .missing} .missingLocality = true ∧
    roleRefusal {pCfg with plan := localPlan (.named "")} .invalidLocality = true ∧
    setupRefusal (some {pCfg with tag := {pTag with client := 2^32}}) .wireSetup = true ∧
    (pBase pProtInv none {protection := some {pCfg with plan := localPlan (.named "b")}}).traffic
      = (pBase pProtInv).traffic ∧ (pBase pProtInv).traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

#guard roleRefusal {pCfg with plan := localPlan (.named "*")} .invalidLocality

/-- Profile setup of a native response composition on `ctx`. The refused setup leaves no
request, no handoff, no return charge and no ingress debit, and the observation names the typed
cause. -/
private def nativeSetupRefusal (ctx : UPProtocol.Profile.Wires.Native.ProfileContext)
    (cause : UPProtocol.Profile.Wires.Native.IntegritySetupCause) : Bool :=
  let iss : UPProtocol.Profile.Wires.Native.ProfileSetupIssue := ⟨"method","value",cause⟩
  let m := stepProfile (pBase pProtInv none
    {protection := some { pCfg with wire := .native agreement ctx agreement_ok }}) (.both 101)
    (.act false 0 .observe)
  (Composition.native agreement ctx agreement_ok).setupIssue == some iss &&
    m.traffic.isEmpty && m.returns == {} && m.ingress == {} &&
    (m.slots false).any fun s => s.request.isNone && !s.sent &&
      s.localFailure == some (.nativeSetup iss) &&
      s.observedReason == some (.localFailure (.nativeSetup iss))

/-- A direct writer below the reader level and an identifier outside the private-use range
are refused at setup with their typed causes and zero traffic. The valid `context19` still
submits its request (`req~ssr-integrity-lower-writer-refused~1`,
`req~ssr-e2e-native-identifier-refused~1`). -/
theorem native_response_setup_refused :
    nativeSetupRefusal { context19 with otherWriters := [some 0] }
      (.insufficientDirectWriter 2 0) = true ∧
    nativeSetupRefusal { context19 with otherWriters := [some 1] }
      (.insufficientDirectWriter 2 1) = true ∧
    nativeSetupRefusal { context19 with record.identifier := 0 } (.identifierRange 0) = true ∧
    (Composition.native agreement context19 agreement_ok).setupIssue = none ∧
    nativeCall.traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

-- The same causes come from the full `setupNativeProfile`, neutral setup included.
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with otherWriters := [some 0] } agreement 48 ==
    some ⟨"method","value",.insufficientDirectWriter 2 0⟩
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with otherWriters := [some 1] } agreement 48 ==
    some ⟨"method","value",.insufficientDirectWriter 2 1⟩
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with record.identifier := 0 } agreement 48 ==
    some ⟨"method","value",.identifierRange 0⟩
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile context19 agreement 48 == none

private def roleKey (loc : Locality) : RouteKey := { pPlan.key with locality := loc }
/-- A sending relation without a locality declaration. -/
private def relationFault : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,roleKey .missing,.name "b"⟩],.name "b"⟩
/-- One receiver configuration fault shared by two empty-authority senders. -/
private def sharedFault : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,pPlan.key,.name "b"⟩,
    ⟨"backup",rawFields { pBare with service := 8 },pPlan.key,.name "b"⟩],.name "c"⟩
/-- A sender whose canonical locality differs from the receiver's. -/
private def localityClash : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,roleKey (.named "other"),.name "other"⟩],.name "b"⟩

open UPProtocol.Profile.Wires.Identity in
/-- The observed refusal is the receiving-role issue naming the client role, the origin, any
sending role and every affected sender, with zero traffic. -/
private def roleSetup (q : Plan) (problem : Problem) (origin : IssueOrigin)
    (affected : List RawSource) : Bool :=
  match validateReceiving ⟨"client", q⟩ with
  | .error i =>
    i.problem == problem && i.origin == origin && i.receivingRole == "client" &&
      i.sendingRole == origin.sendingRole && i.affectedSenders == affected &&
      setupRefusal (some {pCfg with plan := q}) (.receivingRole i)
  | .ok _ => false

/-- RPC client setup keeps the receiving-role diagnostic for a relation fault, a shared fault
over two senders and a canonical locality conflict, each with zero traffic. The valid plan
submits once (`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`,
`req~ssr-e2e-receiving-contexts-refusal-named~1`). -/
theorem receiving_role_setup_diagnostics :
    roleSetup relationFault .missingLocality (.senderRelation "server") [rawFields pBare] ∧
    roleSetup sharedFault .authorityMismatch .receiver
      [rawFields pBare, rawFields { pBare with service := 8 }] ∧
    roleSetup localityClash .localityConflict (.senderRelation "server") [rawFields pBare] ∧
    (pBase pProtInv).traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- The single-sender response plan of the protected call, bound to resource 1. -/
private def singlePlan : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,pPlan.key,.name "b"⟩],.name "b"⟩
/-- RD7: only the receiver's declaration is bound to resource 2; the sender keeps resource 1. -/
private def receiverResource2 : Plan := { singlePlan with key.resource := 2 }
/-- An illegal fixed sink on a response route shared by two empty-authority senders. -/
private def sinkKey : RouteKey := { pPlan.key with sink := some (rawFields pSrc) }
private def responseSink : Plan :=
  ⟨sinkKey,[⟨"server",rawFields pBare,sinkKey,.name "b"⟩,
    ⟨"backup",rawFields { pBare with service := 8 },sinkKey,.name "b"⟩],.name "b"⟩
/-- An internally consistent two-sender plan for resource 2, which a resource-1 call cannot
use. -/
private def key2 : RouteKey := { pPlan.key with resource := 2 }
private def bare2 : Uri := { pBare with resource := 2 }
private def plan2 : Plan :=
  ⟨key2,[⟨"server",rawFields bare2,key2,.name "b"⟩,
    ⟨"backup",rawFields { bare2 with service := 8 },key2,.name "b"⟩],.name "b"⟩

/-- Invoke, submit and observe with the plan bound under the nondefault role `clientA`. The
refusal names the expected issue, leaves no request or route and moves no traffic, return
charge or ingress debit. -/
private def misboundObserved (q : Plan) (issue : UPProtocol.Profile.Wires.Identity.ReceivingIssue) :
    Bool :=
  let cfg := { pCfg with role := "clientA", plan := q }
  let m := stepProfile (pBase pProtInv none {protection := some cfg}) (.both 101)
    (.act false 0 .observe)
  setupRefusal (some cfg) (.receivingRole issue) && m.returns == {} && m.ingress == {}

open UPProtocol.Profile.Wires.Identity in
/-- The validated issue of `q` under `clientA`, checked field by field and then observed. -/
private def misboundSetup (q : Plan) (problem : Problem) (origin : IssueOrigin)
    (affected : List RawSource) : Bool :=
  match validateReceiving ⟨"clientA", q⟩ with
  | .error i =>
    i.problem == problem && i.origin == origin && i.receivingRole == "clientA" &&
      i.sendingRole == origin.sendingRole && i.affectedSenders == affected &&
      misboundObserved q i
  | .ok _ => false

/-- A declaration bound to another tuple keeps its named diagnostic through invoke, submit and
observe, with zero traffic. The receiver bound to resource 2 is a `routeMismatch` naming
`clientA`, the sending role `server` and its sender. An illegal response sink is an
`invalidTuple` naming both senders. An internally valid resource-2 plan supplied to the
resource-1 call is the named `tupleIssue`, a `routeMismatch` naming `clientA` and both senders.
The correctly bound control submits once (`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`). -/
theorem misbound_receiving_setup_diagnostics :
    misboundSetup receiverResource2 .routeMismatch (.senderRelation "server")
      [rawFields pBare] ∧
    misboundSetup responseSink .invalidTuple .receiver
      [rawFields pBare, rawFields { pBare with service := 8 }] ∧
    (UPProtocol.Profile.Wires.Identity.validateReceiving ⟨"clientA", plan2⟩).toOption.isSome ∧
    misboundObserved plan2
      ⟨key2, "clientA", none, some (rawFields bare2), .routeMismatch, .receiver,
        [rawFields bare2, rawFields { bare2 with service := 8 }]⟩ ∧
    (pBase pProtInv none
      {protection := some { pCfg with role := "clientA", plan := singlePlan }}).traffic.length
      = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

#guard tupleIssue { pCfg with role := "clientA", plan := plan2 } ==
  ⟨key2, "clientA", none, some (rawFields bare2), .routeMismatch, .receiver,
    [rawFields bare2, rawFields { bare2 with service := 8 }]⟩

end ServerTraces

/-! ## Response identity, encoding and clock failure -/

section ResponseChecksAndClockFailure

/-- The cached `numbers` field takes no part in serialized response verification.
Identity comes from the validated plan (`req~ssr-e2e-declared-ids-only~1`). -/
theorem verifySerialized_ignores_numbers (cfg : Protection) (ns : Numbers) (ev : ArrivalEvidence)
    (d : UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes)
    (pkt : UPProtocol.Wires.Rpc.Packet) (available : Bool) :
    verifySerialized { cfg with numbers := ns } ev d pkt available =
      verifySerialized cfg ev d pkt available := rfl

/-- Native erratum: the native path also binds identity from the plan, so the cached
`numbers` field cannot change a native verification either. -/
theorem verifyResponse_ignores_numbers (cfg : Protection) (ns : Numbers) (ev : ArrivalEvidence)
    (p : Payload) :
    verifyResponse { cfg with numbers := ns } ev p = verifyResponse cfg ev p := rfl

/-- The whole protected check, both paths. -/
theorem checkProtected_ignores_numbers (cfg : Protection) (ns : Numbers) (r : Request)
    (ev : ArrivalEvidence) (wall : Option Nat) :
    checkProtected { cfg with numbers := ns } r ev wall = checkProtected cfg r ev wall := rfl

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

/-- A serialized plain selection always carries an identifier in `0x0000`..`0xFFFF`
(`dsn~up-attributes-payload-encoding-id-range~1`). -/
theorem plainWire_serialized_encoding_lt (e : UPProtocol.Basics.Id16) :
    (PlainWire.serialized e).encoding < 65536 := e.isLt

/-- Checked adapter: every in-range raw identifier round-trips unchanged. -/
theorem plainWire_serialized?_roundtrip (n : Nat) (h : n < 65536) :
    (PlainWire.serialized? n).map PlainWire.encoding = some n := by
  simp [PlainWire.serialized?, h, PlainWire.encoding]

/-- Checked adapter: an out-of-range raw identifier is refused, never wrapped,
truncated or clamped (`req~uattributes-data-model-proto-read-width~2`). -/
theorem plainWire_serialized?_wide (n : Nat) (h : 65536 ≤ n) :
    PlainWire.serialized? n = none := by
  simp [PlainWire.serialized?, Nat.not_lt.mpr h]

/-- Plain check: a present payload whose raw identifier exceeds `0xFFFF` is refused as
an encoding mismatch on every serialized plain route, so no selection can accept it. -/
theorem checkPlain_wide_encoding_refused (binding : Binding) (e : UPProtocol.Basics.Id16)
    (r : Request) (ev : ArrivalEvidence) (wall : Option Nat) (n : Nat)
    (bs : UPProtocol.Wires.Bytes) (ok : Bool) (sel : binding.plain = .serialized e)
    (code : ev.response.code.getD 0 = 0) (outer : ev.outer = some (.serialized n bs ok))
    (wide : 65536 ≤ n) :
    checkPlain binding r ev wall = .refused .encoding := by
  have ne : n ≠ e.val := by have := e.isLt; omega
  simp [checkPlain, code, outer, sel, Option.filter_some, Payload.present, Payload.encoding,
    PlainWire.encoding, ne]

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

/-- A failed required clock read on a pending call keys the expiry by the retained
response route's method, else by the requested method, exactly as `recordClient` keys refusals
(`req~ssr-clock-failure-counted~1`, `req~ssr-rpc-refused-counted~1`). -/
theorem expireIndexOnClockFailure_routeFaults (m : ProfileSystem) (i : Bool) (s : ProfileSlot)
    (r : Request) (hs : m.slots i = some s) (pending : s.outcome = none)
    (req : s.request = some r) :
    (expireIndexOnClockFailure m i).routeFaults =
      bumpFault m.routeFaults ((s.responseRoute.map ResponseRoute.method).getD r.method)
        .deadlineClockFailure := by
  simp [expireIndexOnClockFailure, hs, pending, req]

/-- With no retained route: the requested method keys the expiry. -/
theorem expireIndexOnClockFailure_no_route (m : ProfileSystem) (i : Bool) (s : ProfileSlot)
    (r : Request) (hs : m.slots i = some s) (pending : s.outcome = none)
    (req : s.request = some r) (none_route : s.responseRoute = none) :
    (expireIndexOnClockFailure m i).routeFaults =
      bumpFault m.routeFaults r.method .deadlineClockFailure := by
  simp [expireIndexOnClockFailure, hs, pending, req, none_route]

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

section SerializedRefusalOrder

open UPProtocol.Wires

/-! ### The serialized adapter keeps the wire refusal order for any sender -/

/-- The checked client that `verifySerialized` builds for one arrival. -/
private abbrev serialClient (cfg : Protection) (ev : ArrivalEvidence) :
    UPProtocol.Wires.Rpc.Client :=
  { tenure := ⟨cfg.method.resource.toNat,ev.response.reqid,0⟩, deadline := 0
    plan := cfg.plan, clientID := cfg.tag.client, sent := cfg.tag.sent }

/-- `req~wire-e2e-corrupt-first~1`: within the ceiling a corrupt serialized response from a
declared sender is `.wireCorrupt` whether or not that sender binds, an unbindable explicit
sender included. -/
theorem serialized_corrupt_first_any_sender (cfg : Protection) (ev : ArrivalEvidence)
    (d : Serialized.Composition UPProtocol.Wires.Bytes) (pkt : UPProtocol.Wires.Rpc.Packet)
    (available : Bool) (hs : Serialized.setup d = true) (hk : d.kind = .response)
    (known : E2E.member cfg.plan pkt.sender = true) (fits : pkt.bytes.length ≤ d.outerCeiling)
    (bad : UPProtocol.Wires.E2E.integrity .response pkt.bytes (pkt.bytes.drop 48)
      (UPProtocol.Wires.E2E.field pkt.bytes 29 1 == 0 ||
        (Serialized.details d (UPProtocol.Wires.E2E.field pkt.bytes 29 1)).isSome ||
        (pkt.bytes.drop 48).isEmpty) = false) :
    verifySerialized cfg ev d pkt available = .error .wireCorrupt := by
  have h := Serialized.integrity_precedes (serialClient cfg ev) d pkt available hs hk known fits
    bad
  simp only [verifySerialized, serialClient] at h ⊢
  simp only [h]
  rfl

/-- The physical ceiling precedes source binding in the adapter: one octet past
`outerCeiling` is `.encoding` for any declared sender, bound or not. -/
theorem serialized_ceiling_any_sender (cfg : Protection) (ev : ArrivalEvidence)
    (d : Serialized.Composition UPProtocol.Wires.Bytes) (pkt : UPProtocol.Wires.Rpc.Packet)
    (available : Bool) (hs : Serialized.setup d = true) (hk : d.kind = .response)
    (known : E2E.member cfg.plan pkt.sender = true) (over : d.outerCeiling < pkt.bytes.length) :
    verifySerialized cfg ev d pkt available = .error .encoding := by
  have h := Serialized.ceiling_precedes_source (serialClient cfg ev) d pkt available hs hk known
    over
  simp only [verifySerialized, serialClient] at h ⊢
  simp only [h]
  rfl

/-- `req~wire-e2e-undeclared-before-mismatch~1`: an intact response from an unbindable sender
naming a Data-ID outside the route's declared IDs is `.undeclaredId`. -/
theorem serialized_unbound_undeclared (cfg : Protection) (ev : ArrivalEvidence)
    (d : Serialized.Composition UPProtocol.Wires.Bytes) (pkt : UPProtocol.Wires.Rpc.Packet)
    (available : Bool) (ids : List Nat) (hs : Serialized.setup d = true)
    (hk : d.kind = .response) (known : E2E.member cfg.plan pkt.sender = true)
    (fits : pkt.bytes.length ≤ d.outerCeiling)
    (good : UPProtocol.Wires.E2E.integrity .response pkt.bytes (pkt.bytes.drop 48)
      (UPProtocol.Wires.E2E.field pkt.bytes 29 1 == 0 ||
        (Serialized.details d (UPProtocol.Wires.E2E.field pkt.bytes 29 1)).isSome ||
        (pkt.bytes.drop 48).isEmpty) = true)
    (unbound : ∀ n, UPProtocol.Wires.E2E.bindSource cfg.plan pkt.sender ≠ .bound n)
    (route : UPProtocol.Wires.E2E.configureRoute cfg.plan = some ids)
    (outside : UPProtocol.Wires.E2E.field pkt.bytes 0 4 ∉ ids) :
    verifySerialized cfg ev d pkt available = .error .undeclaredId := by
  have h := Serialized.unbound_undeclared_precedes_mismatch (serialClient cfg ev) d pkt
    available ids hs hk known fits good unbound route outside
  simp only [verifySerialized, serialClient] at h ⊢
  simp only [h]
  rfl

/-- Control: an intact response from an unbindable sender naming a declared Data-ID stays an
identity mismatch. -/
theorem serialized_unbound_declared_mismatch (cfg : Protection) (ev : ArrivalEvidence)
    (d : Serialized.Composition UPProtocol.Wires.Bytes) (pkt : UPProtocol.Wires.Rpc.Packet)
    (available : Bool) (hs : Serialized.setup d = true)
    (hk : d.kind = .response) (known : E2E.member cfg.plan pkt.sender = true)
    (fits : pkt.bytes.length ≤ d.outerCeiling)
    (good : UPProtocol.Wires.E2E.integrity .response pkt.bytes (pkt.bytes.drop 48)
      (UPProtocol.Wires.E2E.field pkt.bytes 29 1 == 0 ||
        (Serialized.details d (UPProtocol.Wires.E2E.field pkt.bytes 29 1)).isSome ||
        (pkt.bytes.drop 48).isEmpty) = true)
    (unbound : ∀ n, UPProtocol.Wires.E2E.bindSource cfg.plan pkt.sender ≠ .bound n)
    (inside : ∀ ids, UPProtocol.Wires.E2E.configureRoute cfg.plan = some ids →
      UPProtocol.Wires.E2E.field pkt.bytes 0 4 ∈ ids) :
    verifySerialized cfg ev d pkt available = .error .identityMismatch := by
  have h := Serialized.unbound_declared_mismatch (serialClient cfg ev) d pkt
    available hs hk known fits good unbound inside
  simp only [verifySerialized, serialClient] at h ⊢
  simp only [h]
  rfl

end SerializedRefusalOrder

/-! ## Lease drop on a pending call -/

/-- Dropping the lease of a still-pending call at a readable instant is its cancellation: the
tenure ends as abandoned at that instant and the lease is consumed in the same step, exactly as
`abandon` with the empty release pass does (`req~ssr-peer-rpc-tenure-ended-cancellation~1`). -/
theorem pending_drop_lease_cancels (s : ProfileSlot) (w : Nat) :
    (drivePending s (some w) .dropLease).outcome = some .abandoned ∧
    (drivePending s (some w) .dropLease).leaseHeld = false ∧
    (drivePending s (some w) .dropLease).logicalClosedAt = some w ∧
    (drivePending s (some w) .dropLease).owned = s.owned ∧
    drivePending s (some w) .dropLease = drivePending s (some w) (.abandon {}) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have keep : s.owned.filter (fun _ => true) = s.owned :=
    List.filter_eq_self.mpr fun _ _ => rfl
  simp [drivePending, releaseOwners, gatedPass, clean, Pass.canFree, keep]

/-- Without a readable wall value neither cancellation path acts on a pending call: the lease
stays attached and the call stays pending until the failed read expires it. -/
theorem pending_drop_lease_needs_clock (s : ProfileSlot) (p : Pass) :
    drivePending s none .dropLease = s ∧ drivePending s none (.abandon p) = s :=
  ⟨rfl, rfl⟩

/-- No caller action detaches the lease from an open call. After any `drivePending` step a slot
that is still pending still holds the lease it held before, so no later response can complete a
call whose caller has let go of it (`req~sdk-owned-frame-async-kept-stale-completion~1`). -/
theorem pending_lease_never_detached (s : ProfileSlot) (wall : Option Nat) (a : ProfileAction)
    (held : s.leaseHeld = true) (pending : (drivePending s wall a).outcome = none) :
    (drivePending s wall a).leaseHeld = true := by
  cases a with
  | report event =>
    simp only [drivePending, applyReport] at pending ⊢
    repeat' split
    all_goals first | exact held | skip
  | submit code =>
    cases wall with
    | none => exact held
    | some w =>
      simp only [drivePending] at pending ⊢
      repeat' split
      all_goals first | exact held | skip
  | closeDeadline => exact held
  | abandon pass =>
    cases wall with
    | none => exact held
    | some w => simp [drivePending, releaseOwners] at pending
  | observe => exact held
  | dropLease =>
    cases wall with
    | none => exact held
    | some w => simp [drivePending] at pending
  | cleanup pass => simpa [drivePending, releaseOwners] using held

/-- A committed outcome is never reopened by a caller action. -/
private theorem settled_outcome_kept (s : ProfileSlot) (wall : Option Nat) (a : ProfileAction)
    (e : ProfileEnd) (done : s.outcome = some e) : (driveSettled s wall a).outcome = some e := by
  unfold driveSettled
  cases e with
  | delivered d =>
    simp only [done]
    cases a <;> simp only [driveDelivered, releaseOwners] <;> first | exact done | skip
    split <;> exact done
  | abandoned =>
    simp only [done]
    cases a <;> simp only [driveAbandoned, releaseOwners] <;> exact done
  | lost => simp only [done]

/-- The same guarantee through the clocked public driver: a slot that held its lease and is
still pending after the step still holds it. -/
theorem driven_pending_keeps_lease (s : ProfileSlot) (gen wall : Nat) (a : ProfileAction)
    (held : s.leaseHeld = true) (pending : (driveProfile s gen wall a).outcome = none) :
    (driveProfile s gen wall a).leaseHeld = true := by
  unfold driveProfile at pending ⊢
  split
  · exact held
  · rename_i same
    simp only [same, Bool.false_eq_true, ↓reduceIte] at pending
    have closedHeld : (closeSlotIfDue s wall).leaseHeld = true := by
      unfold closeSlotIfDue
      repeat' split
      all_goals exact held
    generalize closeSlotIfDue s wall = s1 at pending closedHeld ⊢
    cases ho : s1.outcome with
    | some e => rw [settled_outcome_kept s1 _ a e ho] at pending; cases pending
    | none =>
      unfold driveSettled at pending ⊢
      simp only [ho] at pending ⊢
      cases hr : s1.request with
      | none => simpa [hr] using closedHeld
      | some r =>
        simp only [hr] at pending ⊢
        exact pending_lease_never_detached s1 _ a closedHeld pending

/-- The unclocked public driver gives the same guarantee: the failed read expires a pending
call first, so no action can leave it pending without its lease. -/
theorem driven_unclocked_keeps_lease (s : ProfileSlot) (gen : Nat) (a : ProfileAction)
    (held : s.leaseHeld = true) (pending : (driveProfileUnclocked s gen a).outcome = none) :
    (driveProfileUnclocked s gen a).leaseHeld = true := by
  unfold driveProfileUnclocked at pending ⊢
  split
  · exact held
  · rename_i same
    simp only [same, Bool.false_eq_true, ↓reduceIte] at pending
    have expiredHeld : (expireSlotOnClockFailure s).1.leaseHeld = true := by
      unfold expireSlotOnClockFailure
      repeat' split
      all_goals exact held
    generalize (expireSlotOnClockFailure s).1 = s1 at pending expiredHeld ⊢
    cases ho : s1.outcome with
    | some e => rw [settled_outcome_kept s1 _ a e ho] at pending; cases pending
    | none =>
      unfold driveSettled at pending ⊢
      simp only [ho] at pending ⊢
      cases hr : s1.request with
      | none => simpa [hr] using expiredHeld
      | some r =>
        simp only [hr] at pending ⊢
        exact pending_lease_never_detached s1 _ a expiredHeld pending

/-- Strictly past the deadline the call expires first and the lease drop then acts on the
committed expiry: the outcome is `DEADLINE_EXCEEDED`, never a cancellation, and the lease is
consumed. -/
theorem late_lease_drop_expires (s : ProfileSlot) (r : Request) (wall : Nat)
    (request : s.request = some r) (pending : s.outcome = none)
    (late : callDeadline r < wall) :
    (driveProfile s s.tenure wall .dropLease).outcome =
      some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
    (driveProfile s s.tenure wall .dropLease).leaseHeld = false := by
  simp [driveProfile, driveSettled, driveDelivered, closeSlotIfDue, request, pending, late]

/-- At or before the deadline a lease drop on a pending call is its cancellation at that
instant. -/
theorem timely_lease_drop_abandons (s : ProfileSlot) (r : Request) (wall : Nat)
    (request : s.request = some r) (pending : s.outcome = none)
    (timely : wall ≤ callDeadline r) :
    (driveProfile s s.tenure wall .dropLease).outcome = some .abandoned ∧
    (driveProfile s s.tenure wall .dropLease).leaseHeld = false ∧
    (driveProfile s s.tenure wall .dropLease).logicalClosedAt = some wall := by
  simp [driveProfile, driveSettled, drivePending, closeSlotIfDue, request, pending,
    Nat.not_lt.mpr timely]

/-- A response that arrives after a pending call's lease was dropped is refused as late: it is
counted once and no slot changes, so it can never complete the cancelled call
(`req~ssr-peer-rpc-tenure-ended-cancellation~1`). -/
theorem late_response_after_lease_drop (m : ProfileSystem) (i : Bool) (s : ProfileSlot)
    (r : Request) (wall gen : Nat) (ev : ArrivalEvidence) (request : s.request = some r)
    (pending : s.outcome = none) (timely : wall ≤ callDeadline r)
    (slot : m.slots i = some (driveProfile s s.tenure wall .dropLease)) :
    (deliverIngress m i gen ev).slots = m.slots ∧
    (deliverIngress m i gen ev).ingress.lateResponses = m.ingress.lateResponses + 1 := by
  have ended := (timely_lease_drop_abandons s r wall request pending timely).1
  have h := late_response_counts_once_and_preserves_slots m i gen ev _ slot
    (.inr (by rw [ended]; rfl))
  exact ⟨h.2, h.1⟩

/-- No caller action produces the `lost` terminal. It is not reachable from the drivers: a
handle that is leaked without a drop is simply the trace with no further action, where the
lease stays held and the owners stay charged. -/
theorem drivers_never_lose (s : ProfileSlot) (wall : Option Nat) (a : ProfileAction)
    (kept : s.outcome ≠ some .lost) : (driveSettled s wall a).outcome ≠ some .lost := by
  cases ho : s.outcome with
  | some e => rw [settled_outcome_kept s wall a e ho]; exact ho ▸ kept
  | none =>
    unfold driveSettled
    simp only [ho]
    cases hr : s.request with
    | none => simp [ho]
    | some r =>
      simp only []
      cases a with
      | report event =>
        simp only [drivePending, applyReport]
        repeat' split
        all_goals simp [ho]
      | submit code =>
        cases wall with
        | none => simp [drivePending, ho]
        | some w =>
          simp only [drivePending]
          repeat' split
          all_goals simp [ho]
      | closeDeadline => simp [drivePending, ho]
      | abandon pass => cases wall <;> simp [drivePending, releaseOwners, ho]
      | observe => simp [drivePending, ho]
      | dropLease => cases wall <;> simp [drivePending, ho]
      | cleanup pass => simp [drivePending, releaseOwners, ho]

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
      [.invoke false cancelInvocation none {}, .act false 0 (.submit .ok)]
    let m1 := stepProfile m0 (.both 101) (.act false 0 .dropLease)
    let m2 := stepProfile m1 (.both 102) (.deliver false 0 cancelResponse)
    let m3 := stepInstant m2 (.both 103)
      [.act false 0 .observe, .act false 0 (.cleanup cancelPass)]
    let c2 := stepProfile m0 (.both 102) (.deliver false 0 cancelResponse)
    let c3 := stepInstant c2 (.both 103)
      [.act false 0 .observe, .act false 0 (.cleanup cancelPass)]
    (m1.slots false).map (fun s => (s.leaseHeld, s.outcome)) = some (false, some .abandoned) ∧
    (m2.slots false).map (·.outcome) = some (some .abandoned) ∧
    m2.ingress.lateResponses = 1 ∧ m1.ingress.lateResponses = 0 ∧
    (m3.slots false).map (fun s => (s.observed.isSome, s.owned, slotAvailable s)) =
      some (false, [], true) ∧
    c2.ingress.lateResponses = 0 ∧
    (c2.slots false).map (fun s => (s.leaseHeld, s.outcome == some .abandoned,
      s.outcome.isSome)) = some (true, false, true) ∧
    (c3.slots false).map (fun s => (s.observed.isSome, slotAvailable s)) =
      some (true, false) := by
  decide +kernel

/-! ## Capacity drops and the installed receiver -/

/-- The runtime dispatches every server request through the checked admission. -/
theorem step_server_admit_checked (m : ProfileSystem) (raw : ClockSample) (req : ServerRequest)
    (reverseCanSend : Bool) :
    stepProfile m raw (.serverAdmit req reverseCanSend) =
      (serverAdmitChecked (closeAllDue m (raw.normalize m.monoNow)) req reverseCanSend).2 := rfl

/-- A request that passes every ordered check while the handler is busy is dropped with
`RESOURCE_EXHAUSTED` and commits nothing: the installed receiver, with its replay history, is
exactly as before, nothing is dispatched or counted as a check refusal, and only the frame's
return and the capacity refusal are recorded. -/
theorem busy_drop_commits_nothing (m : ProfileSystem) (req : ServerRequest) (send : Bool)
    (u : Uri) (k : ResultType) (registered : m.method = some (u, k)) (matched : req.method = u)
    (clean : (screenServer m.wallNow m.receiver m.plain req).decision.cause = none)
    (busy : m.handler.isSome = true) :
    serverAdmitChecked m req send = (.unmatched, unavailable m req .resourceExhausted) ∧
    (serverAdmitChecked m req send).2.receiver = m.receiver ∧
    (serverAdmitChecked m req send).2.handler = m.handler ∧
    (serverAdmitChecked m req send).2.dispatched = m.dispatched ∧
    (serverAdmitChecked m req send).2.ingress = m.ingress ∧
    (serverAdmitChecked m req send).2.refusals = m.refusals ++ [.resourceExhausted] := by
  have drop : capacityDrop m req = some .resourceExhausted := by
    simp [capacityDrop, registered, matched, clean, busy]
  simp [serverAdmitChecked, drop, unavailable]

/-- A request whose ID was already dispatched is dropped with `FAILED_PRECONDITION` on an idle
handler and commits nothing either. -/
theorem duplicate_drop_commits_nothing (m : ProfileSystem) (req : ServerRequest) (send : Bool)
    (u : Uri) (k : ResultType) (registered : m.method = some (u, k)) (matched : req.method = u)
    (clean : (screenServer m.wallNow m.receiver m.plain req).decision.cause = none)
    (idle : m.handler = none) (again : m.dispatched.contains req.id = true) :
    serverAdmitChecked m req send = (.unmatched, unavailable m req .failedPrecondition) ∧
    (serverAdmitChecked m req send).2.receiver = m.receiver ∧
    (serverAdmitChecked m req send).2.dispatched = m.dispatched ∧
    (serverAdmitChecked m req send).2.ingress = m.ingress ∧
    (serverAdmitChecked m req send).2.refusals = m.refusals ++ [.failedPrecondition] := by
  have listed : req.id ∈ m.dispatched := by simpa using again
  have drop : capacityDrop m req = some .failedPrecondition := by
    simp [capacityDrop, registered, matched, clean, idle, listed]
  simp [serverAdmitChecked, drop, unavailable]

/-- Whenever capacity does not drop the request, the checked admission is the ordered admission
itself: every refusal, including one that commits its screened stamp, and every dispatch is
unchanged. -/
theorem checked_admit_is_ordered (m : ProfileSystem) (req : ServerRequest) (send : Bool)
    (kept : capacityDrop m req = none) :
    serverAdmitChecked m req send = serverAdmit m req send := by
  simp [serverAdmitChecked, kept]

/-- A capacity drop is the ordered admission's own outcome with the receiver left uncommitted:
the verdict, the refusal code and the returned frame are the same, and the two results differ in
the installed receiver alone. -/
theorem capacity_drop_only_restores_receiver (m : ProfileSystem) (req : ServerRequest)
    (send : Bool) (why : UCode) (dropped : capacityDrop m req = some why) :
    (serverAdmitChecked m req send).1 = (serverAdmit m req send).1 ∧
    (serverAdmitChecked m req send).2 =
      { (serverAdmit m req send).2 with receiver := m.receiver } := by
  unfold capacityDrop at dropped
  cases registered : m.method with
  | none => simp [registered] at dropped
  | some pair =>
    obtain ⟨u, k⟩ := pair
    simp only [registered] at dropped
    split at dropped
    · cases dropped
    rename_i matched
    split at dropped
    · cases dropped
    rename_i clean
    have noCause : (screenServer m.wallNow m.receiver m.plain req).decision.cause = none := by
      cases c : (screenServer m.wallNow m.receiver m.plain req).decision.cause with
      | none => rfl
      | some _ => simp [c] at clean
    split at dropped
    · rename_i busy
      cases dropped
      have drop : capacityDrop m req = some .resourceExhausted := by
        simp [capacityDrop, registered, matched, noCause, busy]
      simp [serverAdmitChecked, drop, serverAdmit, registered, matched, noCause, busy,
        unavailable]
    · rename_i idle
      split at dropped
      · rename_i again
        cases dropped
        have listed : req.id ∈ m.dispatched := by simpa using again
        have drop : capacityDrop m req = some .failedPrecondition := by
          simp [capacityDrop, registered, matched, noCause, idle, listed]
        simp [serverAdmitChecked, drop, serverAdmit, registered, matched, noCause, idle, listed,
          unavailable]
      · cases dropped

/-- Held boundary. The governed `serverAdmit` is unchanged: called directly on a busy handler it
still installs the screened receiver before the capacity drop. The runtime no longer reaches it
on that path. -/
theorem raw_admit_busy_installs_screen (m : ProfileSystem) (req : ServerRequest) (send : Bool)
    (u : Uri) (k : ResultType) (registered : m.method = some (u, k)) (matched : req.method = u)
    (clean : (screenServer m.wallNow m.receiver m.plain req).decision.cause = none)
    (busy : m.handler.isSome = true) :
    (serverAdmit m req send).2.receiver =
      (screenServer m.wallNow m.receiver m.plain req).next := by
  simp [serverAdmit, registered, matched, clean, busy, unavailable]

section CapacityDropTraces
set_option maxRecDepth 9000

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Sender

private def busyMethod : Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }

private def busyCaller : Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }

private def busyKey : RouteKey := ⟨.request, 1, some (rawFields busyMethod), .explicitNone⟩

private def busyComp (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }

private def busyCallerId : Nat := (deriveID busyKey (rawFields busyCaller)).getD 0

private def busyReceiver : Option Receiver := do
  let role : SendingRole :=
    ⟨"srv", ⟨.response, 1, none, .explicitNone⟩, rawFields busyMethod, .unconfigured⟩
  let responder ← (openBoundResponder role none).toOption
  let caller : Relation := ⟨"cli", rawFields busyCaller, busyKey, .unconfigured⟩
  let table ← (rustTable ⟨busyKey, [caller], .unconfigured⟩ (fun _ => .counter)
    ⟨.asil, .e2e, .locked⟩ (fun _ => ⟨2, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized (busyComp .request)⟩

/-- A fresh protected request with message ID `id` and E2E counter `counter`. -/
private def busyRequest (id counter : Nat) : ServerRequest :=
  let sender : E2E.Sender := ⟨.ofNat 32 busyCallerId, 10, 11, counter, false⟩
  { id := id, method := busyMethod, source := busyCaller, createdAt := 100, ttl := 20,
    protection := busyReceiver.map (·.snapshot ⟨busyCallerId, [busyCallerId]⟩),
    payload := some (.serialized (busyComp .request).outer
      ((Serialized.sendProtected (busyComp .request) sender [1] true).2.toOption.getD []) true) }

/-- Request 1 (counter 2) arrives while the handler runs request 0 (counter 1)
and is dropped with `RESOURCE_EXHAUSTED`. The drop commits no replay state, so after the handler
completes the same request is admitted and dispatched, with no wire refusal answer. Replay
protection is intact: the already delivered counter 1 is still refused as repeated. The governed
`serverAdmit`, called directly, keeps the held behaviour and refuses the retry. -/
theorem busy_drop_retry_regression :
    let m0 := stepProfile { receiver := busyReceiver } (.both 100) (.register busyMethod .record)
    let m1 := stepProfile m0 (.both 101) (.serverAdmit (busyRequest 0 1) true)
    let m2 := stepProfile m1 (.both 101) (.serverAdmit (busyRequest 1 2) true)
    let m3 := stepProfile m2 (.both 102) (.serverComplete (.success [42]) true)
    let m4 := stepProfile m3 (.both 102) (.serverAdmit (busyRequest 1 2) true)
    let replay := stepProfile m3 (.both 102) (.serverAdmit (busyRequest 2 1) true)
    let raw := serverAdmit (stepProfile (serverAdmit m1 (busyRequest 1 2) true).2 (.both 102)
      (.serverComplete (.success [42]) true)) (busyRequest 1 2) true
    m1.dispatched = [0] ∧ m2.dispatched = [0] ∧ m2.refusals = [.resourceExhausted] ∧
    m2.ingress = m1.ingress ∧ m3.handler.isNone = true ∧
    m4.dispatched = [0, 1] ∧ m4.handler.isSome = true ∧
    m4.refusals = [.resourceExhausted] ∧ m4.serverAnswers.map (·.wireRefusal) = [none] ∧
    replay.dispatched = [0] ∧
    replay.serverAnswers.map (·.wireRefusal) = [none, some (.advisory, .repeated)] ∧
    raw.1 = .wireRefused (.refused .advisory .repeated) := by
  decide +kernel

end CapacityDropTraces

/-! ### `sameInput`: every serialized conjunct -/

section SameInputSerialized

open UPProtocol.Profile.Wires.Sender (RequestInput)

variable {α : Type} (src : UPProtocol.Wires.E2E.RawSource)
  (route : UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes)
  (e : Nat) (bs : UPProtocol.Wires.Bytes) (available : Bool)
  (d : UPProtocol.Wires.Serialized.Composition α) (a : UPProtocol.Wires.Replay.Arrival)
  (enc : Nat) (present readOK : Bool)

/-- A serialized observation matches only if all 18 conjuncts hold. -/
theorem sameInput_serialized_sound
    (h : sameInput src (.serialized route) (.serialized e bs available)
      (.serialized d a enc present readOK) = true) :
    present = true ∧ a.onTime = true ∧ a.formatOK = true ∧ (a.sender == src) = true ∧
      (a.payload == bs) = true ∧ (d.outer == enc) = true ∧ (route.outer == enc) = true ∧
      (e == enc) = true ∧ (d.inner.minimum == route.inner.minimum) = true ∧
      (d.inner.maximum == route.inner.maximum) = true ∧
      (d.inner.maxInput == route.inner.maxInput) = true ∧
      (d.inner.grammarMax == route.inner.grammarMax) = true ∧
      (d.inner.allocateRead == route.inner.allocateRead) = true ∧
      (d.described == route.described) = true ∧ (d.kind == route.kind) = true ∧
      (d.maxExtent == route.maxExtent) = true ∧ (d.routeBound == route.routeBound) = true ∧
      (readOK == available) = true := by
  simp only [sameInput, Payload.bytes, Payload.encoding, Bool.and_eq_true, and_assoc] at h
  exact h

/-- A differing inner input bound alone refuses the match, whatever the other fields. -/
theorem sameInput_serialized_maxInput
    (h : (d.inner.maxInput == route.inner.maxInput) = false) :
    sameInput src (.serialized route) (.serialized e bs available)
      (.serialized d a enc present readOK) = false := by
  simp [sameInput, h]

/-- A differing grammar bound alone refuses the match, whatever the other fields. -/
theorem sameInput_serialized_grammarMax
    (h : (d.inner.grammarMax == route.inner.grammarMax) = false) :
    sameInput src (.serialized route) (.serialized e bs available)
      (.serialized d a enc present readOK) = false := by
  simp [sameInput, h]

end SameInputSerialized

/-! ### `arrivalCopy` age reading -/

/-- A zero-TTL response copy never carries an age reading, whatever the wall clock. -/
theorem arrivalCopy_zero_ttl (ev : ArrivalEvidence) (o : Outer) (wall : Option Nat)
    (serial : Nat) (h : ev.response.ttl = 0) :
    (arrivalCopy ev o wall serial).ageRead = none := by
  simp [arrivalCopy, h]

/-- A positive-TTL response copy carries exactly the evidence's age reading at that wall
clock. -/
theorem arrivalCopy_ttl (ev : ArrivalEvidence) (o : Outer) (wall : Option Nat) (serial : Nat)
    (h : ev.response.ttl ≠ 0) :
    (arrivalCopy ev o wall serial).ageRead = ev.ageWall wall := by
  simp [arrivalCopy, h]

theorem control_no_detail (decode : UPProtocol.Execution.Bytes → Option ReceivedStatus)
    (bound row : Nat) (body : Option UPProtocol.Execution.Bytes) (h : 2 ≤ row) :
    readDetail decode bound row body = none := by
  simp [readDetail, show row ≠ 1 by omega]

theorem bound_before_read (decode : UPProtocol.Execution.Bytes → Option ReceivedStatus)
    (bound : Nat) (bs : UPProtocol.Execution.Bytes) (h : bound < bs.length) :
    readDetail decode bound 1 (some bs) = none := by simp [readDetail, Nat.not_le.mpr h]

theorem plain_selected (decode : UPProtocol.Execution.Bytes → Option ReceivedStatus)
    (bound : Nat) (b : Binding) (r : Request) (ev : ArrivalEvidence) (wall : Option Nat)
    (err : ev.response.code.getD 0 ≠ 0)
    (ok : ev.response.parsed = readDetail decode bound 1 ev.response.body) :
    checkPlainWith decode bound b r ev wall = .terminal := by
  simp [checkPlainWith, err, ok]

theorem plain_forged (decode : UPProtocol.Execution.Bytes → Option ReceivedStatus)
    (bound : Nat) (b : Binding) (r : Request) (ev : ArrivalEvidence) (wall : Option Nat)
    (err : ev.response.code.getD 0 ≠ 0)
    (bad : ev.response.parsed ≠ readDetail decode bound 1 ev.response.body) :
    checkPlainWith decode bound b r ev wall = .refused .wireCorrupt := by
  simp [checkPlainWith, err, bad]

#guard [2,3].all fun row =>
  (readDetail (fun _ => none) 16 row (some [0xff])).isNone &&
    (readDetail (fun _ => none) 16 row (some [])).isNone

end UPProtocol.Profile.Execution.Rpc
