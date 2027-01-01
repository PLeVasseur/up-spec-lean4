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

/-- Writing `s` to index `i` in `setSlot` returns `some s` when reading index `i`. -/
@[simp] theorem slots_setSlot_self (xs : List (Option ProfileSlot)) (i : Nat) (s : ProfileSlot) :
    ((setSlot xs i s)[i]?).join = some s := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih => cases xs <;> exact ih _

/-- Writing to index `i` in `setSlot` leaves every distinct index `j ≠ i` unchanged. -/
@[simp] theorem slots_setSlot_ne (xs : List (Option ProfileSlot)) (i j : Nat) (s : ProfileSlot)
    (hne : j ≠ i) :
    ((setSlot xs i s)[j]?).join = (xs[j]?).join := by
  induction i generalizing xs j with
  | zero =>
    cases j with
    | zero => exact absurd rfl hne
    | succ j => cases xs <;> rfl
  | succ i ih =>
    cases j with
    | zero => cases xs <;> rfl
    | succ j =>
      have hne' : j ≠ i := fun h => hne (congrArg Nat.succ h)
      cases xs with
      | nil => exact ih [] j hne'
      | cons x xs => exact ih xs j hne'

/-- `setSlot` extends the table only as far as `i + 1`. -/
theorem setSlot_length (xs : List (Option ProfileSlot)) (i : Nat) (s : ProfileSlot) :
    (setSlot xs i s).length = max xs.length (i + 1) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [setSlot]
  | succ i ih =>
    cases xs with
    | nil => simp [setSlot, ih []]
    | cons x xs => simp [setSlot, ih xs]

/-- Any populated slot key lies strictly below `m.slotTable.length`. -/
theorem slots_lt_length (m : ProfileSystem) (i : Nat) (s : ProfileSlot)
    (h : m.slots i = some s) : i < m.slotTable.length := by
  apply Classical.byContradiction
  intro hge
  have hnone : m.slotTable[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  simp [ProfileSystem.slots, hnone] at h

/-- Joining an `Option.map (Option.map f)` commutes with `Option.map f`. -/
@[simp] theorem option_join_map_map {α β : Type} (o : Option (Option α)) (f : α → β) :
    (o.map (Option.map f)).join = o.join.map f := by
  cases o with
  | none => rfl
  | some os => cases os <;> rfl

/-- Mapping `Option.map f` across `slotTable` maps `f` pointwise on `slots`. -/
theorem slots_map (xs : List (Option ProfileSlot)) (f : ProfileSlot → ProfileSlot)
    (i : Nat) :
    ((xs.map (Option.map f))[i]?).join = ((xs[i]?).join).map f := by
  rw [List.getElem?_map, option_join_map_map]

/-- Every delivered protected ordinary error comes through the correlated, sent tenure.
The verified retained packet supplies the actual bytes and both diagnostic projections. -/
theorem protected_ordinary_diagnostics_from_response (m : ProfileSystem) (i : Nat) (gen : Nat)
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
        simp [ProfileSystem.slots, applyTiedResponse, ha, hcheck, settleClaim, hl] at hout
        exact hout.symm
      | some peer =>
        by_cases he : s.expectedPeer = some peer <;>
          simp [ProfileSystem.slots, applyTiedResponse, ha, hcheck, settleClaim, hl,
            applyReport, he] at hout <;>
          exact hout.symm
    | some a =>
      cases hl : ev.lostDuringCheck with
      | none =>
        simp [ProfileSystem.slots, applyTiedResponse, ha, settleClaim, hl, recordClient,
          hopen] at hout
      | some peer =>
        by_cases he : s.expectedPeer = some peer
        · by_cases hreq : s.request.isNone
          · simp [ProfileSystem.slots, applyTiedResponse, ha, settleClaim, hl, recordClient,
              hopen, applyReport, he, hreq] at hout
          · simp [ProfileSystem.slots, applyTiedResponse, ha, settleClaim, hl, recordClient,
              hopen, applyReport, he, hreq] at hremote
        · simp [ProfileSystem.slots, applyTiedResponse, ha, settleClaim, hl, recordClient,
            hopen, applyReport, he] at hout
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
theorem closeDue_at_or_before_deadline_keeps_pending (m : ProfileSystem) (i : Nat)
    (s : ProfileSlot) (r : Request) (w : Nat)
    (hSlot : m.slots i = some s) (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hLe : w ≤ callDeadline r) :
    ((stepProfile m (ClockSample.both w) .closeDue).slots i).bind ProfileSlot.outcome =
      none := by
  have hNot : ¬ callDeadline r < w := Nat.not_lt.mpr hLe
  simp [ProfileSystem.slots] at hSlot
  simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both, ProfileSystem.slots,
    hSlot, closeSlotIfDue, hReq, hOpen, hNot]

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
theorem timer_step_keeps_pending (m : ProfileSystem) (i : Nat) (r : Request) (w : Nat)
    (e : ProfileEvent) (he : e.isTimer = true) (hLe : w ≤ callDeadline r)
    (h : ∃ s, m.slots i = some s ∧ s.request = some r ∧ s.outcome = none) :
    ∃ s, (stepProfile m (ClockSample.both w) e).slots i = some s ∧ s.request = some r ∧
      s.outcome = none := by
  obtain ⟨s, hSlot, hReq, hOpen⟩ := h
  have hNot : ¬ callDeadline r < w := Nat.not_lt.mpr hLe
  have hClose : closeSlotIfDue s w = { s with wallNow := w } := by
    simp [closeSlotIfDue, hReq, hOpen, hNot]
  simp only [ProfileSystem.slots] at hSlot
  cases e with
  | closeDue =>
    exact ⟨{ s with wallNow := w },
      by simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both,
        ProfileSystem.slots, hSlot, hClose],
      hReq, hOpen⟩
  | act j gen a =>
    cases a
    case closeDeadline =>
      by_cases hj : j = i
      · subst hj
        by_cases hg : gen = s.tenure
        · subst hg
          exact ⟨{ s with wallNow := w, timerDelivered := true },
            by simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both,
              ProfileSystem.slots, hSlot, driveProfile, driveSettled, drivePending,
              closeSlotIfDue, hReq, hOpen, hNot],
            hReq, hOpen⟩
        · exact ⟨{ s with wallNow := w },
            by simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both,
              ProfileSystem.slots, hSlot, driveProfile, closeSlotIfDue, hReq, hOpen, hNot, hg],
            hReq, hOpen⟩
      · exact ⟨{ s with wallNow := w },
          by cases hmj : m.slotTable[j]?.join <;>
            simp [stepProfile, closeAllDue, ClockSample.normalize, ClockSample.both,
              ProfileSystem.slots, hSlot, hClose, hmj, Ne.symm hj],
          hReq, hOpen⟩
    all_goals simp [ProfileEvent.isTimer] at he
  | _ => simp [ProfileEvent.isTimer] at he

/-- Pending preservation through ANY prefix of timer events at a readable `wall ≤ D`, in any
order and number: no timer form can expire a call at `wall = D`. -/
theorem timers_at_or_before_deadline_keep_pending (es : List ProfileEvent)
    (hT : ∀ e ∈ es, e.isTimer = true) (m : ProfileSystem) (i : Nat) (r : Request) (w : Nat)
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

private theorem expireIndex_monoNow (x : ProfileSystem) (i : Nat) :
    (expireIndexOnClockFailure x i).monoNow = x.monoNow := by
  unfold expireIndexOnClockFailure
  cases x.slots i with
  | none => rfl
  | some s => dsimp only; cases s.outcome <;> cases s.request <;> rfl

private theorem expireIndex_wallNow (x : ProfileSystem) (i : Nat) :
    (expireIndexOnClockFailure x i).wallNow = x.wallNow := by
  unfold expireIndexOnClockFailure
  cases x.slots i with
  | none => rfl
  | some s => dsimp only; cases s.outcome <;> cases s.request <;> rfl

private theorem expireIndex_slotTable_length (x : ProfileSystem) (i : Nat) :
    (expireIndexOnClockFailure x i).slotTable.length = x.slotTable.length := by
  unfold expireIndexOnClockFailure
  cases hi : x.slots i with
  | none => rfl
  | some s =>
    have hlt := slots_lt_length x i s hi
    dsimp only
    cases s.outcome <;> cases s.request
    · rfl
    · simp [setSlot_length]; omega
    · rfl
    · rfl

private theorem foldl_expireIndex_monoNow (idxs : List Nat) (x : ProfileSystem) :
    (idxs.foldl expireIndexOnClockFailure x).monoNow = x.monoNow := by
  induction idxs generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih, expireIndex_monoNow]

private theorem foldl_expireIndex_wallNow (idxs : List Nat) (x : ProfileSystem) :
    (idxs.foldl expireIndexOnClockFailure x).wallNow = x.wallNow := by
  induction idxs generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih, expireIndex_wallNow]

private theorem foldl_expireIndex_slotTable_length (idxs : List Nat) (x : ProfileSystem) :
    (idxs.foldl expireIndexOnClockFailure x).slotTable.length = x.slotTable.length := by
  induction idxs generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih, expireIndex_slotTable_length]

private theorem closeAllDue_monoNow (m : ProfileSystem) (clk : ClockSample) :
    (closeAllDue m (clk.normalize m.monoNow)).monoNow =
      match (clk.normalize m.monoNow).mono with
      | some mn => max m.monoNow mn
      | none => m.monoNow := by
  unfold closeAllDue
  cases (clk.normalize m.monoNow).wall with
  | some _ => rfl
  | none => dsimp only [expireAllOnClockFailure]; rw [foldl_expireIndex_monoNow] ; rfl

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

private theorem expireIndex_other_closed (m : ProfileSystem) (i j : Nat) (hne : i ≠ j)
    (h : ∀ s r, m.slots j = some s → s.outcome = none → s.request ≠ some r) :
    ∀ s r, (expireIndexOnClockFailure m i).slots j = some s → s.outcome = none →
      s.request ≠ some r := by
  intro s r hs ho
  unfold expireIndexOnClockFailure at hs
  cases hi : m.slots i with
  | none => rw [hi] at hs; exact h s r hs ho
  | some si =>
    rw [hi] at hs
    dsimp only at hs
    cases hoi : si.outcome <;> cases hri : si.request <;> rw [hoi, hri] at hs
    · exact h s r hs ho
    · simp only [ProfileSystem.slots, slots_setSlot_ne _ _ _ _ hne.symm] at hs
      exact h s r hs ho
    · exact h s r hs ho
    · exact h s r hs ho

private theorem expireIndex_noop_of_closed (m : ProfileSystem) (i : Nat)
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

private theorem expireIndex_closes_self (m : ProfileSystem) (i : Nat) :
    ∀ s r, (expireIndexOnClockFailure m i).slots i = some s → s.outcome = none →
      s.request ≠ some r := by
  intro s r hs ho
  unfold expireIndexOnClockFailure at hs
  cases hi : m.slots i with
  | none => simp [hi] at hs
  | some si =>
    rw [hi] at hs
    dsimp only at hs
    cases hoi : si.outcome <;> cases hri : si.request <;> rw [hoi, hri] at hs
    · rw [hi] at hs; cases hs; simp [hri]
    · simp only [ProfileSystem.slots, slots_setSlot_self, Option.some.injEq] at hs
      subst hs; simp [expireSlotOnClockFailure, hoi, hri] at ho
    · rw [hi] at hs; cases hs; simp [hoi] at ho
    · rw [hi] at hs; cases hs; simp [hoi] at ho

private theorem foldl_expireIndex_preserves_closed (idxs : List Nat) (m : ProfileSystem) (j : Nat)
    (h : ∀ s r, m.slots j = some s → s.outcome = none → s.request ≠ some r) :
    ∀ s r, (idxs.foldl expireIndexOnClockFailure m).slots j = some s → s.outcome = none →
      s.request ≠ some r := by
  induction idxs generalizing m with
  | nil => exact h
  | cons k ks ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases hkj : k = j
    · subst hkj; exact expireIndex_closes_self m k
    · exact expireIndex_other_closed m k j hkj h

private theorem foldl_expireIndex_closes_mem (idxs : List Nat) (m : ProfileSystem) (j : Nat)
    (hmem : j ∈ idxs) :
    ∀ s r, (idxs.foldl expireIndexOnClockFailure m).slots j = some s → s.outcome = none →
      s.request ≠ some r := by
  induction idxs generalizing m with
  | nil => cases hmem
  | cons k ks ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact foldl_expireIndex_preserves_closed ks _ j (expireIndex_closes_self m j)
    · exact ih _ htail

private theorem expireAll_closes_all (m : ProfileSystem) :
    ∀ i s r, (expireAllOnClockFailure m).slots i = some s → s.outcome = none →
      s.request ≠ some r := by
  intro i s r hs ho
  by_cases hlt : i < m.slotTable.length
  · exact foldl_expireIndex_closes_mem (List.range m.slotTable.length) m i
      (List.mem_range.mpr hlt) s r hs ho
  · have hlen : (expireAllOnClockFailure m).slotTable.length = m.slotTable.length :=
      foldl_expireIndex_slotTable_length _ m
    have hnone : (expireAllOnClockFailure m).slotTable[i]? = none :=
      List.getElem?_eq_none (by omega)
    simp [ProfileSystem.slots, hnone] at hs

private theorem foldl_expireIndex_noop_of_all_closed (idxs : List Nat) (m : ProfileSystem)
    (h : ∀ i s r, m.slots i = some s → s.outcome = none → s.request ≠ some r) :
    idxs.foldl expireIndexOnClockFailure m = m := by
  induction idxs with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, expireIndex_noop_of_closed m k (h k)]
    exact ih

private theorem expireAll_noop_of_all_closed (m : ProfileSystem)
    (h : ∀ i s r, m.slots i = some s → s.outcome = none → s.request ≠ some r) :
    expireAllOnClockFailure m = m :=
  foldl_expireIndex_noop_of_all_closed (List.range m.slotTable.length) m h

private theorem foldl_expireIndex_single_pending (idxs : List Nat) (hnd : idxs.Nodup)
    (m : ProfileSystem) (i : Nat) (hmem : i ∈ idxs)
    (hOther : ∀ j, j ≠ i → ∀ s r, m.slots j = some s → s.outcome = none → s.request ≠ some r) :
    idxs.foldl expireIndexOnClockFailure m = expireIndexOnClockFailure m i := by
  induction idxs generalizing m with
  | nil => cases hmem
  | cons k ks ih =>
    rw [List.foldl_cons]
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd'⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · apply foldl_expireIndex_noop_of_all_closed
      intro j s r hs ho
      by_cases hj : j = i
      · subst hj; exact expireIndex_closes_self m j s r hs ho
      · exact expireIndex_other_closed m i j (Ne.symm hj) (hOther j hj) s r hs ho
    · have hki : k ≠ i := fun h => hnotmem (h ▸ hmem')
      rw [expireIndex_noop_of_closed m k (hOther k hki)]
      exact ih hnd' m hmem' hOther

private theorem expireAll_single_pending (m : ProfileSystem) (i : Nat) (s : ProfileSlot)
    (hSlot : m.slots i = some s)
    (hOther : ∀ j, j ≠ i → m.slots j = none) :
    expireAllOnClockFailure m = expireIndexOnClockFailure m i := by
  apply foldl_expireIndex_single_pending (List.range m.slotTable.length) List.nodup_range m i
    (List.mem_range.mpr (slots_lt_length m i s hSlot))
  intro j hne sj r hsj _
  rw [hOther j hne] at hsj
  cases hsj

private theorem closeAllDue_none_single_pending (m : ProfileSystem) (clk : ClockSample)
    (hWall : clk.wall = none) (i : Nat) (s : ProfileSlot)
    (hSlot : m.slots i = some s) (hOther : ∀ j, j ≠ i → m.slots j = none) :
    closeAllDue m clk =
      expireIndexOnClockFailure
        { m with
          monoNow := match clk.mono with
            | some mn => max m.monoNow mn
            | none => m.monoNow
          wallNow := none } i := by
  unfold closeAllDue
  rw [hWall]
  exact expireAll_single_pending _ i s hSlot hOther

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
    have hSlots : t.slotTable.map (Option.map fun s => closeSlotIfDue s w) = t.slotTable := by
      dsimp only [t, closeAllDue]
      rw [hw1]
      dsimp only
      rw [List.map_map]
      apply List.map_congr_left
      intro os _
      cases os with
      | none => rfl
      | some s => simp [closeSlotIfDue_idem]
    have hWall : t.wallNow = some w := by
      dsimp only [t, closeAllDue]; rw [hw1]
    have hBase : ∀ (x : ProfileSystem) (n : Nat), n = x.monoNow → x.wallNow = some w →
        x.slotTable.map (Option.map fun s => closeSlotIfDue s w) = x.slotTable →
        { x with
          monoNow := n, wallNow := some w,
          slotTable := x.slotTable.map (Option.map fun s => closeSlotIfDue s w) } = x := by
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
      dsimp only [expireAllOnClockFailure]
      rw [foldl_expireIndex_wallNow]
    have hAll : ∀ i s r, t.slots i = some s → s.outcome = none → s.request ≠ some r := by
      dsimp only [t, closeAllDue]
      rw [hw1]
      exact expireAll_closes_all _
    have hBase : ∀ (x : ProfileSystem) (n : Nat), n = x.monoNow → x.wallNow = none →
        { x with monoNow := n, wallNow := none } = x := by
      intro x n hn hwx; cases x; simp only at hn hwx ⊢; simp [hn, hwx]
    unfold closeAllDue
    rw [hw2]
    dsimp only
    cases hm : (clk.normalize t.monoNow).mono with
    | none =>
      rw [hBase t _ rfl hWall, expireAll_noop_of_all_closed t hAll]
    | some mn =>
      have hM : max t.monoNow mn = t.monoNow := by
        change (match (clk.normalize t.monoNow).mono with
          | some mn => max t.monoNow mn | none => t.monoNow) = t.monoNow at hMono
        rw [hm] at hMono; exact hMono
      rw [hBase t _ hM hWall, expireAll_noop_of_all_closed t hAll]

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

private theorem deliverIngress_preserves_clock (m : ProfileSystem) (i : Nat) (gen : Nat)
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
      have hSlots : m1.slotTable.map (Option.map fun s => closeSlotIfDue s w) = m1.slotTable := by
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_map]
        cases hget : m1.slotTable[i]? with
        | none => rfl
        | some os =>
          cases os with
          | none => rfl
          | some s =>
            have hslot : m1.slots i = some s := by simp [ProfileSystem.slots, hget]
            simp [hSW w hw i s hslot]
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
        rw [hBase _ rfl, expireAll_noop_of_all_closed m1 (hSN hw)]
      | some mn =>
        simp only [hm] at hM'
        rw [hBase _ hM', expireAll_noop_of_all_closed m1 (hSN hw)]
  have hTW : t.wallNow = clk.wall := by
    dsimp only [t, closeAllDue]
    cases hw : clk.wall with
    | some w => simp [ClockSample.normalize, hw]
    | none =>
      simp only [ClockSample.normalize, hw, expireAllOnClockFailure]
      rw [foldl_expireIndex_wallNow]
  have hTSW : ∀ w, clk.wall = some w → ∀ i s, t.slots i = some s → closeSlotIfDue s w = s := by
    intro w hw i s hs
    dsimp only [t, closeAllDue] at hs
    simp only [ClockSample.normalize, hw, ProfileSystem.slots, slots_map] at hs
    cases hm : (m.slotTable[i]?).join with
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
    exact expireAll_closes_all _ i s r hs ho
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
          simp only [ProfileSystem.slots, slots_setSlot_self, Option.some.injEq] at hs
          subst hs
          exact beginProfileCall_closed _ _ w args expPeer binding
        · simp only [ProfileSystem.slots, slots_setSlot_ne _ _ _ _ hij] at hs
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
          simp only [ProfileSystem.slots, slots_setSlot_self, Option.some.injEq] at hs
          subst hs
          have hsc := hTSW w hw i sj hj
          unfold driveProfile
          split
          · exact hsc
          · rw [hsc]; exact driveSettled_preserves_closed_wall sj w a hsc
        · simp only [ProfileSystem.slots, slots_setSlot_ne _ _ _ _ hij] at hs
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
          have hs' : ((setSlot t.slotTable j
              (settleClaim (applyTiedResponse sj r ev (some w)).1 ev (some w)))[i]?).join =
              some s := by
            cases h2 : (applyTiedResponse sj r ev (some w)).2 with
            | none => rw [h2] at hs; exact hs
            | some cause => rw [h2] at hs; exact hs
          by_cases hij : i = j
          · subst hij
            simp only [slots_setSlot_self, Option.some.injEq] at hs'
            subst hs'
            apply settled_preserves_closed_wall
            exact applyTiedResponse_preserves_closed_wall sj r ev w (hTSW w hw i sj hj)
          · simp only [slots_setSlot_ne _ _ _ _ hij] at hs'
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
          simp only [ProfileSystem.slots, slots_setSlot_self, Option.some.injEq] at hs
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
        · simp only [ProfileSystem.slots, slots_setSlot_ne _ _ _ _ hij] at hs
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
theorem equal_time_success_at_deadline_wins (m : ProfileSystem) (i : Nat)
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
  simp only [ProfileSystem.slots] at hSlot
  simp [stepInstant, stepProfile, ClockSample.both, ClockSample.normalize, closeAllDue,
      ProfileSystem.slots, hSlot, hClose, deliverIngress, tie, applyTiedResponse, ha, hv, hc]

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
back), a single pending call in slot `i` with every other slot empty expires with cause
`clockReadFailed`. Its refusal diagnostic is
`timeoutDiagnostic`, and exactly one deadline-clock failure is counted for it. -/
theorem failed_wall_read_expires_pending (m : ProfileSystem) (i : Nat) (s : ProfileSlot)
    (r : Request) (raw : ClockSample) (hWall : raw.wall = none)
    (hSlot : m.slots i = some s) (hReq : s.request = some r) (hOpen : s.outcome = none)
    (hOther : ∀ j, j ≠ i → m.slots j = none) :
    let m' := stepProfile m raw .closeDue
    (m'.slots i).bind ProfileSlot.outcome =
      some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
    (m'.slots i).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    (m'.slots i).bind ProfileSlot.timeoutDiag = some (timeoutDiagnostic s) ∧
    m'.ingress.deadlineClockFailures = m.ingress.deadlineClockFailures + 1 ∧
    m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals := by
  have hNormWall : (raw.normalize m.monoNow).wall = none := hWall
  have hSlot' : m.slotTable[i]?.join = some s := hSlot
  dsimp only
  simp only [stepProfile]
  rw [closeAllDue_none_single_pending m (raw.normalize m.monoNow) hNormWall i s hSlot hOther]
  simp [expireIndexOnClockFailure, ProfileSystem.slots, hSlot', hOpen, hReq,
    expireSlotOnClockFailure, IngressCounters.totalClientRefusals]

/-- An empty instant observes its clock sample: strictly past `D` a pending call in slot `i`
expires with `deadlinePassed` at `D`, and on a failed required wall-clock read it expires with
`clockReadFailed`. The exact single-failure count assumes every other slot is empty. -/
theorem empty_instant_closes (m : ProfileSystem) (i : Nat) (s : ProfileSlot) (r : Request)
    (hSlot : m.slots i = some s) (hReq : s.request = some r) (hOpen : s.outcome = none) :
    (∀ clk w, clk.wall = some w → callDeadline r < w →
      let m' := stepInstant m clk []
      (m'.slots i).bind ProfileSlot.outcome =
        some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
      (m'.slots i).bind ProfileSlot.logicalClosedAt = some (callDeadline r) ∧
      (m'.slots i).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
      (m'.slots i).bind ProfileSlot.timeoutDiag = some (timeoutDiagnostic s)) ∧
    (∀ clk, clk.wall = none → (∀ j, j ≠ i → m.slots j = none) →
      let m' := stepInstant m clk []
      (m'.slots i).bind ProfileSlot.outcome =
        some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded)) ∧
      (m'.slots i).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
      (m'.slots i).bind ProfileSlot.timeoutDiag = some (timeoutDiagnostic s) ∧
      m'.ingress.deadlineClockFailures = m.ingress.deadlineClockFailures + 1 ∧
      m'.ingress.totalClientRefusals = m.ingress.totalClientRefusals) := by
  refine ⟨?_, ?_⟩
  · intro clk w hWall hPast
    have hSlot' : (m.slotTable[i]?).join = some s := hSlot
    simp [stepInstant, stepProfile, closeAllDue, ClockSample.normalize, hWall,
      ProfileSystem.slots, hSlot', closeSlotIfDue, hReq, hOpen, hPast]
  · intro clk hWall hOther
    simpa [stepInstant] using
      failed_wall_read_expires_pending m i s r clk hWall hSlot hReq hOpen hOther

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
theorem peer_tie_mismatch_leaves_slot_untouched (m : ProfileSystem) (i : Nat)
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
  exact ⟨rfl, trivial, by omega⟩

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
theorem deliverIngress_ledger_exact (m : ProfileSystem) (i : Nat) (gen : Nat)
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
theorem deliverIngress_route_ledger_exact (m : ProfileSystem) (i : Nat) (gen : Nat)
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
theorem deliverIngress_response_ledger_exact (m : ProfileSystem) (i : Nat) (g : Nat)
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
theorem tied_route_fault (m : ProfileSystem) (i : Nat) (g : Nat) (ev : ArrivalEvidence)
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
theorem tied_route_postTo (m : ProfileSystem) (i : Nat) (g : Nat) (ev : ArrivalEvidence)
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
theorem deliverIngress_refusal_conservation (m : ProfileSystem) (i : Nat) (gen : Nat)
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
theorem late_response_counts_once_and_preserves_slots (m : ProfileSystem) (i : Nat)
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
  dsimp only
  unfold deliverIngress
  rw [hTie]
  exact ⟨by simp [recordClient, IngressCounters.recordClientRefusal], rfl⟩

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
theorem late_dispositions_agree {α : Type} (m : ProfileSystem) (i : Nat) (gen : Nat)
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
    unfold deliverIngress
    rw [ex]
    exact ⟨by simp [recordClient, IngressCounters.recordClientRefusal], rfl⟩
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
single pending call in slot `i` with every other slot empty. -/
theorem due_dispositions_agree {α : Type} (m : ProfileSystem) (i : Nat) (gen : Nat)
    (ev : ArrivalEvidence) (s : ProfileSlot) (r : Request) (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (d : UPProtocol.Wires.Serialized.Composition α)
    (p : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (ctx : ProfileContext) (a : Agreement) (f : Frame) (raw : ClockSample)
    (slot : m.slots i = some s) (other : ∀ j, j ≠ i → m.slots j = none)
    (request : s.request = some r) (pendingSlot : s.outcome = none)
    (open_ : c.openCall = true) (deadline : c.deadline = callDeadline r)
    (instant : raw.wall = k.wall) (due : ∀ t, k.wall = some t → callDeadline r < t) :
    let sr := receiveReplyArbitrated c tie d p k true
    let nr := (assessCopy ctx (.reply c tie) a f k.wall).1
    let h := stepProfile m raw (.deliver i gen ev)
    sr.tieDebit = some .late ∧ sr.charge = none ∧ sr.gates = [] ∧
    sr.update.call.openCall = false ∧ sr.update.call.last = c.last ∧
    nr.tieDebit = some .late ∧ nr.charge = none ∧ nr.gates = [] ∧
    h.ingress.lateResponses = m.ingress.lateResponses + 1 ∧
    h.ingress.undeclaredSource = m.ingress.undeclaredSource ∧
    (h.slots i).bind ProfileSlot.outcome =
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
    have failed : (raw.normalize m.monoNow).wall = none := instant.trans wall
    have slot' : m.slotTable[i]?.join = some s := slot
    simp only [stepProfile]
    rw [closeAllDue_none_single_pending m (raw.normalize m.monoNow) failed i s slot other]
    simp [expireIndexOnClockFailure, ProfileSystem.slots, slot', request, pendingSlot,
      expireSlotOnClockFailure, deliverIngress, checkTenureTie, recordClient,
      IngressCounters.recordClientRefusal]
  | some t =>
    have read : raw.wall = some t := instant.trans wall
    have late := due t wall
    have slot' : (m.slotTable[i]?).join = some s := slot
    simp [stepProfile, closeAllDue, ClockSample.normalize, read, ProfileSystem.slots, slot',
      closeSlotIfDue, request, pendingSlot, late, deliverIngress, checkTenureTie, recordClient,
      IngressCounters.recordClientRefusal]

end DueBridge

/-- End-to-end zero TTL exclusion, independent of protection, later checks or a lost peer. -/
theorem zero_ttl_never_debited (m : ProfileSystem) (i : Nat) (g : Nat)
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
theorem peer_mismatch_inert (m : ProfileSystem) (i : Nat) (g : Nat) (ev : ArrivalEvidence)
    (h : checkTenureTie (m.slots i) g ev = .peerMismatch) :
    (deliverIngress m i g ev).slots = m.slots := by
  unfold deliverIngress
  rw [h]
  rfl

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


open UPProtocol.Wires.E2E
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Sender

end SourceBindingTraces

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
theorem expireIndex_same (m : ProfileSystem) (i : Nat) :
    (expireIndexOnClockFailure m i).serverAnswers = m.serverAnswers ∧
      (expireIndexOnClockFailure m i).answerNext = m.answerNext := by
  unfold expireIndexOnClockFailure
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

private theorem foldl_expireIndex_same (idxs : List Nat) (m : ProfileSystem) :
    (idxs.foldl expireIndexOnClockFailure m).serverAnswers = m.serverAnswers ∧
      (idxs.foldl expireIndexOnClockFailure m).answerNext = m.answerNext := by
  induction idxs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons k ks ih =>
    rw [List.foldl_cons]
    have h1 := expireIndex_same m k
    have h2 := ih (expireIndexOnClockFailure m k)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Applying the step's clock sample leaves the answer history alone. -/
theorem closeAllDue_same (m : ProfileSystem) (clk : ClockSample) :
    (closeAllDue m clk).serverAnswers = m.serverAnswers ∧
      (closeAllDue m clk).answerNext = m.answerNext := by
  unfold closeAllDue
  cases clk.wall with
  | some w => exact ⟨rfl, rfl⟩
  | none => exact foldl_expireIndex_same _ _

/-- Client arrivals leave the server answer history alone. -/
theorem deliverIngress_same (m : ProfileSystem) (i : Nat) (g : Nat) (ev : ArrivalEvidence) :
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
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩

section PacketTraces


end PacketTraces
section MoreTraces


private def peer : PeerTie := ⟨pMeth,7⟩

end MoreTraces

section ServerTraces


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

/-- A failed required clock read on a pending call keys the expiry by the retained
response route's method, else by the requested method, exactly as `recordClient` keys refusals
(`req~ssr-clock-failure-counted~1`, `req~ssr-rpc-refused-counted~1`). -/
theorem expireIndexOnClockFailure_routeFaults (m : ProfileSystem) (i : Nat) (s : ProfileSlot)
    (r : Request) (hs : m.slots i = some s) (pending : s.outcome = none)
    (req : s.request = some r) :
    (expireIndexOnClockFailure m i).routeFaults =
      bumpFault m.routeFaults ((s.responseRoute.map ResponseRoute.method).getD r.method)
        .deadlineClockFailure := by
  simp [expireIndexOnClockFailure, hs, pending, req]

/-- With no retained route: the requested method keys the expiry. -/
theorem expireIndexOnClockFailure_no_route (m : ProfileSystem) (i : Nat) (s : ProfileSlot)
    (r : Request) (hs : m.slots i = some s) (pending : s.outcome = none)
    (req : s.request = some r) (none_route : s.responseRoute = none) :
    (expireIndexOnClockFailure m i).routeFaults =
      bumpFault m.routeFaults r.method .deadlineClockFailure := by
  simp [expireIndexOnClockFailure, hs, pending, req, none_route]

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
theorem late_response_after_lease_drop (m : ProfileSystem) (i : Nat) (s : ProfileSlot)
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


open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Sender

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

end UPProtocol.Profile.Execution.Rpc
