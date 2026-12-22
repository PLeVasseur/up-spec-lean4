import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Thm.Wires.Rpc
import UPProtocol.Thm.Wires.Slots

/-!
# Profile E2E RPC frame-and-timeout arbitration, finality and diagnostic policy proofs

Proves with the one-boundary rule at `D` (`req~ssr-wait-returns~5`):
* Timely terminal success at exact deadline `D` wins (no expiry).
* A still-pending observation at `D` commits nothing, so a same-instant terminal response at `D`
  still commits.
* An advisory at `D` is recorded and leaves the call pending at `D`; the first decision strictly
  after `D` closes it naming that advisory.
* A membership refusal strictly after `D`, or a failed wall-clock read (`now = none`), preserves
  its membership short-circuit (no TTL check on the frame) AND closes the due call via the
  independent timer step.
* Once committed, later timers and clock failures leave the committed call untouched.

Also proves the Rust finality instantiation, exact OI4 strict older-incarnation applicability
and exclusion (`req~ssr-e2e-older-incarnation-refused~1`,
`req~ssr-e2e-older-incarnation-not-other-routes~1`), and figure ceiling.

## Main theorems

* `arbitrate_success_at_deadline_wins`,
  `arbitrate_still_pending_at_deadline_then_same_instant_commits`,
  `arbitrate_advisory_at_deadline_pending`, `arbitrate_advisory_closes_after_deadline`,
  `arbitrate_membership_after_deadline_closes`, `arbitrate_clock_failure_expires_pending`,
  `arbitrate_late_arrival_expires`, `arbitrate_committed_preserved`.
* `profile_answer_rust_final`, `rust_policy_eligible`, `rust_policy_strict_iff`,
  `rust_policy_strict_applies_asil_enforce_locked`, `rust_policy_strict_excluded_other_routes`,
  `rust_table_ceiling`.
-/

namespace UPProtocol.Profile.Wires.Rpc

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Rpc

/-- A call is due exactly when it is open and the instant is strictly past `D` or unreadable.
At `t = D`, and at every earlier readable instant, an open call is not due; a closed call is
never due. -/
theorem call_due_iff (c : Client) (now : Option Nat) :
    callDue c now = true ↔ c.openCall = true ∧ ∀ t, now = some t → c.deadline < t := by
  unfold callDue
  cases now <;> simp

/-- A due call expires first, whatever the event of that instant is. The call closes with the
claim revoked and names exactly the cause it had before this instant: its last timely refusal
and advisory are untouched, so a late or unreadable arrival can neither complete the call nor
replace its expiry diagnostic (`req~ssr-rpc-ttl-end-names-last-refusal~3`). -/
theorem arbitrate_due_expires_first {α : Type} (c : Client) (now : Option Nat)
    (ev : Event c α) (due : callDue c now = true) :
    let u := arbitrateStep c now ev
    u = Rpc.step (α := Unit) c now .timer ∧
    u.call.openCall = false ∧ u.call.claimed = false ∧ u.call.last = c.last ∧
    u.call.advisory = c.advisory ∧ u.timeout = some (timeoutName c) := by
  have parts : c.openCall = true ∧ now.all (fun t => decide (c.deadline < t)) = true := by
    simpa [callDue] using due
  simp [arbitrateStep, due, Rpc.step, parts.1, parts.2, timeoutName]

/-- On a call that is not due the arbitration is exactly the neutral frame step. -/
theorem arbitrate_timely_is_step {α : Type} (c : Client) (now : Option Nat) (ev : Event c α)
    (timely : callDue c now = false) : arbitrateStep c now ev = Rpc.step c now ev := by
  simp [arbitrateStep, timely]

/-- A timely terminal success at exact deadline `D` wins and is not expired. -/
theorem arbitrate_success_at_deadline_wins {α : Type} {c : Client} (token : Claim c) (v : α) :
    let u := arbitrateStep c (some c.deadline) (.arrival token (.ok (.value v)))
    u.call.openCall = false ∧ u.timeout = none := by
  simp [arbitrateStep, callDue, Rpc.step, Rpc.accept, Rpc.claimed]

/-- Under `req~ssr-wait-returns~5`, a still-false check at exact deadline `t = D` commits
nothing, so a qualifying terminal response serialized at the same instant `t = D` still
commits with no expiry. -/
theorem arbitrate_still_pending_at_deadline_then_same_instant_commits {α : Type} {c : Client}
    (token : Claim c) (v : α) :
    let u1 := arbitrateStep (α := Unit) c (some c.deadline) .timer
    u1 = {call := c} ∧
    let u2 := arbitrateStep c (some c.deadline) (.arrival token (.ok (.value v)))
    u2.call.openCall = false ∧ u2.timeout = none := by
  simp [arbitrateStep, callDue, Rpc.step, Rpc.accept, Rpc.claimed]

/-- An advisory at exactly `D` is recorded and the call stays pending: the
still-pending observation at `D` commits nothing. -/
theorem arbitrate_advisory_at_deadline_pending {α : Type} {c : Client} (token : Claim c)
    (k : Nat) :
    let u := arbitrateStep (α := α) c (some c.deadline) (.arrival token (.ok (.advisory k)))
    u.call.openCall = true ∧ u.call.advisory = some k ∧ u.timeout = none := by
  simp [arbitrateStep, callDue, Rpc.step, Rpc.accept, Rpc.claimed, token.pending]

/-- After an advisory at `D`, the first decision strictly after `D` closes the
call naming that advisory. -/
theorem arbitrate_advisory_closes_after_deadline {α : Type} {c : Client} (token : Claim c)
    (k t : Nat) (late : c.deadline < t) :
    let u := arbitrateStep (α := α) c (some c.deadline) (.arrival token (.ok (.advisory k)))
    let v := arbitrateStep (α := Unit) u.call (some t) .timer
    v.call.openCall = false ∧ v.timeout = some (.advisory k) := by
  simp [arbitrateStep, callDue, Rpc.step, Rpc.accept, Rpc.claimed, Rpc.timeoutName,
    token.pending, late]

/-- A refusal that arrives strictly after `D`, membership included, closes the due call without
being recorded: the call names the cause it had at `D`, never the late frame's. -/
theorem arbitrate_membership_after_deadline_closes {α : Type} {c : Client} (token : Claim c)
    (now : Nat) (hDue : c.deadline < now) (why : Failure) :
    let u := arbitrateStep (α := α) c (some now) (.arrival token (.error why))
    u.call.openCall = false ∧ u.call.last = c.last ∧ u.timeout = some (timeoutName c) := by
  have due : callDue c (some now) = true := by simp [callDue, token.pending, hDue]
  have h := arbitrate_due_expires_first (α := α) c (some now) (.arrival token (.error why)) due
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- A membership refusal at exactly `D` leaves the call pending. -/
theorem arbitrate_membership_at_deadline_pending {α : Type} {c : Client} (token : Claim c) :
    let u := arbitrateStep (α := α) c (some c.deadline) (.arrival token (.error .membership))
    u.call.openCall = true ∧ u.timeout = none := by
  simp [arbitrateStep, callDue, Rpc.step, Rpc.refuse, Rpc.claimed, token.pending]

/-- A timely refusal is recorded and leaves the call pending; it is then the cause that a later
expiry names. A refusal at a late instant never takes its place. -/
theorem arbitrate_timely_refusal_named_at_expiry {α : Type} {c : Client} (token : Claim c)
    (t later : Nat) (timely : t ≤ c.deadline) (late : c.deadline < later)
    (why other : Failure) (quiet : c.advisory = none) :
    let u := arbitrateStep (α := α) c (some t) (.arrival token (.error why))
    (why ≠ .ttl ∧ why ≠ .clockFailure → u.call.openCall = true ∧ u.call.last = some why ∧
      ∀ token' : Claim u.call,
        (arbitrateStep (α := α) u.call (some later) (.arrival token' (.error other))).timeout =
          some (.refusal why)) := by
  intro u named
  have open_ : callDue c (some t) = false := by simp [callDue, Nat.not_lt.mpr timely]
  have shape : u = {call := refuse token why} := by
    show arbitrateStep c (some t) (.arrival token (.error why)) = _
    rw [arbitrate_timely_is_step c _ _ open_]
    cases why <;> simp_all [Rpc.step]
  refine ⟨by rw [shape]; exact token.pending, by rw [shape]; rfl, fun token' => ?_⟩
  have due : callDue u.call (some later) = true := by
    simp [callDue, shape, Rpc.refuse, Rpc.claimed, late, token.pending]
  have h := arbitrate_due_expires_first (α := α) u.call (some later)
    (.arrival token' (.error other)) due
  rw [h.2.2.2.2.2]
  simp [shape, timeoutName, Rpc.refuse, Rpc.claimed, quiet]

/-- Under `req~ssr-wait-returns~5`, a failed wall-clock read (`now = none`) expires a
still-pending call before any frame of that instant: the refusal is not recorded, and the call
names the cause it already had. -/
theorem arbitrate_clock_failure_expires_pending {α : Type} {c : Client} (token : Claim c)
    (why : Failure) :
    let u := arbitrateStep (α := α) c none (.arrival token (.error why))
    u.call.openCall = false ∧ u.call.last = c.last ∧ u.timeout = some (timeoutName c) := by
  have due : callDue c none = true := by simp [callDue, token.pending]
  have h := arbitrate_due_expires_first (α := α) c none (.arrival token (.error why)) due
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Under `req~ssr-wait-returns~5`, first readiness observed strictly after `D` (`t > D`) is
too late and commits expiry rather than accepting the value. -/
theorem arbitrate_late_arrival_expires {α : Type} {c : Client} (token : Claim c) (v : α)
    (t : Nat) (late : c.deadline < t) :
    let u := arbitrateStep c (some t) (.arrival token (.ok (.value v)))
    u.call.openCall = false ∧ u.timeout = some (timeoutName {c with claimed := false}) := by
  simp [arbitrateStep, callDue, Rpc.step, token.pending, late]

/-- Under `req~ssr-wait-returns~5`, once a call has committed (`openCall = false`), neither a
subsequent late timer nor a failed clock read alters it or emits a second timeout. -/
theorem arbitrate_committed_preserved (c : Client) (now : Option Nat)
    (closed : c.openCall = false) :
    arbitrateStep (α := Unit) c now .timer = {call := c} := by
  simp [arbitrateStep, callDue, Rpc.step, closed]

/-- The profile answer is the neutral classifier under the Rust finality rule over the
shared undeliverability fact. -/
theorem profile_answer_rust_final (p : Policy) (x : Slot) (s : Stamp) (why : Cause) :
    profileAnswer p x s why = Rpc.answer Rpc.undeliverable p x s why := rfl

/-- A final profile answer meets the neutral undeliverability predicate. The history result
uses the neutral reference, join and chain hypotheses. -/
theorem profile_final_undeliverable (p : Policy) (x : Slot) (s : Stamp) (why : Cause) (k : Nat)
    (final : profileAnswer p x s why = .control true k) : undeliverable p x s why = true := by
  exact UPProtocol.Wires.Rpc.answer_final_undeliverable rustFinal p x s why k final

/-- The neutral chain proof applies to past and future epochs of a profile final answer. -/
theorem profile_final_never_delivered (p : Policy) (x y : Slot) (r t : Reference) (s : Stamp)
    (why : Cause) (k : Nat) (ref : reference x.state = some r) (ok : ReferenceOK p r)
    (final : profileAnswer p x s why = .control true k)
    (joined : Joined p y t) (order : Chain p y t x r ∨ Chain p x r y t) : ¬ InEpoch t s :=
  final_never_delivered_of rustFinal p x y r t s why k ref ok final joined order

/-- Every accepted policy enforces exactly the strict route predicate. -/
theorem rust_policy_strict_iff (r : Route) (s : ClientStart) (a : StrictApplicability)
    (l : Limit) (p : Policy) (ok : rustPolicy r s a l = .ok p) :
    p.strict = true ↔ r = .request ∧ a.assurance = .asil ∧ a.wire = .e2e ∧
      (a.initMode = .enforce ∨ a.initMode = .locked) := by
  unfold rustPolicy at ok
  split at ok
  · contradiction
  · cases ok; simp [strictApplicable, and_assoc]

/-- An applicable route accepts precisely a counter declaration. -/
theorem rust_policy_strict_applies_asil_enforce_locked (mode : StrictInitMode)
    (hMode : mode = .enforce ∨ mode = .locked) (s : ClientStart) (l : Limit) :
    rustPolicy .request s ⟨.asil, .e2e, mode⟩ l =
      if s = .counter then .ok ⟨.request, true, true, l⟩ else .error .forbidden := by
  rcases hMode with rfl | rfl <;> cases s <;> rfl

/-- Exclusions follow from the route, independently of the sender declaration. -/
theorem rust_policy_strict_excluded_other_routes (r : Route) (s : ClientStart)
    (a : StrictApplicability) (l : Limit) (p : Policy) (ok : rustPolicy r s a l = .ok p)
    (other : r ≠ .request ∨ a.assurance = .qm ∨ a.wire = .unprotected ∨
      a.initMode = .off ∨ a.initMode = .report) : p.strict = false := by
  have iff := rust_policy_strict_iff r s a l p ok
  rcases other with h | h | h | h | h <;> simp_all

/-- Passing setup makes the neutral replay policy eligible. -/
theorem rust_policy_eligible (r : Route) (s : ClientStart) (a : StrictApplicability)
    (l : Limit) (p : Policy) (ok : rustPolicy r s a l = .ok p) : eligible p = true := by
  unfold rustPolicy at ok
  split at ok
  · contradiction
  · rename_i pass
    cases ok
    by_cases h : strictApplicable r a = true
    · have hs : s = .counter := by simpa [h] using pass
      have hr : r = .request := by simp [strictApplicable] at h; exact h.1.1.1
      simp [eligible, hs, hr]
    · simp [eligible, h]

/-- Every enabled sender in an installed table has passed its own check. -/
theorem initial_policy_checked (p : Plan) (s : Nat → ClientStart) (a : StrictApplicability)
    (l : Nat → Limit) (t : Table) (ids : List Nat) (valid : validate p = .ok ids)
    (ok : initialTable p s a l = .ok t) (i : Nat) (mem : i ∈ ids) :
    rustPolicy (if p.key.kind == .request then .request else .topic) (s i) a (l i) =
      .ok (t.policy i) := by
  simp only [initialTable, valid] at ok
  generalize (if p.key.kind == .request then Route.request else .topic) = r at ok ⊢
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false,
    List.all_eq_true] at h
  have hi := h.2 i mem
  cases ok
  dsimp only
  generalize rustPolicy _ _ _ _ = v at hi ⊢
  cases v
  · contradiction
  · rfl

/-- An exact reading remains below the saturation sentinel. -/
def ExactBound (c : Count) : Prop := ∀ n, c = .exact n → n < 2^32 - 1

/-- Every saturating counter and the pending gauge. Join stamps are independent. -/
structure FiguresBound (f : Figures) : Prop where
  /-- Configured publication ceiling. -/
  cap : f.ceiling = rustCeiling
  /-- Losses. -/
  lost : f.lost ≤ 2^32 - 1
  /-- Late frames. -/
  late : f.late ≤ 2^32 - 1
  /-- Outstanding holes in the 64-bit window. -/
  pending : f.pending ≤ 64
  /-- Gap count. -/
  gaps : f.gaps ≤ 2^32 - 1
  /-- Restart count. -/
  restarts : f.restarts ≤ 2^32 - 1
  /-- Adoption count. -/
  resyncs : f.resyncs ≤ 2^32 - 1
  /-- Every refusal bin. -/
  refused : ∀ c, f.refused c ≤ 2^32 - 1
  /-- Cumulative never-arrived floor. -/
  cumulative : Cumulative.Within rustCeiling f.cumulative
  /-- Not-delivered reading. -/
  missed : ExactBound f.notDelivered
  /-- Last adoption reading. -/
  absent : ∀ c, f.neverArrived = some c → ExactBound c

private theorem read_bound (n : Nat) : ExactBound (readingAt rustCeiling n) := by
  intro m h
  simp only [rustCeiling, readingAt] at h
  split at h
  · cases h; assumption
  · contradiction

private theorem accumulated_bound (x y : Count) :
    ExactBound (accumulateAt rustCeiling x y) := by
  cases x <;> cases y <;> first | exact read_bound _ | simp [ExactBound, accumulateAt]

private theorem absent_bound (e : Evidence) (s : Stamp) :
    ExactBound (absent rustCeiling e s) := by
  unfold absent
  split
  · simp [ExactBound]
  split
  · simp [ExactBound]
  · exact read_bound _

private theorem charge_bound (f : Figures) (why : Option Cause) (h : FiguresBound f) :
    FiguresBound (charge f why) := by
  refine {h with refused := ?_}
  intro c
  simp only [charge, h.cap, rustCeiling, satAt]
  split
  · exact Nat.min_le_right _ _
  · exact h.refused c

private theorem observe_bound (x : Slot) (s : Stamp) (j : Result) (h : FiguresBound x.figures) :
    FiguresBound (observe x s j) := by
  have hc := charge_bound _ j.refusal h
  unfold observe
  cases j.event <;> try exact hc
  · exact {hc with}
  · refine {hc with cumulative := ?_, missed := ?_, absent := ?_}
    · simp only [hc.cap]
      exact (cumulative_add_monotone _ _ _ hc.cumulative).1
    · simp only [hc.cap]; exact accumulated_bound _ _
    · simp only [hc.cap, Option.some.injEq]
      intro c e; subst c; exact absent_bound _ _

private theorem pending_bound (s : State) : pending s ≤ 64 := by
  unfold pending
  cases reference s with
  | none => exact Nat.zero_le _
  | some r =>
    unfold evicted
    simpa using List.countP_le_length
      (p := fun i : Fin 64 => decide (64 ≤ i.val + 64 ∧ r.window.floor + i.val ≤ r.window.high)
        && !r.window.seenBitmap[i.val]) (l := List.finRange 64)

/-- Every account update preserves all figure bounds, even when an increment overflows. -/
theorem account_bound (x : Slot) (s : Stamp) (j : Result) (h : FiguresBound x.figures) :
    FiguresBound (account x s j).figures := by
  have ho := observe_bound x s j h
  refine {ho with
    lost := ?_, late := ?_, pending := pending_bound _, gaps := ?_,
    restarts := ?_, resyncs := ?_}
  all_goals simp only [account, ho.cap, rustCeiling, satAt]; exact Nat.min_le_right _ _

private theorem put_bound {t : Table} (i : Nat) (x : Slot)
    (all : ∀ k, FiguresBound (t.cells k).figures) (hx : FiguresBound x.figures) :
    ∀ k, FiguresBound ((put t i x).cells k).figures := by
  intro k
  simp only [put]; split
  · exact hx
  · exact all k

/-- Induction on the only permitted table histories includes contention and in-flight locks. -/
theorem history_bound {t : Table} (h : TableHistory t) :
    ∀ i, FiguresBound (t.cells i).figures := by
  induction h with
  | fresh p s a l ok =>
    simp only [initialTable] at ok
    generalize (if p.key.kind == .request then Route.request else .topic) = r at ok
    split at ok
    · contradiction
    · skip
      repeat' first | contradiction | split at ok
      all_goals
        cases ok
        intro i
        exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
          Nat.zero_le _, fun _ => Nat.zero_le _, rfl, by simp [ExactBound, rustSlot],
          by simp [rustSlot]⟩
  | @lock t i s _ ih =>
    simp only [acquire]
    split
    · exact put_bound _ _ ih (charge_bound _ _ (ih i))
    · exact put_bound _ _ ih (ih i)
  | @step t i s _ ih =>
    cases busy : (t.cells i).held with
    | none =>
      rw [linearized t i s busy]
      exact put_bound _ _ ih (account_bound _ _ _ (ih i))
    | some stamp =>
      rw [contention_preserves t i s (by simp [busy])]
      exact put_bound _ _ ih (charge_bound _ _ (ih i))

/-- Every cell, including an untouched cell, has the Rust ceiling. -/
theorem rust_table_ceiling (t : RustTable) (i : Nat) :
    (t.table.cells i).figures.ceiling = rustCeiling :=
  (history_bound t.checked i).cap

/-- The diagnostic ceiling is preserved by every replay verdict. -/
theorem rust_ceiling_kept (x : Slot) (s : Stamp) (j : Result)
    (h : x.figures.ceiling = rustCeiling) : (account x s j).figures.ceiling = rustCeiling := by
  rw [account_ceiling, h]

/-- ODD-C-09: a profile slot's cumulative never-arrived figure keeps its floor within
`2^32 - 1`, never lowers it and never clears its saturation or incompleteness indication, across
any sequence of run-adoption contributions. -/
theorem rust_cumulative_monotone (x : Cumulative) (ks : List Count)
    (w : Cumulative.Within rustCeiling x) :
    let y := ks.foldl (Cumulative.add rustCeiling) x
    Cumulative.Within rustCeiling y ∧ x.value ≤ y.value ∧
      (x.saturated = true → y.saturated = true) ∧ (x.incomplete = true → y.incomplete = true) :=
  cumulative_fold_monotone rustCeiling x ks w

/-! ## Executable verification checks (`LRC-57` / `03:W09` and `req~ssr-wait-returns~5`) -/

private def sampleLim : Limit := ⟨2, by decide, by decide⟩

private def strictOf (r : Route) (s : ClientStart) (a : StrictApplicability) : Option Bool :=
  (rustPolicy r s a sampleLim).toOption.map Policy.strict

#guard strictOf .request .counter ⟨.asil, .e2e, .enforce⟩ == some true
#guard strictOf .request .counter ⟨.asil, .e2e, .locked⟩ == some true
#guard strictOf .request .counter ⟨.asil, .e2e, .off⟩ == some false
#guard strictOf .request .counter ⟨.asil, .e2e, .report⟩ == some false
#guard strictOf .request .counter ⟨.qm, .e2e, .enforce⟩ == some false
#guard strictOf .request .counter ⟨.qm, .e2e, .locked⟩ == some false
#guard strictOf .request .counter ⟨.asil, .unprotected, .locked⟩ == some false
#guard strictOf .topic .nonIncreasing ⟨.asil, .e2e, .locked⟩ == some false
#guard [ClientStart.missing, .nonIncreasing, .increasing].all fun s =>
  (strictOf .request s ⟨.asil, .e2e, .locked⟩).isNone

-- Stage 5 `req~ssr-wait-returns~5` boundary checks for `arbitrateStep`:
private def sampleWaitKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def sampleWaitPlan : Plan := ⟨sampleWaitKey, [], .unconfigured⟩
private def sampleWaitClient : Client :=
  { tenure := ⟨1, 9, 0⟩, plan := sampleWaitPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 100 }

#guard (arbitrateStep (α := Unit) sampleWaitClient (some 100) .timer).call.openCall == true
#guard (arbitrateStep (α := Unit) sampleWaitClient (some 100) .timer).timeout == none
#guard (arbitrateStep (α := Unit) sampleWaitClient (some 101) .timer).call.openCall == false
#guard (arbitrateStep (α := Unit) sampleWaitClient (some 101) .timer).timeout == some .deadline
#guard (arbitrateStep (α := Unit) sampleWaitClient none .timer).call.openCall == false
#guard (arbitrateStep (α := Unit) sampleWaitClient none .timer).timeout == some .deadline
#guard (arbitrateStep (α := Unit) {sampleWaitClient with openCall := false}
    (some 105) .timer).timeout == none
#guard (arbitrateStep (α := Unit) {sampleWaitClient with openCall := false}
    none .timer).timeout == none

/-- An ended or reused tenure is always classified before any other gate. -/
theorem ended_or_reused (c : Client) (t : ResponseTie)
    (late : c.openCall = false ∨ t.observed.generation ≠ c.tenure.generation) :
    decideTenure c t = .error .late := by
  rcases late with h | h <;> simp [decideTenure, h]

/-- Exactly the late bin increments, with no effect on any other bin. -/
theorem late_count_once (counts : TieRefusal → Nat) :
    postTie counts .late .late = counts .late + 1 ∧
    ∀ b, b ≠ .late → postTie counts .late b = counts b := by
  exact ⟨rfl, fun b h => by simp [postTie, Ne.symm h]⟩

/-- Passing time admission requires a complete frame-age judgment. -/
theorem profile_time_checked (deadline : Nat) (k : Clocks) :
    profileTime deadline k = .onTime ↔ timeVerdict deadline k = .onTime ∧
      k.ageDecided = true := by
  unfold profileTime
  cases timeVerdict deadline k <;> cases k.ageDecided <;> simp <;> split <;> simp

#guard profileTime 100 ⟨some 99, some 88, some 10, true⟩ == .responseAged
#guard profileTime 100 ⟨some 99, none, some 10, true⟩ == .responseAged
#guard profileTime 100 ⟨some 99, some 88, none, true⟩ == .responseAged
#guard profileTime 100 ⟨some 99, none, none, true⟩ == .responseAged
#guard profileTime 100 ⟨some 99, none, some 0, true⟩ == .onTime
#guard profileTime 100 ⟨some 101, none, none, true⟩ == .callExpired
#guard (decideTenure sampleWaitClient ⟨⟨1, 8, 0⟩, true, true⟩).toOption.isNone

/-- Complete age evidence agrees with the neutral clock decision on every branch. -/
theorem profile_time_agrees (d : Nat) (k : Clocks) (h : k.ageDecided = true) :
    profileTime d k = timeVerdict d k := by
  unfold profileTime
  cases timeVerdict d k <;> simp [h]
  intro positive gone
  unfold Clocks.ageDecided at h
  cases ttl : k.ttl with
  | none => simp [ttl] at positive
  | some t =>
    simp only [ttl, Option.any_some, decide_eq_true_eq] at positive
    simp only [ttl, gone, Option.isSome_none, Bool.and_false, Bool.or_false, beq_iff_eq,
      Option.some.injEq] at h
    omega

/-- A missed operation bound keeps its own name whenever the frame is not already refused by
the message expiry rule. In particular an absent matched TTL, an explicit zero TTL and a
positive TTL with a creation instant all leave it `operationExpired`; it is never reported as
response age (`req~rpc-ttl-order~1`). -/
theorem operation_bound_keeps_name (deadline : Nat) (k : Clocks)
    (missed : timeVerdict deadline k = .operationExpired)
    (evidence : k.ttl.any (0 < ·) = false ∨ k.created.isSome = true) :
    profileTime deadline k = .operationExpired := by
  unfold profileTime
  rw [missed]
  rcases evidence with none_ | some_
  · simp [none_]
  · cases made : k.created with
    | none => simp [made] at some_
    | some t => simp

/-- With no matched TTL at all, a missed operation bound is `operationExpired`. -/
theorem operation_bound_without_ttl (deadline : Nat) (k : Clocks)
    (missed : timeVerdict deadline k = .operationExpired) (absent : k.ttl = none) :
    profileTime deadline k = .operationExpired :=
  operation_bound_keeps_name deadline k missed (.inl (by simp [absent]))

/-- A positive matched TTL with no creation instant is refused at the age gate, ahead of the
operation gate, under the message expiry rule (`dsn~up-attributes-ttl-timeout~3`). -/
theorem positive_ttl_without_creation_aged (deadline : Nat) (k : Clocks)
    (missed : timeVerdict deadline k = .operationExpired)
    (positive : k.ttl.any (0 < ·) = true) (gone : k.created = none) :
    profileTime deadline k = .responseAged := by
  unfold profileTime
  rw [missed]
  simp [positive, gone]

/-- Call expiry and a failed call clock pass through unchanged, and so does an observed age
fault. The profile only ever adds a refusal; it never turns one cause into `onTime`. -/
theorem profile_time_call_verdicts (deadline : Nat) (k : Clocks) :
    (timeVerdict deadline k = .callExpired → profileTime deadline k = .callExpired) ∧
    (timeVerdict deadline k = .clockFailed → profileTime deadline k = .clockFailed) ∧
    (timeVerdict deadline k = .responseAged → profileTime deadline k = .responseAged) := by
  unfold profileTime
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩ <;> rw [v]

/-- Exactly three ways lead to `responseAged`: an observed age fault, a timely frame without a
complete age judgment, and a missed operation bound on a positive-TTL frame without a creation
instant. -/
theorem profile_time_aged_iff (deadline : Nat) (k : Clocks) :
    profileTime deadline k = .responseAged ↔
      timeVerdict deadline k = .responseAged ∨
      (timeVerdict deadline k = .onTime ∧ k.ageDecided = false) ∨
      (timeVerdict deadline k = .operationExpired ∧ k.ttl.any (0 < ·) = true ∧
        k.created = none) := by
  unfold profileTime
  cases timeVerdict deadline k <;> cases k.ageDecided <;> simp <;> split <;> simp_all

/-- H2-04b regression. A missed operation bound with no matched TTL, with a zero TTL, or with a
positive TTL and a creation instant is named `operationExpired`. A positive TTL without a
creation instant is `responseAged` with or without the operation fault, and call expiry and a
failed clock still come first. -/
theorem operation_precedence_regression :
    profileTime 2000 ⟨some 50, some 10, none, false⟩ = .operationExpired ∧
    profileTime 2000 ⟨some 50, none, none, false⟩ = .operationExpired ∧
    profileTime 2000 ⟨some 50, none, some 0, false⟩ = .operationExpired ∧
    profileTime 2000 ⟨some 50, some 10, some 100, false⟩ = .operationExpired ∧
    profileTime 2000 ⟨some 50, none, some 100, false⟩ = .responseAged ∧
    profileTime 2000 ⟨some 50, none, some 100, true⟩ = .responseAged ∧
    profileTime 2000 ⟨some 50, some 10, none, true⟩ = .responseAged ∧
    profileTime 2000 ⟨some 500, some 10, some 100, false⟩ = .responseAged ∧
    profileTime 2000 ⟨some 2001, some 10, none, false⟩ = .callExpired ∧
    profileTime 2000 ⟨none, some 10, none, false⟩ = .clockFailed := by
  decide

/-- Repeated delivery is never certified by the server as impossible. -/
theorem duplicate_advisory (p : Policy) (x : Slot) (s : Stamp) (rpc : p.route = .request) :
    profileAnswer p x s .duplicate = .control false 2 := by
  unfold profileAnswer rustFinal answer undeliverable
  cases reference x.state <;> simp [rpc, refusalKind]

private def requestKey : RouteKey := ⟨.request,1,some ⟨"srv",1,1,1,1⟩,.explicitNone⟩
private def customer : RawSource := ⟨"client",2,1,1,0⟩
private def requests : Plan :=
  ⟨requestKey,[⟨"user",customer,requestKey,.unconfigured⟩],.unconfigured⟩
private def locked (decl : ClientStart) :=
  rustTable requests (fun _ => decl) ⟨.asil,.e2e,.locked⟩ (fun _ => sampleLim)
#guard [ClientStart.missing,.nonIncreasing,.increasing].all fun decl =>
  match locked decl with
  | .error .forbidden => true
  | _ => false
#guard match rustTable {requests with senders := []} (fun _ => .counter)
    ⟨.asil,.e2e,.locked⟩ (fun _ => sampleLim) with
  | .error .forbidden => true
  | _ => false
private def sendRequest (t : Table) (start n : Nat) :=
  let id := (deriveID requestKey customer).getD 0
  let sender : E2E.Sender := ⟨.ofNat 32 id,.ofNat 48 start,0,n+1,true⟩
  receive t ⟨customer,(finish sender true (some [])).2.toOption.getD [],true,true⟩
#guard (locked .counter).toOption.any fun t =>
  let first := sendRequest t.table 10 0
  let old := [0,1,2].foldl (fun r n => sendRequest r.table 5 n) first
  match first.stage,old.stage with
  | .committed accepted,.committed blocked =>
    accepted.refusal.isNone && blocked.refusal == some .older
  | _,_ => false
#guard match decideTenure sampleWaitClient ⟨sampleWaitClient.tenure,true,false⟩ with
  | .error .peerMismatch => true
  | _ => false
#guard match decideTenure sampleWaitClient ⟨⟨1,8,0⟩,true,true⟩ with
  | .error .unrelated => true
  | _ => false

end UPProtocol.Profile.Wires.Rpc
