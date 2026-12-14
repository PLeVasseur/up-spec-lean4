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

/-- A timely terminal success at exact deadline `D` wins and is not expired. -/
theorem arbitrate_success_at_deadline_wins {α : Type} {c : Client} (token : Claim c) (v : α) :
    let u := arbitrateStep c (some c.deadline) (.arrival token (.ok (.value v)))
    u.call.openCall = false ∧ u.timeout = none := by
  simp [arbitrateStep, Rpc.step, Rpc.accept, Rpc.claimed]

/-- Under `req~ssr-wait-returns~5`, a still-false check at exact deadline `t = D` commits
nothing, so a qualifying terminal response serialized at the same instant `t = D` still
commits with no expiry. -/
theorem arbitrate_still_pending_at_deadline_then_same_instant_commits {α : Type} {c : Client}
    (token : Claim c) (v : α) :
    let u1 := arbitrateStep (α := Unit) c (some c.deadline) .timer
    u1 = {call := c} ∧
    let u2 := arbitrateStep c (some c.deadline) (.arrival token (.ok (.value v)))
    u2.call.openCall = false ∧ u2.timeout = none := by
  simp [arbitrateStep, Rpc.step, Rpc.accept, Rpc.claimed]

/-- An advisory at exactly `D` is recorded and the call stays pending: the
still-pending observation at `D` commits nothing. -/
theorem arbitrate_advisory_at_deadline_pending {α : Type} {c : Client} (token : Claim c)
    (k : Nat) :
    let u := arbitrateStep (α := α) c (some c.deadline) (.arrival token (.ok (.advisory k)))
    u.call.openCall = true ∧ u.call.advisory = some k ∧ u.timeout = none := by
  simp [arbitrateStep, Rpc.step, Rpc.accept, Rpc.claimed, token.pending]

/-- After an advisory at `D`, the first decision strictly after `D` closes the
call naming that advisory. -/
theorem arbitrate_advisory_closes_after_deadline {α : Type} {c : Client} (token : Claim c)
    (k t : Nat) (late : c.deadline < t) :
    let u := arbitrateStep (α := α) c (some c.deadline) (.arrival token (.ok (.advisory k)))
    let v := arbitrateStep (α := Unit) u.call (some t) .timer
    v.call.openCall = false ∧ v.timeout = some (.advisory k) := by
  simp [arbitrateStep, Rpc.step, Rpc.accept, Rpc.claimed, Rpc.timeoutName, token.pending,
    late]

/-- A membership refusal strictly after `D` records the refusal (preserving the membership
short-circuit) AND closes the due call via the independent timer step. -/
theorem arbitrate_membership_after_deadline_closes {α : Type} {c : Client} (token : Claim c)
    (now : Nat) (hDue : c.deadline < now) :
    let u := arbitrateStep (α := α) c (some now) (.arrival token (.error .membership))
    u.call.openCall = false ∧ u.call.last = some .membership ∧
    u.timeout = some (timeoutName (refuse token .membership)) := by
  simp [arbitrateStep, Rpc.step, Rpc.refuse, Rpc.claimed, token.pending, hDue]

/-- A membership refusal at exactly `D` leaves the call pending. -/
theorem arbitrate_membership_at_deadline_pending {α : Type} {c : Client} (token : Claim c) :
    let u := arbitrateStep (α := α) c (some c.deadline) (.arrival token (.error .membership))
    u.call.openCall = true ∧ u.timeout = none := by
  simp [arbitrateStep, Rpc.step, Rpc.refuse, Rpc.claimed, token.pending]

/-- Under `req~ssr-wait-returns~5`, a failed wall-clock read (`now = none`) expires a
still-pending call, including after a nonterminal membership refusal, while preserving the
membership short-circuit record. -/
theorem arbitrate_clock_failure_expires_pending {α : Type} {c : Client} (token : Claim c) :
    let u := arbitrateStep (α := α) c none (.arrival token (.error .membership))
    u.call.openCall = false ∧ u.call.last = some .membership ∧
    u.timeout = some (timeoutName (refuse token .membership)) := by
  simp [arbitrateStep, Rpc.step, Rpc.refuse, Rpc.claimed, token.pending]

/-- Under `req~ssr-wait-returns~5`, first readiness observed strictly after `D` (`t > D`) is
too late and commits expiry rather than accepting the value. -/
theorem arbitrate_late_arrival_expires {α : Type} {c : Client} (token : Claim c) (v : α)
    (t : Nat) (late : c.deadline < t) :
    let u := arbitrateStep c (some t) (.arrival token (.ok (.value v)))
    u.call.openCall = false ∧ u.timeout = some (timeoutName {c with claimed := false}) := by
  simp [arbitrateStep, Rpc.step, Nat.not_le.mpr late]

/-- Under `req~ssr-wait-returns~5`, once a call has committed (`openCall = false`), neither a
subsequent late timer nor a failed clock read alters it or emits a second timeout. -/
theorem arbitrate_committed_preserved (c : Client) (now : Option Nat)
    (closed : c.openCall = false) :
    arbitrateStep (α := Unit) c now .timer = {call := c} := by
  simp [arbitrateStep, Rpc.step, closed]

/-- The profile answer is the neutral classifier under the Rust finality rule over the
shared undeliverability fact. -/
theorem profile_answer_rust_final (p : Policy) (x : Slot) (s : Stamp) (why : Cause) :
    profileAnswer p x s why = Rpc.answer Rpc.undeliverable p x s why := rfl

/-- A final profile answer names a tag that was never and will never be delivered. -/
theorem profile_final_undeliverable (p : Policy) (x : Slot) (s : Stamp) (why : Cause) (k : Nat)
    (final : profileAnswer p x s why = .control true k) : undeliverable p x s why = true := by
  unfold profileAnswer rustFinal Rpc.answer at final
  split at final
  · contradiction
  split at final
  · contradiction
  · contradiction
  · exact (Answer.control.inj final).1

/-- The derived strict mode is always eligible. -/
theorem rust_policy_eligible (route : Route) (inc : Bool) (app : StrictApplicability)
    (limit : Limit) :
    eligible (rustPolicy route inc app limit) = true := by
  cases route <;> cases inc <;> cases app with
  | mk ass wire mode =>
    cases ass <;> cases wire <;> cases mode <;> simp [eligible, rustPolicy, strictApplicable]

/-- Exact OI4 biconditional: `rustPolicy` enables strict older-incarnation refusal iff the
route is an ASIL RPC request route selecting the E2E wire, initialized in `enforce` or `locked`
strict mode, with a declared-increasing sender (`req~ssr-e2e-older-incarnation-refused~1`,
`req~ssr-e2e-older-incarnation-not-other-routes~1`). -/
theorem rust_policy_strict_iff (route : Route) (inc : Bool) (app : StrictApplicability)
    (limit : Limit) :
    (rustPolicy route inc app limit).strict = true ↔
      route = .request ∧ inc = true ∧ app.assurance = .asil ∧ app.wire = .e2e ∧
      (app.initMode = .enforce ∨ app.initMode = .locked) := by
  cases route <;> cases inc <;> cases app with
  | mk ass wire mode =>
    cases ass <;> cases wire <;> cases mode <;> simp [rustPolicy, strictApplicable]

/-- OI4 applicability: on an ASIL RPC request route selecting E2E wire with an increasing
sender and initialized mode `enforce` or `locked`, strict older-incarnation refusal applies. -/
theorem rust_policy_strict_applies_asil_enforce_locked (mode : StrictInitMode)
    (hMode : mode = .enforce ∨ mode = .locked) (limit : Limit) :
    (rustPolicy .request true ⟨.asil, .e2e, mode⟩ limit).strict = true := by
  rw [rust_policy_strict_iff]
  exact ⟨rfl, rfl, rfl, rfl, hMode⟩

/-- OI4 exclusion (`req~ssr-e2e-older-incarnation-not-other-routes~1`): on any non-request
route, QM route, unprotected route, `off`/`report` strict mode, or non-increasing sender,
strict older-incarnation refusal is disabled. -/
theorem rust_policy_strict_excluded_other_routes (route : Route) (inc : Bool)
    (app : StrictApplicability) (limit : Limit)
    (hOther : route ≠ .request ∨ inc = false ∨ app.assurance = .qm ∨
      app.wire = .unprotected ∨ app.initMode = .off ∨ app.initMode = .report) :
    (rustPolicy route inc app limit).strict = false := by
  cases h : (rustPolicy route inc app limit).strict with
  | false => rfl
  | true =>
    have hIff := (rust_policy_strict_iff route inc app limit).mp h
    rcases hOther with hR | hI | hQ | hU | hOff | hRep <;> simp_all

/-- Every cell of a profile table publishes under the u32 ceiling. -/
theorem rust_table_ceiling (plan : Plan) (policy : Nat → Policy) (i : Nat) :
    ((rustTable plan policy).cells i).figures.ceiling = rustCeiling := rfl

/-- Every transition of a profile cell keeps the u32 ceiling. -/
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

-- OI4 applicability: ASIL + E2E + request + increasing + (enforce | locked) => strict = true.
#guard (rustPolicy .request true ⟨.asil, .e2e, .enforce⟩ sampleLim).strict == true
#guard (rustPolicy .request true ⟨.asil, .e2e, .locked⟩ sampleLim).strict == true

-- OI4 exclusions: off, report, QM, unprotected, topic, non-increasing => strict = false.
#guard (rustPolicy .request true ⟨.asil, .e2e, .off⟩ sampleLim).strict == false
#guard (rustPolicy .request true ⟨.asil, .e2e, .report⟩ sampleLim).strict == false
#guard (rustPolicy .request true ⟨.qm, .e2e, .enforce⟩ sampleLim).strict == false
#guard (rustPolicy .request true ⟨.qm, .e2e, .locked⟩ sampleLim).strict == false
#guard (rustPolicy .request true ⟨.asil, .unprotected, .locked⟩ sampleLim).strict == false
#guard (rustPolicy .topic true ⟨.asil, .e2e, .locked⟩ sampleLim).strict == false
#guard (rustPolicy .request false ⟨.asil, .e2e, .locked⟩ sampleLim).strict == false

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

end UPProtocol.Profile.Wires.Rpc
