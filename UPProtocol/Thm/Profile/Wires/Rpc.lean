import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Thm.Wires.Rpc
import UPProtocol.Thm.Wires.Slots

/-!
# Profile E2E RPC frame-and-timeout arbitration, finality and diagnostic policy proofs

Proves with the one-boundary rule at `D`:
* Timely terminal success at exact deadline `D` wins (no expiry).
* An advisory at `D` is recorded and leaves the call pending at `D`; the first decision strictly
  after `D` closes it naming that advisory.
* A membership refusal strictly after `D` preserves its membership short-circuit (no TTL check
  on the frame) AND closes the due call via the independent timer step.

Also proves the Rust finality instantiation, derived strict mode and figure ceiling.

## Main theorems

* `arbitrate_success_at_deadline_wins`, `arbitrate_advisory_at_deadline_pending`,
  `arbitrate_advisory_closes_after_deadline`, `arbitrate_membership_after_deadline_closes`.
* `profile_answer_rust_final`, `rust_policy_eligible`, `rust_table_ceiling`.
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
theorem rust_policy_eligible (route : Route) (inc str : Bool) (limit : Limit) :
    eligible (rustPolicy route inc str limit) = true := by
  cases route <;> cases inc <;> cases str <;> simp [eligible, rustPolicy]

/-- Every cell of a profile table publishes under the u32 ceiling. -/
theorem rust_table_ceiling (plan : Plan) (policy : Nat → Policy) (i : Nat) :
    ((rustTable plan policy).cells i).figures.ceiling = rustCeiling := rfl

/-- Every transition of a profile cell keeps the u32 ceiling. -/
theorem rust_ceiling_kept (x : Slot) (s : Stamp) (j : Result)
    (h : x.figures.ceiling = rustCeiling) : (account x s j).figures.ceiling = rustCeiling := by
  rw [account_ceiling, h]

end UPProtocol.Profile.Wires.Rpc
