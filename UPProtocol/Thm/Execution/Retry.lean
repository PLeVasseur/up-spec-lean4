import UPProtocol.Spec.Execution.Streamer

/-!
# Bounded scheduled retry and route containment

## Main theorems
 `scheduled_drain` uses actual start and return transitions. A shared pass reserves each route's
work even when the other route has exhausted its allowance.

## up-spec References
* up-l2/dispatchers/README.adoc:70-97,133-216,317-370,386-441
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:95-108,271-283,390-448,469-617
* up-l2/streamer/workers-and-route-gates.adoc:431-455,628
* up-l2/streamer/egress-metadata-and-invariants.adoc:24-59,139-199,525-550,724-759
-/

namespace UPProtocol.Execution.Streamer

/-- Eligible transient failure with room and fuel requires retention. -/
theorem retain_required (r : Route) (c : UCode) (n : Nat)
    (transient : c ∈ r.transient) (eligible : c ∈ r.eligible) :
    failed r c true (n + 1) = .retain := by
  simp [failed]
  grind

/-- Only an eligible transient failure with fuel and space can be reparked. -/
theorem retain_iff (r : Route) (c : UCode) (room : Bool) (n : Nat) :
    failed r c room n = .retain ↔
    c ∈ r.transient ∧ room = true ∧ c ∈ r.eligible ∧ 0 < n := by
  simp [failed, and_assoc]
  omega

/-- Exhaustion and ineligibility both release to send-failure accounting. -/
theorem retry_stop (r : Route) (c : UCode) (n : Nat) (room : Bool) :
    failed r c room 0 = .refuse (.failed c) ∧
    (c ∉ r.eligible → failed r c room n = .refuse (.failed c)) := by
  simp [failed]
  grind

/-- Each reservation survives arbitrary interleavings on one worker. -/
theorem containment (r q : Route) (l k : Nat) (xs : List (Bool × Input)) (p : Pool)
    (left : p.spentLeft ≤ l) (right : p.spentRight ≤ k) :
    let t := xs.foldl (dispatch r q l k) p
    t.spentLeft ≤ l ∧ t.spentRight ≤ k ∧ t.spentLeft + t.spentRight ≤ l + k := by
  induction xs generalizing p with
  | nil => exact ⟨left, right, Nat.add_le_add left right⟩
  | cons a _ ih =>
    apply ih <;> unfold dispatch <;> (repeat' split) <;> (try dsimp only) <;> omega

/-- An enabled right action always runs even under maximal left contention. -/
theorem right_turn (r q : Route) (l k : Nat) (p : Pool) (x : Input)
    (left : p.spentLeft ≤ l) (room : p.spentRight < k) :
    let t := dispatch r q l k p (false, x)
    t.right = applyInput q p.right x ∧ t.spentRight = p.spentRight + 1 ∧ t.left = p.left := by
  simp [dispatch, show ¬p.spentLeft + p.spentRight ≥ l + k by omega, Nat.not_le.mpr room]

/-- One retry opportunity corresponds to one worker pass of two nonwaiting actions. -/
theorem pass_cost (r : Route) (s : State) (i : Nat) (w : Option Nat) (a : Return) :
    worker r s 2 [⟨.start i, w, {}⟩, ⟨.finish i a, w, {}⟩] =
      opportunity r s i w a := by rfl

/-- A new loss removes the open ticket. -/
private theorem account_empty (r : Route) (s : State) (i : Nat) (f : Option Frame)
    (why : Cause) (who : CounterOwner) (v : Reverse) (h : s.journal i = none) :
    (account r s i f why who v).pending i = none := by
  simp [account, settle, h]

/-- A drop of an unsettled ordinal leaves it with no pending work. -/
private theorem drop_empty (r : Route) (s : State) (i : Nat) (why : Cause)
    (v : Reverse) (h : s.journal i = none) : (drop r s i why v).pending i = none := by
  unfold drop
  split
  · assumption
  · exact account_empty _ _ _ _ _ _ _ h

/-- A service opportunity either finishes or leaves a strictly cheaper retained ticket. -/
def cheaper (s : State) (i n : Nat) : Prop :=
  s.pending i = none ∨
    ∃ f k c, s.pending i = some ⟨f, k, .parked, c⟩ ∧ k < n ∧ s.journal i = none

/-- A refused ticket satisfies the terminal branch of the decrease measure. -/
private theorem refused (r : Route) (s : State) (i n : Nat) (why : Cause) (v : Reverse)
    (free : s.journal i = none) : cheaper (drop r s i why v) i n :=
  Or.inl (drop_empty r s i why v free)

/-- Every failed retry ends or retains strictly less fuel. -/
private theorem failure_cheaper (r : Route) (s : State) (i n : Nat) (f : Frame) (x : Transfer)
    (w : Option Nat) (c : UCode) (free : s.journal i = none) :
    cheaper (onFailure r s i ⟨f, n - 1, .invoked, x⟩ w c {}) i n := by
  unfold onFailure
  cases hp : postFailure r s.gate.isSome ⟨f, n - 1, .invoked, x⟩ w c
      (s.parked.length < r.slots) with
  | refuse why => exact refused _ _ _ _ _ _ free
  | retain =>
    unfold postFailure at hp
    cases he : expiry f w with
    | some _ => simp [he] at hp
    | none =>
      simp only [he] at hp
      cases hg : s.gate.isSome with
      | true => simp [hg] at hp
      | false =>
        simp only [hg, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨_, room, _, positive⟩ := (retain_iff ..).mp hp
        simp only [decide_eq_true_eq] at room
        right
        refine ⟨f, n - 1, x, ?_, ?_, ?_⟩
        · simp [park, room, hold]
        · omega
        · simp [park, room, hold, free]

/-- A retained ticket advances on the deployed two-action schedule even if the leg fails. -/
theorem retry_decreases (r : Route) (s : State) (i n : Nat) (f : Frame) (x : Transfer)
    (w : Option Nat) (a : Return) (free : s.journal i = none)
    (held : s.pending i = some ⟨f, n, .parked, x⟩) :
    cheaper (opportunity r s i w a) i n := by
  simp only [opportunity, step, held, Option.elim, submit]
  cases h : refusal r s.gate.isSome w f with
  | some why =>
    have removed := drop_empty r s i why {} free
    simp [removed, cheaper]
  | none =>
    let u := hold { s with parked := s.parked.erase i } i ⟨f, n - 1, .invoked, x⟩
    have current : u.pending i = some ⟨f, n - 1, .invoked, x⟩ := by simp [u, hold]
    have hj : u.journal i = none := free
    change cheaper ((u.pending i).elim u (fun t => returned r u i t w a {})) i n
    rw [current]
    simp only [Option.elim, returned]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    cases a with
    | success =>
      dsimp only
      split
      · left; simp [settle, hj]
      · exact refused _ _ _ _ _ _ hj
    | failure c => exact failure_cheaper _ _ _ _ _ _ _ _ hj
    | ackLost => exact failure_cheaper _ _ _ _ _ _ _ _ hj

/-- Finished tickets stay absent under any further dedicated retry opportunities. -/
theorem service_empty (r : Route) (i : Nat) (s : State) (xs : List (Option Nat × Return))
    (done : s.pending i = none) : service r i s xs = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [service, opportunity, step, done] using ih

/-- Sufficient scheduled opportunities drain a retained ticket without a fairness assumption. -/
theorem scheduled_drain (r : Route) (i : Nat) (s : State) (xs : List (Option Nat × Return))
    (free : s.journal i = none) (f : Frame) (n : Nat) (x : Transfer)
    (held : s.pending i = some ⟨f, n, .parked, x⟩) (enough : n < xs.length) :
    (service r i s xs).pending i = none := by
  induction xs generalizing s n f x with
  | nil => simp at enough
  | cons p xs ih =>
    let t := opportunity r s i p.1 p.2
    change (service r i t xs).pending i = none
    rcases retry_decreases r s i n f x p.1 p.2 free held with done | ⟨g, k, c, hk, lt, hj⟩
    · rw [service_empty _ _ _ _ done]
      exact done
    · exact ih t hj g k c hk (by simp at enough; omega)

end UPProtocol.Execution.Streamer
