import UPProtocol.Spec.Wires.Window

/-!
# RW1 and reference changes

## Main definitions
`judge` advances one window. `dispatch` additionally tracks candidate and retired epochs.

## Main theorems
`zero_replay` is per epoch. `bounded_resync` counts increasing observations.

## up-spec References
* up-l1/wires/e2e/replay-window.adoc (oft-sid req~wire-e2e-replay-window~1,
  req~wire-e2e-window-below-floor-refused~1, req~wire-e2e-window-out-of-window-refused~1,
  req~wire-e2e-window-repeat-refused~1, req~wire-e2e-window-late-request-delivered~1,
  req~wire-e2e-window-late-topic-refused~1, req~wire-e2e-window-lost-counted~1).
* up-l1/wires/e2e/incarnations-and-resync.adoc (req~wire-e2e-run-started~1,
  req~wire-e2e-run-extended~1, req~wire-e2e-run-ended~1, req~wire-e2e-run-adopted~2,
  req~wire-e2e-other-restart-cost~2, req~wire-e2e-run-rule-subject-to-older-refusal~1).
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-first-frame-delivered~2,
  req~wire-e2e-early-refusal-no-state~1, req~wire-e2e-mismatch-no-lock~1).
-/

namespace UPProtocol.Wires.Replay

open E2E

/-- The floor wins over age and repeat classification even at distance 64 or more. -/
theorem below_floor_first (route : Route) (w : Window) (c : Nat)
    (ordered : w.floor ≤ w.high) (below : c < w.floor) :
    (judge route w c).refusal = some .belowFloor := by
  simp [judge, below, show ¬ c > w.high by omega]

/-- A recorded in-window arrival always yields repeat, on both routes. -/
theorem seen_refused (route : Route) (w : Window) (c : Nat)
    (lo : w.floor ≤ c) (hi : c ≤ w.high) (inside : w.high - c < 64)
    (seen : bit w (w.high - c) = true) :
    (judge route w c).refusal = some .duplicate := by
  simp [judge, seen, Nat.not_lt.mpr lo, Nat.not_lt.mpr hi, Nat.not_le.mpr inside]

/-- Exact high-water update for every arrival within a single reference epoch. -/
theorem high_after (r : Route) (w : Window) (c : Nat) :
    (judge r w c).window.high = max w.high c := by
  unfold judge
  split
  · change c = max w.high c
    omega
  · rw [Nat.max_eq_left (by omega)]
    split
    · rfl
    split
    · rfl
    split <;> simp [mark]

/-- Every forward arrival is delivered and strictly raises H. -/
theorem forward_strict (r : Route) (w : Window) (c : Nat) (ahead : w.high < c) :
    (judge r w c).refusal = none ∧ w.high < (judge r w c).window.high := by
  rw [high_after]
  exact ⟨by simp [judge, ahead], by omega⟩

/-- An arrival is remembered by a set bit until it is too old to need one. -/
def Remembered (w : Window) (c : Nat) : Prop :=
  c ≤ w.high ∧ (w.high - c < 64 → bit w (w.high - c) = true)

/-- No accepted counter is left unmarked, including an out-of-order request. -/
theorem delivery_marks (r : Route) (w : Window) (c : Nat)
    (ok : (judge r w c).refusal = none) : Remembered (judge r w c).window c := by
  unfold judge at ok ⊢
  split
  · simp [Remembered, slide, bit]
  · split <;> simp_all
    split <;> simp_all
    split <;> simp_all [Remembered, mark, bit]

/-- A later slide or late arrival cannot erase evidence while it still matters. -/
theorem remembers_step (r : Route) (w : Window) (c x : Nat) (old : Remembered w c) :
    Remembered (judge r w x).window c := by
  obtain ⟨bound, seen⟩ := old
  unfold judge
  split
  · refine ⟨Nat.le_trans bound (by change w.high ≤ x; omega), ?_⟩
    change x - c < 64 → bit (slide w x) (x - c) = true
    intro inside
    have pos : x - c ≠ 0 := by omega
    have shift : ¬ x - c < x - w.high := by omega
    have offset : x - c - (x - w.high) = w.high - c := by omega
    unfold bit
    rw [dite_eq_left inside]
    simp only [slide, Vector.getElem_ofFn, ite_eq_right pos, ite_eq_right shift, offset]
    exact seen (by omega)
  · split
    · exact ⟨bound, seen⟩
    split
    · exact ⟨bound, seen⟩
    split
    · exact ⟨bound, seen⟩
    · simp only [Remembered, mark]
      refine ⟨bound, fun inside => ?_⟩
      simp only [bit, dite_eq_left inside, Vector.getElem_ofFn]
      split
      · rfl
      · simpa only [bit, dite_eq_left inside] using seen inside

/-- An arbitrary intervening reference history preserves the no-replay invariant. -/
theorem remembers_history (r : Route) (w : Window) (c : Nat) (xs : List Nat)
    (old : Remembered w c) : Remembered (history r w xs) c := by
  induction xs generalizing w with
  | nil => exact old
  | cons x _ ih => exact ih _ (remembers_step r w c x old)

/-- No second delivery within the same epoch, even across many slides and evictions. -/
theorem zero_replay (r : Route) (w : Window) (c : Nat) (xs : List Nat)
    (ok : (judge r w c).refusal = none) :
    (judge r (history r (judge r w c).window xs) c).refusal ≠ none := by
  let later := history r (judge r w c).window xs
  have h : Remembered later c := remembers_history r _ c xs (delivery_marks r w c ok)
  change (judge r later c).refusal ≠ none
  unfold judge
  rw [ite_eq_right (Nat.not_lt.mpr h.1)]
  split
  · simp
  split
  · simp
  rw [ite_eq_left (h.2 (by omega))]
  simp

/-- An in-window repeat cannot be delivered even with a candidate run open. -/
theorem repeat_during_run (p : Policy) (ref : Reference) (prior : Option Run) (c : Nat)
    (lo : ref.window.floor ≤ c) (hi : c ≤ ref.window.high)
    (inside : ref.window.high - c < 64) (seen : bit ref.window (ref.window.high - c) = true) :
    (against p ref prior ⟨c, ref.incarnation⟩).refusal = some .duplicate := by
  simpa [against, classify] using seen_refused p.route ref.window c lo hi inside seen

/-- Exactly the remaining strict increases complete a run. Arbitrary forward gaps work. -/
theorem run_completes (p : Policy) (ref : Reference) (i k last final : Nat) (middle : List Nat)
    (eligible : classify p ref i = .candidate)
    (ordered : (last :: (middle ++ [final])).Pairwise (· < ·))
    (budget : k + middle.length + 1 = p.limit.value) :
    trace p i (.resyncing ref ⟨i,k,last⟩) (middle ++ [final]) =
      (List.replicate middle.length (some .stale) ++ [none], (adopt ref ⟨final,i⟩).next) := by
  induction middle generalizing k last with
  | nil =>
    have rising : ¬ final ≤ last := by simp at ordered; omega
    simp only [List.length_nil, Nat.add_zero] at budget
    simp [trace, dispatch, against, eligible, track, rising, budget, adopt]
  | cons c cs ih =>
    rw [List.cons_append, List.pairwise_cons] at ordered
    have rising : ¬ c ≤ last := Nat.not_le.mpr (ordered.1 c (by simp))
    rw [List.length_cons] at budget
    have pending : k + 1 ≠ p.limit.value := by omega
    have tail := ih (k + 1) c ordered.2 (by omega)
    rw [List.cons_append, trace]
    simp only [dispatch, against, eligible, track, ne_eq, not_true_eq_false,
      ite_false, ite_eq_right rising, ite_eq_right pending, tail, List.length_cons,
      List.replicate_succ, List.cons_append]

/-- From a synchronized state, exactly N stale refusals precede delivery N+1.
N is deployment-bounded by 255. The new reference starts at the final counter. -/
theorem bounded_resync (p : Policy) (ref : Reference) (i first final : Nat) (middle : List Nat)
    (eligible : classify p ref i = .candidate)
    (ordered : (first :: (middle ++ [final])).Pairwise (· < ·))
    (count : middle.length + 1 = p.limit.value) :
    p.limit.value ≤ 255 ∧
    trace p i (.synced ref) (first :: (middle ++ [final])) =
      (List.replicate p.limit.value (some .stale) ++ [none],
        .synced {ref with incarnation := i, window := start final}) := by
  refine ⟨p.limit.bounded, ?_⟩
  have tail := run_completes p ref i 0 first final middle eligible ordered (by omega)
  rw [trace]
  simp only [dispatch, against, eligible, track, tail, ← count, List.replicate_succ,
    List.cons_append, adopt]

/-- Joining or adopting also protects its initial counter over an arbitrary history. -/
theorem start_no_replay (r : Route) (c : Nat) (xs : List Nat) :
    (judge r (history r (start c) xs) c).refusal ≠ none := by
  have first : Remembered (start c) c := by simp [Remembered, start, bit]
  have h := remembers_history r _ _ xs first
  unfold judge
  rw [ite_eq_right (Nat.not_lt.mpr h.1)]
  split
  · simp
  split
  · simp
  rw [ite_eq_left (h.2 (by omega))]
  simp

/-- A sender ahead of every adopted incarnation restarts immediately, retiring its reference. -/
theorem restart_immediate (p : Policy) (ref : Reference) (run : Option Run) (s : Stamp)
    (inc : p.increasing = true) (newer : s.incarnation > ref.newest)
    (consistent : ref.incarnation ≤ ref.newest) :
    (against p ref run s).event = .restart ∧
    (against p ref run s).refusal = none ∧
    (against p ref run s).next =
      .synced ⟨s.incarnation, start s.counter, s.incarnation, some ref.incarnation⟩ := by
  simp [against, classify, inc, newer, show s.incarnation ≠ ref.incarnation by omega]

/-! ## Systemic property wave SPW-1: exact window-age refusal boundary -/

/-- A counter at or above the floor and at least 64 behind the high-water mark is refused as
`outOfWindow`, leaving the window unchanged. -/
theorem judge_outOfWindow (route : Route) (w : Window) (c : Nat) (inside : w.floor ≤ c)
    (old : 64 ≤ w.high - c) :
    judge route w c = {window := w, refusal := some .outOfWindow} := by
  have behind : ¬ c > w.high := by omega
  have above : ¬ c < w.floor := by omega
  simp [judge, behind, above, old]

/-- `outOfWindow` is reported for exactly a counter not ahead of the high-water mark, at or
above the floor and at least 64 behind. -/
theorem judge_outOfWindow_iff (route : Route) (w : Window) (c : Nat) :
    (judge route w c).refusal = some .outOfWindow ↔
      c ≤ w.high ∧ w.floor ≤ c ∧ 64 ≤ w.high - c := by
  constructor
  · intro h
    unfold judge at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · exact ⟨by omega, by omega, by omega⟩
    split at h
    · cases h
    · dsimp only at h
      split at h <;> cases h
  · rintro ⟨_, inside, old⟩
    rw [judge_outOfWindow route w c inside old]

/-- Age boundary: a counter exactly 63 behind the high-water mark is still inside the window
and is never refused as `outOfWindow`. -/
theorem judge_window_edge (route : Route) (w : Window) (c : Nat) (edge : w.high - c ≤ 63) :
    (judge route w c).refusal ≠ some .outOfWindow := by
  intro h
  have := ((judge_outOfWindow_iff route w c).mp h).2.2
  omega

/-- Age boundary: a counter exactly 64 behind is refused, whether or not it was seen. -/
theorem judge_window_limit (route : Route) (w : Window) (c : Nat) (inside : w.floor ≤ c)
    (limit : w.high = c + 64) : (judge route w c).refusal = some .outOfWindow := by
  rw [judge_outOfWindow route w c inside (by omega)]

/-- The floor is tested before age: a counter below the floor is never `outOfWindow`. -/
theorem judge_floor_before_age (route : Route) (w : Window) (c : Nat) (below : c < w.floor) :
    (judge route w c).refusal ≠ some .outOfWindow := by
  intro h
  have := ((judge_outOfWindow_iff route w c).mp h).2.1
  omega

/-- The judgment vocabulary is closed: delivery or one of the four window causes. -/
theorem judge_refusal_closed (route : Route) (w : Window) (c : Nat) :
    (judge route w c).refusal = none ∨ (judge route w c).refusal = some .belowFloor ∨
      (judge route w c).refusal = some .outOfWindow ∨
      (judge route w c).refusal = some .duplicate ∨
      (judge route w c).refusal = some .lateTopic := by
  unfold judge
  repeat' split
  all_goals simp

end UPProtocol.Wires.Replay
