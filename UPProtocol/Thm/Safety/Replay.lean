import UPProtocol.Spec.Safety.Replay

/-!
# Retained high water and restart oracles

## Main definitions
`continuous` quantifies over decisions of the complete topic machine.

## Main theorems
`retained_high`, `ordered_recovery`, `record_high_adopts` and `eviction_counts_loss`.

## up-spec References
* up-l1/wires/e2e/replay-window.adoc `req~wire-e2e-window-judges-frame~1`
  `req~wire-e2e-window-late-bit-set~1`, `req~wire-e2e-reference-change-lost~1`
* up-l1/wires/e2e/incarnations-and-resync.adoc `req~wire-e2e-run-extended~1`
  `req~wire-e2e-other-restart-cost~1`, `req~wire-e2e-receiver-at-most-one-retired~1`
* safety/requirements/up-rust/up-l1/wires/e2e/diagnostic-figures.adoc
  `req~ssr-e2e-figures-saturating~1`, `req~ssr-e2e-gap-counted-at-once~1`
-/

namespace UPProtocol.Safety

/-- Topic acceptance within a reference is exactly a strict increase. -/
theorem topic_projection (w : Window) (c : Nat) :
    (judgeWindow w c).refusal = none ↔ w.high < c := by
  unfold judgeWindow
  split
  · simp_all
  · repeat split <;> simp_all

/-- Below-floor takes precedence even if the counter is also out of window. -/
theorem below_floor_first (w : Window) (c : Nat) (valid : w.floor ≤ w.high)
    (below : c < w.floor) : (judgeWindow w c).refusal = some .belowFloor := by
  simp [judgeWindow, below, show ¬w.high < c by omega]

/-- Non-replacing decisions keep the epoch and cannot reduce its high-water mark. -/
theorem same_reference (inc : Bool) (limit : Nat) (r : Reference) (x : Stamp)
    (h : (replay inc limit (some r) x).change = .same) :
    ∃ q, (replay inc limit (some r) x).next = some q ∧
      q.active = r.active ∧ r.window.high ≤ q.window.high := by
  have mono : r.window.high ≤ (judgeWindow r.window x.counter).window.high := by
    unfold judgeWindow
    split
    · change r.window.high ≤ x.counter
      omega
    · split
      · simp
      split
      · simp
      split <;> simp
  simp only [replay] at h ⊢
  split
  · exact ⟨_, rfl, rfl, mono⟩
  · split
    · simp_all
    · split
      · exact ⟨_, rfl, rfl, Nat.le_refl _⟩
      · simp_all [candidate]
        split <;> simp_all

/-- Old counters remain covered over all reference-preserving interleavings. -/
theorem retained_high (inc : Bool) (limit : Nat) (r : Reference) (xs : List Stamp)
    (h : continuous inc limit (some r) xs) :
    ∃ q, xs.foldl (fun s x => (replay inc limit s x).next) (some r) = some q ∧
      q.active = r.active ∧ r.window.high ≤ q.window.high := by
  induction xs generalizing r with
  | nil => exact ⟨r, rfl, rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    simp only [continuous] at h
    obtain ⟨q, next, epoch, high⟩ := same_reference _ _ _ _ h.1
    rw [next] at h
    obtain ⟨final, result, same, grow⟩ := ih q h.2
    exact ⟨final, by simpa only [List.foldl_cons, next] using result,
      same.trans epoch, Nat.le_trans high grow⟩

-- SPEC-GAP [A05-S05]: Three sends can reach the slot as a proper ordered subsequence.
/-- Losing the middle observation prevents adoption. A lone arrival costs just one refusal. -/
theorem ordered_loss_counterexample :
    recovery [0, 2] = [some .stale, some .stale] ∧ recovery [0] = [some .stale] := by
  decide

/-- Three strictly increasing eligible arrivals give the exact default refusal count. -/
theorem ordered_recovery (a b c : Nat) (ab : a < b) (bc : b < c) :
    recovery [a, b, c] = [some .stale, some .stale, none] := by
  simp [recovery, observeRun, replay, candidate, extendRun, joinAt,
    Nat.not_le_of_lt ab, Nat.not_le_of_lt bc]

-- SPEC-GAP [A05-S06]: One adjacent swap defeats the finite RR7 suffix.
/-- An ordered fourth observation repairs the short permuted suffix. -/
theorem reordered_counterexample :
    recovery [1, 0, 2] = [some .stale, some .stale, some .stale] ∧
    recovery [1, 0, 2, 3] = [some .stale, some .stale, some .stale, none] := by
  decide

/-- For any threshold, the last required record high completes an eligible run. -/
theorem record_high_adopts (r : Reference) (run : Run) (c : Nat)
    (active : r.run = some run) (higher : run.last < c) :
    (candidate (run.increases + 1) r ⟨run.candidate, c⟩).change = .resync := by
  simp [candidate, active, extendRun, Nat.not_le_of_lt higher]

-- SPEC-GAP [A05-S07]: The integrator guidance predicts a reset on reordering.
/-- The normative run retains progress through the decreasing third observation. -/
theorem reset_counterexample :
    recovery [0, 2, 1, 3] = [some .stale, some .stale, some .stale, none] := by
  decide

/-- No same-candidate non-increase can change the run. -/
theorem run_retained (run : Run) (c : Nat) (small : c ≤ run.last) :
    extendRun (some run) ⟨run.candidate, c⟩ = run := by
  simp [extendRun, small]

-- SPEC-GAP [A05-S08]: OI1 treats one retired register as permanent history.
/-- Two newer starts displace A from retirement, allowing A to return through a run. -/
theorem retirement_counterexample :
    let a := some (joinAt ⟨1, 1⟩)
    let b := (replay true 2 a ⟨2, 0⟩).next
    let c := (replay true 2 b ⟨3, 0⟩).next
    (replay true 2 b ⟨1, 2⟩).refusal = some .stale ∧
      (observeRun true 2 c 1 [2, 3, 4]).map Decision.change = [.same, .same, .resync] := by
  decide

/-- While the register still names this older epoch, no new run can start. -/
theorem retired_blocked (r : Reference) (s : Stamp) (old : s.incarnation ≤ r.newest)
    (other : s.incarnation ≠ r.active) (held : r.retired = some s.incarnation) :
    (replay true 2 (some r) s).next = some r ∧
      (replay true 2 (some r) s).refusal = some .stale := by
  simp [replay, other, held, Nat.not_lt.mpr old]

-- SPEC-GAP [A05-S09]: SS11 confuses pending gaps with finalized loss.
/-- Skipping five opens a hole. Its late arrival fills it and makes another copy a repeat. -/
theorem loss_counterexample :
    let d := judgeWindow ⟨4, 4, []⟩ 6
    let late := judgeWindow d.window 5
    d.gap = true ∧ d.lost = 0 ∧ d.window.holes = [5] ∧ late.refusal = some .late ∧
      late.window.holes = [] ∧ (judgeWindow late.window 5).refusal = some .duplicate ∧
      (judgeWindow late.window 69).lost = 0 := by
  decide

/-- A single unfilled hole becomes lost when its counter leaves the window. -/
theorem eviction_counts_loss (c : Nat) (evict : 69 ≤ c) (small : c ≤ 70) :
    (judgeWindow ⟨4, 6, [5]⟩ c).lost = 1 := by
  simp [judgeWindow, show 6 < c by omega, show ¬c - 5 < 64 by omega]
  omega

/-- Reference replacement accounts for all holes still open, without waiting for eviction. -/
theorem restart_flush (r : Reference) (s : Stamp) (other : s.incarnation ≠ r.active)
    (newer : r.newest < s.incarnation) :
    (replay true 2 (some r) s).lost = r.window.holes.length := by
  simp [replay, other, newer]

/-- Revisiting a late counter changes the named refusal to duplicate. -/
theorem late_then_duplicate (w : Window) (c : Nat) (unique : w.holes.Nodup)
    (inRange : w.floor ≤ c ∧ c ≤ w.high ∧ w.high - c < 64) (missing : c ∈ w.holes) :
    (judgeWindow w c).refusal = some .late ∧
      (judgeWindow (judgeWindow w c).window c).refusal = some .duplicate := by
  have gone : c ∉ w.holes.erase c := unique.not_mem_erase
  simp [judgeWindow, Nat.not_lt.mpr inRange.1, Nat.not_lt.mpr inRange.2.1,
    Nat.not_le.mpr inRange.2.2, missing, gone]

/-- An incomplete observation history may never manufacture a precise missing prefix. -/
theorem incomplete_unknown (h : History) (s : Stamp) (change : Change)
    (unknown : h.complete = false) (adopted : change ≠ .same) :
    missingPrefix h s change = none := by
  simp [missingPrefix, unknown, adopted]

end UPProtocol.Safety
