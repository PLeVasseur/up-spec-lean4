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
  `req~wire-e2e-run-started~1`, `req~wire-e2e-run-adopted~2`
  `req~wire-e2e-increasing-newer-delivered~1`
  `req~wire-e2e-other-restart-cost~2`, `req~wire-e2e-receiver-at-most-one-retired~1`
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

/-- Three strictly increasing eligible arrivals give the exact default refusal count. -/
theorem ordered_recovery (a b c : Nat) (ab : a < b) (bc : b < c) :
    recovery [a, b, c] = [some .stale, some .stale, none] := by
  simp [recovery, observeRun, replay, candidate, extendRun, joinAt,
    Nat.not_le_of_lt ab, Nat.not_le_of_lt bc]

/-- For any threshold, the last required record high completes an eligible run. -/
theorem record_high_adopts (r : Reference) (run : Run) (c : Nat)
    (active : r.run = some run) (higher : run.last < c) :
    (candidate (run.increases + 1) r ⟨run.candidate, c⟩).change = .resync := by
  simp [candidate, active, extendRun, Nat.not_le_of_lt higher]

/-- RR7 and the sender guidance agree on the exact state after 0, 2, 1 and recovery on 3. -/
theorem reordered_run :
    let start := some (joinAt ⟨1, 4⟩)
    let prior := (observeRun false 2 start 2 [0, 2, 1]).getLast?
    (prior.bind Decision.next).bind Reference.run = some ⟨2, 2, 1⟩ ∧
      recovery [0, 2, 1, 3] = [some .stale, some .stale, some .stale, none] ∧
      recovery [0, 2, 2, 3] = [some .stale, some .stale, some .stale, none] := by
  decide

/-- No same-candidate non-increase can change the run. -/
theorem run_retained (run : Run) (c : Nat) (small : c ≤ run.last) :
    extendRun (some run) ⟨run.candidate, c⟩ = run := by
  simp [extendRun, small]

/-- Two newer starts displace A from retirement, allowing A to return through a run. -/
theorem displaced_retirement :
    let a := some (joinAt ⟨1, 0⟩)
    let b := (replay true 2 a ⟨2, 0⟩).next
    let c := (replay true 2 b ⟨3, 0⟩).next
    (replay true 2 b ⟨1, 1⟩).refusal = some .stale ∧
      (observeRun true 2 c 1 [1, 2, 3]).map Decision.refusal =
        [some .stale, some .stale, none] ∧
      (observeRun true 2 c 1 [1, 2, 3]).map Decision.change = [.same, .same, .resync] := by
  decide

/-- OI1 with no increasing declaration uses candidates and has no retirement. -/
theorem undeclared_increase :
    let a := some (joinAt ⟨1, 0⟩)
    let b := (replay false 2 a ⟨2, 1⟩)
    b.refusal = some .stale ∧ b.next.bind Reference.retired = none ∧
      b.next.bind Reference.run = some ⟨2, 1, 0⟩ := by decide

/-- While the register still names this older epoch, no new run can start. -/
theorem retired_blocked (r : Reference) (s : Stamp) (old : s.incarnation ≤ r.newest)
    (other : s.incarnation ≠ r.active) (held : r.retired = some s.incarnation) :
    (replay true 2 (some r) s).next = some r ∧
      (replay true 2 (some r) s).refusal = some .stale := by
  simp [replay, other, held, Nat.not_lt.mpr old]

/-- Skipping five opens a hole. Its late arrival fills it and makes another copy a repeat. -/
theorem late_fill_prevents_loss :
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

/-- A lost history cannot establish the number missing from a nonempty prefix. -/
theorem incomplete_unknown (h : History) (s : Stamp)
    (unknown : h.complete = false) (positive : s.counter ≠ 0) :
    missingPrefix h s = .unknown := by
  simp [missingPrefix, unknown, positive]

/-- Each run adoption publishes its own count and separately adds it to both running totals
-/
theorem adoption_report (h : History) (s : Stamp) (d : Decision) (change : d.change = .resync) :
    (remember h s d).adoption = some ⟨s, figure s.counter, missingPrefix h s⟩ ∧
      (remember h s d).neverArrived = h.neverArrived.add (missingPrefix h s) ∧
      (remember h s d).undelivered = h.undelivered.add (figure s.counter) := by
  cases he : d.refusal <;> simp [remember, refuse, change, he]

/-- A join, an immediate restart or an unchanged reference is not a run adoption: it
publishes no adoption and contributes zero to both adoption figures. -/
theorem no_adoption_unless_resync (h : History) (s : Stamp) (d : Decision)
    (change : d.change ≠ .resync) :
    (remember h s d).adoption = h.adoption ∧
      (remember h s d).neverArrived = h.neverArrived.add (.exact 0) ∧
      (remember h s d).undelivered = h.undelivered.add (.exact 0) := by
  cases he : d.refusal <;> simp [remember, refuse, change, he]

/-- Adding a zero contribution leaves an exact or saturated figure unchanged. -/
theorem add_zero_figure (f : Figure) (bounded : ∀ n, f = .exact n → n < 2^32) :
    f.add (.exact 0) = f := by
  cases f with
  | exact n => simp [Figure.add, figure, bounded n rfl]
  | saturated => rfl
  | unknown => rfl

/-- A join contributes nothing to either adoption figure and publishes no adoption. -/
theorem join_not_adoption (inc : Bool) (limit : Nat) (h : History) (s : Stamp)
    (fresh : h.ref = none) :
    (remember h s (replay inc limit h.ref s)).adoption = h.adoption ∧
      (remember h s (replay inc limit h.ref s)).neverArrived = h.neverArrived.add (.exact 0) ∧
      (remember h s (replay inc limit h.ref s)).undelivered = h.undelivered.add (.exact 0) := by
  apply no_adoption_unless_resync
  simp [fresh, replay]

/-- A later exact contribution cannot reestablish a cumulative total. -/
theorem unknown_sticky (h : History) (s : Stamp) (d : Decision) (u : h.neverArrived = .unknown) :
    (remember h s d).neverArrived = .unknown := by
  cases he : d.refusal <;> simp [remember, refuse, u, he, Figure.add]

/-- FG7 distinguishes reaching the maximum from overflowing that exact value. -/
theorem saturation_distinct :
    (Figure.exact (2^32 - 2)).add (.exact 1) = .exact (2^32 - 1) ∧
    (Figure.exact (2^32 - 1)).add (.exact 1) = .saturated ∧
    Figure.saturated.add (.exact 1) = .saturated := by decide

/-- A valid sparse window contains distinct holes strictly below the high-water mark. -/
def validHoles (w : Window) : Prop :=
  w.holes.Nodup ∧ ∀ n ∈ w.holes, n < w.high ∧ w.high - n < 64

/-- The gauge has only 63 possible positions since the high bit itself is set. -/
theorem holes_bounded (w : Window) (ok : validHoles w) : w.holes.length ≤ 63 := by
  have sub : w.holes ⊆ List.range' (w.high - 63) 63 := by
    intro n mem
    obtain ⟨_, _⟩ := ok.2 n mem
    apply List.mem_range'.mpr
    exact ⟨n - (w.high - 63), by omega, by omega⟩
  simpa using ok.1.length_le_of_subset sub

/-- A slide creates only new, disjoint positions. A late fill removes one. -/
theorem judge_valid (w : Window) (c : Nat) (ok : validHoles w) :
    validHoles (judgeWindow w c).window := by
  unfold judgeWindow
  split
  · let width := min 63 (c - w.high - 1)
    let added := List.range' (c - width) width
    let kept := w.holes.filter fun n => decide (c - n < 64)
    have fresh (n : Nat) (h : n ∈ added) : w.high < n ∧ n < c ∧ c - n < 64 := by
      obtain ⟨i, lt, eq⟩ := List.mem_range'.mp h
      unfold width at *
      omega
    have old (n : Nat) (h : n ∈ kept) : n < w.high ∧ c - n < 64 := by
      obtain ⟨mem, inside⟩ := List.mem_filter.mp h
      exact ⟨(ok.2 n mem).1, of_decide_eq_true inside⟩
    constructor
    · apply List.nodup_append.mpr
      refine ⟨List.nodup_range', ok.1.sublist List.filter_sublist, ?_⟩
      intro a ha b hb
      exact (Nat.ne_of_lt (Nat.lt_trans (old b hb).1 (fresh a ha).1)).symm
    · intro n mem
      rcases List.mem_append.mp mem with new | prior
      · exact (fresh n new).2
      · obtain ⟨_, _⟩ := old n prior
        change n < c ∧ c - n < 64
        omega
  · split
    · exact ok
    split
    · exact ok
    split
    · exact ⟨ok.1.erase c, fun n h => ok.2 n (List.mem_of_mem_erase h)⟩
    · exact ok

/-- FG7 on Publish uses the same gauge as a request, but refuses the first fill as late. -/
theorem gauge_fill :
    let full := judgeWindow ⟨4, 4, []⟩ 68
    let fill := judgeWindow full.window 30
    full.window.holes.length = 63 ∧ full.gap ∧ fill.window.holes.length = 62 ∧
      fill.refusal = some .late := by decide

/-- RR6. A newly increasing start delivers immediately and retires the previous reference. -/
theorem increasing_restart (limit : Nat) (r : Reference) (s : Stamp)
    (other : s.incarnation ≠ r.active) (newer : r.newest < s.incarnation) :
    replay true limit (some r) s =
      { next := some { joinAt s with retired := some r.active },
        change := .restart, lost := r.window.holes.length } := by
  simp [replay, other, newer]

/-- RR7. An unadopted candidate refusal preserves the window and finalizes no loss. -/
theorem candidate_refusal (limit : Nat) (r : Reference) (s : Stamp)
    (stale : (candidate limit r s).refusal = some .stale) :
    (candidate limit r s).lost = 0 ∧
      (candidate limit r s).next = some { r with run := some (extendRun r.run s) } := by
  by_cases complete : (extendRun r.run s).increases = limit <;>
    simp [candidate, complete] at stale ⊢

/-- RR7. A live candidate at count k needs exactly the remaining record highs.
The domain here is a non-increasing declaration with no interleaved reference delivery. -/
theorem qualifying_suffix (r : Reference) (id last k limit : Nat) (cs : List Nat)
    (other : id ≠ r.active) (active : r.run = some ⟨id, last, k⟩)
    (order : (last :: cs).Pairwise (· < ·)) (more : cs ≠ [])
    (enough : k + cs.length = limit) :
    (observeRun false limit (some r) id cs).map (fun d => (d.refusal, d.change, d.lost)) =
      List.replicate (cs.length - 1) (some .stale, .same, 0) ++
        [(none, .resync, r.window.holes.length)] := by
  induction cs generalizing r last k with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨bigger, tail⟩ := List.pairwise_cons.mp order
    have higher := Nat.not_le_of_lt (bigger x (by simp))
    cases xs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at enough
      simp [observeRun, replay, candidate, extendRun, other, active, higher, enough]
    | cons y ys =>
      have notYet : k + 1 ≠ limit := by simp at enough; omega
      let next := { r with run := some ⟨id, x, k + 1⟩ }
      have step : replay false limit (some r) ⟨id, x⟩ =
          { next := some next, refusal := some .stale } := by
        simp [replay, candidate, extendRun, other, active, higher, notYet, next]
      have rest := ih next x (k + 1) other rfl tail (by simp) (by simp at enough ⊢; omega)
      rw [observeRun, step, List.map_cons, rest]
      simp [List.replicate_succ, next]

/-- RR6. From an empty or different run, k+1 qualifying arrivals cost k refusals. -/
theorem ordered_arrivals (r : Reference) (id first limit : Nat) (cs : List Nat)
    (other : id ≠ r.active) (fresh : ∀ run ∈ r.run, run.candidate ≠ id)
    (order : (first :: cs).Pairwise (· < ·)) (positive : 0 < limit)
    (length : cs.length = limit) :
    (observeRun false limit (some r) id (first :: cs)).map
      (fun d => (d.refusal, d.change, d.lost)) =
      List.replicate limit (some .stale, .same, 0) ++ [(none, .resync, r.window.holes.length)] := by
  have start : extendRun r.run ⟨id, first⟩ = ⟨id, first, 0⟩ := by
    cases h : r.run with
    | none => rfl
    | some run => simp [extendRun, fresh run h]
  let next := { r with run := some ⟨id, first, 0⟩ }
  have step : replay false limit (some r) ⟨id, first⟩ =
      { next := some next, refusal := some .stale } := by
    simp [replay, candidate, other, start, Nat.ne_of_lt positive, next]
  have rest := qualifying_suffix next id first 0 limit cs other rfl order
    (by intro h; simp [h] at length; omega) (by omega)
  rw [observeRun, step, List.map_cons, rest, length]
  cases limit with
  | zero => contradiction
  | succ n => simp [List.replicate_succ, next]

/-- A fresh, restarted or resynchronized reference has no holes. Retained windows slide. -/
theorem replay_valid (inc : Bool) (limit : Nat) (r : Option Reference) (s : Stamp)
    (ok : ∀ old ∈ r, validHoles old.window) :
    ∀ next ∈ (replay inc limit r s).next, validHoles next.window := by
  cases r with
  | none => simp [replay, joinAt, validHoles]
  | some old =>
    have prior := ok old rfl
    simp only [replay]
    split
    · simpa using judge_valid old.window s.counter prior
    split
    · simp [joinAt, validHoles]
    split
    · simpa using prior
    · dsimp only [candidate]
      split
      · simp [validHoles]
      · simpa using prior

/-- The pending gauge stays within its physical domain on any replay trace from entry. -/
theorem pending_bound (inc : Bool) (limit : Nat) (xs : List Stamp) :
    let final := xs.foldl (fun r s => (replay inc limit r s).next) none
    ∀ q ∈ final, q.window.holes.length ≤ 63 := by
  have step (ys : List Stamp) (start : Option Reference)
      (ok : ∀ r ∈ start, validHoles r.window) :
      ∀ q ∈ ys.foldl (fun r s => (replay inc limit r s).next) start, validHoles q.window := by
    induction ys generalizing start with
    | nil => exact ok
    | cons s ys ih => exact ih _ (replay_valid inc limit start s ok)
  intro final q mem
  exact holes_bounded _ (step xs none (by simp) q mem)

end UPProtocol.Safety
