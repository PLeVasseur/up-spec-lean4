import UPProtocol.Spec.Safety.Replay
import UPProtocol.Thm.Wires.Slots

/-!
# Retained high water and restart oracles

## Main definitions
`continuous` quantifies over decisions of the complete topic machine.

## Main theorems
`retained_high`, `ordered_recovery`, `record_high_adopts`, `eviction_counts_loss`,
`replay_eq_wires_dispatch` and `pending_bound`.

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

/-- On every admitted limit `[1, 255]`, `Safety.replay` delegates directly to canonical Layer 2
`Wires.Replay.dispatch`. -/
theorem replay_eq_wires_dispatch (inc : Bool) (lim : Wires.Replay.Limit)
    (state : Option Reference) (s : Stamp) :
    replay inc lim.value state s =
      resultOfWires state
        (Wires.Replay.dispatch (topicPolicy inc lim) (stateToWires state) s.toWires) := by
  have hCfg : Wires.Replay.configure (some lim.value) = some lim := by
    simp [Wires.Replay.configure, lim.positive, lim.bounded]
  simp [replay, hCfg]

/-- `Safety.pending` delegates directly to canonical Layer 2 `Wires.Replay.pending`. -/
theorem pending_eq_wires_pending (h : History) :
    pending h = Wires.Replay.pending (stateToWires h.ref) := rfl

private theorem configure_some_val {n : Nat} {lim : Wires.Replay.Limit}
    (h : Wires.Replay.configure (some n) = some lim) : lim.value = n := by
  unfold Wires.Replay.configure at h
  dsimp only [Option.getD_some] at h
  split at h
  · cases h; rfl
  · contradiction

private theorem start_ofWires (c : Nat) :
    Window.ofWires (Wires.Replay.start c) = ⟨c, c, []⟩ := by
  unfold Window.ofWires Wires.Replay.start
  have hNil : ((List.finRange 64).filterMap fun i =>
      if decide (0 < i.val ∧ c + i.val ≤ c) && !(Vector.replicate 64 true)[i.val] then
        some (c - i.val)
      else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i _
    have hFalse : ¬(0 < i.val ∧ c + i.val ≤ c) := by omega
    simp [hFalse]
  rw [hNil]
  rfl

/-- Topic acceptance within a reference is exactly a strict increase. -/
theorem topic_projection (w : Window) (c : Nat) :
    (judgeWindow w c).refusal = none ↔ w.high < c := by
  unfold judgeWindow Wires.Replay.judge
  dsimp only [Window.toWires]
  split
  · simp_all
  · repeat split <;> simp_all

/-- Below-floor takes precedence even if the counter is also out of window. -/
theorem below_floor_first (w : Window) (c : Nat) (valid : w.floor ≤ w.high)
    (below : c < w.floor) : (judgeWindow w c).refusal = some .belowFloor := by
  simp [judgeWindow, Wires.Replay.judge, Window.toWires, below,
    show ¬c > w.high by omega, causeToFault]

private theorem wires_judge_high_mono (route : Wires.Replay.Route) (w : Wires.Replay.Window)
    (c : Nat) : w.high ≤ (Wires.Replay.judge route w c).window.high := by
  unfold Wires.Replay.judge
  split
  · simp [Wires.Replay.slide]; omega
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · simp [Wires.Replay.mark]

private theorem judge_window_high_mono (w : Window) (c : Nat) :
    w.high ≤ (judgeWindow w c).window.high := by
  unfold judgeWindow
  dsimp only
  split
  · exact Nat.le_refl _
  · exact wires_judge_high_mono .topic w.toWires c

private theorem stateOfWires_preserves_same (r : Reference) (res : Wires.Replay.Result)
    (hEv : res.event = .ordinary)
    (hKeep : ∃ q, (res.next = .synced q ∨ ∃ run, res.next = .resyncing q run) ∧
      q.incarnation = r.active ∧ r.window.high ≤ q.window.high) :
    ∃ q, (resultOfWires (some r) res).next = some q ∧
      q.active = r.active ∧ r.window.high ≤ q.window.high := by
  obtain ⟨q, hNext, hInc, hHigh⟩ := hKeep
  rcases hNext with hS | ⟨run, hR⟩
  · refine ⟨⟨q.incarnation, q.newest,
      if q.window == r.window.toWires then r.window else Window.ofWires q.window,
      q.retired, none⟩, ?_, hInc, ?_⟩
    · simp only [resultOfWires, hEv, ↓reduceIte, stateOfWires, hS]
    · dsimp only
      split
      · exact Nat.le_refl _
      · exact hHigh
  · refine ⟨⟨q.incarnation, q.newest,
      if q.window == r.window.toWires then r.window else Window.ofWires q.window,
      q.retired, some (Run.ofWires run)⟩, ?_, hInc, ?_⟩
    · simp only [resultOfWires, hEv, ↓reduceIte, stateOfWires, hR]
    · dsimp only
      split
      · exact Nat.le_refl _
      · exact hHigh

/-- Non-replacing decisions keep the epoch and cannot reduce its high-water mark. -/
theorem same_reference (inc : Bool) (limit : Nat) (r : Reference) (x : Stamp)
    (h : (replay inc limit (some r) x).change = .same) :
    ∃ q, (replay inc limit (some r) x).next = some q ∧
      q.active = r.active ∧ r.window.high ≤ q.window.high := by
  unfold replay at h ⊢
  cases hCfg : Wires.Replay.configure (some limit) with
  | some lim =>
    simp only [hCfg] at h ⊢
    cases hRun : r.run with
    | none =>
      simp only [stateToWires, hRun, Wires.Replay.dispatch, Wires.Replay.against] at h ⊢
      cases hCl : Wires.Replay.classify (topicPolicy inc lim) r.toWires x.toWires.incarnation
      · simp only [hCl] at h ⊢
        apply stateOfWires_preserves_same r _ rfl
        refine ⟨{ r.toWires with
            window := (Wires.Replay.judge .topic r.window.toWires x.counter).window },
          .inl ?_, rfl, wires_judge_high_mono .topic r.window.toWires x.counter⟩
        split <;> rfl
      · simp [hCl, resultOfWires, eventToChange] at h
      · simp only [hCl] at h ⊢
        exact stateOfWires_preserves_same r _ rfl
          ⟨r.toWires, .inl rfl, rfl, Nat.le_refl _⟩
      · simp only [hCl, Wires.Replay.track] at h ⊢
        exact stateOfWires_preserves_same r _ rfl
          ⟨r.toWires, .inr ⟨_, rfl⟩, rfl, Nat.le_refl _⟩
    | some run =>
      simp only [stateToWires, hRun, Wires.Replay.dispatch, Wires.Replay.against] at h ⊢
      cases hCl : Wires.Replay.classify (topicPolicy inc lim) r.toWires x.toWires.incarnation
      · simp only [hCl] at h ⊢
        apply stateOfWires_preserves_same r _ rfl
        refine ⟨{ r.toWires with
            window := (Wires.Replay.judge .topic r.window.toWires x.counter).window },
          ?_, rfl, wires_judge_high_mono .topic r.window.toWires x.counter⟩
        split
        · exact .inr ⟨run.toWires, rfl⟩
        · exact .inl rfl
      · simp [hCl, resultOfWires, eventToChange] at h
      · simp only [hCl] at h ⊢
        exact stateOfWires_preserves_same r _ rfl
          ⟨r.toWires, .inr ⟨_, rfl⟩, rfl, Nat.le_refl _⟩
      · simp only [hCl] at h ⊢
        dsimp [topicPolicy, Wires.Replay.track, Run.toWires, Stamp.toWires] at h ⊢
        by_cases hCand : x.incarnation ≠ run.candidate
        · simp only [hCand]
          exact stateOfWires_preserves_same r _ rfl
            ⟨r.toWires, .inr ⟨_, rfl⟩, rfl, Nat.le_refl _⟩
        · simp only [hCand, ↓reduceIte] at h ⊢
          by_cases hLe : x.counter ≤ run.last
          · simp only [hLe, ↓reduceIte]
            exact stateOfWires_preserves_same r _ rfl
              ⟨r.toWires, .inr ⟨_, rfl⟩, rfl, Nat.le_refl _⟩
          · simp only [hLe, ↓reduceIte] at h ⊢
            by_cases hDone : run.increases + 1 = lim.value
            · simp [hDone, Wires.Replay.adopt, resultOfWires, eventToChange] at h
            · simp only [hDone, ↓reduceIte]
              exact stateOfWires_preserves_same r _ rfl
                ⟨r.toWires, .inr ⟨_, rfl⟩, rfl, Nat.le_refl _⟩
  | none =>
    simp only [hCfg] at h ⊢
    by_cases hAct : x.incarnation = r.active
    · simp only [hAct, ↓reduceIte]
      exact ⟨_, rfl, rfl, judge_window_high_mono r.window x.counter⟩
    · simp only [hAct, ↓reduceIte] at h ⊢
      by_cases hNew : (inc && decide (r.newest < x.incarnation)) = true
      · simp [hNew] at h
      · simp only [hNew, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hRet : (inc && decide (r.retired = some x.incarnation)) = true
        · simp only [hRet, ↓reduceIte]
          exact ⟨r, rfl, rfl, Nat.le_refl _⟩
        · simp only [hRet, Bool.false_eq_true, ↓reduceIte, candidate, hCfg] at h ⊢
          by_cases hFin : (extendRun r.run x).increases = limit
          · simp [hFin] at h
          · simp only [hFin, ↓reduceIte]
            exact ⟨_, rfl, rfl, Nat.le_refl _⟩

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
  have hCfg : Wires.Replay.configure (some 2) = some ⟨2, by omega, by omega⟩ := by
    simp [Wires.Replay.configure]
  simp [recovery, observeRun, replay, hCfg, topicPolicy, stateToWires, stateOfWires,
    resultOfWires, joinAt, Reference.toWires, Run.toWires, Run.ofWires, Stamp.toWires,
    Wires.Replay.dispatch, Wires.Replay.against, Wires.Replay.classify,
    Wires.Replay.track, Wires.Replay.adopt, causeToFault,
    Nat.not_le_of_lt ab, Nat.not_le_of_lt bc]

/-- For any threshold, the last required record high completes an eligible run. -/
theorem record_high_adopts (r : Reference) (run : Run) (c : Nat)
    (active : r.run = some run) (higher : run.last < c) :
    (candidate (run.increases + 1) r ⟨run.candidate, c⟩).change = .resync := by
  unfold candidate
  cases hCfg : Wires.Replay.configure (some (run.increases + 1)) with
  | some lim =>
    have hVal := configure_some_val hCfg
    simp [active, Run.toWires, Stamp.toWires, Wires.Replay.track, Nat.not_le_of_lt higher,
      hVal, Wires.Replay.adopt, resultOfWires, eventToChange]
  | none =>
    simp [active, extendRun, Nat.not_le_of_lt higher]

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
  have hCfg : Wires.Replay.configure (some 2) = some ⟨2, by omega, by omega⟩ := by
    simp [Wires.Replay.configure]
  cases hRun : r.run with
  | none =>
    simp [replay, hCfg, topicPolicy, stateToWires, hRun, Reference.toWires, Stamp.toWires,
      Wires.Replay.dispatch, Wires.Replay.against, Wires.Replay.classify, Wires.Replay.retain,
      other, held, Nat.not_lt.mpr old, resultOfWires, stateOfWires, causeToFault]
    cases r; simp_all
  | some run =>
    simp [replay, hCfg, topicPolicy, stateToWires, hRun, Reference.toWires, Run.toWires,
      Run.ofWires, Stamp.toWires, Wires.Replay.dispatch, Wires.Replay.against,
      Wires.Replay.classify, Wires.Replay.retain, other, held, Nat.not_lt.mpr old,
      resultOfWires, stateOfWires, causeToFault]
    cases r; simp_all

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
  have hCases : c = 69 ∨ c = 70 := by omega
  rcases hCases with rfl | rfl <;> decide

/-- Reference replacement accounts for all open holes via canonical `Wires.Replay.evicted`. -/
theorem restart_flush (r : Reference) (s : Stamp) (other : s.incarnation ≠ r.active)
    (newer : r.newest < s.incarnation) :
    (replay true 2 (some r) s).lost = Wires.Replay.evicted r.window.toWires 64 := by
  have hCfg : Wires.Replay.configure (some 2) = some ⟨2, by omega, by omega⟩ := by
    simp [Wires.Replay.configure]
  cases hRun : r.run <;>
    simp [replay, hCfg, topicPolicy, stateToWires, hRun, Reference.toWires, Stamp.toWires,
      Wires.Replay.dispatch, Wires.Replay.against, Wires.Replay.classify, other, newer,
      resultOfWires]

private theorem judge_late_eq (w : Window) (c : Nat)
    (hNotGt : ¬c > w.high) (hNotLt : ¬c < w.floor) (hNotGe : ¬w.high - c ≥ 64)
    (hBit : Wires.Replay.bit w.toWires (w.high - c) = false) :
    Wires.Replay.judge .topic w.toWires c =
      { window := Wires.Replay.mark w.toWires c, refusal := some .lateTopic } := by
  unfold Wires.Replay.judge
  have hHigh : w.toWires.high = w.high := rfl
  have hFloor : w.toWires.floor = w.floor := rfl
  rw [hHigh, hFloor]
  simp only [hNotGt, hNotLt, hNotGe, hBit, ↓reduceIte, Bool.false_eq_true]

private theorem judge_dup_eq (w : Window) (c : Nat)
    (hNotGt : ¬c > w.high) (hNotLt : ¬c < w.floor) (hNotGe : ¬w.high - c ≥ 64)
    (hBit : Wires.Replay.bit w.toWires (w.high - c) = true) :
    (Wires.Replay.judge .topic w.toWires c).refusal = some .duplicate := by
  unfold Wires.Replay.judge
  have hHigh : w.toWires.high = w.high := rfl
  have hFloor : w.toWires.floor = w.floor := rfl
  rw [hHigh, hFloor]
  simp only [hNotGt, hNotLt, hNotGe, hBit, ↓reduceIte]

private theorem mark_not_mem_holes (w : Window) (c : Nat) :
    c ∉ (Window.ofWires (Wires.Replay.mark w.toWires c)).holes := by
  simp only [Window.ofWires, List.mem_reverse, List.mem_filterMap, not_exists, not_and]
  intro i _ hSome
  split at hSome
  · rename_i hCond
    have hEqC : (Wires.Replay.mark w.toWires c).high - i.val = c := Option.some.inj hSome
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hCond
    have hHighM : (Wires.Replay.mark w.toWires c).high = w.high := rfl
    rw [hHighM] at hEqC hCond
    have hI : i.val = w.high - c := by omega
    have hMark : (Wires.Replay.mark w.toWires c).seenBitmap[i.val] = true := by
      unfold Wires.Replay.mark
      have hHighW : w.toWires.high = w.high := rfl
      simp only [hHighW, Vector.getElem_ofFn, hI, ↓reduceIte]
    rw [hMark] at hCond
    cases hCond.2
  · cases hSome

/-- Revisiting a late counter changes the named refusal to duplicate. -/
theorem late_then_duplicate (w : Window) (c : Nat)
    (inRange : w.floor ≤ c ∧ c < w.high ∧ w.high - c < 64) (missing : c ∈ w.holes) :
    (judgeWindow w c).refusal = some .late ∧
      (judgeWindow (judgeWindow w c).window c).refusal = some .duplicate := by
  have hNotGt : ¬c > w.high := by omega
  have hNotLt : ¬c < w.floor := by omega
  have hNotGe : ¬w.high - c ≥ 64 := by omega
  have hBit : Wires.Replay.bit w.toWires (w.high - c) = false := by
    unfold Wires.Replay.bit Window.toWires
    simp only [inRange.2.2, ↓reduceDIte, Vector.getElem_ofFn, decide_eq_false_iff_not, not_or]
    refine ⟨by omega, by omega, ?_⟩
    have hSub : w.high - (w.high - c) = c := by omega
    rw [hSub]
    exact fun h => h missing
  have hJ1 := judge_late_eq w c hNotGt hNotLt hNotGe hBit
  have hRef1 : (judgeWindow w c).refusal = some .late := by
    unfold judgeWindow
    dsimp only
    rw [hJ1]
    rfl
  refine ⟨hRef1, ?_⟩
  have hNe : (Wires.Replay.mark w.toWires c == w.toWires) = false := by
    rw [beq_eq_false_iff_ne]
    intro hEq
    have hAt := congrArg (fun x : Wires.Replay.Window => Wires.Replay.bit x (w.high - c)) hEq
    rw [hBit] at hAt
    have hHigh : w.toWires.high = w.high := rfl
    unfold Wires.Replay.bit Wires.Replay.mark at hAt
    simp only [hHigh, inRange.2.2, ↓reduceDIte, Vector.getElem_ofFn] at hAt
    cases hAt
  have hWin : (judgeWindow w c).window = Window.ofWires (Wires.Replay.mark w.toWires c) := by
    unfold judgeWindow
    dsimp only
    rw [hJ1]
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  rw [hWin]
  let w2 := Window.ofWires (Wires.Replay.mark w.toWires c)
  have hHigh2 : w2.high = w.high := rfl
  have hFloor2 : w2.floor = w.floor := rfl
  have hNotMem : c ∉ w2.holes := mark_not_mem_holes w c
  have hBit2 : Wires.Replay.bit w2.toWires (w2.high - c) = true := by
    unfold Wires.Replay.bit Window.toWires
    simp only [hHigh2, hFloor2, inRange.2.2, ↓reduceDIte, Vector.getElem_ofFn, decide_eq_true_eq]
    right; right
    have hSub : w.high - (w.high - c) = c := by omega
    rw [hSub]
    exact hNotMem
  have hJ2 := judge_dup_eq w2 c (by rw [hHigh2]; exact hNotGt)
    (by rw [hFloor2]; exact hNotLt) (by rw [hHigh2]; exact hNotGe) hBit2
  unfold judgeWindow
  dsimp only
  rw [hJ2]
  rfl

/-- An installed slot budgets 64 retained stamps and 64 local loss markers. -/
def History.bounded (h : History) : Prop :=
  h.evidence.budget = 64 ∧ Wires.Replay.Bounded h.evidence

private theorem missed_budget (e : Wires.Replay.Evidence) (s : Wires.E2E.Stamp) :
    (Wires.Replay.missed e s).budget = e.budget := by
  unfold Wires.Replay.missed
  split <;> first | rfl | split <;> rfl

/-- The losing thread leaves the fixed budgets and the distinct set intact. -/
theorem contend_bounded (h : History) (s : Stamp) (ok : h.bounded) :
    (contend h s).bounded ∧ (contend h s).evidence.seen = h.evidence.seen := by
  refine ⟨⟨(missed_budget _ _).trans ok.1, Wires.Replay.missed_bounded _ _ ok.2⟩, ?_⟩
  unfold contend refuse
  dsimp only
  unfold Wires.Replay.missed
  split <;> first | rfl | split <;> rfl

/-- Every committed decision preserves the distinct-stamp and uncertainty bounds. -/
theorem remember_bounded (h : History) (s : Stamp) (d : Decision) (ok : h.bounded) :
    (remember h s d).bounded := by
  have ev : (remember h s d).evidence = Wires.Replay.remember h.evidence s.toWires := by
    cases he : d.refusal <;> simp [remember, refuse, he]
  rw [History.bounded, ev]
  refine ⟨?_, Wires.Replay.remember_bounded _ _ ok.2⟩
  unfold Wires.Replay.remember
  split
  · exact ok.1
  dsimp only
  split
  · rw [missed_budget]; exact ok.1
  · exact ok.1

/-- The whole prefix is witnessed, including the empty prefix, even after marker overflow. -/
theorem full_prefix_zero (h : History) (s : Stamp)
    (full : (h.evidence.seen.filter (Wires.Replay.before s.toWires)).length = s.counter) :
    missingPrefix h s = .exact 0 := by
  simp only [missingPrefix, full, ↓reduceIte]

/-- A distinct prefix with an unwitnessed member cannot cover all counters. The range
is used only in the proof. The executable test visits at most the retained stamps. -/
theorem missing_member_short (h : History) (x s : Stamp) (distinct : h.evidence.seen.Nodup)
    (prior : Wires.Replay.before s.toWires x.toWires) (new : x.toWires ∉ h.evidence.seen) :
    (h.evidence.seen.filter (Wires.Replay.before s.toWires)).length < s.counter := by
  let kept := h.evidence.seen.filter (Wires.Replay.before s.toWires)
  have clean : (x.toWires :: kept).Nodup := List.nodup_cons.mpr
    ⟨fun hx => new (List.mem_filter.mp hx).1, distinct.sublist List.filter_sublist⟩
  have subset : x.toWires :: kept ⊆
      (List.range s.counter).map (fun n => Wires.E2E.Stamp.mk n s.incarnation) := by
    intro y hy
    have inside : Wires.Replay.before s.toWires y := by
      rcases List.mem_cons.mp hy with rfl | rest
      · exact prior
      · exact (List.mem_filter.mp rest).2
    have inside : y.incarnation = s.incarnation ∧ y.counter < s.counter :=
      of_decide_eq_true inside
    exact List.mem_map.mpr ⟨y.counter, List.mem_range.mpr inside.2, by rw [← inside.1]⟩
  simpa only [List.length_cons, List.length_map, List.length_range, kept,
    Nat.lt_iff_add_one_le] using clean.length_le_of_subset subset

/-- A possible loss matters only if some counter in the prefix remains unproved. -/
theorem incomplete_unknown (h : History) (s : Stamp)
    (unknown : h.evidence.overflow || h.evidence.uncertain.any (Wires.Replay.before s.toWires))
    (short : (h.evidence.seen.filter (Wires.Replay.before s.toWires)).length < s.counter) :
    missingPrefix h s = .unknown := by
  simp only [missingPrefix, Nat.ne_of_lt short, ↓reduceIte, unknown]

/-- Earlier uncertainty, including the sticky flag, cannot change a later publication. -/
theorem prefix_independent (h : History) (s : Stamp) (prior : CumulativeFigure) :
    missingPrefix { h with neverArrived := prior } s = missingPrefix h s := rfl

/-- A busy duplicate leaves every prefix count provable to exactly the same extent. -/
theorem redundant_busy (h : History) (x s : Stamp) (seen : x.toWires ∈ h.evidence.seen) :
    missingPrefix (contend h x) s = missingPrefix h s := by
  simp only [missingPrefix, contend, refuse, (Wires.Replay.redundant_copy _ _ seen).1]

/-- Losing the first evidence of a relevant stamp marks this prefix unknown. -/
theorem busy_first_unknown (h : History) (x s : Stamp) (distinct : h.evidence.seen.Nodup)
    (prior : Wires.Replay.before s.toWires x.toWires) (new : x.toWires ∉ h.evidence.seen) :
    missingPrefix (contend h x) s = .unknown := by
  apply incomplete_unknown
  · simp only [contend, refuse, Wires.Replay.missed, new, false_or]
    split
    · rename_i mem
      rw [List.any_eq_true.mpr ⟨_, mem, prior⟩, Bool.or_true]
    split <;> simp [prior]
  · have short := missing_member_short h x s distinct prior new
    unfold contend refuse
    dsimp only
    unfold Wires.Replay.missed
    split <;> first | exact short | split <;> exact short

/-- Only the adopting incarnation's earlier counters enter this exact or saturated count. -/
theorem localized_prefix (h : History) (s : Stamp)
    (localLoss : h.evidence.overflow = false)
    (outside : h.evidence.uncertain.any (Wires.Replay.before s.toWires) = false) :
    missingPrefix h s =
      figure (s.counter - (h.evidence.seen.filter (Wires.Replay.before s.toWires)).length) := by
  simp only [missingPrefix, localLoss, outside, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i full
    rw [full, Nat.sub_self]
    rfl
  · rfl

/-- Each run adoption publishes its own count and separately adds it to both running totals. -/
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

/-- Adding a zero contribution leaves an exact (`n < 2^32 - 1`), saturated or unknown figure
unchanged. -/
theorem add_zero_figure (f : Figure) (bounded : ∀ n, f = .exact n → n < 2^32 - 1) :
    f.add (.exact 0) = f := by
  cases f with
  | exact n => simp [Figure.add, figure, bounded n rfl]
  | saturated => rfl
  | unknown => rfl

/-- Adding a zero contribution leaves a well-formed cumulative figure unchanged. -/
theorem add_zero_cumulative (c : CumulativeFigure)
    (hSat : c.saturated = true → c.value = 2^32 - 1)
    (hUnsat : c.saturated = false → c.value < 2^32 - 1) :
    c.add (.exact 0) = c := by
  cases hs : c.saturated with
  | true =>
    have hv := hSat hs
    cases c; simp_all [CumulativeFigure.add]
  | false =>
    have hv := hUnsat hs
    have hnot : ¬ (2^32 - 1 ≤ c.value + 0) := by omega
    cases c; simp_all [CumulativeFigure.add]

/-- A join contributes nothing to either adoption figure and publishes no adoption. -/
theorem join_not_adoption (inc : Bool) (limit : Nat) (h : History) (s : Stamp)
    (fresh : h.ref = none) :
    (remember h s (replay inc limit h.ref s)).adoption = h.adoption ∧
      (remember h s (replay inc limit h.ref s)).neverArrived = h.neverArrived.add (.exact 0) ∧
      (remember h s (replay inc limit h.ref s)).undelivered = h.undelivered.add (.exact 0) := by
  apply no_adoption_unless_resync
  unfold replay
  cases Wires.Replay.configure (some limit) <;>
    simp [fresh, stateToWires, Wires.Replay.dispatch, resultOfWires, eventToChange]

/-- A later exact contribution cannot restore completeness of a cumulative figure
(`req~ssr-e2e-cumulative-incomplete~2`). -/
theorem unknown_sticky (h : History) (s : Stamp) (d : Decision)
    (u : h.neverArrived.incomplete = true) :
    (remember h s d).neverArrived.incomplete = true := by
  have hAdd (f : Figure) : (h.neverArrived.add f).incomplete = true := by
    cases f with
    | exact n =>
      dsimp only [CumulativeFigure.add]
      split <;> simp [u]
    | saturated => simp [CumulativeFigure.add, u]
    | unknown => simp [CumulativeFigure.add]
  cases he : d.refusal <;> simp [remember, refuse, he, hAdd]

/-- Saturation of the cumulative figure is sticky and never clears on later `unknown` or exact
contributions (`req~ssr-e2e-saturation-not-exact~1`). -/
theorem saturated_sticky (h : History) (s : Stamp) (d : Decision)
    (hSat : h.neverArrived.saturated = true) (hVal : h.neverArrived.value = 2^32 - 1) :
    (remember h s d).neverArrived.saturated = true ∧
      (remember h s d).neverArrived.value = 2^32 - 1 := by
  have hAdd (f : Figure) : (h.neverArrived.add f).saturated = true ∧
      (h.neverArrived.add f).value = 2^32 - 1 := by
    cases f with
    | exact n => simp [CumulativeFigure.add, hSat]
    | saturated => simp [CumulativeFigure.add]
    | unknown => simp [CumulativeFigure.add, hSat, hVal]
  cases he : d.refusal <;> simp [remember, refuse, he, hAdd]

/-- An `unknown` contribution preserves the known cumulative mass and saturation flag while
stickily marking the cumulative figure incomplete and not exact. -/
theorem unknown_preserves_count (c : CumulativeFigure) :
    (c.add .unknown).value = c.value ∧
    (c.add .unknown).saturated = c.saturated ∧
    (c.add .unknown).incomplete = true ∧
    (c.add .unknown).isExact = false := by
  simp [CumulativeFigure.add, CumulativeFigure.isExact]

/-- FG7 / FG24 (`req~ssr-e2e-saturation-not-exact~1`): `M - 1 = 2^32 - 2` is exact, landing on
`M = 2^32 - 1` is saturated (never exact), crossing `M` is saturated, and further increments stay
saturated. -/
theorem saturation_distinct :
    figure (2^32 - 2) = .exact (2^32 - 2) ∧
    figure (2^32 - 1) = .saturated ∧
    (Figure.exact (2^32 - 3)).add (.exact 1) = .exact (2^32 - 2) ∧
    (Figure.exact (2^32 - 2)).add (.exact 1) = .saturated ∧
    (Figure.exact (2^32 - 3)).add (.exact 5) = .saturated ∧
    Figure.saturated.add (.exact 1) = .saturated := by decide

/-- A valid sparse window contains distinct holes strictly below the high-water mark and at or
above the floor. -/
def validHoles (w : Window) : Prop :=
  w.holes.Nodup ∧ ∀ n ∈ w.holes, w.floor ≤ n ∧ n < w.high ∧ w.high - n < 64

/-- The gauge has only 63 possible positions since the high bit itself is set. -/
theorem holes_bounded (w : Window) (ok : validHoles w) : w.holes.length ≤ 63 := by
  have sub : w.holes ⊆ List.range' (w.high - 63) 63 := by
    intro n mem
    obtain ⟨_, _, _⟩ := ok.2 n mem
    apply List.mem_range'.mpr
    exact ⟨n - (w.high - 63), by omega, by omega⟩
  simpa using ok.1.length_le_of_subset sub

private theorem nodup_filterMap_of_inj {α β : Type} (l : List α) (f : α → Option β)
    (hNodup : l.Nodup)
    (hInj : ∀ a ∈ l, ∀ b ∈ l, ∀ y, f a = some y → f b = some y → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hxNotMem, hxsNodup⟩ := List.nodup_cons.mp hNodup
    have ih' := ih hxsNodup (fun a ha b hb => hInj a (by simp [ha]) b (by simp [hb]))
    simp only [List.filterMap_cons]
    cases hfx : f x with
    | none => exact ih'
    | some y =>
      refine List.nodup_cons.mpr ⟨?_, ih'⟩
      intro hyMem
      obtain ⟨b, hbMem, hfb⟩ := List.mem_filterMap.mp hyMem
      have hEq := hInj x (by simp) b (by simp [hbMem]) y hfx hfb
      exact hxNotMem (hEq ▸ hbMem)

private theorem nodup_reverse_aux {α : Type} (l : List α) (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons]
    exact List.nodup_append.mpr ⟨ih hxs, by simp,
      fun a ha b hb => by
        simp only [List.mem_singleton] at hb
        subst hb
        intro hEq
        subst hEq
        exact hx (List.mem_reverse.mp ha)⟩

/-- Every window projected from canonical Layer 2 `Wires.Replay.Window` satisfies `validHoles`. -/
theorem ofWires_validHoles (ww : Wires.Replay.Window) : validHoles (Window.ofWires ww) := by
  unfold validHoles Window.ofWires
  dsimp only
  let f : Fin 64 → Option Nat := fun i =>
    if decide (0 < i.val ∧ ww.floor + i.val ≤ ww.high) && !ww.seenBitmap[i.val] then
      some (ww.high - i.val)
    else none
  constructor
  · apply nodup_reverse_aux
    apply nodup_filterMap_of_inj (List.finRange 64) f (List.nodup_finRange 64)
    intro a _ b _ y ha hb
    simp only [f] at ha hb
    split at ha <;> try contradiction
    split at hb <;> try contradiction
    rename_i hca hcb
    have hEq : ww.high - a.val = ww.high - b.val :=
      (Option.some.inj ha).trans (Option.some.inj hb).symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hca hcb
    exact Fin.ext (by omega)
  · intro n hn
    rw [List.mem_reverse] at hn
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hn
    split at hi
    · rename_i hCond
      cases hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      omega
    · contradiction

/-- A slide creates only new, disjoint positions. A late fill removes one. -/
theorem judge_valid (w : Window) (c : Nat) (ok : validHoles w) :
    validHoles (judgeWindow w c).window := by
  unfold judgeWindow
  dsimp only
  split
  · exact ok
  · exact ofWires_validHoles _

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
        change := .restart, lost := Wires.Replay.evicted r.window.toWires 64 } := by
  unfold replay
  cases hCfg : Wires.Replay.configure (some limit) with
  | some lim =>
    cases hRun : r.run <;>
      simp [topicPolicy, stateToWires, hRun, Reference.toWires, Stamp.toWires,
        Wires.Replay.dispatch, Wires.Replay.against, Wires.Replay.classify, other, newer,
        resultOfWires, stateOfWires, eventToChange, joinAt]
  | none =>
    simp [other, newer]

/-- RR7. An unadopted candidate refusal preserves the window and finalizes no loss. -/
theorem candidate_refusal (limit : Nat) (r : Reference) (s : Stamp)
    (stale : (candidate limit r s).refusal = some .stale) :
    (candidate limit r s).lost = 0 ∧
      (candidate limit r s).next = some { r with run := some (extendRun r.run s) } := by
  unfold candidate at stale ⊢
  cases hCfg : Wires.Replay.configure (some limit) with
  | some lim =>
    simp only [hCfg] at stale ⊢
    cases hRun : r.run with
    | none =>
      simp [Wires.Replay.track, resultOfWires, stateOfWires, Reference.toWires,
        Run.ofWires, Stamp.toWires, extendRun]
    | some run =>
      rw [hRun] at stale
      simp only [Option.map_some, Wires.Replay.track, Run.toWires, Stamp.toWires] at stale ⊢
      by_cases hCand : s.incarnation ≠ run.candidate
      · simp [hCand, resultOfWires, stateOfWires, Reference.toWires, Run.ofWires, extendRun,
          Ne.symm hCand]
      · simp only [hCand, ↓reduceIte] at stale ⊢
        have hEq : run.candidate = s.incarnation := by grind
        by_cases hLe : s.counter ≤ run.last
        · cases run
          dsimp only at hEq hLe
          simp [hLe, hEq, resultOfWires, stateOfWires, Reference.toWires, Run.ofWires, extendRun]
        · simp only [hLe, ↓reduceIte] at stale ⊢
          by_cases hDone : run.increases + 1 = lim.value
          · simp [hDone, Wires.Replay.adopt, resultOfWires] at stale
          · simp [hDone, hLe, resultOfWires, stateOfWires, Reference.toWires, Run.ofWires,
              extendRun, hEq]
  | none =>
    simp only [hCfg] at stale ⊢
    by_cases complete : (extendRun r.run s).increases = limit <;>
      simp [complete] at stale ⊢

private theorem replay_false_candidate (limit : Nat) (r : Reference) (s : Stamp)
    (other : s.incarnation ≠ r.active) :
    replay false limit (some r) s = candidate limit r s := by
  unfold replay candidate
  cases hCfg : Wires.Replay.configure (some limit) with
  | some lim =>
    cases hRun : r.run <;>
      simp [topicPolicy, stateToWires, hRun, Reference.toWires, Stamp.toWires,
        Wires.Replay.dispatch, Wires.Replay.against, Wires.Replay.classify, other]
  | none =>
    simp [other]

/-- RR7. A live candidate at count k needs exactly the remaining record highs.
The domain here is a non-increasing declaration with no interleaved reference delivery. -/
theorem qualifying_suffix (r : Reference) (id last k limit : Nat) (cs : List Nat)
    (other : id ≠ r.active) (active : r.run = some ⟨id, last, k⟩)
    (order : (last :: cs).Pairwise (· < ·)) (more : cs ≠ [])
    (enough : k + cs.length = limit) :
    (observeRun false limit (some r) id cs).map (fun d => (d.refusal, d.change, d.lost)) =
      List.replicate (cs.length - 1) (some .stale, .same, 0) ++
        [(none, .resync, Wires.Replay.evicted r.window.toWires 64)] := by
  induction cs generalizing r last k with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨bigger, tail⟩ := List.pairwise_cons.mp order
    have higher := Nat.not_le_of_lt (bigger x (by simp))
    cases xs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at enough
      rw [observeRun, replay_false_candidate limit r ⟨id, x⟩ other]
      unfold candidate
      cases hCfg : Wires.Replay.configure (some limit) with
      | some lim =>
        have hVal := configure_some_val hCfg
        simp [observeRun, active, Run.toWires, Stamp.toWires, Wires.Replay.track, higher,
          hVal, enough, Wires.Replay.adopt, resultOfWires, eventToChange, Reference.toWires]
      | none =>
        simp [observeRun, active, extendRun, higher, enough]
    | cons y ys =>
      have notYet : k + 1 ≠ limit := by simp at enough; omega
      let next := { r with run := some ⟨id, x, k + 1⟩ }
      have step : replay false limit (some r) ⟨id, x⟩ =
          { next := some next, refusal := some .stale } := by
        rw [replay_false_candidate limit r ⟨id, x⟩ other]
        unfold candidate
        cases hCfg : Wires.Replay.configure (some limit) with
        | some lim =>
          have hVal := configure_some_val hCfg
          simp [active, Run.toWires, Run.ofWires, Stamp.toWires, Reference.toWires,
            Wires.Replay.track, higher, hVal, notYet, resultOfWires, stateOfWires,
            eventToChange, causeToFault, next]
        | none =>
          simp [active, extendRun, higher, notYet, next]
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
      List.replicate limit (some .stale, .same, 0) ++
        [(none, .resync, Wires.Replay.evicted r.window.toWires 64)] := by
  let next := { r with run := some ⟨id, first, 0⟩ }
  have step : replay false limit (some r) ⟨id, first⟩ =
      { next := some next, refusal := some .stale } := by
    rw [replay_false_candidate limit r ⟨id, first⟩ other]
    unfold candidate
    cases hCfg : Wires.Replay.configure (some limit) with
    | some lim =>
      cases hRun : r.run with
      | none =>
        simp [Wires.Replay.track, resultOfWires, stateOfWires, Reference.toWires,
          Run.ofWires, Stamp.toWires, eventToChange, causeToFault, next]
      | some run =>
        have hNe : id ≠ run.candidate := Ne.symm (fresh run hRun)
        simp [Wires.Replay.track, Run.toWires, Run.ofWires, Stamp.toWires, Reference.toWires,
          hNe, resultOfWires, stateOfWires, eventToChange, causeToFault, next]
    | none =>
      have start : extendRun r.run ⟨id, first⟩ = ⟨id, first, 0⟩ := by
        cases h : r.run with
        | none => rfl
        | some run => simp [extendRun, fresh run h]
      simp [start, Nat.ne_of_lt positive, next]
  have rest := qualifying_suffix next id first 0 limit cs other rfl order
    (by intro h; simp [h] at length; omega) (by omega)
  rw [observeRun, step, List.map_cons, rest, length]
  cases limit with
  | zero => contradiction
  | succ n => simp [List.replicate_succ, next]

private theorem stateOfWires_valid (prior : Option Reference) (st : Wires.Replay.State)
    (ok : ∀ old ∈ prior, validHoles old.window) :
    ∀ next ∈ stateOfWires prior st, validHoles next.window := by
  cases st with
  | init => simp [stateOfWires]
  | synced r =>
    simp only [stateOfWires, Option.mem_def, Option.some.injEq]
    intro next hEq
    subst hEq
    cases prior with
    | none => exact ofWires_validHoles r.window
    | some p =>
      dsimp only
      split
      · exact ok p rfl
      · exact ofWires_validHoles r.window
  | resyncing r run =>
    simp only [stateOfWires, Option.mem_def, Option.some.injEq]
    intro next hEq
    subst hEq
    cases prior with
    | none => exact ofWires_validHoles r.window
    | some p =>
      dsimp only
      split
      · exact ok p rfl
      · exact ofWires_validHoles r.window

/-- A fresh, restarted or resynchronized reference has no holes. Retained windows slide. -/
theorem replay_valid (inc : Bool) (limit : Nat) (r : Option Reference) (s : Stamp)
    (ok : ∀ old ∈ r, validHoles old.window) :
    ∀ next ∈ (replay inc limit r s).next, validHoles next.window := by
  unfold replay
  cases hCfg : Wires.Replay.configure (some limit) with
  | some lim =>
    dsimp only [resultOfWires]
    apply stateOfWires_valid
    split
    · exact ok
    · simp
  | none =>
    cases r with
    | none => simp [joinAt, start_ofWires, validHoles]
    | some old =>
      have prior := ok old rfl
      by_cases hAct : s.incarnation = old.active
      · simp only [hAct, ↓reduceIte, Option.mem_def, Option.some.injEq]
        intro next hEq; subst hEq
        exact judge_valid old.window s.counter prior
      · simp only [hAct, ↓reduceIte]
        by_cases hNew : (inc && decide (old.newest < s.incarnation)) = true
        · simp [hNew, joinAt, start_ofWires, validHoles]
        · simp only [hNew, Bool.false_eq_true, ↓reduceIte]
          by_cases hRet : (inc && decide (old.retired = some s.incarnation)) = true
          · simp [hRet, prior]
          · simp only [hRet, Bool.false_eq_true, ↓reduceIte, candidate, hCfg]
            by_cases hFin : (extendRun old.run s).increases = limit
            · simp [hFin, start_ofWires, validHoles]
            · simp [hFin, prior]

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

-- Concrete dedup guards checking Safety.Replay agrees with Layer 2 Wires.Replay.
#guard pending { ref := some { active := 1, newest := 1, window := ⟨4, 6, [5]⟩ } } == 1
#guard (judgeWindow ⟨4, 4, []⟩ 6).window.holes == [5]
#guard (judgeWindow ⟨5, 100, []⟩ 4).refusal == some .belowFloor
#guard (judgeWindow ⟨5, 100, []⟩ 5).refusal == some .outside

-- S07 / W08 worked sequence (`arrival-history.adoc` tbl-e2e-adoption-vs-cumulative):
-- Start at M - 2 = 2^32 - 3, add 5 (saturates, complete), add unknown (both flags retained),
-- add 2 (both flags still retained).
#guard
  let s0 : CumulativeFigure := { value := 2^32 - 3, saturated := false, incomplete := false }
  let s1 := s0.add (.exact 5)
  let s2 := s1.add .unknown
  let s3 := s2.add (.exact 2)
  s0.isExact &&
  s1 == { value := 2^32 - 1, saturated := true, incomplete := false } && !s1.isExact &&
  s2 == { value := 2^32 - 1, saturated := true, incomplete := true } && !s2.isExact &&
  s3 == { value := 2^32 - 1, saturated := true, incomplete := true } && !s3.isExact

-- Unsaturated `unknown` preserves known mass, and a subsequent exact contribution still adds to
-- the capped count while `incomplete` stays sticky (`isExact = false`).
#guard
  let s0 : CumulativeFigure := { value := 10, saturated := false, incomplete := false }
  let s1 := s0.add .unknown
  let s2 := s1.add (.exact 4)
  s1 == { value := 10, saturated := false, incomplete := true } && !s1.isExact &&
  s2 == { value := 14, saturated := false, incomplete := true } && !s2.isExact

-- Actual resync landing on M = 2^32 - 1: seeded at M - 1 = 2^32 - 2 with join (1, 0),
-- candidate run (2, 1), (2, 2), (2, 3) has missingPrefix = 3 - 2 = 1 and lands exactly on M.
#guard
  let stepHist (h : History) (s : Stamp) : History :=
    remember h s (replay false 2 h.ref s)
  let h0 : History := { neverArrived := { value := 2^32 - 2 } }
  let h1 := stepHist h0 ⟨1, 0⟩
  let h2 := stepHist h1 ⟨2, 1⟩
  let h3 := stepHist h2 ⟨2, 2⟩
  let h4 := stepHist h3 ⟨2, 3⟩
  h4.adoption == some ⟨⟨2, 3⟩, .exact 3, .exact 1⟩ &&
  h4.neverArrived == { value := 2^32 - 1, saturated := true, incomplete := false } &&
  !h4.neverArrived.isExact

-- The M - 1 seed accounts for one arrival before adoption at M. Undelivered saturates,
-- while missing and cumulative never-arrived both remain exact at M - 1.
#guard
  let stepHist (h : History) (s : Stamp) : History :=
    remember h s (replay false 1 h.ref s)
  let h1 := stepHist {} ⟨1, 0⟩
  let h2 := stepHist h1 ⟨2, 2^32 - 2⟩
  let h3 := stepHist h2 ⟨2, 2^32 - 1⟩
  h3.adoption == some ⟨⟨2, 2^32 - 1⟩, .saturated, .exact (2^32 - 2)⟩ &&
  h3.neverArrived == { value := 2^32 - 2, saturated := false, incomplete := false } &&
  h3.neverArrived.isExact

/-- The busy duplicate control and the missing sole observation differ by exactly one
counter. Even after a sticky unknown, a new exact contribution increases the known mass. -/
theorem fg26_prefix_controls :
    let h : History := {
      evidence := { seen := [⟨3, 2⟩, ⟨1, 2⟩, ⟨0, 1⟩] },
      neverArrived := { value := 7, incomplete := true } }
    let s : Stamp := ⟨2, 5⟩
    let d : Decision := { next := some (joinAt s), change := .resync }
    let dup := remember (contend h ⟨2, 1⟩) s d
    let loss := remember (contend h ⟨2, 2⟩) s d
    dup.adoption = some ⟨s, .exact 5, .exact 3⟩ ∧
    dup.neverArrived = { value := 10, incomplete := true } ∧
    loss.adoption = some ⟨s, .exact 5, .unknown⟩ ∧ loss.neverArrived = h.neverArrived := by
  decide

/-- One evidenced predecessor puts the missing figure one below the saturated counter. -/
theorem seeded_saturation :
    let s : Stamp := ⟨2, 2^32 - 1⟩
    let h : History := { evidence := { seen := [⟨2^32 - 2, 2⟩] } }
    let pub := remember h s { next := some (joinAt s), change := .resync }
    pub.adoption = some ⟨s, .saturated, .exact (2^32 - 2)⟩ ∧
    pub.neverArrived = { value := 2^32 - 2 } := by
  decide

private def recordAt (inc : Bool) (h : History) (x : Stamp) : History :=
  remember h x (replay inc 2 h.ref x)

-- FG25/26. Evicting only A stamps leaves the complete B prefix provable.
#guard
  let a := (List.range 64).foldl (fun h n => recordAt false h ⟨1, n⟩) {}
  let b := [0, 1, 2].foldl (fun h n => recordAt false h ⟨2, n⟩) a
  b.evidence.seen.length == 64 && b.evidence.uncertain.length == 3 &&
    b.adoption == some ⟨⟨2, 2⟩, .exact 2, .exact 0⟩ && b.neverArrived == {}

-- Marker capacity on either side of overflow, from contention or ordinary eviction.
private def coveredAdoption (h : History) (duplicate overflow : Bool) : Bool :=
  let first := recordAt false h ⟨2, 0⟩
  let copy := if duplicate then contend first ⟨2, 0⟩ else first
  let prior := recordAt false copy ⟨2, 1⟩
  let finish := fun (before : History) => recordAt false before ⟨2, 2⟩
  let sticky : CumulativeFigure := { value := 7, incomplete := true }
  prior.evidence.overflow == overflow && prior.neverArrived == {} &&
    (finish prior).adoption == some ⟨⟨2, 2⟩, .exact 2, .exact 0⟩ &&
    (finish prior).neverArrived == {} &&
    (finish { prior with neverArrived := sticky }).neverArrived == sticky &&
    missingPrefix prior ⟨2, 3⟩ == (if overflow then .unknown else .exact 1)

#guard [64, 65].all fun n =>
  let j := recordAt false {} ⟨1, 0⟩
  let busy := (List.range n).foldl (fun h i => contend h ⟨1, i + 1⟩) j
  coveredAdoption busy true (n == 65)

#guard [126, 127].all fun n =>
  let j := (List.range n).foldl (fun h i => recordAt false h ⟨1, i⟩) {}
  coveredAdoption j false (n == 127)

-- Pre-insertion proof at capacity. Inserting K:5 itself evicts K:1. The current
-- publication stays exact, a later adoption loses proof until K:1 is witnessed again.
#guard
  let a := recordAt false {} ⟨1, 0⟩
  let b := recordAt false (recordAt false a ⟨2, 1⟩) ⟨2, 3⟩
  let full := { b with evidence := { budget := 2, seen := [⟨3, 2⟩, ⟨1, 2⟩] } }
  let h := recordAt false full ⟨2, 5⟩
  let restored := { h with evidence := Wires.Replay.remember h.evidence ⟨1, 2⟩ }
  h.adoption == some ⟨⟨2, 5⟩, .exact 5, .exact 3⟩ && missingPrefix h ⟨2, 2⟩ == .unknown &&
    missingPrefix restored ⟨2, 2⟩ == .exact 1 && missingPrefix h ⟨2, 1⟩ == .exact 1

-- When localization capacity is exhausted, avoid an unsupported positive-prefix count.
#guard
  let h := contend { evidence := { budget := 0 } } ⟨7, 6⟩
  h.evidence.overflow && missingPrefix h ⟨8, 0⟩ == .exact 0 &&
    missingPrefix h ⟨7, 7⟩ == .unknown

-- A later immediate restart keeps the last publication without posting another contribution.
#guard
  let joined := recordAt true {} ⟨10, 0⟩
  let adopted := [0, 1, 2].foldl (fun h n => recordAt true h ⟨9, n⟩) joined
  let d := replay true 2 adopted.ref ⟨11, 0⟩
  let restarted := remember adopted ⟨11, 0⟩ d
  d.change == .restart && adopted.adoption == some ⟨⟨9, 2⟩, .exact 2, .exact 0⟩ &&
    restarted.adoption == adopted.adoption && restarted.resyncs == .exact 1 &&
    restarted.undelivered == .exact 2 && restarted.neverArrived == adopted.neverArrived

-- The distinct M + 2 control has two prior arrivals and reaches both ceilings.
#guard
  let h := [2^32 - 1, 2^32, 2^32 + 1].foldl (fun h n => recordAt false h ⟨2, n⟩)
    (recordAt false {} ⟨1, 0⟩)
  h.adoption == some ⟨⟨2, 2^32 + 1⟩, .saturated, .saturated⟩ &&
    h.neverArrived == { value := 2^32 - 1, saturated := true }

-- ============================================================================
-- SPW-3: Universal branch and induction theorems for continuous
-- ============================================================================

/-- The empty trace is unconditionally continuous from any replay state. -/
theorem continuous_nil (inc : Bool) (limit : Nat) (state : Option Reference) :
    continuous inc limit state [] := trivial

/-- Exact recursive unfolding of `continuous` on a non-empty trace. -/
theorem continuous_cons_iff (inc : Bool) (limit : Nat) (state : Option Reference)
    (x : Stamp) (xs : List Stamp) :
    continuous inc limit state (x :: xs) ↔
      (replay inc limit state x).change = .same ∧
      continuous inc limit (replay inc limit state x).next xs := Iff.rfl

/-- Any step whose change is not `.same` falsifies `continuous`. -/
theorem not_continuous_of_change_ne_same (inc : Bool) (limit : Nat) (state : Option Reference)
    (x : Stamp) (xs : List Stamp) (h : (replay inc limit state x).change ≠ .same) :
    ¬continuous inc limit state (x :: xs) := by
  intro hc
  exact h hc.1

/-- No non-empty trace starting from an unjoined state (`none`) is continuous (the first step
always joins with `.joined ≠ .same`). -/
theorem not_continuous_from_none (inc : Bool) (limit : Nat) (x : Stamp) (xs : List Stamp) :
    ¬continuous inc limit none (x :: xs) := by
  apply not_continuous_of_change_ne_same
  unfold replay
  cases Wires.Replay.configure (some limit) <;>
    simp [stateToWires, Wires.Replay.dispatch, resultOfWires, eventToChange]

/-- Continuity is closed under taking the suffix after a continuous step. -/
theorem continuous_tail (inc : Bool) (limit : Nat) (state : Option Reference)
    (x : Stamp) (xs : List Stamp) (h : continuous inc limit state (x :: xs)) :
    continuous inc limit (replay inc limit state x).next xs :=
  h.2

end UPProtocol.Safety
