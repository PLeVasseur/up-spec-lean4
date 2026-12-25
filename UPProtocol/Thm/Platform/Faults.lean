import UPProtocol.Spec.Platform.Faults

/-! # Prefix safety and separately conditional service -/
namespace UPProtocol.Platform

/-- Only an unexposed pre-commit failure returns live reservation custody. -/
theorem return_before_commit (k : Attempt) (r n : Nat) (j : Judgment) :
    (judge k r n j).returnedReservation = true ↔ j = .handoffFailed := by
  cases j <;> simp [judge]

/-- Uncertainty consumes the token without fabricating delivery knowledge. -/
theorem lost_ack (k : Attempt) (r n : Nat) :
    judge k r n .lostAck = ⟨k, .lostAck, .uncertain, [], false, r, k.ordinal + 1, 1, n⟩ :=
  rfl

/-- All terminal judgments preserve device debt and spend the sender sequence. -/
theorem spend_once (k : Attempt) (r n : Nat) (j : Judgment) :
    (judge k r n j).spent = k.ordinal + 1 ∧ (judge k r n j).physicalDebt = n ∧
    (judge k r n j).wakeDebt = 1 := by cases j <;> exact ⟨rfl, rfl, rfl⟩

/-- Caller drop does not change any accounting. -/
theorem forget_preserves (s : Owner) : ownerStep s .forget = s := by cases s <;> rfl

/-- A pre-judgment abort preserves replay. -/
theorem sweep_before (k : Attempt) (r n : Nat) :
    ownerStep (.pending k r n) .sweep =
      .settled ⟨k, .handoffFailed, .notExposed, [], true, r, k.ordinal + 1, 1, n⟩ := rfl

/-- A later abort cannot roll back a counter accepted before a decode failure. -/
theorem sweep_after (k : Attempt) (r n : Nat) :
    ownerRun (.pending k r n) [.decide .decodeRejected, .sweep] =
      .settled ⟨k, .decodeRejected, .committed, [], false, r + 1, k.ordinal + 1, 1, n⟩ := rfl

/-- Cancellation at a suspension, tracking the receipt even after individual returns. -/
def suspensionSafe : Owner → Prop
  | .idle _ => True
  | .pending k r n => ownerStep (.pending k r n) .sweep = .settled (judge k r n .handoffFailed)
  | .settled v => v.spent = v.attempt.ordinal + 1 ∧
      (v.returnedReservation = true → v.exposure = .notExposed) ∧ v.wakeDebt ≤ 1

/-- Publication establishes safety for every terminal status. -/
theorem judged_safe (k : Attempt) (r n : Nat) (j : Judgment) :
    suspensionSafe (.settled (judge k r n j)) := by cases j <;> simp [suspensionSafe, judge]

/-- All suspension points conserve the invariant, including reentrant cancellation. -/
theorem step_safe (s : Owner) (e : Cut) (h : suspensionSafe s) :
    suspensionSafe (ownerStep s e) := by
  cases s with
  | idle => cases e <;> simp [ownerStep, suspensionSafe]
  | pending =>
    cases e <;> first | exact judged_safe _ _ _ _ | exact h
  | settled v =>
    cases e <;> try exact h
    · exact ⟨h.1, h.2.1, Nat.le_trans (Nat.sub_le _ _) h.2.2⟩

/-- Prefix induction requires no scheduling or eventual-return hypothesis. -/
theorem prefix_safe (s : Owner) (xs : List Cut) (h : suspensionSafe s) :
    suspensionSafe (ownerRun s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons e xs ih => exact ih _ (step_safe s e h)

/-- Any cut with unreturned physical debt remains fenced. -/
theorem crash_fenced (f : RevokeFence) (v : Receipt) (saved : Option Durable) (next : Nat)
    (h : 0 < v.physicalDebt) : recover? f v saved next = none := by
  cases saved <;> simp [recover?, RevokeFence.quiescent, Nat.ne_of_gt h, guard]

/-- One observed turn either rotates by a positive quota or records a fault. -/
inductive Turn where
  /-- The owner, timer, ready, wake and return paths have each run. -/
  | rotate
  /-- The supervisor has recorded a failure. -/
  | fault

/-- Distance counts continuously ready entries up to and including this one. -/
def served (quota : Nat) : Nat → List Turn → Prop
  | d, [] => d = 0
  | _, .fault :: _ => True
  | d, .rotate :: xs => served quota (d - quota) xs

/-- Conditional progress. Obtaining the turns requires fair rotation, returning polls,
progressing time and backend service. The result promises service or fault, never release. -/
theorem rotation_progress (q d : Nat) (xs : List Turn)
    (bound : d ≤ xs.length * q) : served q d xs := by
  induction xs generalizing d with
  | nil => simp [served]; simpa using bound
  | cons x xs ih =>
    cases x with
    | fault => trivial
    | rotate =>
      rw [List.length_cons, Nat.succ_mul] at bound
      exact ih _ (Nat.sub_le_iff_le_add.mpr bound)

/-- A binding may stutter only if the complete observation remains unchanged. -/
structure Realizes {W S E V : Type} (init : W → Prop) (start : S → Prop)
    (step : W → E → W → Prop) (allowed : S → E → S → Prop)
    (related : W → S → Prop) (view : W → V) : Prop where
  /-- Initial state correspondence. -/
  initial : ∀ w, init w → ∃ s, start s ∧ related w s
  /-- Each step advances the abstract state or stutters without changing observations. -/
  advance : ∀ w s e v, related w s → step w e v →
    (∃ t, allowed s e t ∧ related v t) ∨ (view w = view v ∧ related v s)

/-- Finite prefixes include the empty trace. -/
inductive Prefix {W E : Type} (step : W → E → W → Prop) : W → List E → W → Prop where
  /-- Empty prefix. -/
  | nil (w : W) : Prefix step w [] w
  /-- Extend the trace by one legal step. -/
  | cons {w v u : W} {e : E} {xs : List E} (first : step w e v)
      (rest : Prefix step v xs u) : Prefix step w (e :: xs) u

/-- Every finite execution has a legal abstract prefix after removing justified stutters. -/
theorem simulate_prefix {W S E V : Type} {init : W → Prop} {start : S → Prop}
    {step : W → E → W → Prop} {allowed : S → E → S → Prop}
    {related : W → S → Prop} {view : W → V}
    (sim : Realizes init start step allowed related view)
    {w u : W} {xs : List E} (run : Prefix step w xs u) (s : S) (h : related w s) :
    ∃ (ys : List E) (t : S), ys.Sublist xs ∧ Prefix allowed s ys t ∧ related u t := by
  induction run generalizing s with
  | nil => exact ⟨[], s, .slnil, .nil _, h⟩
  | @cons w v u e xs edge _ ih =>
    rcases sim.advance _ _ _ _ h edge with ⟨t, legal, rel⟩ | ⟨_, rel⟩
    · obtain ⟨ys, z, sub, steps, endRel⟩ := ih _ rel
      exact ⟨e :: ys, z, sub.cons_cons _, .cons legal steps, endRel⟩
    · obtain ⟨ys, z, sub, steps, endRel⟩ := ih _ rel
      exact ⟨ys, z, sub.cons _, steps, endRel⟩

/-- A stable rotating scan covers N entries in the ceiling of N divided by its quota. -/
theorem scan_coverage (n d q : Nat) (xs : List Turn) (positive : 0 < q)
    (ready : d ≤ n) (turns : (n + q - 1) / q ≤ xs.length) : served q d xs := by
  apply rotation_progress
  have upper := Nat.lt_div_mul_add (a := n + q - 1) positive
  have bound := Nat.mul_le_mul_right q turns
  omega

/-- Initial correspondence and step simulation lift to a whole concrete execution. -/
theorem simulate_initial {W S E V : Type} {init : W → Prop} {start : S → Prop}
    {step : W → E → W → Prop} {allowed : S → E → S → Prop}
    {related : W → S → Prop} {view : W → V}
    (sim : Realizes init start step allowed related view)
    {w u : W} {xs : List E} (h : init w) (run : Prefix step w xs u) :
    ∃ s ys t, start s ∧ List.Sublist ys xs ∧ Prefix allowed s ys t ∧ related u t := by
  obtain ⟨s, hs, rel⟩ := sim.initial w h
  exact ⟨s, by
    obtain ⟨ys, t, sub, legal, hu⟩ := simulate_prefix sim run s rel
    exact ⟨ys, t, hs, sub, legal, hu⟩⟩

/-- After settlement, arbitrary additional cuts preserve the judgment and spent values. -/
theorem settled_final (v : Receipt) (xs : List Cut) :
    ∃ w, ownerRun (.settled v) xs = .settled w ∧ w.status = v.status ∧
      w.spent = v.spent ∧ w.replay = v.replay ∧ w.physicalDebt ≤ v.physicalDebt := by
  induction xs generalizing v with
  | nil => exact ⟨v, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  | cons a xs ih =>
    cases a <;> try exact ih v
    · exact ih { v with wakeDebt := v.wakeDebt - 1 }
    · obtain ⟨w, run, status, spent, replay, debt⟩ :=
        ih { v with physicalDebt := v.physicalDebt - 1 }
      exact ⟨w, run, status, spent, replay, Nat.le_trans debt (Nat.sub_le _ _)⟩

/-- A successful restart fences this installation and discharges both actual debts. -/
theorem restart_settled (serial : Nat) (owner : Owner) (f : RevokeFence)
    (saved : Option Durable) (next : Nat) (out : Durable)
    (ok : restart? serial owner f saved next = some out) :
    f.generation = serial ∧ f.quiescent ∧ ∃ v, owner = .settled v ∧
      v.attempt.generation = serial ∧ v.physicalDebt = 0 ∧ v.wakeDebt = 0 := by
  cases owner with
  | idle | pending => contradiction
  | settled v =>
    simp only [restart?] at ok
    split at ok
    · next gen =>
      cases saved with
      | none => contradiction
      | some d =>
        simp [recover?, guard] at ok
        split at ok
        · next valid =>
          obtain ⟨quiet, epoch, _, _, phys, wake, _⟩ := valid
          exact ⟨gen, quiet, v, rfl, epoch.symm.trans gen, phys, wake⟩
        · contradiction
    · contradiction

end UPProtocol.Platform
