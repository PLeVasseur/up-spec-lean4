import UPProtocol.Spec.Safety.Startup
import UPProtocol.Thm.Safety.StrictMode

/-! # Inductive preservation theorems for `ModeLock` -/
namespace UPProtocol.Safety

/-- Every single step preserves `locked` and is monotonic in `nextToken` and `phase.rank`. -/
theorem step_mono {α : Type} (allow : Mode → α → Bool) (s : ModeLock α) (a : Action α) :
    let s' := (ModeLock.step allow s a).1
    s'.locked = s.locked ∧ s.nextToken ≤ s'.nextToken ∧ s.phase.rank ≤ s'.phase.rank := by
  unfold ModeLock.step; split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [Phase.rank]

/-- Inductive single-step preservation of `ModeLock.Invariant`. -/
theorem step_preserves_invariant {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (a : Action α) (hinv : s.Invariant allow) : (ModeLock.step allow s a).1.Invariant allow := by
  unfold ModeLock.step; split
  case h_1 _ _ token req cfg hp =>
    split
    · exact hinv
    · cases hs : selectMode s.locked req with
      | none => simp [ModeLock.Invariant, hp]
      | some sel =>
        dsimp only; split
        · next ha => exact ⟨selectMode_compatible s.locked req sel hs, ha, Nat.succ_pos _⟩
        · simp [ModeLock.Invariant, hp]
  case h_6 _ _ m cfg hp => simpa [ModeLock.Invariant, hp] using hinv
  all_goals exact hinv

/-- Once running, a single step either keeps `.running m cfg` or stops with `(m, cfg)`. -/
theorem step_running_immutable {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (a : Action α) (m : Mode) (cfg : α) (hp : s.phase = .running m cfg) :
    (ModeLock.step allow s a).1.phase = .running m cfg ∨
      (ModeLock.step allow s a).1.phase = .stopped m cfg := by
  cases a <;> simp [ModeLock.step, hp]
/-- Once stopped, every action is refused with `.alreadyStopped` and leaves state unchanged. -/
theorem step_stopped_absorbing {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (a : Action α) (m : Mode) (cfg : α) (hp : s.phase = .stopped m cfg) :
    ModeLock.step allow s a = (s, some .alreadyStopped) := by cases a <;> simp [ModeLock.step, hp]
/-- Presenting `s.nextToken` in `.init` always consumes it by incrementing `nextToken`. -/
theorem step_enter_consumes_token {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (req : Option Mode) (cfg : α) (hp : s.phase = .init) :
    (ModeLock.step allow s (.enter s.nextToken req cfg)).1.nextToken = s.nextToken + 1 := by
  simp only [ModeLock.step, hp, ne_eq, not_true_eq_false, ↓reduceIte]
  cases selectMode s.locked req with
  | none => rfl | some sel => by_cases ha : allow sel.mode cfg = true <;> simp [ha]
/-- Any trace preserves `locked` and advances `nextToken` and `phase.rank` monotonically. -/
theorem run_mono {α : Type} (allow : Mode → α → Bool) (s : ModeLock α) (xs : List (Action α)) :
    let s' := ModeLock.run allow s xs
    s'.locked = s.locked ∧ s.nextToken ≤ s'.nextToken ∧ s.phase.rank ≤ s'.phase.rank := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | cons a rest ih =>
    have ⟨hl1, ht1, hr1⟩ := step_mono allow s a
    have ⟨hl2, ht2, hr2⟩ := ih (ModeLock.step allow s a).1
    exact ⟨hl2.trans hl1, Nat.le_trans ht1 ht2, Nat.le_trans hr1 hr2⟩
/-- Multi-step inductive preservation of `ModeLock.Invariant`. -/
theorem run_preserves_invariant {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (xs : List (Action α)) (hinv : s.Invariant allow) :
    (ModeLock.run allow s xs).Invariant allow := by
  induction xs generalizing s with
  | nil => exact hinv
  | cons a rest ih =>
    exact ih (ModeLock.step allow s a).1 (step_preserves_invariant allow s a hinv)
/-- Once stopped, any arbitrary trace leaves the state unchanged. -/
theorem run_stopped_absorbing {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (xs : List (Action α)) (m : Mode) (cfg : α) (hp : s.phase = .stopped m cfg) :
    ModeLock.run allow s xs = s := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hs := congrArg Prod.fst (step_stopped_absorbing allow s a m cfg hp)
    simpa [ModeLock.run, List.foldl_cons, hs] using ih

/-- Once running, no arbitrary trace can revert to `.init` or alter `(m, cfg)`. -/
theorem run_running_immutable {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (xs : List (Action α)) (m : Mode) (cfg : α) (hp : s.phase = .running m cfg) :
    (ModeLock.run allow s xs).phase = .running m cfg ∨
      (ModeLock.run allow s xs).phase = .stopped m cfg := by
  induction xs generalizing s with
  | nil => exact Or.inl hp
  | cons a rest ih =>
    rcases step_running_immutable allow s a m cfg hp with hrun | hstop
    · exact ih (ModeLock.step allow s a).1 hrun
    · have h := run_stopped_absorbing allow (ModeLock.step allow s a).1 rest m cfg hstop
      exact Or.inr ((congrArg ModeLock.phase h).trans hstop)

/-- Operational trace execution (`ModeLock.run`) and inductive `Reachable` coincide. -/
theorem reachable_iff_run {α : Type} (allow : Mode → α → Bool) (s₁ s₂ : ModeLock α) :
    Reachable allow s₁ s₂ ↔ ∃ xs, ModeLock.run allow s₁ xs = s₂ := by
  constructor
  · intro hr
    induction hr with
    | refl _ => exact ⟨[], rfl⟩
    | step a hst _ ih => obtain ⟨xs, rfl⟩ := ih; exact ⟨a :: xs, by simp [ModeLock.run, hst]⟩
  · rintro ⟨xs, rfl⟩
    induction xs generalizing s₁ with
    | nil => exact Reachable.refl s₁
    | cons a rest ih => exact Reachable.step a rfl (ih (ModeLock.step allow s₁ a).1)

/-- Every state reachable from `ModeLock.initial` preserves `locked` and `Invariant`. -/
theorem reachable_from_initial {α : Type} (allow : Mode → α → Bool) (locked : Bool)
    (s : ModeLock α) (hr : Reachable allow (ModeLock.initial α locked) s) :
    s.locked = locked ∧ s.Invariant allow := by
  obtain ⟨xs, rfl⟩ := (reachable_iff_run allow _ _).mp hr
  exact ⟨(run_mono allow _ xs).1,
    run_preserves_invariant allow _ xs (by simp [ModeLock.initial, ModeLock.Invariant])⟩
/-- In a locked build, every reachable running or stopped state runs strictly in `.locked`. -/
theorem reachable_locked_enforced {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (m : Mode) (cfg : α) (hr : Reachable allow (ModeLock.initial α true) s)
    (hp : s.phase = .running m cfg ∨ s.phase = .stopped m cfg) :
    m = .locked ∧ allow .locked cfg = true := by
  obtain ⟨hl, hinv⟩ := reachable_from_initial allow true s hr
  have hc : compatible s.locked m = true ∧ allow m cfg = true := by
    rcases hp with h | h <;> simp [ModeLock.Invariant, h] at hinv <;> exact ⟨hinv.1, hinv.2.1⟩
  have hm : m = .locked := ((compatible_iff_locked s.locked m).mp hc.1).mp hl
  exact ⟨hm, hm ▸ hc.2⟩
/-- Consuming a handle token in `.init` permanently invalidates it across all future traces. -/
theorem consumed_token_never_admitted {α : Type} (allow : Mode → α → Bool) (s : ModeLock α)
    (req req' : Option Mode) (cfg cfg' : α) (xs : List (Action α)) (hp : s.phase = .init) :
    let s₂ := ModeLock.run allow (ModeLock.step allow s (.enter s.nextToken req cfg)).1 xs
    (ModeLock.step allow s₂ (.enter s.nextToken req' cfg')).1 = s₂ ∧
      (ModeLock.step allow s₂ (.enter s.nextToken req' cfg')).2.isSome = true := by
  intro s₂
  have h1 := step_enter_consumes_token allow s req cfg hp
  have h2 : s.nextToken + 1 ≤ s₂.nextToken := h1 ▸ (run_mono allow _ xs).2.1
  have hne : s.nextToken ≠ s₂.nextToken := by omega
  cases hp2 : s₂.phase <;> simp [ModeLock.step, hp2, hne]

end UPProtocol.Safety
