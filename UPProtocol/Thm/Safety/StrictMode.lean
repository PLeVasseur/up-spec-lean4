import UPProtocol.Spec.Safety.StrictMode

/-! # Strict-mode policy algebra theorems -/
namespace UPProtocol.Safety

/-- Every selection on a locked build is `.locked` with mode `.locked`. -/
theorem locked_selection_unique (s : Selection true) : s = .locked ∧ s.mode = .locked := by
  cases s; exact ⟨rfl, rfl⟩

/-- Locked builds reject every weaker policy request. -/
theorem selectMode_locked_rejects_weaker (m : Mode) (hm : m ≠ .locked) :
    selectMode true (some m) = none := by
  cases m with | locked => exact absurd rfl hm | off | report | enforce => rfl

/-- Unlocked builds cannot forge `.locked` via deployment data. -/
theorem selectMode_unlocked_rejects_locked : selectMode false (some .locked) = none := rfl

/-- Accepting an explicit request preserves the requested mode. -/
theorem selectMode_some_mode (locked : Bool) (m : Mode) (s : Selection locked)
    (h : selectMode locked (some m) = some s) : s.mode = m := by
  cases locked <;> cases m <;> simp [selectMode] at h <;> subst h <;> rfl

/-- Every accepted selection produces a lock-compatible mode. -/
theorem selectMode_compatible (locked : Bool) (req : Option Mode) (s : Selection locked)
    (h : selectMode locked req = some s) : compatible locked s.mode = true := by
  cases locked <;> cases req with
  | none => simp [selectMode] at h; subst h; rfl
  | some m => cases m <;> simp [selectMode] at h <;> subst h <;> rfl

/-- Exact characterization of lock compatibility across all build flags and modes. -/
theorem compatible_iff_locked (locked : Bool) (m : Mode) :
    compatible locked m = true ↔ (locked = true ↔ m = .locked) := by
  cases locked <;> cases m <;> simp [compatible, selectMode]

end UPProtocol.Safety
