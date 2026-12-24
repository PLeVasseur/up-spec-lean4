import UPProtocol.Spec.Platform.Entropy
import UPProtocol.Thm.Safety.UUID

/-! # Setup authority and runtime progression -/
namespace UPProtocol.Platform

/-- Each use needs the full provider width. -/
theorem short_draw (u : EntropyUse) (id gen : Nat) (ok : Bool) (bs : List UInt8)
    (h : bs.length < (u.bits + 7) / 8) :
    draw? u id gen (fromBytes u id gen ok bs) = none := by
  simp [fromBytes, draw?, Nat.ne_of_lt h]

/-- Raw high bits cannot silently disappear. -/
theorem oversized_draw (u : EntropyUse) (id gen n : Nat) (h : 2 ^ u.bits ≤ n) :
    draw? u id gen ⟨id, gen, u, some n⟩ = none := by simp [draw?, Nat.not_lt.mpr h]

/-- Stale log revisions refuse issuance even with good entropy. -/
theorem stale_basic (log : Basics.History) (rev ms id gen : Nat) (r : Draw)
    (h : rev ≠ log.length) : issueBasic log rev (some ms) id gen r = none := by
  cases e : draw? .basicsV7 id gen r <;> simp [issueBasic, e, Basics.issue?, h]

/-- Entropy cannot reset an existing sequence. -/
theorem no_reseed (g : Safety.SafetyIdIssuer) (route id gen : Nat) (wall : Option Nat)
    (r : Draw) : seedOnce (some g) route id gen wall r = none := by rfl

/-- No time fallback at setup. -/
theorem seed_requires_wall (route id gen : Nat) (r : Draw) :
    seedOnce none route id gen none r = none := by rfl

/-- A missing runtime read uses precisely the carried time. -/
theorem missing_runtime (g : Safety.SafetyIdIssuer) (h : g.exhausted = false) :
    (issueRuntime g none).1.lastGoodTime = g.lastGoodTime := by
  simp only [issueRuntime, Safety.generateId, h, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- Complete sample widths are integral byte counts before masking. -/
theorem draw_width (u : EntropyUse) :
    (u.bits + 7) / 8 = match u with
      | .basicsV7 => 8
      | .safetySeed => 10
      | .wireStart => 4 := by cases u <;> rfl

end UPProtocol.Platform
