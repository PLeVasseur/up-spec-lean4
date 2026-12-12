import UPProtocol.Spec.Basics.Registry

/-!
# Registry and platform checks

## Main theorems
`unique_feature` excludes name collisions, `class_iff` characterizes the registry partition,
and `resolved_levels` states the installation rule independently of message validation.

## up-spec References
basics/namespace.adoc:31–63, basics/payload_encoding_registry.adoc:110–165,
basics/permissions.adoc:74–93,180–201.
-/

namespace UPProtocol.Basics.Registry

/-- Case-equivalent complete names never designate a different registered feature. -/
theorem unique_feature (rows : List (String × Nat)) (issuer : UUri.Assignment) (name old : String)
    (feature other : Nat) (ok : nameAvailable rows issuer name feature) (mem : (old, other) ∈ rows)
    (same : folded old = folded name) : other = feature := by
  have consistent := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem
  exact of_decide_eq_true consistent same

/-- The functional classifier realizes exactly the four stated numeric domains. -/
theorem class_iff (n : Id16) (c : EncodingClass) :
    encodingClass n = c ↔
      match c with
      | .contract => n.val = 0
      | .registry => 1 ≤ n.val ∧ n.val ≤ 0xDFFF
      | .reserved => (0xE000 ≤ n.val ∧ n.val ≤ 0xEFFF) ∨ n.val = 0xFFFF
      | .privateUse => 0xF000 ≤ n.val ∧ n.val ≤ 0xFFFE := by
  cases c <;> simp only [encodingClass]
  all_goals repeat' split
  all_goals simp <;> omega

/-- The comparison checks every resolved claim of a client subject to installation policy. -/
theorem resolved_levels (level : Nat) (claims : List (Option Nat)) :
    installLevel false level claims ↔ ∀ target, some target ∈ claims → level ≤ target := by
  simp [installLevel, Option.all_eq_true]
  grind

end UPProtocol.Basics.Registry
