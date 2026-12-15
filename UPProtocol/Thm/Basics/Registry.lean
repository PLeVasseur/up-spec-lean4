import UPProtocol.Spec.Basics.Registry

/-!
# Registry and platform checks

## Main theorems
`unique_feature` excludes name collisions, `vendor_core_prohibited` and
`core_exact_lowercase_prefix` enforce the Stage 5 `core` category boundary, `class_iff`
characterizes the registry partition, and `resolved_levels` states the installation rule
independently of message validation.

## up-spec References
basics/namespace.adoc:89–120, `def~namespace-category-match~1`,
`dsn~namespace-no-reserved-category~2`,
basics/name_number_registry.adoc:114–136, `req~up-l3-core-uentity-name-prefix~2`,
`req~up-l3-vendor-uentity-name-core-prohibited~2`,
basics/payload_encoding_registry.adoc:110–165,
basics/permissions.adoc:74–93,180–201.
-/

namespace UPProtocol.Basics.Registry

/-- Case-equivalent complete names never designate a different registered feature. -/
theorem unique_feature (rows : List (String × Nat)) (issuer : UUri.Assignment) (name old : String)
    (feature other : Nat) (ok : nameAvailable rows issuer name feature) (mem : (old, other) ∈ rows)
    (same : folded old = folded name) : other = feature := by
  have consistent := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem
  exact of_decide_eq_true consistent same

/-- `req~up-l3-vendor-uentity-name-core-prohibited~2` and `dsn~namespace-no-reserved-category~2`:
no non-core issuer may assign a uEntity name whose ASCII-folded `CATEGORY` segment is `"core"`. -/
theorem vendor_core_prohibited (issuer : UUri.Assignment) (name : String)
    (nonCore : issuer ≠ .core)
    (isCore : (folded name).takeWhile (· != '.') = "core".toList) :
    nameValid issuer name = false := by
  cases issuer with
  | core => exact absurd rfl nonCore
  | covesa | vendor =>
    simp [nameValid, isCore]

/-- `req~up-l3-core-uentity-name-prefix~2`: every valid Eclipse core uEntity name
has the exact lowercase `core` `CATEGORY` segment
(rejecting mixed-case variants such as `Core.`). -/
theorem core_exact_lowercase_prefix (name : String) (ok : nameValid .core name = true) :
    name.toList.takeWhile (· != '.') = "core".toList := by
  simp only [nameValid, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok.2

-- Concrete Stage 5 checks for `req~up-l3-core-uentity-name-prefix~2` and
-- `req~up-l3-vendor-uentity-name-core-prohibited~2` (basics/name_number_registry.adoc:132–136).
#guard nameValid .core "core.udiscovery"
#guard !nameValid .core "Core.udiscovery"
#guard !nameValid .core "corex.udiscovery"
#guard !nameValid .vendor "core.climate"
#guard !nameValid .vendor "Core.climate"
#guard !nameValid .vendor "CoRe.climate"
#guard nameValid .vendor "corex.climate"
#guard !nameValid .covesa "Core.vss"
#guard !nameValid .vendor "acme..climate"
#guard !nameValid .vendor "acme.climate."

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
