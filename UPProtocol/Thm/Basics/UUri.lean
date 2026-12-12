import UPProtocol.Spec.Basics.UUri
import UPProtocol.Thm.Basics.Hex

/-!
# Addresses, filters and checked text

## Main definitions
`fromFields?` checks widths. `checkedMatch` distinguishes bad input from a miss.

## Main theorems
`parse_canonical`, `normalized` and `concrete_exact` connect the representations.

## up-spec References
basics/uri.adoc:85–122,188–213,266–283,393–527,692–756, `dsn~uri-path-mapping~4`,
`dsn~uri-host-only~3`, `dsn~uri-pattern-matching~4`, `req~uri-entity-type-id-registry-assignment~1`.
basics/name_number_registry.adoc:42–57, basics/namespace.adoc:47,
basics/versioning.adoc:34–40,85–91, up-core-api/uprotocol/uoptions.proto:55–64,90–92,222–224.
-/

namespace UPProtocol.Basics

namespace UUri

/-- No out-of-width integer can be hidden by a successful decode. -/
theorem widths (a : String) (t i v r : Nat) :
    (fromFields? a t i v r).isSome = true ↔ t < 65536 ∧ i < 65536 ∧ v < 256 ∧ r < 65536 := by
  unfold fromFields?
  split <;> simp_all

/-- Every resource belongs to one of the three disjoint roles or is the wildcard. -/
theorem resource_partition (u : UUri) :
    (u.reply ∨ u.method ∨ u.topic ∨ u.resourceId = anyId) ∧
    ¬(u.reply ∧ u.method) ∧ ¬(u.method ∧ u.topic) ∧ ¬(u.reply ∧ u.topic) ∧
    (u.resourceId = anyId ↔ ¬(u.reply ∨ u.method ∨ u.topic)) := by
  simp only [reply, method, topic, anyId, Fin.ext_iff]
  omega

/-- The executable decision is sound and complete for the five field tests. -/
theorem raw_accepts_iff (p c : UUri) : p.rawAccepts c = true ↔ p.rawMatches c := by
  simp [rawAccepts]

/-- Every pattern matches itself, including patterns with wildcards. -/
theorem reflexive (u : UUri) : u.rawAccepts u = true := by
  simp [raw_accepts_iff, rawMatches]

/-- The all-wildcard pattern includes even a local candidate. -/
theorem universal (c : UUri) : all.rawAccepts c = true := by
  simp [raw_accepts_iff, rawMatches, all]

/-- A concrete filter rawAccepts exactly the identical candidate. -/
theorem concrete_exact (p c : UUri) (hp : p.concrete) : p.rawAccepts c = true ↔ p = c := by
  rcases hp with ⟨ha, ht, hi, hv, hr⟩
  cases p
  cases c
  simp_all [raw_accepts_iff, rawMatches]

/-- A candidate cannot override a fixed resource by offering a wildcard. -/
theorem resource_mismatch (p c : UUri) (hp : p.resourceId ≠ anyId)
    (hne : p.resourceId ≠ c.resourceId) : p.rawAccepts c = false := by
  simp [rawAccepts, rawMatches, hp, hne]

/-- Invalid candidates fail even with an unrestricted filter. -/
theorem checked_invalid (p c : UUri) (h : c.wellFormed = false) : p.checkedMatch c = none := by
  simp [checkedMatch, h]

/-- The syntax gate accepts exactly nonempty, fitting hexadecimal fields. -/
theorem segment_grammar (s : List Char) (w : Nat) :
    (Hex.read? w s).isSome = true ↔ 0 < s.length ∧ s.length ≤ w ∧
      ∀ c ∈ s, c.isHexDigit = true := by
  simp [Hex.read?, apply_ite Option.isSome]

/-- Compression must replace at least one group and cannot put an IPv4 tail on the left. -/
theorem compression (s l r : String) (h : s.splitOn "::" = [l, r]) :
    ipv6 s = true ↔ ∃ i j, groups l false = some i ∧ groups r true = some j ∧ i + j < 8 := by
  simp [ipv6, h, Option.any_eq_true]

/-- A dotted suffix following only h16 groups counts as two and must pass the octet check. -/
theorem embedded_ipv4 (s t : String) (xs : List String) (ne : s.isEmpty = false)
    (h : s.splitOn ":" = xs ++ [t]) (ht : h16 t = false) :
    groups s true = some (xs.length + 2) ↔ xs.all h16 ∧ ipv4Tail t := by
  simp [groups, ne, h, ht, guard, failure, Alternative.failure]
  grind

/-- Canonical URI integers parse back at either field width. -/
theorem short_read (n cap : Nat) (hc : cap = 2 ∨ cap = 4) (fit : n < 16 ^ cap) :
    Hex.read? cap (Hex.short n) = some n := by
  have small : n < 65536 := by rcases hc with rfl | rfl <;> omega
  obtain ⟨pos, fits, _⟩ := Hex.short_minimal n small
  apply Hex.read_digits _ _ _ _ pos _ fits
  unfold Hex.width
  rcases hc with rfl | rfl <;> repeat' first | omega | split

/-- Canonical components cannot be mistaken for more than one field. -/
theorem parts_split (u : UUri) (h : u.wellFormed) :
    (List.intercalate ['/'] u.parts).splitOn '/' = u.parts := by
  have host : '/' ∉ u.authorityName.toList := by simp [wellFormed] at h; grind
  have clean (n : Nat) : '/' ∉ Hex.short n := (Hex.digits_shape _ _ _).2.2.1
  apply List.splitOn_intercalate
  · intro l hl
    unfold parts at hl
    split at hl <;> simp at hl <;> grind
  · simp [parts]

/-- Decoding a rendered address recovers each field, including an absent authority. -/
theorem fields_parts (u : UUri) : fields? u.parts = some u := by
  have r16 (n : Id16) := short_read n.val 4 (.inr rfl) n.isLt
  have r8 (n : Fin 256) := short_read n.val 2 (.inl rfl) n.isLt
  cases u with
  | mk a t i v r =>
    by_cases h : a = ""
    · subst a
      simp [parts, fields?, path?, r16, r8, fromFields?, t.isLt, i.isLt, v.isLt, r.isLt]
    · have ne : a.toList ≠ [] := by simpa using h
      simp [parts, h, fields?, ne, path?, r16, r8, fromFields?, t.isLt, i.isLt, v.isLt,
        r.isLt]

/-- Every successful rendering parses to the original data model. -/
theorem parse_canonical (u : UUri) (s : String) (h : u.canonical? = some s) :
    parse? s = some u := by
  unfold canonical? at h
  split at h
  · rename_i valid
    cases h
    simp [parse?, parts_split u valid, fields_parts, valid]
  · contradiction

/-- Accepted text always produces a checked address. -/
theorem parse_valid (s : String) (u : UUri) (h : parse? s = some u) : u.wellFormed := by
  simp [parse?, Option.filter_eq_some_iff] at h
  exact h.2

/-- Normalization exists for every accepted spelling and preserves its meaning. -/
theorem normalized (s : String) (u : UUri) (h : parse? s = some u) :
    ∃ t, u.canonical? = some t ∧ parse? t = some u := by
  have ht : u.canonical? = some _ := ite_eq_left (parse_valid s u h)
  exact ⟨_, ht, parse_canonical _ _ ht⟩

/-- Future allocations and the wildcard have no current service-author category. -/
theorem reserved_unassigned (n : Id16) :
    eligible n = none ↔ (0x1000 ≤ n.val ∧ n.val < 0x8000) ∨ n.val = 0xFFFF := by
  unfold eligible
  repeat' split
  all_goals simp <;> omega

/-- Only the vendor-specific interval is eligible for a vendor assignment. -/
theorem vendor_range (n : Id16) :
    eligible n = some .vendor ↔ 0x8000 ≤ n.val ∧ n.val ≤ 0xFFFE := by
  unfold eligible
  repeat' split
  all_goals simp <;> omega

/-- A06-S03. The documented endpoints can be unusable even with a documented service name. -/
theorem option_edges :
    described 65535 0 65535 ∧ ¬ (UUri.mk "" 65535 1 0 0).method ∧
    ¬ all.topic ∧ ¬ all.concrete ∧ hasCategory "MyService" = false := by
  unfold described
  decide

/-- Excluding reserved endpoints from the option ranges restores both resource roles. -/
theorem option_roles (u : UUri) (m t : Id16) (h : described u.typeId.val m.val t.val)
    (ns : u.typeId ≠ anyId) (nm : m ≠ 0) (nt : t ≠ anyId) :
    u.typeId.val < 65535 ∧ ({ u with resourceId := m }).method ∧
    ({ u with resourceId := t }).topic := by
  have a : u.typeId.val ≠ 65535 := fun he => ns (Fin.ext he)
  have b : m.val ≠ 0 := fun he => nm (Fin.ext he)
  have c : t.val ≠ 65535 := fun he => nt (Fin.ext he)
  simp only [described, method, topic] at *
  omega

/-- A06-S04. Both successor versions fit uint32 but neither names a concrete major. -/
theorem version_exhaustion :
    256 < 2^32 ∧ version? 255 = none ∧ version? 256 = none ∧
    fromFields? "" 1 1 255 1 = some ⟨"", 1, 1, anyVersion, 1⟩ ∧
    fromFields? "" 1 1 256 1 = none := by decide

/-- A version below the sentinel round-trips into a non-wildcard field. -/
theorem version_available (n : Nat) (h : n < 255) :
    ∃ v, version? n = some v ∧ v.val = n ∧ v ≠ anyVersion := by
  refine ⟨⟨n, by omega⟩, by simp [version?, h], rfl, ?_⟩
  intro he
  have hn : n = 255 := congrArg Fin.val he
  omega

end UUri
end UPProtocol.Basics
