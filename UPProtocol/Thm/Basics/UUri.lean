import UPProtocol.Spec.Basics.UUri
import UPProtocol.Thm.Basics.Hex

/-!
# Addresses, filters and checked text

## Main definitions
`fromFields?` checks widths. `checkedMatch` distinguishes bad input from a miss.

## Main theorems
`parse_canonical`, `normalized` and `concrete_exact` connect the representations.

## up-spec References
basics/uri.adoc:429–431,614–622,711–715,995–1040, `dsn~uri-path-mapping~4`,
`dsn~uri-host-only~3`, `dsn~uri-pattern-matching~4`,
`req~uri-entity-type-id-registry-assignment~1`.
basics/name_number_registry.adoc:42–75, basics/namespace.adoc:64–66,
`dsn~namespace-name-hierarchical~1`, basics/versioning.adoc:49–66,182–200,
`dsn~versioning-major-incompatible~2`, `dsn~versioning-successor-identity~1`,
up-core-api/uprotocol/uoptions.proto:55–63,104–110,240–245.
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

/-- The option guidance rejects the wildcard service, method zero, the wildcard topic
and a reserved service, and accepts each partition's assignable edges. -/
theorem option_edges :
    described 65535 0 65535 = false ∧ described 65535 1 32768 = false ∧
    described 1 0 32768 = false ∧ described 1 1 65535 = false ∧
    described 4096 1 32768 = false ∧ described 0x7FFF 1 32768 = false ∧
    described 0 1 32768 ∧ described 0xFFF 0x7FFF 0xFFFE ∧ described 0x8000 1 32768 ∧
    described 0xFFFE 1 32768 ∧ hasCategory "MyService" = false := by decide

/-- Every described triple names a concrete service, a method and a topic. -/
theorem option_roles (u : UUri) (m t : Id16) (h : described u.typeId.val m.val t.val) :
    u.typeId ≠ anyId ∧ ({ u with resourceId := m }).method ∧
    ({ u with resourceId := t }).topic := by
  simp only [described, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, hm⟩ := h
  refine ⟨?_, by simp only [method]; omega, by simp only [topic]; omega⟩
  intro he
  rw [he] at hs
  revert hs; decide

/-- Both successor versions fit uint32 but neither names a concrete major. -/
theorem version_exhaustion :
    256 < 2^32 ∧ version? 255 = none ∧ version? 256 = none ∧
    fromFields? "" 1 1 255 1 = some ⟨"", 1, 1, anyVersion, 1⟩ ∧
    fromFields? "" 1 1 256 1 = none := by decide

/-- A breaking change at major `254` moves to a new identity; below it the major
increments to a released, addressable value. -/
theorem successor_identity (v : Nat) (h : releasedMajor v) :
    (breakingSuccessor v = .newIdentity ↔ v = 254) ∧
    ∀ n, breakingSuccessor v = .bump n → releasedMajor n ∧ (version? n).isSome := by
  simp only [releasedMajor, decide_eq_true_eq] at h
  constructor
  · unfold breakingSuccessor; split <;> simp <;> omega
  · intro n hn
    unfold breakingSuccessor at hn
    split at hn
    · simp at hn
      subst hn
      simp [releasedMajor, version?]
      omega
    · simp at hn

/-- `dsn~versioning-major-incompatible~2` and `dsn~versioning-successor-identity~1`: on the same
service artifact line, a backwards-incompatible change to a released major strictly increments the
major within `2..= 254` (never producing wildcard `255` and never wrapping back to `1`), and moves
to a distinct successor identity starting at major `1` exactly at `254` (`0xFE`). -/
theorem breaking_incompatible_v2 (v : Nat) (h : releasedMajor v) :
    breakingSuccessor v ≠ .bump 255 ∧
    breakingSuccessor v ≠ .bump 1 ∧
    (v < 254 → breakingSuccessor v = .bump (v + 1) ∧ releasedMajor (v + 1) ∧
      (version? (v + 1)).isSome) ∧
    (v = 254 → breakingSuccessor v = .newIdentity) := by
  simp only [releasedMajor, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold breakingSuccessor; split <;> simp <;> omega
  · unfold breakingSuccessor; split <;> simp <;> omega
  · intro hlt
    simp [breakingSuccessor, hlt, releasedMajor, version?]
    omega
  · intro heq
    subst heq
    simp [breakingSuccessor]

-- Concrete Stage 5 checks for `dsn~versioning-major-incompatible~2`
-- (basics/versioning.adoc:54–66,202–210).
#guard breakingSuccessor 1 = .bump 2
#guard breakingSuccessor 253 = .bump 254
#guard breakingSuccessor 254 = .newIdentity
#guard !releasedMajor 0 && releasedMajor 1 && releasedMajor 254 && !releasedMajor 255
#guard (version? 254).isSome && (version? 255).isNone

/-- A version below the sentinel round-trips into a non-wildcard field. -/
theorem version_available (n : Nat) (h : n < 255) :
    ∃ v, version? n = some v ∧ v.val = n ∧ v ≠ anyVersion := by
  refine ⟨⟨n, by omega⟩, by simp [version?, h], rfl, ?_⟩
  intro he
  have hn : n = 255 := congrArg Fin.val he
  omega

end UUri
end UPProtocol.Basics
