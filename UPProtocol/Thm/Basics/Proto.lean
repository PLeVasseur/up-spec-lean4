import UPProtocol.Spec.Basics.Proto

/-!
# Protobuf fields and explicit descriptor selection

## Main definitions
`uuid?`, `uri?`, `batch?` and `status?` decode the modeled fields.

## Main theorems
`little_inverse` and `uuid_round_trip` check wire order and default elision.

## up-spec References
basics/uuid.adoc:116–124, `req~uuid-proto-read~1`, `req~uuid-proto-write~1`.
basics/uri.adoc:85–184, `dsn~uri-schema-generation-adapter-explicit~1`,
`dsn~uri-schema-generation-no-default~1`, basics/error_model.adoc, `req~ustatus-data-model-impl~3`.
up-core-api/uprotocol/v1/uri.proto:25–57, uuid.proto:24–26, ustatus.proto:27–38.
-/

namespace UPProtocol.Basics.Proto

/-- Each fixed-width word round-trips in the presence of arbitrary following fields. -/
theorem little_inverse (k n : Nat) (tail : Bytes) (h : n < 256 ^ k) :
    takeWord k (little k n ++ tail) = some (n, tail) := by
  induction k generalizing n with
  | zero => simp [little, takeWord] at *; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have fits := (Nat.div_lt_iff_lt_mul (k := 256) (by decide)).mpr h
    simp [little, takeWord, ih _ fits, UInt8.toNat_ofNat', Nat.mod_add_div]

/-- The serialized size of the word body equals its width. -/
theorem little_length (k n : Nat) : (little k n).length = k := by
  induction k generalizing n <;> simp [little, *]

/-- A first tag-1 word is read into the most significant half. -/
theorem read_first (k : Nat) (id : UUID) (w : Fin (2^64)) (tail : Bytes) :
    readWords (k + 1) id (9 :: (little 8 w.val ++ tail)) =
      readWords k { id with msb := w } tail := by
  have hi : w.val < 256 ^ 8 := w.isLt
  rw [readWords, little_inverse _ _ _ hi]
  simp

/-- The final tag-2 word is read into the least significant half. -/
theorem read_last (k : Nat) (id : UUID) (w : Fin (2^64)) :
    readWords (k + 1) id (17 :: little 8 w.val) = some { id with lsb := w } := by
  have hi : w.val < 256 ^ 8 := w.isLt
  have inv := little_inverse _ _ [] hi
  rw [List.append_nil] at inv
  rw [readWords, inv]
  simp [readWords]

/-- Zero words may be omitted independently without changing a standalone UUID. -/
theorem uuid_round_trip (id : UUID) : uuid? (uuid id) = some id := by
  cases id with
  | mk a b =>
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [uuid?, uuid, word, ha, hb, Fin.val_eq_zero_iff, little_length, read_first,
        read_last]
    all_goals first | rfl | simpa [readWords] using read_first 8 ⟨0, 0⟩ a []

/-- The same bytes have two distinct meanings, so decoding success cannot select a schema. -/
theorem descriptor_ambiguity :
    uri? .current [16, 1, 24, 1, 32, 1] = some ⟨"", 1, 1, 1, 0⟩ ∧
    uri? .packedAdapter [16, 1, 24, 1, 32, 1] = some ⟨"", 1, 0, 1, 1⟩ := by decide

/-- The error payload actually decodes as Unavailable with no additional fields. -/
theorem unavailable_bytes :
    status? [8, 14] = some { code := .unavailable } ∧ status { code := .unavailable } =
      [8, 14] := by decide

/-- For a fitting unsigned integer, base-128 decoding leaves exactly the following fields. -/
theorem varint_inverse (fuel n : Nat) (tail : Bytes) (pos : 0 < fuel) (fits : n < 128 ^ fuel) :
    readVar fuel (varint fuel n ++ tail) = some (n, tail) := by
  induction fuel generalizing n with
  | zero => omega
  | succ k ih =>
    rw [varint]
    split
    · rename_i small
      have lo : (UInt8.ofNat n).toNat = n := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp [readVar, lo, small]
    · rename_i large
      have more : 0 < k := by
        cases k
        · simp at fits; omega
        · omega
      have hi : (UInt8.ofNat (128 + n % 128)).toNat = 128 + n % 128 := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [Nat.pow_succ] at fits
      have rest := (Nat.div_lt_iff_lt_mul (k := 128) (by decide)).mpr fits
      simp only [List.cons_append, readVar, hi, ih _ more rest, Option.map_some]
      split
      · omega
      · simp [Nat.mod_add_div]

/-- An explicit zero and the omitted scalar have the same current-descriptor meaning. -/
theorem uri_default_elision :
    uri? .current [10, 0, 16, 0, 24, 0, 32, 0, 40, 0] = uri? .current [] ∧
    uri ⟨"", 0, 0, 0, 0⟩ = [] := by decide

/-- Diagnostic only. Ordinary last-value merging can conceal an earlier width violation. -/
private def merged (bs : Bytes) : Option UUri :=
  (fields? none bs.length {} bs).bind (convert? .current)

/-- A06-S01. All four overwritten values survive merge-first reading but fail strict reading. -/
theorem repeated_widths :
    let xtype : Bytes := [16, 128, 128, 4, 16, 1, 24, 1]
    let instanceId : Bytes := [24, 128, 128, 4, 24, 1]
    let version : Bytes := [32, 128, 2, 32, 1, 24, 1]
    let resource : Bytes := [40, 128, 128, 4, 40, 1, 24, 1]
    merged xtype = some ⟨"", 1, 1, 0, 0⟩ ∧ merged instanceId = some ⟨"", 0, 1, 0, 0⟩ ∧
    merged version = some ⟨"", 0, 1, 1, 0⟩ ∧ merged resource = some ⟨"", 0, 1, 0, 1⟩ ∧
    merged [16, 1, 16, 128, 128, 4, 24, 1] = none ∧
    [xtype, instanceId, version, resource].all (fun bs => (uri? .current bs).isNone) := by
  decide

/-- At any scanner position a bad numeric occurrence fails independently of its suffix. -/
theorem width_at_cursor (d : Descriptor) (fuel : Nat) (f : Fields) (tag : UInt8) (xs rest : Bytes)
    (n : Nat) (numeric : tag ≠ 10) (read : readVar 5 xs = some (n, rest))
    (wide : limit d tag.toNat ≤ n) :
    fields? (some d) (fuel + 1) f (tag :: xs) = none := by
  simp [fields?, numeric, read, Nat.not_lt.mpr wide, guard, failure, Alternative.failure]

/-- A06-S02. The ancestor reading separates omitted scalars from explicit zero. -/
theorem ancestor_presence :
    uri? .packedAdapter [16, 129, 128, 4] = none ∧
    uri? .packedAdapter [16, 129, 128, 4, 24, 0, 32, 0] = some ⟨"", 1, 1, 0, 0⟩ ∧
    uri? .packedAdapter [24, 1, 32, 1] = none ∧
    uri? .current [] = uri? .current [24, 0, 32, 0] := by decide

/-- Successful conversion witnesses actual packed ID, major and resource occurrences. -/
theorem packed_present (bs : Bytes) (u : UUri) (h : uri? .packedAdapter bs = some u) :
    ∃ f, fields? (some .packedAdapter) bs.length {} bs = some f ∧
      f.entity.isSome ∧ f.third.isSome ∧ f.fourth.isSome := by
  obtain ⟨f, parsed, mapped⟩ := Option.bind_eq_some_iff.mp h
  simp [convert?, Option.bind_eq_some_iff] at mapped
  exact ⟨f, parsed, by grind⟩

end UPProtocol.Basics.Proto
