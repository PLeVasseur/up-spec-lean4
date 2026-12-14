import UPProtocol.Spec.Basics.Proto

/-!
# Protobuf fields and explicit descriptor selection

## Main definitions
`uuid?`, `uri?`, `batch?` and `status?` decode the modeled fields.

## Main theorems
`little_inverse` and `uuid_round_trip` check wire order and default elision.

## up-spec References
basics/uuid.adoc:116–124, `req~uuid-proto-read~1`, `req~uuid-proto-write~1`.
basics/uri.adoc:86–185, `dsn~uri-schema-generation-adapter-explicit~1`,
`dsn~uri-schema-generation-no-default~2`, basics/error_model.adoc, `req~ustatus-data-model-impl~4`.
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

/-- One identical byte list, with an explicitly present empty authority, decodes to two
distinct UUris under the two descriptors, so decoding success cannot select a schema
(`dsn~uri-schema-generation-no-default~2`). -/
theorem descriptor_ambiguity :
    let bs : Bytes := [10, 0, 16, 1, 24, 1, 32, 1]
    uri? .current bs = some ⟨"", 1, 1, 1, 0⟩ ∧ uri? .packedAdapter bs = some ⟨"", 1, 0, 1, 1⟩ ∧
      uri? .current bs ≠ uri? .packedAdapter bs := by decide

/-- Without the authority tag the six-byte form decodes under the current descriptor but
fails the ancestor adapter instead of defaulting the authority. -/
theorem descriptor_absent_authority :
    uri? .current [16, 1, 24, 1, 32, 1] = some ⟨"", 1, 1, 1, 0⟩ ∧
      uri? .packedAdapter [16, 1, 24, 1, 32, 1] = none := by decide

/-- The error payload actually decodes as Unavailable with no additional fields. -/
theorem unavailable_bytes :
    status? [8, 14] = some { code := ofUCode .unavailable } ∧
      status { code := ofUCode .unavailable } = [8, 14] := by decide

/-- `req~ustatus-data-model-impl~4`. Unrecognized signed codes, including negative ones, are
retained as raw numbers, never as `Ok` or `Unknown`; an omitted code is `Ok`. -/
theorem unrecognized_retained :
    status? [8, 17] = some { code := 17 } ∧
    status? [8, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1] = some { code := -1 } ∧
    status { code := -1 } = [8, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1] ∧
    (UStatus.mk 17 none []).ucode? = none ∧ (UStatus.mk (-1) none []).ucode? = none ∧
    status? [] = some { code := 0 } := by decide +kernel

/-- A detail without a complete field key fails decoding instead of being accepted as
an opaque Any; a well-formed envelope with an unknown type URL is retained opaquely. -/
theorem any_envelope_checked :
    status? [8, 14, 26, 1, 128] = none ∧
    status? [8, 14, 26, 3, 10, 1, 97] = some { code := 14, details := [[10, 1, 97]] } ∧
    status? [8, 14, 26, 5, 18, 3, 1, 2, 3] =
      some { code := 14, details := [[18, 3, 1, 2, 3]] } := by decide +kernel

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

/-- Deliberate negative control: a merge-first reading would keep all four overwritten values,
which the per-occurrence width rules (uri.adoc:108–129) refuse. -/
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

/-- An envelope whose first key names a field number outside `1..= 2^29 - 1` is
rejected, whatever follows it. -/
theorem any_key_bound (bs rest : Bytes) (key : Nat) (h : readVar 5 bs = some (key, rest))
    (bad : keyValid key = false) : anyValid bs = false := by
  cases bs with
  | nil => simp [readVar] at h
  | cons x xs => simp [anyValid, anyEnvelope, h, bad]

/-- An accepted unsigned 64-bit varint is below `2^64`. -/
theorem readU64_bound (bs rest : Bytes) (n : Nat) (h : readU64 bs = some (n, rest)) :
    n < 2^64 := by
  simp [readU64, Option.filter_eq_some_iff] at h
  exact h.2

/-- An accepted length-delimited body has a non-negative `int32` length. -/
theorem readBlock_bound (bs body rest : Bytes) (h : readBlock bs = some (body, rest)) :
    body.length < 2^31 := by
  unfold readBlock at h
  cases hv : readVar 5 bs with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨n, xs⟩ := p
    by_cases hn : n < 2^31 ∧ n ≤ xs.length
    · simp [hv, hn] at h
      rw [← h.1, List.length_take]
      omega
    · simp [hv, hn] at h

/-- At any scanner position a bad numeric occurrence fails independently of its suffix. -/
theorem width_at_cursor (d : Descriptor) (fuel : Nat) (f : Fields) (tag : UInt8) (xs rest : Bytes)
    (n : Nat) (numeric : tag ≠ 10) (read : readVar 5 xs = some (n, rest))
    (wide : limit d tag.toNat ≤ n) :
    fields? (some d) (fuel + 1) f (tag :: xs) = none := by
  simp [fields?, numeric, read, Nat.not_lt.mpr wide, guard, failure, Alternative.failure]

/-- `dsn~uri-schema-generation-no-default~2`. The ancestor reading separates omitted fields from
explicitly encoded empty or zero ones, including the authority tag. -/
theorem ancestor_presence :
    uri? .packedAdapter [16, 129, 128, 4] = none ∧
    uri? .packedAdapter [10, 0, 16, 129, 128, 4, 24, 0, 32, 0] = some ⟨"", 1, 1, 0, 0⟩ ∧
    uri? .packedAdapter [16, 129, 128, 4, 24, 0, 32, 0] = none ∧
    uri? .packedAdapter [24, 1, 32, 1] = none ∧
    uri? .current [] = uri? .current [24, 0, 32, 0] := by decide

/-- The sealed accept and reject vectors: `0A 00 10 81 80 04 18 01 20 00` is local/1/1/1/0;
without `0A 00` or without `20 00` the conversion fails. -/
theorem ancestor_vectors :
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00] =
      some ⟨"", 1, 1, 1, 0⟩ ∧
    uri? .packedAdapter [0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00] = none ∧
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01] = none := by decide

/-- Successful conversion witnesses actual authority, packed ID, major and resource occurrences. -/
theorem packed_present (bs : Bytes) (u : UUri) (h : uri? .packedAdapter bs = some u) :
    ∃ f, fields? (some .packedAdapter) bs.length {} bs = some f ∧
      f.host.isSome ∧ f.entity.isSome ∧ f.third.isSome ∧ f.fourth.isSome := by
  obtain ⟨f, parsed, mapped⟩ := Option.bind_eq_some_iff.mp h
  simp [convert?, Option.bind_eq_some_iff] at mapped
  exact ⟨f, parsed, by grind⟩

end UPProtocol.Basics.Proto
