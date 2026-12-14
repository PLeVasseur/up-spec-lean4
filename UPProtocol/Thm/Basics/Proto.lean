import UPProtocol.Spec.Basics.Proto

/-!
# Protobuf wire proofs, round-trips and submessage width checks

## Main definitions
`uuid?`, `uri?`, `mergeUUri?`, `batch?`, `status?`, `uattributes?` and `umessage?` decode the
supported protobuf wire language.

## Main theorems
`little_inverse`, `uuid_round_trip`, `uri_round_trip`, `status_round_trip`,
`unknown_fields_and_groups_skipped`, `mergeUUri_rejects_bad_fragment`,
`umessage_fragment_width_rejected` and `ancestor_stage5_vectors`.

## up-spec References
basics/uuid.adoc:133–148, `req~uuid-proto-read~1`, `req~uuid-proto-write~1`.
basics/uri.adoc:104–162,273–330, `req~uri-data-model-proto-read-width-type-id~2`,
`dsn~uri-schema-generation-adapter-explicit~1`, `dsn~uri-schema-generation-no-default~3`.
basics/error_model.adoc:37–93, `req~ustatus-data-model-impl~4`,
`req~ustatus-data-model-proto-read~2`, `req~ustatus-data-model-proto-write~2`.
basics/uattributes.adoc:59–85, `req~uattributes-data-model-proto-read~2`,
`req~uattributes-data-model-proto-read-width~2`.
basics/umessage.adoc:57–98, `req~umessage-data-model-proto-read~1`,
`req~umessage-data-model-proto-write~1`.
up-core-api/uprotocol/v1/uri.proto:25–58, uuid.proto:24–27, ustatus.proto:27–41,
uattributes.proto:29–73, umessage.proto:27–35.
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
  rw [readWords]
  simp [readVar, keyValid, maxField, little_inverse _ _ _ hi, guard]

/-- The final tag-2 word is read into the least significant half. -/
theorem read_last (k : Nat) (id : UUID) (w : Fin (2^64)) :
    readWords (k + 1) id (17 :: little 8 w.val) = some { id with lsb := w } := by
  have hi : w.val < 256 ^ 8 := w.isLt
  have inv := little_inverse _ _ [] hi
  rw [List.append_nil] at inv
  rw [readWords]
  simp [readVar, keyValid, maxField, inv, guard, readWords]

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
(`dsn~uri-schema-generation-no-default~3`). -/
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

/-- A non-zero fuel base-128 encoding always emits at least one byte. -/
theorem varint_pos_length (fuel n : Nat) (pos : 0 < fuel) : 0 < (varint fuel n).length := by
  cases fuel with
  | zero => omega
  | succ k =>
    rw [varint]
    split <;> simp

/-- Length-delimited `readBlock` inverts `varint 5 body.length ++ body` for any `int32` length. -/
theorem readBlock_inverse (body tail : Bytes) (h : body.length < 2^31) :
    readBlock (varint 5 body.length ++ body ++ tail) = some (body, tail) := by
  have fits : body.length < 128 ^ 5 := by omega
  have hv := varint_inverse 5 body.length (body ++ tail) (by decide) fits
  rw [List.append_assoc]
  simp [readBlock, hv, h]

/-- Loop characterization of `ByteArray.toList`. -/
private theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) (hi : i ≤ b.size) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  induction hn : b.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop.eq_def]
    have hge : ¬ (i < b.size) := by omega
    simp only [hge, ↓reduceIte]
    have hlen : b.data.toList.length ≤ i := by
      have : b.size = b.data.toList.length := by cases b; simp [ByteArray.size]
      omega
    rw [List.drop_eq_nil_of_le hlen, List.append_nil]
  | succ k ih =>
    rw [ByteArray.toList.loop.eq_def]
    have hlt : i < b.size := by omega
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) (b.get! i :: r) (by omega) (by omega)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hlen : i < b.data.toList.length := by cases b; simpa [ByteArray.size] using hlt
    have hget : b.get! i = b.data.toList[i]'hlen := by
      cases b with | mk a =>
      have ha : i < a.size := by simpa [ByteArray.size] using hlt
      simp [ByteArray.get!, ha]
    rw [hget, ← List.drop_eq_getElem_cons hlen]

/-- `ByteArray.toList` equals the underlying array's list. -/
private theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList
  simpa using byteArray_toList_loop b 0 [] (Nat.zero_le _)

/-- UTF-8 decoding inverts `String.toUTF8` for every Lean `String`. -/
theorem string_round_trip (s : String) : string? s.toUTF8.toList = some s := by
  have h : (⟨s.toUTF8.toList.toArray⟩ : ByteArray) = s.toByteArray := by
    rw [byteArray_toList_eq]
    cases hb : s.toByteArray
    simp [String.toUTF8, hb]
  unfold string?
  rw [h]
  simp [String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

/-- An explicit zero and the omitted scalar have the same current-descriptor meaning. -/
theorem uri_default_elision :
    uri? .current [10, 0, 16, 0, 24, 0, 32, 0, 40, 0] = uri? .current [] ∧
    uri ⟨"", 0, 0, 0, 0⟩ = [] := by decide

/-- Diagnostic only. Ordinary last-value merging can conceal an earlier width violation. -/
private def merged (bs : Bytes) : Option UUri :=
  (fields? none bs.length {} bs).bind (convert? .current)

/-- Deliberate negative control: a merge-first reading would keep all four overwritten values,
which the per-occurrence width rules (basics/uri.adoc:121–162) refuse. -/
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

/-- At any scanner position a bad numeric occurrence of a known field fails independently of its
suffix. -/
theorem width_at_cursor (d : Descriptor) (fuel : Nat) (f : Fields) (tag : UInt8) (xs rest : Bytes)
    (n : Nat) (small : tag.toNat < 128) (known : knownUriNumeric (some d) (tag.toNat / 8) = true)
    (wt0 : tag.toNat % 8 = 0) (read : readVar 5 xs = some (n, rest))
    (wide : limit d tag.toNat ≤ n) :
    fields? (some d) (fuel + 1) f (tag :: xs) = none := by
  have hk : readVar 5 (tag :: xs) = some (tag.toNat, xs) := by simp [readVar, small]
  have hf1 : tag.toNat / 8 ≠ 1 := by
    cases d <;> simp [knownUriNumeric] at known <;> omega
  have hkv : keyValid tag.toNat = true := by
    have hge1 : 1 ≤ tag.toNat / 8 := by
      cases d <;> simp [knownUriNumeric] at known <;> omega
    exact decide_eq_true (by simp only [maxField]; omega)
  rw [fields?]
  simp [hk, hkv, hf1, known, wt0, read, Nat.not_lt.mpr wide, guard, failure, Alternative.failure]

/-- Any failing fragment inside a `UUri` submessage merge causes `mergeUUri?` to fail, regardless
of valid earlier or later fragments. -/
theorem mergeUUri_rejects_bad_fragment (d : Descriptor) (pre suf : List Bytes) (bad : Bytes)
    (hbad : ∀ f, fields? (some d) bad.length f bad = none) :
    mergeUUri? d (pre ++ bad :: suf) = none := by
  have hfold : ∀ (fs : List Bytes) (acc : Fields),
      fs.foldlM (fun f bs => fields? (some d) bs.length f bs) acc = none →
      (fs ++ suf).foldlM (fun f bs => fields? (some d) bs.length f bs) acc = none := by
    intro fs acc h
    rw [List.foldlM_append, h]
    rfl
  unfold mergeUUri?
  have hpre : (pre ++ [bad]).foldlM (fun f bs => fields? (some d) bs.length f bs) {} = none := by
    rw [List.foldlM_append]
    cases h : pre.foldlM (fun f bs => fields? (some d) bs.length f bs) {} with
    | none => rfl
    | some f => simp [hbad f]
  have hall : (pre ++ bad :: suf) = (pre ++ [bad]) ++ suf := by simp [List.append_assoc]
  rw [hall, hfold (pre ++ [bad]) {} hpre]
  rfl

/-- Fuel-stepping helper for current-descriptor `fields?` on a scalar tag. -/
private theorem fields_current_scalar (k : Nat) (f : Fields) (tag : UInt8) (n : Nat) (tail : Bytes)
    (htag : tag = 16 ∨ tag = 24 ∨ tag = 32 ∨ tag = 40) (hn : n < limit .current tag.toNat) :
    fields? (some .current) (k + 1) f (scalar tag n ++ tail) =
      if n = 0 then fields? (some .current) (k + 1) f tail
      else fields? (some .current) k
        (match tag.toNat / 8 with
         | 2 => { f with entity := some n }
         | 3 => { f with third := some n }
         | 4 => { f with fourth := some n }
         | 5 => { f with fifth := some n }
         | _ => f) tail := by
  by_cases h0 : n = 0
  · simp [scalar, h0]
  · simp only [scalar, h0, ↓reduceIte, List.cons_append]
    rcases htag with rfl | rfl | rfl | rfl <;>
    · simp only [limit, show (16 : UInt8).toNat = 16 by decide,
        show (24 : UInt8).toNat = 24 by decide, show (32 : UInt8).toNat = 32 by decide,
        show (40 : UInt8).toNat = 40 by decide] at hn
      have hv := varint_inverse 5 n tail (by decide) (by omega)
      have h32 : n < 2^32 := by omega
      rw [fields?]
      simp [readVar, keyValid, maxField, knownUriNumeric, limit, hv, h32, hn, guard]

/-- End-to-end round-trip for every supported `UUri` under the current descriptor whose UTF-8
authority length fits in a non-negative `int32`. -/
theorem uri_round_trip (u : UUri) (h : u.authorityName.toUTF8.size < 2^31) :
    uri? .current (uri u) = some u := by
  cases u with
  | mk auth tid iid maj rid =>
    dsimp only at h
    have hlen : auth.toUTF8.toList.length < 2^31 := by
      rw [byteArray_toList_eq]
      have hsz : auth.toUTF8.data.toList.length = auth.toUTF8.size := by
        cases auth.toUTF8; simp [ByteArray.size]
      omega
    have hconv : ∀ hostOpt, hostOpt.getD "" = auth →
        convert? .current
          (let f0 : Fields := { host := hostOpt }
           let f1 := if tid.val = 0 then f0 else { f0 with entity := some tid.val }
           let f2 := if iid.val = 0 then f1 else { f1 with third := some iid.val }
           let f3 := if maj.val = 0 then f2 else { f2 with fourth := some maj.val }
           if rid.val = 0 then f3 else { f3 with fifth := some rid.val }) =
          some ⟨auth, tid, iid, maj, rid⟩ := by
      intro hostOpt hhost
      dsimp only
      have hconv_f :
          ∀ (a : Option String) (b c d e : Option Nat),
          a.getD "" = auth → b.getD 0 = tid.val → c.getD 0 = iid.val →
          d.getD 0 = maj.val → e.getD 0 = rid.val →
          convert? .current ⟨a, b, c, d, e⟩ = some ⟨auth, tid, iid, maj, rid⟩ := by
        intro a b c d e ha hb hc hd he
        simp [convert?, UUri.fromFields?, ha, hb, hc, hd, he, tid.isLt, iid.isLt, maj.isLt,
          rid.isLt]
      split <;> split <;> split <;> split <;>
        apply hconv_f <;> simp_all
    have hscalar_len : ∀ tag n, (scalar tag n).length ≥ if n = 0 then 0 else 2 := by
      intro tag n
      by_cases h0 : n = 0
      · simp [scalar, h0]
      · have hp := varint_pos_length 5 n (by decide)
        simp [scalar, h0]; omega
    have step_s : ∀ (tag : UInt8) (n : Nat) (tail : Bytes) (k : Nat) (acc : Fields),
        (tag = 16 ∨ tag = 24 ∨ tag = 32 ∨ tag = 40) → n < limit .current tag.toNat →
        (scalar tag n ++ tail).length ≤ k →
        ∃ k', tail.length ≤ k' ∧
          fields? (some .current) k acc (scalar tag n ++ tail) =
            fields? (some .current) k'
              (if n = 0 then acc
               else match tag.toNat / 8 with
                | 2 => { acc with entity := some n }
                | 3 => { acc with third := some n }
                | 4 => { acc with fourth := some n }
                | 5 => { acc with fifth := some n }
                | _ => acc) tail := by
      intro tag n tail k acc htag hlim hlenk
      by_cases h0 : n = 0
      · refine ⟨k, by simpa [scalar, h0] using hlenk, by simp [scalar, h0]⟩
      · have hsl := hscalar_len tag n
        simp only [h0, ↓reduceIte] at hsl
        simp only [List.length_append] at hlenk
        cases k with
        | zero => omega
        | succ k' =>
          refine ⟨k', by omega, ?_⟩
          rw [fields_current_scalar k' acc tag n tail htag hlim]
          simp [h0]
    let restBytes :=
      scalar 16 tid.val ++ (scalar 24 iid.val ++ (scalar 32 maj.val ++ scalar 40 rid.val))
    have hrest_fuel : ∀ fuel f,
        restBytes.length ≤ fuel →
        fields? (some .current) fuel f restBytes =
          some (let f1 := if tid.val = 0 then f else { f with entity := some tid.val }
                let f2 := if iid.val = 0 then f1 else { f1 with third := some iid.val }
                let f3 := if maj.val = 0 then f2 else { f2 with fourth := some maj.val }
                if rid.val = 0 then f3 else { f3 with fifth := some rid.val }) := by
      intro fuel f hle
      dsimp only [restBytes] at hle ⊢
      obtain ⟨k1, hk1, e1⟩ := step_s 16 tid.val _ fuel f (by decide)
        (by simp [limit]) hle
      rw [e1]
      obtain ⟨k2, hk2, e2⟩ := step_s 24 iid.val _ k1 _ (by decide)
        (by simp [limit]) hk1
      rw [e2]
      obtain ⟨k3, hk3, e3⟩ := step_s 32 maj.val _ k2 _ (by decide)
        (by simp [limit]) hk2
      rw [e3]
      obtain ⟨k4, _, e4⟩ := step_s 40 rid.val [] k3 _ (by decide)
        (by simp [limit]) (by simpa using hk3)
      rw [List.append_nil] at e4
      rw [e4]
      simp [fields?]
    unfold uri? uri
    by_cases ha : auth = ""
    · simp only [ha, ↓reduceIte, List.nil_append, List.append_assoc]
      rw [hrest_fuel _ {} (Nat.le_refl _), Option.bind_some]
      simpa [ha] using hconv none (by simp [ha])
    · simp only [ha, ↓reduceIte, block, List.append_assoc, List.cons_append]
      have hrb := readBlock_inverse auth.toUTF8.toList restBytes hlen
      rw [List.append_assoc] at hrb
      have hstep : ∀ k f tail,
          readBlock (varint 5 auth.toUTF8.toList.length ++ (auth.toUTF8.toList ++ tail)) =
            some (auth.toUTF8.toList, tail) →
          fields? (some .current) (k + 1) f
            (10 :: (varint 5 auth.toUTF8.toList.length ++ (auth.toUTF8.toList ++ tail))) =
            fields? (some .current) k { f with host := some auth } tail := by
        intro k f tail hb
        have hstr := string_round_trip auth
        simp only [String.toUTF8] at hb hstr
        rw [fields?]
        simp [readVar, keyValid, maxField, guard, hb, hstr]
      simp only [List.length_cons]
      rw [hstep _ {} _ hrb]
      have hle : restBytes.length ≤
          (varint 5 auth.toUTF8.toList.length ++ (auth.toUTF8.toList ++ restBytes)).length := by
        simp [List.length_append]; omega
      rw [hrest_fuel _ { host := some auth } hle, Option.bind_some]
      exact hconv (some auth) rfl

/-- Encoding then decoding a signed 32-bit integer recovers the exact value and remaining tail. -/
theorem int32_round_trip (v : Int32) (tail : Bytes) :
    readU64 (int32Bytes v ++ tail) =
      some (if 0 ≤ v.toInt then v.toInt.toNat else (2^64 + v.toInt).toNat, tail) ∧
    int32? (if 0 ≤ v.toInt then v.toInt.toNat else (2^64 + v.toInt).toNat) = some v := by
  have hlo : -2^31 ≤ v.toInt := Int32.le_toInt v
  have hhi : v.toInt < 2^31 := Int32.toInt_lt v
  have hn64 : (if 0 ≤ v.toInt then v.toInt.toNat else (2^64 + v.toInt).toNat) < 2^64 := by
    split <;> omega
  have hv := varint_inverse 10
    (if 0 ≤ v.toInt then v.toInt.toNat else (2^64 + v.toInt).toNat) tail (by decide) (by omega)
  refine ⟨?_, ?_⟩
  · unfold readU64 int32Bytes
    rw [hv]
    simp only [Option.filter, decide_eq_true hn64, ↓reduceIte]
  · split
    · rename_i hpos
      have hlt : v.toInt.toNat < 2^31 := by omega
      simp only [int32?, hlt, ↓reduceIte]
      congr 1
      apply Int32.toInt_inj.mp
      change (OfNat.ofNat v.toInt.toNat : Int32).toInt = v.toInt
      rw [Int32.toInt_ofNat]
      have hcast : (v.toInt.toNat : Int) = v.toInt := Int.toNat_of_nonneg hpos
      rw [hcast, Int.bmod_eq_of_le (by simp [Int32.size]; omega) (by simp [Int32.size]; omega)]
    · rename_i hneg
      have hge : 2^64 - 2^31 ≤ (2^64 + v.toInt).toNat := by omega
      have hlt64 : (2^64 + v.toInt).toNat < 2^64 := by omega
      have hnlt : ¬ ((2^64 + v.toInt).toNat < 2^31) := by omega
      simp only [int32?, hnlt, ↓reduceIte, hge, hlt64, and_self]
      congr 1
      apply Int32.toInt_inj.mp
      rw [Int32.toInt_ofInt]
      have hcast : ((2^64 + v.toInt).toNat : Int) - 2^64 = v.toInt := by omega
      rw [hcast, Int.bmod_eq_of_le (by simp [Int32.size]; omega) (by simp [Int32.size]; omega)]

/-- Decoding a flat-mapped list of valid `Any` detail blocks appends them in exact order. -/
private theorem readStatus_details (ds : List Bytes) (acc : UStatus) (fuel : Nat)
    (hfuel : (ds.flatMap (block 26)).length ≤ fuel)
    (hdet : ∀ d ∈ ds, anyValid d = true ∧ d.length < 2^31) :
    readStatus fuel acc (ds.flatMap (block 26)) =
      some { acc with details := acc.details ++ ds } := by
  induction ds generalizing acc fuel with
  | nil => simp [readStatus]
  | cons d rest ih =>
    have ⟨hvalid, hlen⟩ := hdet d (by simp)
    have hrest : ∀ x ∈ rest, anyValid x = true ∧ x.length < 2^31 := fun x hx =>
      hdet x (by simp [hx])
    simp only [List.flatMap_cons, block, List.cons_append, List.append_assoc] at hfuel ⊢
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      have hrb := readBlock_inverse d (rest.flatMap (block 26)) hlen
      rw [List.append_assoc] at hrb
      have hstep : readStatus (k + 1) acc
          (26 :: (varint 5 d.length ++ (d ++ rest.flatMap (block 26)))) =
          readStatus k { acc with details := acc.details ++ [d] } (rest.flatMap (block 26)) := by
        rw [readStatus]
        simp [readVar, keyValid, maxField, guard, hrb, hvalid]
      rw [hstep]
      have hk : (rest.flatMap (block 26)).length ≤ k := by
        simp only [List.length_cons, List.length_append] at hfuel
        omega
      rw [ih { acc with details := acc.details ++ [d] } k hk hrest]
      simp [List.append_assoc]

/-- End-to-end round-trip for every supported `UStatus` whose optional message and valid `Any`
details fit in protobuf `int32` lengths (`req~ustatus-data-model-impl~4`). -/
theorem status_round_trip (s : UStatus)
    (hmsg : ∀ m, s.message = some m → m.toUTF8.size < 2^31)
    (hdet : ∀ d ∈ s.details, anyValid d = true ∧ d.length < 2^31) :
    status? (status s) = some s := by
  cases s with
  | mk code msg details =>
    have htail : ∀ fuel (acc : UStatus),
        ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++
          details.flatMap (block 26)).length ≤ fuel →
        acc.message = none → acc.details = [] →
        readStatus fuel acc
          ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++
            details.flatMap (block 26)) = some ⟨acc.code, msg, details⟩ := by
      intro fuel acc hfuel hma hda
      cases msg with
      | none =>
        simp only [Option.map_none, Option.getD_none, List.nil_append] at hfuel ⊢
        rw [readStatus_details details acc fuel hfuel hdet]
        cases acc; simp_all
      | some m =>
        have hml : m.toUTF8.toList.length < 2^31 := by
          rw [byteArray_toList_eq]
          have hsz : m.toUTF8.data.toList.length = m.toUTF8.size := by
            cases m.toUTF8; simp [ByteArray.size]
          have hm := hmsg m rfl
          omega
        simp only [Option.map_some, Option.getD_some, block, List.cons_append,
          List.append_assoc] at hfuel ⊢
        cases fuel with
        | zero => simp at hfuel
        | succ k =>
          have hrb := readBlock_inverse m.toUTF8.toList (details.flatMap (block 26)) hml
          rw [List.append_assoc] at hrb
          have hstep : readStatus (k + 1) acc
              (18 :: (varint 5 m.toUTF8.toList.length ++
                (m.toUTF8.toList ++ details.flatMap (block 26)))) =
              readStatus k { acc with message := some m } (details.flatMap (block 26)) := by
            have hstr := string_round_trip m
            simp only [String.toUTF8] at hrb hstr
            rw [readStatus]
            simp [readVar, keyValid, maxField, guard, hrb, hstr]
          rw [hstep]
          have hk : (details.flatMap (block 26)).length ≤ k := by
            simp only [List.length_cons, List.length_append] at hfuel
            omega
          rw [readStatus_details details { acc with message := some m } k hk hdet]
          cases acc; simp_all
    unfold status? status
    by_cases hc : code = 0
    · simp only [hc, ↓reduceIte, List.nil_append]
      exact htail _ { code := 0 } (Nat.le_refl _) rfl rfl
    · simp only [hc, ↓reduceIte, List.cons_append, List.append_assoc]
      have ⟨hu, hi⟩ := int32_round_trip code
        ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++ details.flatMap (block 26))
      simp only [List.length_cons]
      have hstep : readStatus
          ((int32Bytes code ++ ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++
            details.flatMap (block 26))).length + 1)
          { code := 0 }
          (8 :: (int32Bytes code ++ ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++
            details.flatMap (block 26)))) =
          readStatus
            (int32Bytes code ++ ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++
              details.flatMap (block 26))).length
            { code := code }
            ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++
              details.flatMap (block 26)) := by
        simp only [String.toUTF8] at hu
        rw [readStatus]
        simp [readVar, keyValid, maxField, guard]
        rw [hu, Option.bind_some, hi, Option.bind_some]
      rw [hstep]
      have hk : ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++
          details.flatMap (block 26)).length ≤
          (int32Bytes code ++ ((msg.map (fun m => block 18 m.toUTF8.toList)).getD [] ++
            details.flatMap (block 26))).length := by
        simp [List.length_append]
      exact htail _ { code := code } hk rfl rfl

/-- Unknown fields by wire type (including balanced nested groups) are skipped across all seven
protobuf readers (`uuid?`, `uri?`, `status?`, `anyValid`, `batch?`, `uattributes?` and
`umessage?`), while malformed/unclosed/mismatched groups and wrong wire types on known fields are
rejected. -/
theorem unknown_fields_and_groups_skipped :
    uuid? [24, 0] = some ⟨0, 0⟩ ∧
    uuid? [27, 28] = some ⟨0, 0⟩ ∧
    uuid? [8, 1] = none ∧
    uri? .current [48, 0] = some ⟨"", 0, 0, 0, 0⟩ ∧
    uri? .current [51, 52] = some ⟨"", 0, 0, 0, 0⟩ ∧
    status? [8, 17, 32, 1] = some { code := 17 } ∧
    status? [8, 17, 35, 36] = some { code := 17 } ∧
    anyValid [10, 1, 97, 27, 28] = true ∧
    anyValid [10, 1, 97, 27, 35, 36, 28] = true ∧
    anyValid [10, 1, 97, 27] = false ∧
    anyValid [10, 1, 97, 28] = false ∧
    anyValid [10, 1, 97, 27, 36] = false ∧
    anyValid [10, 1, 97, 27, 35, 28, 36] = false ∧
    batch? .current 6 [10, 2, 16, 1, 19, 20] = some [⟨"", 1, 0, 0, 0⟩] ∧
    batch? .current 6 [19, 27, 28, 20] = some [] ∧
    batch? .current 2 [19] = none ∧
    uattributes? .current [107, 108] = some {} ∧
    uattributes? .current [107, 115, 116, 108] = some {} ∧
    uattributes? .current [107] = none ∧
    umessage? .current [27, 28] = some { attributes := {}, payload := none } ∧
    umessage? .current [27, 35, 36, 28] = some { attributes := {}, payload := none } ∧
    umessage? .current [27] = none := by decide +kernel

-- Concrete #guard checks for unknown fields and balanced/malformed groups (01:L11, T08).
#guard uuid? [24, 0] = some ⟨0, 0⟩
#guard uri? .current [48, 0] = some ⟨"", 0, 0, 0, 0⟩
#guard status? [8, 17, 32, 1] = some { code := 17 }
#guard anyValid [10, 1, 97, 27, 28] = true
#guard anyValid [10, 1, 97, 27, 35, 36, 28] = true
#guard anyValid [10, 1, 97, 27] = false
#guard anyValid [10, 1, 97, 27, 36] = false
#guard batch? .current 6 [10, 2, 16, 1, 19, 20] = some [⟨"", 1, 0, 0, 0⟩]
#guard uattributes? .current [107, 115, 116, 108] = some {}
#guard umessage? .current [27, 35, 36, 28] = some { attributes := {}, payload := none }
#guard umessage? .current [27] = none

/-- Enclosing `UMessage` and `UAttributes` submessage merging rejects any out-of-width occurrence
of `payload_encoding_id` (`req~uattributes-data-model-proto-read-width~2`) or any nested `UUri`
numeric field (`req~uri-data-model-proto-read-width-type-id~2` and siblings) across split
fragments in either order, while valid split fragments merge cleanly. -/
theorem umessage_fragment_width_rejected :
    let wideEnc : Bytes := block 10 [96, 128, 128, 4]
    let goodEnc : Bytes := block 10 [96, 1]
    let wideSrc : Bytes := block 10 (block 26 [16, 128, 128, 4])
    let goodSrc : Bytes := block 10 (block 26 [16, 1])
    let fragA : Bytes := block 10 (block 26 (block 10 "vcu.example".toUTF8.toList ++ [16, 1]))
    let fragB : Bytes := block 10 (block 26 [24, 2, 32, 1, 40, 1] ++ [96, 2])
    let mergedMsg : Bytes := fragA ++ fragB ++ block 18 []
    umessage? .current (wideEnc ++ goodEnc) = none ∧
    umessage? .current (goodEnc ++ wideEnc) = none ∧
    umessage? .current (wideSrc ++ goodSrc) = none ∧
    umessage? .current (goodSrc ++ wideSrc) = none ∧
    mergeUUri? .current [[16, 128, 128, 4], [16, 1]] = none ∧
    mergeUUri? .current [[16, 1], [16, 128, 128, 4]] = none ∧
    (umessage? .current mergedMsg).map
        (fun m => (m.attributes.source, m.attributes.encoding, m.payload)) =
      some (some ⟨"vcu.example", 1, 2, 1, 1⟩, some 2, some []) := by decide +kernel

-- Concrete #guard checks for enclosing UMessage submessage-merge width checks.
#guard umessage? .current (block 10 [96, 128, 128, 4] ++ block 10 [96, 1]) = none
#guard umessage? .current
  (block 10 (block 26 [16, 128, 128, 4]) ++ block 10 (block 26 [16, 1])) = none

/-- `dsn~uri-schema-generation-no-default~3`. The ancestor reading separates omitted fields from
explicitly encoded empty or zero ones, including the authority tag. -/
theorem ancestor_presence :
    uri? .packedAdapter [16, 129, 128, 4] = none ∧
    uri? .packedAdapter [10, 0, 16, 129, 128, 4, 24, 0, 32, 0] = some ⟨"", 1, 1, 0, 0⟩ ∧
    uri? .packedAdapter [16, 129, 128, 4, 24, 0, 32, 0] = none ∧
    uri? .packedAdapter [24, 1, 32, 1] = none ∧
    uri? .current [] = uri? .current [24, 0, 32, 0] := by decide

/-- The sealed accept and reject vectors (`dsn~uri-schema-generation-no-default~3`):
`0A 00 10 81 80 04 18 01 20 00` is local/1/1/1/0; without `0A 00` or without `20 00` the
conversion fails. -/
theorem ancestor_vectors :
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00] =
      some ⟨"", 1, 1, 1, 0⟩ ∧
    uri? .packedAdapter [0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00] = none ∧
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01] = none := by decide

/-- Stage 5 `dsn~uri-schema-generation-no-default~3` (`basics/uri.adoc:295–330`): a held tag 2
supplies both halves, including a zero instance half (`0A 00 10 01 18 01 20 01` yields type 1,
instance 0 without replacing 0 with 1, so checked operations reject `wellFormed`), and an unknown
tag 5 is skipped without fabricating an omitted required tag 4. -/
theorem ancestor_stage5_vectors :
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01] =
      some ⟨"", 1, 0, 1, 1⟩ ∧
    (UUri.mk "" 1 0 1 1).wellFormed = false ∧
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x20, 0x00, 0x28, 0x00] =
      some ⟨"", 1, 1, 1, 0⟩ ∧
    uri? .packedAdapter [0x0A, 0x00, 0x10, 0x81, 0x80, 0x04, 0x18, 0x01, 0x28, 0x00] = none := by
  decide

-- Concrete #guard verification of Stage 5 dsn~uri-schema-generation-no-default~3.
#guard uri? .packedAdapter [0x0A, 0x00, 0x10, 0x01, 0x18, 0x01, 0x20, 0x01] = some ⟨"", 1, 0, 1, 1⟩
#guard (UUri.mk "" 1 0 1 1).wellFormed = false

/-- Successful conversion witnesses actual authority, packed ID, major and resource occurrences. -/
theorem packed_present (bs : Bytes) (u : UUri) (h : uri? .packedAdapter bs = some u) :
    ∃ f, fields? (some .packedAdapter) bs.length {} bs = some f ∧
      f.host.isSome ∧ f.entity.isSome ∧ f.third.isSome ∧ f.fourth.isSome := by
  obtain ⟨f, parsed, mapped⟩ := Option.bind_eq_some_iff.mp h
  simp [convert?, Option.bind_eq_some_iff] at mapped
  exact ⟨f, parsed, by grind⟩

end UPProtocol.Basics.Proto
