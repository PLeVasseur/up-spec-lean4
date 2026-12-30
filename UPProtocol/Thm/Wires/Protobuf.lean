import UPProtocol.Spec.Wires.Protobuf
import UPProtocol.Thm.Basics.Fields
import UPProtocol.Thm.Basics.Rpc

/-!
# Protobuf wire proofs, round-trips, submessage width checks and registrations

## Main definitions
`uuid?`, `uri?`, `mergeUUri?`, `batch?`, `status?`, `uattributes?`, `umessage?`, `writeStatus?`,
`uattributes`, `writeAttributes?`, `umessage` and `writeMessage?` implement the supported
protobuf wire language. `statusCodec` and `rpcCodec` register it with the wire-agnostic hooks of
`UPProtocol.Basics`; `renderFields` renders format-neutral schema fields.

## Main theorems
Universal proofs: `little_inverse`, `uuid_round_trip`, `uri_round_trip`, `status_round_trip`,
`writeStatus_round_trip`, `uattributes_round_trip`, `writeAttributes_round_trip`,
`umessage_round_trip`, `writeMessage_round_trip`, `width_at_cursor_any_key`,
`fields_rejects_overwidth`, `readAttributes_rejects_overwidth_encoding`,
`readAttributes_rejects_overwidth_endpoint`, `umessage_rejects_overwidth_encoding`,
`umessage_rejects_overwidth_endpoint`, `umessage_fragments_reject_bad_attr` and
`mergeUUri_rejects_bad_fragment`.
Registrations: `statusCodec_lawful`, `rpcCodec_lawful`, `statusCodec_encodeEmpty` and the
protobuf instances of the parametric `UPProtocol.Basics.Rpc` results
(`produced_error_decodes_matching`, `malformed_detail_refused`, `produce_rejects_oversized_message`,
`produce_rejects_oversized_detail`, `produce_message_length_boundary`).
Submission boundary: `decode_rawOfDecoded_toDecoded`, `sendWire_unknown_kind`,
`sendBytes_malformed_stops_before_send` and `sendBytes_writeMessage_eq_send`.
Explicit-default schema rendering: `uriFields_decode`, `uriFields_decode_equiv`,
`statusFields_decode` and `statusFields_decode_equiv`.
Finite executable regression vectors: `unknown_fields_and_groups_skipped`,
`umessage_fragment_width_rejected` and `ancestor_stage5_vectors`.

## up-spec References
basics/uuid.adoc:133–148, `req~uuid-proto-read~1`, `req~uuid-proto-write~1`.
basics/uri.adoc:104–162,220–222,273–330, `req~uri-data-model-proto-read-width-type-id~2`,
`req~uri-data-model-proto-read-width-instance-id~2`,
`req~uri-data-model-proto-read-width-version-major~2`,
`req~uri-data-model-proto-read-width-resource-id~2`,
`dsn~uri-schema-generation-no-trial~1`, `dsn~uri-schema-generation-adapter-explicit~1`,
`dsn~uri-schema-generation-no-default~3`.
basics/error_model.adoc:37–93, `req~ustatus-data-model-impl~4`,
`req~ustatus-data-model-proto-read~2`, `req~ustatus-data-model-proto-write~2`.
basics/uattributes.adoc:63–85, `req~uattributes-data-model-proto-write~2`,
`req~uattributes-data-model-proto-read~2`, `req~uattributes-data-model-proto-read-width~2`.
basics/umessage.adoc:57–98, `req~umessage-data-model-proto-read~1`,
`req~umessage-data-model-proto-write~1`.
basics/error_model.adoc:220–314, `dsn~service-error-model-error-status-code~1`,
`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`,
basics/payload_encoding_registry.adoc:100–217.
up-core-api/uprotocol/v1/uri.proto:25–58, uuid.proto:24–27, ustatus.proto:27–41,
uattributes.proto:29–73, umessage.proto:27–35.
-/

namespace UPProtocol.Wires.Protobuf

open UPProtocol.Basics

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
(`dsn~uri-schema-generation-no-trial~1`, basics/uri.adoc:220–222; physical presence under
cross-generation conversion is covered separately by `dsn~uri-schema-generation-no-default~3`,
basics/uri.adoc:295–298). -/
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

/-- Finite executable regression vector matrix for unknown-field and balanced-group skipping
across all seven protobuf readers (`uuid?`, `uri?`, `status?`, `anyValid`, `batch?`, `uattributes?`
and `umessage?`), alongside malformed/unclosed/mismatched group and wrong-wire-type controls. -/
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

/-- Finite executable regression vector matrix for enclosing `UMessage` / `UAttributes` submessage
merging of `payload_encoding_id` (`req~uattributes-data-model-proto-read-width~2`) and nested
`source` tag 2 (`req~uri-data-model-proto-read-width-type-id~2`). For the universal quantified
theorems covering arbitrary surrounding fragments, tag 12 and both `source`/`sink` endpoint tags
across all four numeric fields, see `umessage_rejects_overwidth_encoding`,
`umessage_rejects_overwidth_endpoint` and `umessage_fragments_reject_bad_attr` below. -/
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

/-! ## Shared `UStatus` representability and checked writing -/

/-- `statusRepresentable` holds iff any present message fits `< 2^31` UTF-8 bytes and every
detail is a valid `Any` envelope of length `< 2^31`. -/
theorem statusRepresentable_iff (s : UStatus) :
    statusRepresentable s = true ↔
      (∀ m, s.message = some m → m.toUTF8.size < 2^31) ∧
      (∀ d ∈ s.details, anyValid d = true ∧ d.length < 2^31) := by
  simp [statusRepresentable, Option.all_eq_true, List.all_eq_true]

/-- Checked `writeStatus?` output always decodes back to the exact input `UStatus`. -/
theorem writeStatus_round_trip (s : UStatus) (bs : Bytes) (h : writeStatus? s = some bs) :
    status? bs = some s := by
  unfold writeStatus? at h
  split at h
  · rename_i hrep
    cases h
    obtain ⟨hmsg, hdet⟩ := (statusRepresentable_iff s).mp hrep
    exact status_round_trip s hmsg hdet
  · cases h

/-- First overflow on UTF-8 message byte length (`2^31` or larger) fails `statusRepresentable`. -/
theorem statusRepresentable_message_overflow (c : Int32) (m : String) (ds : List Bytes)
    (h : 2^31 ≤ m.toUTF8.size) : statusRepresentable ⟨c, some m, ds⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  have := ((statusRepresentable_iff ⟨c, some m, ds⟩).mp hs).1 m rfl
  omega

/-- First overflow on any detail block length (`2^31` or larger) fails `statusRepresentable`. -/
theorem statusRepresentable_detail_overflow (c : Int32) (m : Option String) (d : Bytes)
    (ds : List Bytes) (hmem : d ∈ ds) (hlen : 2^31 ≤ d.length) :
    statusRepresentable ⟨c, m, ds⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ⟨_, hdet⟩ := (statusRepresentable_iff ⟨c, m, ds⟩).mp h
  have := (hdet d hmem).2
  omega

/-! ## Current-descriptor `UAttributes` and `UMessage` byte round-trips -/

private theorem uuid_length_le (id : UUID) : (uuid id).length ≤ 18 := by
  cases id with
  | mk a b =>
    unfold uuid word
    split <;> split <;> simp [little_length]

private theorem string_toUTF8_toList_length (s : String) :
    s.toUTF8.toList.length = s.toUTF8.size := by
  rw [byteArray_toList_eq]
  cases s.toUTF8; simp [ByteArray.size]

private theorem int32Bytes_pos_length (v : Int32) : 0 < (int32Bytes v).length := by
  exact varint_pos_length 10 _ (by decide)

/-- End-to-end current-descriptor byte round-trip for `DecodedAttributes`, preserving optional
defaults, signed open enums (`Int32`) and nested `UUID`/`UUri` fields
(`req~uattributes-data-model-proto-write~2`, `req~uattributes-data-model-proto-read~2`). -/
theorem uattributes_round_trip (a : DecodedAttributes) (h : attributesRepresentable a = true) :
    uattributes? .current (uattributes a) = some a := by
  cases a with
  | mk id kind src dst prio ttl perm comm reqId tok tr enc =>
    simp only [attributesRepresentable, Bool.and_eq_true, Option.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hsrc, hdst⟩, htok⟩, htr⟩ := h
    let b12 := (enc.map (fun e => 96 :: varint 5 e.val)).getD []
    let b11 := (tr.map (fun s => block 90 s.toUTF8.toList)).getD [] ++ b12
    let b10 := (tok.map (fun s => block 82 s.toUTF8.toList)).getD [] ++ b11
    let b9 := (reqId.map (fun i => block 74 (uuid i))).getD [] ++ b10
    let b8 := (comm.map (fun c => 64 :: int32Bytes c)).getD [] ++ b9
    let b7 := (perm.map (fun n => 56 :: varint 5 n.val)).getD [] ++ b8
    let b6 := scalar 48 ttl.val ++ b7
    let b5 := (if prio = 0 then [] else 40 :: int32Bytes prio) ++ b6
    let b4 := (dst.map (fun u => block 34 (uri u))).getD [] ++ b5
    let b3 := (src.map (fun u => block 26 (uri u))).getD [] ++ b4
    let b2 := (if kind = 0 then [] else 16 :: int32Bytes kind) ++ b3
    let b1 := (id.map (fun i => block 10 (uuid i))).getD [] ++ b2
    have h12 : ∀ fuel acc, b12.length ≤ fuel →
        readAttributes .current fuel acc b12 =
          some { acc with encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hf
      cases enc with
      | none => simp [b12, readAttributes]
      | some e =>
        cases fuel with
        | zero => simp [b12] at hf
        | succ k =>
          have hv := varint_inverse 5 e.val [] (by decide) (by omega)
          rw [List.append_nil] at hv
          simp only [b12, Option.map_some, Option.getD_some, Option.orElse_some]
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard, hv, e.isLt, readAttributes]
    have h11 : ∀ fuel acc, b11.length ≤ fuel →
        readAttributes .current fuel acc b11 =
          some { acc with traceparent := tr.orElse (fun _ => acc.traceparent),
                          encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hf
      cases tr with
      | none => simpa [b11] using h12 fuel acc (by simpa [b11] using hf)
      | some s =>
        cases fuel with
        | zero => simp [b11, block] at hf
        | succ k =>
          have hlen : s.toUTF8.toList.length < 2^31 := by
            rw [string_toUTF8_toList_length]; exact htr s rfl
          have hrb := readBlock_inverse s.toUTF8.toList b12 hlen
          rw [List.append_assoc] at hrb
          have hstr := string_round_trip s
          simp only [b11, Option.map_some, Option.getD_some, block, List.cons_append,
            List.append_assoc] at hf ⊢
          rw [readAttributes]
          simp only [String.toUTF8] at hrb hstr ⊢
          simp [readVar, keyValid, maxField, guard, hrb, hstr]
          have hk : b12.length ≤ k := by
            simp only [List.length_cons, List.length_append] at hf; omega
          simpa using h12 k { acc with traceparent := some s } hk
    have h10 : ∀ fuel acc, b10.length ≤ fuel →
        readAttributes .current fuel acc b10 =
          some { acc with token := tok.orElse (fun _ => acc.token),
                          traceparent := tr.orElse (fun _ => acc.traceparent),
                          encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hf
      cases tok with
      | none => simpa [b10] using h11 fuel acc (by simpa [b10] using hf)
      | some s =>
        cases fuel with
        | zero => simp [b10, block] at hf
        | succ k =>
          have hlen : s.toUTF8.toList.length < 2^31 := by
            rw [string_toUTF8_toList_length]; exact htok s rfl
          have hrb := readBlock_inverse s.toUTF8.toList b11 hlen
          rw [List.append_assoc] at hrb
          have hstr := string_round_trip s
          simp only [b10, Option.map_some, Option.getD_some, block, List.cons_append,
            List.append_assoc] at hf ⊢
          rw [readAttributes]
          simp only [String.toUTF8] at hrb hstr ⊢
          simp [readVar, keyValid, maxField, guard, hrb, hstr]
          have hk : b11.length ≤ k := by
            simp only [List.length_cons, List.length_append] at hf; omega
          simpa using h11 k { acc with token := some s } hk
    have h9 : ∀ fuel acc, acc.requestId = none → b9.length ≤ fuel →
        readAttributes .current fuel acc b9 =
          some { acc with requestId := reqId,
                          token := tok.orElse (fun _ => acc.token),
                          traceparent := tr.orElse (fun _ => acc.traceparent),
                          encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hreq0 hf
      cases reqId with
      | none => simpa [b9, hreq0] using h10 fuel acc (by simpa [b9] using hf)
      | some i =>
        cases fuel with
        | zero => simp [b9, block] at hf
        | succ k =>
          have hlen : (uuid i).length < 2^31 := by have := uuid_length_le i; omega
          have hrb := readBlock_inverse (uuid i) b10 hlen
          rw [List.append_assoc] at hrb
          have huid : readWords (uuid i).length ⟨0, 0⟩ (uuid i) = some i := uuid_round_trip i
          simp only [b9, Option.map_some, Option.getD_some, block, List.cons_append,
            List.append_assoc] at hf ⊢
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard, hrb, hreq0, huid]
          have hk : b10.length ≤ k := by
            simp only [List.length_cons, List.length_append] at hf; omega
          simpa using h10 k { acc with requestId := some i } hk
    have h8 : ∀ fuel acc, acc.requestId = none → b8.length ≤ fuel →
        readAttributes .current fuel acc b8 =
          some { acc with commstatus := comm.orElse (fun _ => acc.commstatus),
                          requestId := reqId,
                          token := tok.orElse (fun _ => acc.token),
                          traceparent := tr.orElse (fun _ => acc.traceparent),
                          encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hreq0 hf
      cases comm with
      | none => simpa [b8] using h9 fuel acc hreq0 (by simpa [b8] using hf)
      | some c =>
        cases fuel with
        | zero => simp [b8] at hf
        | succ k =>
          have ⟨hu, hi⟩ := int32_round_trip c b9
          simp only [b8, Option.map_some, Option.getD_some, List.cons_append] at hf ⊢
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard]
          rw [hu, Option.bind_some, hi, Option.bind_some]
          have hk : b9.length ≤ k := by
            simp only [List.length_cons, List.length_append] at hf; omega
          simpa using h9 k { acc with commstatus := some c } hreq0 hk
    have h7 : ∀ fuel acc, acc.requestId = none → b7.length ≤ fuel →
        readAttributes .current fuel acc b7 =
          some { acc with permissionLevel := perm.orElse (fun _ => acc.permissionLevel),
                          commstatus := comm.orElse (fun _ => acc.commstatus),
                          requestId := reqId,
                          token := tok.orElse (fun _ => acc.token),
                          traceparent := tr.orElse (fun _ => acc.traceparent),
                          encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hreq0 hf
      cases perm with
      | none => simpa [b7] using h8 fuel acc hreq0 (by simpa [b7] using hf)
      | some n =>
        cases fuel with
        | zero => simp [b7] at hf
        | succ k =>
          have hv := varint_inverse 5 n.val b8 (by decide) (by omega)
          simp only [b7, Option.map_some, Option.getD_some, List.cons_append] at hf ⊢
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard, hv, n.isLt]
          have hk : b8.length ≤ k := by
            simp only [List.length_cons, List.length_append] at hf; omega
          simpa using h8 k { acc with permissionLevel := some n } hreq0 hk
    have h6 : ∀ fuel acc, acc.ttl = 0 → acc.requestId = none → b6.length ≤ fuel →
        readAttributes .current fuel acc b6 =
          some { acc with ttl := ttl,
                          permissionLevel := perm.orElse (fun _ => acc.permissionLevel),
                          commstatus := comm.orElse (fun _ => acc.commstatus),
                          requestId := reqId,
                          token := tok.orElse (fun _ => acc.token),
                          traceparent := tr.orElse (fun _ => acc.traceparent),
                          encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc httl0 hreq0 hf
      by_cases h0 : ttl.val = 0
      · have ht0 : ttl = 0 := Fin.ext h0
        subst ht0
        simpa [b6, scalar, httl0] using h7 fuel acc hreq0 (by simpa [b6, scalar] using hf)
      · cases fuel with
        | zero => simp [b6, scalar, h0] at hf
        | succ k =>
          have hv := varint_inverse 5 ttl.val b7 (by decide) (by omega)
          simp only [b6, scalar, h0, ↓reduceIte, List.cons_append] at hf ⊢
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard, hv, ttl.isLt]
          have hk : b7.length ≤ k := by
            simp only [List.length_cons, List.length_append] at hf; omega
          simpa using h7 k { acc with ttl := ttl } hreq0 hk
    have h5 : ∀ fuel acc, acc.priority = 0 → acc.ttl = 0 → acc.requestId = none → b5.length ≤ fuel →
        readAttributes .current fuel acc b5 =
          some { acc with priority := prio, ttl := ttl,
                          permissionLevel := perm.orElse (fun _ => acc.permissionLevel),
                          commstatus := comm.orElse (fun _ => acc.commstatus),
                          requestId := reqId,
                          token := tok.orElse (fun _ => acc.token),
                          traceparent := tr.orElse (fun _ => acc.traceparent),
                          encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hp0 httl0 hreq0 hf
      by_cases h0 : prio = 0
      · subst h0
        simpa [b5, hp0] using h6 fuel acc httl0 hreq0 (by simpa [b5] using hf)
      · cases fuel with
        | zero => simp [b5, h0] at hf
        | succ k =>
          have ⟨hu, hi⟩ := int32_round_trip prio b6
          simp only [b5, h0, ↓reduceIte, List.cons_append] at hf ⊢
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard]
          rw [hu, Option.bind_some, hi, Option.bind_some]
          have hk : b6.length ≤ k := by
            simp only [List.length_cons, List.length_append] at hf; omega
          simpa using h6 k { acc with priority := prio } httl0 hreq0 hk
    have h4 : ∀ fuel acc, acc.sink = none → acc.priority = 0 → acc.ttl = 0 →
        acc.requestId = none → b4.length ≤ fuel →
        ∃ dstF, dstF.mapM (convert? .current) = some dst ∧
          readAttributes .current fuel acc b4 =
            some { acc with sink := dstF, priority := prio, ttl := ttl,
                            permissionLevel := perm.orElse (fun _ => acc.permissionLevel),
                            commstatus := comm.orElse (fun _ => acc.commstatus),
                            requestId := reqId,
                            token := tok.orElse (fun _ => acc.token),
                            traceparent := tr.orElse (fun _ => acc.traceparent),
                            encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hd0 hp0 httl0 hreq0 hf
      cases dst with
      | none =>
        refine ⟨none, rfl, ?_⟩
        simpa [b4, hd0] using h5 fuel acc hp0 httl0 hreq0 (by simpa [b4] using hf)
      | some u =>
        obtain ⟨huAuth, huLen⟩ := hdst u rfl
        obtain ⟨f, hfp, hfc⟩ := Option.bind_eq_some_iff.mp (uri_round_trip u huAuth)
        refine ⟨some f, by simp [hfc], ?_⟩
        cases fuel with
        | zero => simp [b4, block] at hf
        | succ k =>
          have hrb := readBlock_inverse (uri u) b5 huLen
          rw [List.append_assoc] at hrb
          simp only [b4, Option.map_some, Option.getD_some, block, List.cons_append,
            List.append_assoc] at hf ⊢
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard, hrb, hd0, hfp]
          have hk : b5.length ≤ k := by
            simp only [List.length_cons, List.length_append] at hf; omega
          simpa using h5 k { acc with sink := some f } hp0 httl0 hreq0 hk
    have h3 : ∀ fuel acc, acc.source = none → acc.sink = none → acc.priority = 0 → acc.ttl = 0 →
        acc.requestId = none → b3.length ≤ fuel →
        ∃ srcF dstF, srcF.mapM (convert? .current) = some src ∧
          dstF.mapM (convert? .current) = some dst ∧
          readAttributes .current fuel acc b3 =
            some { acc with source := srcF, sink := dstF, priority := prio, ttl := ttl,
                            permissionLevel := perm.orElse (fun _ => acc.permissionLevel),
                            commstatus := comm.orElse (fun _ => acc.commstatus),
                            requestId := reqId,
                            token := tok.orElse (fun _ => acc.token),
                            traceparent := tr.orElse (fun _ => acc.traceparent),
                            encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hs0 hd0 hp0 httl0 hreq0 hf
      cases src with
      | none =>
        obtain ⟨dstF, hdf, hres⟩ := h4 fuel acc hd0 hp0 httl0 hreq0 (by simpa [b3] using hf)
        exact ⟨none, dstF, rfl, hdf, by simpa [b3, hs0] using hres⟩
      | some u =>
        obtain ⟨huAuth, huLen⟩ := hsrc u rfl
        obtain ⟨f, hfp, hfc⟩ := Option.bind_eq_some_iff.mp (uri_round_trip u huAuth)
        cases fuel with
        | zero => simp [b3, block] at hf
        | succ k =>
          have hrb := readBlock_inverse (uri u) b4 huLen
          rw [List.append_assoc] at hrb
          have hk : b4.length ≤ k := by
            simp only [b3, Option.map_some, Option.getD_some, block, List.length_cons,
              List.length_append] at hf; omega
          obtain ⟨dstF, hdf, hres⟩ := h4 k { acc with source := some f } hd0 hp0 httl0 hreq0 hk
          refine ⟨some f, dstF, by simp [hfc], hdf, ?_⟩
          simp only [b3, Option.map_some, Option.getD_some, block, List.cons_append,
            List.append_assoc]
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard, hrb, hs0, hfp]
          simpa using hres
    have h2 : ∀ fuel acc, acc.kind = 0 → acc.source = none → acc.sink = none →
        acc.priority = 0 → acc.ttl = 0 → acc.requestId = none → b2.length ≤ fuel →
        ∃ srcF dstF, srcF.mapM (convert? .current) = some src ∧
          dstF.mapM (convert? .current) = some dst ∧
          readAttributes .current fuel acc b2 =
            some { acc with kind := kind, source := srcF, sink := dstF, priority := prio,
                            ttl := ttl,
                            permissionLevel := perm.orElse (fun _ => acc.permissionLevel),
                            commstatus := comm.orElse (fun _ => acc.commstatus),
                            requestId := reqId,
                            token := tok.orElse (fun _ => acc.token),
                            traceparent := tr.orElse (fun _ => acc.traceparent),
                            encoding := enc.orElse (fun _ => acc.encoding) } := by
      intro fuel acc hk0 hs0 hd0 hp0 httl0 hreq0 hf
      by_cases h0 : kind = 0
      · subst h0
        obtain ⟨srcF, dstF, hsf, hdf, hres⟩ :=
          h3 fuel acc hs0 hd0 hp0 httl0 hreq0 (by simpa [b2] using hf)
        exact ⟨srcF, dstF, hsf, hdf, by simpa [b2, hk0] using hres⟩
      · cases fuel with
        | zero => simp [b2, h0] at hf
        | succ k =>
          have ⟨hu, hi⟩ := int32_round_trip kind b3
          have hk : b3.length ≤ k := by
            simp only [b2, h0, ↓reduceIte, List.length_cons, List.length_append] at hf; omega
          obtain ⟨srcF, dstF, hsf, hdf, hres⟩ :=
            h3 k { acc with kind := kind } hs0 hd0 hp0 httl0 hreq0 hk
          refine ⟨srcF, dstF, hsf, hdf, ?_⟩
          simp only [b2, h0, ↓reduceIte, List.cons_append]
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard]
          rw [hu, Option.bind_some, hi, Option.bind_some]
          simpa using hres
    have h1 : ∀ fuel, b1.length ≤ fuel →
        ∃ srcF dstF, srcF.mapM (convert? .current) = some src ∧
          dstF.mapM (convert? .current) = some dst ∧
          readAttributes .current fuel {} b1 =
            some ⟨id, kind, srcF, dstF, prio, ttl, perm, comm, reqId, tok, tr, enc⟩ := by
      intro fuel hf
      cases id with
      | none =>
        obtain ⟨srcF, dstF, hsf, hdf, hres⟩ :=
          h2 fuel {} rfl rfl rfl rfl rfl rfl (by simpa [b1] using hf)
        refine ⟨srcF, dstF, hsf, hdf, ?_⟩
        simpa [b1, Option.orElse_none] using hres
      | some i =>
        cases fuel with
        | zero => simp [b1, block] at hf
        | succ k =>
          have hlen : (uuid i).length < 2^31 := by have := uuid_length_le i; omega
          have hrb := readBlock_inverse (uuid i) b2 hlen
          rw [List.append_assoc] at hrb
          have huid : readWords (uuid i).length ⟨0, 0⟩ (uuid i) = some i := uuid_round_trip i
          have hk : b2.length ≤ k := by
            simp only [b1, Option.map_some, Option.getD_some, block, List.length_cons,
              List.length_append] at hf; omega
          obtain ⟨srcF, dstF, hsf, hdf, hres⟩ :=
            h2 k { ({} : WireAttributes) with id := some i } rfl rfl rfl rfl rfl rfl hk
          refine ⟨srcF, dstF, hsf, hdf, ?_⟩
          simp only [b1, Option.map_some, Option.getD_some, block, List.cons_append,
            List.append_assoc]
          rw [readAttributes]
          simp [readVar, keyValid, maxField, guard, hrb, huid]
          simpa [Option.orElse_none] using hres
    have heq :
        uattributes ⟨id, kind, src, dst, prio, ttl, perm, comm, reqId, tok, tr, enc⟩ = b1 := by
      simp only [uattributes, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, List.append_assoc]
    unfold uattributes?
    rw [heq]
    obtain ⟨srcF, dstF, hsf, hdf, hres⟩ := h1 b1.length (Nat.le_refl _)
    rw [hres, Option.bind_some]
    simp [finalizeAttributes, hsf, hdf]

/-- Checked `writeAttributes?` output always decodes back to the exact `DecodedAttributes`. -/
theorem writeAttributes_round_trip (a : DecodedAttributes) (bs : Bytes)
    (h : writeAttributes? a = some bs) : uattributes? .current bs = some a := by
  unfold writeAttributes? at h
  split at h
  · rename_i hrep
    cases h
    exact uattributes_round_trip a hrep
  · cases h

/-- End-to-end current-descriptor byte round-trip for `WireMessage`, preserving optional
attributes defaults, open enums, nested fields and absent versus present-empty payload
(`req~umessage-data-model-proto-write~1`, `req~umessage-data-model-proto-read~1`). -/
theorem umessage_round_trip (m : WireMessage) (h : messageRepresentable m = true) :
    umessage? .current (umessage m) = some m := by
  cases m with
  | mk attrs pay =>
    simp only [messageRepresentable, Bool.and_eq_true, Option.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hattr, habLen⟩, hpayLen⟩ := h
    obtain ⟨w, hwRead, hwFin⟩ := Option.bind_eq_some_iff.mp (uattributes_round_trip attrs hattr)
    have hpay : ∀ fuel acc,
        ((pay.map (block 18)).getD []).length ≤ fuel →
        readMessage .current fuel (acc, none) ((pay.map (block 18)).getD []) = some (acc, pay) := by
      intro fuel acc hf
      cases pay with
      | none => simp [readMessage]
      | some p =>
        cases fuel with
        | zero => simp [block] at hf
        | succ k =>
          have hrb := readBlock_inverse p [] (hpayLen p rfl)
          rw [List.append_nil] at hrb
          simp only [Option.map_some, Option.getD_some, block, List.cons_append]
          rw [readMessage]
          simp [readVar, keyValid, maxField, guard, hrb, readMessage]
    unfold umessage? umessage
    by_cases hempty : (uattributes attrs).isEmpty = true
    · have hnil : uattributes attrs = [] := List.isEmpty_iff.mp hempty
      rw [hnil] at hwRead
      simp only [List.length_nil, readAttributes] at hwRead
      cases hwRead
      simp only [hempty, ↓reduceIte, List.nil_append]
      rw [hpay _ {} (Nat.le_refl _)]
      simp only [bind, Option.bind, hwFin, pure]
    · have hne : (uattributes attrs).isEmpty = false := Bool.eq_false_iff.mpr hempty
      dsimp only
      simp only [hne, Bool.false_eq_true, ↓reduceIte, block, List.cons_append, List.append_assoc]
      have hrb := readBlock_inverse (uattributes attrs) ((pay.map (block 18)).getD []) habLen
      rw [List.append_assoc] at hrb
      simp only [List.length_cons]
      have hstep : readMessage .current
          ((varint 5 (uattributes attrs).length ++
            (uattributes attrs ++ (pay.map (block 18)).getD [])).length + 1)
          ({}, none)
          (10 :: (varint 5 (uattributes attrs).length ++
            (uattributes attrs ++ (pay.map (block 18)).getD []))) =
          readMessage .current
            (varint 5 (uattributes attrs).length ++
              (uattributes attrs ++ (pay.map (block 18)).getD [])).length
            (w, none) ((pay.map (block 18)).getD []) := by
        rw [readMessage]
        simp [readVar, keyValid, maxField, guard, hrb, hwRead]
      rw [hstep]
      have hk : ((pay.map (block 18)).getD []).length ≤
          (varint 5 (uattributes attrs).length ++
            (uattributes attrs ++ (pay.map (block 18)).getD [])).length := by
        simp [List.length_append]; omega
      rw [hpay _ w hk]
      simp [hwFin]

/-- Checked `writeMessage?` output always decodes back to the exact `WireMessage`. -/
theorem writeMessage_round_trip (m : WireMessage) (bs : Bytes)
    (h : writeMessage? m = some bs) : umessage? .current bs = some m := by
  unfold writeMessage? at h
  split at h
  · rename_i hrep
    cases h
    exact umessage_round_trip m hrep
  · cases h

-- Check the P25 byte round-trip, absent vs present-empty payload, explicit
-- optional defaults, negative/unknown signed open enums and nested fields.
private def p25WireMsg : WireMessage :=
  { attributes := { kind := 1, encoding := some 0 }, payload := some [] }

private def fullWireMsg : WireMessage :=
  { attributes :=
      { id := some ⟨0, 0⟩
        kind := -99
        source := some ⟨"", 0, 0, 0, 0⟩
        sink := some ⟨"hvac.example", 0x8000, 1, 1, 1⟩
        priority := 8
        ttl := 0
        permissionLevel := some 0
        commstatus := some (-2147483648)
        requestId := some ⟨257, 9⟩
        token := some ""
        traceparent := some ""
        encoding := some 0 }
    payload := some [] }

#guard writeMessage? p25WireMsg = some [10, 4, 16, 1, 96, 0, 18, 0]
#guard (writeMessage? p25WireMsg).bind (umessage? .current) = some p25WireMsg
#guard writeMessage? { attributes := {}, payload := none } = some []
#guard writeMessage? { attributes := {}, payload := some [] } = some [18, 0]
#guard (writeMessage? { attributes := {}, payload := none }) !=
  (writeMessage? { attributes := {}, payload := some [] })
#guard (writeMessage? fullWireMsg).bind (umessage? .current) = some fullWireMsg
#guard (writeAttributes? fullWireMsg.attributes).bind (uattributes? .current) =
  some fullWireMsg.attributes

/-! ## Universal enclosing width-rejection propagation -/

private theorem readVar_append (k : Nat) (a b : Bytes) (n : Nat) (r : Bytes)
    (h : readVar k a = some (n, r)) : readVar k (a ++ b) = some (n, r ++ b) := by
  induction k generalizing a n r with
  | zero => simp [readVar] at h
  | succ k ih =>
    cases a with
    | nil => simp [readVar] at h
    | cons x xs =>
      simp only [List.cons_append, readVar] at h ⊢
      by_cases hx : x.toNat < 128
      · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
        exact ⟨h.1, by rw [h.2]⟩
      · simp only [hx, ↓reduceIte] at h ⊢
        cases hr : readVar k xs with
        | none => simp [hr] at h
        | some p =>
          obtain ⟨m, rest⟩ := p
          simp [hr] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [ih xs m rest hr]

private theorem readU64_append (a b : Bytes) (n : Nat) (r : Bytes)
    (h : readU64 a = some (n, r)) : readU64 (a ++ b) = some (n, r ++ b) := by
  simp only [readU64, Option.filter_eq_some_iff] at h ⊢
  exact ⟨readVar_append 10 a b n r h.1, h.2⟩

private theorem takeWord_append (k : Nat) (a b : Bytes) (n : Nat) (r : Bytes)
    (h : takeWord k a = some (n, r)) : takeWord k (a ++ b) = some (n, r ++ b) := by
  induction k generalizing a n r with
  | zero => simp [takeWord] at h ⊢; exact h
  | succ k ih =>
    cases a with
    | nil => simp [takeWord] at h
    | cons x xs =>
      simp only [List.cons_append, takeWord] at h ⊢
      cases ht : takeWord k xs with
      | none => simp [ht] at h
      | some p =>
        obtain ⟨m, rest⟩ := p
        simp [ht] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [ih xs m rest ht]

private theorem readBlock_append (a b : Bytes) (body r : Bytes)
    (h : readBlock a = some (body, r)) : readBlock (a ++ b) = some (body, r ++ b) := by
  unfold readBlock at h ⊢
  cases hv : readVar 5 a with
  | none => simp [hv] at h
  | some p =>
    obtain ⟨n, xs⟩ := p
    have hv' := readVar_append 5 a b n xs hv
    simp only [hv, hv', Bind.bind, Option.bind] at h ⊢
    by_cases hn : n < 2^31 ∧ n ≤ xs.length
    · simp only [hn.1, hn.2, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlen : n ≤ (xs ++ b).length := by simp; omega
      simp only [hn.1, hlen, and_self, ↓reduceIte, List.take_append_of_le_length hn.2,
        List.drop_append_of_le_length hn.2]
    · simp [hn] at h

private theorem skipGroups_fuel_mono (k k' : Nat) (stack : List Nat) (xs r : Bytes)
    (h : skipGroups k stack xs = some r) (hle : k ≤ k') : skipGroups k' stack xs = some r := by
  induction k generalizing k' stack xs with
  | zero =>
    cases stack with
    | nil => simp [skipGroups] at h ⊢; exact h
    | cons _ _ => simp [skipGroups] at h
  | succ k ih =>
    cases stack with
    | nil => simp [skipGroups] at h ⊢; exact h
    | cons openF restS =>
      cases k' with
      | zero => omega
      | succ k'' =>
        unfold skipGroups at h ⊢
        cases hv : readVar 5 xs with
        | none => simp [hv] at h
        | some p =>
          obtain ⟨key, rest⟩ := p
          simp only [hv, Bind.bind, Option.bind] at h ⊢
          by_cases hkv : keyValid key = true
          · simp only [hkv, guard, ↓reduceIte, pure] at h ⊢
            match hwt : key % 8 with
            | 0 =>
              simp only [hwt] at h
              cases hu : readU64 rest with
              | none => simp [hu] at h
              | some p2 =>
                simp only [hu] at h ⊢
                exact ih k'' (openF :: restS) p2.2 h (by omega)
            | 1 =>
              simp only [hwt] at h
              by_cases hl : 8 ≤ rest.length
              · simp only [hl, ↓reduceIte] at h ⊢
                exact ih k'' (openF :: restS) (rest.drop 8) h (by omega)
              · simp [hl] at h
            | 2 =>
              simp only [hwt] at h
              cases hb : readBlock rest with
              | none => simp [hb] at h
              | some p2 =>
                simp only [hb] at h ⊢
                exact ih k'' (openF :: restS) p2.2 h (by omega)
            | 3 =>
              simp only [hwt] at h
              exact ih k'' (key / 8 :: openF :: restS) rest h (by omega)
            | 4 =>
              simp only [hwt] at h
              by_cases heq : key / 8 = openF
              · simp only [heq, ↓reduceIte] at h ⊢
                exact ih k'' restS rest h (by omega)
              · simp [heq] at h
            | 5 =>
              simp only [hwt] at h
              by_cases hl : 4 ≤ rest.length
              · simp only [hl, ↓reduceIte] at h ⊢
                exact ih k'' (openF :: restS) (rest.drop 4) h (by omega)
              · simp [hl] at h
            | _ + 6 => simp [hwt] at h
          · simp [hkv, guard, failure, Alternative.failure] at h

private theorem skipGroups_append (k : Nat) (stack : List Nat) (a b r : Bytes)
    (h : skipGroups k stack a = some r) : skipGroups k stack (a ++ b) = some (r ++ b) := by
  induction k generalizing stack a with
  | zero =>
    cases stack with
    | nil => simp [skipGroups] at h ⊢; rw [h]
    | cons _ _ => simp [skipGroups] at h
  | succ k ih =>
    cases stack with
    | nil => simp [skipGroups] at h ⊢; rw [h]
    | cons openF restS =>
      unfold skipGroups at h ⊢
      cases hv : readVar 5 a with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨key, rest⟩ := p
        simp only [hv, readVar_append 5 a b key rest hv, Bind.bind, Option.bind] at h ⊢
        by_cases hkv : keyValid key = true
        · simp only [hkv, guard, ↓reduceIte, pure] at h ⊢
          match hwt : key % 8 with
          | 0 =>
            simp only [hwt] at h
            cases hu : readU64 rest with
            | none => simp [hu] at h
            | some p2 =>
              simp only [hu, readU64_append rest b p2.1 p2.2 hu] at h ⊢
              exact ih (openF :: restS) p2.2 h
          | 1 =>
            simp only [hwt] at h
            by_cases hl : 8 ≤ rest.length
            · have hl' : 8 ≤ (rest ++ b).length := by simp; omega
              simp only [hl, ↓reduceIte] at h
              simp only [hl', ↓reduceIte, List.drop_append_of_le_length hl]
              exact ih (openF :: restS) (rest.drop 8) h
            · simp [hl] at h
          | 2 =>
            simp only [hwt] at h
            cases hb : readBlock rest with
            | none => simp [hb] at h
            | some p2 =>
              simp only [hb, readBlock_append rest b p2.1 p2.2 hb] at h ⊢
              exact ih (openF :: restS) p2.2 h
          | 3 =>
            simp only [hwt] at h
            exact ih (key / 8 :: openF :: restS) rest h
          | 4 =>
            simp only [hwt] at h
            by_cases heq : key / 8 = openF
            · simp only [heq, ↓reduceIte] at h ⊢
              exact ih restS rest h
            · simp [heq] at h
          | 5 =>
            simp only [hwt] at h
            by_cases hl : 4 ≤ rest.length
            · have hl' : 4 ≤ (rest ++ b).length := by simp; omega
              simp only [hl, ↓reduceIte] at h
              simp only [hl', ↓reduceIte, List.drop_append_of_le_length hl]
              exact ih (openF :: restS) (rest.drop 4) h
            · simp [hl] at h
          | _ + 6 => simp [hwt] at h
        · simp [hkv, guard, failure, Alternative.failure] at h

private theorem skipFieldValue_append (field wt : Nat) (a b r : Bytes)
    (h : skipFieldValue field wt a = some r) :
    skipFieldValue field wt (a ++ b) = some (r ++ b) := by
  match wt with
  | 0 =>
    simp only [skipFieldValue] at h ⊢
    cases hu : readU64 a with
    | none => simp [hu] at h
    | some p =>
      simp [hu] at h; subst h
      simp [readU64_append a b p.1 p.2 hu]
  | 1 =>
    simp only [skipFieldValue] at h ⊢
    by_cases hl : 8 ≤ a.length
    · have hl' : 8 ≤ (a ++ b).length := by simp; omega
      simp only [hl, ↓reduceIte, Option.some.injEq] at h
      simp only [hl', ↓reduceIte, List.drop_append_of_le_length hl, h]
    · simp [hl] at h
  | 2 =>
    simp only [skipFieldValue] at h ⊢
    cases hb : readBlock a with
    | none => simp [hb] at h
    | some p =>
      simp [hb] at h; subst h
      simp [readBlock_append a b p.1 p.2 hb]
  | 3 =>
    simp only [skipFieldValue] at h ⊢
    have hs := skipGroups_append a.length [field] a b r h
    exact skipGroups_fuel_mono a.length (a ++ b).length [field] (a ++ b) (r ++ b) hs (by simp)
  | 5 =>
    simp only [skipFieldValue] at h ⊢
    by_cases hl : 4 ≤ a.length
    · have hl' : 4 ≤ (a ++ b).length := by simp; omega
      simp only [hl, ↓reduceIte, Option.some.injEq] at h
      simp only [hl', ↓reduceIte, List.drop_append_of_le_length hl, h]
    · simp [hl] at h
  | 4 | _ + 6 => simp [skipFieldValue] at h

/-- Generalized cursor rejection: any over-width occurrence of a known `UUri` numeric field under
descriptor `d` (with any valid varint key encoding and any fuel) fails `fields?` regardless of
accumulator or trailing bytes. -/
theorem width_at_cursor_any_key (d : Descriptor) (fuel : Nat) (f : Fields) (bs rest after : Bytes)
    (key n : Nat) (hk : readVar 5 bs = some (key, rest))
    (known : knownUriNumeric (some d) (key / 8) = true) (wt0 : key % 8 = 0)
    (hr : readVar 5 rest = some (n, after)) (wide : limit d key ≤ n) :
    fields? (some d) fuel f bs = none := by
  cases bs with
  | nil => simp [readVar] at hk
  | cons x xs =>
    cases fuel with
    | zero => rfl
    | succ k =>
      have hf1 : key / 8 ≠ 1 := by cases d <;> simp [knownUriNumeric] at known <;> omega
      have hkv : keyValid key = true := by
        have hge1 : 1 ≤ key / 8 := by cases d <;> simp [knownUriNumeric] at known <;> omega
        have hle : key / 8 ≤ maxField := by
          cases d <;> simp [knownUriNumeric] at known <;> simp only [maxField] <;> omega
        exact decide_eq_true ⟨hge1, hle⟩
      rw [fields?]
      simp [hk, hkv, hf1, known, wt0, hr, Nat.not_lt.mpr wide, guard, failure, Alternative.failure]

/-- Appending a universally failing tail `tail` after any parsed `fields?` prefix causes `fields?`
to fail at every fuel. -/
theorem fields_prefix_append_none (d : Descriptor) (k1 : Nat) (f0 f1 : Fields) (pre tail : Bytes)
    (hpre : fields? (some d) k1 f0 pre = some f1)
    (htail : ∀ k f, fields? (some d) k f tail = none) :
    ∀ fuel, fields? (some d) fuel f0 (pre ++ tail) = none := by
  induction k1 generalizing f0 pre with
  | zero =>
    cases pre with
    | nil => intro fuel; simpa using htail fuel f0
    | cons _ _ => simp [fields?] at hpre
  | succ k1 ih =>
    cases pre with
    | nil => intro fuel; simpa using htail fuel f0
    | cons x xs =>
      intro fuel
      cases fuel with
      | zero => rfl
      | succ fuel' =>
        rw [List.cons_append]
        unfold fields? at hpre ⊢
        cases hv : readVar 5 (x :: xs) with
        | none => simp [hv] at hpre
        | some p =>
          obtain ⟨key, rest⟩ := p
          have hv' : readVar 5 (x :: (xs ++ tail)) = some (key, rest ++ tail) := by
            simpa [List.cons_append] using readVar_append 5 (x :: xs) tail key rest hv
          simp only [hv, hv', Bind.bind, Option.bind] at hpre ⊢
          by_cases hkv : keyValid key = true
          · simp only [hkv, guard, ↓reduceIte, pure] at hpre ⊢
            by_cases hf1 : key / 8 = 1
            · simp only [hf1, ↓reduceIte] at hpre ⊢
              by_cases hwt : key % 8 = 2
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hb : readBlock rest with
                | none => simp [hb] at hpre
                | some pb =>
                  simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                  cases hs : string? pb.1 with
                  | none => simp [hs] at hpre
                  | some host =>
                    simp only [hs] at hpre ⊢
                    exact ih _ pb.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            · simp only [hf1, ↓reduceIte] at hpre ⊢
              by_cases hkn : knownUriNumeric (some d) (key / 8) = true
              · simp only [hkn, ↓reduceIte] at hpre ⊢
                by_cases hwt : key % 8 = 0
                · simp only [hwt, ↓reduceIte] at hpre ⊢
                  cases hr : readVar 5 rest with
                  | none => simp [hr] at hpre
                  | some pn =>
                    simp only [hr, readVar_append 5 rest tail pn.1 pn.2 hr] at hpre ⊢
                    by_cases hlim : pn.1 < 2^32 ∧ pn.1 < limit d key
                    · simp only [hlim.1, hlim.2, decide_true, Option.all_some, Bool.and_self,
                        ↓reduceIte] at hpre ⊢
                      match hf : key / 8 with
                      | 2 | 3 | 4 | 5 =>
                        simp only [hf] at hpre ⊢
                        exact ih _ pn.2 hpre fuel'
                      | 0 | 1 | _ + 6 => simp [hf] at hpre
                    · simp [hlim] at hpre
                · simp [hwt, failure, Alternative.failure] at hpre
              · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
                cases hsk : skipFieldValue (key / 8) (key % 8) rest with
                | none => simp [hsk] at hpre
                | some after =>
                  simp only [hsk, skipFieldValue_append (key / 8) (key % 8) rest tail after hsk]
                    at hpre ⊢
                  exact ih f0 after hpre fuel'
          · simp [hkv, guard, failure, Alternative.failure] at hpre

/-- Universal `UUri` width-rejection theorem (`req~uri-data-model-proto-read-width-type-id~2`,
`req~uri-data-model-proto-read-width-instance-id~2`,
`req~uri-data-model-proto-read-width-version-major~2` and
`req~uri-data-model-proto-read-width-resource-id~2`): any over-width numeric occurrence for any
known field of `d` after any valid prefix `pre` and before any arbitrary suffix `suf` (including
a later valid overwrite) fails `fields?` at every fuel and fails `uri? d`. -/
theorem fields_rejects_overwidth (d : Descriptor) (k1 : Nat) (f0 f1 : Fields)
    (pre occ suf rest after : Bytes) (key n : Nat)
    (hpre : fields? (some d) k1 f0 pre = some f1)
    (hk : readVar 5 occ = some (key, rest))
    (known : knownUriNumeric (some d) (key / 8) = true) (wt0 : key % 8 = 0)
    (hr : readVar 5 rest = some (n, after)) (wide : limit d key ≤ n) :
    ∀ fuel, fields? (some d) fuel f0 (pre ++ occ ++ suf) = none := by
  rw [List.append_assoc]
  apply fields_prefix_append_none d k1 f0 f1 pre (occ ++ suf) hpre
  intro k f
  exact width_at_cursor_any_key d k f (occ ++ suf) (rest ++ suf) (after ++ suf) key n
    (readVar_append 5 occ suf key rest hk) known wt0 (readVar_append 5 rest suf n after hr) wide

/-- Appending a universally failing tail `tail` after any parsed `readAttributes` prefix causes
`readAttributes` to fail at every fuel. -/
theorem readAttributes_prefix_append_none (d : Descriptor) (k1 : Nat) (a0 a1 : WireAttributes)
    (pre tail : Bytes) (hpre : readAttributes d k1 a0 pre = some a1)
    (htail : ∀ k a, readAttributes d k a tail = none) :
    ∀ fuel, readAttributes d fuel a0 (pre ++ tail) = none := by
  induction k1 generalizing a0 pre with
  | zero =>
    cases pre with
    | nil => intro fuel; simpa using htail fuel a0
    | cons _ _ => simp [readAttributes] at hpre
  | succ k1 ih =>
    cases pre with
    | nil => intro fuel; simpa using htail fuel a0
    | cons x xs =>
      intro fuel
      cases fuel with
      | zero => rfl
      | succ fuel' =>
        rw [List.cons_append]
        unfold readAttributes at hpre ⊢
        cases hv : readVar 5 (x :: xs) with
        | none => simp [hv] at hpre
        | some p =>
          obtain ⟨key, rest⟩ := p
          have hv' : readVar 5 (x :: (xs ++ tail)) = some (key, rest ++ tail) := by
            simpa [List.cons_append] using readVar_append 5 (x :: xs) tail key rest hv
          simp only [hv, hv', Bind.bind, Option.bind] at hpre ⊢
          by_cases hkv : keyValid key = true
          · simp only [hkv, guard, ↓reduceIte, pure] at hpre ⊢
            match hfield : key / 8 with
            | 1 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 2
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hb : readBlock rest with
                | none => simp [hb] at hpre
                | some pb =>
                  simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                  cases hw : readWords pb.1.length (a0.id.getD ⟨0, 0⟩) pb.1 with
                  | none => simp [hw] at hpre
                  | some id' =>
                    simp only [hw] at hpre ⊢
                    exact ih _ pb.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 2 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 0
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hu : readU64 rest with
                | none => simp [hu] at hpre
                | some pu =>
                  simp only [hu, readU64_append rest tail pu.1 pu.2 hu] at hpre ⊢
                  cases hi : int32? pu.1 with
                  | none => simp [hi] at hpre
                  | some kd =>
                    simp only [hi] at hpre ⊢
                    exact ih _ pu.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 3 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 2
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hb : readBlock rest with
                | none => simp [hb] at hpre
                | some pb =>
                  simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                  cases hf : fields? (some d) pb.1.length (a0.source.getD {}) pb.1 with
                  | none => simp [hf] at hpre
                  | some f' =>
                    simp only [hf] at hpre ⊢
                    exact ih _ pb.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 4 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 2
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hb : readBlock rest with
                | none => simp [hb] at hpre
                | some pb =>
                  simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                  cases hf : fields? (some d) pb.1.length (a0.sink.getD {}) pb.1 with
                  | none => simp [hf] at hpre
                  | some f' =>
                    simp only [hf] at hpre ⊢
                    exact ih _ pb.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 5 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 0
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hu : readU64 rest with
                | none => simp [hu] at hpre
                | some pu =>
                  simp only [hu, readU64_append rest tail pu.1 pu.2 hu] at hpre ⊢
                  cases hi : int32? pu.1 with
                  | none => simp [hi] at hpre
                  | some pr =>
                    simp only [hi] at hpre ⊢
                    exact ih _ pu.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 6 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 0
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hr : readVar 5 rest with
                | none => simp [hr] at hpre
                | some pn =>
                  simp only [hr, readVar_append 5 rest tail pn.1 pn.2 hr] at hpre ⊢
                  split at hpre
                  · rename_i hlt
                    simp only [hlt, ↓reduceDIte]
                    exact ih _ pn.2 hpre fuel'
                  · cases hpre
              · simp [hwt, failure, Alternative.failure] at hpre
            | 7 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 0
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hr : readVar 5 rest with
                | none => simp [hr] at hpre
                | some pn =>
                  simp only [hr, readVar_append 5 rest tail pn.1 pn.2 hr] at hpre ⊢
                  split at hpre
                  · rename_i hlt
                    simp only [hlt, ↓reduceDIte]
                    exact ih _ pn.2 hpre fuel'
                  · cases hpre
              · simp [hwt, failure, Alternative.failure] at hpre
            | 8 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 0
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hu : readU64 rest with
                | none => simp [hu] at hpre
                | some pu =>
                  simp only [hu, readU64_append rest tail pu.1 pu.2 hu] at hpre ⊢
                  cases hi : int32? pu.1 with
                  | none => simp [hi] at hpre
                  | some c =>
                    simp only [hi] at hpre ⊢
                    exact ih _ pu.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 9 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 2
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hb : readBlock rest with
                | none => simp [hb] at hpre
                | some pb =>
                  simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                  cases hw : readWords pb.1.length (a0.requestId.getD ⟨0, 0⟩) pb.1 with
                  | none => simp [hw] at hpre
                  | some rid =>
                    simp only [hw] at hpre ⊢
                    exact ih _ pb.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 10 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 2
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hb : readBlock rest with
                | none => simp [hb] at hpre
                | some pb =>
                  simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                  cases hs : string? pb.1 with
                  | none => simp [hs] at hpre
                  | some tok =>
                    simp only [hs] at hpre ⊢
                    exact ih _ pb.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 11 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 2
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hb : readBlock rest with
                | none => simp [hb] at hpre
                | some pb =>
                  simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                  cases hs : string? pb.1 with
                  | none => simp [hs] at hpre
                  | some tr =>
                    simp only [hs] at hpre ⊢
                    exact ih _ pb.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            | 12 =>
              simp only [hfield] at hpre
              by_cases hwt : key % 8 = 0
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hr : readVar 5 rest with
                | none => simp [hr] at hpre
                | some pn =>
                  simp only [hr, readVar_append 5 rest tail pn.1 pn.2 hr] at hpre ⊢
                  split at hpre
                  · rename_i hlt
                    simp only [hlt, ↓reduceDIte]
                    exact ih _ pn.2 hpre fuel'
                  · cases hpre
              · simp [hwt, failure, Alternative.failure] at hpre
            | 0 =>
              simp only [hfield] at hpre ⊢
              cases hsk : skipFieldValue 0 (key % 8) rest with
              | none => simp [hsk] at hpre
              | some after =>
                simp only [hsk, skipFieldValue_append 0 (key % 8) rest tail after hsk] at hpre ⊢
                exact ih a0 after hpre fuel'
            | m + 13 =>
              simp only [hfield] at hpre ⊢
              cases hsk : skipFieldValue (m + 13) (key % 8) rest with
              | none => simp [hsk] at hpre
              | some after =>
                simp only [hsk, skipFieldValue_append (m + 13) (key % 8) rest tail after hsk]
                  at hpre ⊢
                exact ih a0 after hpre fuel'
          · simp [hkv, guard, failure, Alternative.failure] at hpre

/-- Any over-width `payload_encoding_id` occurrence (field 12, wire type 0, `65536 ≤ n`) fails
`readAttributes` at the cursor for every fuel, accumulator and trailing bytes. -/
theorem readAttributes_cursor_overwidth_encoding (d : Descriptor) (fuel : Nat) (a : WireAttributes)
    (bs rest after : Bytes) (key n : Nat) (hk : readVar 5 bs = some (key, rest))
    (hf : key / 8 = 12) (hwt : key % 8 = 0) (hr : readVar 5 rest = some (n, after))
    (wide : 65536 ≤ n) : readAttributes d fuel a bs = none := by
  cases bs with
  | nil => simp [readVar] at hk
  | cons x xs =>
    cases fuel with
    | zero => rfl
    | succ k =>
      have hkv : keyValid key = true := by
        simp [keyValid, maxField, hf]
      rw [readAttributes]
      simp [hk, hkv, hf, hwt, hr, Nat.not_lt.mpr wide, guard]

/-- Any nested `source` (field 3, wire type 2) or `sink` (field 4, wire type 2) `UUri` submessage
frame — regardless of key or length varint encoding or trailing bytes — whose decoded body `ubs`
fails `fields?` for every accumulator fails `readAttributes` at the cursor for every fuel. -/
theorem readAttributes_cursor_bad_endpoint (d : Descriptor) (fuel : Nat) (a : WireAttributes)
    (bs rest ubs after : Bytes) (epKey : Nat)
    (hk : readVar 5 bs = some (epKey, rest))
    (hf : epKey / 8 = 3 ∨ epKey / 8 = 4) (hwt : epKey % 8 = 2)
    (hb : readBlock rest = some (ubs, after))
    (hbad : ∀ f, fields? (some d) ubs.length f ubs = none) :
    readAttributes d fuel a bs = none := by
  cases bs with
  | nil => simp [readVar] at hk
  | cons x xs =>
    cases fuel with
    | zero => rfl
    | succ k =>
      have hkv : keyValid epKey = true := by
        rcases hf with h3 | h4
        · simp [keyValid, maxField, h3]
        · simp [keyValid, maxField, h4]
      rw [readAttributes]
      rcases hf with h3 | h4
      · simp [hk, hkv, h3, hwt, hb, hbad, guard]
      · simp [hk, hkv, h4, hwt, hb, hbad, guard]

/-- Writer-form corollary of `readAttributes_cursor_bad_endpoint` for canonical `block epTag`. -/
theorem readAttributes_cursor_bad_endpoint_block (d : Descriptor) (fuel : Nat)
    (a : WireAttributes) (epTag : UInt8) (hep : epTag = 26 ∨ epTag = 34) (ubs suf : Bytes)
    (hlen : ubs.length < 2^31) (hbad : ∀ f, fields? (some d) ubs.length f ubs = none) :
    readAttributes d fuel a (block epTag ubs ++ suf) = none := by
  have hrb := readBlock_inverse ubs suf hlen
  rw [List.append_assoc] at hrb
  rcases hep with rfl | rfl
  · exact readAttributes_cursor_bad_endpoint d fuel a (block 26 ubs ++ suf)
      (varint 5 ubs.length ++ (ubs ++ suf)) ubs suf 26
      (by simp [block, readVar, List.append_assoc]) (Or.inl rfl) rfl hrb hbad
  · exact readAttributes_cursor_bad_endpoint d fuel a (block 34 ubs ++ suf)
      (varint 5 ubs.length ++ (ubs ++ suf)) ubs suf 34
      (by simp [block, readVar, List.append_assoc]) (Or.inr rfl) rfl hrb hbad

/-- Universal `readAttributes` rejection of an over-width `payload_encoding_id` occurrence
(`req~uattributes-data-model-proto-read-width~2`) after any valid prefix `aPre` and before any
suffix `aSuf` (including a later valid tag-12 overwrite). -/
theorem readAttributes_rejects_overwidth_encoding (d : Descriptor) (k1 : Nat)
    (a0 a1 : WireAttributes) (aPre encOcc aSuf rest after : Bytes) (key n : Nat)
    (hpre : readAttributes d k1 a0 aPre = some a1)
    (hk : readVar 5 encOcc = some (key, rest)) (hf : key / 8 = 12) (hwt : key % 8 = 0)
    (hr : readVar 5 rest = some (n, after)) (wide : 65536 ≤ n) :
    ∀ fuel, readAttributes d fuel a0 (aPre ++ encOcc ++ aSuf) = none := by
  rw [List.append_assoc]
  apply readAttributes_prefix_append_none d k1 a0 a1 aPre (encOcc ++ aSuf) hpre
  intro k a
  exact readAttributes_cursor_overwidth_encoding d k a (encOcc ++ aSuf) (rest ++ aSuf)
    (after ++ aSuf) key n (readVar_append 5 encOcc aSuf key rest hk) hf hwt
    (readVar_append 5 rest aSuf n after hr) wide

/-- Universal `readAttributes` rejection of an over-width nested `UUri` numeric occurrence in
either `source` (field 3, wire type 2) or `sink` (field 4, wire type 2) — under any decoded key
and length varint encodings — after any valid prefixes `aPre`, `uPre` and before any arbitrary
trailing bytes `uSuf`, `epAfter`, `aSuf` (including later valid overwrites). -/
theorem readAttributes_rejects_overwidth_endpoint (d : Descriptor) (k1 : Nat)
    (a0 a1 : WireAttributes) (aPre epOcc aSuf epRest epAfter uPre uOcc uSuf uRest uAfter : Bytes)
    (epKey uKey n : Nat)
    (hpre : readAttributes d k1 a0 aPre = some a1)
    (hepk : readVar 5 epOcc = some (epKey, epRest))
    (hepf : epKey / 8 = 3 ∨ epKey / 8 = 4) (hepwt : epKey % 8 = 2)
    (hepb : readBlock epRest = some (uPre ++ uOcc ++ uSuf, epAfter))
    (hupre : ∀ f, ∃ k f', fields? (some d) k f uPre = some f')
    (hk : readVar 5 uOcc = some (uKey, uRest))
    (known : knownUriNumeric (some d) (uKey / 8) = true) (wt0 : uKey % 8 = 0)
    (hr : readVar 5 uRest = some (n, uAfter)) (wide : limit d uKey ≤ n) :
    ∀ fuel, readAttributes d fuel a0 (aPre ++ epOcc ++ aSuf) = none := by
  rw [List.append_assoc]
  apply readAttributes_prefix_append_none d k1 a0 a1 aPre (epOcc ++ aSuf) hpre
  intro k a
  apply readAttributes_cursor_bad_endpoint d k a (epOcc ++ aSuf) (epRest ++ aSuf)
    (uPre ++ uOcc ++ uSuf) (epAfter ++ aSuf) epKey
    (readVar_append 5 epOcc aSuf epKey epRest hepk) hepf hepwt
    (readBlock_append epRest aSuf (uPre ++ uOcc ++ uSuf) epAfter hepb)
  intro f
  obtain ⟨ku, f', hfu⟩ := hupre f
  exact fields_rejects_overwidth d ku f f' uPre uOcc uSuf uRest uAfter uKey n hfu hk known wt0 hr
    wide _

/-- Writer-form corollary of `readAttributes_rejects_overwidth_endpoint` for canonical
`block epTag`. -/
theorem readAttributes_rejects_overwidth_endpoint_block (d : Descriptor) (k1 : Nat)
    (a0 a1 : WireAttributes) (epTag : UInt8) (hep : epTag = 26 ∨ epTag = 34)
    (aPre aSuf uPre uOcc uSuf rest after : Bytes) (key n : Nat)
    (hpre : readAttributes d k1 a0 aPre = some a1)
    (hupre : ∀ f, ∃ k f', fields? (some d) k f uPre = some f')
    (hk : readVar 5 uOcc = some (key, rest))
    (known : knownUriNumeric (some d) (key / 8) = true) (wt0 : key % 8 = 0)
    (hr : readVar 5 rest = some (n, after)) (wide : limit d key ≤ n)
    (hlen : (uPre ++ uOcc ++ uSuf).length < 2^31) :
    ∀ fuel,
      readAttributes d fuel a0 (aPre ++ block epTag (uPre ++ uOcc ++ uSuf) ++ aSuf) = none := by
  have hrb := readBlock_inverse (uPre ++ uOcc ++ uSuf) [] hlen
  simp only [List.append_nil] at hrb
  rcases hep with rfl | rfl
  · exact readAttributes_rejects_overwidth_endpoint d k1 a0 a1 aPre
      (block 26 (uPre ++ uOcc ++ uSuf)) aSuf
      (varint 5 (uPre ++ uOcc ++ uSuf).length ++ (uPre ++ uOcc ++ uSuf)) []
      uPre uOcc uSuf rest after 26 key n hpre
      (by simp [block, readVar]) (Or.inl rfl) rfl hrb hupre hk known wt0 hr wide
  · exact readAttributes_rejects_overwidth_endpoint d k1 a0 a1 aPre
      (block 34 (uPre ++ uOcc ++ uSuf)) aSuf
      (varint 5 (uPre ++ uOcc ++ uSuf).length ++ (uPre ++ uOcc ++ uSuf)) []
      uPre uOcc uSuf rest after 34 key n hpre
      (by simp [block, readVar]) (Or.inr rfl) rfl hrb hupre hk known wt0 hr wide

/-- Appending a universally failing tail `tail` after any parsed `readMessage` prefix causes
`readMessage` to fail at every fuel. -/
theorem readMessage_prefix_append_none (d : Descriptor) (k1 : Nat)
    (acc0 acc1 : WireAttributes × Option Bytes) (pre tail : Bytes)
    (hpre : readMessage d k1 acc0 pre = some acc1)
    (htail : ∀ k acc, readMessage d k acc tail = none) :
    ∀ fuel, readMessage d fuel acc0 (pre ++ tail) = none := by
  induction k1 generalizing acc0 pre with
  | zero =>
    cases pre with
    | nil => intro fuel; simpa using htail fuel acc0
    | cons _ _ => simp [readMessage] at hpre
  | succ k1 ih =>
    cases pre with
    | nil => intro fuel; simpa using htail fuel acc0
    | cons x xs =>
      intro fuel
      cases fuel with
      | zero => rfl
      | succ fuel' =>
        obtain ⟨attrs, pay⟩ := acc0
        rw [List.cons_append]
        unfold readMessage at hpre ⊢
        cases hv : readVar 5 (x :: xs) with
        | none => simp [hv] at hpre
        | some p =>
          obtain ⟨key, rest⟩ := p
          have hv' : readVar 5 (x :: (xs ++ tail)) = some (key, rest ++ tail) := by
            simpa [List.cons_append] using readVar_append 5 (x :: xs) tail key rest hv
          simp only [hv, hv', Bind.bind, Option.bind] at hpre ⊢
          by_cases hkv : keyValid key = true
          · simp only [hkv, guard, ↓reduceIte, pure] at hpre ⊢
            by_cases hf1 : key / 8 = 1
            · simp only [hf1, ↓reduceIte] at hpre ⊢
              by_cases hwt : key % 8 = 2
              · simp only [hwt, ↓reduceIte] at hpre ⊢
                cases hb : readBlock rest with
                | none => simp [hb] at hpre
                | some pb =>
                  simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                  cases ha : readAttributes d pb.1.length attrs pb.1 with
                  | none => simp [ha] at hpre
                  | some attrs' =>
                    simp only [ha] at hpre ⊢
                    exact ih (attrs', pay) pb.2 hpre fuel'
              · simp [hwt, failure, Alternative.failure] at hpre
            · simp only [hf1, ↓reduceIte] at hpre ⊢
              by_cases hf2 : key / 8 = 2
              · simp only [hf2, ↓reduceIte] at hpre ⊢
                by_cases hwt : key % 8 = 2
                · simp only [hwt, ↓reduceIte] at hpre ⊢
                  cases hb : readBlock rest with
                  | none => simp [hb] at hpre
                  | some pb =>
                    simp only [hb, readBlock_append rest tail pb.1 pb.2 hb] at hpre ⊢
                    exact ih (attrs, some pb.1) pb.2 hpre fuel'
                · simp [hwt, failure, Alternative.failure] at hpre
              · simp only [hf2, ↓reduceIte] at hpre ⊢
                cases hsk : skipFieldValue (key / 8) (key % 8) rest with
                | none => simp [hsk] at hpre
                | some after =>
                  simp only [hsk, skipFieldValue_append (key / 8) (key % 8) rest tail after hsk]
                    at hpre ⊢
                  exact ih (attrs, pay) after hpre fuel'
          · simp [hkv, guard, failure, Alternative.failure] at hpre

/-- Any field-1 (`attributes`, field 1, wire type 2) frame — regardless of key or length varint
encoding or trailing bytes — whose decoded body `abs` fails `readAttributes` for every accumulator
fails `readMessage` at the cursor for every fuel. -/
theorem readMessage_cursor_bad_attr_block (d : Descriptor) (fuel : Nat)
    (acc : WireAttributes × Option Bytes) (bs rest abs after : Bytes) (mKey : Nat)
    (hk : readVar 5 bs = some (mKey, rest))
    (hf : mKey / 8 = 1) (hwt : mKey % 8 = 2)
    (hb : readBlock rest = some (abs, after))
    (hbad : ∀ a, readAttributes d abs.length a abs = none) :
    readMessage d fuel acc bs = none := by
  cases bs with
  | nil => simp [readVar] at hk
  | cons x xs =>
    cases fuel with
    | zero => rfl
    | succ k =>
      obtain ⟨attrs, pay⟩ := acc
      have hkv : keyValid mKey = true := by simp [keyValid, maxField, hf]
      rw [readMessage]
      simp [hk, hkv, hf, hwt, hb, hbad, guard]

/-- Writer-form corollary of `readMessage_cursor_bad_attr_block` for canonical `block 10`. -/
theorem readMessage_cursor_bad_attr_block_writer (d : Descriptor) (fuel : Nat)
    (acc : WireAttributes × Option Bytes) (abs suf : Bytes) (hlen : abs.length < 2^31)
    (hbad : ∀ a, readAttributes d abs.length a abs = none) :
    readMessage d fuel acc (block 10 abs ++ suf) = none := by
  have hrb := readBlock_inverse abs suf hlen
  rw [List.append_assoc] at hrb
  exact readMessage_cursor_bad_attr_block d fuel acc (block 10 abs ++ suf)
    (varint 5 abs.length ++ (abs ++ suf)) abs suf 10
    (by simp [block, readVar, List.append_assoc]) rfl rfl hrb hbad

/-- Universal enclosing `umessage?` rejection of any decoded over-width `payload_encoding_id`
occurrence (`req~uattributes-data-model-proto-read-width~2`) inside any decoded field-1
(`attributes`) frame — under arbitrary valid key and length varint encodings — across any valid
preceding message bytes `mPre`, any valid attribute prefix `aPre`, and any arbitrary trailing bytes
`aSuf`, `mAfter`, `mSuf` (including later valid overwrites). -/
theorem umessage_rejects_overwidth_encoding (d : Descriptor) (km : Nat)
    (acc1 : WireAttributes × Option Bytes)
    (mPre mOcc mSuf mRest mAfter aPre encOcc aSuf rest after : Bytes)
    (mKey key n : Nat)
    (hmpre : readMessage d km ({}, none) mPre = some acc1)
    (hmk : readVar 5 mOcc = some (mKey, mRest))
    (hmf : mKey / 8 = 1) (hmwt : mKey % 8 = 2)
    (hmb : readBlock mRest = some (aPre ++ encOcc ++ aSuf, mAfter))
    (hapre : ∀ a, ∃ ka a', readAttributes d ka a aPre = some a')
    (hk : readVar 5 encOcc = some (key, rest)) (hf : key / 8 = 12) (hwt : key % 8 = 0)
    (hr : readVar 5 rest = some (n, after)) (wide : 65536 ≤ n) :
    umessage? d (mPre ++ mOcc ++ mSuf) = none := by
  have hrm : readMessage d (mPre ++ mOcc ++ mSuf).length ({}, none)
      (mPre ++ mOcc ++ mSuf) = none := by
    rw [List.append_assoc]
    apply readMessage_prefix_append_none d km ({}, none) acc1 mPre (mOcc ++ mSuf) hmpre
    intro k acc
    apply readMessage_cursor_bad_attr_block d k acc (mOcc ++ mSuf) (mRest ++ mSuf)
      (aPre ++ encOcc ++ aSuf) (mAfter ++ mSuf) mKey
      (readVar_append 5 mOcc mSuf mKey mRest hmk) hmf hmwt
      (readBlock_append mRest mSuf (aPre ++ encOcc ++ aSuf) mAfter hmb)
    intro a
    obtain ⟨ka, a', ha⟩ := hapre a
    exact readAttributes_rejects_overwidth_encoding d ka a a' aPre encOcc aSuf rest after key n
      ha hk hf hwt hr wide _
  unfold umessage?
  rw [hrm]
  rfl

/-- Writer-form corollary of `umessage_rejects_overwidth_encoding` for canonical `block 10`. -/
theorem umessage_rejects_overwidth_encoding_block (d : Descriptor) (km : Nat)
    (acc1 : WireAttributes × Option Bytes) (mPre aPre encOcc aSuf mSuf rest after : Bytes)
    (key n : Nat)
    (hmpre : readMessage d km ({}, none) mPre = some acc1)
    (hapre : ∀ a, ∃ ka a', readAttributes d ka a aPre = some a')
    (hk : readVar 5 encOcc = some (key, rest)) (hf : key / 8 = 12) (hwt : key % 8 = 0)
    (hr : readVar 5 rest = some (n, after)) (wide : 65536 ≤ n)
    (hlen : (aPre ++ encOcc ++ aSuf).length < 2^31) :
    umessage? d (mPre ++ block 10 (aPre ++ encOcc ++ aSuf) ++ mSuf) = none := by
  have hrb := readBlock_inverse (aPre ++ encOcc ++ aSuf) [] hlen
  simp only [List.append_nil] at hrb
  exact umessage_rejects_overwidth_encoding d km acc1 mPre
    (block 10 (aPre ++ encOcc ++ aSuf)) mSuf
    (varint 5 (aPre ++ encOcc ++ aSuf).length ++ (aPre ++ encOcc ++ aSuf)) []
    aPre encOcc aSuf rest after 10 key n hmpre (by simp [block, readVar]) rfl rfl hrb
    hapre hk hf hwt hr wide

/-- Universal enclosing `umessage?` rejection of any decoded over-width nested `UUri` numeric
occurrence in either `source` (field 3, wire type 2) or `sink` (field 4, wire type 2) inside any
decoded field-1 (`attributes`) frame — under arbitrary valid enclosing and inner key/length varint
encodings — across all known numeric fields of `d`, any valid surrounding prefixes `mPre`, `aPre`,
`uPre`, and any arbitrary trailing bytes `uSuf`, `epAfter`, `aSuf`, `mAfter`, `mSuf` (including
later valid overwrites). -/
theorem umessage_rejects_overwidth_endpoint (d : Descriptor) (km : Nat)
    (acc1 : WireAttributes × Option Bytes)
    (mPre mOcc mSuf mRest mAfter aPre epOcc aSuf epRest epAfter
      uPre uOcc uSuf uRest uAfter : Bytes)
    (mKey epKey uKey n : Nat)
    (hmpre : readMessage d km ({}, none) mPre = some acc1)
    (hmk : readVar 5 mOcc = some (mKey, mRest))
    (hmf : mKey / 8 = 1) (hmwt : mKey % 8 = 2)
    (hmb : readBlock mRest = some (aPre ++ epOcc ++ aSuf, mAfter))
    (hapre : ∀ a, ∃ ka a', readAttributes d ka a aPre = some a')
    (hepk : readVar 5 epOcc = some (epKey, epRest))
    (hepf : epKey / 8 = 3 ∨ epKey / 8 = 4) (hepwt : epKey % 8 = 2)
    (hepb : readBlock epRest = some (uPre ++ uOcc ++ uSuf, epAfter))
    (hupre : ∀ f, ∃ ku f', fields? (some d) ku f uPre = some f')
    (hk : readVar 5 uOcc = some (uKey, uRest))
    (known : knownUriNumeric (some d) (uKey / 8) = true) (wt0 : uKey % 8 = 0)
    (hr : readVar 5 uRest = some (n, uAfter)) (wide : limit d uKey ≤ n) :
    umessage? d (mPre ++ mOcc ++ mSuf) = none := by
  have hrm : readMessage d (mPre ++ mOcc ++ mSuf).length ({}, none)
      (mPre ++ mOcc ++ mSuf) = none := by
    rw [List.append_assoc]
    apply readMessage_prefix_append_none d km ({}, none) acc1 mPre (mOcc ++ mSuf) hmpre
    intro k acc
    apply readMessage_cursor_bad_attr_block d k acc (mOcc ++ mSuf) (mRest ++ mSuf)
      (aPre ++ epOcc ++ aSuf) (mAfter ++ mSuf) mKey
      (readVar_append 5 mOcc mSuf mKey mRest hmk) hmf hmwt
      (readBlock_append mRest mSuf (aPre ++ epOcc ++ aSuf) mAfter hmb)
    intro a
    obtain ⟨ka, a', ha⟩ := hapre a
    exact readAttributes_rejects_overwidth_endpoint d ka a a' aPre epOcc aSuf epRest epAfter
      uPre uOcc uSuf uRest uAfter epKey uKey n ha hepk hepf hepwt hepb hupre hk known wt0 hr wide _
  unfold umessage?
  rw [hrm]
  rfl

/-- Writer-form corollary of `umessage_rejects_overwidth_endpoint` for canonical `block 10` and
`block epTag`. -/
theorem umessage_rejects_overwidth_endpoint_block (d : Descriptor) (km : Nat)
    (acc1 : WireAttributes × Option Bytes) (epTag : UInt8) (hep : epTag = 26 ∨ epTag = 34)
    (mPre aPre aSuf uPre uOcc uSuf mSuf rest after : Bytes) (key n : Nat)
    (hmpre : readMessage d km ({}, none) mPre = some acc1)
    (hapre : ∀ a, ∃ ka a', readAttributes d ka a aPre = some a')
    (hupre : ∀ f, ∃ ku f', fields? (some d) ku f uPre = some f')
    (hk : readVar 5 uOcc = some (key, rest))
    (known : knownUriNumeric (some d) (key / 8) = true) (wt0 : key % 8 = 0)
    (hr : readVar 5 rest = some (n, after)) (wide : limit d key ≤ n)
    (hulen : (uPre ++ uOcc ++ uSuf).length < 2^31)
    (halen : (aPre ++ block epTag (uPre ++ uOcc ++ uSuf) ++ aSuf).length < 2^31) :
    umessage? d
      (mPre ++ block 10 (aPre ++ block epTag (uPre ++ uOcc ++ uSuf) ++ aSuf) ++ mSuf) = none := by
  have hmrb := readBlock_inverse (aPre ++ block epTag (uPre ++ uOcc ++ uSuf) ++ aSuf) [] halen
  have hurb := readBlock_inverse (uPre ++ uOcc ++ uSuf) [] hulen
  simp only [List.append_nil] at hmrb hurb
  rcases hep with rfl | rfl
  · exact umessage_rejects_overwidth_endpoint d km acc1 mPre
      (block 10 (aPre ++ block 26 (uPre ++ uOcc ++ uSuf) ++ aSuf)) mSuf
      (varint 5 (aPre ++ block 26 (uPre ++ uOcc ++ uSuf) ++ aSuf).length ++
        (aPre ++ block 26 (uPre ++ uOcc ++ uSuf) ++ aSuf)) []
      aPre (block 26 (uPre ++ uOcc ++ uSuf)) aSuf
      (varint 5 (uPre ++ uOcc ++ uSuf).length ++ (uPre ++ uOcc ++ uSuf)) []
      uPre uOcc uSuf rest after 10 26 key n hmpre (by simp [block, readVar]) rfl rfl hmrb
      hapre (by simp [block, readVar]) (Or.inl rfl) rfl hurb hupre hk known wt0 hr wide
  · exact umessage_rejects_overwidth_endpoint d km acc1 mPre
      (block 10 (aPre ++ block 34 (uPre ++ uOcc ++ uSuf) ++ aSuf)) mSuf
      (varint 5 (aPre ++ block 34 (uPre ++ uOcc ++ uSuf) ++ aSuf).length ++
        (aPre ++ block 34 (uPre ++ uOcc ++ uSuf) ++ aSuf)) []
      aPre (block 34 (uPre ++ uOcc ++ uSuf)) aSuf
      (varint 5 (uPre ++ uOcc ++ uSuf).length ++ (uPre ++ uOcc ++ uSuf)) []
      uPre uOcc uSuf rest after 10 34 key n hmpre (by simp [block, readVar]) rfl rfl hmrb
      hapre (by simp [block, readVar]) (Or.inr rfl) rfl hurb hupre hk known wt0 hr wide

/-- Fragment-list corollary with NO validity premise on surrounding fragments and NO restriction to
minimal `block 10` encodings: concatenating any sequence of decoded field-1 (`attributes`) frames
`preFrames` (each decoding via `readVar 5` to field 1, wire type 2, and `readBlock` consuming that
frame) before a decoded field-1 frame `badFrame` whose body `badAttr` fails `readAttributes` for
every accumulator, followed by arbitrary bytes `suf` (including later valid overwrites), causes
`umessage? d` to fail. -/
theorem umessage_fragments_reject_bad_attr (d : Descriptor) (preFrames : List Bytes)
    (badFrame badRest badAttr badAfter suf : Bytes) (badKey : Nat)
    (hpre : ∀ frame ∈ preFrames, ∃ key rest body,
      readVar 5 frame = some (key, rest) ∧ key / 8 = 1 ∧ key % 8 = 2 ∧
      readBlock rest = some (body, []))
    (hbk : readVar 5 badFrame = some (badKey, badRest))
    (hbf : badKey / 8 = 1) (hbwt : badKey % 8 = 2)
    (hbb : readBlock badRest = some (badAttr, badAfter))
    (hbad : ∀ a, readAttributes d badAttr.length a badAttr = none) :
    umessage? d (preFrames.flatten ++ badFrame ++ suf) = none := by
  have hstep : ∀ (fs : List Bytes) (tail : Bytes) (fuel : Nat)
      (acc : WireAttributes × Option Bytes),
      (∀ frame ∈ fs, ∃ key rest body,
        readVar 5 frame = some (key, rest) ∧ key / 8 = 1 ∧ key % 8 = 2 ∧
        readBlock rest = some (body, [])) →
      (∀ k acc', readMessage d k acc' tail = none) →
      readMessage d fuel acc (fs.flatten ++ tail) = none := by
    intro fs tail fuel acc hfl htail
    induction fs generalizing fuel acc with
    | nil => simpa using htail fuel acc
    | cons frame restFs ih =>
      obtain ⟨key, rest, body, hk, hf, hwt, hb⟩ := hfl frame (by simp)
      cases frame with
      | nil => simp [readVar] at hk
      | cons x xs =>
        simp only [List.flatten_cons, List.cons_append, List.append_assoc]
        cases fuel with
        | zero => rfl
        | succ k =>
          obtain ⟨attrs, pay⟩ := acc
          have hkv : keyValid key = true := by simp [keyValid, maxField, hf]
          have hk' : readVar 5 (x :: (xs ++ (restFs.flatten ++ tail))) =
              some (key, rest ++ (restFs.flatten ++ tail)) := by
            simpa [List.cons_append] using
              readVar_append 5 (x :: xs) (restFs.flatten ++ tail) key rest hk
          have hb' : readBlock (rest ++ (restFs.flatten ++ tail)) =
              some (body, restFs.flatten ++ tail) := by
            simpa using readBlock_append rest (restFs.flatten ++ tail) body [] hb
          rw [readMessage]
          simp [hk', hkv, hf, hwt, hb', guard]
          intro attrs' _
          exact ih k (attrs', pay) (fun fr hfr => hfl fr (by simp [hfr]))
  unfold umessage?
  rw [List.append_assoc]
  have hrm := hstep preFrames (badFrame ++ suf)
    (preFrames.flatten ++ (badFrame ++ suf)).length ({}, none) hpre
    (fun k acc => readMessage_cursor_bad_attr_block d k acc (badFrame ++ suf) (badRest ++ suf)
      badAttr (badAfter ++ suf) badKey
      (readVar_append 5 badFrame suf badKey badRest hbk) hbf hbwt
      (readBlock_append badRest suf badAttr badAfter hbb) hbad)
  rw [hrm]
  rfl

/-- Writer-form corollary of `umessage_fragments_reject_bad_attr` for canonical `block 10`
fragments. -/
theorem umessage_fragments_reject_bad_attr_block (d : Descriptor) (preFrags sufFrags : List Bytes)
    (badAttr : Bytes) (hpreLen : ∀ bs ∈ preFrags, bs.length < 2^31)
    (hbadLen : badAttr.length < 2^31)
    (hbad : ∀ a, readAttributes d badAttr.length a badAttr = none) :
    umessage? d
      (preFrags.flatMap (block 10) ++ block 10 badAttr ++ sufFrags.flatMap (block 10)) = none := by
  have hflat : (preFrags.map (block 10)).flatten = preFrags.flatMap (block 10) := by
    rw [List.flatMap_def]
  rw [← hflat]
  have hbadRb := readBlock_inverse badAttr [] hbadLen
  simp only [List.append_nil] at hbadRb
  apply umessage_fragments_reject_bad_attr d (preFrags.map (block 10)) (block 10 badAttr)
    (varint 5 badAttr.length ++ badAttr) badAttr [] (sufFrags.flatMap (block 10)) 10
  · intro frame hmem
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hmem
    have hrb := readBlock_inverse bs [] (hpreLen bs hbs)
    simp only [List.append_nil] at hrb
    exact ⟨10, varint 5 bs.length ++ bs, bs, by simp [block, readVar], rfl, rfl, hrb⟩
  · simp [block, readVar]
  · rfl
  · rfl
  · exact hbadRb
  · exact hbad

-- Check the sink major with values 256 and 1 in either order.
#guard umessage? .current
  (block 10 (block 34 [32, 128, 2]) ++ block 10 (block 34 [32, 1])) = none
#guard umessage? .current
  (block 10 (block 34 [32, 1]) ++ block 10 (block 34 [32, 128, 2])) = none
#guard ([26, 34] : List UInt8).all fun ep =>
  ([(16, 65536), (24, 65536), (32, 256), (40, 65536)] : List (UInt8 × Nat)).all fun (t, cap) =>
    let good := block 10 (block ep (scalar t (cap - 1)))
    let bad := block 10 (block ep (scalar t cap))
    (umessage? .current good).isSome && (umessage? .current (bad ++ good)).isNone &&
      (umessage? .current (good ++ bad)).isNone

-- Non-minimal enclosing keys ([138,0]=10, [154,0]=26, [162,0]=34) and
-- lengths ([132,0]=4, [131,0]=3), extraTag12, extraSink, inner-only non-minimal endpoint frames,
-- in-range controls, and later valid overwrites (both orders).
private def extraTag12 : Bytes := [138, 0, 4, 96, 128, 128, 4, 138, 0, 2, 96, 1]
private def extraSink : Bytes := [138, 0, 6, 162, 0, 3, 32, 128, 2, 138, 0, 5, 162, 0, 2, 32, 1]
private def innerNonMinSink : Bytes := block 10 [162, 0, 3, 32, 128, 2, 162, 0, 2, 32, 1]

#guard readVar 5 [138, 0] = some (10, [])
#guard readVar 5 [154, 0] = some (26, [])
#guard readVar 5 [162, 0] = some (34, [])
#guard readBlock [132, 0, 96, 128, 128, 4] = some ([96, 128, 128, 4], [])
#guard (umessage? .current [138, 0, 4, 96, 255, 255, 3, 138, 0, 2, 96, 1]).isSome
#guard (umessage? .current extraTag12).isNone
#guard (umessage? .current [138, 0, 2, 96, 1, 138, 0, 4, 96, 128, 128, 4]).isNone
#guard (umessage? .current [138, 0, 6, 162, 0, 3, 32, 255, 1, 138, 0, 5, 162, 0, 2, 32, 1]).isSome
#guard (umessage? .current extraSink).isNone
#guard (umessage? .current [138, 0, 5, 162, 0, 2, 32, 1, 138, 0, 6, 162, 0, 3, 32, 128, 2]).isNone
#guard (umessage? .current
  [138, 0, 7, 154, 0, 131, 0, 32, 255, 1, 138, 0, 5, 154, 0, 2, 32, 1]).isSome
#guard (umessage? .current
  [138, 0, 7, 154, 0, 131, 0, 32, 128, 2, 138, 0, 5, 154, 0, 2, 32, 1]).isNone
#guard (umessage? .current (block 10 [162, 0, 3, 32, 255, 1, 162, 0, 2, 32, 1])).isSome
#guard (umessage? .current innerNonMinSink).isNone
#guard (umessage? .current [10, 6, 162, 0, 3, 32, 255, 1, 10, 5, 162, 0, 2, 32, 1]).isSome
#guard (umessage? .current [10, 6, 162, 0, 3, 32, 128, 2, 10, 5, 162, 0, 2, 32, 1]).isNone
#guard (umessage? .current [10, 132, 0, 96, 255, 255, 3, 10, 2, 96, 1]).isSome
#guard (umessage? .current [10, 132, 0, 96, 128, 128, 4, 10, 2, 96, 1]).isNone

/-- Direct theorem instantiation proving the non-minimal enclosing `extraTag12` witness (no byte
`10`) is rejected by `umessage_rejects_overwidth_encoding`. -/
theorem extraTag12_rejected_by_general : umessage? .current extraTag12 = none :=
  umessage_rejects_overwidth_encoding .current 0 ({}, none)
    [] [138, 0, 4, 96, 128, 128, 4] [138, 0, 2, 96, 1] [4, 96, 128, 128, 4] []
    [] [96, 128, 128, 4] [] [128, 128, 4] [] 10 96 65536
    rfl (by decide) rfl rfl (by decide) (fun a => ⟨0, a, rfl⟩)
    (by decide) rfl rfl (by decide) (by decide)

/-- Direct theorem instantiation proving the non-minimal enclosing `extraSink` witness (no byte
`10`) is rejected by `umessage_rejects_overwidth_endpoint`. -/
theorem extraSink_rejected_by_general : umessage? .current extraSink = none :=
  umessage_rejects_overwidth_endpoint .current 0 ({}, none)
    [] [138, 0, 6, 162, 0, 3, 32, 128, 2] [138, 0, 5, 162, 0, 2, 32, 1]
    [6, 162, 0, 3, 32, 128, 2] []
    [] [162, 0, 3, 32, 128, 2] [] [3, 32, 128, 2] []
    [] [32, 128, 2] [] [128, 2] [] 10 34 32 256
    rfl (by decide) rfl rfl (by decide) (fun a => ⟨0, a, rfl⟩)
    (by decide) (Or.inr rfl) rfl (by decide) (fun f => ⟨0, f, rfl⟩)
    (by decide) rfl rfl (by decide) (by decide)

/-- Direct theorem instantiation proving the inner-only non-minimal endpoint witness inside
`block 10` is rejected by `umessage_rejects_overwidth_endpoint`. -/
theorem innerNonMinSink_rejected_by_general : umessage? .current innerNonMinSink = none :=
  umessage_rejects_overwidth_endpoint .current 0 ({}, none)
    [] innerNonMinSink [] [11, 162, 0, 3, 32, 128, 2, 162, 0, 2, 32, 1] []
    [] [162, 0, 3, 32, 128, 2] [162, 0, 2, 32, 1] [3, 32, 128, 2] []
    [] [32, 128, 2] [] [128, 2] [] 10 34 32 256
    rfl (by decide) rfl rfl (by decide) (fun a => ⟨0, a, rfl⟩)
    (by decide) (Or.inr rfl) rfl (by decide) (fun f => ⟨0, f, rfl⟩)
    (by decide) rfl rfl (by decide) (by decide)

/-! ## Lossless wire-decoding to checked-submission boundary

Relocated from `UPProtocol.Thm.Basics.UAttributes` together with the bridges themselves
(`req~uattributes-data-model-proto-read~2`, `req~uattributes-data-model-proto-write~2`,
`req~umessage-data-model-proto-read~1`, `req~umessage-data-model-proto-write~1`). -/

/-- `rawOfDecoded` is a lossless left inverse to `toDecoded` through `decode?`. -/
theorem decode_rawOfDecoded_toDecoded (a : UAttributes) :
    decode? (rawOfDecoded (toDecoded a)) = some a := by
  simpa [rawOfDecoded, toDecoded, encode, rebind] using header_round_trip a

/-- An unknown signed `kind` decoded from protobuf bytes fails checked submission (`sendWireWith`)
with `.invalid`, even under competing contract, domain or runtime failures. -/
theorem sendWire_unknown_kind (policy : TraceExtensionPolicy) (m : WireMessage)
    (early late : Option (RefusalCode × Nat)) (inside : Bool)
    (bad : m.attributes.kind < 0 ∨ 4 < m.attributes.kind) :
    sendWireWith policy m early inside late = .invalid := by
  have hdec : decode? (rawOfDecoded m.attributes) = none := unknown_type _ bad
  simp [sendWireWith, sendRawWith, hdec, sendWith, canSendWith]

/-- Malformed protobuf bytes fail decoding in `sendBytesWith` and stop with `none` before send
validation ever runs (`req~umessage-data-model-proto-read~1`). -/
theorem sendBytes_malformed_stops_before_send (d : Descriptor)
    (policy : TraceExtensionPolicy) (bs : Bytes)
    (early late : Option (RefusalCode × Nat)) (inside : Bool)
    (hbad : umessage? d bs = none) :
    sendBytesWith d policy bs early inside late = none := by
  simp [sendBytesWith, hbad]

/-- End-to-end write -> read -> submission coherence: bytes emitted by `writeMessage?` for a
typed message decode losslessly and yield the exact same `sendWith` decision. -/
theorem sendBytes_writeMessage_eq_send (policy : TraceExtensionPolicy) (a : UAttributes)
    (payload : Option Bytes) (bs : Bytes)
    (early late : Option (RefusalCode × Nat)) (inside : Bool)
    (hw : writeMessage? ⟨toDecoded a, payload⟩ = some bs) :
    sendBytesWith .current policy bs early inside late =
      some (sendWith policy ⟨some a, payload⟩ early inside late) := by
  have hrt := writeMessage_round_trip ⟨toDecoded a, payload⟩ bs hw
  simp [sendBytesWith, hrt, sendWireWith, sendRawWith, decode_rawOfDecoded_toDecoded]


private def samplePub (tr : Option String) : UMessage :=
  { attributes := some {
      kind := .publish
      id := some ⟨0x03E87000, 0x8000000000000001⟩
      source := some ⟨"device1", 1, 1, 1, 0x8001⟩
      traceparent := tr } }

-- Check sending after a valid write, unknown kind refused at send, malformed
-- bytes stopping before send (`none`), and omitted/empty attributes failing validation at send.
#guard (do
  let a ← (samplePub none).attributes
  let bs ← writeMessage? ⟨toDecoded a, none⟩
  sendBytes .current bs none true none) = some (.handed (samplePub none))
#guard (umessage? .current [10, 2, 16, 99]).any (fun m => m.attributes.kind == 99)
#guard sendBytes .current [10, 2, 16, 99] none true none = some .invalid
#guard sendBytes .current [] none true none = some .invalid
#guard sendBytes .current [10, 0] none true none = some .invalid
#guard sendBytes .current (block 10 [96, 128, 128, 4]) none true none = none
#guard sendBytes .current [255] none true none = none


/-- The protobuf `UAttributes` TTL default elision: an implicit-presence `ttl` (field 6, key 48)
of zero writes no field (the protobuf half of `UPProtocol.Basics.ttl_presence_loss`). -/
theorem ttl_default_elided : scalar 48 0 = [] := by decide

/-! ## Registrations with the wire-agnostic hooks -/

/-- Protobuf announces payload encoding identifier `2`. -/
theorem statusCodec_encoding : statusCodec.encoding = 2 ∧ rpcCodec.encoding = 2 := ⟨rfl, rfl⟩

/-- A protobuf message with no fields is zero octets: the registered `encodeEmpty` is the
rendering of the empty field list, and the fieldless example response is the present empty
payload. -/
theorem statusCodec_encodeEmpty :
    statusCodec.encodeEmpty = renderFields [] ∧ rpcCodec.encodeEmpty = [] ∧
    Basics.Rpc.Outcome.empty.bytes rpcCodec = some [] := ⟨rfl, rfl, rfl⟩

/-- The protobuf `UStatus` registration is lawful: every representable status reads back. -/
theorem statusCodec_lawful : statusCodec.Lawful := by
  intro s h
  have ⟨hmsg, hdet⟩ := (statusRepresentable_iff s).mp h
  exact status_round_trip s hmsg hdet

/-- The protobuf example-RPC registration is lawful. -/
theorem rpcCodec_lawful : rpcCodec.Lawful := statusCodec_lawful

/-- The protobuf `reading` response is the `uint32` field 1 (`tag 8`) of its exact value. -/
theorem outcome_bytes_reading (n : Scalar32) :
    (Basics.Rpc.Outcome.reading n).bytes rpcCodec = some (scalar 8 n.val) := rfl

/-- Protobuf instance of `UPProtocol.Basics.Rpc.malformed_detail_refused`: production refuses an
outcome whose detail is not a decodable Any envelope. -/
theorem malformed_detail_refused (m : UMessage) (log : History) (rev t b : Nat)
    (msg : Option String) (ds : List Bytes) (bad : ds.all anyValid = false) :
    Basics.Rpc.produce? rpcCodec m (.offline (some (msg, ds))) log rev t b = none := by
  apply UPProtocol.Basics.Rpc.malformed_detail_refused
  apply Bool.eq_false_iff.mpr
  intro h
  have ⟨_, hdet⟩ := (statusRepresentable_iff _).mp h
  have hall : ds.all anyValid = true :=
    List.all_eq_true.mpr fun d hd => (hdet d hd).1
  rw [hall] at bad
  cases bad

/-- (`req~ustatus-data-model-proto-write~2`,
`dsn~service-error-model-error-status-code~1`), protobuf instance of
`UPProtocol.Basics.Rpc.produced_error_decodes_matching`: checked error responses carry a
`UStatus` payload that decodes via `status?` to the exact emitted `UStatus` whose `code` equals the
outer `commstatus`, and extract cleanly as `.matched` when consumed. -/
theorem produced_error_decodes_matching (req out : UMessage) (q : UAttributes)
    (msg : Option String) (ds : List Bytes) (log log' : History) (rev t b : Nat)
    (hq : req.attributes = some q)
    (h : Basics.Rpc.produce? rpcCodec req (.offline (some (msg, ds))) log rev t b =
      some (out, log')) :
    let expected : UStatus := ⟨ofUCode .unavailable, msg, ds⟩
    out.payload = some (status expected) ∧
    out.payload.bind status? = some expected ∧
    out.attributes.bind (·.commstatus) = some expected.code ∧
    Basics.Rpc.consume statusCodec q out true = some (.failed expected.code (.matched expected)) :=
  UPProtocol.Basics.Rpc.produced_error_decodes_matching rpcCodec rpcCodec_lawful req out q msg ds
    log log' rev t b hq h

/-- `produce?` refuses any offline error message whose UTF-8
byte length is `2^31` or larger before emitting bytes. -/
theorem produce_rejects_oversized_message (req : UMessage) (msg : String)
    (ds : List Bytes) (log : History) (rev t b : Nat) (h : 2^31 ≤ msg.toUTF8.size) :
    Basics.Rpc.produce? rpcCodec req (.offline (some (some msg, ds))) log rev t b = none :=
  UPProtocol.Basics.Rpc.malformed_detail_refused rpcCodec req log rev t b (some msg) ds
    (statusRepresentable_message_overflow (ofUCode .unavailable) msg ds h)

/-- `produce?` refuses any offline error carrying an `Any` detail of `2^31` or more
bytes before emitting bytes. -/
theorem produce_rejects_oversized_detail (req : UMessage) (msg : Option String)
    (d : Bytes) (ds : List Bytes) (log : History) (rev t b : Nat)
    (hmem : d ∈ ds) (hlen : 2^31 ≤ d.length) :
    Basics.Rpc.produce? rpcCodec req (.offline (some (msg, ds))) log rev t b = none :=
  UPProtocol.Basics.Rpc.malformed_detail_refused rpcCodec req log rev t b msg ds
    (statusRepresentable_detail_overflow (ofUCode .unavailable) msg d ds hmem hlen)

/-- Symbolic first-overflow boundary for `Outcome.wellFormed`: UTF-8 length `2^31 - 1` passes while
`2^31` fails. -/
theorem produce_message_length_boundary (okMsg badMsg : String)
    (hok : okMsg.toUTF8.size = 2^31 - 1) (hbad : badMsg.toUTF8.size = 2^31) :
    (Basics.Rpc.Outcome.offline (some (some okMsg, []))).wellFormed rpcCodec = true ∧
    (Basics.Rpc.Outcome.offline (some (some badMsg, []))).wellFormed rpcCodec = false := by
  constructor
  · exact (statusRepresentable_iff _).mpr
      ⟨fun _ hm => by cases hm; omega, by simp⟩
  · exact statusRepresentable_message_overflow _ badMsg [] (by omega)

/-- The aborted-status vector used by the codec-parametric execution diagnostics fixture
(`UPProtocol.Thm.Execution.Rpc`). -/
theorem aborted_status_vector :
    writeStatus? ⟨ofUCode .aborted, none, []⟩ = some [8, 10] ∧
    status? [8, 10] = some ⟨ofUCode .aborted, none, []⟩ := by decide

/-- A malformed `Any` detail is not representable, so a protobuf-bound provider never produces a
diagnostic for it; the raw receive serializer still writes a retained status. -/
theorem malformed_detail_vector :
    statusRepresentable ⟨ofUCode .internal, none, [[0]]⟩ = false ∧
    status ⟨-1, none, [[0]]⟩ ≠ [] := by decide

/-- Consumer-side detail interpretation under the Protobuf `UStatus` registration. -/
private abbrev interpretProto := Basics.Rpc.interpret statusCodec

-- Compare matched and diagnostic-only UStatus
-- classification under the Protobuf registration, across matched, omitted-zero,
-- mismatched canonical, unrecognized positive/negative and malformed controls.
#guard interpretProto (some 14) (some 2) (some [8, 14]) true = .failed 14 (.matched { code := 14 })
#guard interpretProto (some 14) (some 2) (some []) true = .failed 14 (.diagnosticOnly { code := 0 })
#guard interpretProto (some 14) (some 2) (some [8, 3]) true =
  .failed 14 (.diagnosticOnly { code := 3 })
#guard interpretProto (some 99) (some 2) (some []) true = .failed 99 (.diagnosticOnly { code := 0 })
#guard interpretProto (some 99) (some 2) (some [8, 99]) true = .failed 99 (.matched { code := 99 })
#guard interpretProto (some (-17)) (some 2) (some (status { code := -17 })) true =
  .failed (-17) (.matched { code := -17 })
#guard interpretProto (some (-17)) (some 2) (some [8, 14]) true =
  .failed (-17) (.diagnosticOnly { code := 14 })
#guard interpretProto (some 14) (some 2) (some [8]) true = .failed 14 .absent
#guard interpretProto (some 14) (some 2) (some [8, 14]) false = .failed 14 .absent
#guard interpretProto (some 14) (some 3) (some [8, 14]) true = .failed 14 .absent


/-! ## Explicit-default rendering of format-neutral schema fields

Relocated from `UPProtocol.Thm.Execution.Streamer` (formerly `Execution.Proto.uri_decode_basics`,
`Execution.Proto.uri_decode_equiv`, `Execution.Proto.status_decode_basics` and
`Execution.Proto.status_decode_equiv` over the removed `Execution.Proto` writer). The statements
cover the shared layouts `UPProtocol.Basics.uriFields` and `UPProtocol.Basics.statusFields` for
every `UUri` and every canonical status; `UPProtocol.Execution.Uri.fields` and
`UPProtocol.Execution.Status.fields` instantiate them definitionally. -/

/-- Explicit-default scalar field (ten-group key and value). -/
private def xscalar (tag v : Nat) : Bytes := varint 10 (8 * tag) ++ varint 10 v

/-- Explicit-default length-delimited field. -/
private def xblob (tag : Nat) (b : Bytes) : Bytes :=
  varint 10 (8 * tag + 2) ++ varint 10 b.length ++ b

private theorem renderFields_map_bytes (t : Nat) (l : List Bytes) :
    renderFields (l.map (Field.bytes t)) = l.flatMap (xblob t) := by
  induction l with
  | nil => simp [renderFields]
  | cons d ds ih => simp [renderFields, renderField, ih, xblob, List.append_assoc]

private theorem render_uriFields (host : String) (t i m r : Nat) :
    renderFields (uriFields host t i m r) = xblob 1 host.toUTF8.data.toList ++
      (xscalar 2 t ++ (xscalar 3 i ++ (xscalar 4 m ++ xscalar 5 r))) := by
  simp [renderFields, renderField, uriFields, xblob, xscalar, List.append_assoc]

private theorem render_statusFields (c : Nat) (msg : Option String) (ds : List Bytes) :
    renderFields (statusFields c msg ds) = xscalar 1 c ++
      msg.toList.flatMap (fun m => xblob 2 m.toUTF8.data.toList) ++ ds.flatMap (xblob 3) := by
  cases msg <;>
    simp [statusFields, renderFields, renderField, renderFields_map_bytes, xscalar, xblob,
      List.append_assoc]

private theorem varint_fuel_eq (k₁ k₂ n : Nat) (p₁ : 0 < k₁) (p₂ : 0 < k₂)
    (h₁ : n < 128 ^ k₁) (h₂ : n < 128 ^ k₂) :
    varint k₁ n = varint k₂ n := by
  induction k₁ generalizing k₂ n with
  | zero => omega
  | succ a ih =>
    cases k₂ with
    | zero => omega
    | succ b =>
      rw [varint, varint]
      split
      · rfl
      · rename_i hge
        have pa : 0 < a := by cases a <;> simp_all <;> omega
        have pb : 0 < b := by cases b <;> simp_all <;> omega
        rw [Nat.pow_succ] at h₁ h₂
        have ha : n / 128 < 128 ^ a := (Nat.div_lt_iff_lt_mul (k := 128) (by decide)).mpr h₁
        have hb : n / 128 < 128 ^ b := (Nat.div_lt_iff_lt_mul (k := 128) (by decide)).mpr h₂
        congr 1
        exact ih b (n / 128) pa pb ha hb

private theorem varint_ten_five (n : Nat) (h : n < 128 ^ 5) :
    varint 10 n = varint 5 n :=
  varint_fuel_eq 10 5 n (by decide) (by decide) (by omega) h

private theorem string_round_trip_data (s : String) :
    string? s.toUTF8.data.toList = some s := by
  unfold string?
  have h : (⟨s.toUTF8.data.toList.toArray⟩ : ByteArray) = s.toByteArray := by
    cases hb : s.toByteArray
    simp [String.toUTF8, hb]
  rw [h]
  simp [String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

private theorem utf8_data_length (s : String) : s.toUTF8.data.toList.length = s.toUTF8.size := by
  cases s.toUTF8; simp [ByteArray.size]

private theorem fields_render_scalar2 (k : Nat) (f : Fields)
    (n : Nat) (tail : Bytes) (hn : n < 65536) :
    fields? (some .current) (k + 1) f (xscalar 2 n ++ tail) =
      fields? (some .current) k { f with entity := some n } tail := by
  have hv5 := varint_ten_five n (by omega)
  have hkey : varint 10 (8 * 2) = [16] := by decide
  have hrv := varint_inverse 5 n tail (by decide) (by omega)
  have h32 : n < 2^32 := by omega
  unfold xscalar
  rw [hkey, hv5, List.append_assoc, List.singleton_append, fields?]
  simp [readVar, keyValid,
    maxField, knownUriNumeric,
    limit, hrv, h32, hn, guard]

private theorem fields_render_scalar3 (k : Nat) (f : Fields)
    (n : Nat) (tail : Bytes) (hn : n < 65536) :
    fields? (some .current) (k + 1) f (xscalar 3 n ++ tail) =
      fields? (some .current) k { f with third := some n } tail := by
  have hv5 := varint_ten_five n (by omega)
  have hkey : varint 10 (8 * 3) = [24] := by decide
  have hrv := varint_inverse 5 n tail (by decide) (by omega)
  have h32 : n < 2^32 := by omega
  unfold xscalar
  rw [hkey, hv5, List.append_assoc, List.singleton_append, fields?]
  simp [readVar, keyValid,
    maxField, knownUriNumeric,
    limit, hrv, h32, hn, guard]

private theorem fields_render_scalar4 (k : Nat) (f : Fields)
    (n : Nat) (tail : Bytes) (hn : n < 256) :
    fields? (some .current) (k + 1) f (xscalar 4 n ++ tail) =
      fields? (some .current) k { f with fourth := some n } tail := by
  have hv5 := varint_ten_five n (by omega)
  have hkey : varint 10 (8 * 4) = [32] := by decide
  have hrv := varint_inverse 5 n tail (by decide) (by omega)
  have h32 : n < 2^32 := by omega
  unfold xscalar
  rw [hkey, hv5, List.append_assoc, List.singleton_append, fields?]
  simp [readVar, keyValid,
    maxField, knownUriNumeric,
    limit, hrv, h32, hn, guard]

private theorem fields_render_scalar5 (k : Nat) (f : Fields)
    (n : Nat) (tail : Bytes) (hn : n < 65536) :
    fields? (some .current) (k + 1) f (xscalar 5 n ++ tail) =
      fields? (some .current) k { f with fifth := some n } tail := by
  have hv5 := varint_ten_five n (by omega)
  have hkey : varint 10 (8 * 5) = [40] := by decide
  have hrv := varint_inverse 5 n tail (by decide) (by omega)
  have h32 : n < 2^32 := by omega
  unfold xscalar
  rw [hkey, hv5, List.append_assoc, List.singleton_append, fields?]
  simp [readVar, keyValid,
    maxField, knownUriNumeric,
    limit, hrv, h32, hn, guard]

private theorem scalar_length_ge_two (tag n : Nat) (htag : 8 * tag < 128) (hn : n < 128 ^ 5) :
    2 ≤ (xscalar tag n).length := by
  unfold xscalar
  rw [List.length_append, varint_ten_five (8 * tag) (by omega), varint_ten_five n hn]
  have h1 := varint_pos_length 5 (8 * tag) (by decide)
  have h2 := varint_pos_length 5 n (by decide)
  omega

private theorem blob_length_ge_two (tag : Nat) (bs : Bytes)
    (htag : 8 * tag + 2 < 128) (hlen : bs.length < 128 ^ 5) :
    2 ≤ (xblob tag bs).length := by
  unfold xblob
  rw [List.length_append, List.length_append,
    varint_ten_five (8 * tag + 2) (by omega), varint_ten_five bs.length hlen]
  have h1 := varint_pos_length 5 (8 * tag + 2) (by decide)
  have h2 := varint_pos_length 5 bs.length (by decide)
  omega

/-- Decoding the explicit-default rendering of the `UUri` schema layout through `uri? .current`
recovers the `UUri`, for every authority whose UTF-8 encoding fits in a protobuf `int32`
length. Instantiated at `u.toBasics`, this is the former `Execution.Proto.uri_decode_basics`. -/
theorem uriFields_decode (u : UUri) (hhost : u.authorityName.toUTF8.size < 2^31) :
    uri? .current (renderFields (uriFields u.authorityName u.typeId.val u.instanceId.val
      u.major.val u.resourceId.val)) = some u := by
  rcases u with ⟨host, ⟨svc, hsvc⟩, ⟨inst, hinst⟩, ⟨maj, hmaj⟩, ⟨res, hres⟩⟩
  dsimp only at hhost ⊢
  let bs := host.toUTF8.data.toList
  have hlen : bs.length < 2^31 := by simpa [bs, utf8_data_length] using hhost
  let s2 := xscalar 2 svc
  let s3 := xscalar 3 inst
  let s4 := xscalar 4 maj
  let s5 := xscalar 5 res
  have hl2 : 2 ≤ s2.length := scalar_length_ge_two 2 svc (by decide) (by omega)
  have hl3 : 2 ≤ s3.length := scalar_length_ge_two 3 inst (by decide) (by omega)
  have hl4 : 2 ≤ s4.length := scalar_length_ge_two 4 maj (by decide) (by omega)
  have hl5 : 2 ≤ s5.length := scalar_length_ge_two 5 res (by decide) (by omega)
  have hbl : 2 ≤ (xblob 1 bs).length := blob_length_ge_two 1 bs (by decide) (by omega)
  let tail := s2 ++ (s3 ++ (s4 ++ s5))
  have hfull : renderFields (uriFields host svc inst maj res) = xblob 1 bs ++ tail :=
    render_uriFields host svc inst maj res
  have hfuel : 5 ≤ (xblob 1 bs ++ tail).length := by
    simp only [tail, List.length_append]; omega
  obtain ⟨k, hk⟩ : ∃ k, (xblob 1 bs ++ tail).length = k + 5 :=
    ⟨(xblob 1 bs ++ tail).length - 5, by omega⟩
  unfold uri?
  rw [hfull, hk]
  have hrb := readBlock_inverse bs tail hlen
  rw [List.append_assoc] at hrb
  have hbv : varint 10 bs.length = varint 5 bs.length := varint_ten_five bs.length (by omega)
  have hbk : varint 10 (8 * 1 + 2) = [10] := by decide
  have hstr : string? bs = some host := string_round_trip_data host
  have hstep1 : fields? (some .current) (k + 5) {} (xblob 1 bs ++ tail) =
      fields? (some .current) (k + 4) { host := some host } tail := by
    unfold xblob
    rw [hbk, hbv, List.append_assoc, List.append_assoc, List.singleton_append]
    rw [fields?]
    simp only [readVar, show (10 : UInt8).toNat = 10 by decide,
      show 10 < 128 by decide, ↓reduceIte, Bind.bind, Option.bind_some,
      show keyValid 10 = true by decide, guard, Pure.pure,
      show 10 / 8 = 1 by decide, show 10 % 8 = 2 by decide, hrb, hstr]
  rw [hstep1]
  dsimp only [tail, s2, s3, s4, s5]
  rw [fields_render_scalar2 (k + 3) _ svc _ hsvc]
  rw [fields_render_scalar3 (k + 2) _ inst _ hinst]
  rw [fields_render_scalar4 (k + 1) _ maj _ hmaj]
  have h5 := fields_render_scalar5 k
    { host := some host, entity := some svc, third := some inst, fourth := some maj } res []
    hres
  rw [List.append_nil] at h5
  rw [h5]
  simp [fields?, convert?, UUri.fromFields?, hsvc, hinst, hmaj, hres]

/-- The explicit-default `UUri` layout and the default-eliding `uri` writer are decode-equivalent
under `uri? .current` (formerly `Execution.Proto.uri_decode_equiv`). -/
theorem uriFields_decode_equiv (u : UUri) (hhost : u.authorityName.toUTF8.size < 2^31) :
    uri? .current (renderFields (uriFields u.authorityName u.typeId.val u.instanceId.val
      u.major.val u.resourceId.val)) = uri? .current (uri u) := by
  rw [uriFields_decode u hhost, uri_round_trip u hhost]

private theorem readStatus_render_details (ds : List Bytes) (acc : UStatus)
    (fuel : Nat) (hfuel : (ds.flatMap (xblob 3)).length ≤ fuel)
    (hdet : ∀ d ∈ ds, anyValid d = true ∧ d.length < 2^31) :
    readStatus fuel acc (ds.flatMap (xblob 3)) =
      some { acc with details := acc.details ++ ds } := by
  induction ds generalizing acc fuel with
  | nil => simp [readStatus]
  | cons d rest ih =>
    have ⟨hvalid, hlen⟩ := hdet d (by simp)
    have hrest : ∀ x ∈ rest, anyValid x = true ∧ x.length < 2^31 :=
      fun x hx => hdet x (by simp [hx])
    have hblob3 : xblob 3 d = 26 :: (varint 5 d.length ++ d) := by
      unfold xblob
      have hbk : varint 10 (8 * 3 + 2) = [26] := by decide
      rw [hbk, varint_ten_five d.length (by omega), List.singleton_append, List.cons_append]
    rw [List.flatMap_cons, hblob3, List.cons_append, List.append_assoc] at hfuel ⊢
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      have hrb := readBlock_inverse d (rest.flatMap (xblob 3)) hlen
      rw [List.append_assoc] at hrb
      have hstep : readStatus (k + 1) acc
          (26 :: (varint 5 d.length ++ (d ++ rest.flatMap (xblob 3)))) =
          readStatus k { acc with details := acc.details ++ [d] }
            (rest.flatMap (xblob 3)) := by
        rw [readStatus]
        simp [readVar, keyValid,
          maxField, guard, hrb, hvalid]
      rw [hstep]
      have hk : (rest.flatMap (xblob 3)).length ≤ k := by
        simp only [List.length_cons, List.length_append] at hfuel
        omega
      rw [ih { acc with details := acc.details ++ [d] } k hk hrest]
      simp [List.append_assoc]


/-- Decoding the explicit-default rendering of the `UStatus` schema layout through `status?`
recovers the status for every canonical code and representable message and details, including
explicit `code = 0` (formerly `Execution.Proto.status_decode_basics`). -/
theorem statusFields_decode (code : UCode) (msg : Option String) (details : List Bytes)
    (hrep : statusRepresentable ⟨ofUCode code, msg, details⟩ = true) :
    status? (renderFields (statusFields code.toNat msg details)) =
      some ⟨ofUCode code, msg, details⟩ := by
  have ⟨hmsg, hdet⟩ := (statusRepresentable_iff _).mp hrep
  dsimp only at hmsg hdet
  have hcode_lt : code.toNat < 128 := by cases code <;> decide
  have hsc : xscalar 1 code.toNat = [8, UInt8.ofNat code.toNat] := by
    unfold xscalar
    simp [varint, hcode_lt]
  have htoNat : (UInt8.ofNat code.toNat).toNat = code.toNat := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hint : int32? code.toNat = some (ofUCode code) := by
    unfold int32? ofUCode
    have h31 : code.toNat < 2^31 := by omega
    simp [h31]
  let tail := msg.toList.flatMap (fun m => xblob 2 m.toUTF8.data.toList) ++
    details.flatMap (xblob 3)
  have hst : renderFields (statusFields code.toNat msg details) =
      8 :: UInt8.ofNat code.toNat :: tail := by
    rw [render_statusFields, hsc]
    simp [tail]
  unfold status?
  rw [hst]
  simp only [List.length_cons]
  have hstep1 : readStatus (tail.length + 1 + 1) { code := 0 }
      (8 :: UInt8.ofNat code.toNat :: tail) =
      readStatus (tail.length + 1) { code := ofUCode code } tail := by
    rw [readStatus]
    simp only [readVar, show (8 : UInt8).toNat = 8 by decide,
      show 8 < 128 by decide, ↓reduceIte, Bind.bind, Option.bind_some,
      show keyValid 8 = true by decide, guard, Pure.pure,
      show 8 / 8 = 1 by decide, show 8 % 8 = 0 by decide,
      readU64, htoNat, hcode_lt, Option.filter,
      decide_eq_true (show code.toNat < 2^64 by omega), hint]
  rw [hstep1]
  cases msg with
  | none =>
    simp only [tail, Option.toList_none, List.flatMap_nil, List.nil_append]
    rw [readStatus_render_details details _ _ (by omega) hdet]
    simp
  | some m =>
    have hm : m.toUTF8.size < 2^31 := hmsg m rfl
    let mbs := m.toUTF8.data.toList
    have hml : mbs.length < 2^31 := by simpa [mbs, utf8_data_length] using hm
    have hblob2 : xblob 2 mbs = 18 :: (varint 5 mbs.length ++ mbs) := by
      unfold xblob
      have hbk : varint 10 (8 * 2 + 2) = [18] := by decide
      rw [hbk, varint_ten_five mbs.length (by omega), List.singleton_append, List.cons_append]
    have hrb := readBlock_inverse mbs (details.flatMap (xblob 3)) hml
    rw [List.append_assoc] at hrb
    have hstr : string? mbs = some m := string_round_trip_data m
    have htail_eq : tail = 18 :: (varint 5 mbs.length ++
        (mbs ++ details.flatMap (xblob 3))) := by
      simp only [tail, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change xblob 2 mbs ++ details.flatMap (xblob 3) = _
      rw [hblob2, List.cons_append, List.append_assoc]
    rw [htail_eq]
    have hstep2 : readStatus
        ((18 :: (varint 5 mbs.length ++ (mbs ++ details.flatMap (xblob 3)))).length + 1)
        { code := ofUCode code }
        (18 :: (varint 5 mbs.length ++ (mbs ++ details.flatMap (xblob 3)))) =
        readStatus
          ((18 :: (varint 5 mbs.length ++ (mbs ++ details.flatMap (xblob 3)))).length)
          { code := ofUCode code, message := some m }
          (details.flatMap (xblob 3)) := by
      rw [readStatus]
      simp only [readVar, show (18 : UInt8).toNat = 18 by decide,
        show 18 < 128 by decide, ↓reduceIte, Bind.bind, Option.bind_some,
        show keyValid 18 = true by decide, guard, Pure.pure,
        show 18 / 8 = 2 by decide, show 18 % 8 = 2 by decide,
        show (2 : Nat) ≠ 1 by decide, hrb, hstr]
    rw [hstep2]
    rw [readStatus_render_details details _ _ (by simp [List.length_append]; omega) hdet]
    simp

/-- The explicit-default `UStatus` layout and the default-eliding `status` writer are
decode-equivalent under `status?` (formerly `Execution.Proto.status_decode_equiv`). -/
theorem statusFields_decode_equiv (code : UCode) (msg : Option String) (details : List Bytes)
    (hrep : statusRepresentable ⟨ofUCode code, msg, details⟩ = true) :
    status? (renderFields (statusFields code.toNat msg details)) =
      status? (status ⟨ofUCode code, msg, details⟩) := by
  have ⟨hmsg, hdet⟩ := (statusRepresentable_iff _).mp hrep
  rw [statusFields_decode code msg details hrep, status_round_trip _ hmsg hdet]

-- Explicit-default schema vectors (relocated from `UPProtocol.Examples.Execution`).
#guard renderFields (statusFields 0 none []) = [8, 0] && status ⟨0, none, []⟩ = [] &&
  status? (renderFields (statusFields 0 none [])) = status? (status ⟨0, none, []⟩)
#guard uri? .current (renderFields (uriFields "" 0 0 0 0)) = some ⟨"", 0, 0, 0, 0⟩ &&
  uri? .current (renderFields (uriFields "" 0 0 0 0)) = uri? .current (uri ⟨"", 0, 0, 0, 0⟩)
#guard status? (renderFields (statusFields 14 (some "offline") [[10, 1, 97]])) =
  some ⟨14, some "offline", [[10, 1, 97]]⟩

-- uSubscription relay payload vectors under this format (the schema fields are checked in
-- `UPProtocol.Examples.Execution`; these are their exact protobuf octets).
#guard renderFields [.message 1 (uriFields "b" 7 1 1 32768)] =
  [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2]
#guard renderFields [.message 1 (uriFields "b" 7 1 1 32768), .scalar 3 50] =
  [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 24, 50]
#guard renderFields [.message 1 (uriFields "b" 7 1 1 32768), .message 3 [.scalar 3 0]] =
  [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 26, 2, 24, 0]
#guard renderField (.message 1 [.scalar 1 2]) = [10, 2, 8, 2]
#guard renderField (.scalar 2 3) = [16, 3]
#guard renderField (.message 3 [.bytes 2 [8, 1], .scalar 3 50]) = [26, 6, 18, 2, 8, 1, 24, 50]

/-- The checked status writer emits exactly the unchecked bytes when, and only when, the status is
representable (present message and every detail shorter than `2^31` bytes). -/
theorem writeStatus?_eq_some_iff (s : UStatus) (b : Bytes) :
    writeStatus? s = some b ↔ statusRepresentable s = true ∧ status s = b := by
  by_cases h : statusRepresentable s <;> simp [writeStatus?, h]

/-- Protobuf registers under payload encoding identifier 2, and its status codec announces it. -/
theorem statusCodec_encodingId : statusCodec.encoding = encodingId ∧ encodingId = 2 :=
  ⟨rfl, rfl⟩

/-! ### `anyEnvelope` fuel exhaustion -/

/-- Exhausted fuel refuses every nonempty buffer: only the empty envelope is accepted with
no fuel left, so a truncated walk never admits unread bytes. (`anyValid` supplies one unit of
fuel per byte and every step consumes a key byte, so this branch is the walk's fail-closed
bound rather than an observable `anyValid` path.) -/
theorem anyEnvelope_zero_fuel_iff (bs : Bytes) : anyEnvelope 0 bs = true ↔ bs = [] := by
  cases bs <;> simp [anyEnvelope]

end UPProtocol.Wires.Protobuf

namespace UPProtocol.Wires.Protobuf.External

open UPProtocol.Basics

/-- Packed identifier arithmetic is injective, including instance zero. -/
theorem packed_halves (a b : Id16) :
    (a.val + 65536 * b.val) % 65536 = a.val ∧ (a.val + 65536 * b.val) / 65536 = b.val := by
  omega

/-- Every emitted descriptor decodes under exactly its agreed schema. -/
theorem selected_inverse (d : Schema) (u : UUri) (bs : Bytes)
    (h : emitAddress d u = some bs) : (addressView d bs).map Prod.snd = some u := by
  simp [emitAddress, guard, bind, Option.bind] at h
  split at h <;> simp_all
  split at h <;> simp_all

/-- A raw failure cannot be repaired by trying a different descriptor. -/
theorem no_retry (d : Schema) (host : String) (rows : List (Id16 × Id16)) (bs : Bytes)
    (h : addressView d bs = none) : projectAddress d host rows bs = none := by
  simp [projectAddress, h]

/-- Failed or unavailable measurement cannot change an existing buffer. -/
theorem rollback (s w t : Bytes) (n : Option Nat) (cap h : Nat) (ok : Bool)
    (bad : (appendChecked s w t n cap h ok).ok = false) :
    appendChecked s w t n cap h ok =
      ⟨s, List.replicate w.length 0, List.replicate t.length 0, false⟩ := by
  unfold appendChecked at *
  dsimp only at *
  split at bad <;> simp_all

/-- Every admitted growth consumes one occurrence and cannot replenish the shared budget. -/
theorem growth_bound (b c : Budget) (n old new : Nat) (h : chargeGrowth b n old new = some c) :
    c.elements < b.elements ∧ c.remaining ≤ b.remaining ∧ n + new ≤ b.remaining := by
  unfold chargeGrowth at h
  split at h
  · contradiction
  · cases h
    simp only
    omega

/-- The first field cannot be scanned when no occurrence credit remains. -/
theorem empty_budget (cost : Nat → Nat) (k : Nat) (s : Budget) (x : UInt8) (xs : Bytes)
    (h : s.elements = 0) : scanFields cost (k+1) s [] (x :: xs) = none := by
  simp [scanFields, scanTree, chargeGrowth, h]

/-- Even equal byte counts do not permit codec substitution. -/
theorem negotiated_first (a b : Codec) (n : Option Nat) (s : Budget) (bs : Bytes)
    (h : a ≠ b) : checkedMessage a b n s bs = none := by simp [checkedMessage, h, guard]

/-- An empty stream cannot manufacture an attributes occurrence. -/
theorem absent_attributes (fuel : Nat) : messageParts fuel false [] = some false := by
  cases fuel <;> rfl

/-- Local origination cannot use an unassigned label. -/
theorem local_ids (xs : List Nat) (d : Bool) (n : Nat) (h : encodingGate xs false d n) :
    n ∈ xs ∧ (n ≤ 7 ∨ (0xF000 ≤ n ∧ n < 65535)) := by
  simp [encodingGate] at h
  exact ⟨h.1.1,h.2⟩

/-- Structural Any admission alone cannot supply typed data. -/
theorem missing_url (name : String) : typedValue name [] = none := by
  simp [typedValue, guard, scanTree, anyFields]

/-- Output for a present body requires the label derived from its packing. -/
theorem label_required (m : WireMessage) (packed : Bool) (s : Bytes) (n h : Nat)
    (p : Bytes) (hp : m.payload = some p)
    (bad : m.attributes.encoding.map Fin.val ≠ some (payloadLabel packed)) :
    appendMessage m packed s n h = none := by simp [appendMessage, hp, bad, guard]

private def omitted : Bytes := [16,1,24,1]
private def explicitZero : Bytes := [10,0,16,1,24,1,32,0]
private def amb : Bytes := [16,1,24,1,32,1,40,128,128,2]
private def codec : Codec := ⟨2,1,.split⟩
private def room : Budget := ⟨128,8,64⟩
#guard addressView .strict omitted == none && addressView .strict explicitZero != none
#guard (addressView .implicitLegacy omitted).map Prod.snd ==
  (addressView .implicitLegacy explicitZero).map Prod.snd
#guard (addressView .implicitLegacy [24,3,32,128,128,2]).map Prod.snd == some ⟨"",0,0,3,32768⟩
#guard (addressView .implicitLegacy [16,1,32,128,128,2]).map Prod.snd == some ⟨"",1,0,0,32768⟩
#guard (addressView .implicitLegacy amb).map Prod.snd == some ⟨"",1,0,1,1⟩
#guard (addressView .split amb).map Prod.snd == some ⟨"",1,1,1,32768⟩
#guard projectAddress .split "local" [(1,2),(3,2)] amb == none
#guard emitAddress .strict ⟨"",1,0,1,0⟩ == some explicitZero
#guard !encodingGate [8] true false 8 && !encodingGate [8] false true 8
#guard payloadLabel true == 1 && payloadLabel false == 2
#guard typedValue "T" (block 10 "type.googleapis.com/T".toUTF8.toList ++ [18,0]) == some []
#guard anyValid [10,1,97] && typedValue "T" [10,1,97] == none
#guard checkedMessage codec codec (some 2) room [10,0] == none
#guard checkedMessage codec codec (some 2) room [18,0] == none
#guard messageParts 2 false [10,0] == some true && messageParts 2 false [18,0] == some false
#guard checkedMessage codec codec (some 8) room [10,2,16,9,10,2,16,1] != none
#guard checkedMessage codec codec (some 8) room [10,2,16,1,10,2,16,9] == none
#guard scanFields (fun _ => 0) 2 room [] [11,20] == none
#guard scanFields (fun _ => 0) 2 room [] [11,12] != none
#guard scanFields (fun _ => 65) 4 room [] [10,0,10,0] == none
#guard readU64 (List.replicate 9 128 ++ [2]) == none
#guard appendChecked [1] [2,3] [4] (some 2) 3 0 false == ⟨[1],[0,0],[0],false⟩
#guard !(appendChecked [1] [2,3] [] (some 2) 3 1 true).ok
#guard !(appendChecked [1] [2,3] [] none 3 0 true).ok
#guard (appendChecked [1] [2,3] [] (some 2) 4 1 true).ok

/-- Packing is recoverable from the label without consulting envelope identity. -/
theorem packing_inverse (b : Bool) : (payloadLabel b == 1) = b := by cases b <;> rfl

/-- Status details, prefix and E2E overhead must fit together. -/
theorem block_limit (ns : List Nat) (k s h cap n : Nat) (ok : fitBlocks ns k s h cap = some n) :
    n ≤ cap ∧ n < 2^31 := by
  simp [fitBlocks, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all

/-- The first unrepresentable size cannot be narrowed. -/
theorem field_overflow (n : Nat) (bad : 2^31 ≤ n) : blockCost n = none := by
  simp [blockCost, Nat.not_lt.mpr bad]

/-- An expired request cannot be re-originated through an ancestor projection. -/
theorem reply_expired (d : Schema) (h : String) (xs : List (Id16 × Id16))
    (a b : UUri) (t now ttl : Nat) (done : t + ttl ≤ now) :
    replyRoute d h xs a b t now ttl = none := by simp [replyRoute, guard, Nat.not_lt.mpr done]

/-- Opaque payload bytes do not allocate a nested attributes object. -/
theorem payload_opaque : UPProtocol.Wires.Protobuf.External.nested .message 2 = none := rfl

/-- Before allocation, the status reader rejects over-budget input. -/
theorem status_capacity (b : Budget) (bs : Bytes) (h : b.remaining < bs.length) :
    statusBounded b bs = none := by simp [statusBounded, guard, Nat.not_le.mpr h]

/-- Two local endpoints with the same valid return image must agree. -/
theorem reply_unique (d : Schema) (h : String) (xs : List (Id16 × Id16)) (u : UUri) (bs : Bytes)
    (ok : returnAddress d h xs u = some bs) : projectAddress d h xs bs = some u := by
  simp [returnAddress, bind, Option.bind, guard] at ok
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all

#guard nested .message 1 == some .attributes && nested .status 3 == some .leaf
#guard nested .attributes 3 == some .leaf && nested .attributes 10 == none

private def groupRun (n : Nat) := List.replicate n 11 ++ List.replicate n (12 : UInt8)
#guard scanFields (fun _ => 0) 130 ⟨100,130,64⟩ [] (groupRun 64) != none
#guard scanFields (fun _ => 0) 130 ⟨100,130,64⟩ [] (groupRun 65) == none
#guard scanFields (fun _ => 0) 4 ⟨20,1,64⟩ [] [10,2,16,1] == none
#guard scanFields (fun _ => 0) 4 ⟨20,2,0⟩ [] [10,2,16,1] == none
#guard scanFields (fun _ => 0) 4 ⟨20,2,1⟩ [] [10,2,16,1] == some ⟨18,0,1⟩
#guard fitBlocks [127,128] 2 2 32 294 == some 294
#guard fitBlocks [127,128] 2 2 32 293 == none && fitBlocks [2^31] 1 0 0 (2^32) == none
#guard (statusBounded room [8,17,18,0,26,0]).map (·.code) == some 17
#guard statusBounded room [26,1,128] == none
#guard encodingGate [65535] true true 65535 && !encodingGate [0xE000] false true 0xE000
#guard returnAddress .strict "site" [(1,2),(3,2)] ⟨"site",1,2,1,0⟩ == none
#guard (returnAddress .strict "site" [(1,2)] ⟨"site",1,2,1,0⟩).isSome
#guard checkedMessage codec codec none room [10,2,16,1] == none
#guard checkedMessage codec {codec with generation := 2} (some 4) room [10,2,16,1] == none

/-- Opaque carriage preserves the full identifier and all bytes, including empty. -/
theorem carry_exact (xs : List Nat) (d : Bool) (n : Nat) (bs : Bytes) (x : Nat × Bytes)
    (h : carry xs d n bs = some x) : x = (n,bs) := by
  unfold carry at h
  split at h <;> simp_all

/-- An agreed route cannot export a process-local reference. -/
theorem shm_local (xs : List Nat) (bs : Bytes) : carry xs false 8 bs = none := by
  simp [carry, encodingGate]

end UPProtocol.Wires.Protobuf.External
