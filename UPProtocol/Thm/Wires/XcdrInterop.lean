-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Spec.Wires.XcdrInterop
import UPProtocol.Thm.Wires.Xcdr
import UPProtocol.Thm.Wires.Serialized

/-!
# Proofs for interoperable OMG XCDR2 (`PLAIN_CDR2` and `D_CDR2`)

## Main theorems
* Encapsulation & mode separation: `mutable_be_refused`, `mutable_le_refused`,
  `swapped_fixed_layout_refused`, `mode_encap_disjoint`.
* Alignment, padding & byte-4 origin: `align_origin_mod4_equiv`, `alignment_max_four`,
  `delimited_dheader_excludes_headers_and_eof_pad`, `final_extent_exact`,
  `payload_padding_irrelevant`, `envelope_padding_irrelevant`.
* Strings & OMG IDL4 envelopes: `string_round_trip`, `string_refuses_zero_len`,
  `string_refuses_missing_nul`, `string_refuses_interior_nul`, `string_refuses_truncated`,
  `uuid_round_trip`, `uri_round_trip`, `attributes_round_trip`,
  `attributes_invalid_optional_bool_refused`, `attributes_raw_bridge`.
* Identity & negotiation: `envelope_ids_pairwise_distinct`, `payload_encoding_never_json`,
  `sealed_closed_reader_refinement`.
* Evolution, bounded open suffix & composition bounds: `payload_round_trip`,
  `closed_evolution_sound`, `open_suffix_within_bound_ok`, `open_suffix_over_bound_refused`,
  `open_suffix_trailing_omission_defaulted`, `open_suffix_mandatory_omission_refused`,
  `open_suffix_partial_member_refused`, `read_interop_alloc_fail_no_default`,
  `interop_no_overread`, `interop_max_input_sound`, `interop_all_accepted_fit_composition`.
-/

namespace UPProtocol.Wires.XcdrInterop

/-! ## Word serialization and byte-conversion lemmas -/

/-- `writeWord` always produces exactly `w` octets. -/
@[simp] theorem length_writeWord (e : Endian) (w n : Nat) : (writeWord e w n).length = w := by
  cases e <;> simp [writeWord]

/-- Every in-range unsigned word round-trips through `writeWord`/`readWord` in either endianness. -/
theorem read_writeWord (e : Endian) (w n : Nat) (fits : n < 256 ^ w) :
    readWord e (writeWord e w n) = n := by
  cases e with
  | big => exact read_write_be w n fits
  | little => exact read_write_le w n fits

/-- `readLE` of any byte list of length `w` is strictly less than `256 ^ w`. -/
theorem readLE_lt (bs : Bytes) : readLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [readLE]
  | cons b rest ih =>
    simp only [readLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.isLt
    omega

/-- `readWord` of any `w`-octet slice is strictly less than `256 ^ w`. -/
theorem readWord_lt (e : Endian) (bs : Bytes) : readWord e bs < 256 ^ bs.length := by
  cases e with
  | little => exact readLE_lt bs
  | big =>
    simpa [readWord, readBE] using readLE_lt bs.reverse

/-- `writeI32` always emits exactly four octets. -/
@[simp] theorem length_writeI32 (e : Endian) (v : Int32) : (writeI32 e v).length = 4 :=
  length_writeWord e 4 _

/-- Every signed 32-bit integer round-trips through `writeI32`/`readI32` in either endianness. -/
theorem read_writeI32 (e : Endian) (v : Int32) : readI32 e (writeI32 e v) = v := by
  unfold readI32 writeI32
  have hlt : v.toBitVec.toNat < 256 ^ 4 := by
    have h := v.toBitVec.isLt
    omega
  rw [read_writeWord e 4 _ hlt, BitVec.ofNat_toNat]
  cases v with
  | ofUInt32 u =>
    cases u with
    | ofBitVec bv => rfl

/-- Converting `UInt8` lists through wire octets and back is the identity. -/
theorem octetsToUInt8_uint8ToOctets (xs : List UInt8) :
    octetsToUInt8 (uint8ToOctets xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [uint8ToOctets, octetsToUInt8, List.map_cons]
    have hx : UInt8.ofNat (BitVec.ofNat 8 x.toNat).toNat = x := by
      have hlt : x.toNat < 256 := x.toBitVec.isLt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      cases x with
      | ofBitVec bv =>
        simp [UInt8.ofNat, UInt8.toNat, BitVec.ofNat_toNat]
    rw [hx]
    exact congrArg (x :: ·) ih

/-- Loop characterization of `ByteArray.toList`. -/
private theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8)
    (hi : i ≤ b.size) :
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

/-- Strict UTF-8 decoding inverts `stringToUtf8` for every Lean `String`. -/
theorem utf8ToString_stringToUtf8 (s : String) : utf8ToString? (stringToUtf8 s) = some s := by
  unfold utf8ToString? stringToUtf8
  rw [octetsToUInt8_uint8ToOctets]
  have h : (⟨s.toUTF8.toList.toArray⟩ : ByteArray) = s.toByteArray := by
    rw [byteArray_toList_eq]
    cases hb : s.toByteArray
    simp [String.toUTF8, hb]
  rw [h]
  simp [String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

/-- Helper extracting `XCDR2.bodyLength 4 w = n` from `List.find?`. -/
private theorem find?_bodyLength_eq (ws : List XCDR2.Schema) (n : Nat) (w : XCDR2.Schema)
    (h : ws.find? (fun x => decide (XCDR2.bodyLength 4 x = n)) = some w) :
    XCDR2.bodyLength 4 w = n := by
  have hs := List.find?_some h
  exact of_decide_eq_true hs

/-- Helper decomposing `coreSchemaValid`. -/
private theorem coreSchemaValid_facts (mode : Xcdr2Mode) (maxSize memberCap : Nat)
    (targetLimit : Option Nat) (s : XCDR2.Schema)
    (h : coreSchemaValid mode maxSize memberCap targetLimit s = true) :
    s.length ≤ effectiveMemberCap memberCap ∧
    (s.map XCDR2.Field.name).Nodup ∧
    bodyLengthMode mode s < 256 ^ 4 ∧
    extentForBody mode (bodyLengthMode mode s) ≤ maxSize ∧
    targetLimit.all (fun lim =>
      decide (extentForBody mode (bodyLengthMode mode s) ≤ lim)) = true ∧
    s.all (fun f => f.dimensions.all (fun d => decide (0 < d))) = true := by
  unfold coreSchemaValid at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hdims : s.all (fun f => f.dimensions.all (fun d => decide (0 < d))) = true := by
    rw [List.all_eq_true]
    intro f hf
    exact ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h.2.2 f hf)).1
  exact ⟨h.1, h.2.1.1.1, h.2.1.1.2.1, h.2.1.1.2.2, h.2.1.2, hdims⟩

/-! ## 1. Encapsulation and mode separation -/

/-- `extractFrame` unconditionally refuses `@mutable` `PL_CDR2` BE (`00 0A`) on every mode. -/
theorem extractFrame_mutable_be_refused (mode : Xcdr2Mode) (maxSize : Nat) (bs : Bytes)
    (hlen : 4 ≤ bs.length) (hid : bs.take 2 = [0, 0x0A]) :
    extractFrame mode maxSize bs = .error .unsupportedMutablePlCdr2 := by
  have hnotlt : ¬ bs.length < 4 := Nat.not_lt.mpr hlen
  unfold extractFrame
  dsimp only
  rw [ite_eq_right hnotlt, hid, ite_eq_left (by decide)]

/-- `extractFrame` unconditionally refuses `@mutable` `PL_CDR2` LE (`00 0B`) on every mode. -/
theorem extractFrame_mutable_le_refused (mode : Xcdr2Mode) (maxSize : Nat) (bs : Bytes)
    (hlen : 4 ≤ bs.length) (hid : bs.take 2 = [0, 0x0B]) :
    extractFrame mode maxSize bs = .error .unsupportedMutablePlCdr2 := by
  have hnotlt : ¬ bs.length < 4 := Nat.not_lt.mpr hlen
  unfold extractFrame
  dsimp only
  rw [ite_eq_right hnotlt, hid, ite_eq_left (by decide)]

/-- `00 0A` (`PL_CDR2_BE`) always returns `.error .unsupportedMutablePlCdr2` across every
interoperable decoder (`decodePayload`, `decodeUuid`, `decodeUri`, `decodeAttributes`). -/
theorem mutable_be_refused (e : InteropEndpoint) (endn : Endian) (maxStr maxSz : Nat)
    (bs : Bytes) (hlen : 4 ≤ bs.length) (hid : bs.take 2 = [0, 0x0A]) :
    decodePayload e bs = .error .unsupportedMutablePlCdr2 ∧
    decodeUuid endn bs maxSz = .error .unsupportedMutablePlCdr2 ∧
    decodeUri endn bs maxSz = .error .unsupportedMutablePlCdr2 ∧
    decodeAttributes endn bs maxStr maxSz = .error .unsupportedMutablePlCdr2 := by
  have hp := extractFrame_mutable_be_refused e.mode e.maxSize bs hlen hid
  have he := extractFrame_mutable_be_refused (plainMode endn) maxSz bs hlen hid
  exact ⟨by simp [decodePayload, hp], by simp [decodeUuid, he],
    by simp [decodeUri, he], by simp [decodeAttributes, he]⟩

/-- `00 0B` (`PL_CDR2_LE`) always returns `.error .unsupportedMutablePlCdr2` across every
interoperable decoder (`decodePayload`, `decodeUuid`, `decodeUri`, `decodeAttributes`). -/
theorem mutable_le_refused (e : InteropEndpoint) (endn : Endian) (maxStr maxSz : Nat)
    (bs : Bytes) (hlen : 4 ≤ bs.length) (hid : bs.take 2 = [0, 0x0B]) :
    decodePayload e bs = .error .unsupportedMutablePlCdr2 ∧
    decodeUuid endn bs maxSz = .error .unsupportedMutablePlCdr2 ∧
    decodeUri endn bs maxSz = .error .unsupportedMutablePlCdr2 ∧
    decodeAttributes endn bs maxStr maxSz = .error .unsupportedMutablePlCdr2 := by
  have hp := extractFrame_mutable_le_refused e.mode e.maxSize bs hlen hid
  have he := extractFrame_mutable_le_refused (plainMode endn) maxSz bs hlen hid
  exact ⟨by simp [decodePayload, hp], by simp [decodeUuid, he],
    by simp [decodeUri, he], by simp [decodeAttributes, he]⟩

/-- Swapped `06 00 ...` headers (including Fixtures `XV-FixedLayout-A` and `XV-FixedLayout-B`)
always return `.error .encapsulationMismatch` across all four modes and every decoder. -/
theorem swapped_fixed_layout_refused (e : InteropEndpoint) (endn : Endian) (maxStr maxSz : Nat)
    (bs : Bytes) (hlen : 4 ≤ bs.length) (hid : bs.take 2 = [0x06, 0x00]) :
    extractFrame e.mode e.maxSize bs = .error .encapsulationMismatch ∧
    decodePayload e bs = .error .encapsulationMismatch ∧
    decodeUuid endn bs maxSz = .error .encapsulationMismatch ∧
    decodeUri endn bs maxSz = .error .encapsulationMismatch ∧
    decodeAttributes endn bs maxStr maxSz = .error .encapsulationMismatch := by
  have hnotlt : ¬ bs.length < 4 := Nat.not_lt.mpr hlen
  have hne : ∀ m : Xcdr2Mode, ([0x06, 0x00] : Bytes) ≠ m.encapId := by
    intro m; cases m <;> decide
  have hf : ∀ m lim, extractFrame m lim bs = .error .encapsulationMismatch := by
    intro m lim
    unfold extractFrame
    dsimp only
    rw [ite_eq_right hnotlt, hid, ite_eq_right (by decide), ite_eq_left (hne m)]
  exact ⟨hf e.mode e.maxSize, by simp [decodePayload, hf],
    by simp [decodeUuid, hf], by simp [decodeUri, hf], by simp [decodeAttributes, hf]⟩

/-- Distinct `Xcdr2Mode` values have distinct 2-byte encapsulation IDs, and feeding a frame
encoded in `m₁` to any decoder expecting `m₂ ≠ m₁` fails with `.encapsulationMismatch`. -/
theorem mode_encap_disjoint (m₁ m₂ : Xcdr2Mode) (hne : m₁ ≠ m₂) :
    m₁.encapId ≠ m₂.encapId ∧
    (∀ (e : InteropEndpoint) (body : Bytes), e.mode = m₂ →
      decodePayload e (frameMode m₁ body) = .error .encapsulationMismatch) := by
  have hidNe : m₁.encapId ≠ m₂.encapId := by
    cases m₁ <;> cases m₂ <;> first | exact absurd rfl hne | decide
  have hnotMut : isMutablePlCdr2 m₁.encapId = false := by
    cases m₁ <;> decide
  have hidLen : m₁.encapId.length = 2 := by cases m₁ <;> rfl
  refine ⟨hidNe, fun e body he => ?_⟩
  have hlen : ¬ (frameMode m₁ body).length < 4 := by
    simp only [frameMode, frameModeWith, List.length_append, List.length_cons, List.length_nil,
      hidLen]
    omega
  have htake : (frameMode m₁ body).take 2 = m₁.encapId := by
    cases m₁ <;> simp [frameMode, frameModeWith, Xcdr2Mode.encapId]
  have hex :
      extractFrame e.mode e.maxSize (frameMode m₁ body) = .error .encapsulationMismatch := by
    rw [he]
    unfold extractFrame
    dsimp only
    rw [ite_eq_right hlen, htake, ite_eq_right (by simp [hnotMut]), ite_eq_left hidNe]
  simp [decodePayload, hex]

/-! ## 2. Alignment, byte-4 origin, framing and padding irrelevance -/

/-- Any alignment dividing 4 is invariant under shifting the relative origin by 4 octets. -/
theorem align_origin_dvd4_equiv (relPos a : Nat) (ha : a ∣ 4) :
    alignGap (relPos + 4) a = alignGap relPos a := by
  obtain ⟨k, hk⟩ := ha
  unfold alignGap
  have hmod : (relPos + 4) % a = relPos % a := by
    rw [hk, Nat.add_mul_mod_self_left]
  rw [hmod]

/-- Byte-4 alignment origin compatibility: shifting `relPos` by 4 preserves `alignGap` for every
XCDR2 primitive width (`1`, `2`, `4`, `8`, capped at `4`). -/
theorem align_origin_mod4_equiv (relPos : Nat) (k : XCDR2.Primitive) :
    alignGap (relPos + 4) (alignOf (XCDR2.width k)) =
      alignGap relPos (alignOf (XCDR2.width k)) := by
  cases k <;> simp [alignGap, alignOf, XCDR2.width] <;> omega

/-- `XCDR2.gap` coincides with `alignGap` at `alignOf (width f.kind)` and is invariant under +4. -/
theorem field_gap_origin_equiv (relPos : Nat) (f : XCDR2.Field) :
    XCDR2.gap (relPos + 4) f = XCDR2.gap relPos f :=
  align_origin_mod4_equiv relPos f.kind

/-- `XCDR2.bodyLength` is invariant under shifting the starting alignment offset by 4 octets
(so byte-4-relative `relPos = 4` matches frame-relative offset `8` identically). -/
theorem bodyLength_origin_equiv (relPos : Nat) (s : XCDR2.Schema) :
    XCDR2.bodyLength (relPos + 4) s = XCDR2.bodyLength relPos s := by
  induction s generalizing relPos with
  | nil => rfl
  | cons f fs ih =>
    simp only [XCDR2.bodyLength, field_gap_origin_equiv]
    have hassoc : relPos + 4 + (XCDR2.gap relPos f + XCDR2.size f) =
        relPos + (XCDR2.gap relPos f + XCDR2.size f) + 4 := by omega
    rw [hassoc, ih]

/-- `XCDR2.scan` is invariant under shifting the starting alignment offset by 4 octets. -/
theorem scan_origin_equiv (relPos : Nat) (s : XCDR2.Schema) (bs : Bytes) :
    XCDR2.scan (relPos + 4) s bs = XCDR2.scan relPos s bs := by
  induction s generalizing relPos bs with
  | nil => rfl
  | cons f fs ih =>
    simp only [XCDR2.scan, field_gap_origin_equiv]
    have hassoc : relPos + 4 + (XCDR2.gap relPos f + XCDR2.size f) =
        relPos + (XCDR2.gap relPos f + XCDR2.size f) + 4 := by omega
    rw [hassoc, ih]

/-- `XCDR2.extract` is invariant under shifting the starting alignment offset by 4 octets. -/
theorem extract_origin_equiv (relPos n : Nat) (s : XCDR2.Schema) (bs : Bytes) :
    XCDR2.extract (relPos + 4) n s bs = XCDR2.extract relPos n s bs := by
  induction s generalizing relPos n bs with
  | nil => cases n <;> rfl
  | cons f fs ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [XCDR2.extract, field_gap_origin_equiv]
      have hassoc : relPos + 4 + (XCDR2.gap relPos f + XCDR2.size f) =
          relPos + (XCDR2.gap relPos f + XCDR2.size f) + 4 := by omega
      rw [hassoc, ih]

/-- `XCDR2.pack` is invariant under shifting the starting alignment offset by 4 octets. -/
theorem pack_origin_equiv (relPos : Nat) (s : XCDR2.Schema) (v : XCDR2.Value) :
    XCDR2.pack (relPos + 4) s v = XCDR2.pack relPos s v := by
  induction s generalizing relPos v with
  | nil => rfl
  | cons f fs ih =>
    cases v with
    | nil => rfl
    | cons b bs =>
      simp only [XCDR2.pack, field_gap_origin_equiv]
      have hassoc : relPos + 4 + (XCDR2.gap relPos f + XCDR2.size f) =
          relPos + (XCDR2.gap relPos f + XCDR2.size f) + 4 := by omega
      rw [hassoc, ih]

/-- Max 4-byte alignment (DDS-XTypes 1.3 Table 37): every primitive aligns to at most 4 octets,
and 64-bit scalars (`i64`, `u64`, `f64`) align strictly to 4 (never 8). -/
theorem alignment_max_four (relPos : Nat) (k : XCDR2.Primitive) :
    let a := alignOf (XCDR2.width k)
    a ≤ 4 ∧ (relPos + alignGap relPos a) % a = 0 ∧ alignGap relPos a < a ∧
    ((k = .i64 ∨ k = .u64 ∨ k = .f64) →
      a = 4 ∧ (relPos + alignGap relPos 4) % 4 = 0 ∧ alignGap relPos 4 < 4) := by
  cases k <;> simp [alignOf, alignGap, XCDR2.width] <;> omega

/-- Length of `frameModeWith` when `eofPad` has length `XCDR2.padding body.length`. -/
theorem frameModeWith_length (mode : Xcdr2Mode) (opt0 opt1High : Octet) (body eofPad : Bytes)
    (heof : eofPad.length = XCDR2.padding body.length) :
    (frameModeWith mode opt0 opt1High body eofPad).length = extentForBody mode body.length := by
  cases mode <;>
    simp [frameModeWith, Xcdr2Mode.encapId, Xcdr2Mode.isDelimited, Xcdr2Mode.minHeaderSize,
      extentForBody, heof] <;> omega

/-- Length of canonical `frameMode` equals `extentForBody mode body.length`. -/
theorem frameMode_length (mode : Xcdr2Mode) (body : Bytes) :
    (frameMode mode body).length = extentForBody mode body.length :=
  frameModeWith_length mode 0 0 body _ List.length_replicate

/-- Combining upper 6 option bits (`opt1High &&& 0xFC`) with a 2-bit pad count preserves `pad`
modulo 4. -/
private theorem opt1_mod4 (opt1High : Octet) (pad : Nat) (hpad : pad < 4) :
    ((opt1High &&& (0xFC : Octet)) ||| BitVec.ofNat 8 pad).toNat % 4 = pad := by
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0xFC : Octet).toNat = 252 by decide,
    show (4 : Nat) = 2 ^ 2 by decide,
    Nat.or_mod_two_pow, Nat.and_mod_two_pow]
  have h252 : 252 % 2 ^ 2 = 0 := by decide
  rw [h252, Nat.and_zero, Nat.zero_or, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Low 2 bits of byte 3 in `frameModeWith` recover `XCDR2.padding body.length` regardless of
`opt0`, `opt1High`, and `eofPad`. -/
theorem trailer_frameModeWith (mode : Xcdr2Mode) (opt0 opt1High : Octet) (body eofPad : Bytes) :
    XCDR2.trailer (frameModeWith mode opt0 opt1High body eofPad) = XCDR2.padding body.length := by
  have hpad : XCDR2.padding body.length < 4 := by unfold XCDR2.padding; omega
  have hdrop : (frameModeWith mode opt0 opt1High body eofPad).drop 3 =
      ((opt1High &&& 0xFC) ||| BitVec.ofNat 8 (XCDR2.padding body.length)) ::
        ((if mode.isDelimited then writeWord mode.endian 4 body.length else []) ++
          body ++ eofPad) := by
    cases mode <;> simp [frameModeWith, Xcdr2Mode.encapId, List.append_assoc]
  unfold XCDR2.trailer
  rw [hdrop, List.headD_cons]
  exact opt1_mod4 opt1High (XCDR2.padding body.length) hpad

/-- For every encoded delimited frame (`00 08` BE or `00 09` LE), the `DHEADER` equals the body
byte count (excluding the 4-byte encapsulation header, 4-byte `DHEADER`, and trailing EOF pad),
and total length is `8 + body.length + padding body.length`. -/
theorem delimited_dheader_excludes_headers_and_eof_pad (mode : Xcdr2Mode)
    (hdel : mode.isDelimited = true) (body : Bytes) (fits : body.length < 256 ^ 4) :
    readWord mode.endian (((frameMode mode body).drop 4).take 4) = body.length ∧
    (frameMode mode body).length = 8 + body.length + XCDR2.padding body.length := by
  have hdrop : ((frameMode mode body).drop 4).take 4 = writeWord mode.endian 4 body.length := by
    cases mode <;> simp_all [frameMode, frameModeWith, Xcdr2Mode.encapId,
      Xcdr2Mode.isDelimited, List.append_assoc]
    all_goals exact List.take_left' (length_writeWord _ 4 body.length)
  refine ⟨by rw [hdrop, read_writeWord _ 4 _ fits], ?_⟩
  rw [frameMode_length, extentForBody, Xcdr2Mode.minHeaderSize, hdel]
  rfl

/-- For every encoded `@final` frame (`00 06` BE or `00 07` LE), total length is
`4 + body.length + padding body.length`, divisible by 4, and byte 3's low 2 bits equal
`padding body.length`. -/
theorem final_extent_exact (mode : Xcdr2Mode) (hfin : mode.isDelimited = false) (body : Bytes) :
    (frameMode mode body).length = 4 + body.length + XCDR2.padding body.length ∧
    (frameMode mode body).length % 4 = 0 ∧
    XCDR2.trailer (frameMode mode body) = XCDR2.padding body.length := by
  have hlen : (frameMode mode body).length = 4 + body.length + XCDR2.padding body.length := by
    rw [frameMode_length, extentForBody, Xcdr2Mode.minHeaderSize, hfin]
    rfl
  refine ⟨hlen, ?_, trailer_frameModeWith mode 0 0 body _⟩
  rw [hlen]
  unfold XCDR2.padding
  omega

/-- `extractFrame` recovers `body` from `frameModeWith` for any `opt0`, `opt1High`, and `eofPad`
of length `XCDR2.padding body.length`. -/
theorem extractFrame_frameModeWith (mode : Xcdr2Mode) (maxSize : Nat)
    (opt0 opt1High : Octet) (body eofPad : Bytes)
    (heof : eofPad.length = XCDR2.padding body.length)
    (hdelim : mode.isDelimited = true → body.length < 256 ^ 4)
    (hmax : extentForBody mode body.length ≤ maxSize) :
    extractFrame mode maxSize (frameModeWith mode opt0 opt1High body eofPad) = .ok body := by
  have hlen := frameModeWith_length mode opt0 opt1High body eofPad heof
  have htr := trailer_frameModeWith mode opt0 opt1High body eofPad
  have hge4 : ¬ (frameModeWith mode opt0 opt1High body eofPad).length < 4 := by
    rw [hlen]; cases mode <;>
      simp [extentForBody, Xcdr2Mode.minHeaderSize, Xcdr2Mode.isDelimited] <;> omega
  have htake2 : (frameModeWith mode opt0 opt1High body eofPad).take 2 = mode.encapId := by
    cases mode <;> simp [frameModeWith, Xcdr2Mode.encapId]
  have hnotMut : isMutablePlCdr2 mode.encapId = false := by cases mode <;> decide
  have hmod4 : (frameModeWith mode opt0 opt1High body eofPad).length % 4 = 0 := by
    rw [hlen]
    cases mode <;>
      simp [extentForBody, Xcdr2Mode.minHeaderSize, Xcdr2Mode.isDelimited, XCDR2.padding] <;> omega
  have hnotGt : ¬ (frameModeWith mode opt0 opt1High body eofPad).length > maxSize := by omega
  unfold extractFrame
  dsimp only
  rw [ite_eq_right hge4, htake2, ite_eq_right (by simp [hnotMut]), ite_eq_right (by simp), htr]
  cases hdel : mode.isDelimited with
  | true =>
    have hge8 : ¬ (frameModeWith mode opt0 opt1High body eofPad).length < 8 := by
      rw [hlen, extentForBody, Xcdr2Mode.minHeaderSize, hdel]
      simp only [↓reduceIte]; omega
    have hdh : readWord mode.endian
        (((frameModeWith mode opt0 opt1High body eofPad).drop 4).take 4) = body.length := by
      have hslice : ((frameModeWith mode opt0 opt1High body eofPad).drop 4).take 4 =
          writeWord mode.endian 4 body.length := by
        cases mode <;> simp_all [frameModeWith, Xcdr2Mode.encapId, Xcdr2Mode.isDelimited,
          List.append_assoc]
        all_goals exact List.take_left' (length_writeWord _ 4 body.length)
      rw [hslice, read_writeWord _ 4 _ (hdelim hdel)]
    have heq : (frameModeWith mode opt0 opt1High body eofPad).length =
        8 + body.length + XCDR2.padding body.length := by
      rw [hlen, extentForBody, Xcdr2Mode.minHeaderSize, hdel]; rfl
    have hdrop8 : (frameModeWith mode opt0 opt1High body eofPad).drop 8 = body ++ eofPad := by
      cases mode <;> simp_all [frameModeWith, Xcdr2Mode.encapId, Xcdr2Mode.isDelimited,
        List.append_assoc]
      all_goals exact List.drop_left' (length_writeWord _ 4 body.length)
    rw [ite_eq_left rfl, ite_eq_right hge8, hdh, ite_eq_right (by simp [heq]),
      ite_eq_right (by simp [hmod4]), ite_eq_right hnotGt, hdrop8, List.take_left]
  | false =>
    have hsub : (frameModeWith mode opt0 opt1High body eofPad).length - 4 -
        XCDR2.padding body.length = body.length := by
      rw [hlen, extentForBody, Xcdr2Mode.minHeaderSize, hdel]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hpadLe : ¬ 4 + XCDR2.padding body.length >
        (frameModeWith mode opt0 opt1High body eofPad).length := by
      rw [hlen, extentForBody, Xcdr2Mode.minHeaderSize, hdel]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hdrop4 : (frameModeWith mode opt0 opt1High body eofPad).drop 4 = body ++ eofPad := by
      cases mode <;> simp_all [frameModeWith, Xcdr2Mode.encapId, Xcdr2Mode.isDelimited,
        List.append_assoc]
    rw [ite_eq_right (by simp), ite_eq_right (by simp [hmod4]), ite_eq_right hpadLe,
      ite_eq_right hnotGt, hsub, hdrop4, List.take_left]

/-- Structural facts established whenever `extractFrame` succeeds. -/
theorem extractFrame_sound (mode : Xcdr2Mode) (maxSize : Nat) (bs body : Bytes)
    (hok : extractFrame mode maxSize bs = .ok body) :
    mode.minHeaderSize ≤ bs.length ∧
    bs.take 2 = mode.encapId ∧
    bs.length % 4 = 0 ∧
    bs.length ≤ maxSize ∧
    bs.length = extentForBody mode body.length ∧
    mode.minHeaderSize + body.length ≤ bs.length ∧
    (mode.isDelimited = true →
      body.length = readWord mode.endian ((bs.drop 4).take 4) ∧
      body = (bs.drop 8).take (readWord mode.endian ((bs.drop 4).take 4))) := by
  unfold extractFrame at hok
  dsimp only at hok
  by_cases h4 : bs.length < 4
  · simp [h4] at hok
  rw [ite_eq_right h4] at hok
  by_cases hmut : isMutablePlCdr2 (bs.take 2) = true
  · simp [hmut] at hok
  rw [ite_eq_right hmut] at hok
  by_cases hid : bs.take 2 ≠ mode.encapId
  · simp [hid] at hok
  rw [ite_eq_right hid] at hok
  have hidEq : bs.take 2 = mode.encapId := Decidable.byContradiction hid
  have htrLt : XCDR2.trailer bs < 4 := by unfold XCDR2.trailer; omega
  cases hdel : mode.isDelimited with
  | true =>
    simp only [hdel, ↓reduceIte] at hok
    by_cases h8 : bs.length < 8
    · simp [h8] at hok
    rw [ite_eq_right h8] at hok
    by_cases hsum : bs.length ≠ 8 + readWord mode.endian ((bs.drop 4).take 4) + XCDR2.trailer bs
    · simp [hsum] at hok
    rw [ite_eq_right hsum] at hok
    by_cases hmod4 : bs.length % 4 ≠ 0
    · simp [hmod4] at hok
    rw [ite_eq_right hmod4] at hok
    by_cases hmax : bs.length > maxSize
    · simp [hmax] at hok
    rw [ite_eq_right hmax] at hok
    have hsumEq : bs.length = 8 + readWord mode.endian ((bs.drop 4).take 4) + XCDR2.trailer bs :=
      Decidable.byContradiction hsum
    have hmodEq : bs.length % 4 = 0 := Decidable.byContradiction hmod4
    obtain rfl := Except.ok.inj hok
    have hbodyLen : ((bs.drop 8).take (readWord mode.endian ((bs.drop 4).take 4))).length =
        readWord mode.endian ((bs.drop 4).take 4) := by
      rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
    have hpadEq : XCDR2.trailer bs =
        XCDR2.padding (readWord mode.endian ((bs.drop 4).take 4)) := by
      unfold XCDR2.padding; omega
    refine ⟨by simp [Xcdr2Mode.minHeaderSize, hdel]; omega, hidEq, hmodEq, by omega, ?_, ?_,
      fun _ => ⟨hbodyLen, rfl⟩⟩
    · simp only [extentForBody, Xcdr2Mode.minHeaderSize, hdel, ↓reduceIte, hbodyLen, ← hpadEq]
      omega
    · simp only [Xcdr2Mode.minHeaderSize, hdel, ↓reduceIte, hbodyLen]
      omega
  | false =>
    simp only [hdel, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hmod4 : bs.length % 4 ≠ 0
    · simp [hmod4] at hok
    rw [ite_eq_right hmod4] at hok
    by_cases hpad : 4 + XCDR2.trailer bs > bs.length
    · simp [hpad] at hok
    rw [ite_eq_right hpad] at hok
    by_cases hmax : bs.length > maxSize
    · simp [hmax] at hok
    rw [ite_eq_right hmax] at hok
    have hmodEq : bs.length % 4 = 0 := Decidable.byContradiction hmod4
    obtain rfl := Except.ok.inj hok
    have hbodyLen : ((bs.drop 4).take (bs.length - 4 - XCDR2.trailer bs)).length =
        bs.length - 4 - XCDR2.trailer bs := by
      rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
    have hpadEq : XCDR2.trailer bs = XCDR2.padding (bs.length - 4 - XCDR2.trailer bs) := by
      unfold XCDR2.padding; omega
    refine ⟨by simp [Xcdr2Mode.minHeaderSize, hdel]; omega, hidEq, hmodEq, by omega, ?_, ?_,
      fun h => by simp at h⟩
    · simp only [extentForBody, Xcdr2Mode.minHeaderSize, hdel, Bool.false_eq_true, ↓reduceIte,
        hbodyLen, ← hpadEq]
      omega
    · simp only [Xcdr2Mode.minHeaderSize, hdel, Bool.false_eq_true, ↓reduceIte, hbodyLen]
      omega

/-- Core cursor lemma: `takeAligned` skips any gap of length `alignGap relPos align` (regardless
of its octet contents) and extracts `payload` verbatim. -/
theorem takeAligned_append (relPos align width : Nat) (gapBytes payload tail : Bytes)
    (hg : gapBytes.length = alignGap relPos align) (hp : payload.length = width) :
    takeAligned relPos align width (gapBytes ++ (payload ++ tail)) =
      .ok (payload, relPos + alignGap relPos align + width, tail) := by
  unfold takeAligned
  dsimp only
  have hge : ¬ (gapBytes ++ (payload ++ tail)).length < alignGap relPos align + width := by
    simp [hg, hp]
  rw [ite_eq_right hge, List.drop_left' hg, List.take_left' hp, List.drop_left' hp]

/-- Length of `emitAlignedWith` under any well-sized gap generator. -/
theorem length_emitAlignedWith (gapFill : Nat → Nat → Bytes)
    (hg : ∀ p a, (gapFill p a).length = alignGap p a)
    (relPos align : Nat) (payload : Bytes) :
    (emitAlignedWith gapFill relPos align payload).length =
      alignGap relPos align + payload.length := by
  simp [emitAlignedWith, hg]

/-- `splitPrefix` depends solely on the length of the remaining byte buffer, never its octets. -/
theorem splitPrefix_length_only (p : Nat) (r : XCDR2.Schema) (a b : Bytes)
    (hlen : a.length = b.length) :
    splitPrefix p r a = splitPrefix p r b := by
  induction r generalizing p a b with
  | nil =>
    cases a <;> cases b <;> simp_all [splitPrefix]
  | cons f fs ih =>
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons x xs =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
        unfold splitPrefix
        dsimp only
        rw [hlen]
        by_cases hlt : (y :: ys).length < XCDR2.gap p f + XCDR2.size f
        · rw [ite_eq_left hlt, ite_eq_left hlt]
        · rw [ite_eq_right hlt, ite_eq_right hlt]
          have hdlen : ((x :: xs).drop (XCDR2.gap p f + XCDR2.size f)).length =
              ((y :: ys).drop (XCDR2.gap p f + XCDR2.size f)).length := by
            simp [List.length_drop, hlen]
          rw [ih _ _ _ hdlen]

/-- If `splitPrefix p r body = .ok (pre, suf)`, then `r = pre ++ suf`,
`bodyLength p pre = body.length`, and every omitted field in `suf` is optional. -/
theorem splitPrefix_sound (p : Nat) (r pre suf : XCDR2.Schema) (body : Bytes)
    (hok : splitPrefix p r body = .ok (pre, suf)) :
    r = pre ++ suf ∧ XCDR2.bodyLength p pre = body.length ∧ suf.all (!·.mandatory) = true := by
  induction r generalizing p pre suf body with
  | nil =>
    cases body with
    | nil =>
      simp [splitPrefix] at hok
      obtain ⟨rfl, rfl⟩ := hok
      simp [XCDR2.bodyLength]
    | cons _ _ => simp [splitPrefix] at hok
  | cons f fs ih =>
    cases body with
    | nil =>
      unfold splitPrefix at hok
      by_cases hopt : (f :: fs).all (!·.mandatory) = true
      · simp [hopt] at hok
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨rfl, rfl, hopt⟩
      · simp [hopt] at hok
    | cons x xs =>
      unfold splitPrefix at hok
      dsimp only at hok
      by_cases hlt : (x :: xs).length < XCDR2.gap p f + XCDR2.size f
      · rw [ite_eq_left hlt] at hok; cases hok
      rw [ite_eq_right hlt] at hok
      cases hrec : splitPrefix (p + (XCDR2.gap p f + XCDR2.size f)) fs
          ((x :: xs).drop (XCDR2.gap p f + XCDR2.size f)) with
      | error _ => simp [hrec] at hok
      | ok pair =>
        cases pair with | mk pre' suf' =>
        simp [hrec] at hok
        obtain ⟨rfl, rfl⟩ := hok
        obtain ⟨hr, hlen, hopt⟩ := ih _ pre' suf' _ hrec
        refine ⟨by simp [hr], ?_, hopt⟩
        simp only [XCDR2.bodyLength, hlen, List.length_drop]
        omega

/-- Varying internal alignment gap octets (`SameFields`), trailing EOF pad octets, `opt0`, and
the upper 6 bits of `opt1` leaves `decodePayload` completely invariant across all four modes
and both evolution policies. -/
theorem payload_padding_irrelevant (e : InteropEndpoint) (a b : Bytes)
    (len : a.length = b.length) (idEq : a.take 2 = b.take 2)
    (padEq : XCDR2.trailer a = XCDR2.trailer b)
    (dhEq : e.mode.isDelimited = true →
      readWord e.mode.endian ((a.drop 4).take 4) = readWord e.mode.endian ((b.drop 4).take 4))
    (fieldsEq : ∀ ba bb, extractFrame e.mode e.maxSize a = .ok ba →
      extractFrame e.mode e.maxSize b = .ok bb →
      (∀ w ∈ interopWriters e, XCDR2.bodyLength e.mode.bodyOrigin w = ba.length →
        XCDR2.SameFields e.mode.bodyOrigin w ba bb) ∧
      (∀ pre suf, splitPrefix 4 e.reader ba = .ok (pre, suf) →
        XCDR2.SameFields 4 pre ba bb) ∧
      (XCDR2.bodyLength 4 e.reader ≤ ba.length → XCDR2.SameFields 4 e.reader ba bb)) :
    decodePayload e a = decodePayload e b := by
  have hexErr : ∀ err, extractFrame e.mode e.maxSize a = .error err →
      extractFrame e.mode e.maxSize b = .error err := by
    intro err ha
    unfold extractFrame at ha ⊢
    dsimp only at ha ⊢
    rw [← len, ← idEq, ← padEq]
    by_cases h4 : a.length < 4
    · rw [ite_eq_left h4] at ha ⊢; exact ha
    rw [ite_eq_right h4] at ha ⊢
    by_cases hmut : isMutablePlCdr2 (a.take 2) = true
    · rw [ite_eq_left hmut] at ha ⊢; exact ha
    rw [ite_eq_right hmut] at ha ⊢
    by_cases hid : a.take 2 ≠ e.mode.encapId
    · rw [ite_eq_left hid] at ha ⊢; exact ha
    rw [ite_eq_right hid] at ha ⊢
    cases hdel : e.mode.isDelimited with
    | true =>
      have hdh := dhEq hdel
      simp only [hdel, ↓reduceIte, ← hdh] at ha ⊢
      by_cases h8 : a.length < 8
      · rw [ite_eq_left h8] at ha ⊢; exact ha
      rw [ite_eq_right h8] at ha ⊢
      by_cases hs : a.length ≠ 8 + readWord e.mode.endian ((a.drop 4).take 4) + XCDR2.trailer a
      · rw [ite_eq_left hs] at ha ⊢; exact ha
      rw [ite_eq_right hs] at ha ⊢
      by_cases hm4 : a.length % 4 ≠ 0
      · rw [ite_eq_left hm4] at ha ⊢; exact ha
      rw [ite_eq_right hm4] at ha ⊢
      by_cases hmx : a.length > e.maxSize
      · rw [ite_eq_left hmx] at ha ⊢; exact ha
      rw [ite_eq_right hmx] at ha; cases ha
    | false =>
      simp only [hdel, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      by_cases hm4 : a.length % 4 ≠ 0
      · rw [ite_eq_left hm4] at ha ⊢; exact ha
      rw [ite_eq_right hm4] at ha ⊢
      by_cases hp : 4 + XCDR2.trailer a > a.length
      · rw [ite_eq_left hp] at ha ⊢; exact ha
      rw [ite_eq_right hp] at ha ⊢
      by_cases hmx : a.length > e.maxSize
      · rw [ite_eq_left hmx] at ha ⊢; exact ha
      rw [ite_eq_right hmx] at ha; cases ha
  have hexOk : ∀ ba, extractFrame e.mode e.maxSize a = .ok ba →
      ∃ bb, extractFrame e.mode e.maxSize b = .ok bb ∧ ba.length = bb.length := by
    intro ba ha
    obtain ⟨hmin, hid, hmod4, hmax, _, _, _⟩ := extractFrame_sound e.mode e.maxSize a ba ha
    have h4a : ¬ a.length < 4 := by
      cases hm : e.mode <;>
        simp [hm, Xcdr2Mode.minHeaderSize, Xcdr2Mode.isDelimited] at hmin <;> omega
    have h4b : ¬ b.length < 4 := by omega
    have hnotMut : isMutablePlCdr2 e.mode.encapId = false := by cases e.mode <;> decide
    unfold extractFrame at ha ⊢
    dsimp only at ha ⊢
    rw [ite_eq_right h4a, hid, ite_eq_right (by simp [hnotMut]), ite_eq_right (by simp)] at ha
    rw [ite_eq_right h4b, ← idEq, hid, ite_eq_right (by simp [hnotMut]), ite_eq_right (by simp),
      ← padEq]
    cases hdel : e.mode.isDelimited with
    | true =>
      have hdh := dhEq hdel
      simp only [hdel, ↓reduceIte] at ha ⊢
      rw [← len, ← hdh]
      by_cases h8 : a.length < 8
      · simp [h8] at ha
      rw [ite_eq_right h8] at ha ⊢
      by_cases hsum : a.length ≠ 8 + readWord e.mode.endian ((a.drop 4).take 4) + XCDR2.trailer a
      · simp [hsum] at ha
      rw [ite_eq_right hsum] at ha ⊢
      rw [ite_eq_right (by simp [hmod4]), ite_eq_right (by omega)] at ha ⊢
      obtain rfl := Except.ok.inj ha
      have hsumEq : a.length = 8 + readWord e.mode.endian ((a.drop 4).take 4) + XCDR2.trailer a :=
        Decidable.byContradiction hsum
      refine ⟨_, rfl, ?_⟩
      rw [List.length_take_of_le (by rw [List.length_drop]; omega),
          List.length_take_of_le (by rw [List.length_drop]; omega)]
    | false =>
      simp only [hdel, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      rw [← len]
      rw [ite_eq_right (by simp [hmod4])] at ha ⊢
      by_cases hpad : 4 + XCDR2.trailer a > a.length
      · simp [hpad] at ha
      rw [ite_eq_right hpad, ite_eq_right (by omega)] at ha ⊢
      obtain rfl := Except.ok.inj ha
      refine ⟨_, rfl, ?_⟩
      rw [List.length_take_of_le (by rw [List.length_drop]; omega),
          List.length_take_of_le (by rw [List.length_drop]; omega)]
  cases ha : extractFrame e.mode e.maxSize a with
  | error err =>
    have hb := hexErr err ha
    simp [decodePayload, ha, hb]
  | ok ba =>
    obtain ⟨bb, hb, hbl⟩ := hexOk ba ha
    obtain ⟨hW, hPre, hR⟩ := fieldsEq ba bb ha hb
    unfold decodePayload
    rw [ha, hb]
    dsimp only
    by_cases hready : coreEndpointReady e = true
    · simp only [hready, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hdel : e.mode.isDelimited with
      | false =>
        have horig : e.mode.bodyOrigin = 0 := by simp [Xcdr2Mode.bodyOrigin, hdel]
        simp only [Bool.not_false, ↓reduceIte, hbl]
        by_cases hlt : bb.length < bodyLengthMode e.mode e.reader
        · simp [hlt]
        · by_cases hgt : bb.length > bodyLengthMode e.mode e.reader
          · simp [hlt, hgt]
          · have heq : XCDR2.bodyLength 0 e.reader = ba.length := by
              simp only [bodyLengthMode, horig] at hlt hgt; omega
            have hsame := hW e.reader List.mem_cons_self (by simpa [horig] using heq)
            rw [horig] at hsame
            obtain ⟨hs, he⟩ := XCDR2.ignore_gaps 0 e.reader.length e.reader ba bb
              (by omega) (by omega) hsame
            simp [hlt, hgt, hs, he]
      | true =>
        have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hev : e.evolution with
        | closedDeclared =>
          simp only [hbl]
          cases hfind : (interopWriters e).find?
              (fun w => decide (XCDR2.bodyLength 4 w = bb.length)) with
          | none => rfl
          | some w =>
            have hmem := List.mem_of_find?_eq_some hfind
            have hwlen : XCDR2.bodyLength 4 w = ba.length := by
              have := find?_bodyLength_eq _ _ _ hfind; omega
            have hsame := hW w hmem (by simpa [horig] using hwlen)
            rw [horig] at hsame
            obtain ⟨hs, he⟩ := XCDR2.ignore_gaps 4 e.reader.length w ba bb
              (by omega) (by omega) hsame
            simp [hs, materializeAt, he]
        | boundedOpenSuffix maxSkip =>
          simp only [hbl]
          by_cases heq : bb.length = XCDR2.bodyLength 4 e.reader
          · have hsame := hR (by omega)
            obtain ⟨hs, he⟩ := XCDR2.ignore_gaps 4 e.reader.length e.reader ba bb
              (by omega) (by omega) hsame
            simp [heq, hs, he]
          · by_cases hlt : bb.length < XCDR2.bodyLength 4 e.reader
            · have hemp : ba.isEmpty = bb.isEmpty := by
                cases ba <;> cases bb <;> simp_all
              simp only [heq, ↓reduceIte, hlt, hemp]
              by_cases hbbE : bb.isEmpty = true
              · simp [hbbE]
              · simp only [hbbE, Bool.false_eq_true, ↓reduceIte]
                rw [splitPrefix_length_only 4 e.reader ba bb hbl]
                cases hsp : splitPrefix 4 e.reader bb with
                | error _ => rfl
                | ok pair =>
                  cases pair with | mk pre suf =>
                  have hspA : splitPrefix 4 e.reader ba = .ok (pre, suf) := by
                    rw [splitPrefix_length_only 4 e.reader ba bb hbl, hsp]
                  obtain ⟨_, hpreLen, _⟩ := splitPrefix_sound 4 e.reader pre suf ba hspA
                  have hsame := hPre pre suf hspA
                  obtain ⟨hs, he⟩ := XCDR2.ignore_gaps 4 pre.length pre ba bb
                    (by omega) (by omega) hsame
                  simp [hs, he]
            · simp only [heq, ↓reduceIte, hlt]
              by_cases hre : e.reader.isEmpty = true
              · simp [hre]
              · simp only [hre, Bool.false_eq_true, ↓reduceIte]
                cases hfind : e.alternatives.find?
                    (fun w => decide (XCDR2.bodyLength 4 w = bb.length)) with
                | some w =>
                  have hmem : w ∈ interopWriters e :=
                    List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfind)
                  have hwlen : XCDR2.bodyLength 4 w = ba.length := by
                    have := find?_bodyLength_eq _ _ _ hfind; omega
                  have hsame := hW w hmem (by simpa [horig] using hwlen)
                  rw [horig] at hsame
                  obtain ⟨hs, he⟩ := XCDR2.ignore_gaps 4 e.reader.length w ba bb
                    (by omega) (by omega) hsame
                  simp [hs, he]
                | none =>
                  by_cases hsk : bb.length - XCDR2.bodyLength 4 e.reader > maxSkip
                  · simp [hsk]
                  · simp only [hsk, ↓reduceIte]
                    have hsame := hR (by omega)
                    obtain ⟨hs, he⟩ := XCDR2.ignore_gaps 4 e.reader.length e.reader ba bb
                      (by omega) (by omega) hsame
                    simp [hs, he]
    · simp [hready]

/-! ## 3. Strings and OMG IDL4 metadata envelopes (`UUID`, `UUri`, `UAttributes`) -/

/-- `encodeStringWith` round-trips under `decodeStringAt` for any well-sized gap generator
`gapFill`, proving both string round-trip and internal-gap padding irrelevance at once. -/
theorem decodeStringAt_encodeStringWith (gapFill : Nat → Nat → Bytes)
    (hg : ∀ p a, (gapFill p a).length = alignGap p a)
    (e : Endian) (relPos maxBytes : Nat) (s : String) (tail : Bytes)
    (hv : validStringForEncode maxBytes s = true) :
    decodeStringAt e relPos maxBytes (encodeStringWith gapFill e relPos s ++ tail) =
      .ok (s, relPos + (encodeStringWith gapFill e relPos s).length, tail) := by
  simp only [validStringForEncode, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hv
  obtain ⟨hnoNul, hmax, h32⟩ := hv
  let bs := stringToUtf8 s
  have hrew : encodeStringWith gapFill e relPos s ++ tail =
      gapFill relPos 4 ++ (writeWord e 4 (bs.length + 1) ++ ((bs ++ [0]) ++ tail)) := by
    simp [encodeStringWith, emitAlignedWith, bs, List.append_assoc]
  unfold decodeStringAt
  rw [hrew, takeAligned_append relPos 4 4 _ _ _ (hg relPos 4) (length_writeWord e 4 _)]
  dsimp only
  rw [read_writeWord e 4 (bs.length + 1) h32]
  have hne0 : ¬ bs.length + 1 = 0 := by omega
  have hge : ¬ ((bs ++ [0]) ++ tail).length < bs.length + 1 := by simp
  have htake : ((bs ++ [0]) ++ tail).take (bs.length + 1) = bs ++ [0] :=
    List.take_left' (by simp)
  have hdrop : ((bs ++ [0]) ++ tail).drop (bs.length + 1) = tail :=
    List.drop_left' (by simp)
  have hcontent : (bs ++ [0]).take bs.length = bs := List.take_left
  have hnul : ((bs ++ [0]).drop bs.length).headD 1 = (0 : Octet) := by
    rw [List.drop_left]; rfl
  have hnotGt : ¬ bs.length > maxBytes := Nat.not_lt.mpr hmax
  have hpos : relPos + alignGap relPos 4 + 4 + (bs.length + 1) =
      relPos + (encodeStringWith gapFill e relPos s).length := by
    simp only [encodeStringWith, emitAlignedWith, List.length_append, hg,
      length_writeWord, List.length_cons, List.length_nil, bs]
    omega
  have hnoNul' : ¬ bs.contains 0 = true := by rw [hnoNul]; decide
  rw [ite_eq_right hne0, ite_eq_right hge, htake, hdrop, Nat.add_sub_cancel, hcontent, hnul,
    ite_eq_right (by simp), ite_eq_right hnoNul', ite_eq_right hnotGt,
    utf8ToString_stringToUtf8, hpos]

/-- Every NUL-free UTF-8 string within bounds round-trips under both BE and LE, and the empty
string `""` encodes with wire byte count `1` and single terminator `[0x00]`. -/
theorem string_round_trip (e : Endian) (relPos maxBytes : Nat) (s : String) (tail : Bytes)
    (hv : validStringForEncode maxBytes s = true) :
    decodeStringAt e relPos maxBytes (encodeStringRaw e relPos s ++ tail) =
      .ok (s, relPos + (encodeStringRaw e relPos s).length, tail) ∧
    encodeStringRaw e 0 "" = writeWord e 4 1 ++ [0] := by
  refine ⟨decodeStringAt_encodeStringWith zeroGap (fun p a => List.length_replicate)
    e relPos maxBytes s tail hv, ?_⟩
  simp [encodeStringRaw, encodeStringWith, emitAlignedWith, zeroGap, alignGap,
    stringToUtf8, uint8ToOctets]

/-- Counted string with declared length `0` is refused with `.invalidStringZeroLength`. -/
theorem string_refuses_zero_len (e : Endian) (relPos maxBytes : Nat)
    (gapBytes tail : Bytes) (hg : gapBytes.length = alignGap relPos 4) :
    decodeStringAt e relPos maxBytes (gapBytes ++ (writeWord e 4 0 ++ tail)) =
      .error .invalidStringZeroLength := by
  unfold decodeStringAt
  rw [takeAligned_append relPos 4 4 _ _ _ hg (length_writeWord e 4 0)]
  dsimp only
  rw [read_writeWord e 4 0 (by decide)]
  rfl

/-- Counted string whose declared final octet is non-zero is refused with
`.invalidStringMissingNul`. -/
theorem string_refuses_missing_nul (e : Endian) (relPos maxBytes : Nat)
    (gapBytes content tail : Bytes) (lastByte : Octet)
    (hg : gapBytes.length = alignGap relPos 4)
    (h32 : content.length + 1 < 256 ^ 4) (hbad : lastByte ≠ 0) :
    decodeStringAt e relPos maxBytes
      (gapBytes ++ (writeWord e 4 (content.length + 1) ++ ((content ++ [lastByte]) ++ tail))) =
      .error .invalidStringMissingNul := by
  unfold decodeStringAt
  rw [takeAligned_append relPos 4 4 _ _ _ hg (length_writeWord e 4 _)]
  dsimp only
  rw [read_writeWord e 4 _ h32]
  have hne0 : ¬ content.length + 1 = 0 := by omega
  have hge : ¬ ((content ++ [lastByte]) ++ tail).length < content.length + 1 := by simp
  have htake : ((content ++ [lastByte]) ++ tail).take (content.length + 1) =
      content ++ [lastByte] := List.take_left' (by simp)
  have hnul : ((content ++ [lastByte]).drop content.length).headD 1 = lastByte := by
    rw [List.drop_left]; rfl
  rw [ite_eq_right hne0, ite_eq_right hge, htake, Nat.add_sub_cancel, hnul, ite_eq_left hbad]

/-- Counted string containing an interior `0x00` before its trailing NUL is refused with
`.invalidStringInteriorNul`. -/
theorem string_refuses_interior_nul (e : Endian) (relPos maxBytes : Nat)
    (gapBytes content tail : Bytes) (hg : gapBytes.length = alignGap relPos 4)
    (h32 : content.length + 1 < 256 ^ 4) (hin : content.contains 0 = true) :
    decodeStringAt e relPos maxBytes
      (gapBytes ++ (writeWord e 4 (content.length + 1) ++ ((content ++ [0]) ++ tail))) =
      .error .invalidStringInteriorNul := by
  unfold decodeStringAt
  rw [takeAligned_append relPos 4 4 _ _ _ hg (length_writeWord e 4 _)]
  dsimp only
  rw [read_writeWord e 4 _ h32]
  have hne0 : ¬ content.length + 1 = 0 := by omega
  have hge : ¬ ((content ++ [0]) ++ tail).length < content.length + 1 := by simp
  have htake : ((content ++ [0]) ++ tail).take (content.length + 1) = content ++ [0] :=
    List.take_left' (by simp)
  have hcontent : (content ++ [0]).take content.length = content := List.take_left
  have hnul : ((content ++ [0]).drop content.length).headD 1 = (0 : Octet) := by
    rw [List.drop_left]; rfl
  rw [ite_eq_right hne0, ite_eq_right hge, htake, Nat.add_sub_cancel, hcontent, hnul,
    ite_eq_right (by simp), ite_eq_left hin]

/-- Truncated string length header or truncated string payload returns `.error .truncated`. -/
theorem string_refuses_truncated (e : Endian) (relPos maxBytes : Nat) :
    (∀ rem, rem.length < alignGap relPos 4 + 4 →
      decodeStringAt e relPos maxBytes rem = .error .truncated) ∧
    (∀ gapBytes body : Bytes, ∀ n : Nat,
      gapBytes.length = alignGap relPos 4 → 0 < n → n < 256 ^ 4 → body.length < n →
      decodeStringAt e relPos maxBytes (gapBytes ++ (writeWord e 4 n ++ body)) =
        .error .truncated) := by
  constructor
  · intro rem hshort
    simp [decodeStringAt, takeAligned, hshort]
  · intro gapBytes body n hg hpos h32 hshort
    unfold decodeStringAt
    rw [takeAligned_append relPos 4 4 _ _ _ hg (length_writeWord e 4 n)]
    dsimp only
    rw [read_writeWord e 4 n h32, ite_eq_right (by omega), ite_eq_left hshort]

/-- `decodeOptAt` inverts `encodeOptAt` for any sound inner codec. -/
theorem decodeOptAt_encodeOptAt {α : Type} (relPos : Nat) (opt : Option α) (tail : Bytes)
    (enc : Nat → α → Bytes)
    (dec : Nat → Bytes → Except DecodeError (α × Nat × Bytes))
    (hinner : ∀ v, opt = some v →
      dec (relPos + 1) (enc (relPos + 1) v ++ tail) =
        .ok (v, relPos + 1 + (enc (relPos + 1) v).length, tail)) :
    decodeOptAt relPos (encodeOptAt relPos opt enc ++ tail) dec =
      .ok (opt, relPos + (encodeOptAt relPos opt enc).length, tail) := by
  cases opt with
  | none => simp [encodeOptAt, decodeOptAt]
  | some v =>
    have hv := hinner v rfl
    simp only [encodeOptAt, List.cons_append, decodeOptAt, show (1 : Octet) ≠ 0 by decide,
      ↓reduceIte, hv, List.length_cons]
    have hpos : relPos + 1 + (enc (relPos + 1) v).length =
        relPos + ((enc (relPos + 1) v).length + 1) := by omega
    rw [hpos]

/-- `decodeUuidAt` inverts `encodeUuidWith` for any well-sized gap generator. -/
theorem decodeUuidAt_encodeUuidWith (gapFill : Nat → Nat → Bytes)
    (hg : ∀ p a, (gapFill p a).length = alignGap p a)
    (e : Endian) (relPos : Nat) (id : Basics.UUID) (tail : Bytes) :
    decodeUuidAt e relPos (encodeUuidWith gapFill e relPos id ++ tail) =
      .ok (id, relPos + (encodeUuidWith gapFill e relPos id).length, tail) := by
  cases id with | mk msb lsb =>
  let b1 := emitAlignedWith gapFill relPos 4 (writeWord e 8 msb.val)
  let b2 := emitAlignedWith gapFill (relPos + b1.length) 4 (writeWord e 8 lsb.val)
  have h1len : relPos + alignGap relPos 4 + 8 = relPos + b1.length := by
    simp [b1, length_emitAlignedWith gapFill hg]; omega
  have h2len : relPos + b1.length + alignGap (relPos + b1.length) 4 + 8 =
      relPos + (b1 ++ b2).length := by
    simp [b2, length_emitAlignedWith gapFill hg]; omega
  have hmsb : msb.val < 256 ^ 8 := msb.isLt
  have hlsb : lsb.val < 256 ^ 8 := lsb.isLt
  have hrew1 : encodeUuidWith gapFill e relPos ⟨msb, lsb⟩ ++ tail =
      gapFill relPos 4 ++ (writeWord e 8 msb.val ++ (b2 ++ tail)) := by
    simp [encodeUuidWith, b1, b2, emitAlignedWith, List.append_assoc]
  have hrew2 : b2 ++ tail = gapFill (relPos + b1.length) 4 ++ (writeWord e 8 lsb.val ++ tail) := by
    simp [b2, emitAlignedWith, List.append_assoc]
  unfold decodeUuidAt
  rw [hrew1, takeAligned_append relPos 4 8 _ _ _ (hg relPos 4) (length_writeWord e 8 _)]
  dsimp only
  rw [h1len, hrew2, takeAligned_append (relPos + b1.length) 4 8 _ _ _
    (hg (relPos + b1.length) 4) (length_writeWord e 8 _)]
  dsimp only
  rw [read_writeWord e 8 _ hmsb, read_writeWord e 8 _ hlsb, h2len]
  have hf1 : Fin.ofNat (2 ^ 64) msb.val = msb := by
    ext; simp [Fin.ofNat, Nat.mod_eq_of_lt msb.isLt]
  have hf2 : Fin.ofNat (2 ^ 64) lsb.val = lsb := by
    ext; simp [Fin.ofNat, Nat.mod_eq_of_lt lsb.isLt]
  rw [hf1, hf2]
  rfl

/-- `decodeUriAt` inverts `encodeUriWith` for any well-sized gap generator when representable. -/
theorem decodeUriAt_encodeUriWith (gapFill : Nat → Nat → Bytes)
    (hg : ∀ p a, (gapFill p a).length = alignGap p a)
    (e : Endian) (relPos : Nat) (u : Basics.UUri) (tail : Bytes)
    (hv : uriRepresentable u = true) :
    decodeUriAt e relPos (encodeUriWith gapFill e relPos u ++ tail) =
      .ok (u, relPos + (encodeUriWith gapFill e relPos u).length, tail) := by
  cases u with | mk auth tid iid maj rid =>
  let b0 := encodeStringWith gapFill e relPos auth
  let p1 := relPos + b0.length
  let b1 := emitAlignedWith gapFill p1 2 (writeWord e 2 tid.val)
  let p2 := p1 + b1.length
  let b2 := emitAlignedWith gapFill p2 2 (writeWord e 2 iid.val)
  let p3 := p2 + b2.length
  let b3 := emitAlignedWith gapFill p3 1 [BitVec.ofNat 8 maj.val]
  let p4 := p3 + b3.length
  let b4 := emitAlignedWith gapFill p4 2 (writeWord e 2 rid.val)
  have hp2 : p1 + alignGap p1 2 + 2 = p2 := by
    simp [p2, b1, length_emitAlignedWith gapFill hg]; omega
  have hp3 : p2 + alignGap p2 2 + 2 = p3 := by
    simp [p3, b2, length_emitAlignedWith gapFill hg]; omega
  have hp4 : p3 + alignGap p3 1 + 1 = p4 := by
    simp [p4, b3, length_emitAlignedWith gapFill hg]; omega
  have hp5 : p4 + alignGap p4 2 + 2 =
      relPos + (b0 ++ b1 ++ b2 ++ b3 ++ b4).length := by
    simp [p4, p3, p2, p1, b4, length_emitAlignedWith gapFill hg]; omega
  have hrew0 : encodeUriWith gapFill e relPos ⟨auth, tid, iid, maj, rid⟩ ++ tail =
      b0 ++ (b1 ++ b2 ++ b3 ++ b4 ++ tail) := by
    simp [encodeUriWith, b0, b1, b2, b3, b4, p1, p2, p3, p4, List.append_assoc]
  have hrew1 : b1 ++ b2 ++ b3 ++ b4 ++ tail =
      gapFill p1 2 ++ (writeWord e 2 tid.val ++ (b2 ++ b3 ++ b4 ++ tail)) := by
    simp [b1, emitAlignedWith, List.append_assoc]
  have hrew2 : b2 ++ b3 ++ b4 ++ tail =
      gapFill p2 2 ++ (writeWord e 2 iid.val ++ (b3 ++ b4 ++ tail)) := by
    simp [b2, emitAlignedWith, List.append_assoc]
  have hrew3 : b3 ++ b4 ++ tail =
      gapFill p3 1 ++ ([BitVec.ofNat 8 maj.val] ++ (b4 ++ tail)) := by
    simp [b3, emitAlignedWith, List.append_assoc]
  have hrew4 : b4 ++ tail = gapFill p4 2 ++ (writeWord e 2 rid.val ++ tail) := by
    simp [b4, emitAlignedWith, List.append_assoc]
  unfold decodeUriAt
  rw [hrew0, decodeStringAt_encodeStringWith gapFill hg e relPos 128 auth _ hv]
  dsimp only
  change (match takeAligned p1 2 2 (b1 ++ b2 ++ b3 ++ b4 ++ tail) with
    | Except.error err => Except.error err
    | Except.ok (bType, p2', r2) =>
      match takeAligned p2' 2 2 r2 with
      | Except.error err => Except.error err
      | Except.ok (bInst, p3', r3) =>
        match takeAligned p3' 1 1 r3 with
        | Except.error err => Except.error err
        | Except.ok (bMaj, p4', r4) =>
          match takeAligned p4' 2 2 r4 with
          | Except.error err => Except.error err
          | Except.ok (bRes, p5', r5) =>
            match Basics.UUri.fromFields? auth (readWord e bType) (readWord e bInst)
                (readWord e bMaj) (readWord e bRes) with
            | some u => Except.ok (u, p5', r5)
            | none => Except.error DecodeError.lengthMismatch) = _
  rw [hrew1, takeAligned_append p1 2 2 _ _ _ (hg p1 2) (length_writeWord e 2 _)]
  dsimp only
  rw [hp2, hrew2, takeAligned_append p2 2 2 _ _ _ (hg p2 2) (length_writeWord e 2 _)]
  dsimp only
  rw [hp3, hrew3, takeAligned_append p3 1 1 _ _ _ (hg p3 1) rfl]
  dsimp only
  rw [hp4, hrew4, takeAligned_append p4 2 2 _ _ _ (hg p4 2) (length_writeWord e 2 _)]
  dsimp only
  rw [hp5]
  have htid : readWord e (writeWord e 2 tid.val) = tid.val := read_writeWord e 2 _ tid.isLt
  have hiid : readWord e (writeWord e 2 iid.val) = iid.val := read_writeWord e 2 _ iid.isLt
  have hrid : readWord e (writeWord e 2 rid.val) = rid.val := read_writeWord e 2 _ rid.isLt
  have hmaj : readWord e [BitVec.ofNat 8 maj.val] = maj.val := by
    cases e <;> simp [readWord, readBE, readLE]
  rw [htid, hiid, hmaj, hrid]
  simp only [Basics.UUri.fromFields?, tid.isLt, iid.isLt, maj.isLt, rid.isLt, and_self,
    ↓reduceDIte]
  rfl

/-- `decodeAttributesAt` inverts `encodeAttributesWith` for any well-sized gap generator across
all 12 fields and all `@optional` presence combinations. -/
theorem decodeAttributesAt_encodeAttributesWith (gapFill : Nat → Nat → Bytes)
    (hg : ∀ p a, (gapFill p a).length = alignGap p a)
    (e : Endian) (relPos maxStrBytes : Nat) (a : DecodedAttributes) (tail : Bytes)
    (hv : attributesRepresentable maxStrBytes a = true) :
    decodeAttributesAt e relPos maxStrBytes (encodeAttributesWith gapFill e relPos a ++ tail) =
      .ok (a, relPos + (encodeAttributesWith gapFill e relPos a).length, tail) := by
  simp only [attributesRepresentable, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hsrc, hdst⟩, htok⟩, htr⟩ := hv
  cases a with
  | mk id kind src dst prio ttl perm comm reqid tok tr enc =>
  dsimp only at hsrc hdst htok htr
  let b1 := encodeOptAt relPos id (encodeUuidWith gapFill e)
  let p2 := relPos + b1.length
  let b2 := emitAlignedWith gapFill p2 4 (writeI32 e kind)
  let p3 := p2 + b2.length
  let b3 := encodeOptAt p3 src (encodeUriWith gapFill e)
  let p4 := p3 + b3.length
  let b4 := encodeOptAt p4 dst (encodeUriWith gapFill e)
  let p5 := p4 + b4.length
  let b5 := emitAlignedWith gapFill p5 4 (writeI32 e prio)
  let p6 := p5 + b5.length
  let b6 := emitAlignedWith gapFill p6 4 (writeWord e 4 ttl.val)
  let p7 := p6 + b6.length
  let b7 := encodeOptAt p7 perm (fun p n => emitAlignedWith gapFill p 4 (writeWord e 4 n.val))
  let p8 := p7 + b7.length
  let b8 := encodeOptAt p8 comm (fun p c => emitAlignedWith gapFill p 4 (writeI32 e c))
  let p9 := p8 + b8.length
  let b9 := encodeOptAt p9 reqid (encodeUuidWith gapFill e)
  let p10 := p9 + b9.length
  let b10 := encodeOptAt p10 tok (encodeStringWith gapFill e)
  let p11 := p10 + b10.length
  let b11 := encodeOptAt p11 tr (encodeStringWith gapFill e)
  let p12 := p11 + b11.length
  let b12 := encodeOptAt p12 enc (fun p x => emitAlignedWith gapFill p 2 (writeWord e 2 x.val))
  have hp3 : p2 + alignGap p2 4 + 4 = p3 := by
    simp [p3, b2, length_emitAlignedWith gapFill hg]; omega
  have hp6 : p5 + alignGap p5 4 + 4 = p6 := by
    simp [p6, b5, length_emitAlignedWith gapFill hg]; omega
  have hp7 : p6 + alignGap p6 4 + 4 = p7 := by
    simp [p7, b6, length_emitAlignedWith gapFill hg]; omega
  have hp13 : p12 + b12.length = relPos +
      (b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12).length := by
    simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2]; omega
  have hrew : encodeAttributesWith gapFill e relPos
      ⟨id, kind, src, dst, prio, ttl, perm, comm, reqid, tok, tr, enc⟩ ++ tail =
      b1 ++ (b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail) := by
    simp [encodeAttributesWith, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
      p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, List.append_assoc]
  unfold decodeAttributesAt
  rw [hrew, decodeOptAt_encodeOptAt relPos id _ _ _ (fun v _ =>
    decodeUuidAt_encodeUuidWith gapFill hg e (relPos + 1) v _)]
  dsimp only
  have hr2 : b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail =
      gapFill p2 4 ++ (writeI32 e kind ++
        (b3 ++ (b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail))) := by
    simp [b2, emitAlignedWith, List.append_assoc]
  rw [hr2, takeAligned_append p2 4 4 _ _ _ (hg p2 4) (length_writeI32 e kind)]
  dsimp only
  rw [hp3, decodeOptAt_encodeOptAt p3 src _ _ _ (fun v hv => by
    have hvu : uriRepresentable v = true := by simpa [hv] using hsrc
    exact decodeUriAt_encodeUriWith gapFill hg e (p3 + 1) v _ hvu)]
  dsimp only
  have hr4 : b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail =
      b4 ++ (b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail) := by
    simp [List.append_assoc]
  rw [hr4, decodeOptAt_encodeOptAt p4 dst _ _ _ (fun v hv => by
    have hvu : uriRepresentable v = true := by simpa [hv] using hdst
    exact decodeUriAt_encodeUriWith gapFill hg e (p4 + 1) v _ hvu)]
  dsimp only
  have hr5 : b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail =
      gapFill p5 4 ++ (writeI32 e prio ++
        (b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail)) := by
    simp [b5, emitAlignedWith, List.append_assoc]
  rw [hr5, takeAligned_append p5 4 4 _ _ _ (hg p5 4) (length_writeI32 e prio)]
  dsimp only
  rw [hp6]
  have hr6 : b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail =
      gapFill p6 4 ++ (writeWord e 4 ttl.val ++
        (b7 ++ (b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail))) := by
    simp [b6, emitAlignedWith, List.append_assoc]
  rw [hr6, takeAligned_append p6 4 4 _ _ _ (hg p6 4) (length_writeWord e 4 _)]
  dsimp only
  rw [hp7, decodeOptAt_encodeOptAt p7 perm _ _ _ (fun n _ => by
    have hrewn : emitAlignedWith gapFill (p7 + 1) 4 (writeWord e 4 n.val) ++
        (b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail) =
        gapFill (p7 + 1) 4 ++ (writeWord e 4 n.val ++
          (b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail)) := by
      simp [emitAlignedWith, List.append_assoc]
    rw [hrewn, takeAligned_append (p7 + 1) 4 4 _ _ _ (hg (p7 + 1) 4) (length_writeWord e 4 _)]
    dsimp only
    rw [read_writeWord e 4 n.val n.isLt, length_emitAlignedWith gapFill hg, length_writeWord]
    have hfn : Fin.ofNat (2 ^ 32) n.val = n := by
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt n.isLt]
    rw [hfn, Nat.add_assoc])]
  dsimp only
  have hr8 : b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ tail =
      b8 ++ (b9 ++ (b10 ++ (b11 ++ (b12 ++ tail)))) := by simp [List.append_assoc]
  rw [hr8, decodeOptAt_encodeOptAt p8 comm _ _ _ (fun c _ => by
    have hrewc : emitAlignedWith gapFill (p8 + 1) 4 (writeI32 e c) ++
        (b9 ++ (b10 ++ (b11 ++ (b12 ++ tail)))) =
        gapFill (p8 + 1) 4 ++ (writeI32 e c ++
          (b9 ++ (b10 ++ (b11 ++ (b12 ++ tail))))) := by
      simp [emitAlignedWith, List.append_assoc]
    rw [hrewc, takeAligned_append (p8 + 1) 4 4 _ _ _ (hg (p8 + 1) 4) (length_writeI32 e c)]
    dsimp only
    rw [read_writeI32 e c, length_emitAlignedWith gapFill hg, length_writeI32, Nat.add_assoc])]
  dsimp only
  rw [decodeOptAt_encodeOptAt p9 reqid _ _ _ (fun v _ =>
    decodeUuidAt_encodeUuidWith gapFill hg e (p9 + 1) v _)]
  dsimp only
  rw [decodeOptAt_encodeOptAt p10 tok _ _ _ (fun s hs => by
    have hvs : validStringForEncode maxStrBytes s = true := by simpa [hs] using htok
    exact decodeStringAt_encodeStringWith gapFill hg e (p10 + 1) maxStrBytes s _ hvs)]
  dsimp only
  rw [decodeOptAt_encodeOptAt p11 tr _ _ _ (fun s hs => by
    have hvs : validStringForEncode maxStrBytes s = true := by simpa [hs] using htr
    exact decodeStringAt_encodeStringWith gapFill hg e (p11 + 1) maxStrBytes s _ hvs)]
  dsimp only
  rw [decodeOptAt_encodeOptAt p12 enc _ _ _ (fun x _ => by
    have hrewx : emitAlignedWith gapFill (p12 + 1) 2 (writeWord e 2 x.val) ++ tail =
        gapFill (p12 + 1) 2 ++ (writeWord e 2 x.val ++ tail) := by
      simp [emitAlignedWith, List.append_assoc]
    rw [hrewx, takeAligned_append (p12 + 1) 2 2 _ _ _ (hg (p12 + 1) 2) (length_writeWord e 2 _)]
    dsimp only
    rw [read_writeWord e 2 x.val x.isLt, length_emitAlignedWith gapFill hg, length_writeWord]
    have hfx : Fin.ofNat 65536 x.val = x := by
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt x.isLt]
    rw [hfx, Nat.add_assoc])]
  dsimp only
  rw [read_writeI32, read_writeI32, read_writeWord e 4 ttl.val ttl.isLt, hp13]
  have httl : Fin.ofNat (2 ^ 32) ttl.val = ttl := by
    ext; simp [Fin.ofNat, Nat.mod_eq_of_lt ttl.isLt]
  rw [httl]
  rfl

/-- Upper bound on the encoded body length of any representable `UUri`. -/
private theorem encodeUriWith_length_le (gapFill : Nat → Nat → Bytes)
    (hg : ∀ p a, (gapFill p a).length = alignGap p a)
    (e : Endian) (u : Basics.UUri) (hu : uriRepresentable u = true) :
    (encodeUriWith gapFill e 0 u).length ≤ 144 := by
  have hauthLe : (stringToUtf8 u.authorityName).length ≤ 128 := by
    simp only [uriRepresentable, validStringForEncode, Bool.and_eq_true,
      decide_eq_true_eq] at hu
    exact hu.2.1
  have hg2 : ∀ p, alignGap p 2 ≤ 1 := fun p => by unfold alignGap; omega
  have hg1 : ∀ p, alignGap p 1 = 0 := fun p => by unfold alignGap; omega
  let b0 := encodeStringWith gapFill e 0 u.authorityName
  let p1 := 0 + b0.length
  let b1 := emitAlignedWith gapFill p1 2 (writeWord e 2 u.typeId.val)
  let p2 := p1 + b1.length
  let b2 := emitAlignedWith gapFill p2 2 (writeWord e 2 u.instanceId.val)
  let p3 := p2 + b2.length
  let b3 := emitAlignedWith gapFill p3 1 [BitVec.ofNat 8 u.major.val]
  let p4 := p3 + b3.length
  let b4 := emitAlignedWith gapFill p4 2 (writeWord e 2 u.resourceId.val)
  have hb0 : b0.length ≤ 133 := by
    simp only [b0, encodeStringWith, length_emitAlignedWith gapFill hg,
      List.length_append, length_writeWord, List.length_cons, List.length_nil]
    have h0 : alignGap 0 4 = 0 := rfl
    omega
  have hb1 : b1.length ≤ 3 := by
    simp only [b1, length_emitAlignedWith gapFill hg, length_writeWord]
    have := hg2 p1; omega
  have hb2 : b2.length ≤ 3 := by
    simp only [b2, length_emitAlignedWith gapFill hg, length_writeWord]
    have := hg2 p2; omega
  have hb3 : b3.length = 1 := by
    simp only [b3, length_emitAlignedWith gapFill hg, List.length_cons, List.length_nil, hg1 p3]
  have hb4 : b4.length ≤ 3 := by
    simp only [b4, length_emitAlignedWith gapFill hg, length_writeWord]
    have := hg2 p4; omega
  change (b0 ++ b1 ++ b2 ++ b3 ++ b4).length ≤ 144
  simp only [List.length_append]
  omega

/-- Varying internal alignment gap octets, trailing EOF pad octets, `opt0`, and `opt1 & 0xFC`
leaves `decodeUuid`, `decodeUri`, and `decodeAttributes` completely invariant. -/
theorem envelope_padding_irrelevant (gapFill : Nat → Nat → Bytes)
    (hg : ∀ p a, (gapFill p a).length = alignGap p a)
    (e : Endian) (opt0 opt1High : Octet) :
    (∀ (id : Basics.UUID) (eofPad : Bytes),
      eofPad.length = XCDR2.padding (encodeUuidWith gapFill e 0 id).length →
      decodeUuid e (frameModeWith (plainMode e) opt0 opt1High
        (encodeUuidWith gapFill e 0 id) eofPad) = .ok id) ∧
    (∀ (u : Basics.UUri) (eofPad : Bytes),
      uriRepresentable u = true →
      eofPad.length = XCDR2.padding (encodeUriWith gapFill e 0 u).length →
      decodeUri e (frameModeWith (plainMode e) opt0 opt1High
        (encodeUriWith gapFill e 0 u) eofPad) = .ok u) ∧
    (∀ (a : DecodedAttributes) (maxStr maxSz : Nat) (eofPad : Bytes),
      attributesRepresentable maxStr a = true →
      eofPad.length = XCDR2.padding (encodeAttributesWith gapFill e 0 a).length →
      extentForBody (plainMode e) (encodeAttributesWith gapFill e 0 a).length ≤ maxSz →
      decodeAttributes e (frameModeWith (plainMode e) opt0 opt1High
        (encodeAttributesWith gapFill e 0 a) eofPad) maxStr maxSz = .ok a) := by
  have hfin : (plainMode e).isDelimited = false := by cases e <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro id eofPad heof
    have hblen : (encodeUuidWith gapFill e 0 id).length = 16 := by
      simp [encodeUuidWith, length_emitAlignedWith gapFill hg, alignGap]
    have hmax : extentForBody (plainMode e) (encodeUuidWith gapFill e 0 id).length ≤
        defaultMaxEnvelopeBytes := by
      rw [hblen, extentForBody, Xcdr2Mode.minHeaderSize, hfin]
      decide
    have hex := extractFrame_frameModeWith (plainMode e) defaultMaxEnvelopeBytes
      opt0 opt1High _ eofPad heof (by simp [hfin]) hmax
    have hdec := decodeUuidAt_encodeUuidWith gapFill hg e 0 id []
    rw [List.append_nil] at hdec
    simp [decodeUuid, hex, hdec]
  · intro u eofPad hu heof
    have hblen := encodeUriWith_length_le gapFill hg e u hu
    have hmax : extentForBody (plainMode e) (encodeUriWith gapFill e 0 u).length ≤
        defaultMaxEnvelopeBytes := by
      rw [extentForBody, Xcdr2Mode.minHeaderSize, hfin]
      simp only [Bool.false_eq_true, ↓reduceIte, defaultMaxEnvelopeBytes, XCDR2.padding]
      omega
    have hex := extractFrame_frameModeWith (plainMode e) defaultMaxEnvelopeBytes
      opt0 opt1High _ eofPad heof (by simp [hfin]) hmax
    have hdec := decodeUriAt_encodeUriWith gapFill hg e 0 u [] hu
    rw [List.append_nil] at hdec
    simp [decodeUri, hex, hdec]
  · intro a maxStr maxSz eofPad ha heof hmax
    have hex := extractFrame_frameModeWith (plainMode e) maxSz
      opt0 opt1High _ eofPad heof (by simp [hfin]) hmax
    have hdec := decodeAttributesAt_encodeAttributesWith gapFill hg e 0 maxStr a [] ha
    rw [List.append_nil] at hdec
    simp [decodeAttributes, hex, hdec]

/-- Every `UUID` encodes to an exact 20-byte `@final` `PLAIN_CDR2` frame and round-trips in
both big- and little-endian byte orders. -/
theorem uuid_round_trip (e : Endian) (id : Basics.UUID) :
    (encodeUuid e id).length = 20 ∧ decodeUuid e (encodeUuid e id) = .ok id := by
  have hblen : (encodeUuidAt e 0 id).length = 16 := by
    simp [encodeUuidAt, encodeUuidWith, length_emitAlignedWith zeroGap
      (fun p a => List.length_replicate), alignGap]
  have hlen : (encodeUuid e id).length = 20 := by
    rw [encodeUuid, frameMode_length, hblen]
    cases e <;> decide
  exact ⟨hlen, (envelope_padding_irrelevant zeroGap (fun p a => List.length_replicate) e 0 0).1
    id _ List.length_replicate⟩

/-- Every representable `UUri` round-trips cleanly in both BE (`00 06`) and LE (`00 07`)
using native `uint16`/`uint16`/`uint8`/`uint16` widths. -/
theorem uri_round_trip (e : Endian) (u : Basics.UUri) (hv : uriRepresentable u = true) :
    ∃ bs, encodeUri e u = some bs ∧ decodeUri e bs = .ok u := by
  refine ⟨frameMode (plainMode e) (encodeUriAt e 0 u), by simp [encodeUri, hv], ?_⟩
  exact (envelope_padding_irrelevant zeroGap (fun p a => List.length_replicate) e 0 0).2.1
    u _ hv List.length_replicate

/-- Every representable `DecodedAttributes` within `maxSize` round-trips cleanly across all 12
OMG IDL4 fields and every `@optional` presence combination in both BE and LE. -/
theorem attributes_round_trip (e : Endian) (a : DecodedAttributes)
    (maxStr maxSz : Nat) (hv : attributesRepresentable maxStr a = true)
    (hfit : (frameMode (plainMode e) (encodeAttributesAt e 0 a)).length ≤ maxSz) :
    encodeAttributes e a maxStr maxSz =
      some (frameMode (plainMode e) (encodeAttributesAt e 0 a)) ∧
    decodeAttributes e (frameMode (plainMode e) (encodeAttributesAt e 0 a)) maxStr maxSz =
      .ok a := by
  have hmax : extentForBody (plainMode e) (encodeAttributesAt e 0 a).length ≤ maxSz := by
    rwa [← frameMode_length]
  refine ⟨by simp [encodeAttributes, hv, hfit], ?_⟩
  exact (envelope_padding_irrelevant zeroGap (fun p a => List.length_replicate) e 0 0).2.2
    a maxStr maxSz _ hv List.length_replicate hmax

/-- Any `@optional` `is_present` octet outside `{0x00, 0x01}` fails `decodeOptAt` (and top-level
`decodeAttributes` when present at an `@optional` field) with `.error .invalidBoolean`. -/
theorem attributes_invalid_optional_bool_refused {α : Type} (relPos : Nat) (b : Octet)
    (rest : Bytes) (dec : Nat → Bytes → Except DecodeError (α × Nat × Bytes))
    (h0 : b ≠ 0) (h1 : b ≠ 1) :
    decodeOptAt relPos (b :: rest) dec = .error .invalidBoolean ∧
    (∀ (e : Endian) (maxStr maxSz : Nat),
      extentForBody (plainMode e) (b :: rest).length ≤ maxSz →
      decodeAttributes e (frameMode (plainMode e) (b :: rest)) maxStr maxSz =
        .error .invalidBoolean) := by
  have hopt : ∀ (β : Type) (p : Nat)
      (d : Nat → Bytes → Except DecodeError (β × Nat × Bytes)),
      decodeOptAt p (b :: rest) d = .error .invalidBoolean := by
    intro β p d
    unfold decodeOptAt
    dsimp only
    rw [ite_eq_right h0, ite_eq_right h1]
  refine ⟨hopt α relPos dec, fun e maxStr maxSz hfit => ?_⟩
  have hfin : (plainMode e).isDelimited = false := by cases e <;> rfl
  have hex := extractFrame_frameModeWith (plainMode e) maxSz 0 0 (b :: rest)
    (List.replicate (XCDR2.padding (b :: rest).length) 0) List.length_replicate
    (by simp [hfin]) hfit
  unfold decodeAttributes
  simp only [frameMode]
  rw [hex]
  dsimp only
  unfold decodeAttributesAt
  rw [hopt Basics.UUID 0 (decodeUuidAt e)]

/-- Round-tripping through `encodeAttributes`/`decodeAttributes` preserves `rawOfDecoded` and
`UPProtocol.Basics.decode?`, and `rawOfDecoded ∘ toDecoded` is a right inverse of `decode?`. -/
theorem attributes_raw_bridge (e : Endian) (a : DecodedAttributes) (ua : Basics.UAttributes)
    (maxStr maxSz : Nat) (bs : Bytes)
    (henc : encodeAttributes e a maxStr maxSz = some bs) :
    decodeAttributes e bs maxStr maxSz = .ok a ∧
    (decodeAttributes e bs maxStr maxSz).map rawOfDecoded = .ok (rawOfDecoded a) ∧
    ((decodeAttributes e bs maxStr maxSz).toOption.bind
      (fun d => Basics.decode? (rawOfDecoded d))) = Basics.decode? (rawOfDecoded a) ∧
    Basics.decode? (rawOfDecoded (toDecoded ua)) = some ua := by
  unfold encodeAttributes at henc
  dsimp only at henc
  by_cases hv : attributesRepresentable maxStr a = true
  · rw [ite_eq_left hv] at henc
    by_cases hfit : (frameMode (plainMode e) (encodeAttributesAt e 0 a)).length ≤ maxSz
    · rw [ite_eq_left hfit] at henc
      obtain rfl := Option.some.inj henc
      have hrt := (attributes_round_trip e a maxStr maxSz hv hfit).2
      refine ⟨hrt, by rw [hrt]; rfl, by rw [hrt]; rfl, ?_⟩
      cases ua with
      | mk k id src dst prio ttl perm tok reqid comm tr enc =>
      have hk : Basics.kind? (Basics.descriptor k).1 = some k := by
        cases k <;> rfl
      cases enc with
      | none =>
        simp [toDecoded, rawOfDecoded, Basics.decode?, hk, Basics.rebind]
      | some id16 =>
        have hlt : id16.val < 65536 := id16.isLt
        have hmod : (Fin.ofNat (2 ^ 32) id16.val).val = id16.val := by
          simp only [Fin.ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [toDecoded, rawOfDecoded, Basics.decode?, hk, Option.map_some,
          Basics.mergeEncoding?, List.all_cons, List.all_nil, Bool.and_true, hmod,
          decide_eq_true hlt, ↓reduceIte, List.getLast?_singleton, Option.bind_some,
          bind, Basics.rebind]
        simp [hlt]
    · simp [hfit] at henc
  · simp [hv] at henc

/-! ## 4. Identity, payload negotiation and sealed closed-reader refinement -/

/-- `interopDeploymentValid` guarantees all six envelope `WireFormatId`s lie in the private-use
range `0xF000..0xFFFE` and are pairwise distinct. -/
theorem envelope_ids_pairwise_distinct (dep : Rpc.Deployment) (extra : List Rpc.Grammar)
    (ids : EnvelopeIds) (hok : interopDeploymentValid dep extra ids = true) :
    (∀ id ∈ ids.toList, Rpc.isPrivateId id = true) ∧ ids.toList.Nodup := by
  simp only [interopDeploymentValid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hok
  exact ⟨hok.1.1.2, hok.1.2⟩

/-- Separate payload `EncodingId` negotiation unconditionally rejects JSON (`3`), accepts
contract `0` iff `contractAgreed = true`, and accepts every private-use ID `0xF000..0xFFFE`. -/
theorem payload_encoding_never_json :
    (∀ agree : Bool, payloadEncodingValid 3 agree = false) ∧
    payloadEncodingValid 0 true = true ∧
    payloadEncodingValid 0 false = false ∧
    (∀ id : Nat, Rpc.isPrivateId id = true → ∀ agree : Bool,
      payloadEncodingValid id agree = true) := by
  refine ⟨fun agree => by rfl, rfl, rfl, fun id hpriv agree => ?_⟩
  simp only [Rpc.isPrivateId, decide_eq_true_eq] at hpriv
  unfold payloadEncodingValid Rpc.idClass
  have h0 : ¬ id = 0 := by omega
  have h1 : ¬ id < 0xe000 := by omega
  have h2 : ¬ (id < 0xf000 ∨ id = 0xffff) := by omega
  simp [h0, h1, h2, hpriv.2]

/-- `coreEndpointReady (fromSealed e)` equals sealed `XCDR2.ready e` unconditionally. -/
theorem coreEndpointReady_fromSealed (e : XCDR2.Endpoint) :
    coreEndpointReady (fromSealed e) = XCDR2.ready e := by
  have hbody : ∀ w, bodyLengthMode .delimitedAppendableLe w = XCDR2.bodyLength 8 w := fun w => by
    have := bodyLength_origin_equiv 4 w
    simpa [bodyLengthMode, Xcdr2Mode.bodyOrigin, Xcdr2Mode.isDelimited] using this.symm
  have hvalid : ∀ w, coreSchemaValid .delimitedAppendableLe e.maxSize 268402688 none w =
      XCDR2.validSchema e.maxSize w := by
    intro w
    apply Bool.eq_iff_iff.mpr
    simp [coreSchemaValid, XCDR2.validSchema, effectiveMemberCap, extentForBody,
      Xcdr2Mode.minHeaderSize, Xcdr2Mode.isDelimited, hbody w, and_assoc]
    intro _ _ _ _; exact Iff.rfl
  have hunamb : interopUnambiguous (fromSealed e) = XCDR2.unambiguous e := by
    simp [interopUnambiguous, XCDR2.unambiguous, interopWriters, XCDR2.writers, fromSealed, hbody]
  unfold coreEndpointReady XCDR2.ready
  rw [hunamb]
  simp [fromSealed, Xcdr2Mode.isDelimited, interopWriters, XCDR2.writers, hvalid]

/-- Exact refinement of sealed `UPProtocol.Wires.XCDR2.decode`: on `.delimitedAppendableLe`
with `.closedDeclared`, `decodePayload (fromSealed e)` accepts the exact same frames and
produces the exact same values as sealed `XCDR2.decode e`. -/
theorem sealed_closed_reader_refinement (e : XCDR2.Endpoint) (bs : Bytes) (v : XCDR2.Value) :
    decodePayload (fromSealed e) bs = .ok v ↔ XCDR2.decode e bs = some v := by
  have hbody : ∀ w, XCDR2.bodyLength 4 w = XCDR2.bodyLength 8 w := fun w =>
    (bodyLength_origin_equiv 4 w).symm
  have hscan : ∀ w b, XCDR2.scan 4 w b = XCDR2.scan 8 w b := fun w b =>
    (scan_origin_equiv 4 w b).symm
  have hmat : ∀ r w b, materializeAt 4 r w b = XCDR2.materialize r w b := fun r w b => by
    simp [materializeAt, XCDR2.materialize, (extract_origin_equiv 4 r.length w b).symm]
  constructor
  · intro hok
    unfold decodePayload at hok
    cases hex : extractFrame (fromSealed e).mode (fromSealed e).maxSize bs with
    | error _ => rw [hex] at hok; cases hok
    | ok body =>
      rw [hex] at hok
      dsimp only at hok
      have hreadyI : coreEndpointReady (fromSealed e) = true := by
        cases hc : coreEndpointReady (fromSealed e)
        · rw [hc] at hok; simp at hok
        · rfl
      have hready : XCDR2.ready e = true := by
        rw [← coreEndpointReady_fromSealed]; exact hreadyI
      rw [hreadyI] at hok
      simp only [fromSealed, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Xcdr2Mode.isDelimited] at hok
      simp only [fromSealed] at hex
      obtain ⟨hmin, hid, hmod4, _, hext, _, hdh⟩ :=
        extractFrame_sound .delimitedAppendableLe e.maxSize bs body hex
      obtain ⟨hdhLen, hbodyEq⟩ := hdh rfl
      simp only [Xcdr2Mode.endian] at hdhLen hbodyEq
      have hlen8 : ¬ bs.length < 8 := by
        simp [Xcdr2Mode.minHeaderSize, Xcdr2Mode.isDelimited] at hmin; omega
      have hdelim : readWord .little ((bs.drop 4).take 4) = XCDR2.delimiter bs := rfl
      have hsum : bs.length = 8 + XCDR2.delimiter bs + XCDR2.trailer bs := by
        unfold extractFrame at hex
        dsimp only at hex
        by_cases h4 : bs.length < 4
        · rw [ite_eq_left h4] at hex; cases hex
        rw [ite_eq_right h4] at hex
        by_cases hmut : isMutablePlCdr2 (bs.take 2) = true
        · rw [ite_eq_left hmut] at hex; cases hex
        rw [ite_eq_right hmut] at hex
        by_cases hidNe : bs.take 2 ≠ Xcdr2Mode.delimitedAppendableLe.encapId
        · rw [ite_eq_left hidNe] at hex; cases hex
        rw [ite_eq_right hidNe] at hex
        simp only [Xcdr2Mode.isDelimited, ↓reduceIte] at hex
        rw [ite_eq_right hlen8] at hex
        by_cases hs : bs.length ≠
            8 + readWord Xcdr2Mode.delimitedAppendableLe.endian ((bs.drop 4).take 4) +
              XCDR2.trailer bs
        · rw [ite_eq_left hs] at hex; cases hex
        exact Decidable.byContradiction hs
      have hbodyBytes : body = XCDR2.bodyBytes bs := by
        simpa [XCDR2.bodyBytes, hdelim] using hbodyEq
      have hfindEq :
          (interopWriters (fromSealed e)).find?
            (fun w => decide (XCDR2.bodyLength 4 w = body.length)) =
          (XCDR2.writers e).find?
            (fun w => decide (XCDR2.bodyLength 4 w = body.length)) := rfl
      change (match (interopWriters (fromSealed e)).find?
          (fun w => decide (XCDR2.bodyLength 4 w = body.length)) with
        | none => Except.error DecodeError.unadmittedWriter
        | some w =>
          if (!XCDR2.scan 4 w body) = true then Except.error DecodeError.invalidBoolean
          else Except.ok (materializeAt 4 e.reader w body)) = Except.ok v at hok
      rw [hfindEq] at hok
      cases hfind : (XCDR2.writers e).find?
          (fun w => decide (XCDR2.bodyLength 4 w = body.length)) with
      | none => rw [hfind] at hok; cases hok
      | some w =>
        rw [hfind] at hok
        have hfind8 : (XCDR2.writers e).find?
            (fun w => decide (XCDR2.bodyLength 8 w = XCDR2.delimiter bs)) = some w := by
          simpa [hbody, hdhLen, hdelim] using hfind
        have hstruct : XCDR2.structural e bs = some w := by
          unfold XCDR2.structural
          rw [ite_eq_right hlen8, ite_eq_right (by simp [hid, Xcdr2Mode.encapId]),
              ite_eq_right (by simp [hsum]), ite_eq_right (by simp [hmod4]), hfind8]
        dsimp only at hok
        cases hsc : XCDR2.scan 4 w body with
        | false => rw [hsc] at hok; simp at hok
        | true =>
          rw [hsc] at hok
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          obtain rfl := Except.ok.inj hok
          have hsc8 : XCDR2.scan 8 w (XCDR2.bodyBytes bs) = true := by
            rw [← hbodyBytes, ← hscan]; exact hsc
          simp [XCDR2.decode, hready, hstruct, hsc8, guard, hmat, hbodyBytes]
  · intro hok
    unfold XCDR2.decode at hok
    by_cases hready : XCDR2.ready e = true
    · rw [ite_eq_left hready] at hok
      cases hstruct : XCDR2.structural e bs with
      | none => simp [hstruct] at hok
      | some w =>
        cases hsc : XCDR2.scan 8 w (XCDR2.bodyBytes bs) with
        | false => simp [hstruct, hsc, guard, failure, Alternative.failure] at hok
        | true =>
          simp only [hstruct, hsc, guard, ↓reduceIte, pure, bind,
            Option.bind_some, Option.some.injEq] at hok
          obtain rfl := hok
          obtain ⟨hlen8, hid, hsum, hmod4, hmem, hwlen⟩ := XCDR2.structural_sound e bs w hstruct
          have hvalidW := (XCDR2.admitted hready hmem).1
          simp only [XCDR2.validSchema, Bool.and_eq_true, decide_eq_true_eq] at hvalidW
          have htrEq : XCDR2.trailer bs = XCDR2.padding (XCDR2.delimiter bs) := by
            have hlt : XCDR2.trailer bs < 4 := by unfold XCDR2.trailer; omega
            unfold XCDR2.padding; omega
          have hmaxLe : bs.length ≤ e.maxSize := by
            have h1 := hvalidW.2.1.2.2
            rw [hwlen] at h1
            omega
          have hex :
              extractFrame .delimitedAppendableLe e.maxSize bs = .ok (XCDR2.bodyBytes bs) := by
            unfold extractFrame
            dsimp only
            have hnot4 : ¬ bs.length < 4 := by omega
            have hnot8 : ¬ bs.length < 8 := by omega
            have hnotGt : ¬ bs.length > e.maxSize := by omega
            simp only [Xcdr2Mode.encapId, Xcdr2Mode.isDelimited, Xcdr2Mode.endian, readWord,
              hid, hnot4, hnot8, hmod4, hnotGt, isMutablePlCdr2, XCDR2.bodyBytes,
              ↓reduceIte, ne_eq, not_true_eq_false]
            have hsum' : bs.length = 8 + readLE ((bs.drop 4).take 4) + XCDR2.trailer bs := hsum
            simp only [hsum', not_true_eq_false, ↓reduceIte]
            rfl
          have hfind8 : (XCDR2.writers e).find?
              (fun x => decide (XCDR2.bodyLength 8 x = XCDR2.delimiter bs)) = some w := by
            unfold XCDR2.structural at hstruct
            rw [ite_eq_right (Nat.not_lt.mpr hlen8), ite_eq_right (by simp [hid]),
                ite_eq_right (by simp [hsum]), ite_eq_right (by simp [hmod4])] at hstruct
            exact hstruct
          obtain ⟨_, hbodyLen, _⟩ := XCDR2.no_overread e bs w hstruct
          have hfind4 : (interopWriters (fromSealed e)).find?
              (fun x => decide (XCDR2.bodyLength 4 x = (XCDR2.bodyBytes bs).length)) = some w := by
            simpa [interopWriters, fromSealed, XCDR2.writers, hbody, hbodyLen] using hfind8
          have hreadyI : coreEndpointReady (fromSealed e) = true := by
            rw [coreEndpointReady_fromSealed]; exact hready
          have hsc4 : XCDR2.scan 4 w (XCDR2.bodyBytes bs) = true := by
            rw [hscan]; exact hsc
          unfold decodePayload
          simp only [fromSealed] at hex hreadyI hfind4 ⊢
          simp [hex, hreadyI, Xcdr2Mode.isDelimited, hfind4, hsc4, hmat]
    · simp [hready] at hok

/-! ## 5. Setup soundness, evolution, open-suffix bounds and composition fit -/

/-- Injecting `Nodup` back along `List.map`. -/
private theorem nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩

/-- `validateSchema` success implies `coreSchemaValid`. -/
theorem validateSchema_implies_core (mode : Xcdr2Mode) (maxSize memberCap : Nat)
    (targetLimit : Option Nat) (s : XCDR2.Schema)
    (hok : (validateSchema mode maxSize s memberCap targetLimit).isOk = true) :
    coreSchemaValid mode maxSize memberCap targetLimit s = true := by
  unfold validateSchema at hok
  dsimp only at hok
  by_cases hcap : s.length > effectiveMemberCap memberCap
  · rw [ite_eq_left hcap] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [ite_eq_right hcap] at hok
  by_cases hlbl : (!s.all (fun f => validIdlLabel f.name)) = true
  · rw [ite_eq_left hlbl] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [ite_eq_right hlbl] at hok
  by_cases hdup : (!decide (s.map fun f => asciiLower f.name).Nodup) = true
  · rw [ite_eq_left hdup] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [ite_eq_right hdup] at hok
  by_cases hdim : (!s.all (fun f => f.dimensions.all (fun d => decide (0 < d)))) = true
  · rw [ite_eq_left hdim] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [ite_eq_right hdim] at hok
  by_cases hbody : bodyLengthMode mode s ≥ 256 ^ 4
  · rw [ite_eq_left hbody] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [ite_eq_right hbody] at hok
  by_cases hlim : targetLimit.any (fun lim =>
      decide (extentForBody mode (bodyLengthMode mode s) > lim)) = true
  · rw [ite_eq_left hlim] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [ite_eq_right hlim] at hok
  by_cases hmax : extentForBody mode (bodyLengthMode mode s) > maxSize
  · rw [ite_eq_left hmax] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [ite_eq_right hmax] at hok
  have hdef' : s.all (fun f => match f.defaultBits with
      | none => true | some bs => XCDR2.validBits f bs) = true := by
    split at hok
    · simp [Except.isOk, Except.toBool] at hok
    · rename_i hdef
      rw [List.all_eq_true]
      intro f hf
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hdef
      have hff := hdef f hf
      cases hdb : f.defaultBits with
      | none => rfl
      | some bs => simpa [hdb] using hff
  have hnodupLower : (s.map fun f => asciiLower f.name).Nodup := by
    cases hd : decide (s.map fun f => asciiLower f.name).Nodup
    · simp [hd] at hdup
    · exact of_decide_eq_true hd
  have hnodup : (s.map XCDR2.Field.name).Nodup := by
    have hcomp : (s.map XCDR2.Field.name).map asciiLower = s.map fun f => asciiLower f.name := by
      simp [List.map_map, Function.comp_def]
    rw [← hcomp] at hnodupLower
    exact nodup_of_map asciiLower hnodupLower
  have hdim' : s.all (fun f => f.dimensions.all (fun d => decide (0 < d))) = true := by
    cases hd : s.all (fun f => f.dimensions.all (fun d => decide (0 < d))) <;> simp_all
  have hlim' :
      targetLimit.all (fun lim => decide (extentForBody mode (bodyLengthMode mode s) ≤ lim)) =
      true := by
    cases targetLimit with
    | none => rfl
    | some lim =>
      simp only [Option.any_some, decide_eq_true_eq] at hlim
      simp only [Option.all_some, decide_eq_true_eq]
      omega
  have hall : s.all (fun f => f.dimensions.all (fun d => decide (0 < d)) &&
      match f.defaultBits with | none => true | some bs => XCDR2.validBits f bs) = true := by
    rw [List.all_eq_true]
    intro f hf
    rw [Bool.and_eq_true]
    exact ⟨List.all_eq_true.mp hdim' f hf, List.all_eq_true.mp hdef' f hf⟩
  simp only [coreSchemaValid, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, ⟨⟨hnodup, by omega, by omega⟩, hlim'⟩, hall⟩

/-- Helper decomposing `validateWriters`. -/
theorem validateWriters_sound (e : InteropEndpoint) (ws : List XCDR2.Schema)
    (hok : (validateWriters e ws).isOk = true) :
    ∀ w ∈ ws,
      (validateSchema e.mode e.maxSize w e.memberCap e.targetExtentLimit).isOk = true ∧
      XCDR2.compatible e.reader w = true := by
  induction ws with
  | nil => intro _ hm; cases hm
  | cons w rest ih =>
    intro x hx
    unfold validateWriters at hok
    cases hvs : validateSchema e.mode e.maxSize w e.memberCap e.targetExtentLimit with
    | error _ => simp [hvs, Except.isOk, Except.toBool] at hok
    | ok _ =>
      simp only [hvs] at hok
      cases hcomp : XCDR2.compatible e.reader w with
      | false => simp [hcomp, Except.isOk, Except.toBool] at hok
      | true =>
        simp only [hcomp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨by simp [hvs, Except.isOk, Except.toBool], hcomp⟩
        · exact ih hok x hmem

/-- Full `validateEndpoint` success implies `coreEndpointReady` and per-writer schema validity. -/
theorem validateEndpoint_implies_coreReady (e : InteropEndpoint)
    (hok : (validateEndpoint e).isOk = true) :
    coreEndpointReady e = true ∧
    (∀ w ∈ interopWriters e,
      (validateSchema e.mode e.maxSize w e.memberCap e.targetExtentLimit).isOk = true ∧
      XCDR2.compatible e.reader w = true) := by
  unfold validateEndpoint at hok
  by_cases hfin :
      (!e.mode.isDelimited && (!e.alternatives.isEmpty || e.evolution ≠ .closedDeclared)) = true
  · rw [ite_eq_left hfin] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [ite_eq_right hfin] at hok
  cases hvw : validateWriters e (interopWriters e) with
  | error _ => simp [hvw, Except.isOk, Except.toBool] at hok
  | ok _ =>
    simp only [hvw] at hok
    by_cases hunamb : (!interopUnambiguous e) = true
    · rw [ite_eq_left hunamb] at hok; simp [Except.isOk, Except.toBool] at hok
    rw [ite_eq_right hunamb] at hok
    have hws := validateWriters_sound e (interopWriters e)
      (by simp [hvw, Except.isOk, Except.toBool])
    have hunamb' : interopUnambiguous e = true := by
      cases hu : interopUnambiguous e <;> simp_all
    have hfin' :
        (e.mode.isDelimited || (e.alternatives.isEmpty && e.evolution == .closedDeclared)) =
        true := by
      cases hdel : e.mode.isDelimited
      · simp only [hdel, Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
          not_or] at hfin
        have ha : e.alternatives.isEmpty = true := by
          cases h : e.alternatives.isEmpty <;> simp_all
        have he : (e.evolution == .closedDeclared) = true := by
          have : e.evolution = .closedDeclared := Decidable.byContradiction (by simpa using hfin.2)
          simp [this]
        simp [ha, he]
      · simp
    have hall : (interopWriters e).all (fun w =>
        coreSchemaValid e.mode e.maxSize e.memberCap e.targetExtentLimit w &&
        XCDR2.compatible e.reader w) = true := by
      rw [List.all_eq_true]
      intro w hw
      rw [Bool.and_eq_true]
      exact ⟨validateSchema_implies_core _ _ _ _ w (hws w hw).1, (hws w hw).2⟩
    have hopen : (match e.mode.isDelimited, e.evolution with
        | true, .boundedOpenSuffix maxSkip =>
          let maxBody := max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip)
          let inMax := extentForBody e.mode maxBody
          decide (maxBody < 256 ^ 4 ∧ inMax ≤ e.maxSize) &&
          e.targetExtentLimit.all (fun lim => decide (inMax ≤ lim))
        | _, _ => true) = true := by
      cases hdel : e.mode.isDelimited <;> cases hev : e.evolution <;> simp [hdel, hev] at hok ⊢
      rename_i maxSkip
      by_cases h32 : max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip) ≥ 256 ^ 4
      · rw [ite_eq_left h32] at hok; simp [Except.isOk, Except.toBool] at hok
      rw [ite_eq_right h32] at hok
      by_cases hlim : e.targetExtentLimit.any (fun lim =>
          decide (extentForBody e.mode
            (max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip)) > lim)) = true
      · rw [ite_eq_left hlim] at hok; simp [Except.isOk, Except.toBool] at hok
      rw [ite_eq_right hlim] at hok
      by_cases hmax : extentForBody e.mode
          (max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip)) > e.maxSize
      · rw [ite_eq_left hmax] at hok; simp [Except.isOk, Except.toBool] at hok
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      cases htl : e.targetExtentLimit with
      | none => rfl
      | some lim =>
        simp only [htl, Option.any_some, decide_eq_true_eq] at hlim
        simp only [Option.all_some, decide_eq_true_eq]
        omega
    refine ⟨?_, hws⟩
    unfold coreEndpointReady
    rw [hfin', hall, hunamb']
    cases hdel : e.mode.isDelimited <;> cases hev : e.evolution <;> simp_all

/-- `extentForBody` is monotone in body length (`a ≤ b` implies `extentForBody m a ≤ ...`). -/
theorem extentForBody_mono (mode : Xcdr2Mode) (a b : Nat) (hle : a ≤ b) :
    extentForBody mode a ≤ extentForBody mode b := by
  unfold extentForBody XCDR2.padding
  omega

/-- Auxiliary foldl-max upper bound. -/
private theorem foldl_max_ge (xs : List Nat) (acc x : Nat) (hx : x = acc ∨ x ∈ xs) :
    x ≤ xs.foldl max acc := by
  induction xs generalizing acc x with
  | nil =>
    rcases hx with rfl | hm
    · exact Nat.le_refl _
    · cases hm
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases hx with rfl | hm
    · exact Nat.le_trans (Nat.le_max_left x a) (ih (max x a) (max x a) (.inl rfl))
    · rcases List.mem_cons.mp hm with rfl | htail
      · exact Nat.le_trans (Nat.le_max_right acc x) (ih (max acc x) (max acc x) (.inl rfl))
      · exact ih (max acc a) x (.inr htail)

/-- Auxiliary foldl-max universal upper bound. -/
private theorem foldl_max_le (xs : List Nat) (acc lim : Nat)
    (ha : acc ≤ lim) (hxs : ∀ x ∈ xs, x ≤ lim) :
    xs.foldl max acc ≤ lim := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (max acc a) (Nat.max_le.mpr ⟨ha, hxs a List.mem_cons_self⟩)
      (fun x hx => hxs x (List.mem_cons_of_mem _ hx))

/-- Closed-writer BE & LE evolution soundness: encoding any admitted writer schema `s` in
`00 08` or `00 09` decodes cleanly to the shared prefix plus reader defaults for omitted fields;
and an invalid Boolean anywhere in the selected writer (including skipped fields) returns
`.error .invalidBoolean`. -/
theorem closed_evolution_sound (e : InteropEndpoint) (s : XCDR2.Schema) (v : XCDR2.Value)
    (hdel : e.mode.isDelimited = true) (hclosed : e.evolution = .closedDeclared)
    (hok : (validateEndpoint e).isOk = true) (hmem : s ∈ interopWriters e)
    (hlegal : XCDR2.wellFormed s v = true) :
    (∃ bs, encodePayload e.mode e.maxSize s v e.memberCap e.targetExtentLimit = some bs ∧
      decodePayload e bs =
        .ok (v.take e.reader.length ++ (e.reader.drop s.length).map XCDR2.fallback)) ∧
    (∀ (bs body : Bytes) (w : XCDR2.Schema),
      extractFrame e.mode e.maxSize bs = .ok body →
      (interopWriters e).find? (fun x => decide (XCDR2.bodyLength 4 x = body.length)) = some w →
      XCDR2.scan 4 w body = false →
      decodePayload e bs = .error .invalidBoolean) := by
  obtain ⟨hready, hws⟩ := validateEndpoint_implies_coreReady e hok
  have hvs := (hws s hmem).1
  obtain ⟨_, _, h32s, hfits, _, _⟩ := coreSchemaValid_facts _ _ _ _ s
    (validateSchema_implies_core e.mode e.maxSize e.memberCap e.targetExtentLimit s hvs)
  have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
  have hpackLen : (XCDR2.pack 4 s v).length = XCDR2.bodyLength 4 s :=
    XCDR2.pack_length 4 s v hlegal
  have h32 : (XCDR2.pack 4 s v).length < 256 ^ 4 := by
    rw [hpackLen]; simpa [bodyLengthMode, horig] using h32s
  have hfit : extentForBody e.mode (XCDR2.pack 4 s v).length ≤ e.maxSize := by
    rw [hpackLen]; simpa [bodyLengthMode, horig] using hfits
  refine ⟨⟨frameMode e.mode (XCDR2.pack 4 s v), ?_, ?_⟩, ?_⟩
  · simp [encodePayload, hvs, hlegal, horig]
  · have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0 (XCDR2.pack 4 s v)
      (List.replicate (XCDR2.padding (XCDR2.pack 4 s v).length) 0)
      List.length_replicate (fun _ => h32) hfit
    have hfound : ((interopWriters e).find?
        (fun w => decide (XCDR2.bodyLength 4 w = (XCDR2.pack 4 s v).length))).isSome = true :=
      List.find?_isSome.mpr ⟨s, hmem, decide_eq_true hpackLen.symm⟩
    obtain ⟨w, hfind⟩ := Option.isSome_iff_exists.mp hfound
    have hwMem := List.mem_of_find?_eq_some hfind
    have hwLen : XCDR2.bodyLength 4 w = XCDR2.bodyLength 4 s := by
      have := find?_bodyLength_eq _ _ _ hfind; omega
    have hunamb : interopUnambiguous e = true := by
      simp only [coreEndpointReady, Bool.and_eq_true] at hready
      exact hready.1.2
    have hsig : XCDR2.signature w = XCDR2.signature s := by
      have := List.all_eq_true.mp (List.all_eq_true.mp hunamb w hwMem) s hmem
      exact of_decide_eq_true this (by simpa [bodyLengthMode, horig] using hwLen)
    obtain ⟨hscanEq, hexEq, hlenEq⟩ :=
      XCDR2.same_fields w s 4 e.reader.length (XCDR2.pack 4 s v) hsig
    obtain ⟨hscanOk, hexVal⟩ := XCDR2.scan_pack 4 s v e.reader.length hlegal
    unfold decodePayload
    simp only [frameMode]
    rw [hex]
    simp [hready, hdel, hclosed, hfind, hscanEq, hscanOk, materializeAt, hexEq, hexVal, hlenEq]
  · intro bs body w hex hfind hbad
    unfold decodePayload
    simp [hex, hready, hdel, hclosed, hfind, hbad]

/-- All four OMG XCDR2 modes (`00 06`, `00 07`, `00 08`, `00 09`) round-trip every well-formed
reader payload value cleanly. -/
theorem payload_round_trip (e : InteropEndpoint) (v : XCDR2.Value)
    (hok : (validateEndpoint e).isOk = true) (hlegal : XCDR2.wellFormed e.reader v = true) :
    ∃ bs, encodePayload e.mode e.maxSize e.reader v e.memberCap e.targetExtentLimit = some bs ∧
      decodePayload e bs = .ok v := by
  obtain ⟨hready, hws⟩ := validateEndpoint_implies_coreReady e hok
  have hmem : e.reader ∈ interopWriters e := List.mem_cons_self
  have hvs := (hws e.reader hmem).1
  obtain ⟨_, _, h32r, hfitr, _, _⟩ := coreSchemaValid_facts _ _ _ _ e.reader
    (validateSchema_implies_core e.mode e.maxSize e.memberCap e.targetExtentLimit e.reader hvs)
  have hpackLen : (XCDR2.pack e.mode.bodyOrigin e.reader v).length =
      bodyLengthMode e.mode e.reader :=
    XCDR2.pack_length e.mode.bodyOrigin e.reader v hlegal
  have h32 : (XCDR2.pack e.mode.bodyOrigin e.reader v).length < 256 ^ 4 := by
    rw [hpackLen]; exact h32r
  have hfit : extentForBody e.mode (XCDR2.pack e.mode.bodyOrigin e.reader v).length ≤
      e.maxSize := by
    rw [hpackLen]; exact hfitr
  have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0
    (XCDR2.pack e.mode.bodyOrigin e.reader v)
    (List.replicate (XCDR2.padding (XCDR2.pack e.mode.bodyOrigin e.reader v).length) 0)
    List.length_replicate (fun _ => h32) hfit
  have hvTake : v.take e.reader.length = v :=
    List.take_of_length_le (Nat.le_of_eq (XCDR2.arity e.reader v hlegal))
  refine ⟨frameMode e.mode (XCDR2.pack e.mode.bodyOrigin e.reader v),
    by simp [encodePayload, hvs, hlegal], ?_⟩
  cases hdel : e.mode.isDelimited with
  | false =>
    have horig : e.mode.bodyOrigin = 0 := by simp [Xcdr2Mode.bodyOrigin, hdel]
    obtain ⟨hscanOk, hexVal⟩ := XCDR2.scan_pack 0 e.reader v e.reader.length hlegal
    unfold decodePayload
    simp only [frameMode]
    rw [hex]
    rw [horig] at hpackLen
    simp [hready, hdel, horig, hpackLen, hscanOk, hexVal, hvTake]
  | true =>
    cases hev : e.evolution with
    | closedDeclared =>
      obtain ⟨⟨bs, henc, hdec⟩, _⟩ :=
        closed_evolution_sound e e.reader v hdel hev hok hmem hlegal
      have hbs : bs = frameMode e.mode (XCDR2.pack e.mode.bodyOrigin e.reader v) := by
        simp [encodePayload, hvs, hlegal] at henc
        exact henc.symm
      rw [hbs, hvTake, List.drop_length, List.map_nil, List.append_nil] at hdec
      exact hdec
    | boundedOpenSuffix maxSkip =>
      have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
      obtain ⟨hscanOk, hexVal⟩ := XCDR2.scan_pack 4 e.reader v e.reader.length hlegal
      unfold decodePayload
      simp only [frameMode]
      rw [hex]
      rw [horig] at hpackLen
      simp [hready, hdel, hev, horig, bodyLengthMode, hpackLen, hscanOk, hexVal, hvTake]

/-- Helper: `scan` and `extract` only inspect the first `bodyLength p s` octets, so appending
arbitrary trailing unknown suffix octets never changes their result. -/
theorem scan_extract_append (p n : Nat) (s : XCDR2.Schema) (v : XCDR2.Value) (suffix : Bytes)
    (hlegal : XCDR2.wellFormed s v = true) :
    XCDR2.scan p s (XCDR2.pack p s v ++ suffix) = true ∧
    XCDR2.extract p n s (XCDR2.pack p s v ++ suffix) = v.take n := by
  have hlen := XCDR2.pack_length p s v hlegal
  have hsame : XCDR2.SameFields p s (XCDR2.pack p s v ++ suffix) (XCDR2.pack p s v) := by
    clear n
    induction s generalizing p v with
    | nil => trivial
    | cons f fs ih =>
      cases v with
      | nil => simp [XCDR2.wellFormed] at hlegal
      | cons b bs =>
        simp only [XCDR2.wellFormed, Bool.and_eq_true] at hlegal
        have hbl : b.length = XCDR2.size f :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp hlegal.1).1
        simp only [XCDR2.SameFields, XCDR2.pack, List.append_assoc]
        constructor
        · rw [List.drop_left' List.length_replicate, List.drop_left' List.length_replicate,
              List.take_left' hbl, List.take_left' hbl]
        · rw [← List.drop_drop, ← List.drop_drop,
              List.drop_left' List.length_replicate, List.drop_left' List.length_replicate,
              List.drop_left' hbl, List.drop_left' hbl]
          exact ih _ bs hlegal.2 (XCDR2.pack_length _ _ _ hlegal.2)
  obtain ⟨hs, he⟩ := XCDR2.ignore_gaps p n s (XCDR2.pack p s v ++ suffix) (XCDR2.pack p s v)
    (by simp [hlen]) (by omega) hsame
  obtain ⟨hsp, hep⟩ := XCDR2.scan_pack p s v n hlegal
  exact ⟨hs.trans hsp, he.trans hep⟩

/-- Bounded open-suffix forward compatibility: any unknown trailing suffix of length
`≤ maxSkipBytes` (not colliding with a declared alternative) decodes identically to the exact
reader value `v`, with zero suffix bytes affecting output. -/
theorem open_suffix_within_bound_ok (e : InteropEndpoint) (maxSkip : Nat)
    (v : XCDR2.Value) (suffix : Bytes)
    (hdel : e.mode.isDelimited = true) (hev : e.evolution = .boundedOpenSuffix maxSkip)
    (hready : coreEndpointReady e = true) (hne : e.reader ≠ [])
    (hlegal : XCDR2.wellFormed e.reader v = true)
    (hpos : 0 < suffix.length) (hle : suffix.length ≤ maxSkip)
    (hunk : e.alternatives.all
      (fun w => decide (XCDR2.bodyLength 4 w ≠ XCDR2.bodyLength 4 e.reader + suffix.length)) =
      true) :
    decodePayload e (frameMode e.mode (XCDR2.pack 4 e.reader v ++ suffix)) = .ok v := by
  have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
  have hpackLen : (XCDR2.pack 4 e.reader v).length = XCDR2.bodyLength 4 e.reader :=
    XCDR2.pack_length 4 e.reader v hlegal
  have hopen : max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip) < 256 ^ 4 ∧
      extentForBody e.mode
        (max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip)) ≤ e.maxSize := by
    simp only [coreEndpointReady, hdel, hev, Bool.and_eq_true, decide_eq_true_eq] at hready
    exact hready.2.1
  have hblen : (XCDR2.pack 4 e.reader v ++ suffix).length =
      XCDR2.bodyLength 4 e.reader + suffix.length := by
    simp [hpackLen]
  have h32 : (XCDR2.pack 4 e.reader v ++ suffix).length < 256 ^ 4 := by
    rw [hblen]; simp only [bodyLengthMode, horig] at hopen; omega
  have hfit : extentForBody e.mode (XCDR2.pack 4 e.reader v ++ suffix).length ≤ e.maxSize := by
    refine Nat.le_trans (extentForBody_mono e.mode _ _ ?_) hopen.2
    rw [hblen]; simp only [bodyLengthMode, horig]; omega
  have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0
    (XCDR2.pack 4 e.reader v ++ suffix)
    (List.replicate (XCDR2.padding (XCDR2.pack 4 e.reader v ++ suffix).length) 0)
    List.length_replicate (fun _ => h32) hfit
  have hfindNone : e.alternatives.find?
      (fun w => decide (XCDR2.bodyLength 4 w = (XCDR2.pack 4 e.reader v ++ suffix).length)) =
      none := by
    rw [List.find?_eq_none]
    intro w hw
    have hneW := of_decide_eq_true (List.all_eq_true.mp hunk w hw)
    simp [hblen, hneW]
  obtain ⟨hscan, hextr⟩ := scan_extract_append 4 e.reader.length e.reader v suffix hlegal
  have hvTake : v.take e.reader.length = v :=
    List.take_of_length_le (Nat.le_of_eq (XCDR2.arity e.reader v hlegal))
  have hnotEmpty : e.reader.isEmpty = false := by
    cases hr : e.reader with
    | nil => exact absurd hr hne
    | cons _ _ => rfl
  have hneq : ¬ (XCDR2.pack 4 e.reader v ++ suffix).length = XCDR2.bodyLength 4 e.reader := by
    omega
  have hnotLt : ¬ (XCDR2.pack 4 e.reader v ++ suffix).length < XCDR2.bodyLength 4 e.reader := by
    omega
  have hnotGt : ¬ (XCDR2.pack 4 e.reader v ++ suffix).length - XCDR2.bodyLength 4 e.reader >
      maxSkip := by omega
  unfold decodePayload
  simp only [frameMode]
  rw [hex]
  dsimp only
  rw [ite_eq_right (by simp [hready]), ite_eq_right (by simp [hdel])]
  simp only [hev]
  rw [ite_eq_right hneq, ite_eq_right hnotLt, ite_eq_right (by simp [hnotEmpty]),
    hfindNone, ite_eq_right hnotGt, ite_eq_right (by simp [hscan]), hextr, hvTake]

/-- Any unknown trailing suffix exceeding `maxSkipBytes` (not colliding with a declared
alternative, within `maxSize`) returns `.error .unknownSuffixTooLong`. -/
theorem open_suffix_over_bound_refused (e : InteropEndpoint) (maxSkip : Nat)
    (v : XCDR2.Value) (suffix : Bytes)
    (hdel : e.mode.isDelimited = true) (hev : e.evolution = .boundedOpenSuffix maxSkip)
    (hready : coreEndpointReady e = true) (hne : e.reader ≠ [])
    (hlegal : XCDR2.wellFormed e.reader v = true)
    (hover : maxSkip < suffix.length)
    (hunk : e.alternatives.all
      (fun w => decide (XCDR2.bodyLength 4 w ≠ XCDR2.bodyLength 4 e.reader + suffix.length)) =
      true)
    (h32 : (XCDR2.pack 4 e.reader v ++ suffix).length < 256 ^ 4)
    (hfit : extentForBody e.mode (XCDR2.pack 4 e.reader v ++ suffix).length ≤ e.maxSize) :
    decodePayload e (frameMode e.mode (XCDR2.pack 4 e.reader v ++ suffix)) =
      .error .unknownSuffixTooLong := by
  have hpackLen : (XCDR2.pack 4 e.reader v).length = XCDR2.bodyLength 4 e.reader :=
    XCDR2.pack_length 4 e.reader v hlegal
  have hblen : (XCDR2.pack 4 e.reader v ++ suffix).length =
      XCDR2.bodyLength 4 e.reader + suffix.length := by
    simp [hpackLen]
  have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0
    (XCDR2.pack 4 e.reader v ++ suffix)
    (List.replicate (XCDR2.padding (XCDR2.pack 4 e.reader v ++ suffix).length) 0)
    List.length_replicate (fun _ => h32) hfit
  have hfindNone : e.alternatives.find?
      (fun w => decide (XCDR2.bodyLength 4 w = (XCDR2.pack 4 e.reader v ++ suffix).length)) =
      none := by
    rw [List.find?_eq_none]
    intro w hw
    have hneW := of_decide_eq_true (List.all_eq_true.mp hunk w hw)
    simp [hblen, hneW]
  have hnotEmpty : e.reader.isEmpty = false := by
    cases hr : e.reader with
    | nil => exact absurd hr hne
    | cons _ _ => rfl
  have hneq : ¬ (XCDR2.pack 4 e.reader v ++ suffix).length = XCDR2.bodyLength 4 e.reader := by
    omega
  have hnotLt : ¬ (XCDR2.pack 4 e.reader v ++ suffix).length < XCDR2.bodyLength 4 e.reader := by
    omega
  have hgt : (XCDR2.pack 4 e.reader v ++ suffix).length - XCDR2.bodyLength 4 e.reader >
      maxSkip := by omega
  unfold decodePayload
  simp only [frameMode]
  rw [hex]
  dsimp only
  rw [ite_eq_right (by simp [hready]), ite_eq_right (by simp [hdel])]
  simp only [hev]
  rw [ite_eq_right hneq, ite_eq_right hnotLt, ite_eq_right (by simp [hnotEmpty]),
    hfindNone, ite_eq_left hgt]

/-- Under `.boundedOpenSuffix maxSkip`, any declared longer alternative `w ∈ e.alternatives`
decodes to `v.take e.reader.length` and rejects invalid skipped Booleans with
`.error .invalidBoolean`, even when `XCDR2.bodyLength 4 w > XCDR2.bodyLength 4 e.reader + maxSkip`.
-/
theorem open_suffix_declared_longer_ok (e : InteropEndpoint) (maxSkip : Nat)
    (w : XCDR2.Schema) (v : XCDR2.Value)
    (hdel : e.mode.isDelimited = true) (hev : e.evolution = .boundedOpenSuffix maxSkip)
    (hready : coreEndpointReady e = true)
    (hmem : w ∈ e.alternatives)
    (hlonger : XCDR2.bodyLength 4 e.reader < XCDR2.bodyLength 4 w)
    (hlegal : XCDR2.wellFormed w v = true) :
    decodePayload e (frameMode e.mode (XCDR2.pack 4 w v)) = .ok (v.take e.reader.length) ∧
    (∀ body : Bytes, body.length = XCDR2.bodyLength 4 w → XCDR2.scan 4 w body = false →
      decodePayload e (frameMode e.mode body) = .error .invalidBoolean) := by
  have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
  have hwMem : w ∈ interopWriters e := List.mem_cons_of_mem _ hmem
  have hreadyParts := hready
  simp only [coreEndpointReady, Bool.and_eq_true] at hreadyParts
  have hwAll := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hreadyParts.1.1.2 w hwMem)
  obtain ⟨_, _, h32w, hfitw, _, _⟩ := coreSchemaValid_facts _ _ _ _ w hwAll.1
  have h32 : XCDR2.bodyLength 4 w < 256 ^ 4 := by simpa [bodyLengthMode, horig] using h32w
  have hfit : extentForBody e.mode (XCDR2.bodyLength 4 w) ≤ e.maxSize := by
    simpa [bodyLengthMode, horig] using hfitw
  have hnotEmpty : e.reader.isEmpty = false := by
    have hcomp := hwAll.2
    simp only [XCDR2.compatible, Bool.and_eq_true, decide_eq_true_eq] at hcomp
    cases hr : e.reader with
    | nil =>
      have hwEmp : w.isEmpty = true := by simpa [hr] using hcomp.1.symm
      cases hw : w with
      | nil => simp [hw, XCDR2.bodyLength] at hlonger
      | cons _ _ => simp [hw] at hwEmp
    | cons _ _ => rfl
  have hfound : (e.alternatives.find?
      (fun x => decide (XCDR2.bodyLength 4 x = XCDR2.bodyLength 4 w))).isSome = true :=
    List.find?_isSome.mpr ⟨w, hmem, decide_eq_true rfl⟩
  obtain ⟨w', hfind⟩ := Option.isSome_iff_exists.mp hfound
  have hw'Mem : w' ∈ interopWriters e :=
    List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfind)
  have hw'Len : XCDR2.bodyLength 4 w' = XCDR2.bodyLength 4 w :=
    find?_bodyLength_eq _ _ _ hfind
  have hunamb : interopUnambiguous e = true := hreadyParts.1.2
  have hsig : XCDR2.signature w' = XCDR2.signature w := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hunamb w' hw'Mem) w hwMem
    exact of_decide_eq_true this (by simpa [bodyLengthMode, horig] using hw'Len)
  have hneq : ¬ XCDR2.bodyLength 4 w = XCDR2.bodyLength 4 e.reader := by omega
  have hnotLt : ¬ XCDR2.bodyLength 4 w < XCDR2.bodyLength 4 e.reader := by omega
  constructor
  · have hpackLen : (XCDR2.pack 4 w v).length = XCDR2.bodyLength 4 w :=
      XCDR2.pack_length 4 w v hlegal
    have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0 (XCDR2.pack 4 w v)
      (List.replicate (XCDR2.padding (XCDR2.pack 4 w v).length) 0)
      List.length_replicate (fun _ => by omega) (by rwa [hpackLen])
    obtain ⟨hscanEq, hexEq, _⟩ :=
      XCDR2.same_fields w' w 4 e.reader.length (XCDR2.pack 4 w v) hsig
    obtain ⟨hscanOk, hexVal⟩ := XCDR2.scan_pack 4 w v e.reader.length hlegal
    unfold decodePayload
    simp only [frameMode]
    rw [hex]
    dsimp only
    rw [ite_eq_right (by simp [hready]), ite_eq_right (by simp [hdel])]
    simp only [hev, hpackLen]
    rw [ite_eq_right hneq, ite_eq_right hnotLt, ite_eq_right (by simp [hnotEmpty]), hfind]
    dsimp only
    rw [ite_eq_right (by simp [hscanEq, hscanOk]), hexEq, hexVal]
  · intro body hbl hbad
    have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0 body
      (List.replicate (XCDR2.padding body.length) 0)
      List.length_replicate (fun _ => by omega) (by rwa [hbl])
    obtain ⟨hscanEq, _, _⟩ := XCDR2.same_fields w' w 4 e.reader.length body hsig
    unfold decodePayload
    simp only [frameMode]
    rw [hex]
    dsimp only
    rw [ite_eq_right (by simp [hready]), ite_eq_right (by simp [hdel])]
    simp only [hev, hbl]
    rw [ite_eq_right hneq, ite_eq_right hnotLt, ite_eq_right (by simp [hnotEmpty]), hfind]
    dsimp only
    rw [ite_eq_left (by simp [hscanEq, hbad])]

/-- Every positive-dimension field has strictly positive byte size (`≥ 1`). -/
private theorem positive_field_size (f : XCDR2.Field)
    (hdim : f.dimensions.all (fun d => decide (0 < d)) = true) :
    0 < XCDR2.size f := by
  have hw : 0 < XCDR2.width f.kind := by cases f.kind <;> decide
  have hp : ∀ ds : List Nat, ds.all (fun d => decide (0 < d)) = true → 0 < ds.prod := by
    intro ds
    induction ds with
    | nil => intro _; simp
    | cons d rest ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.prod_cons]
      exact Nat.mul_pos h.1 (ih h.2)
  exact Nat.mul_pos hw (hp f.dimensions hdim)

/-- Additive decomposition of `XCDR2.bodyLength` over schema concatenation. -/
theorem bodyLength_append (p : Nat) (pre suf : XCDR2.Schema) :
    XCDR2.bodyLength p (pre ++ suf) =
      XCDR2.bodyLength p pre + XCDR2.bodyLength (p + XCDR2.bodyLength p pre) suf := by
  induction pre generalizing p with
  | nil => simp [XCDR2.bodyLength]
  | cons f fs ih =>
    simp only [List.cons_append, XCDR2.bodyLength, ih]
    have hassoc : p + (XCDR2.gap p f + XCDR2.size f) +
        XCDR2.bodyLength (p + (XCDR2.gap p f + XCDR2.size f)) fs =
        p + (XCDR2.gap p f + XCDR2.size f +
          XCDR2.bodyLength (p + (XCDR2.gap p f + XCDR2.size f)) fs) := by omega
    rw [hassoc]
    omega

/-- Walking `splitPrefix` across a clean prefix `pre` with exact byte length `bodyLength p pre`
lands directly on `suf` with an empty remaining buffer. -/
theorem splitPrefix_append_exact (p : Nat) (pre suf : XCDR2.Schema) (body : Bytes)
    (hdim : pre.all (fun f => f.dimensions.all (fun d => decide (0 < d))) = true)
    (hlen : body.length = XCDR2.bodyLength p pre) :
    splitPrefix p (pre ++ suf) body =
      match suf with
      | [] => .ok (pre, [])
      | g :: gs =>
        if (g :: gs).all (!·.mandatory) then .ok (pre, g :: gs)
        else .error .missingMandatoryField := by
  induction pre generalizing p body with
  | nil =>
    have hb : body = [] := List.eq_nil_of_length_eq_zero (by simpa [XCDR2.bodyLength] using hlen)
    subst hb
    cases suf <;> simp [splitPrefix]
  | cons f fs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdim
    have hsz : 0 < XCDR2.size f := positive_field_size f hdim.1
    cases body with
    | nil =>
      simp only [List.length_nil, XCDR2.bodyLength] at hlen
      omega
    | cons x xs =>
      simp only [List.cons_append]
      unfold splitPrefix
      dsimp only
      have hge : ¬ (x :: xs).length < XCDR2.gap p f + XCDR2.size f := by
        simp only [XCDR2.bodyLength] at hlen; omega
      rw [ite_eq_right hge]
      have hdropLen : ((x :: xs).drop (XCDR2.gap p f + XCDR2.size f)).length =
          XCDR2.bodyLength (p + (XCDR2.gap p f + XCDR2.size f)) fs := by
        rw [List.length_drop]; simp only [XCDR2.bodyLength] at hlen; omega
      rw [ih _ _ hdim.2 hdropLen]
      cases suf with
      | nil => rfl
      | cons g gs =>
        by_cases hopt : (g :: gs).all (!·.mandatory) = true
        · simp [hopt]
        · simp [hopt]

/-- Walking `splitPrefix` across `pre ++ f :: suf` when `body` stops strictly inside `f`'s gap
or value bytes returns `.error .partialMember`. -/
theorem splitPrefix_append_partial (p : Nat) (pre : XCDR2.Schema) (f : XCDR2.Field)
    (suf : XCDR2.Schema) (body : Bytes)
    (hdim : pre.all (fun x => x.dimensions.all (fun d => decide (0 < d))) = true)
    (hgt : XCDR2.bodyLength p pre < body.length)
    (hlt : body.length < XCDR2.bodyLength p pre +
      (XCDR2.gap (p + XCDR2.bodyLength p pre) f + XCDR2.size f)) :
    splitPrefix p (pre ++ f :: suf) body = .error .partialMember := by
  induction pre generalizing p body with
  | nil =>
    simp only [XCDR2.bodyLength, Nat.add_zero, Nat.zero_add, List.nil_append] at hgt hlt ⊢
    cases body with
    | nil => simp at hgt
    | cons x xs =>
      unfold splitPrefix
      dsimp only
      rw [ite_eq_left hlt]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdim
    have hsz : 0 < XCDR2.size a := positive_field_size a hdim.1
    cases body with
    | nil => simp at hgt
    | cons x xs =>
      simp only [List.cons_append]
      unfold splitPrefix
      dsimp only
      have hge : ¬ (x :: xs).length < XCDR2.gap p a + XCDR2.size a := by
        simp only [XCDR2.bodyLength] at hgt; omega
      rw [ite_eq_right hge]
      have hgt' : XCDR2.bodyLength (p + (XCDR2.gap p a + XCDR2.size a)) as <
          ((x :: xs).drop (XCDR2.gap p a + XCDR2.size a)).length := by
        rw [List.length_drop]; simp only [XCDR2.bodyLength] at hgt; omega
      have hlt' : ((x :: xs).drop (XCDR2.gap p a + XCDR2.size a)).length <
          XCDR2.bodyLength (p + (XCDR2.gap p a + XCDR2.size a)) as +
            (XCDR2.gap (p + (XCDR2.gap p a + XCDR2.size a) +
              XCDR2.bodyLength (p + (XCDR2.gap p a + XCDR2.size a)) as) f + XCDR2.size f) := by
        rw [List.length_drop]
        simp only [XCDR2.bodyLength] at hlt
        have hassoc : p + (XCDR2.gap p a + XCDR2.size a) +
            XCDR2.bodyLength (p + (XCDR2.gap p a + XCDR2.size a)) as =
            p + (XCDR2.gap p a + XCDR2.size a +
              XCDR2.bodyLength (p + (XCDR2.gap p a + XCDR2.size a)) as) := by omega
        rw [hassoc]
        omega
      rw [ih _ _ hdim.2 hgt' hlt']

/-- Clean trailing optional omission under `.boundedOpenSuffix` populates exact declared/implicit
defaults ONLY after prefix Boolean validation passes; an invalid prefix Boolean returns
`.error .invalidBoolean` with zero defaults. -/
theorem open_suffix_trailing_omission_defaulted (e : InteropEndpoint) (maxSkip : Nat)
    (pre suf : XCDR2.Schema) (v : XCDR2.Value)
    (hdel : e.mode.isDelimited = true) (hev : e.evolution = .boundedOpenSuffix maxSkip)
    (hready : coreEndpointReady e = true)
    (hsplit : e.reader = pre ++ suf) (hpreNe : pre ≠ []) (hsufNe : suf ≠ [])
    (hopt : suf.all (!·.mandatory) = true) (hlegal : XCDR2.wellFormed pre v = true) :
    decodePayload e (frameMode e.mode (XCDR2.pack 4 pre v)) =
      .ok (v ++ suf.map XCDR2.fallback) ∧
    (∀ body : Bytes, body.length = XCDR2.bodyLength 4 pre → XCDR2.scan 4 pre body = false →
      decodePayload e (frameMode e.mode body) = .error .invalidBoolean) := by
  have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
  have hrcore :
      coreSchemaValid e.mode e.maxSize e.memberCap e.targetExtentLimit e.reader = true := by
    simp only [coreEndpointReady, interopWriters, List.all_cons, Bool.and_eq_true] at hready
    exact hready.1.1.2.1.1
  obtain ⟨_, _, h32r, hfitr, _, hdimsAll⟩ := coreSchemaValid_facts _ _ _ _ e.reader hrcore
  rw [hsplit, List.all_append, Bool.and_eq_true] at hdimsAll
  have hprePos : 0 < XCDR2.bodyLength 4 pre := by
    cases pre with
    | nil => exact absurd rfl hpreNe
    | cons f fs =>
      simp only [List.all_cons, Bool.and_eq_true] at hdimsAll
      have hsz := positive_field_size f hdimsAll.1.1
      simp only [XCDR2.bodyLength]; omega
  have hsufPos : 0 < XCDR2.bodyLength (4 + XCDR2.bodyLength 4 pre) suf := by
    cases suf with
    | nil => exact absurd rfl hsufNe
    | cons g gs =>
      simp only [List.all_cons, Bool.and_eq_true] at hdimsAll
      have hsz := positive_field_size g hdimsAll.2.1
      simp only [XCDR2.bodyLength]; omega
  have hltReader : XCDR2.bodyLength 4 pre < XCDR2.bodyLength 4 e.reader := by
    rw [hsplit, bodyLength_append]; omega
  have h32 : XCDR2.bodyLength 4 pre < 256 ^ 4 := by
    simp only [bodyLengthMode, horig] at h32r; omega
  have hfit : extentForBody e.mode (XCDR2.bodyLength 4 pre) ≤ e.maxSize := by
    refine Nat.le_trans (extentForBody_mono e.mode _ (XCDR2.bodyLength 4 e.reader) (by omega)) ?_
    simpa [bodyLengthMode, horig] using hfitr
  have hspGen : ∀ body : Bytes, body.length = XCDR2.bodyLength 4 pre →
      splitPrefix 4 e.reader body = .ok (pre, suf) := by
    intro body hbl
    rw [hsplit, splitPrefix_append_exact 4 pre suf body hdimsAll.1 hbl]
    cases suf with
    | nil => exact absurd rfl hsufNe
    | cons g gs => simp [hopt]
  constructor
  · have hpackLen := XCDR2.pack_length 4 pre v hlegal
    have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0 (XCDR2.pack 4 pre v)
      (List.replicate (XCDR2.padding (XCDR2.pack 4 pre v).length) 0)
      List.length_replicate (fun _ => by omega) (by rwa [hpackLen])
    have hnotEmpty : (XCDR2.pack 4 pre v).isEmpty = false := by
      cases h : XCDR2.pack 4 pre v with
      | nil => simp [h] at hpackLen; omega
      | cons _ _ => rfl
    obtain ⟨hscanOk, hexVal⟩ := XCDR2.scan_pack 4 pre v pre.length hlegal
    have hvTake : v.take pre.length = v :=
      List.take_of_length_le (Nat.le_of_eq (XCDR2.arity pre v hlegal))
    unfold decodePayload
    simp only [frameMode]
    rw [hex]
    simp [hready, hdel, hev, hpackLen, Nat.ne_of_lt hltReader, hltReader, hnotEmpty,
      hspGen _ hpackLen, hscanOk, hexVal, hvTake]
  · intro body hbl hbad
    have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0 body
      (List.replicate (XCDR2.padding body.length) 0)
      List.length_replicate (fun _ => by omega) (by rwa [hbl])
    have hnotEmpty : body.isEmpty = false := by
      cases body with
      | nil => simp at hbl; omega
      | cons _ _ => rfl
    unfold decodePayload
    simp only [frameMode]
    rw [hex]
    simp [hready, hdel, hev, hbl, Nat.ne_of_lt hltReader, hltReader, hnotEmpty,
      hspGen body hbl, hbad]

/-- Under `.boundedOpenSuffix`, omitting any trailing field marked `mandatory = true` returns
`.error .missingMandatoryField` with zero defaults. -/
theorem open_suffix_mandatory_omission_refused (e : InteropEndpoint) (maxSkip : Nat)
    (pre suf : XCDR2.Schema) (body : Bytes)
    (hdel : e.mode.isDelimited = true) (hev : e.evolution = .boundedOpenSuffix maxSkip)
    (hready : coreEndpointReady e = true)
    (hsplit : e.reader = pre ++ suf) (hpreNe : pre ≠ [])
    (hmand : ∃ f ∈ suf, f.mandatory = true) (hbl : body.length = XCDR2.bodyLength 4 pre) :
    decodePayload e (frameMode e.mode body) = .error .missingMandatoryField := by
  have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
  have hrcore :
      coreSchemaValid e.mode e.maxSize e.memberCap e.targetExtentLimit e.reader = true := by
    simp only [coreEndpointReady, interopWriters, List.all_cons, Bool.and_eq_true] at hready
    exact hready.1.1.2.1.1
  obtain ⟨_, _, h32r, hfitr, _, hdimsAll⟩ := coreSchemaValid_facts _ _ _ _ e.reader hrcore
  rw [hsplit, List.all_append, Bool.and_eq_true] at hdimsAll
  obtain ⟨fm, hfmMem, hfmMand⟩ := hmand
  have hsufNe : suf ≠ [] := fun h => by subst h; cases hfmMem
  have hprePos : 0 < XCDR2.bodyLength 4 pre := by
    cases pre with
    | nil => exact absurd rfl hpreNe
    | cons f fs =>
      simp only [List.all_cons, Bool.and_eq_true] at hdimsAll
      have hsz := positive_field_size f hdimsAll.1.1
      simp only [XCDR2.bodyLength]; omega
  have hsufPos : 0 < XCDR2.bodyLength (4 + XCDR2.bodyLength 4 pre) suf := by
    cases suf with
    | nil => exact absurd rfl hsufNe
    | cons g gs =>
      simp only [List.all_cons, Bool.and_eq_true] at hdimsAll
      have hsz := positive_field_size g hdimsAll.2.1
      simp only [XCDR2.bodyLength]; omega
  have hltReader : XCDR2.bodyLength 4 pre < XCDR2.bodyLength 4 e.reader := by
    rw [hsplit, bodyLength_append]; omega
  have h32 : body.length < 256 ^ 4 := by
    simp only [bodyLengthMode, horig] at h32r; omega
  have hfit : extentForBody e.mode body.length ≤ e.maxSize := by
    refine Nat.le_trans (extentForBody_mono e.mode _ (XCDR2.bodyLength 4 e.reader) (by omega)) ?_
    simpa [bodyLengthMode, horig] using hfitr
  have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0 body
    (List.replicate (XCDR2.padding body.length) 0) List.length_replicate (fun _ => h32) hfit
  have hnotEmpty : body.isEmpty = false := by
    cases body with
    | nil => simp at hbl; omega
    | cons _ _ => rfl
  have hnotOpt : suf.all (!·.mandatory) = false := by
    cases h : suf.all (!·.mandatory)
    · rfl
    · have := List.all_eq_true.mp h fm hfmMem; simp [hfmMand] at this
  have hsp : splitPrefix 4 e.reader body = .error .missingMandatoryField := by
    rw [hsplit, splitPrefix_append_exact 4 pre suf body hdimsAll.1 hbl]
    cases suf with
    | nil => exact absurd rfl hsufNe
    | cons g gs => simp [hnotOpt]
  unfold decodePayload
  simp only [frameMode]
  rw [hex]
  simp [hready, hdel, hev, hbl, Nat.ne_of_lt hltReader, hltReader, hnotEmpty, hsp]

/-- Under `.boundedOpenSuffix`, truncating a shorter writer mid-gap or mid-field returns
`.error .partialMember` with zero defaulted values. -/
theorem open_suffix_partial_member_refused (e : InteropEndpoint) (maxSkip : Nat)
    (pre : XCDR2.Schema) (f : XCDR2.Field) (suf : XCDR2.Schema) (body : Bytes)
    (hdel : e.mode.isDelimited = true) (hev : e.evolution = .boundedOpenSuffix maxSkip)
    (hready : coreEndpointReady e = true) (hsplit : e.reader = pre ++ f :: suf)
    (hgt : XCDR2.bodyLength 4 pre < body.length)
    (hlt : body.length < XCDR2.bodyLength 4 pre +
      (XCDR2.gap (4 + XCDR2.bodyLength 4 pre) f + XCDR2.size f)) :
    decodePayload e (frameMode e.mode body) = .error .partialMember := by
  have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
  have hrcore :
      coreSchemaValid e.mode e.maxSize e.memberCap e.targetExtentLimit e.reader = true := by
    simp only [coreEndpointReady, interopWriters, List.all_cons, Bool.and_eq_true] at hready
    exact hready.1.1.2.1.1
  obtain ⟨_, _, h32r, hfitr, _, hdimsAll⟩ := coreSchemaValid_facts _ _ _ _ e.reader hrcore
  rw [hsplit, List.all_append, Bool.and_eq_true] at hdimsAll
  have hltReader : body.length < XCDR2.bodyLength 4 e.reader := by
    rw [hsplit, bodyLength_append, XCDR2.bodyLength]; omega
  have h32 : body.length < 256 ^ 4 := by
    simp only [bodyLengthMode, horig] at h32r; omega
  have hfit : extentForBody e.mode body.length ≤ e.maxSize := by
    refine Nat.le_trans (extentForBody_mono e.mode _ (XCDR2.bodyLength 4 e.reader) (by omega)) ?_
    simpa [bodyLengthMode, horig] using hfitr
  have hex := extractFrame_frameModeWith e.mode e.maxSize 0 0 body
    (List.replicate (XCDR2.padding body.length) 0) List.length_replicate (fun _ => h32) hfit
  have hnotEmpty : body.isEmpty = false := by
    cases body with
    | nil => simp at hgt
    | cons _ _ => rfl
  have hsp : splitPrefix 4 e.reader body = .error .partialMember := by
    rw [hsplit]
    exact splitPrefix_append_partial 4 pre f suf body hdimsAll.1 hgt hlt
  unfold decodePayload
  simp only [frameMode]
  rw [hex]
  simp [hready, hdel, hev, Nat.ne_of_lt hltReader, hltReader, hnotEmpty, hsp]

/-- A declared allocation failure after all wire checks succeed returns `.error .allocationFailed`
(mapped to `UCode.resourceExhausted`) and publishes zero defaulted values (`XE17`). -/
theorem read_interop_alloc_fail_no_default (e : InteropEndpoint) (bs : Bytes) (v : XCDR2.Value)
    (hok : decodePayload e bs = .ok v) :
    readInteropPayload e bs false = .error .allocationFailed ∧
    DecodeError.allocationFailed.status = .resourceExhausted := by
  simp [readInteropPayload, hok, DecodeError.status]

/-- Every accepted payload frame keeps its body slice strictly inside `bs`, pins `activeSchema`
to the exact branch selected by `decodePayload`, validates all Booleans of `activeSchema`, and
keeps every planned field read strictly inside the extracted body (`XCDR2.ReadsFit`, zero
overread). -/
theorem interop_no_overread (e : InteropEndpoint) (bs : Bytes) (v : XCDR2.Value)
    (hok : decodePayload e bs = .ok v) :
    ∃ body activeSchema,
      extractFrame e.mode e.maxSize bs = .ok body ∧
      e.mode.minHeaderSize + body.length ≤ bs.length ∧
      ((activeSchema = e.reader ∧
          (e.mode.isDelimited = false ∨
            (e.evolution ≠ .closedDeclared ∧
              (body.length = XCDR2.bodyLength 4 e.reader ∨
                e.alternatives.find?
                  (fun w => decide (XCDR2.bodyLength 4 w = body.length)) = none)))) ∨
        (activeSchema ∈ interopWriters e ∧
          bodyLengthMode e.mode activeSchema = body.length) ∨
        (e.mode.isDelimited = true ∧ e.evolution ≠ .closedDeclared ∧
          ∃ suf, splitPrefix 4 e.reader body = .ok (activeSchema, suf))) ∧
      XCDR2.scan e.mode.bodyOrigin activeSchema body = true ∧
      XCDR2.ReadsFit e.mode.bodyOrigin body.length activeSchema := by
  unfold decodePayload at hok
  cases hex : extractFrame e.mode e.maxSize bs with
  | error _ => simp [hex] at hok
  | ok body =>
    obtain ⟨_, _, _, _, _, hfit, _⟩ := extractFrame_sound e.mode e.maxSize bs body hex
    simp only [hex] at hok
    by_cases hready : coreEndpointReady e = true
    · simp only [hready, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hdel : e.mode.isDelimited with
      | false =>
        have horig : e.mode.bodyOrigin = 0 := by simp [Xcdr2Mode.bodyOrigin, hdel]
        simp only [hdel, Bool.not_false, ↓reduceIte] at hok
        by_cases hlt : body.length < bodyLengthMode e.mode e.reader
        · simp [hlt] at hok
        by_cases hgt : body.length > bodyLengthMode e.mode e.reader
        · simp [hlt, hgt] at hok
        cases hsc : XCDR2.scan 0 e.reader body with
        | false => simp [hlt, hgt, hsc] at hok
        | true =>
          have hroom : XCDR2.bodyLength 0 e.reader ≤ body.length := by
            simp only [bodyLengthMode, horig] at hlt hgt; omega
          exact ⟨body, e.reader, rfl, hfit, .inl ⟨rfl, .inl rfl⟩,
            by rw [horig]; exact hsc,
            by rw [horig]; exact XCDR2.layout_bounded _ _ _ hroom⟩
      | true =>
        have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
        simp only [hdel, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        cases hev : e.evolution with
        | closedDeclared =>
          simp only [hev] at hok
          cases hfind : (interopWriters e).find?
              (fun w => decide (XCDR2.bodyLength 4 w = body.length)) with
          | none => simp [hfind] at hok
          | some w =>
            cases hsc : XCDR2.scan 4 w body with
            | false => simp [hfind, hsc] at hok
            | true =>
              have hmem := List.mem_of_find?_eq_some hfind
              have hbl := find?_bodyLength_eq _ _ _ hfind
              exact ⟨body, w, rfl, hfit,
                .inr (.inl ⟨hmem, by simpa [bodyLengthMode, horig] using hbl⟩),
                by rw [horig]; exact hsc,
                by rw [horig]; exact XCDR2.layout_bounded _ _ _ (by omega)⟩
        | boundedOpenSuffix maxSkip =>
          simp only [hev] at hok
          have hneClosed : EvolutionPolicy.boundedOpenSuffix maxSkip ≠ .closedDeclared :=
            fun h => by cases h
          by_cases heq : body.length = XCDR2.bodyLength 4 e.reader
          · cases hsc : XCDR2.scan 4 e.reader body with
            | false => simp [heq, hsc] at hok
            | true =>
              exact ⟨body, e.reader, rfl, hfit,
                .inl ⟨rfl, .inr ⟨hneClosed, .inl heq⟩⟩,
                by rw [horig]; exact hsc,
                by rw [horig]; exact XCDR2.layout_bounded _ _ _ (by omega)⟩
          · by_cases hlt : body.length < XCDR2.bodyLength 4 e.reader
            · simp only [heq, ↓reduceIte, hlt] at hok
              by_cases hemp : body.isEmpty = true
              · simp [hemp] at hok
              simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hok
              cases hsp : splitPrefix 4 e.reader body with
              | error _ => simp [hsp] at hok
              | ok pair =>
                cases pair with | mk pre suf =>
                cases hsc : XCDR2.scan 4 pre body with
                | false => simp [hsp, hsc] at hok
                | true =>
                  obtain ⟨_, hpreLen, _⟩ := splitPrefix_sound 4 e.reader pre suf body hsp
                  exact ⟨body, pre, rfl, hfit,
                    .inr (.inr ⟨rfl, hneClosed, suf, hsp⟩),
                    by rw [horig]; exact hsc,
                    by rw [horig]; exact XCDR2.layout_bounded _ _ _ (by omega)⟩
            · simp only [heq, ↓reduceIte, hlt] at hok
              by_cases hre : e.reader.isEmpty = true
              · simp [hre] at hok
              simp only [hre, Bool.false_eq_true, ↓reduceIte] at hok
              cases hfind : e.alternatives.find?
                  (fun w => decide (XCDR2.bodyLength 4 w = body.length)) with
              | some w =>
                cases hsc : XCDR2.scan 4 w body with
                | false => simp [hfind, hsc] at hok
                | true =>
                  have hmem : w ∈ interopWriters e :=
                    List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfind)
                  have hbl := find?_bodyLength_eq _ _ _ hfind
                  exact ⟨body, w, rfl, hfit,
                    .inr (.inl ⟨hmem, by simpa [bodyLengthMode, horig] using hbl⟩),
                    by rw [horig]; exact hsc,
                    by rw [horig]; exact XCDR2.layout_bounded _ _ _ (by omega)⟩
              | none =>
                simp only [hfind] at hok
                by_cases hsk : body.length - XCDR2.bodyLength 4 e.reader > maxSkip
                · simp [hsk] at hok
                cases hsc : XCDR2.scan 4 e.reader body with
                | false => simp [hsk, hsc] at hok
                | true =>
                  exact ⟨body, e.reader, rfl, hfit,
                    .inl ⟨rfl, .inr ⟨hneClosed, .inr hfind⟩⟩,
                    by rw [horig]; exact hsc,
                    by rw [horig]; exact XCDR2.layout_bounded _ _ _ (by omega)⟩
    · simp [hready] at hok

/-- Every accepted payload frame satisfies `bs.length ≤ interopMaxInput e`,
`bs.length ≤ e.maxSize`, and `bs.length ≤ lim` whenever `e.targetExtentLimit = some lim`. -/
theorem interop_max_input_sound (e : InteropEndpoint) (bs : Bytes) (v : XCDR2.Value)
    (hok : decodePayload e bs = .ok v) :
    bs.length ≤ interopMaxInput e ∧ bs.length ≤ e.maxSize ∧
    (∀ lim, e.targetExtentLimit = some lim → bs.length ≤ lim) := by
  unfold decodePayload at hok
  cases hex : extractFrame e.mode e.maxSize bs with
  | error _ => simp [hex] at hok
  | ok body =>
    obtain ⟨_, _, _, hmax, hext, _, _⟩ := extractFrame_sound e.mode e.maxSize bs body hex
    simp only [hex] at hok
    by_cases hready : coreEndpointReady e = true
    · simp only [hready, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have htargetLe : ∀ lim, e.targetExtentLimit = some lim → interopMaxInput e ≤ lim := by
        intro lim hlim
        simp only [coreEndpointReady, Bool.and_eq_true] at hready
        have hallW := List.all_eq_true.mp hready.1.1.2
        have hwLim : ∀ w ∈ interopWriters e, extentMode e.mode w ≤ lim := by
          intro w hw
          have hcw := ((Bool.and_eq_true _ _).mp (hallW w hw)).1
          obtain ⟨_, _, _, _, htl, _⟩ := coreSchemaValid_facts _ _ _ _ w hcw
          simp only [hlim, Option.all_some, decide_eq_true_eq] at htl
          exact htl
        unfold interopMaxInput
        cases hdel : e.mode.isDelimited with
        | false => exact hwLim e.reader List.mem_cons_self
        | true =>
          cases hev : e.evolution with
          | closedDeclared =>
            apply foldl_max_le _ 0 lim (Nat.zero_le _)
            intro x hx
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
            exact hwLim w hw
          | boundedOpenSuffix maxSkip =>
            have hopen := hready.2
            simp only [hdel, hev, hlim, Option.all_some, Bool.and_eq_true,
              decide_eq_true_eq] at hopen
            exact hopen.2
      have hleIn : bs.length ≤ interopMaxInput e := by
        rw [hext]
        cases hdel : e.mode.isDelimited with
        | false =>
          have horig : e.mode.bodyOrigin = 0 := by simp [Xcdr2Mode.bodyOrigin, hdel]
          simp only [hdel, Bool.not_false, ↓reduceIte] at hok
          by_cases hlt : body.length < bodyLengthMode e.mode e.reader
          · simp [hlt] at hok
          by_cases hgt : body.length > bodyLengthMode e.mode e.reader
          · simp [hlt, hgt] at hok
          have heq : body.length = bodyLengthMode e.mode e.reader := by omega
          simp [interopMaxInput, hdel, extentMode, heq]
        | true =>
          have horig : e.mode.bodyOrigin = 4 := by simp [Xcdr2Mode.bodyOrigin, hdel]
          simp only [hdel, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          cases hev : e.evolution with
          | closedDeclared =>
            simp only [hev] at hok
            cases hfind : (interopWriters e).find?
                (fun w => decide (XCDR2.bodyLength 4 w = body.length)) with
            | none => simp [hfind] at hok
            | some w =>
              have hmem := List.mem_of_find?_eq_some hfind
              have hbl := find?_bodyLength_eq _ _ _ hfind
              have heq : extentForBody e.mode body.length = extentMode e.mode w := by
                simp [extentMode, bodyLengthMode, horig, hbl]
              rw [heq]
              simp only [interopMaxInput, hdel, hev]
              exact foldl_max_ge _ 0 _ (.inr (List.mem_map_of_mem hmem))
          | boundedOpenSuffix maxSkip =>
            simp only [hev] at hok
            simp only [interopMaxInput, hdel, hev]
            apply extentForBody_mono
            have hleR : bodyLengthMode e.mode e.reader ≤
                max (maxDeclaredBody e) (bodyLengthMode e.mode e.reader + maxSkip) := by omega
            by_cases heq : body.length = XCDR2.bodyLength 4 e.reader
            · simpa [bodyLengthMode, horig, heq] using hleR
            · by_cases hlt : body.length < XCDR2.bodyLength 4 e.reader
              · simp only [bodyLengthMode, horig]; omega
              · simp only [heq, ↓reduceIte, hlt] at hok
                by_cases hre : e.reader.isEmpty = true
                · simp [hre] at hok
                simp only [hre, Bool.false_eq_true, ↓reduceIte] at hok
                cases hfind : e.alternatives.find?
                    (fun w => decide (XCDR2.bodyLength 4 w = body.length)) with
                | some w =>
                  have hmem : w ∈ interopWriters e :=
                    List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfind)
                  have hbl : body.length = bodyLengthMode e.mode w := by
                    simp only [bodyLengthMode, horig]
                    exact (find?_bodyLength_eq _ _ _ hfind).symm
                  have hdecl : bodyLengthMode e.mode w ≤ maxDeclaredBody e :=
                    foldl_max_ge _ 0 _ (.inr (List.mem_map_of_mem hmem))
                  rw [hbl]
                  exact Nat.le_trans hdecl (Nat.le_max_left _ _)
                | none =>
                  simp only [hfind] at hok
                  by_cases hsk : body.length - XCDR2.bodyLength 4 e.reader > maxSkip
                  · simp [hsk] at hok
                  simp only [bodyLengthMode, horig]
                  omega
      exact ⟨hleIn, hmax, fun lim hlim => Nat.le_trans hleIn (htargetLe lim hlim)⟩
    · simp [hready] at hok

/-- Composition fit theorem: when `Serialized.setup d = true` with `d.inner` built via
`interopPayloadContract`, every payload frame accepted by `decodePayload e` (including bounded
open-suffix and evolved writers) fits inside `d.maxExtent` alongside the E2E header. -/
theorem interop_all_accepted_fit_composition (e : InteropEndpoint) (id : Nat) (wa ra : Bool)
    (d : Serialized.Composition XCDR2.Value)
    (hInner : d.inner = interopPayloadContract e id wa ra)
    (hSetup : Serialized.setup d = true)
    (bs : Bytes) (v : XCDR2.Value) (hAcc : decodePayload e bs = .ok v) :
    E2E.headerSize d.kind + bs.length ≤ d.maxExtent := by
  obtain ⟨_, _, _, _, _, _, _, hInMax, _, _⟩ := Serialized.setup_facts d none hSetup
  have hMaxLe : E2E.headerSize d.kind + interopMaxInput e ≤ d.maxExtent :=
    (hInMax (interopMaxInput e) (by simp [hInner, interopPayloadContract])).2
  have hBsLe := (interop_max_input_sound e bs v hAcc).1
  omega

/-- `DecodeError.stringTooLong` maps to `UCode.resourceExhausted`, matching
`frameTooLarge` and `allocationFailed` for configured size-bound rejections. -/
theorem stringTooLong_status_resourceExhausted :
    DecodeError.stringTooLong.status = .resourceExhausted := rfl

#guard DecodeError.stringTooLong.status == .resourceExhausted

end UPProtocol.Wires.XcdrInterop
