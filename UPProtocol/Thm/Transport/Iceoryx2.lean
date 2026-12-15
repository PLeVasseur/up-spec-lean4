import UPProtocol.Spec.Transport.Iceoryx2

/-!
# iceoryx2 neutral header and layout bounds

## Main definitions

* `Layout`, `header`, `checkLayout`, `check`, `extract`, `write`.

## Main theorems

* `word_size`, `header_size`, `checked_end`, `version_first`,
  `neutral_long_gap_accepted`, `metadata_required_rejects_zero`,
  `object_max_rejects_metadata`, `object_max_rejects_offset`,
  `object_max_rejects_payload`, `object_max_rejects_extent`,
  `alignment_max_rejects`, `extract_rejects_object_or_alignment_overflow`,
  `object_and_alignment_ceiling_regression`.

## up-spec References

* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-header-version~1`
  * `def~up-transport-iceoryx2-receive-envelope~2`
-/

namespace UPProtocol.Transport.Iceoryx2

/-- Each native-order field is eight bytes on either processor. -/
theorem word_size (order : Endian) (n : UInt64) : (word order n).length = 8 := by
  cases order <;> simp [word,little]

/-- User header size is 40 bytes independent of data or processor endianness. -/
theorem header_size (order : Endian) (h : Layout) : (header order h).length = 40 := by
  simp [header,word_size]

/-- No mapped slice may run past storage, the target unsigned address ceiling, the single-object
displacement ceiling, or the implementation alignment ceiling. -/
theorem checked_end (r : Limits) (base size : Nat) (h : Layout)
    (ok : checkLayout r base size h = none) :
    h.offset.toNat + h.payload.toNat ≤ size ∧
    base + (h.offset.toNat + h.payload.toNat) ≤ r.addressMax ∧
    h.metadata.toNat ≤ r.objectMax ∧
    h.offset.toNat ≤ r.objectMax ∧
    h.payload.toNat ≤ r.objectMax ∧
    h.offset.toNat + h.payload.toNat ≤ r.objectMax ∧
    h.alignment.toNat ≤ r.alignmentMax ∧
    h.alignment.toNat ≤ r.addressMax := by
  have hWidth :
      ([h.metadata, h.offset, h.payload, h.alignment].any (·.toNat > r.addressMax) ||
        h.metadata.toNat > r.objectMax || h.offset.toNat > r.objectMax ||
        h.payload.toNat > r.objectMax || h.offset.toNat + h.payload.toNat > r.objectMax ||
        h.alignment.toNat > r.alignmentMax) = false := by
    unfold checkLayout at ok
    dsimp only at ok
    split at ok
    · contradiction
    · rename_i hNot; simpa using hNot
  have limit : bounded r base size h := by
    unfold checkLayout at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp_all
  simp only [bounded, decide_eq_true_eq] at limit
  simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at hWidth
  have hAlignAddr : h.alignment.toNat ≤ r.addressMax := by
    have hna : ¬ h.alignment.toNat > r.addressMax := hWidth.1.1.1.1.1 h.alignment (by simp)
    omega
  omega

/-- Any metadata length exceeding the single-object ceiling is refused at check 3 (`.width`). -/
theorem object_max_rejects_metadata (r : Limits) (base size : Nat) (h : Layout)
    (over : h.metadata.toNat > r.objectMax) :
    checkLayout r base size h = some .width := by
  have hgt : decide (h.metadata.toNat > r.objectMax) = true := decide_eq_true over
  simp [checkLayout, hgt]

/-- Any payload offset exceeding the single-object ceiling is refused at check 3 (`.width`). -/
theorem object_max_rejects_offset (r : Limits) (base size : Nat) (h : Layout)
    (over : h.offset.toNat > r.objectMax) :
    checkLayout r base size h = some .width := by
  have hgt : decide (h.offset.toNat > r.objectMax) = true := decide_eq_true over
  simp [checkLayout, hgt]

/-- Any payload length exceeding the single-object ceiling is refused at check 3 (`.width`). -/
theorem object_max_rejects_payload (r : Limits) (base size : Nat) (h : Layout)
    (over : h.payload.toNat > r.objectMax) :
    checkLayout r base size h = some .width := by
  have hgt : decide (h.payload.toNat > r.objectMax) = true := decide_eq_true over
  simp [checkLayout, hgt]

/-- Any mathematical sum `o + n` exceeding the single-object ceiling is refused at check 3. -/
theorem object_max_rejects_extent (r : Limits) (base size : Nat) (h : Layout)
    (over : h.offset.toNat + h.payload.toNat > r.objectMax) :
    checkLayout r base size h = some .width := by
  have hgt : decide (h.offset.toNat + h.payload.toNat > r.objectMax) = true :=
    decide_eq_true over
  simp [checkLayout, hgt]

/-- Any alignment exceeding the implementation alignment ceiling is refused at check 3. -/
theorem alignment_max_rejects (r : Limits) (base size : Nat) (h : Layout)
    (over : h.alignment.toNat > r.alignmentMax) :
    checkLayout r base size h = some .width := by
  have hgt : decide (h.alignment.toNat > r.alignmentMax) = true := decide_eq_true over
  simp [checkLayout, hgt]

/-- `extract` refuses with `.error .width` before slicing whenever a structurally valid header
violates the single-object displacement ceiling or the implementation alignment ceiling. -/
theorem extract_rejects_object_or_alignment_overflow (r : Limits) (f : Frame)
    (hLen : f.headerBytes.length = 40) (hAlign : f.headerBase % 8 = 0)
    (hAddr : f.headerBase + 39 ≤ r.addressMax) (hVer : f.headerBytes.head? = some 0)
    (hRes : (f.headerBytes.drop 1 |>.take 7).any (· != 0) = false)
    (hOver : let h := layout r.order f.headerBytes
             h.metadata.toNat > r.objectMax ∨ h.offset.toNat > r.objectMax ∨
             h.payload.toNat > r.objectMax ∨
             h.offset.toNat + h.payload.toNat > r.objectMax ∨
             h.alignment.toNat > r.alignmentMax) :
    extract r f = .error .width := by
  have hck : checkLayout r f.base f.region.length (layout r.order f.headerBytes) = some .width := by
    rcases hOver with hm | ho | hn | hon | ha
    · exact object_max_rejects_metadata r _ _ _ hm
    · exact object_max_rejects_offset r _ _ _ ho
    · exact object_max_rejects_payload r _ _ _ hn
    · exact object_max_rejects_extent r _ _ _ hon
    · exact alignment_max_rejects r _ _ _ ha
  have hCheck : check r f = some .width := by
    unfold check
    simp only [hLen, hAlign, hVer, hRes, hck, Nat.not_lt.mpr hAddr, bne_self_eq_false,
      Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
  simp [extract, hCheck]

/-- Check 1 wins over corrupt reserved bytes and invalid region geometry. -/
theorem version_first (r : Limits) (f : Frame) (width : f.headerBytes.length = 40)
    (aligned : f.headerBase % 8 = 0) (fits : f.headerBase + 39 ≤ r.addressMax)
    (bad : f.headerBytes.head? ≠ some 0) : check r f = some .version := by
  simp [check, width, aligned, Nat.not_lt.mpr fits, bad]

/-- Without an explicit enclosing ceiling, neutral `checkLayout` accepts an aligned,
non-overlapping long-gap region (`M=P=1, A=8, offset=16, size=17`), whereas setting an
explicit enclosing bound `M + P + A - 1 = 9` rejects it. -/
theorem neutral_long_gap_accepted :
    let lim : Limits := { metadata := 1, payload := 1, alignment := 8, addressMax := 255 }
    checkLayout lim 8 17 ⟨1, 16, 1, 8⟩ = none ∧
    checkLayout { lim with enclosingMax := some 9 } 8 17 ⟨1, 16, 1, 8⟩ = some .extent := by
  decide +kernel

/-- When `metadataRequired = true`, zero metadata length is rejected with `.extent`;
when `false`, zero metadata passes neutral geometry. -/
theorem metadata_required_rejects_zero :
    let lim : Limits := { metadata := 1, payload := 1, alignment := 8, addressMax := 255 }
    checkLayout lim 8 0 ⟨0, 0, 0, 8⟩ = none ∧
    checkLayout { lim with metadataRequired := true } 8 0 ⟨0, 0, 0, 8⟩ = some .extent := by
  decide +kernel

/-- Regression for `CA-04-B01` (`def~up-transport-iceoryx2-receive-envelope~2`):
tests equality and first overflow for `m`, `o`, `n`, `o + n`, and `a` under distinct
unsigned-address (`255`), single-object (`127`), and alignment (`8`) ceilings, preserves
legal high mappings above `objectMax` and empty-payload end alignment, and checks the
default 64-bit signed single-object ceiling (`2^63 - 1` vs `2^63`). -/
theorem object_and_alignment_ceiling_regression :
    let lim : Limits :=
      { metadata := 128, payload := 128, alignment := 8
        addressMax := 255, objectMax := 127, alignmentMax := 8 }
    let framed (h : Layout) (base size : Nat) : Frame :=
      { headerBase := 8, headerBytes := header .littleEndian h
        base, region := List.replicate size 0 }
    let lim64 : Limits := { metadata := 2^64 - 1, payload := 2^64 - 1, alignment := 8 }
    -- Equality and first overflow for `m`
    checkLayout lim 121 127 ⟨127, 127, 0, 8⟩ = none ∧
    checkLayout lim 121 127 ⟨128, 127, 0, 8⟩ = some .width ∧
    -- Equality and first overflow for `o` (including P017 witness at base 64, size 128)
    checkLayout lim 121 127 ⟨1, 127, 0, 8⟩ = none ∧
    check lim (framed ⟨1, 128, 0, 8⟩ 64 128) = some .width ∧
    -- Equality and first overflow for `n`
    checkLayout lim 128 127 ⟨0, 0, 127, 8⟩ = none ∧
    checkLayout lim 64 128 ⟨0, 0, 128, 8⟩ = some .width ∧
    -- Equality and first overflow for `o + n` with individual `o, n ≤ 127`
    checkLayout lim 128 127 ⟨1, 64, 63, 8⟩ = none ∧
    checkLayout lim 64 128 ⟨1, 64, 64, 8⟩ = some .width ∧
    -- Equality and first overflow for `a` (including P018 witness at base 56, size 8)
    extract lim (framed ⟨1, 8, 0, 8⟩ 56 8) = .ok ([0], 0) ∧
    extract lim (framed ⟨1, 8, 0, 16⟩ 56 8) = .error .width ∧
    -- Legal high mapping above `objectMax` and mapped-address overflow above `addressMax`
    checkLayout lim 128 127 ⟨1, 120, 7, 8⟩ = none ∧
    checkLayout lim 200 56 ⟨1, 48, 8, 8⟩ = some .extent ∧
    -- Preserved P019 long-gap empty payload end and misaligned end rejection
    check lim (framed ⟨1, 16, 0, 8⟩ 64 16) = none ∧
    check lim (framed ⟨1, 16, 0, 8⟩ 65 16) = some .mappedAddress ∧
    -- Default 64-bit signed single-object (`2^63 - 1`) and alignment (`2^63`) ceilings
    checkLayout lim64 9 (2^63 - 1) ⟨1, UInt64.ofNat (2^63 - 1), 0, 8⟩ = none ∧
    checkLayout lim64 8 (2^63) ⟨1, UInt64.ofNat (2^63), 0, 8⟩ = some .width ∧
    checkLayout lim64 8 (2^63) ⟨0, 0, UInt64.ofNat (2^63), 8⟩ = some .width ∧
    checkLayout lim64 (2^63) 0 ⟨0, 0, 0, UInt64.ofNat (2^63)⟩ = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end UPProtocol.Transport.Iceoryx2
