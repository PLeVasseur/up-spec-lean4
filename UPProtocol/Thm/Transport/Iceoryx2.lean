import UPProtocol.Spec.Transport.Iceoryx2

/-!
# iceoryx2 neutral header and layout bounds

## Main definitions

* `Layout`, `Limits.coherent`, `header`, `checkLayout`, `check`, `extract`, `write`,
  `Limits.withAddressMax`, `Limits.validated`, `checkedLayout`, `checkedCheck`, `checkedWrite`.

## Main theorems

* `word_size`, `header_size`, `checked_end`, `version_first`,
  `default_limits_coherent`, `default_limits_64`, `coherent_checked_end`,
  `neutral_long_gap_accepted`, `signed_width8_object_cap`, `metadata_required_rejects_zero`,
  `object_max_rejects_metadata`, `object_max_rejects_offset`,
  `object_max_rejects_payload`, `object_max_rejects_extent`,
  `alignment_max_rejects`, `extract_rejects_object_or_alignment_overflow`,
  `object_and_alignment_ceiling_regression`.
* `withAddressMax_coherent`, `withAddressMax_objectMax`,
  `validated_spec`, `checked_incoherent_width`, `checked_coherent_same`,
  `width_update_regression`.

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
    (hLen : f.headerBytes.length = 40) (hNonNull : f.headerBase ≠ 0)
    (hAlign : f.headerBase % 8 = 0)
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
    have h0 : (f.headerBase == 0) = false := beq_false_of_ne hNonNull
    unfold check
    simp only [hLen, h0, hAlign, hVer, hRes, hck, Nat.not_lt.mpr hAddr,
      bne_self_eq_false, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold extract checkedCheck
  cases r.coherent <;> simp [hCheck]

/-- Check 1 wins over corrupt reserved bytes and invalid region geometry. -/
theorem version_first (r : Limits) (f : Frame) (width : f.headerBytes.length = 40)
    (nonNull : f.headerBase ≠ 0)
    (aligned : f.headerBase % 8 = 0) (fits : f.headerBase + 39 ≤ r.addressMax)
    (bad : f.headerBytes.head? ≠ some 0) : check r f = some .version := by
  simp [check, width, nonNull, aligned, Nat.not_lt.mpr fits, bad]

/-- Null `headerBase` is rejected by `check` as `.header`, and null `base` is rejected by
`checkLayout` as `.mappedAddress` when earlier checks pass. -/
theorem check_rejects_null_headerBase (r : Limits) (f : Frame) (h0 : f.headerBase = 0) :
    check r f = some .header := by
  simp [check, h0]

/-- Ceilings left to their defaults are coherent for every address ceiling and either
displacement declaration (`def~up-transport-iceoryx2-receive-envelope~2`). -/
theorem default_limits_coherent (m p a addressMax : Nat) (signedDisplacements : Bool) :
    ({ metadata := m, payload := p, alignment := a, addressMax, signedDisplacements } :
      Limits).coherent = true := by
  simp [Limits.coherent]

/-- Deriving the single-object and alignment ceilings from `addressMax` leaves the 64-bit
defaults exactly as before: `2^64 - 1`, signed displacements, `2^63 - 1` and `2^63`. -/
theorem default_limits_64 (m p a : Nat) :
    let lim : Limits := { metadata := m, payload := p, alignment := a }
    lim.addressMax = 2^64 - 1 ∧ lim.signedDisplacements = true ∧
    lim.objectMax = 2^63 - 1 ∧ lim.alignmentMax = 2^63 ∧ lim.coherent = true :=
  ⟨rfl, rfl, rfl, rfl, default_limits_coherent m p a _ true⟩

/-- On coherent limits an accepted layout meets the sealed width caps themselves: the alignment
is at most `2^(W - 1)`, every offset and extent is within the address ceiling, and under signed
displacements each of `m`, `o`, `n` and `o + n` is at most `2^(W - 1) - 1`
(`def~up-transport-iceoryx2-receive-envelope~2`). -/
theorem coherent_checked_end (r : Limits) (base size : Nat) (h : Layout)
    (coherent : r.coherent = true) (ok : checkLayout r base size h = none) :
    h.alignment.toNat ≤ (r.addressMax + 1) / 2 ∧
    h.offset.toNat + h.payload.toNat ≤ r.addressMax ∧
    (r.signedDisplacements = true →
      h.metadata.toNat ≤ r.addressMax / 2 ∧ h.offset.toNat ≤ r.addressMax / 2 ∧
      h.payload.toNat ≤ r.addressMax / 2 ∧
      h.offset.toNat + h.payload.toNat ≤ r.addressMax / 2) := by
  have ends := checked_end r base size h ok
  simp only [Limits.coherent, decide_eq_true_eq] at coherent
  refine ⟨by omega, by omega, fun signed => ?_⟩
  have cap : r.objectMax ≤ r.addressMax / 2 := by simpa [signed] using coherent.1
  omega

/-- Without an explicit enclosing ceiling, neutral `checkLayout` accepts an aligned,
non-overlapping long-gap region (`M=P=1, A=8, offset=16, size=17`), whereas setting an
explicit enclosing bound `M + P + A - 1 = 9` rejects it. The limits are a coherent signed
8-bit target: the ceilings follow `addressMax := 255` as `127` and `128`. -/
theorem neutral_long_gap_accepted :
    let lim : Limits := { metadata := 1, payload := 1, alignment := 8, addressMax := 255 }
    lim.coherent = true ∧ lim.objectMax = 127 ∧ lim.alignmentMax = 128 ∧
    checkLayout lim 8 17 ⟨1, 16, 1, 8⟩ = none ∧
    checkLayout { lim with enclosingMax := some 9 } 8 17 ⟨1, 16, 1, 8⟩ = some .extent := by
  decide +kernel

/-- Regression (`def~up-transport-iceoryx2-receive-envelope~2`): narrowing only
`addressMax` to `255` now describes a signed 8-bit receiver. It refuses offset `128` and extent
`129`, separately and together, and accepts the last extent `127` and the alignment `128`. A
target that declares unsigned displacements is coherent with the ceiling `255` and accepts the
same layout. Restoring the former `2^63 - 1` ceiling by hand accepts it too, but that value is
not coherent. -/
theorem signed_width8_object_cap :
    let lim : Limits := { metadata := 1, payload := 1, alignment := 8, addressMax := 255 }
    let wide : Limits :=
      { metadata := 1, payload := 1, alignment := 8, addressMax := 255
        signedDisplacements := false }
    let hybrid : Limits := { lim with objectMax := 2^63 - 1, alignmentMax := 2^63 }
    -- Offset 128 with extent 129, offset 128 alone and extent 129 alone
    checkLayout lim 8 129 ⟨1, 128, 1, 8⟩ = some .width ∧
    checkLayout { lim with payload := 0 } 8 128 ⟨1, 128, 0, 8⟩ = some .width ∧
    checkLayout { lim with payload := 9 } 8 129 ⟨1, 120, 9, 8⟩ = some .width ∧
    -- Last accepted extent and alignment, first refused alignment
    checkLayout { lim with payload := 7 } 8 127 ⟨1, 120, 7, 8⟩ = none ∧
    checkLayout lim 128 0 ⟨0, 0, 0, 128⟩ = none ∧
    checkLayout { lim with alignmentMax := 127 } 128 0 ⟨0, 0, 0, 128⟩ = some .width ∧
    -- Declared unsigned displacements
    wide.coherent = true ∧ wide.objectMax = 255 ∧ wide.alignmentMax = 128 ∧
    checkLayout wide 8 129 ⟨1, 128, 1, 8⟩ = none ∧
    -- The former default pairing is reported as incoherent
    hybrid.coherent = false ∧ { lim with objectMax := 128 }.coherent = false ∧
    { lim with alignmentMax := 129 }.coherent = false ∧
    { wide with objectMax := 256 }.coherent = false ∧
    { lim with objectMax := 54, alignmentMax := 8 }.coherent = true ∧
    checkLayout hybrid 8 129 ⟨1, 128, 1, 8⟩ = none := by
  decide +kernel

/-- When `metadataRequired = true`, zero metadata length is rejected with `.extent`;
when `false`, zero metadata passes neutral geometry. -/
theorem metadata_required_rejects_zero :
    let lim : Limits := { metadata := 1, payload := 1, alignment := 8, addressMax := 255 }
    checkLayout lim 8 0 ⟨0, 0, 0, 8⟩ = none ∧
    checkLayout { lim with metadataRequired := true } 8 0 ⟨0, 0, 0, 8⟩ = some .extent := by
  decide +kernel

/-- Regression (`def~up-transport-iceoryx2-receive-envelope~2`):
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

/-! ### A width change cannot widen the signed ceilings -/

/-- Rebuilding limits for any width yields coherent ceilings, signed or unsigned. -/
theorem withAddressMax_coherent (r : Limits) (w : Nat) :
    (r.withAddressMax w).coherent = true := by
  cases hs : r.signedDisplacements <;>
    simp [Limits.withAddressMax, Limits.coherent, hs]

/-- The rebuilt single-object ceiling is exactly the width's cap: `2^(W - 1) - 1` (`w / 2`)
under signed displacements, `w` under declared unsigned displacements. -/
theorem withAddressMax_objectMax (r : Limits) (w : Nat) :
    (r.withAddressMax w).objectMax = (if r.signedDisplacements then w / 2 else w) ∧
      (r.withAddressMax w).alignmentMax = (w + 1) / 2 ∧
      (r.withAddressMax w).addressMax = w := ⟨rfl, rfl, rfl⟩

/-- `Limits.validated` admits exactly the coherent limits, unchanged. -/
theorem validated_spec (r : Limits) :
    (r.coherent = true → r.validated = some r) ∧ (r.coherent = false → r.validated = none) :=
  ⟨fun ok => by simp [Limits.validated, ok], fun bad => by simp [Limits.validated, bad]⟩

/-- Incoherent limits are a `.width` refusal at every checked neutral entry. -/
theorem checked_incoherent_width (r : Limits) (base size : Nat) (h : Layout) (f : Frame)
    (hb b : Nat) (m p : Bytes) (tail : Nat) (bad : r.coherent = false) :
    checkedLayout r base size h = some .width ∧ checkedCheck r f = some .width ∧
      extract r f = .error .width ∧ checkedWrite r hb b m p tail = none := by
  simp [checkedLayout, checkedCheck, extract, checkedWrite, bad]

/-- Coherent limits leave every checked neutral entry equal to its held original. -/
theorem checked_coherent_same (r : Limits) (base size : Nat) (h : Layout) (f : Frame)
    (hb b : Nat) (m p : Bytes) (tail : Nat) (ok : r.coherent = true) :
    checkedLayout r base size h = checkLayout r base size h ∧ checkedCheck r f = check r f ∧
      checkedWrite r hb b m p tail = write r hb b m p tail := by
  simp [checkedLayout, checkedCheck, checkedWrite, ok]

/-- Default signed 64-bit limits with one byte of metadata and payload and alignment 8. -/
private def wide : Limits := { metadata := 1, payload := 1, alignment := 8 }

/-- Default signed 64-bit limits admitting a 127-byte payload. -/
private def wide127 : Limits := { metadata := 8, payload := 127, alignment := 8 }

/-- Regression. The structure update `{ wide with addressMax := 255 }` keeps
`objectMax = 2^63 - 1` (incoherent) and its raw `checkLayout` still accepts offset 128 > 127,
but every checked entry refuses it with `.width`. The rebuilt `wide.withAddressMax 255` is
coherent and refuses offset 128; at 8 bits `o + n = 127` passes and `o + n = 128` is `.width`. -/
theorem width_update_regression :
    ({ wide with addressMax := 255 } : Limits).coherent = false ∧
    checkLayout { wide with addressMax := 255 } 8 129 ⟨1, 128, 1, 8⟩ = none ∧
    checkedLayout { wide with addressMax := 255 } 8 129 ⟨1, 128, 1, 8⟩ = some .width ∧
    (wide.withAddressMax 255).objectMax = 127 ∧
    checkLayout (wide.withAddressMax 255) 8 129 ⟨1, 128, 1, 8⟩ = some .width ∧
    checkedLayout (wide127.withAddressMax 255) 8 127 ⟨1, 120, 7, 8⟩ = none ∧
    checkedLayout (wide127.withAddressMax 255) 8 128 ⟨1, 120, 8, 8⟩ = some .width ∧
    (wide.withAddressMax (2^32 - 1)).objectMax = 2^31 - 1 ∧
    checkedLayout { wide with addressMax := 2^32 - 1 } 0 (2^31 + 8)
      ⟨1, UInt64.ofNat (2^31), 0, 8⟩ = some .width ∧
    checkedLayout (wide.withAddressMax (2^32 - 1)) 0 (2^31 + 8)
      ⟨1, UInt64.ofNat (2^31), 0, 8⟩ = some .width := by
  decide

end UPProtocol.Transport.Iceoryx2

namespace UPProtocol.Transport.Iceoryx2.Shared

/-- An accepted mapping is non-overlapping, with even the empty start address in range. -/
theorem mapped_bounds (r : Limits) (h : Layout) (n : Nat) (m : Mapping) (ok : mappedAt r h n m) :
    m.region + h.offset.toNat ≤ r.addressMax ∧
    m.region + h.offset.toNat + h.payload.toNat ≤ r.addressMax ∧
    (m.user + 40 ≤ m.region ∨ m.region + n ≤ m.user) := by
  simp [mappedAt] at ok
  omega

/-- A sender cannot establish compatibility on its local mapping alone. -/
theorem peer_order (r : Limits) (f : Frame) (ps : List (Mapping × Endian)) (m : Mapping)
    (o : Endian) (h : sharedLayout r f ps) (mem : (m,o) ∈ ps) : o = r.order := by
  simp only [sharedLayout, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.2 (m,o) mem).1.1

/-- Exactly one charged row or one observable loss per attempted recipient. -/
theorem offer_account (s : Bank) (peer cap depth : Nat) :
    let t := offerCredit s peer cap depth .queued
    t.rows.length + t.lost = s.rows.length + s.lost + 1 := by
  unfold offerCredit
  split <;> simp <;> omega

/-- Crash handling preserves every physical slot. -/
theorem crash_debt (s : Bank) (peer : Nat) :
    (peerDied s peer).rows.length = s.rows.length := by simp [peerDied]

/-- A worker in a different instance cannot reclaim this credit. -/
theorem foreign_return (s : Bank) (k : Token) (h : k.pool ≠ s.pool) :
    physicalReturn s k = s := by simp [physicalReturn, h]

private def lim : Limits :=
  { metadata := 4, payload := 8, alignment := 4, addressMax := 255 }
private def frame : Frame := ⟨8,header .littleEndian ⟨1,4,4,4⟩,244,List.replicate 8 0⟩
#guard sharedLayout lim frame [(⟨8,120⟩,.littleEndian)]
#guard !sharedLayout lim frame [(⟨8,121⟩,.littleEndian)]
#guard !sharedLayout lim frame [(⟨8,120⟩,.bigEndian)]
#guard !mappedAt lim ⟨0,8,0,4⟩ 8 ⟨8,248⟩
#guard !mappedAt lim ⟨0,4,0,4⟩ 8 ⟨8,12⟩
private def sent := offerCredit ⟨3,0,[],0⟩ 2 1 1 .queued
#guard (offerCredit sent 4 1 1 .queued).lost == 1
#guard (physicalReturn sent ⟨3,2,0⟩).rows.length == 1
#guard (physicalReturn (peerDied sent 2) ⟨3,2,0⟩).rows == []

/-- Logical release alone never discharges an unrelated token. -/
theorem physical_evidence (s : Bank) (k : Token) (h : physicalReturn s k ≠ s) :
    s.rows.lookup k = some .returning := by
  unfold physicalReturn at h
  split at h
  · rename_i ok
    simpa using (Bool.and_eq_true _ _ |>.mp ok).2
  · contradiction

/-- No message can be borrowed twice by transferring an existing token. -/
theorem conserve (p q : Pool) (n : Nat) (k : Token) (b : Bool)
    (h : transferCredit p n k b = some q) : q.bank.rows.length = p.bank.rows.length := by
  cases b <;> simp [transferCredit,guard,bind,Option.bind] at h
  all_goals split at h <;> simp_all
  all_goals split at h <;> simp_all
  all_goals try split at h <;> simp_all
  all_goals subst q; simp

/-- A frozen publisher cannot acquire new capacity on a worker wake. -/
theorem freeze_reserve (p : Pool) (n a g : Nat) (w : Bool) (h : p.frozen) :
    reserveStatus p n a g w = none := by simp [reserveStatus,h]

/-- A missing publisher identity refuses the whole operation. -/
theorem foreign_publisher (p : Pool) (n : Nat) (r : Limits) (f : Frame)
    (ps : List (Nat × Mapping × Endian)) (h : n ≠ p.producer) :
    broadcast p n r f ps = none := by simp [broadcast,guard,h]

/-- A charged broadcast passes the checked decoder at both ends of every remapping. -/
theorem broadcast_checked (p q : Pool) (n : Nat) (r : Limits) (f : Frame)
    (ps : List (Nat × Mapping × Endian)) (ok : broadcast p n r f ps = some q) :
    checkedCheck r f = none ∧ ∀ x ∈ ps,
      checkedCheck r {f with headerBase := x.2.1.user, base := x.2.1.region} = none := by
  simp [broadcast,guard] at ok
  split at ok
  · next h =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at h
      exact ⟨h.1.2, h.2⟩
  · contradiction

private def examplePool : Pool := ⟨1,sent,1,1,1,0,false⟩
private def narrow : Limits := {metadata := 1,payload := 2,alignment := 1,addressMax := 65535}
private def nearTop (base : Nat) : Frame := ⟨8,header .littleEndian ⟨1,1,2,1⟩,base,[1,2,3]⟩
private def deliver (a b : Nat) :=
  broadcast {examplePool with capacity := 2} 1 narrow (nearTop a) [(3,⟨8,b⟩,.littleEndian)]
#guard (deliver 65532 65532).isSome
#guard (deliver 65533 65532).isNone && (deliver 65532 65533).isNone
#guard (deliver 65534 65532).isNone && (deliver 65532 65534).isNone
private def credit : Token := ⟨3,2,0⟩
#guard (transferCredit examplePool 2 credit false).map (·.bank.rows) == some [(credit,.borrowed)]
#guard transferCredit examplePool 1 credit true == none
#guard ((transferCredit examplePool 2 credit true).bind
  (fun p => transferCredit p 2 credit true)).isNone
#guard reserveStatus examplePool 8 4 8 false == some (false,false)
#guard reserveStatus examplePool 8 4 8 true == some (false,true)
#guard reserveStatus examplePool 9 4 8 true == none
#guard (broadcast {examplePool with capacity := 2} 1 lim frame
  [(2,⟨8,120⟩,.littleEndian),(3,⟨8,120⟩,.littleEndian)]).map
    (fun p => (p.bank.lost,p.bank.rows.length)) == some (1,2)

/-- Neither history rotation nor the lack of a history credit loses a recipient. -/
theorem rotation_loss (s : Bank) (p c d : Nat) :
    (rotateHistory s p c d).lost = s.lost := by
  have noLoss (b : Bank) : (offerCredit b p c d .history).lost = b.lost := by
    unfold offerCredit
    split <;> rfl
  unfold rotateHistory
  split
  · rfl
  · exact noLoss _

/-- Producer death freezes the pool, blocking all subsequent broadcasts and slot reservations
while conserving every physical slot credit. -/
theorem pool_peerDied_producer_freezes (pool : Pool) (n : Nat) (r : Limits) (f : Frame)
    (ps : List (Nat × Mapping × Endian)) (sz al gr : Nat) (w : Bool) :
    let dead := pool.peerDied pool.producer
    dead.frozen = true ∧ dead.bank.rows.length = pool.bank.rows.length ∧
      broadcast dead n r f ps = none ∧ reserveStatus dead sz al gr w = none := by
  simp [Pool.peerDied, peerDied, broadcast, reserveStatus, guard]

/-- A publisher cannot appear as its own subscriber peer in `broadcast`. -/
theorem broadcast_rejects_self_peer (pool : Pool) (n : Nat) (r : Limits) (f : Frame)
    (ps : List (Nat × Mapping × Endian)) (hself : pool.producer ∈ ps.map Prod.fst) :
    broadcast pool n r f ps = none := by
  have hany : ps.any (·.1 == pool.producer) = true := by
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hself
    exact List.any_eq_true.mpr ⟨x, hx, by simp [heq]⟩
  simp [broadcast, guard, hany]

/-- A positive history depth equal to or exceeding capacity is rejected by `broadcast`,
preventing permanent history wedges. -/
theorem broadcast_rejects_wedged_history (pool : Pool) (n : Nat) (r : Limits) (f : Frame)
    (ps : List (Nat × Mapping × Endian)) (hpos : 0 < pool.history)
    (hwedge : pool.capacity ≤ pool.history) :
    broadcast pool n r f ps = none := by
  have hne : (pool.history == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hlt : ¬(pool.history < pool.capacity) := Nat.not_lt.mpr hwedge
  simp [broadcast, guard, hne, hlt]

-- Shared pool regression guards: producer death freezes pool; history updates before fanout and
-- rejects wedged `history == capacity`; frozen pool permits borrowing queued samples; self-peer
-- rejected and `.tx` loan transitioned to `.returning` on broadcast.
#guard
  let p0 : Pool := ⟨1, ⟨3, 0, [], 0⟩, 2, 1, 1, 1, false⟩
  let m2 : Mapping := ⟨8, 120⟩
  let m3 : Mapping := ⟨8, 128⟩
  -- Producer death freezes pool.
  let i1Ok := match broadcast p0 1 lim frame [] with
    | some p1 =>
      let dead := p1.peerDied 1
      dead.frozen && (broadcast dead 1 lim frame []).isNone
    | none => false
  -- History reserved before fanout on full bank; history == capacity rejected.
  let i2Ok := match broadcast p0 1 lim frame [(2, m2, .littleEndian), (3, m3, .littleEndian)] with
    | some p1 =>
      p1.bank.rows.length == 2 && p1.bank.lost == 1 &&
        !(p1.bank.rows.filter fun x => x.1.peer == 1 && x.2 == .history).isEmpty &&
        (broadcast { p0 with capacity := 1, history := 1 } 1 lim frame []).isNone &&
        (broadcast p1 1 lim frame []).isNone
    | none => false
  -- Frozen pool still permits subscriber borrow of already-queued credit.
  let i3Ok := match broadcast { p0 with history := 0 } 1 lim frame [(2, m2, .littleEndian)] with
    | some p1 =>
      let pf := { p1 with frozen := true }
      (transferCredit pf 2 ⟨3, 2, 0⟩ false).isSome
    | none => false
  -- Self-peer rejected; `.tx` loan retired to `.returning` on broadcast.
  let pTx : Pool := { p0 with bank := offerCredit p0.bank 1 2 1 .tx }
  let i4Ok := (broadcast p0 1 lim frame [(1, m2, .littleEndian)]).isNone &&
    match broadcast pTx 1 lim frame [] with
    | some p1 =>
      p1.bank.rows.lookup ⟨3, 1, 0⟩ == some .returning &&
        !(p1.bank.rows.any fun x => x.2 == .tx)
    | none => false
  i1Ok && i2Ok && i3Ok && i4Ok

end UPProtocol.Transport.Iceoryx2.Shared
