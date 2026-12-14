import UPProtocol.Spec.Transport.Iceoryx2

/-!
# iceoryx2 neutral header and layout bounds

## Main definitions

* `Layout`, `header`, `checkLayout`, `check`, `extract`, `write`.

## Main theorems

* `word_size`, `header_size`, `checked_end`, `version_first`,
  `neutral_long_gap_accepted`, `metadata_required_rejects_zero`.

## up-spec References

* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-header-version~1`
-/

namespace UPProtocol.Transport.Iceoryx2

/-- Each native-order field is eight bytes on either processor. -/
theorem word_size (order : Endian) (n : UInt64) : (word order n).length = 8 := by
  cases order <;> simp [word,little]

/-- User header size is 40 bytes independent of data or processor endianness. -/
theorem header_size (order : Endian) (h : Layout) : (header order h).length = 40 := by
  simp [header,word_size]

/-- No mapped slice may run past storage, even if alignment and metadata look valid. -/
theorem checked_end (r : Limits) (base size : Nat) (h : Layout)
    (ok : checkLayout r base size h = none) :
    h.offset.toNat + h.payload.toNat ≤ size ∧
    base + (h.offset.toNat + h.payload.toNat) ≤ r.addressMax := by
  have limit : bounded r base size h := by
    unfold checkLayout at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp_all
  simp only [bounded, decide_eq_true_eq] at limit
  omega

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

end UPProtocol.Transport.Iceoryx2
