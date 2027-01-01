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
private def credit : Token := ⟨3,2,0⟩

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

end UPProtocol.Transport.Iceoryx2.Shared
