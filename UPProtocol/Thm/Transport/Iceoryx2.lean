import UPProtocol.Spec.Transport.Iceoryx2

/-!
# iceoryx2 neutral header and layout bounds

## Main definitions

* `Layout`, `Limits.coherent`, `header`, `checkLayout`, `check`, `extract`, `write`,
  `Limits.withAddressMax`, `Limits.validated`, `checkedLayout`, `checkedCheck`, `checkedWrite`,
  `AccessClass`, `SourceCopyOutcome`, `SourceAccessRefusal`, `directBorrow`, `copyOutPayload`,
  `ReleaseOutcome`, `DrainState`, `strictRange`, `strictMapped`, `ShmSample`, `ProjectedSample`,
  `checkSample`, `projectSample`.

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
* `directBorrow_sourceAccess_refused`, `directBorrow_held_allowed`,
  `SourceCopyOutcome.torn_refused_integrity`,
  `SourceCopyOutcome.copied_failing_integrity_refused`,
  `SourceCopyOutcome.admitProtected_ok_implies_copied`,
  `copyOutPayload_torn_refused`, `copyOutPayload_undersized_refused`,
  `iceoryx2ReleaseOutcome_honest`, `releaseOutcome_claims_disjoint`,
  `DrainState.exhausted_never_admitted`, `DrainState.issueMark_monotonic`,
  `DrainState.issueMark_saturated_exhausted`, `DrainState.retireAll_rejects_all_issued`,
  `DrainState.retireAll_rejects_u64Max`, `DrainState.retireAll_monotone`,
  `DrainState.poll_refused_preserves_state`, `DrainState.poll_empty_preserves_budget`,
  `DrainState.poll_dequeued_charges_budget`, `DrainState.remainingFor_decrementWindow`,
  `projectSample_sound`, `projectSample_sourceAccess_refuses_borrow`,
  `projectSample_rejects_null_base`, `projectSample_rejects_one_past_header_overflow`,
  `projectSample_rejects_one_past_region_overflow`,
  `projectSample_rejects_uninitialized_payload`.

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

/-! ### `SourceAccess` copy-out, release outcomes, finite drain, and strict sample projection -/

/-- Direct payload slice borrow is always refused on a `SourceAccess` route with
`FAILED_PRECONDITION`. -/
theorem directBorrow_sourceAccess_refused (payload : Option Bytes) :
    directBorrow .sourceAccess payload = .error .directBorrowRefused ∧
      SourceAccessRefusal.directBorrowRefused.status = .failedPrecondition :=
  ⟨rfl, rfl⟩

/-- Direct payload slice borrow succeeds on a `Held` route. -/
theorem directBorrow_held_allowed (payload : Option Bytes) :
    directBorrow .held payload = .ok payload := rfl

/-- A torn `SourceAccess` copy-out is never accepted for protected delivery (zero delivery)
and always resolves with `SourceAccessRefusal.invalidE2eIntegrity` (`DATA_LOSS`). -/
theorem SourceCopyOutcome.torn_refused_integrity (integrityOk : Bytes → Bool) :
    SourceCopyOutcome.torn.admitProtected integrityOk = .error .invalidE2eIntegrity ∧
      (∀ bs, SourceCopyOutcome.torn.admitProtected integrityOk ≠ .ok bs) ∧
      SourceAccessRefusal.invalidE2eIntegrity.status = .dataLoss :=
  ⟨rfl, fun _ h => by simp [SourceCopyOutcome.admitProtected] at h, rfl⟩

/-- An intact copy-out whose snapshot fails E2E integrity also resolves with
`SourceAccessRefusal.invalidE2eIntegrity`. -/
theorem SourceCopyOutcome.copied_failing_integrity_refused (bs : Bytes)
    (integrityOk : Bytes → Bool) (hFail : integrityOk bs = false) :
    (SourceCopyOutcome.copied bs).admitProtected integrityOk = .error .invalidE2eIntegrity := by
  simp [SourceCopyOutcome.admitProtected, hFail]

/-- Protected delivery admission succeeds only for an intact `.copied` snapshot that passed
`integrityOk`. -/
theorem SourceCopyOutcome.admitProtected_ok_implies_copied (copy : SourceCopyOutcome)
    (integrityOk : Bytes → Bool) (bs : Bytes)
    (ok : copy.admitProtected integrityOk = .ok bs) :
    copy = .copied bs ∧ integrityOk bs = true := by
  cases copy with
  | torn => simp [SourceCopyOutcome.admitProtected] at ok
  | copied snapped =>
    simp only [SourceCopyOutcome.admitProtected] at ok
    split at ok
    · cases ok
      exact ⟨rfl, by assumption⟩
    · cases ok

/-- Copy-out of a present payload into a sufficiently large buffer refuses a `.torn` snapshot
with `invalidE2eIntegrity`. -/
theorem copyOutPayload_torn_refused (bs : Bytes) (dstCap : Nat) (hCap : bs.length ≤ dstCap) :
    copyOutPayload (some bs) dstCap .torn = .error .invalidE2eIntegrity := by
  have hNotLt : ¬(dstCap < bs.length) := Nat.not_lt.mpr hCap
  simp [copyOutPayload, hNotLt, SourceCopyOutcome.admitProtected]

/-- Copy-out refuses an undersized destination buffer with `destinationTooSmall`
(`RESOURCE_EXHAUSTED`). -/
theorem copyOutPayload_undersized_refused (bs : Bytes) (dstCap : Nat)
    (outcome : SourceCopyOutcome) (hSmall : dstCap < bs.length) :
    copyOutPayload (some bs) dstCap outcome = .error .destinationTooSmall := by
  simp [copyOutPayload, hSmall]

/-- Copy-out of an absent payload succeeds with `none` without inspecting the copy outcome. -/
theorem copyOutPayload_absent_ok (dstCap : Nat) (outcome : SourceCopyOutcome) :
    copyOutPayload none dstCap outcome = .ok none := rfl

/-- Stock `iceoryx2` subscriber release reports `.sharedRelinquished` and claims neither
exclusive scrub nor confirmed physical pool return. -/
theorem iceoryx2ReleaseOutcome_honest :
    iceoryx2ReleaseOutcome = .sharedRelinquished ∧
      iceoryx2ReleaseOutcome.claimsExclusiveScrub = false ∧
      iceoryx2ReleaseOutcome.claimsPhysicalReturn = false :=
  ⟨rfl, rfl, rfl⟩

/-- No `ReleaseOutcome` simultaneously claims exclusive scrub and physical pool return. -/
theorem releaseOutcome_claims_disjoint (o : ReleaseOutcome) :
    ¬(o.claimsExclusiveScrub = true ∧ o.claimsPhysicalReturn = true) := by
  cases o <;> decide

/-- The exhausted sentinel `DrainMark(0)` is never admitted under any `DrainState`. -/
theorem DrainState.exhausted_never_admitted (s : DrainState) :
    s.admitsMark .exhausted = false := by
  simp [DrainState.admitsMark, DrainMark.exhausted]

/-- Below `drainEpochMax`, `issueMark` advances strictly by one and produces a valid mark in
`1..drainEpochMax`. -/
theorem DrainState.issueMark_monotonic (s : DrainState) (hLt : s.issued < drainEpochMax) :
    let (m, s') := s.issueMark
    m.value = s.issued + 1 ∧ s'.issued = s.issued + 1 ∧
      0 < m.value ∧ m.value ≤ drainEpochMax := by
  simp only [DrainState.issueMark, hLt, ↓reduceIte]
  exact ⟨trivial, trivial, Nat.succ_pos _, hLt⟩

/-- Once drain-mark issuance saturates at `drainEpochMax` (`u64::MAX`), `issueMark` fails
closed with `DrainMark.exhausted` (`0`), leaves state unchanged, and the returned sentinel is
never admitted. -/
theorem DrainState.issueMark_saturated_exhausted (s : DrainState)
    (hSat : drainEpochMax ≤ s.issued) :
    let (m, s') := s.issueMark
    m = .exhausted ∧ s' = s ∧ s'.admitsMark m = false := by
  have hNotLt : ¬(s.issued < drainEpochMax) := Nat.not_lt.mpr hSat
  simp [DrainState.issueMark, hNotLt, DrainState.admitsMark, DrainMark.exhausted]

/-- Inclusive retirement cutoff: after `retireAll`, every mark with `mark.value ≤ s.issued` is
permanently rejected. -/
theorem DrainState.retireAll_rejects_all_issued (s : DrainState) (m : DrainMark)
    (hLe : m.value ≤ s.issued) :
    s.retireAll.admitsMark m = false := by
  rw [DrainState.admitsMark, DrainState.retireAll]
  simp only [decide_eq_false_iff_not]
  omega

/-- At epoch saturation (`issued = u64::MAX`), `retireAll` permanently retires
`DrainMark(u64::MAX)` through the inclusive cutoff, causing every poll with it to refuse
without dequeuing. -/
theorem DrainState.retireAll_rejects_u64Max (s : DrainState) (input : DrainPollInput)
    (hMax : s.issued = drainEpochMax) :
    s.retireAll.admitsMark ⟨drainEpochMax⟩ = false ∧
      s.retireAll.poll ⟨drainEpochMax⟩ input = (.refused, s.retireAll) := by
  have hRej : s.retireAll.admitsMark ⟨drainEpochMax⟩ = false :=
    DrainState.retireAll_rejects_all_issued s ⟨drainEpochMax⟩ (by simp [hMax])
  refine ⟨hRej, ?_⟩
  simp [DrainState.poll, DrainState.resolveWindow, hRej]

/-- `retireAll` advances `retiredThrough` monotonically through `s.issued` and clears windows. -/
theorem DrainState.retireAll_monotone (s : DrainState) :
    s.retiredThrough ≤ s.retireAll.retiredThrough ∧
      s.issued ≤ s.retireAll.retiredThrough ∧
      s.retireAll.windows = [] :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, rfl⟩

/-- Any unadmitted mark causes `poll` to fail closed with `.refused` without altering state. -/
theorem DrainState.poll_refused_preserves_state (s : DrainState) (m : DrainMark)
    (input : DrainPollInput) (hRej : s.admitsMark m = false) :
    s.poll m input = (.refused, s) := by
  simp [DrainState.poll, DrainState.resolveWindow, hRej]

/-- An empty poll on an active window with positive remaining budget returns `.empty` and does
not decrement the budget. -/
theorem DrainState.poll_empty_preserves_budget (s : DrainState) (m : DrainMark) (rem : Nat)
    (hAdm : s.admitsMark m = true) (hWin : s.windows.find? (·.mark == m) = some ⟨m, rem⟩)
    (hPos : 0 < rem) :
    s.poll m .empty = (.empty, s) := by
  simp [DrainState.poll, DrainState.resolveWindow, hAdm, hWin, hPos]

private theorem find?_decrement_windows (ws : List DrainWindow) (m : DrainMark) (rem : Nat)
    (hWin : ws.find? (·.mark == m) = some ⟨m, rem⟩) :
    (ws.map fun w => if w.mark == m then { w with remaining := w.remaining - 1 } else w).find?
      (·.mark == m) = some ⟨m, rem - 1⟩ := by
  induction ws with
  | nil => simp at hWin
  | cons w rest ih =>
    simp only [List.find?_cons] at hWin
    by_cases hEq : (w.mark == m) = true
    · simp only [hEq, Option.some.injEq] at hWin
      subst hWin
      simp [List.map_cons]
    · have hFalse : (w.mark == m) = false := Bool.eq_false_iff.mpr hEq
      simp only [hFalse] at hWin
      simp only [List.map_cons, List.find?_cons, hFalse, Bool.false_eq_true, ↓reduceIte]
      exact ih hWin

/-- Decrementing an active window reduces its remaining budget by exactly one. -/
theorem DrainState.remainingFor_decrementWindow (s : DrainState) (m : DrainMark) (rem : Nat)
    (hWin : s.windows.find? (·.mark == m) = some ⟨m, rem⟩) :
    (s.decrementWindow m).remainingFor m = some (rem - 1) := by
  simp only [DrainState.remainingFor, DrainState.decrementWindow]
  rw [find?_decrement_windows s.windows m rem hWin]
  rfl

/-- Both valid and malformed dequeued frames charge one unit of budget from the active window. -/
theorem DrainState.poll_dequeued_charges_budget (s : DrainState) (m : DrainMark) (rem : Nat)
    (input : DrainPollInput)
    (hAdm : s.admitsMark m = true) (hWin : s.windows.find? (·.mark == m) = some ⟨m, rem⟩)
    (hPos : 0 < rem) (hDeq : input = .dequeuedValid ∨ input = .dequeuedMalformed) :
    let (out, s') := s.poll m input
    (out = .delivered ∨ out = .malformedDiscarded) ∧
      s'.remainingFor m = some (rem - 1) := by
  rcases hDeq with rfl | rfl
  · simp only [DrainState.poll, DrainState.resolveWindow, hAdm, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hWin, hPos]
    exact ⟨Or.inl trivial, DrainState.remainingFor_decrementWindow s m rem hWin⟩
  · simp only [DrainState.poll, DrainState.resolveWindow, hAdm, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hWin, hPos]
    exact ⟨Or.inr trivial, DrainState.remainingFor_decrementWindow s m rem hWin⟩

/-- Helper lemma extracting layout checks from `checkLayout r base size h = none`. -/
private theorem checkLayout_ok_facts (r : Limits) (base size : Nat) (h : Layout)
    (ok : checkLayout r base size h = none) :
    alignmentOk h.alignment.toNat = true ∧
    r.alignment ≤ h.alignment.toNat ∧
    h.metadata.toNat ≤ h.offset.toNat ∧
    h.offset.toNat + h.payload.toNat ≤ size ∧
    base ≠ 0 ∧
    base + h.offset.toNat ≠ 0 ∧
    (base + h.offset.toNat) % h.alignment.toNat = 0 := by
  unfold checkLayout at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i hNotAlign
  split at ok <;> try contradiction
  rename_i hNotOverlap
  split at ok <;> try contradiction
  rename_i hNotBnd
  split at ok <;> try contradiction
  rename_i hNotAddr
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hNotAlign
  have hAlOk : alignmentOk h.alignment.toNat = true := by
    cases ha : alignmentOk h.alignment.toNat
    · exfalso; exact hNotAlign.1 ha
    · rfl
  have hAlGe : r.alignment ≤ h.alignment.toNat := Nat.le_of_not_lt hNotAlign.2
  have hMetaLe : h.metadata.toNat ≤ h.offset.toNat := by
    have hlt : ¬(h.offset < h.metadata) := hNotOverlap
    rw [UInt64.lt_iff_toNat_lt] at hlt
    omega
  have hBnd : bounded r base size h = true := by
    cases hb : bounded r base size h
    · exfalso; exact hNotBnd (by simp [hb])
    · rfl
  simp only [bounded, decide_eq_true_eq] at hBnd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hNotAddr
  have hMod : (base + h.offset.toNat) % h.alignment.toNat = 0 :=
    Decidable.of_not_not hNotAddr.2
  exact ⟨hAlOk, hAlGe, hMetaLe, hBnd.2.2.2.2.2.2.2.2.2.2.2.1, hNotAddr.1.1, hNotAddr.1.2, hMod⟩

/-- Soundness of `projectSample`: every accepted `iceoryx2` SHM sample has non-zero aligned
header and payload bases, strict non-overflowing one-past-MAX header, region, and payload
ranges (`base + size ≤ addressMax`), disjoint header and region intervals, a valid
initialized prefix (`payloadBytes.length ≤ initialized ≤ capacity`), exact metadata bounds,
and `exclusive = access.directBorrowAllowed`. -/
theorem projectSample_sound (r : Limits) (s : ShmSample) (proj : ProjectedSample)
    (ok : projectSample r s = .ok proj) :
    0 < s.frame.headerBase ∧ s.frame.headerBase % 8 = 0 ∧
      s.frame.headerBase + 40 ≤ r.addressMax ∧
    0 < s.frame.base ∧ s.frame.base + s.frame.region.length ≤ r.addressMax ∧
    (s.frame.headerBase + 40 ≤ s.frame.base ∨
      s.frame.base + s.frame.region.length ≤ s.frame.headerBase) ∧
    0 < proj.payloadBase ∧ proj.payloadBase % proj.alignment = 0 ∧
      alignmentOk proj.alignment = true ∧
    proj.payloadBytes.length ≤ proj.initialized ∧ proj.initialized ≤ proj.capacity ∧
    proj.payloadBase + proj.capacity ≤ r.addressMax ∧
      proj.payloadBase + proj.payloadBytes.length ≤ r.addressMax ∧
    proj.metadataLen ≤ proj.payloadOffset ∧
      proj.payloadOffset + proj.capacity ≤ proj.enclosing ∧
      proj.metadataBytes.length = proj.metadataLen ∧
    proj.exclusive = proj.access.directBorrowAllowed ∧
      proj.generation = s.generation ∧ proj.access = s.access := by
  unfold projectSample at ok
  cases hCk : checkSample r s with
  | some why => simp [hCk] at ok
  | none =>
    simp only [hCk, Except.ok.injEq] at ok
    subst ok
    unfold checkSample at hCk
    cases hFrame : checkedCheck r s.frame with
    | some why => simp [hFrame] at hCk
    | none =>
      simp only [hFrame] at hCk
      cases hMap : strictMapped r s.frame.headerBase s.frame.base s.frame.region.length with
      | false => simp [hMap] at hCk
      | true =>
        simp only [hMap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCk
        simp only [strictMapped, decide_eq_true_eq] at hMap
        split at hCk
        · cases hCk
        · rename_i hAlNotNe
          have hAlEq : s.alignment = (layout r.order s.frame.headerBytes).alignment.toNat := by
            simpa [bne_iff_ne] using hAlNotNe
          simp at hCk
          have hExt := hCk.1
          have hRawCheck : check r s.frame = none := by
            unfold checkedCheck at hFrame
            split at hFrame
            · cases hFrame
            · exact hFrame
          have hLayoutOk :
              checkLayout r s.frame.base s.frame.region.length
                (layout r.order s.frame.headerBytes) = none := by
            unfold check at hRawCheck
            dsimp only at hRawCheck
            split at hRawCheck <;> try contradiction
            split at hRawCheck <;> try contradiction
            split at hRawCheck <;> try contradiction
            exact hRawCheck
          have hL := checkLayout_ok_facts r s.frame.base s.frame.region.length
            (layout r.order s.frame.headerBytes) hLayoutOk
          have hPayLen :
              (if s.present then
                  (s.frame.region.drop (layout r.order s.frame.headerBytes).offset.toNat).take
                    (layout r.order s.frame.headerBytes).payload.toNat
                else []).length ≤ (layout r.order s.frame.headerBytes).payload.toNat := by
            cases s.present
            · simp
            · simp only [↓reduceIte, List.length_take, List.length_drop]
              omega
          have hMetaLen :
              (s.frame.region.take
                (layout r.order s.frame.headerBytes).metadata.toNat).length =
              (layout r.order s.frame.headerBytes).metadata.toNat := by
            simp only [List.length_take]
            omega
          dsimp only
          refine ⟨hMap.1, hMap.2.1, hMap.2.2.1, hMap.2.2.2.1, hMap.2.2.2.2.1, hMap.2.2.2.2.2.2,
            by omega, ?_, ?_, by omega, hExt.2.1, hExt.2.2.2, by omega,
            hL.2.2.1, hExt.2.2.1, hMetaLen, rfl, rfl, rfl⟩
          · rw [hAlEq]; exact hL.2.2.2.2.2.2
          · rw [hAlEq]; exact hL.1

/-- On a `SourceAccess` SHM sample, `projectSample` sets `exclusive = false` and direct slice
borrow is refused with `directBorrowRefused`. -/
theorem projectSample_sourceAccess_refuses_borrow (r : Limits) (s : ShmSample)
    (proj : ProjectedSample) (ok : projectSample r s = .ok proj)
    (hSA : s.access = .sourceAccess) :
    proj.exclusive = false ∧ proj.borrowSlice = .error .directBorrowRefused := by
  have hS := projectSample_sound r s proj ok
  have hAcc : proj.access = .sourceAccess := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hSA
  have hExcl : proj.exclusive = false := by
    rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAcc]
    rfl
  exact ⟨hExcl, by simp [ProjectedSample.borrowSlice, hAcc, directBorrow,
    AccessClass.directBorrowAllowed]⟩

/-- A null region base is always refused by `projectSample`. -/
theorem projectSample_rejects_null_base (r : Limits) (s : ShmSample) (h0 : s.frame.base = 0) :
    ∃ why, projectSample r s = .error why := by
  cases h : projectSample r s with
  | error why => exact ⟨why, rfl⟩
  | ok proj =>
    have hPos := (projectSample_sound r s proj h).2.2.2.1
    omega

/-- A header whose one-past address wraps past `addressMax` (`headerBase + 40 > addressMax`,
such as a 40-byte header at `u64::MAX - 39`) is refused by `projectSample`. -/
theorem projectSample_rejects_one_past_header_overflow (r : Limits) (s : ShmSample)
    (hOver : r.addressMax < s.frame.headerBase + 40) :
    ∃ why, projectSample r s = .error why := by
  cases h : projectSample r s with
  | error why => exact ⟨why, rfl⟩
  | ok proj =>
    have hLe := (projectSample_sound r s proj h).2.2.1
    omega

/-- A region whose one-past address wraps past `addressMax` (`base + size > addressMax`) is
refused by `projectSample`. -/
theorem projectSample_rejects_one_past_region_overflow (r : Limits) (s : ShmSample)
    (hOver : r.addressMax < s.frame.base + s.frame.region.length) :
    ∃ why, projectSample r s = .error why := by
  cases h : projectSample r s with
  | error why => exact ⟨why, rfl⟩
  | ok proj =>
    have hLe := (projectSample_sound r s proj h).2.2.2.2.1
    omega

/-- A sample whose initialized prefix is shorter than the header's declared payload length is
refused by `projectSample`. -/
theorem projectSample_rejects_uninitialized_payload (r : Limits) (s : ShmSample)
    (hShort : s.initialized < (layout r.order s.frame.headerBytes).payload.toNat) :
    ∃ why, projectSample r s = .error why := by
  have hCk : checkSample r s ≠ none := by
    unfold checkSample
    cases hFrame : checkedCheck r s.frame with
    | some why => simp
    | none =>
      simp only
      split
      · simp
      · split
        · simp
        · simp
          intro hLe _ _ _
          omega
  cases h : checkSample r s with
  | none => exact absurd h hCk
  | some why => exact ⟨why, by simp [projectSample, h]⟩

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
