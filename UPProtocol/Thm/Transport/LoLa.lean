import UPProtocol.Spec.Transport.LoLa

/-!
# LoLa neutral numeric and byte round trips

## Main definitions

* `checkEnvelope`, `encode`.

## Main theorems

* `round_trip`, `emitted_parts`, `envelope_round_trip`, `intent_required`,
  `bounded_parts_metadata_policy`, `supported_zero_metadata_policy`,
  `fits_zero_metadata_rejected_when_required`, `fits_empty_source_hint_always_rejected`,
  `checkEnvelope_zero_metadata_rejected_when_required`,
  `envelope_round_trip_zero_metadata`,
  `acquire_empty_metadata_rejected_when_required`,
  `acquire_empty_metadata_accepted_when_optional`,
  `encode_zero_metadata_rejected_when_required`, `metadata_policy_agreement_regression`,
  `acquire_starts_native_unwritten`, `edit_native_written_monotone`,
  `edit_native_write_once`, `edit_list_native_write_once`.

## up-spec References

* `up-l1/bindings/lola/profile-and-sample-envelope.adoc`
  * `dsn~up-transport-lola-envelope-layout~1`
* `up-l1/bindings/lola/routing-hints-and-general-rules.adoc`
  * `def~up-transport-lola-receive-envelope~1`
  * `dsn~up-transport-lola-hint-use~1`
-/

namespace UPProtocol.Transport.LoLa

/-- The source hint always begins at sample byte 24. -/
theorem header_width (h : Fields) : (layout h).length = 24 := by rfl

/-- Recover a 16-bit value exactly from two little-endian bytes. -/
theorem half_exact (x : Nat) (bound : x < 2^16) :
    readHalf (UInt8.ofNat x) (UInt8.ofNat (x / 256)) = x := by
  simp [readHalf]
  omega

/-- Recover a 32-bit value exactly from its two little-endian halfwords. -/
theorem word_exact (x : Nat) (bound : x < 2^32) :
    readHalf (UInt8.ofNat x) (UInt8.ofNat (x / 256)) +
    65536 * readHalf (UInt8.ofNat (x / 65536)) (UInt8.ofNat (x / 65536 / 256)) = x := by
  simp [readHalf]
  omega

/-- In-range fields survive serialization and parsing without truncation. -/
theorem round_trip (h : Fields) (ok : widths h) : decode (layout h) = some h := by
  simp only [widths, decide_eq_true_eq] at ok
  obtain ⟨a,b,c,d,e⟩ := ok
  simp [layout, word, half, decode, word_exact _ a, word_exact _ b, word_exact _ c,
    half_exact _ d, half_exact _ e]

/-- Geometry guarantees a nonoverlapping metadata range and a bounded payload end. -/
theorem bounded_parts (h : Fields) (r : Limits) (base size : Nat)
    (ok : fits h r base size) :
    24 + h.sourceHint + h.sinkHint + h.metadata ≤ h.offset ∧
    h.offset + h.payload ≤ size ∧ base + h.offset + h.payload ≤ r.addressMax := by
  simp only [fits, decide_eq_true_eq] at ok
  omega

/-- Geometry enforces nonzero source hints unconditionally and nonzero metadata exactly when
`r.metadataRequired = true`. -/
theorem bounded_parts_metadata_policy (h : Fields) (r : Limits) (base size : Nat)
    (ok : fits h r base size) :
    (r.metadataRequired = true → 0 < h.metadata) ∧ 0 < h.sourceHint := by
  simp only [fits, decide_eq_true_eq] at ok
  exact ⟨ok.1, ok.2.1⟩

/-- Every complete encoding preserves the exact numeric header, regardless of padding. -/
theorem emitted_header (p : Parts) (f : Fields) (ok : widths f) :
    decode ((assemble p f).take 24) = some f := by
  simp only [assemble, List.append_assoc, List.take_left' (header_width f), round_trip f ok]

/-- The actual body ranges recover every source, sink, metadata and payload byte. -/
theorem emitted_parts (p : Parts) (base a : Nat) :
    splitSample (assemble p (header p base a)) (header p base a) = p := by
  let f := header p base a
  let pre := layout f ++ p.source ++ p.sink ++ p.metadata
  have bound : pre.length ≤ f.offset := by
    simp [pre, f, header, header_width]
    omega
  have length : (pre ++ List.replicate (f.offset - pre.length) (0 : UInt8)).length =
      f.offset := by simp; omega
  have payload : (assemble p f).drop f.offset = p.payload := List.drop_left' length
  change splitSample (assemble p f) f = p
  unfold splitSample
  rw [payload]
  have first : (assemble p f).drop 24 =
      p.source ++ (p.sink ++ (p.metadata ++
        (List.replicate (f.offset - pre.length) 0 ++ p.payload))) := by
    simp only [assemble, pre, List.append_assoc, List.drop_left' (header_width f)]
  rw [first]
  simp [f, header]

/-- Truncation fails even when hint steering and retention are disabled. -/
theorem no_short_envelope (r : Limits) (base : Nat) (bs : Bytes) (lt : bs.length < 24) :
    checkEnvelope r base bs = none := by
  have bad : decode (bs.take 24) = none := by
    generalize h : bs.take 24 = xs
    have small : xs.length < 24 := by rw [← h]; simp; omega
    unfold decode
    split
    · simp at small
    · rfl
  simp [checkEnvelope,inspect,bad]

/-- Reject changed intent on both sizing branches. -/
theorem intent_required (cfg : Setup) (a : Acquisition cfg)
    (bad : a.request.isSome ≠ a.slot.length.isSome) : encode a = none := by
  simp [encode, agrees, bad, guard]

/-- The last byte of a canonical emission is exactly the end of the logical payload. -/
theorem assembled_extent (p : Parts) (base a : Nat) :
    let f := header p base a
    (assemble p f).length = f.offset + f.payload := by
  simp only [assemble, List.length_append, List.length_replicate, header_width, header]
  omega

/-- A sized, aligned emission round-trips through the receiver when its hints parse. -/
theorem envelope_round_trip (p : Parts) (base : Nat) (r : Limits)
    (width : widths (header p base r.alignment))
    (geometry : let f := header p base r.alignment
                fits f r base (f.offset + f.payload) = true)
    (source : (hintUri p.source).isSome)
    (sink : p.sink.isEmpty || (hintUri p.sink).isSome) :
    checkEnvelope r base (assemble p (header p base r.alignment)) = some p := by
  let f := header p base r.alignment
  let bs := assemble p f
  have src : (bs.drop 24).take f.sourceHint = p.source :=
    congrArg Parts.source (emitted_parts p base r.alignment)
  have dst : (bs.drop (24 + f.sourceHint)).take f.sinkHint = p.sink := by
    rw [← List.drop_drop]
    exact congrArg Parts.sink (emitted_parts p base r.alignment)
  unfold checkEnvelope inspect
  rw [emitted_header _ _ width]
  unfold bs f at src dst
  simp only [assembled_extent, Bind.bind, Option.bind, geometry, src, dst, source, sink,
    Bool.true_and, guard, ite_true, pure]
  exact congrArg some (emitted_parts p base r.alignment)

/-- `supported` rejects a zero metadata ceiling when `metadataRequired = true` and permits it
when `metadataRequired = false` (preserving all route and alignment mapping checks). -/
theorem supported_zero_metadata_policy (h : Handle) (r : Limits) (base : Nat)
    (others : List Nat) :
    supported h { r with metadata := 0 } base others =
      (!r.metadataRequired &&
        (h.route.storage == .zeroCopy && r.alignment == h.route.alignment &&
          r.payload == h.route.maxBytes && setupMaps r base others)) := by
  cases r.metadataRequired <;>
    simp [supported, setupMaps]

/-- When `r.metadataRequired = true`, zero metadata length fails `fits`, `inspect`, and
`checkEnvelope`. -/
theorem fits_zero_metadata_rejected_when_required (h : Fields) (r : Limits) (base size : Nat)
    (req : r.metadataRequired = true) (zero : h.metadata = 0) :
    fits h r base size = false := by
  simp [fits, req, zero]

/-- An empty source hint always fails `fits`, even when `metadataRequired = false`. -/
theorem fits_empty_source_hint_always_rejected (h : Fields) (r : Limits) (base size : Nat)
    (empty : h.sourceHint = 0) :
    fits h r base size = false := by
  simp [fits, empty]

private theorem option_failure_eq_none {α : Type} : (failure : Option α) = none := rfl
private theorem option_pure_eq_some {α : Type} (x : α) : (pure x : Option α) = some x := rfl

/-- When `r.metadataRequired = true`, `checkEnvelope` rejects any assembled zero-metadata
envelope before hint parsing. -/
theorem checkEnvelope_zero_metadata_rejected_when_required (p : Parts) (base : Nat) (r : Limits)
    (req : r.metadataRequired = true) (zero : p.metadata = [])
    (width : widths (header p base r.alignment)) :
    checkEnvelope r base (assemble p (header p base r.alignment)) = none := by
  have hMeta : (header p base r.alignment).metadata = 0 := by simp [header, zero]
  have hBad : fits (header p base r.alignment) r base
      ((header p base r.alignment).offset + (header p base r.alignment).payload) = false :=
    fits_zero_metadata_rejected_when_required _ r base _ req hMeta
  unfold checkEnvelope inspect
  rw [emitted_header p (header p base r.alignment) width]
  simp only [assembled_extent, Bind.bind, Option.bind, hBad, guard, Bool.false_eq_true, ↓reduceIte,
    option_failure_eq_none, Option.map]

/-- When `r.metadataRequired = false`, a valid aligned zero-metadata envelope round-trips
through `checkEnvelope` when its hints parse (even when `r.metadata = 0`). -/
theorem envelope_round_trip_zero_metadata (p : Parts) (base : Nat) (r : Limits)
    (opt : r.metadataRequired = false) (zero : p.metadata = [])
    (width : widths (header p base r.alignment))
    (srcPos : 0 < p.source.length) (payOk : p.payload.length ≤ r.payload)
    (alignPos : 0 < r.alignment)
    (addrOk : let f := header p base r.alignment
              base + (f.offset + f.payload) ≤ r.addressMax)
    (source : (hintUri p.source).isSome)
    (sink : p.sink.isEmpty || (hintUri p.sink).isSome) :
    checkEnvelope r base (assemble p (header p base r.alignment)) = some p := by
  apply envelope_round_trip p base r width _ source sink
  dsimp only
  simp only [fits, header, zero, List.length_nil, opt, decide_eq_true_eq]
  have hAddr : base + (24 + p.source.length + p.sink.length + 0 +
      (r.alignment - (base + (24 + p.source.length + p.sink.length + 0)) % r.alignment) %
        r.alignment + p.payload.length) ≤ r.addressMax := by
    simpa [header, zero] using addrOk
  have hAlign : (base + (24 + p.source.length + p.sink.length + 0 +
      (r.alignment - (base + (24 + p.source.length + p.sink.length + 0)) % r.alignment) %
        r.alignment)) % r.alignment = 0 := by
    let start := base + (24 + p.source.length + p.sink.length + 0)
    have hsum : base + (24 + p.source.length + p.sink.length + 0 +
        (r.alignment - start % r.alignment) % r.alignment) =
        start + (r.alignment - start % r.alignment) % r.alignment := by omega
    rw [hsum]
    have hmod : start % r.alignment < r.alignment := Nat.mod_lt _ alignPos
    by_cases hz : start % r.alignment = 0
    · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero, hz]
    · have hlt : r.alignment - start % r.alignment < r.alignment := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hdiv := Nat.div_add_mod start r.alignment
      have hmul : start + (r.alignment - start % r.alignment) =
          r.alignment * (start / r.alignment + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hmul, Nat.mul_mod_right]
  refine ⟨by simp, srcPos, Nat.zero_le _, payOk, by omega, by omega, hAddr, alignPos, hAlign⟩

/-- `acquire` rejects empty raw metadata when `cfg.limits.metadataRequired = true`. -/
theorem acquire_empty_metadata_rejected_when_required (cfg : Setup) (m : Message)
    (request : Option Nat) (req : cfg.limits.metadataRequired = true) :
    acquire cfg m request [] = none := by
  simp [acquire, req, guard]

/-- `acquire` accepts empty raw metadata when `cfg.limits.metadataRequired = false`,
even when `cfg.limits.metadata = 0`, provided request bounds and encoding presence agree. -/
theorem acquire_empty_metadata_accepted_when_optional (cfg : Setup) (m : Message)
    (request : Option Nat) (opt : cfg.limits.metadataRequired = false)
    (bound : request.getD 0 ≤ cfg.handle.route.maxBytes)
    (enc : request.isSome = m.encoding.isSome) :
    (acquire cfg m request []).isSome = true := by
  simp [acquire, opt, bound, enc, guard]

/-- `encode` rejects empty metadata when `cfg.limits.metadataRequired = true`. -/
theorem encode_zero_metadata_rejected_when_required (cfg : Setup) (a : Acquisition cfg)
    (req : cfg.limits.metadataRequired = true) (empty : a.metadata = []) :
    encode a = none := by
  unfold encode
  dsimp only
  have hMeta : (header (partsOf (ZeroCopy.materialize a.slot) a.metadata) cfg.base
      cfg.limits.alignment).metadata = 0 := by
    simp [header, partsOf, empty]
  have hBadChecked : fitsChecked (header (partsOf (ZeroCopy.materialize a.slot) a.metadata)
      cfg.base cfg.limits.alignment) cfg.limits cfg.base
      ((header (partsOf (ZeroCopy.materialize a.slot) a.metadata) cfg.base
        cfg.limits.alignment).offset +
       (header (partsOf (ZeroCopy.materialize a.slot) a.metadata) cfg.base
        cfg.limits.alignment).payload) = false := by
    simp [fitsChecked, fits, req, hMeta]
  simp [hBadChecked, guard]

/-- Regression (`def~up-transport-lola-receive-envelope~1`,
`dsn~up-transport-lola-envelope-layout~1`): verifies `supported`, `fits`, `acquire`, and
`checkEnvelope` agree under both `metadataRequired = false` and `metadataRequired = true`,
while keeping nonempty source hints mandatory in both branches. -/
theorem metadata_policy_agreement_regression
    (srcBytes : Bytes) (hSrcLen : srcBytes.length = 16) (hSrcValid : (hintUri srcBytes).isSome) :
    let src : Uri := ⟨"dev1", 1, 1, 1, 0x9876⟩
    let rt : Route :=
      { number := 1, source := src, storage := .zeroCopy, wire := .serialized
        maxBytes := 8, alignment := 8, fixed := false, slots := 4, depth := 1
        paths := [⟨.send, [], none⟩] }
    let cap : Capability :=
      { storage := .zeroCopy, maxBytes := 8, alignment := 8, slots := 4, depth := 2 }
    let msg : Message :=
      { id := ⟨1, 1⟩, kind := .publish, source := src, encoding := some 0
        payload := some [7] }
    let optLim : Limits :=
      { metadata := 0, payload := 8, alignment := 8, metadataRequired := false }
    let reqLim : Limits :=
      { metadata := 0, payload := 8, alignment := 8, metadataRequired := true }
    let reqLimPos : Limits :=
      { metadata := 4, payload := 8, alignment := 8, metadataRequired := true }
    let pZero : Parts := { source := srcBytes, sink := [], metadata := [], payload := [7] }
    let pOne : Parts := { source := srcBytes, sink := [], metadata := [7], payload := [7] }
    let bsZero := assemble pZero (header pZero 8 8)
    let bsOne := assemble pOne (header pOne 8 8)
    match admitRoute rt cap with
    | none => False
    | some h =>
      -- `supported` agrees with `metadataRequired` on zero metadata ceiling (P098)
      supported h optLim 8 [16] = true ∧
      supported h reqLim 8 [16] = false ∧
      supported h reqLimPos 8 [16] = true ∧
      -- `checkEnvelope` accepts zero metadata when optional, rejects when required (P021/P022)
      checkEnvelope optLim 8 bsZero = some pZero ∧
      checkEnvelope reqLimPos 8 bsZero = none ∧
      checkEnvelope reqLimPos 8 bsOne = some pOne ∧
      -- Nonempty source hint remains mandatory even when `metadataRequired = false`
      fits ⟨0, 0, 24, 0, 0⟩ optLim 8 24 = false ∧
      -- `acquire` agrees with `metadataRequired` on empty vs 1-byte metadata (P097)
      (match hOpt : supported h optLim 8 [16] with
       | false => False
       | true =>
         let cfgOpt : Setup := ⟨h, optLim, 8, [16], hOpt⟩
         (acquire cfgOpt msg (some 1) []).isSome = true) ∧
      (match hReq : supported h reqLimPos 8 [16] with
       | false => False
       | true =>
         let cfgReq : Setup := ⟨h, reqLimPos, 8, [16], hReq⟩
         acquire cfgReq msg (some 1) [] = none ∧
         (acquire cfgReq { msg with payload := some [] } (some 0) [1]).isSome = true) := by
  intro src rt cap msg optLim reqLim reqLimPos pZero pOne bsZero bsOne
  have hSetup : setup rt cap = none := by decide
  let h : Handle := ⟨rt, cap, hSetup⟩
  have hh : admitRoute rt cap = some h := by simp [admitRoute, hSetup, h]
  rw [hh]
  have hWZero : widths (header pZero 8 8) = true := by
    simp [widths, header, pZero, hSrcLen]
  have hWOne : widths (header pOne 8 8) = true := by
    simp [widths, header, pOne, hSrcLen]
  have hEnvOpt : checkEnvelope optLim 8 bsZero = some pZero := by
    refine envelope_round_trip_zero_metadata pZero 8 optLim rfl rfl hWZero
      (by simp [pZero, hSrcLen]) (by simp [pZero, optLim]) (by simp [optLim]) ?_ hSrcValid
      (by simp [pZero])
    simp [header, pZero, optLim, hSrcLen]
  have hEnvReqBad : checkEnvelope reqLimPos 8 bsZero = none :=
    checkEnvelope_zero_metadata_rejected_when_required pZero 8 reqLimPos rfl rfl hWZero
  have hEnvReqOk : checkEnvelope reqLimPos 8 bsOne = some pOne := by
    refine envelope_round_trip pOne 8 reqLimPos hWOne ?_ hSrcValid (by simp [pOne])
    simp [fits, header, pOne, reqLimPos, hSrcLen]
  have hOptSup : supported h optLim 8 [16] = true := by
    simp [supported, setupMaps, alignmentOk, h, rt, optLim]
  have hReqBad : supported h reqLim 8 [16] = false := by
    simp [supported, setupMaps, alignmentOk, h, rt, reqLim]
  have hReqSup : supported h reqLimPos 8 [16] = true := by
    simp [supported, setupMaps, alignmentOk, h, rt, reqLimPos]
  refine ⟨hOptSup, hReqBad, hReqSup, hEnvOpt, hEnvReqBad, hEnvReqOk, rfl, ?_, ?_⟩
  · split
    · rename_i hFalse; rw [hOptSup] at hFalse; cases hFalse
    · rename_i hTrue
      exact acquire_empty_metadata_accepted_when_optional ⟨h, optLim, 8, [16], hTrue⟩ msg
        (some 1) rfl (by simp [h, rt]) rfl
  · split
    · rename_i hFalse; rw [hReqSup] at hFalse; cases hFalse
    · rename_i hTrue
      refine ⟨acquire_empty_metadata_rejected_when_required ⟨h, reqLimPos, 8, [16], hTrue⟩ msg
        (some 1) rfl, ?_⟩
      simp [acquire, guard, h, rt, reqLimPos, msg]

/-- Every fresh LoLa acquisition starts with `slot.nativeWritten = false`. -/
theorem acquire_starts_native_unwritten (cfg : Setup) (m : Message) (request : Option Nat)
    (raw : Bytes) (a : Acquisition cfg) (hAcq : acquire cfg m request raw = some a) :
    a.slot.nativeWritten = false := by
  unfold acquire at hAcq
  by_cases h1 : (request.getD 0 ≤ cfg.handle.route.maxBytes &&
      (request.isSome == m.encoding.isSome)) = true
  · by_cases h2 : ((!cfg.limits.metadataRequired || !raw.isEmpty) &&
        raw.length ≤ cfg.limits.metadata) = true
    · simp [guard, h1, h2] at hAcq
      cases hAcq
      rfl
    · simp only [Bind.bind, Option.bind, guard, h1, h2, ↓reduceIte,
        option_pure_eq_some, option_failure_eq_none] at hAcq
      cases hAcq
  · simp only [Bind.bind, Option.bind, guard, h1, option_failure_eq_none] at hAcq
    cases hAcq

/-- Once `slot.nativeWritten = true`, no `LoLa.edit` operation can clear it. -/
theorem edit_native_written_monotone {cfg : Setup} (a a' : Acquisition cfg) (op : ZeroCopy.Edit)
    (hSet : a.slot.nativeWritten = true) (hEdit : edit a op = some a') :
    a'.slot.nativeWritten = true := by
  unfold edit at hEdit
  cases hs : ZeroCopy.editSlot cfg.handle a.slot op with
  | none => simp [hs] at hEdit
  | some w =>
    simp only [hs, Bind.bind, Option.bind, pure, Option.some.injEq] at hEdit
    subst hEdit
    cases op with
    | length n =>
      unfold ZeroCopy.editSlot ZeroCopy.record at hs
      dsimp only at hs
      by_cases h1 : n.getD 0 > a.slot.extent
      · simp only [h1, ↓reduceIte, Bind.bind, Option.bind, guard,
          option_failure_eq_none] at hs
        cases hs
      · by_cases h2 : (!a.slot.sample.consumed.isEmpty) = true
        · simp only [h1, h2, ↓reduceIte, Bind.bind, Option.bind, guard,
            option_failure_eq_none] at hs
          cases hs
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind, guard,
            option_pure_eq_some] at hs
          cases hs; exact hSet
    | shortenTo n =>
      unfold ZeroCopy.editSlot ZeroCopy.shorten at hs
      dsimp only at hs
      by_cases h1 : (cfg.handle.route.fixed || decide (a.slot.extent < n) ||
          decide (a.slot.length.getD 0 > n) || !a.slot.sample.consumed.isEmpty) = true
      · simp only [h1, ↓reduceIte] at hs; cases hs
      · simp only [h1] at hs
        cases hs; exact hSet
    | write bs =>
      unfold ZeroCopy.editSlot at hs
      by_cases h1 : bs.length ≤ a.slot.extent
      · by_cases h2 : (!(cfg.handle.route.wire != .serialized) || !a.slot.nativeWritten) = true
        · simp only [h1, h2, guard, ↓reduceIte, Bind.bind, Option.bind,
            option_pure_eq_some] at hs
          split at hs
          · cases hs
          · simp only [Option.some.injEq] at hs
            cases hs
            simp [hSet]
        · simp only [h1, h2, guard, ↓reduceIte, Bind.bind, Option.bind,
            option_pure_eq_some, option_failure_eq_none] at hs
          cases hs
      · simp only [h1, guard, ↓reduceIte, Bind.bind, Option.bind,
          option_failure_eq_none] at hs
        cases hs
    | initializeTail =>
      unfold ZeroCopy.editSlot at hs
      by_cases h1 : a.slot.sample.consumed.isEmpty = true
      · simp [h1, guard] at hs
        cases hs; exact hSet
      · simp only [h1, guard, Bind.bind, Option.bind, option_failure_eq_none] at hs
        cases hs
    | fill indices =>
      unfold ZeroCopy.editSlot at hs
      cases hf : a.slot.sample.fill cfg.handle indices with
      | none => simp [hf] at hs
      | some s =>
        simp only [hf, Bind.bind, Option.bind, pure, Option.some.injEq] at hs
        cases hs; exact hSet
    | observe path =>
      unfold ZeroCopy.editSlot at hs
      cases hc : consume cfg.handle (ZeroCopy.physical a.slot) path with
      | none => simp [hc] at hs
      | some s =>
        simp only [hc, Bind.bind, Option.bind, pure, Option.some.injEq] at hs
        cases hs; exact hSet

/-- Incoming handoff preservation: on a native route, a successful `LoLa.edit`
`.write` marks `slot.nativeWritten = true` and rejects any immediate second `.write`. -/
theorem edit_native_write_once {cfg : Setup} (a a1 : Acquisition cfg) (bs1 bs2 : Bytes)
    (hNative : cfg.handle.route.wire ≠ .serialized)
    (hFirst : edit a (.write bs1) = some a1) :
    a1.slot.nativeWritten = true ∧ edit a1 (.write bs2) = none := by
  have hNe : (cfg.handle.route.wire != .serialized) = true := bne_iff_ne.mpr hNative
  have hSet : a1.slot.nativeWritten = true := by
    unfold edit at hFirst
    cases hs : ZeroCopy.editSlot cfg.handle a.slot (.write bs1) with
    | none => simp [hs] at hFirst
    | some w =>
      simp only [hs, Bind.bind, Option.bind, pure, Option.some.injEq] at hFirst
      subst hFirst
      unfold ZeroCopy.editSlot at hs
      by_cases h1 : bs1.length ≤ a.slot.extent
      · by_cases h2 : (!a.slot.nativeWritten) = true
        · simp only [h1, hNe, h2, guard, Bool.not_true, Bool.false_or, ↓reduceIte,
            Bind.bind, Option.bind, option_pure_eq_some] at hs
          split at hs
          · cases hs
          · simp only [Option.some.injEq] at hs
            cases hs
            simp
        · simp only [h1, hNe, h2, guard, Bool.not_true, Bool.false_or, ↓reduceIte,
            Bind.bind, Option.bind, option_pure_eq_some, option_failure_eq_none] at hs
          cases hs
      · simp only [h1, guard, ↓reduceIte, Bind.bind, Option.bind,
          option_failure_eq_none] at hs
        cases hs
  refine ⟨hSet, ?_⟩
  unfold edit ZeroCopy.editSlot
  by_cases hLen : bs2.length ≤ a1.slot.extent
  · simp only [hLen, hNe, hSet, guard, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Bind.bind, Option.bind, option_pure_eq_some, option_failure_eq_none]
  · simp only [hLen, guard, ↓reduceIte, Bind.bind, Option.bind, option_failure_eq_none]

/-- Incoming handoff over multi-step edit histories: after one native `.write`
succeeds on a LoLa acquisition, no sequence of intervening `LoLa.edit` operations can permit
a second `.write` on the same acquisition. -/
theorem edit_list_native_write_once {cfg : Setup} (ops : List ZeroCopy.Edit)
    (a a1 a2 : Acquisition cfg) (bs1 bs2 : Bytes)
    (hNative : cfg.handle.route.wire ≠ .serialized)
    (hFirst : edit a (.write bs1) = some a1)
    (hSteps : ops.foldlM edit a1 = some a2) :
    edit a2 (.write bs2) = none := by
  have hSet1 : a1.slot.nativeWritten = true :=
    (edit_native_write_once a a1 bs1 bs2 hNative hFirst).1
  have hMono : ∀ (xs : List ZeroCopy.Edit) (x y : Acquisition cfg),
      x.slot.nativeWritten = true → xs.foldlM edit x = some y → y.slot.nativeWritten = true := by
    intro xs
    induction xs with
    | nil =>
      intro x y hx hEq
      simp only [List.foldlM_nil, pure, Option.some.injEq] at hEq
      subst hEq; exact hx
    | cons op rest ih =>
      intro x y hx hEq
      simp only [List.foldlM_cons, Bind.bind, Option.bind] at hEq
      cases hStep : edit x op with
      | none => simp [hStep] at hEq
      | some mid =>
        simp only [hStep] at hEq
        exact ih mid y (edit_native_written_monotone x mid op hx hStep) hEq
  have hSet2 : a2.slot.nativeWritten = true := hMono ops a1 a2 hSet1 hSteps
  have hNe : (cfg.handle.route.wire != .serialized) = true := bne_iff_ne.mpr hNative
  unfold edit ZeroCopy.editSlot
  by_cases hLen : bs2.length ≤ a2.slot.extent
  · simp only [hLen, hNe, hSet2, guard, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Bind.bind, Option.bind, option_pure_eq_some, option_failure_eq_none]
  · simp only [hLen, guard, ↓reduceIte, Bind.bind, Option.bind, option_failure_eq_none]


/-! ## Checked LoLa geometry and concrete source hints -/

/-- The checked fit refuses the null mapping base. -/
theorem fitsChecked_null_base (h : Fields) (r : Limits) (size : Nat) :
    fitsChecked h r 0 size = false := by simp [fitsChecked]

/-- The checked fit refuses an alignment that is not a power of two. -/
theorem fitsChecked_alignment (h : Fields) (r : Limits) (base size : Nat)
    (bad : alignmentOk r.alignment = false) : fitsChecked h r base size = false := by
  simp [fitsChecked, bad]

/-- A checked fit has a non-null base, a power-of-two alignment, an end within the inclusive
address ceiling, and a representable payload start address (`base + h.offset ≤ r.addressMax`). -/
theorem fitsChecked_ceiling (h : Fields) (r : Limits) (base size : Nat)
    (ok : fitsChecked h r base size = true) :
    0 < base ∧ alignmentOk r.alignment = true ∧ base + size ≤ r.addressMax + 1 := by
  simp only [fitsChecked, fits, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2.2.2.2.2.2.2.1⟩

/-- A checked fit always has a representable payload start address, even for zero-byte payloads. -/
theorem fitsChecked_offset_le_addressMax (h : Fields) (r : Limits) (base size : Nat)
    (ok : fitsChecked h r base size = true) :
    base + h.offset ≤ r.addressMax := by
  simp only [fitsChecked, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

/-- Checked inspection refuses the null mapping base. -/
theorem inspectChecked_null_base (r : Limits) (bs : Bytes) : inspectChecked r 0 bs = none := by
  simp [inspectChecked, guard, failure]

/-- Checked inspection refuses an alignment that is not a power of two. -/
theorem inspectChecked_alignment (r : Limits) (base : Nat) (bs : Bytes)
    (bad : alignmentOk r.alignment = false) : inspectChecked r base bs = none := by
  simp [inspectChecked, bad, guard, failure]

/-- Everything checked inspection admits passed the held `inspect` (under the inclusive ceiling)
and carries a concrete source hint. -/
theorem inspectChecked_sound (r : Limits) (base : Nat) (bs : Bytes) (h : Fields)
    (ok : inspectChecked r base bs = some h) :
    0 < base ∧ alignmentOk r.alignment = true ∧
      inspect { r with addressMax := r.addressMax + 1 } base bs = some h ∧
      (hintUri ((bs.drop 24).take h.sourceHint)).any Uri.concrete = true := by
  unfold inspectChecked at ok
  by_cases hb : (decide (0 < base) && alignmentOk r.alignment) = true
  · simp only [hb, guard, ite_true] at ok
    cases hi : inspect { r with addressMax := r.addressMax + 1 } base bs with
    | none => simp [hi] at ok
    | some g =>
      simp only [hi] at ok
      by_cases hoff : base + g.offset ≤ r.addressMax
      · simp [hoff] at ok
        by_cases hs : ((hintUri ((bs.drop 24).take g.sourceHint)).any Uri.concrete) = true
        · simp [hs] at ok
          subst ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          exact ⟨hb.1, hb.2, rfl, hs⟩
        · simp [hs, failure] at ok
      · simp [hoff, failure] at ok
  · simp [hb, guard, failure] at ok

namespace HammerFixA1

private def nonPow2 : Limits := { metadata := 64, payload := 64, alignment := 3 }
private def align1 : Limits := { metadata := 64, payload := 64, alignment := 1 }
private def fields : Fields :=
  { metadata := 1, payload := 1, offset := 30, sourceHint := 5, sinkHint := 0 }

/-- Regression on the fixture: the checked fit refuses the null base and the
alignment `3`, and admits the mapping whose last byte is the top address. -/
theorem h2_06b_checked_fit_regression :
    fitsChecked fields nonPow2 0 31 = false ∧ fitsChecked fields nonPow2 64 31 = false ∧
    fitsChecked fields align1 (2^64 - 31) 31 = true ∧
    fits fields align1 (2^64 - 31) 31 = false := by
  decide

end HammerFixA1

/-! ## Checked sender round trip (`checkEnvelopeChecked`) -/

/-- The checked round trip splits exactly the envelope `inspectChecked` admits. -/
theorem checkEnvelopeChecked_some (r : Limits) (base : Nat) (bs : Bytes) (p : Parts)
    (h : checkEnvelopeChecked r base bs = some p) :
    ∃ f, inspectChecked r base bs = some f ∧ splitSample bs f = p := by
  simpa [checkEnvelopeChecked] using h

/-- The checked round trip refuses exactly what `inspectChecked` refuses. -/
theorem checkEnvelopeChecked_none_iff (r : Limits) (base : Nat) (bs : Bytes) :
    checkEnvelopeChecked r base bs = none ↔ inspectChecked r base bs = none := by
  simp [checkEnvelopeChecked]

/-- The null base never round-trips. -/
theorem checkEnvelopeChecked_null_base (r : Limits) (bs : Bytes) :
    checkEnvelopeChecked r 0 bs = none := by
  simp [checkEnvelopeChecked, inspectChecked, guard, failure]

/-- A non-power-of-two alignment never round-trips. -/
theorem checkEnvelopeChecked_bad_alignment (r : Limits) (base : Nat) (bs : Bytes)
    (h : alignmentOk r.alignment = false) : checkEnvelopeChecked r base bs = none := by
  simp [checkEnvelopeChecked, inspectChecked, h, guard, failure]

/-- No local or remote null mapping can be prepared, even when all residues agree. -/
theorem setupMaps_nonnull (r : Limits) (base : Nat) (others : List Nat)
    (ok : setupMaps r base others = true) : 0 < base ∧ ∀ b ∈ others, 0 < b := by
  simp only [setupMaps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨ok.1.1, fun b hb => (ok.2 b hb).1⟩

/-- A successful emission has checked local geometry and fits every other mapping
including the case where the last payload byte equals the address ceiling. -/
theorem encode_checked_geometry {cfg : Setup} (a : Acquisition cfg) (bs : Bytes)
    (ok : encode a = some bs) :
    let f := header (partsOf (ZeroCopy.materialize a.slot) a.metadata) cfg.base cfg.limits.alignment
    fitsChecked f cfg.limits cfg.base bs.length = true ∧
      ∀ b ∈ cfg.others, b + bs.length ≤ cfg.limits.addressMax + 1 := by
  simp only [encode, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, _, _, _, geom, _, others, rfl⟩ := ok
  unfold guard at geom others
  split at geom <;> try contradiction
  rename_i geomOk
  split at others <;> try contradiction
  rename_i othersOk
  simp only [Bool.and_eq_true] at geomOk
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at othersOk
  simp only [assembled_extent]
  exact ⟨geomOk.2, fun b mem => by simpa only [Nat.add_assoc] using (othersOk b mem).1⟩

/-- The setup refuses a zero address at either end, despite congruent offsets. -/
theorem setupMaps_zero_regression :
    let r : Limits := { metadata := 12, payload := 64, alignment := 8 }
    setupMaps r 0 [8] = false ∧ setupMaps r 8 [0] = false ∧
      setupMaps r 8 [64] = true := by decide

-- End-to-end sender and receiver at the inclusive ceiling, with a second mapping.
-- Decreasing the ceiling by one byte makes the same emission impossible.
#guard
    let src : Uri := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩
    let rt : Route := { number := 23, source := src, storage := .zeroCopy, encoding := 9 }
    let h : Handle := ⟨rt, { storage := .zeroCopy }, by decide⟩
    let m : Message :=
      { id := ⟨0x03E87000,0x8000000000000001⟩, source := src,
        kind := .publish, encoding := some 9, payload := some [2,4,6] }
    let p := partsOf m [3,4]
    let f := header p 64 8
    let top := 64 + f.offset + f.payload - 1
    let run : Nat → Nat → Nat → Option Bytes := fun base other ceiling => do
      let r : Limits := { metadata := 12, payload := 64, alignment := 8, addressMax := ceiling }
      if ok : supported h r base [other] then
        let cfg : Setup := ⟨h,r,base,[other],ok⟩
        let a ← acquire cfg m (some 3) [3,4]
        let b ← edit a (.write m.bytes)
        let c ← edit b .initializeTail
        let e ← edit c (.length (some 3))
        encode e
      else none
    let r : Limits := { metadata := 12, payload := 64, alignment := 8, addressMax := top }
    run 64 8 top == some (assemble p f) && run 8 64 top == some (assemble p f) &&
      run 64 8 (top - 1) == none && run 8 64 (top - 1) == none &&
      checkEnvelopeChecked r 64 (assemble p f) == some p

-- Zero-payload start address `base + offset = addressMax + 1` is refused consistently across
-- `fitsChecked`, `inspectChecked`, and `encode` (matching `Profile.LoLa.strideOK`).
#guard
  let r : Limits := { metadata := 1, payload := 1, alignment := 1, addressMax := 255 }
  let h : Fields := ⟨1, 0, 39, 14, 0⟩
  let src : Uri := ⟨"a", 1, 1, 1, 0x8001⟩
  let p := partsOf { id := ⟨1, 1⟩, source := src, kind := .publish } [1]
  let f := header p 217 1
  !fitsChecked h r 217 39 && (inspectChecked r 217 (assemble p f)).isNone

end UPProtocol.Transport.LoLa
