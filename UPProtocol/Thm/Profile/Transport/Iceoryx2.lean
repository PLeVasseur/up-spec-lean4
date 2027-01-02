import UPProtocol.Spec.Profile.Transport.Iceoryx2
import UPProtocol.Thm.Profile.Transport.Routes
import UPProtocol.Thm.Transport.Iceoryx2

/-!
# Profile iceoryx2 transmit ownership, layout binding, self-admission and wipe-before-return proofs

Proves:
* Preflight vs executed submission separation (`uninitialized_cannot_publish`) and
  unconditional writer consumption, untouched post-submit frame bytes, and no post-submit
  wipe across every executed `publishTransmit` outcome — `.ok`, `.unavailable` (`linkDown`),
  and `.unknown` (`ackLost`) (`published_consumes_writer`,
  `publish_linkDown_returns_slot_without_wipe`, `publish_ackLost_withholds_until_drained`).
* Unknown-route precedence (`grantTransmit_unknown_route_not_found`,
  `grantTransmit_gate_matches_grant`, `closed_oversize_not_found`).
* Direction, sender-minimum, fixed metadata format, and bound codec round-trip checking
  (`grantTransmit_rejects_non_sender`, `writeTransmit_rejects_wrong_format`,
  `writeTransmit_rejects_short_payload_under_floor`,
  `writeTransmit_rejects_bad_codec_roundtrip`, `published_frame_self_admits` with NO
  independent decoder-agreement hypothesis).
* Token byte-span content verification and codec-indexed encoding witness closure
  (`writeTransmit_rejects_bad_token_span`, `e03_forged_token_rejected_witness_accepted`,
  `e03_r03_direction_floor_and_codec_regressions`).
* Physical `selfAdmission` limits-to-handle pairing (`receive_rejects_mismatched_alignment`,
  `receive_requires_matching_limits`, `p04_mismatched_alignment_refused`).
* Grant-fixed layout geometry and unsent wipe-before-return with physical observation
  separation (`grant_fixes_layout_in_write`, `unsent_return_wipes_region`,
  `tokens_indistinguishable_after_return`).
* receive-only slot requests stop at the direction preflight whatever their
  size (`receive_only_direction_precedence`, `receive_only_grant_size_independent`).
* a locally closed pool fails `linked`, a `.frameInvalid` preflight that never
  submits, so the slot leaves only through the wiping `returnUnsent`
  (`publish_closed_never_submits`, `publish_closed_frame_invalid`,
  `publish_closed_uninitialized`).

## Main theorems

* `grantTransmit_unknown_route_not_found`, `grantTransmit_gate_matches_grant`,
  `closed_oversize_not_found`.
* `uninitialized_cannot_publish`, `published_consumes_writer`,
  `publish_linkDown_returns_slot_without_wipe`, `publish_ackLost_withholds_until_drained`,
  `grantTransmit_rejects_non_sender`, `writeTransmit_rejects_wrong_format`,
  `writeTransmit_rejects_short_payload_under_floor`,
  `writeTransmit_rejects_bad_codec_roundtrip`, `published_frame_self_admits`,
  `writeTransmit_rejects_bad_token_span`, `e03_forged_token_rejected_witness_accepted`,
  `e03_r03_direction_floor_and_codec_regressions`, `receive_rejects_mismatched_alignment`,
  `receive_requires_matching_limits`, `p04_mismatched_alignment_refused`,
  `grant_fixes_layout_in_write`, `unsent_return_wipes_region`,
  `tokens_indistinguishable_after_return`.
* `shortenTransmit_requires_granted_sender`, `shortenTransmit_admits_extent`,
  `reachableGrant_unwritten` and `writeTransmit_ends_grant`.
* `published_exclusive`, `published_no_early_regrant`, `grant_skips_interest`,
  `channel_fits_both`, `mapped_disjoint`, `physical_disjoint`, `published_disjoint`,
  `custody_controls` and `disjoint_controls`.
* `grant_excludes_occupied`, `cross_cell_disjoint`, `write_reserves`, `shorten_reserves`,
  `publish_reserves`, `step_reserves`, `original_token_erased`, `tenure_controls` and
  `provenance_controls`.
* Profile claim premise (`profileClaim_requires_64bit`, `no_32bit_profile_claim`,
  `no_label_only_profile_claim`, `limits_pass_not_profile_claim`).
* Strict one-past-MAX bounds, `sampleToNativeFrame` soundness and `physical` refinement, and
  protected `SourceAccess` canonical-admission refinement
  (`mapped_rejects_one_past_header_overflow`, `mapped_rejects_one_past_region_overflow`,
  `sampleToNativeFrame_ok_of_projectSample`, `sampleToNativeFrame_sound`,
  `sampleToNativeFrame_implies_physical`, `sampleToNativeFrame_rejects_zero_metadata`,
  `sampleToNativeFrame_rejects_enclosing_overflow`, `sampleToNativeFrame_storageOK`,
  `sampleToNativeFrame_payloadContained`, `sampleToNativeFrame_sourceAccess_refuses_direct`,
  `sampleToNativeFrame_rejects_one_past_overflow`, `admitSourceAccessProtected_plain_refused`,
  `receiveSourceAccessSample_plain_refused`, `admitSourceAccessProtected_torn_never_delivered`,
  `receiveSourceAccessSample_torn_never_delivered`,
  `sourceAccess_torn_protected_precopy_refused_integrity`,
  `receiveSourceAccessSample_torn_protected_precopy_refused_integrity`,
  `admitSourceAccessProtected_delivered_refines_assess`,
  `receiveSourceAccessSample_delivered_refines_assess`,
  `admitSourceAccessProtected_nonValue_headerOnly`,
  `sourceAccess_corrupt_snapshot_refused_integrity`).
-/

namespace UPProtocol.Profile.Transport.Iceoryx2

open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Iceoryx2

/-! ### E03 proof-carrying fixtures

`e03PrefixedWitness`, `e03SendHandle` and `e03CheckedChannel` carry closed proofs that reduce
Spec definitions (`tokenBytesValid`, `setup`, `normalizePayload`, `failedSpecMinimum`,
`effectiveRouteForSpec`, `routeMinimum`, `profileLimits`). They live in this proof module so
the Spec module holds only data and executable definitions, and an edit of any of those Spec
definitions is refuted here rather than breaking Spec elaboration. -/

/-- Checked E03 `MetadataEncodingWitness` for `e03PrefixedDecoder` on `e03Route`
(token `"abc"` located at byte span `(1, 3)` inside `[0, 97, 98, 99]`). -/
def e03PrefixedWitness : MetadataEncodingWitness e03Route e03PrefixedDecoder :=
  { decoded := e03Decoded
    metaBytes := [0, 0x61, 0x62, 0x63]
    tokenSpan := some (1, 3)
    decodesTo := rfl
    formatOk := rfl
    tokenOk := by decide }

/-- Checked send-only E03 `ProfileHandle` with `core.route = e03Route` definitionally,
supplied for downstream examples and regression tests. -/
def e03SendHandle : ProfileHandle :=
  { direction := .sendOnly
    declared := e03Route
    core := ⟨e03Route, e03Cap, by decide⟩
    routeEq := rfl
    admitted := by decide }

/-- Checked E03 `BoundChannel` pairing `e03SendHandle`, `e03Limits`, and
`e03PrefixedDecoder`. -/
def e03CheckedChannel : BoundChannel :=
  { profile := e03SendHandle
    limits := e03Limits
    decode := e03PrefixedDecoder
    limitsMatched := rfl }

/-- A transmit state that has not reached `.initialized` fails preflight cleanly without
invoking `ZeroCopy.submit`. -/
theorem uninitialized_cannot_publish {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (hne : st.phase ≠ .initialized) :
    publishTransmit st ev = .error .notInitialized := by
  have hbf : (st.phase == .initialized) = false := beq_false_of_ne hne
  simp [publishTransmit, hbf]

/-- On a known route, a non-sender profile handle (`!ph.direction.hasSender`, e.g.
`.receive`) is rejected at `grantTransmit` with `.failedPrecondition` before acquiring any
pool slot. An unknown or torn-down route answers `.notFound` first
(`grantTransmit_unknown_route_not_found`). -/
theorem grantTransmit_rejects_non_sender (ph : ProfileHandle) (decode : MetadataDecoder)
    (p : MappedPool) (r : Limits) (headerBase base metaLen requested : Nat)
    (attrs : Message) (live : ZeroCopy.routeKnown ph.core p.toPool = true)
    (hNoSend : ph.direction.hasSender = false) :
    grantTransmit ph decode p r headerBase base metaLen requested attrs =
      .error .failedPrecondition := by
  simp [grantTransmit, live, hNoSend]

/-- An unknown or torn-down route (closed pool, foreign binding or non-Zero-Copy storage)
fails with `.notFound` before every other check: whatever the direction, limits, placement,
metadata length or `requested` size
(`req~utransport-zerocopy-unknown-route-grant-not-found~1`,
`req~utransport-zerocopy-loan-too-large~2`, `req~sdk-lending-unknown-route-loan~1`). -/
theorem grantTransmit_unknown_route_not_found (ph : ProfileHandle) (decode : MetadataDecoder)
    (p : MappedPool) (r : Limits) (headerBase base metaLen requested : Nat)
    (attrs : Message) (unknown : ZeroCopy.routeKnown ph.core p.toPool = false) :
    grantTransmit ph decode p r headerBase base metaLen requested attrs = .error .notFound := by
  simp [grantTransmit, unknown]

/-- The profile gate is exactly the neutral pool lookup: on an unknown route neutral `grant`
returns the same `.notFound` (`req~utransport-zerocopy-not-found-unknown-only~1`). -/
theorem grantTransmit_gate_matches_grant (h : Handle) (p : ZeroCopy.Pool) (requested : Nat)
    (attrs : Message) (unknown : ZeroCopy.routeKnown h p = false) :
    ZeroCopy.grant h p requested attrs = .error .notFound := by
  simp only [ZeroCopy.routeKnown, Bool.and_eq_false_iff, Bool.not_eq_false',
    beq_eq_false_iff_ne, ne_eq] at unknown
  unfold ZeroCopy.grant
  have gate : (p.port.closed || h.route.storage != .zeroCopy ||
      p.bound != (h.route, h.capability)) = true := by
    rcases unknown with (closed | storage) | bound
    · simp [closed]
    · simp [storage]
    · simp [bound]
  simp only [gate, ↓reduceIte]
  rfl

/-- Every successful grant was made on a known route. -/
private theorem grantTransmit_live {ph : ProfileHandle} {decode : MetadataDecoder}
    {p : MappedPool} {r : Limits} {hb base m n : Nat} {attrs : Message}
    {st : TransmitState ph decode} (ok : grantTransmit ph decode p r hb base m n attrs = .ok st) :
    ZeroCopy.routeKnown ph.core p.toPool = true := by
  cases known : ZeroCopy.routeKnown ph.core p.toPool
  · rw [grantTransmit_unknown_route_not_found ph decode p r hb base m n attrs known] at ok
    cases ok
  · rfl

private theorem ucode_beq_false_of_ne {a b : UCode} (hne : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | exact absurd rfl hne | rfl

private theorem lookup_ne_writer_of_cell (h : Handle) (p : ZeroCopy.Pool) (k : Key)
    (c : ZeroCopy.Cell) (hc : p.cells[k.index]? = some c)
    (hNoW : ∀ w, c.owner ≠ .writer w) :
    ∀ w, Transport.ZeroCopy.lookup h p k ≠ some (.writer w) := by
  intro w hLook
  unfold Transport.ZeroCopy.lookup at hLook
  simp only [Bind.bind, Option.bind, guard, pure] at hLook
  cases hCond : (p.bound == (h.route, h.capability) && k.route == h.route.number) with
  | false => simp [hCond] at hLook
  | true =>
    simp only [hCond, ↓reduceIte, hc] at hLook
    cases hGen : (c.generation == k.generation) with
    | false => simp [hGen] at hLook
    | true =>
      simp only [hGen, ↓reduceIte, Option.some.injEq] at hLook
      exact hNoW w hLook

private theorem lookup_cell_lt (h : Handle) (p : ZeroCopy.Pool) (k : Key) (c : ZeroCopy.Custody)
    (hLook : Transport.ZeroCopy.lookup h p k = some c) : k.index < p.cells.length := by
  unfold Transport.ZeroCopy.lookup at hLook
  simp only [Bind.bind, Option.bind, guard, pure] at hLook
  cases hCond : (p.bound == (h.route, h.capability) && k.route == h.route.number) with
  | false => simp [hCond] at hLook
  | true =>
    simp only [hCond, ↓reduceIte] at hLook
    cases hc : p.cells[k.index]? with
    | none => simp [hc] at hLook
    | some _ => exact (List.getElem?_eq_some_iff.mp hc).1

private theorem giveBack_getD_not_writer (h : Handle) (p : ZeroCopy.Pool) (k : Key) :
    ∀ w, Transport.ZeroCopy.lookup h ((ZeroCopy.giveBack h p k).getD p) k ≠
      some (.writer w) := by
  cases hLook : Transport.ZeroCopy.lookup h p k with
  | none =>
    simp [ZeroCopy.giveBack, hLook]
  | some c =>
    cases c with
    | free => simp [ZeroCopy.giveBack, hLook]
    | shared m => simp [ZeroCopy.giveBack, hLook]
    | writer w0 =>
      have hlt := lookup_cell_lt h p k (.writer w0) hLook
      have hGive : ZeroCopy.giveBack h p k =
          some { p with cells := p.cells.set k.index ⟨k.generation, .free⟩
                        returns := p.returns + 1 } := by
        simp [ZeroCopy.giveBack, hLook]
      rw [hGive]
      exact lookup_ne_writer_of_cell h _ k ⟨k.generation, .free⟩
        (by simp [List.getElem?_set_self hlt]) (fun _ h => by cases h)

private theorem submit_any_not_writer (h : Handle) (p p' : ZeroCopy.Pool) (k : Key)
    (route : Nat) (ev : Signal) (code : UCode)
    (hBound : p.bound = (h.route, h.capability))
    (hs : ZeroCopy.submit h p k route ev = (code, p')) :
    ∀ w, Transport.ZeroCopy.lookup h p' k ≠ some (.writer w) := by
  unfold ZeroCopy.submit at hs
  cases hCl : p.port.closed with
  | true =>
    simp only [hCl, ↓reduceIte, Prod.mk.injEq] at hs
    rw [← hs.2]
    exact giveBack_getD_not_writer h p k
  | false =>
    simp only [hCl, Bool.false_eq_true, ↓reduceIte, hBound, bne_self_eq_false] at hs
    cases hLook : Transport.ZeroCopy.lookup h p k with
    | none =>
      simp only [hLook, Prod.mk.injEq] at hs
      rw [← hs.2]
      intro w hEq; simp [hLook] at hEq
    | some c =>
      cases c with
      | free =>
        simp only [hLook, Prod.mk.injEq] at hs
        rw [← hs.2]
        intro w hEq; simp [hLook] at hEq
      | shared m =>
        simp only [hLook, Prod.mk.injEq] at hs
        rw [← hs.2]
        intro w hEq; simp [hLook] at hEq
      | writer w0 =>
        have hlt := lookup_cell_lt h p k (.writer w0) hLook
        simp only [hLook] at hs
        split at hs
        · simp only [Prod.mk.injEq] at hs
          rw [← hs.2]
          exact giveBack_getD_not_writer h p k
        · split at hs
          · simp only [Prod.mk.injEq] at hs
            rw [← hs.2]
            exact giveBack_getD_not_writer h p k
          · simp only [Prod.mk.injEq] at hs
            rw [← hs.2]
            let cell : ZeroCopy.Cell := ⟨k.generation, .shared (ZeroCopy.materialize w0)⟩
            let recCell : ZeroCopy.Cell :=
              ZeroCopy.reclaim (publish h.route p.port k ev).port (cell, k.index)
            have hAt : (ZeroCopy.reconcile { p with cells := p.cells.set k.index cell }
                (publish h.route p.port k ev).port).cells[k.index]? = some recCell := by
              simp only [ZeroCopy.reconcile, List.getElem?_map, List.getElem?_zipIdx]
              simp [List.getElem?_set_self hlt, recCell]
            have hNoW : ∀ w, recCell.owner ≠ .writer w := by
              intro w
              dsimp only [recCell, ZeroCopy.reclaim, cell]
              split <;> simp
            exact lookup_ne_writer_of_cell h _ k recCell hAt hNoW

/-- Every executed `publishTransmit` (whether `.ok`, `.unavailable` on `linkDown`,
`.unknown` on `ackLost`, or any other `UCode`) atomically consumes the pool writer slot,
preserves the full `L`-byte region untouched (`req~ssr-binding-iceoryx2-sent-untouched~1`),
blocks any subsequent `Transport.ZeroCopy.edit`, `ZeroCopy.giveBack`, `returnUnsent` (never wiping
after submission), and second `publishTransmit`, and accurately reports ticket exposure. -/
theorem published_consumes_writer {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (ok : publishTransmit st ev = .ok out) :
    (out.code = .ok → out.state.phase = .published) ∧
    (out.code ≠ .ok → out.state.phase = .submitFailed out.code out.exposed) ∧
    out.frame.region = st.region ∧ out.frame.region.length = st.regionLen ∧
    out.state.region = st.region ∧
    out.exposed = out.state.pool.port.tickets.any (·.key == out.state.grantKey) ∧
    (∀ op, Transport.ZeroCopy.edit ph.core out.state.pool.toPool out.state.grantKey op = none) ∧
    ZeroCopy.giveBack ph.core out.state.pool.toPool out.state.grantKey = none ∧
    returnUnsent out.state = none ∧
    (∀ ev', publishTransmit out.state ev' = .error .notInitialized) := by
  unfold publishTransmit at ok
  cases h1 : (st.phase == .initialized && st.elementInitialized && st.complementInitialized) with
  | false => simp [h1] at ok
  | true =>
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    cases hDir : ph.direction.hasSender with
    | false => simp [hDir] at ok
    | true =>
      simp only [hDir, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
      cases h3 : (st.grantKey.route == ph.core.route.number &&
          st.pool.bound == (ph.core.route, ph.core.capability)) with
      | false => simp [h3] at ok
      | true =>
        simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
        cases hm : st.metadata with
        | none => simp [hm] at ok
        | some dec =>
          cases hf : st.frame with
          | none => simp [hm, hf] at ok
          | some fr =>
            simp only [hm, hf] at ok
            cases h4 : (fr.region == st.region && fr.region.length == st.regionLen) with
            | false => simp [h4] at ok
            | true =>
              simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
              cases h5 : (decode (st.region.take st.metaLen) != some dec) with
              | true => simp [h5] at ok
              | false =>
                simp only [h5, Bool.false_eq_true, ↓reduceIte] at ok
                split at ok
                · cases ok
                · cases hs : ZeroCopy.submit ph.core st.pool.toPool st.grantKey
                      ph.core.route.number ev with
                  | mk code p' =>
                    simp only [hs, Except.ok.injEq] at ok
                    subst ok
                    simp only [Bool.and_eq_true, beq_iff_eq] at h3 h4
                    have hNoW := submit_any_not_writer ph.core st.pool.toPool p' st.grantKey
                      ph.core.route.number ev code h3.2 hs
                    refine ⟨?_, ?_, h4.1, h4.2, rfl, rfl, ?_, ?_, ?_, ?_⟩
                    · intro hOk
                      dsimp only at hOk
                      subst hOk
                      simp [show (UCode.ok == UCode.ok) = true from rfl]
                    · intro hNe
                      have hbf := ucode_beq_false_of_ne hNe
                      simp [hbf]
                    · intro op
                      change Transport.ZeroCopy.edit ph.core p' st.grantKey op = none
                      unfold Transport.ZeroCopy.edit
                      simp only [Bind.bind, Option.bind, guard, pure]
                      split
                      · cases hl : Transport.ZeroCopy.lookup ph.core p' st.grantKey with
                        | none => rfl
                        | some c =>
                          cases c with
                          | free => rfl
                          | shared _ => rfl
                          | writer w => exact absurd hl (hNoW w)
                      · rfl
                    · change ZeroCopy.giveBack ph.core p' st.grantKey = none
                      unfold ZeroCopy.giveBack
                      cases hl : Transport.ZeroCopy.lookup ph.core p' st.grantKey with
                      | none => simp
                      | some c =>
                        cases c with
                        | free => simp
                        | shared _ => simp
                        | writer w => exact absurd hl (hNoW w)
                    · by_cases hOk : code = .ok
                      · subst hOk; simp [show (UCode.ok == UCode.ok) = true from rfl, returnUnsent, wipeUnsent]
                      · have hbf := ucode_beq_false_of_ne hOk
                        simp [hbf, returnUnsent, wipeUnsent]
                    · intro ev'
                      by_cases hOk : code = .ok
                      · subst hOk; simp [show (UCode.ok == UCode.ok) = true from rfl, publishTransmit]
                      · have hbf := ucode_beq_false_of_ne hOk
                        simp [hbf, publishTransmit]

/-- `writeTransmit` rejects any metadata record whose `format` disagrees with
`ph.core.route.metadataFormat` (closes P02 / `req~ssr-wire-metadata-format~1`). -/
theorem writeTransmit_rejects_wrong_format {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (dec : Metadata.Decoded) (metaBytes payloadBytes : Bytes)
    (tok : Option (Nat × Nat)) (hBadFmt : dec.format ≠ ph.core.route.metadataFormat) :
    writeTransmit st dec metaBytes payloadBytes tok = none := by
  have hbf : (dec.format == ph.core.route.metadataFormat) = false := beq_false_of_ne hBadFmt
  have hBadChk :
      (Metadata.checkDecodedFor .sendOnly ph.core.route dec payloadBytes.length
        ph.senderMin).isOk = false := by
    simp [Metadata.checkDecodedFor, Metadata.formatMatches, hbf, Except.isOk, Except.toBool]
  unfold writeTransmit
  by_cases h1 : (!ph.direction.hasSender) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (st.phase != .granted) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (!(st.grantKey.route == ph.core.route.number &&
          st.pool.bound == (ph.core.route, ph.core.capability))) = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : metaBytes.length = st.metaLen
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : (dec.attributes != st.grantAttrs) = true
          · simp only [h5, ↓reduceIte]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (!tokenBytesValid dec metaBytes tok) = true
            · simp only [h6, ↓reduceIte]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : decode metaBytes = some dec
              · simp only [h7, ↓reduceDIte, hBadChk, Bool.not_false, ↓reduceIte]
              · simp only [h7, ↓reduceDIte]
        · simp only [h4, ↓reduceDIte]

/-- `writeTransmit` rejects any present payload shorter than the bound handle's `sendFloor`
(`req~ssr-wire-smallest-encoding~2`). -/
theorem writeTransmit_rejects_short_payload_under_floor {ph : ProfileHandle}
    {decode : MetadataDecoder} (st : TransmitState ph decode) (dec : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tok : Option (Nat × Nat))
    (hPres : dec.present = some true) (hShort : payloadBytes.length < ph.sendFloor) :
    writeTransmit st dec metaBytes payloadBytes tok = none := by
  have hNotLe : ¬ (ph.sendFloor ≤ payloadBytes.length) := Nat.not_le.mpr hShort
  have hAccFalse :
      ph.acceptsSend { dec.attributes with
        payload := if dec.present == some true then some payloadBytes else none } = false := by
    simp [ProfileHandle.acceptsSend, Message.bytes, hPres, hNotLe]
  unfold writeTransmit
  by_cases h1 : (!ph.direction.hasSender) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (st.phase != .granted) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (!(st.grantKey.route == ph.core.route.number &&
          st.pool.bound == (ph.core.route, ph.core.capability))) = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : metaBytes.length = st.metaLen
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : (dec.attributes != st.grantAttrs) = true
          · simp only [h5, ↓reduceIte]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (!tokenBytesValid dec metaBytes tok) = true
            · simp only [h6, ↓reduceIte]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : decode metaBytes = some dec
              · simp only [h7, ↓reduceDIte]
                by_cases h8 : (!(Metadata.checkDecodedFor .sendOnly ph.core.route dec
                    payloadBytes.length ph.senderMin).isOk) = true
                · simp only [h8, ↓reduceIte]
                · simp only [h8, Bool.false_eq_true, ↓reduceIte, hAccFalse, Bool.not_false]
              · simp only [h7, ↓reduceDIte]
        · simp only [h4, ↓reduceDIte]

/-- `writeTransmit` rejects any metadata bytes that do not decode back to `dec` under the
state's bound `decode` (`req~ssr-wire-metadata-element-writes-format~1`). -/
theorem writeTransmit_rejects_bad_codec_roundtrip {ph : ProfileHandle}
    {decode : MetadataDecoder} (st : TransmitState ph decode) (dec : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tok : Option (Nat × Nat))
    (hBadDec : decode metaBytes ≠ some dec) :
    writeTransmit st dec metaBytes payloadBytes tok = none := by
  unfold writeTransmit
  by_cases h1 : (!ph.direction.hasSender) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (st.phase != .granted) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (!(st.grantKey.route == ph.core.route.number &&
          st.pool.bound == (ph.core.route, ph.core.capability))) = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : metaBytes.length = st.metaLen
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : (dec.attributes != st.grantAttrs) = true
          · simp only [h5, ↓reduceIte]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (!tokenBytesValid dec metaBytes tok) = true
            · simp only [h6, ↓reduceIte]
            · simp only [h6, Bool.false_eq_true, ↓reduceIte, hBadDec, ↓reduceDIte]
        · simp only [h4, ↓reduceDIte]

/-- `writeTransmit` rejects any present request token whose `tokenSpan` is missing, has the
wrong length, or does not match `tok.toUTF8.toList` in `metaBytes` (closes E03). -/
theorem writeTransmit_rejects_bad_token_span {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (dec : Metadata.Decoded) (metaBytes payloadBytes : Bytes)
    (tok : Option (Nat × Nat)) (hBadTok : tokenBytesValid dec metaBytes tok = false) :
    writeTransmit st dec metaBytes payloadBytes tok = none := by
  unfold writeTransmit
  by_cases h1 : (!ph.direction.hasSender) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (st.phase != .granted) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (!(st.grantKey.route == ph.core.route.number &&
          st.pool.bound == (ph.core.route, ph.core.capability))) = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : metaBytes.length = st.metaLen
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : (dec.attributes != st.grantAttrs) = true
          · simp only [h5, ↓reduceIte]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte, hBadTok, Bool.not_false]
        · simp only [h4, ↓reduceDIte]

/-- Physical `selfAdmission` refuses any call whose physical `r.alignment` disagrees with
`h.route.alignment` (closes P04). -/
theorem receive_rejects_mismatched_alignment (r : Limits) (h : Handle)
    (decode : MetadataDecoder) (f : Frame) (hMis : r.alignment ≠ h.route.alignment) :
    selfAdmission r h decode f = .error (.binding .alignment) := by
  have hne : (r.alignment != h.route.alignment) = true := bne_iff_ne.mpr hMis
  simp [selfAdmission, checkLimitsForHandle, hne]

/-- Any successful `selfAdmission` proves that `r` matched `h`'s alignment, payload bound, and
positive metadata limit. -/
theorem receive_requires_matching_limits (r : Limits) (h : Handle)
    (decode : MetadataDecoder) (f : Frame) (m : Message)
    (ok : selfAdmission r h decode f = .ok m) :
    r.alignment = h.route.alignment ∧ r.payload = h.route.maxBytes ∧ 0 < r.metadata := by
  unfold selfAdmission at ok
  cases hc : checkLimitsForHandle r h with
  | some why => simp [hc] at ok
  | none =>
    unfold checkLimitsForHandle at hc
    by_cases h1 : (r.alignment != h.route.alignment || !alignmentOk r.alignment ||
        decide (r.alignment ≥ 2^64)) = true
    · simp [h1] at hc
    · simp only [h1] at hc
      by_cases h2 : (r.payload != h.route.maxBytes || r.metadata == 0) = true
      · simp [h2] at hc
      · have hAlign : r.alignment = h.route.alignment := by
          cases ha : (r.alignment == h.route.alignment) with
          | true => exact eq_of_beq ha
          | false =>
            have hb : (r.alignment != h.route.alignment) = true := by simp [bne, ha]
            simp [hb] at h1
        have hPay : r.payload = h.route.maxBytes := by
          cases hp : (r.payload == h.route.maxBytes) with
          | true => exact eq_of_beq hp
          | false =>
            have hb : (r.payload != h.route.maxBytes) = true := by simp [bne, hp]
            simp [hb] at h2
        have hMetaPos : 0 < r.metadata := by
          cases hm : r.metadata with
          | zero => simp [hm] at h2
          | succ _ => exact Nat.succ_pos _
        exact ⟨hAlign, hPay, hMetaPos⟩

/-- Executed submission, even on a public state, is linked to the actual live writer.
Preflight errors do not execute the neutral consuming operation. -/
theorem published_link {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (ok : publishTransmit st ev = .ok out) :
    ∃ d, st.metadata = some d ∧ st.frame = some out.frame ∧
      decode (st.region.take st.metaLen) = some d ∧ linked st d out.frame := by
  dsimp only [publishTransmit] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i d f hm hf
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i agrees
  split at ok <;> try contradiction
  rename_i link
  cases ok
  exact ⟨d, hm, hf, by simpa using agrees, Decidable.of_not_not link⟩

/-! ### A closed pool is a preflight refusal, never an unwiped return -/

/-- `req~ssr-binding-iceoryx2-frame-wipe~1`: once the pool is closed locally, publication
never executes `ZeroCopy.submit`, whose closed-pool path would hand the slot back unwiped. -/
theorem publish_closed_never_submits {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (closed : st.pool.toPool.port.closed = true) :
    publishTransmit st ev ≠ .ok out := by
  intro ok
  obtain ⟨_, _, _, _, live, _⟩ := published_link st ev out ok
  rw [closed] at live
  cases live

/-- The closed-pool refusal is exactly the preflight `.frameInvalid` once the initialization,
direction and route checks pass: no frame links to a closed route. The state is untouched, so
the writer keeps its authority for the wiping `returnUnsent`. -/
theorem publish_closed_frame_invalid {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal)
    (init : (st.phase == .initialized && st.elementInitialized &&
      st.complementInitialized) = true)
    (sender : ph.direction.hasSender = true)
    (route : (st.grantKey.route == ph.core.route.number &&
      st.pool.bound == (ph.core.route, ph.core.capability)) = true)
    (closed : st.pool.toPool.port.closed = true) :
    publishTransmit st ev = .error .frameInvalid := by
  have nl : ∀ d f, ¬ linked st d f := by
    intro d f h
    have live := h.1
    rw [closed] at live
    cases live
  unfold publishTransmit
  simp only [init, sender, route, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · rfl
    · split
      · rfl
      · rename_i d f _ _ _ _
        simp [nl d f]
  · rfl

/-- Precedence control: an uninitialized state on a closed pool still reports
`.notInitialized` first. -/
theorem publish_closed_uninitialized {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal)
    (init : (st.phase == .initialized && st.elementInitialized &&
      st.complementInitialized) = false) :
    publishTransmit st ev = .error .notInitialized := by
  simp [publishTransmit, init]

/-- Every submitted frame self-admits under the exact physical limits and decoder used
for publication. This covers public state edits and shortening as well as direct writes.
The recovered message is the one materialized by the live pool writer. -/
theorem published_frame_self_admits {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (ok : publishTransmit st ev = .ok out) :
    ∃ w, Transport.ZeroCopy.lookup ph.core st.pool.toPool st.grantKey = some (.writer w) ∧
      selfAdmission st.limits ph.core decode out.frame = .ok (ZeroCopy.materialize w) ∧
      ph.acceptsSend (ZeroCopy.materialize w) = true := by
  obtain ⟨d, _, _, agrees, _, limits, _, phys, off, _, _, sent, accepted, writer⟩ :=
    published_link st ev out ok
  have region := (published_consumes_writer st ev out ok).2.2.1
  have recv := receive_metadata_of_write _ _ _ _ .receive rfl sent
  unfold writerAgreement at writer
  split at writer <;> try contradiction
  rename_i w found
  have same := (Bool.and_eq_true_iff.mp writer).2
  refine ⟨w, found, ?_⟩
  rw [eq_of_beq same]
  refine ⟨?_, accepted⟩
  cases h : physical st.limits out.frame with
  | error _ => simp [h, Except.toOption] at phys
  | ok transfer =>
    simp only [h, Except.toOption, Option.some.injEq] at phys
    subst transfer
    simp only [selfAdmission, limits, h, library, Metadata.admission, Metadata.admissionFor,
      agrees, recv, Metadata.view, Except.mapError, off, region, frameMessage]

/-- A channel cannot submit a state through mismatched maxima, byte order or mapping.
The same channel physically accepts each submission, independently of receive permission. -/
theorem channel_self_admits (ch : BoundChannel) (st : TransmitState ch.profile ch.decode)
    (ev : Signal) (out : SubmitOutcome ch.profile ch.decode)
    (ok : ch.publishTransmit st ev = .ok out) :
    st.limits = profileLimits ch.limits ∧
    ∃ w, Transport.ZeroCopy.lookup ch.handle st.pool.toPool st.grantKey = some (.writer w) ∧
      selfAdmission ch.limits ch.handle ch.decode out.frame = .ok (ZeroCopy.materialize w) ∧
      ch.profile.acceptsSend (ZeroCopy.materialize w) = true := by
  unfold BoundChannel.publishTransmit at ok
  split at ok <;> try contradiction
  rename_i same
  obtain ⟨w, found, accepts, send⟩ := published_frame_self_admits st ev out ok
  rw [same] at accepts
  exact ⟨same, w, found, accepts, send⟩

private theorem checked_tenure {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (w : ZeroCopy.Slot) (ok : grantMatches st w) :
    authorized st := by
  simp only [grantMatches, Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1.1.1.2

private theorem all_write_facts {ph : ProfileHandle} {decode : MetadataDecoder}
    (st st' : TransmitState ph decode) (dec : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tok : Option (Nat × Nat))
    (ok : writeTransmit st dec metaBytes payloadBytes tok = some st') :
    (authorized st ∧ st'.pool.record st.grantKey = some st'.claim ∧
    st'.grantKey = st.grantKey ∧
    st'.claim.tokenSpan = tok ∧ st'.claim.limits = st.claim.limits ∧
    st'.claim.headerBase = st.claim.headerBase ∧ st'.claim.base = st.claim.base ∧
    st'.claim.regionLen = st.claim.regionLen ∧ st'.claim.metaLen = st.claim.metaLen ∧
    st'.claim.payloadOffset = st.claim.payloadOffset) ∧
    st'.limits = st.limits ∧ st'.metadata = some dec ∧
    st'.region = metaBytes ++ List.replicate (st.payloadOffset - st.metaLen) 0 ++
      payloadBytes ++ List.replicate (st.regionLen - (st.payloadOffset + payloadBytes.length)) 0 ∧
    st'.recorded.getD 0 = payloadBytes.length ∧
    st'.metaLen = st.metaLen ∧ st'.payloadOffset = st.payloadOffset ∧
    st'.initialPayloadLen = st.initialPayloadLen ∧ st'.alignment = st.alignment ∧
    st'.requested = st.requested ∧ st'.currentPayloadLen = st.currentPayloadLen ∧
    st'.recorded = (if dec.present == some true then some payloadBytes.length else none) ∧
    st'.regionLen = st.regionLen ∧ metaBytes.length = st.metaLen ∧
    decode metaBytes = some dec ∧
    st'.region.length = st.regionLen ∧
    (∃ f, st'.frame = some f ∧ f.region = st'.region ∧ f.region.length = st.regionLen) ∧
    (dec.present = some false → payloadBytes = []) ∧
    (dec.present = some true → payloadBytes.length ≤ st.currentPayloadLen) := by
  unfold writeTransmit at ok
  by_cases h1 : (!ph.direction.hasSender) = true
  · simp only [h1, ↓reduceIte] at ok; cases ok
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ok
    by_cases h2 : (st.phase != .granted) = true
    · simp only [h2, ↓reduceIte] at ok; cases ok
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at ok
      by_cases h3 : (!(st.grantKey.route == ph.core.route.number &&
          st.pool.bound == (ph.core.route, ph.core.capability))) = true
      · simp only [h3, ↓reduceIte] at ok; cases ok
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at ok
        by_cases hML : metaBytes.length = st.metaLen
        · simp only [hML, ↓reduceDIte] at ok
          by_cases h4 : (dec.attributes != st.grantAttrs) = true
          · simp only [h4, ↓reduceIte] at ok; cases ok
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at ok
            by_cases h5 : (!tokenBytesValid dec metaBytes tok) = true
            · simp only [h5, ↓reduceIte] at ok; cases ok
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at ok
              by_cases hDec : decode metaBytes = some dec
              · simp only [hDec, ↓reduceDIte] at ok
                by_cases h6 : (!(Metadata.checkDecodedFor .sendOnly ph.core.route dec
                    payloadBytes.length ph.senderMin).isOk) = true
                · simp only [h6, ↓reduceIte] at ok; cases ok
                · simp only [h6, Bool.false_eq_true, ↓reduceIte] at ok
                  by_cases h7 : (!ph.acceptsSend
                      { dec.attributes with
                        payload := if dec.present == some true then some payloadBytes
                                   else none }) = true
                  · simp only [h7, ↓reduceIte] at ok; cases ok
                  · simp only [h7, Bool.false_eq_true, ↓reduceIte] at ok
                    cases hPresOk : payloadPresentOk ph.core.route st.requested
                        st.currentPayloadLen dec.present payloadBytes with
                    | false => simp only [hPresOk, Bool.not_false, ↓reduceIte] at ok; cases ok
                    | true =>
                      simp only [hPresOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
                      split at ok; · cases ok
                      rename_i checked
                      have auth : authorized st := by
                        simp only [Bool.not_eq_true', Bool.not_eq_false,
                          Option.any_eq_true] at checked
                        obtain ⟨owner, _, check⟩ := checked
                        cases owner <;> try contradiction
                        exact checked_tenure _ _ check
                      by_cases hFullLenNotNe : ((metaBytes ++
                          List.replicate (st.payloadOffset - st.metaLen) 0 ++
                          payloadBytes ++
                          List.replicate (st.regionLen -
                            (st.payloadOffset + payloadBytes.length)) 0).length !=
                          st.regionLen) = true
                      · simp only [hFullLenNotNe, ↓reduceIte] at ok; cases ok
                      · simp only [hFullLenNotNe, Bool.false_eq_true, ↓reduceIte] at ok
                        by_cases hChk : (Iceoryx2.check st.limits
                            { headerBase := st.headerBase
                              headerBytes := Iceoryx2.header st.limits.order
                                ⟨UInt64.ofNat st.metaLen, UInt64.ofNat st.payloadOffset,
                                 UInt64.ofNat payloadBytes.length, UInt64.ofNat st.alignment⟩
                              base := st.base
                              region := metaBytes ++
                                List.replicate (st.payloadOffset - st.metaLen) 0 ++
                                payloadBytes ++
                                List.replicate (st.regionLen -
                                  (st.payloadOffset + payloadBytes.length)) 0 }).isSome = true
                        · simp only [hChk, ↓reduceIte] at ok; cases ok
                        · simp only [hChk, Bool.false_eq_true, ↓reduceIte] at ok
                          split at ok; · cases ok
                          simp only [Option.some.injEq] at ok
                          subst ok
                          refine ⟨⟨auth, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
                          · unfold MappedPool.record
                            change List.find? (fun a : Tenure => a.key == st.grantKey)
                              (_ :: _) = _
                            rw [List.find?_cons]
                            simp [TransmitState.claim]
                          have hFL : (metaBytes ++
                              List.replicate (st.payloadOffset - st.metaLen) 0 ++
                              payloadBytes ++
                              List.replicate (st.regionLen -
                                (st.payloadOffset + payloadBytes.length)) 0).length =
                              st.regionLen := by
                            cases hEq : ((metaBytes ++
                                List.replicate (st.payloadOffset - st.metaLen) 0 ++
                                payloadBytes ++
                                List.replicate (st.regionLen -
                                  (st.payloadOffset + payloadBytes.length)) 0).length ==
                                st.regionLen) with
                            | true => exact beq_iff_eq.mp hEq
                            | false =>
                              have hb : ((metaBytes ++
                                  List.replicate (st.payloadOffset - st.metaLen) 0 ++
                                  payloadBytes ++
                                  List.replicate (st.regionLen -
                                    (st.payloadOffset + payloadBytes.length)) 0).length !=
                                  st.regionLen) = true := by simp only [bne, hEq, Bool.not_false]
                              exact absurd hb hFullLenNotNe
                          refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl,
                            hML, hDec, hFL,
                            ⟨_, rfl, rfl, hFL⟩,
                            ?_, ?_⟩
                          · cases hp : dec.present with
                            | none => simp [payloadPresentOk, hp] at hPresOk
                            | some b =>
                              cases b with
                              | true => rfl
                              | false =>
                                simp [payloadPresentOk, hp] at hPresOk
                                simp [hPresOk.1]
                          · cases hp : dec.present with
                            | none => rfl
                            | some b => cases b <;> rfl
                          · intro hp
                            unfold payloadPresentOk at hPresOk
                            have hEmpty : payloadBytes.isEmpty = true := by
                              exact (Bool.and_eq_true_iff.mp (hp ▸ hPresOk)).1
                            exact List.isEmpty_iff.mp hEmpty
                          · intro hp
                            unfold payloadPresentOk at hPresOk
                            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hPresOk
                            exact hPresOk.1
              · simp only [hDec, ↓reduceDIte] at ok; cases ok
        · simp only [hML, ↓reduceDIte] at ok; cases ok

/-- `writeTransmit` preserves the grant-fixed layout geometry (`metaLen`,
`payloadOffset`, `initialPayloadLen`, `alignment`, `regionLen`), retains all `regionLen`
bytes in the constructed `Frame`, guarantees decoder round-trip under the bound `decode`,
and guarantees `decoded.present = some false` has empty payload while
`decoded.present = some true` stays within `st.currentPayloadLen`. -/
theorem grant_fixes_layout_in_write {ph : ProfileHandle} {decode : MetadataDecoder}
    (st st' : TransmitState ph decode) (dec : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tok : Option (Nat × Nat))
    (ok : writeTransmit st dec metaBytes payloadBytes tok = some st') :
    st'.limits = st.limits ∧ st'.metadata = some dec ∧
    st'.region = metaBytes ++ List.replicate (st.payloadOffset - st.metaLen) 0 ++
      payloadBytes ++ List.replicate (st.regionLen - (st.payloadOffset + payloadBytes.length)) 0 ∧
    st'.recorded.getD 0 = payloadBytes.length ∧
    st'.metaLen = st.metaLen ∧ st'.payloadOffset = st.payloadOffset ∧
    st'.initialPayloadLen = st.initialPayloadLen ∧ st'.alignment = st.alignment ∧
    st'.requested = st.requested ∧ st'.currentPayloadLen = st.currentPayloadLen ∧
    st'.recorded = (if dec.present == some true then some payloadBytes.length else none) ∧
    st'.regionLen = st.regionLen ∧ metaBytes.length = st.metaLen ∧
    decode metaBytes = some dec ∧
    st'.region.length = st.regionLen ∧
    (∃ f, st'.frame = some f ∧ f.region = st'.region ∧ f.region.length = st.regionLen) ∧
    (dec.present = some false → payloadBytes = []) ∧
    (dec.present = some true → payloadBytes.length ≤ st.currentPayloadLen) := by
  exact (all_write_facts st st' dec metaBytes payloadBytes tok ok).2

/-- An edit cannot move a grant. The recorded token range comes from the successful
codec-checked write, not from the public descriptor at return time. -/
theorem write_reserves {ph : ProfileHandle} {decode : MetadataDecoder}
    (st t : TransmitState ph decode) (d : Metadata.Decoded) (raw body : Bytes)
    (span : Option (Nat × Nat)) (ok : writeTransmit st d raw body span = some t) :
    authorized st ∧ t.pool.record st.grantKey = some t.claim ∧ t.grantKey = st.grantKey ∧
    t.claim.tokenSpan = span ∧ t.claim.limits = st.claim.limits ∧
    t.claim.headerBase = st.claim.headerBase ∧ t.claim.base = st.claim.base ∧
    t.claim.regionLen = st.claim.regionLen ∧ t.claim.metaLen = st.claim.metaLen ∧
    t.claim.payloadOffset = st.claim.payloadOffset := by
  exact (all_write_facts st t d raw body span ok).1

/-- The contiguous trace recovers the exact payload passed to the write, including
the empty slice. The starting grant may already have been physically shortened. -/
theorem written_bytes_self_admit {ph : ProfileHandle} {decode : MetadataDecoder}
    (g st : TransmitState ph decode) (d : Metadata.Decoded) (raw bytes : Bytes)
    (tok : Option (Nat × Nat)) (ev : Signal) (out : SubmitOutcome ph decode)
    (write : writeTransmit g d raw bytes tok = some st)
    (sent : publishTransmit st ev = .ok out) :
    selfAdmission g.limits ph.core decode out.frame =
      .ok { d.attributes with payload := d.attributes.encoding.map fun _ => bytes } := by
  obtain ⟨lim, md, region, len, ml, off, _, _, _, _, _, _, rawLen, _⟩ :=
    grant_fixes_layout_in_write g st d raw bytes tok write
  obtain ⟨dec, decEq, _, _, _, _, lay, _, _, _, _, _, _, writer⟩ :=
    published_link st ev out sent
  rw [md] at decEq
  cases decEq
  have gap : g.metaLen ≤ g.payloadOffset := by
    simp only [layoutAgreement, Bool.and_eq_true, beq_iff_eq] at lay
    rw [← ml, ← off]
    have eq := lay.1.1.1.1.1.1.1.2
    rw [eq]
    exact Nat.le_add_right _ _
  obtain ⟨w, found, physicalOk, _⟩ := published_frame_self_admits st ev out sent
  simp only [writerAgreement, found, Bool.and_eq_true, beq_iff_eq] at writer
  have pre : (raw ++ List.replicate (g.payloadOffset - g.metaLen) (0 : UInt8)).length =
      g.payloadOffset := by simp [rawLen, Nat.add_sub_of_le gap]
  rw [lim, writer.2] at physicalOk
  unfold frameMessage at physicalOk
  rw [len, off, region, List.append_assoc (raw ++ _), List.drop_left' pre, List.take_left]
    at physicalOk
  exact physicalOk

private theorem record_agrees {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ok : authorized st) :
    st.pool.record st.grantKey = some st.claim ∧ st.metaLen ≤ st.regionLen ∧
    ∀ off n, st.tokenSpan = some (off, n) → off + n ≤ st.metaLen := by
  simp only [authorized, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1.1.2, ok.1.2, ?_⟩
  intro off n tok
  simpa [tok] using ok.2

private theorem wiped_facts {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (a : Tenure) (w : ZeroCopy.Slot) (ok : wipedMatches st a w) :
    a.base = st.base ∧ a.regionLen = st.regionLen ∧ a.metaLen ≤ a.regionLen ∧
    ∀ off n, a.tokenSpan = some (off, n) → off + n ≤ a.metaLen := by
  simp only [wipedMatches, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, claim⟩, _⟩, len⟩, span⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩ := ok
  refine ⟨(congrArg Tenure.base claim).symm, (congrArg Tenure.regionLen claim).symm, len, ?_⟩
  intro off n tok
  simpa [tok] using span

private theorem wipe_cases {ph : ProfileHandle} {decode : MetadataDecoder}
    (st clean : TransmitState ph decode) (ok : wipeUnsent st = some clean) :
    ∃ a w, st.pool.record st.grantKey = some a ∧
      ZeroCopy.lookup ph.core st.pool.toPool st.grantKey = some (.writer w) ∧
      (st.phase = .wiped ∧ wipedMatches st a w = true ∨
        st.phase ≠ .wiped ∧ grantMatches st w = true) ∧
      clean = { st with
        base := a.base
        grantAttrs := { st.grantAttrs with token := none }
        metadata := none
        tokenSpan := none
        elementInitialized := false
        complementInitialized := false
        region := List.replicate a.regionLen 0
        frame := none
        phase := .wiped
        codecVerified := fun hc => nomatch hc } := by
  unfold wipeUnsent at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i a w recd found
  by_cases wiped : st.phase = .wiped
  · simp only [wiped, beq_self_eq_true, ↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i good
    cases ok
    exact ⟨a, w, recd, found, .inl ⟨wiped, by simpa using good⟩, rfl⟩
  · have other : (st.phase == TransmitPhase.wiped) = false := by simpa using wiped
    simp only [other, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i good
    cases ok
    exact ⟨a, w, recd, found, .inr ⟨wiped, by simpa using good⟩, rfl⟩

private theorem wipe_facts {ph : ProfileHandle} {decode : MetadataDecoder}
    (st clean : TransmitState ph decode) (ok : wipeUnsent st = some clean) :
    (∃ a, st.pool.record st.grantKey = some a ∧ a.base = st.base ∧
      a.regionLen = st.regionLen ∧ a.metaLen ≤ a.regionLen ∧
      ∀ off n, a.tokenSpan = some (off, n) → off + n ≤ a.metaLen) ∧
    clean.pool = st.pool ∧ clean.grantKey = st.grantKey ∧
    (∃ w, ZeroCopy.lookup ph.core clean.pool.toPool clean.grantKey = some (.writer w)) ∧
    clean.base = st.base ∧ clean.phase = .wiped ∧
    clean.metadata = none ∧ clean.tokenSpan = none ∧ clean.grantAttrs.token = none ∧
    clean.region = List.replicate st.regionLen 0 := by
  obtain ⟨a, w, recd, found, how, shape⟩ := wipe_cases st clean ok
  have facts : a.base = st.base ∧ a.regionLen = st.regionLen ∧ a.metaLen ≤ a.regionLen ∧
      ∀ off n, a.tokenSpan = some (off, n) → off + n ≤ a.metaLen := by
    rcases how with ⟨_, good⟩ | ⟨_, good⟩
    · exact wiped_facts st a w good
    · obtain ⟨agreed, len, span⟩ := record_agrees st (checked_tenure st w good)
      rw [agreed] at recd
      cases recd
      exact ⟨rfl, rfl, len, span⟩
  subst shape
  exact ⟨⟨a, recd, facts⟩, rfl, rfl, ⟨w, found⟩, facts.1, rfl, rfl, rfl, rfl,
    congrArg (List.replicate · 0) facts.2.1⟩

private theorem return_stages {ph : ProfileHandle} {decode : MetadataDecoder}
    (st done : TransmitState ph decode) (ok : returnUnsent st = some done) :
    ∃ clean, wipeUnsent st = some clean ∧
      ZeroCopy.giveBack ph.core clean.pool.toPool clean.grantKey = some done.pool.toPool ∧
      done.phase = .returnedWiped ∧ done.metadata = clean.metadata ∧
      done.tokenSpan = clean.tokenSpan ∧ done.grantAttrs = clean.grantAttrs ∧
      done.region = clean.region ∧ done.base = clean.base := by
  unfold returnUnsent at ok
  split at ok <;> try contradiction
  rename_i clean wiped
  split at ok <;> try contradiction
  rename_i q returned
  cases ok
  exact ⟨clean, wiped, returned, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The wipe is complete at the original mapped addresses while the neutral cell
still holds the writer. Only then does giveBack produce the returned pool. -/
theorem token_zero_before_vacancy {ph : ProfileHandle} {decode : MetadataDecoder}
    (st done : TransmitState ph decode) (ok : returnUnsent st = some done) :
    ∃ a clean, st.pool.record st.grantKey = some a ∧ wipeUnsent st = some clean ∧
      clean.pool = st.pool ∧ clean.grantKey = st.grantKey ∧
      (∃ w, ZeroCopy.lookup ph.core clean.pool.toPool clean.grantKey = some (.writer w)) ∧
      clean.base = a.base ∧ done.base = a.base ∧ clean.region = List.replicate a.regionLen 0 ∧
      done.region = clean.region ∧
      (∀ off n, a.tokenSpan = some (off, n) → ∀ i, i < n →
        a.base + (off + i) < a.base + a.regionLen ∧ clean.region[off + i]? = some 0) ∧
      ZeroCopy.giveBack ph.core clean.pool.toPool clean.grantKey = some done.pool.toPool := by
  obtain ⟨clean, wiped, back, _, _, _, _, same, base⟩ := return_stages st done ok
  obtain ⟨⟨a, recd, origin, len, inMeta, span⟩, pool, key, writer, addr, _, _, _, _, bytes⟩ :=
    wipe_facts st clean wiped
  refine ⟨a, clean, recd, wiped, pool, key, writer, addr.trans origin.symm,
    (base.trans addr).trans origin.symm, by rw [len]; exact bytes, same, ?_, back⟩
  intro off n tok i lt
  have endBound := span off n tok
  have inside : off + i < st.regionLen := by omega
  exact ⟨Nat.add_lt_add_left (len ▸ inside) _, by simp [bytes, inside]⟩

/-- Every unsent return clears metadata, token span, and proof-only grant token, and wipes
every byte in the accessible physical region to zero before returning the grant. -/
theorem unsent_return_wipes_region {ph : ProfileHandle} {decode : MetadataDecoder}
    (st st' : TransmitState ph decode) (ok : returnUnsent st = some st') :
    st'.phase = .returnedWiped ∧ st'.metadata = none ∧ st'.tokenSpan = none ∧
    st'.grantAttrs.token = none ∧
    st'.region = List.replicate st.regionLen 0 ∧ st'.region.all (· == 0) = true ∧
    st'.physicalObservation = ⟨List.replicate st.regionLen 0, none, .returnedWiped⟩ := by
  obtain ⟨clean, wiped, _, phase, md, token, attrs, same, _⟩ := return_stages st st' ok
  obtain ⟨_, _, _, _, _, _, m, t, a, r⟩ := wipe_facts st clean wiped
  simp [TransmitState.physicalObservation, phase, md, m, token, t, attrs, a, same, r,
    List.all_replicate]

/-- Two unsent transmit states with different request token bytes produce identical
accessible physical observations (`PhysicalObservation`) upon return. -/
theorem tokens_indistinguishable_after_return {ph : ProfileHandle} {decode : MetadataDecoder}
    (st1 st2 st1' st2' : TransmitState ph decode) (sameLen : st1.regionLen = st2.regionLen)
    (ok1 : returnUnsent st1 = some st1') (ok2 : returnUnsent st2 = some st2') :
    st1'.region = st2'.region ∧ st1'.tokenSpan = none ∧ st2'.tokenSpan = none ∧
    st1'.physicalObservation = st2'.physicalObservation := by
  have w1 := unsent_return_wipes_region st1 st1' ok1
  have w2 := unsent_return_wipes_region st2 st2' ok2
  refine ⟨by rw [w1.2.2.2.2.1, w2.2.2.2.2.1, sameLen], w1.2.2.1, w2.2.2.1, ?_⟩
  rw [w1.2.2.2.2.2.2, w2.2.2.2.2.2.2, sameLen]

/-- The wipe is idempotent. The state it produced still holds its slot, is accepted again and
is wiped to itself, so `.wiped` is never a terminal phase. -/
theorem wipe_idempotent {ph : ProfileHandle} {decode : MetadataDecoder}
    (st clean : TransmitState ph decode) (ok : wipeUnsent st = some clean) :
    wipeUnsent clean = some clean := by
  obtain ⟨a, w, recd, found, how, shape⟩ := wipe_cases st clean ok
  have again : wipedMatches clean a w = true := by
    subst shape
    rcases how with ⟨wiped, good⟩ | ⟨_, good⟩
    · have origin := (wiped_facts st a w good).1
      simp only [wipedMatches, TransmitState.claim, Bool.and_eq_true] at good ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, _⟩, _⟩, _⟩, c11⟩, c12⟩, c13⟩, c14⟩,
        c15⟩, c16⟩, c17⟩, c18⟩ := good
      rw [origin]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, beq_self_eq_true _⟩, rfl⟩, rfl⟩,
        c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩, c17⟩, c18⟩
    · obtain ⟨agreed, _, _⟩ := record_agrees st (checked_tenure st w good)
      rw [agreed] at recd
      cases recd
      simp only [grantMatches, authorized, Bool.and_eq_true] at good
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, ⟨⟨⟨⟨⟨⟨a1, a2⟩, _⟩, a4⟩, _⟩, a6⟩, a7⟩⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩,
        c9⟩, c10⟩ := good
      simp only [wipedMatches, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, a1⟩, a2⟩, beq_self_eq_true st.claim⟩, a4⟩, a6⟩, a7⟩,
        beq_self_eq_true _⟩, rfl⟩, rfl⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩
  subst shape
  unfold wipeUnsent
  simp only [recd, found, again]
  rfl

/-- A wiped state returns exactly as the state it was wiped from: the public `wipeUnsent` never
strands the slot it wiped (`req~sdk-lending-encode-failure-loan-released~1`). -/
theorem wiped_returns {ph : ProfileHandle} {decode : MetadataDecoder}
    (st clean : TransmitState ph decode) (ok : wipeUnsent st = some clean) :
    returnUnsent clean = returnUnsent st := by
  unfold returnUnsent
  rw [wipe_idempotent st clean ok, ok]

/-- Every state that `wipeUnsent` produced can be returned. The return frees its cell at the
same generation and counts one neutral return, and the returned state is zero over the whole
original backing with no token left (`req~ssr-binding-iceoryx2-frame-wipe~1`). -/
theorem wiped_never_stranded {ph : ProfileHandle} {decode : MetadataDecoder}
    (st clean : TransmitState ph decode) (ok : wipeUnsent st = some clean) :
    ∃ done, returnUnsent clean = some done ∧ returnUnsent st = some done ∧
      done.phase = .returnedWiped ∧ done.region = List.replicate st.regionLen 0 ∧
      done.tokenSpan = none ∧ done.grantAttrs.token = none ∧
      done.pool.returns = st.pool.returns + 1 ∧
      done.pool.cells[st.grantKey.index]? = some ⟨st.grantKey.generation, .free⟩ := by
  obtain ⟨_, pool, key, ⟨w, found⟩, _, _, _, span, token, bytes⟩ := wipe_facts st clean ok
  have lt := lookup_cell_lt _ _ _ _ found
  have back : ZeroCopy.giveBack ph.core clean.pool.toPool clean.grantKey =
      some { clean.pool.toPool with
        cells := clean.pool.toPool.cells.set clean.grantKey.index ⟨clean.grantKey.generation, .free⟩
        returns := clean.pool.toPool.returns + 1 } := by
    simp only [ZeroCopy.giveBack, found, pure]
  have same := wiped_returns st clean ok
  unfold returnUnsent at same ⊢
  rw [wipe_idempotent st clean ok] at same ⊢
  simp only [back] at same ⊢
  refine ⟨_, rfl, same.symm, rfl, bytes, span, token, ?_, ?_⟩
  · rw [← pool]; rfl
  · rw [← key]
    exact List.getElem?_set_self lt

/-- A failed call is independent of the frame and decoder. -/
theorem denied_before_frame (ch : BoundChannel) (f : Frame)
    (denied : ch.profile.receiveStatus .zeroCopy .pull ≠ .ok) :
    ch.checkPull = .error (ch.profile.receiveStatus .zeroCopy .pull) ∧
    ch.receive f = .error (.entry (ch.profile.receiveStatus .zeroCopy .pull)) := by
  simp [BoundChannel.receive, BoundChannel.checkPull, denied]

/-- Entry evidence exported to the bank includes storage, direction, the offered
method and the selected method on the same route. -/
theorem checked_pull_facts (p : CheckedPull) :
    p.channel.handle.route.storage = .zeroCopy ∧
    p.channel.profile.direction.hasReceiver = true ∧
    p.channel.handle.capability.methods.contains .pull = true ∧
    p.channel.handle.route.delivery = .pull := by
  have h := p.allowed
  unfold ProfileHandle.receiveStatus at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i entry offered selected
  simp [BoundChannel.handle] at entry offered selected ⊢
  exact ⟨entry.1, entry.2, offered, selected⟩

/-- The channel's operational receiver recovers that same writer's exact message
whenever pull is admitted. Send-only channels use the physical theorem separately. -/
theorem checked_channel_roundtrip (ch : BoundChannel) (st : TransmitState ch.profile ch.decode)
    (ev : Signal) (out : SubmitOutcome ch.profile ch.decode)
    (ok : ch.publishTransmit st ev = .ok out)
    (allowed : ch.profile.receiveStatus .zeroCopy .pull = .ok) :
    ∃ w, Transport.ZeroCopy.lookup ch.handle st.pool.toPool st.grantKey = some (.writer w) ∧
      ch.receive out.frame = .ok (ZeroCopy.materialize w) := by
  obtain ⟨_, w, found, physicalOk, _⟩ := channel_self_admits ch st ev out ok
  refine ⟨w, found, ?_⟩
  simp only [BoundChannel.receive, BoundChannel.checkPull, allowed, ↓reduceDIte]
  exact physicalOk

/-- Successful grants expose the actual live writer capacity, never the request as
a substitute. Both complete address intervals are already validated at that point. -/
theorem grant_extent (ph : ProfileHandle) (decode : MetadataDecoder)
    (input : MappedPool) (r : Limits) (hb base mLen requested : Nat) (attrs : Message)
    (st : TransmitState ph decode)
    (ok : grantTransmit ph decode input r hb base mLen requested attrs = .ok st) :
    ∃ w, Transport.ZeroCopy.lookup ph.core st.pool.toPool st.grantKey = some (.writer w) ∧
      st.limits = profileLimits r ∧ st.requested = requested ∧
      st.initialPayloadLen = w.extent ∧ st.currentPayloadLen = w.extent ∧
      st.recorded = none ∧ mapped st.limits hb base st.regionLen = true := by
  have live := grantTransmit_live ok
  dsimp only [grantTransmit] at ok
  rw [ite_eq_right_of_eq_false _ _ (by simp [live])] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i fits
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i w found
  split at ok <;> try contradiction
  cases ok
  exact ⟨w, found, rfl, rfl, rfl, rfl, rfl, by simpa using fits⟩

/-- All channel operations reject a foreign physical interpretation before mutation. -/
theorem foreign_limits (ch : BoundChannel) (st : TransmitState ch.profile ch.decode)
    (foreign : st.limits ≠ profileLimits ch.limits) (ev : Signal) (n : Nat)
    (w : MetadataEncodingWitness ch.handle.route ch.decode) (bytes : Bytes) :
    ch.writeTransmit st w.decoded w.metaBytes bytes w.tokenSpan = none ∧
    ch.writeTransmitWithWitness st w bytes = none ∧ ch.shortenTransmit st n = none ∧
    ch.publishTransmit st ev = .error .routeMismatch ∧ ch.returnUnsent st = none := by
  simp [BoundChannel.writeTransmit, BoundChannel.writeTransmitWithWitness,
    BoundChannel.shortenTransmit, BoundChannel.publishTransmit, BoundChannel.returnUnsent,
    foreign]

/-- Only a sender holding a grant may shorten it before initialization. -/
theorem shortenTransmit_requires_granted_sender {ph : ProfileHandle} {decode : MetadataDecoder}
    (st t : TransmitState ph decode) (n : Nat) (ok : shortenTransmit st n = some t) :
    st.phase = .granted ∧ ph.direction.hasSender = true := by
  simp only [shortenTransmit, Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, gate, _⟩ := ok
  unfold guard at gate
  split at gate <;> try contradiction
  rename_i allowed
  simpa only [Bool.and_eq_true, beq_iff_eq] using allowed

/-- The route must allow the new extent, even if it is smaller than the current capacity. -/
theorem shortenTransmit_admits_extent {ph : ProfileHandle} {decode : MetadataDecoder}
    (st t : TransmitState ph decode) (n : Nat) (ok : shortenTransmit st n = some t) :
    ph.core.route.effectiveExtents.admits ph.core.route.maxBytes n = true := by
  simp only [shortenTransmit, Bind.bind, Option.bind, guard, pure] at ok
  iterate 3 split at ok <;> try contradiction
  rename_i checked
  split at checked <;> try contradiction
  rename_i allowed
  exact (Bool.and_eq_true_iff.mp allowed).2

/-- Physical shortening cannot grow a grant, move the payload, or change logical length. -/
theorem shortened_extent {ph : ProfileHandle} {decode : MetadataDecoder}
    (st t : TransmitState ph decode) (n : Nat) (ok : shortenTransmit st n = some t) :
    t.currentPayloadLen = n ∧ n ≤ st.currentPayloadLen ∧ t.recorded = st.recorded ∧
    t.initialPayloadLen = st.initialPayloadLen ∧ t.payloadOffset = st.payloadOffset ∧
    t.regionLen = st.regionLen := by
  simp only [shortenTransmit, Bind.bind, Option.bind, guard, pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i w found
  split at ok <;> try contradiction
  rename_i checked
  split at ok <;> try contradiction
  rename_i pool edited
  cases ok
  split at checked <;> try contradiction
  rename_i guardOk
  have size := (Bool.and_eq_true_iff.mp guardOk).1
  simp only [grantMatches, Bool.and_eq_true, beq_iff_eq] at size
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  rw [size.1.1.1.1.2]
  apply Nat.le_of_not_lt
  intro lt
  simp [Transport.ZeroCopy.edit, found, ZeroCopy.editSlot, ZeroCopy.shorten, lt, guard] at edited

/- A positive floor permits a send-only declaration on nonzero-only backing. Neither
an unstated floor nor a serialized receiver can use that backing. Operational receive
refuses even a physically valid empty frame before entering the decoder. -/


/- Boundary controls distinguish a valid maximum region, an oversized tail and a
misaligned mapped address. -/


/- The native type declares alignment eight even on backing aligned to sixteen. -/


/- One native write initializes the fields. Reusing the pool with a stale grant
cannot repeat the write, and the original remains publishable. -/


private theorem lookup_cell (h : Handle) (p : ZeroCopy.Pool) (k : Key) (owner : ZeroCopy.Custody)
    (found : Transport.ZeroCopy.lookup h p k = some owner) :
    p.cells[k.index]? = some ⟨k.generation, owner⟩ := by
  simp only [Transport.ZeroCopy.lookup, Bind.bind, Option.bind, guard, pure] at found
  split at found <;> try contradiction
  cases cell : p.cells[k.index]? with
  | none => simp [cell] at found
  | some c =>
    simp only [cell] at found
    split at found <;> try contradiction
    rename_i gen
    cases c
    simp only [Option.some.injEq, beq_iff_eq] at gen found ⊢
    split at gen <;> try contradiction
    rename_i same
    rw [same, found]

/-- A grant history consists of a checked allocation followed by zero or more successful
profile cuts. Raw `ZeroCopy.edit` operations and public record updates are outside this history. -/
inductive ReachableGrant {ph : ProfileHandle} {decode : MetadataDecoder} :
    TransmitState ph decode → Prop where
  /-- The allocator creates a new writer, even on a pool with other occupied cells. -/
  | grant {p : MappedPool} {r : Limits} {hb base m n : Nat} {attrs : Message}
      {st : TransmitState ph decode} (ok : grantTransmit ph decode p r hb base m n attrs = .ok st) :
      ReachableGrant st
  /-- Each cut uses the exact result of the preceding transition. -/
  | shorten {st t : TransmitState ph decode} {n : Nat}
      (prior : ReachableGrant st) (ok : shortenTransmit st n = some t) : ReachableGrant t

/-- Even a present empty payload differs from an unwritten slot. No byte has write evidence. -/
def UnwrittenWriter (w : ZeroCopy.Slot) : Prop :=
  w.length = none ∧ w.sample.message.payload = none ∧ w.sample.message.bytes = [] ∧
    w.sample.library = [] ∧ w.nativeWritten = false

private theorem allocated_writer (h : Handle) (p q : ZeroCopy.Pool) (n : Nat)
    (attrs : Message) (k : Key) (w : ZeroCopy.Slot)
    (ok : ZeroCopy.grant h p n attrs = .ok (k, q))
    (found : ZeroCopy.lookup h q k = some (.writer w)) : UnwrittenWriter w := by
  simp only [ZeroCopy.grant, Bind.bind, Except.bind, pure, Except.pure] at ok
  iterate 3 split at ok <;> try contradiction
  rename_i c i free
  have cell := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some free)
  have lt := List.getElem?_eq_some_iff.mp cell
  cases ok
  have same := lookup_cell _ _ _ _ found
  simp only [List.getElem?_set_self lt.1] at same
  cases same
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem cut_writer (h : Handle) (p q : ZeroCopy.Pool) (k : Key) (n : Nat)
    (w : ZeroCopy.Slot) (found : ZeroCopy.lookup h p k = some (.writer w))
    (empty : UnwrittenWriter w) (ok : ZeroCopy.edit h p k (.shortenTo n) = some q) :
    ∃ v, ZeroCopy.lookup h q k = some (.writer v) ∧ UnwrittenWriter v := by
  have lt := lookup_cell_lt _ _ _ _ found
  have gate : (p.bound == (h.route, h.capability) && k.route == h.route.number) = true := by
    cases bad : (p.bound == (h.route, h.capability) && k.route == h.route.number)
    · simp only [ZeroCopy.lookup, guard, bad, Bool.false_eq_true, ↓reduceIte, Bind.bind,
        Option.bind, failure, Alternative.failure] at found
      contradiction
    · rfl
  simp only [ZeroCopy.edit, found, ZeroCopy.editSlot, ZeroCopy.shorten, Bind.bind,
    Option.bind, guard, pure] at ok
  iterate 2 split at ok <;> try contradiction
  rename_i v cut
  cases ok
  refine ⟨v, ?_, ?_⟩
  · simp only [ZeroCopy.lookup, gate, guard, ↓reduceIte, pure, Bind.bind, Option.bind,
      List.getElem?_set_self lt, beq_self_eq_true]
  · split at cut <;> try contradiction
    cases cut
    obtain ⟨len, absent, _, evidence, native⟩ := empty
    refine ⟨len, ?_, ?_, ?_, native⟩ <;> simp [absent, Message.bytes, evidence]

/-- Every profile-reachable grant is uninitialized, with no recorded length and a live
unwritten writer at its actual key. A phase tag alone cannot establish this invariant.
Reinserting a raw `ZeroCopy.edit` result into the public record bypasses the profile history. -/
theorem reachableGrant_unwritten {ph : ProfileHandle} {decode : MetadataDecoder}
    {st : TransmitState ph decode} (history : ReachableGrant st) :
    st.phase = .granted ∧ st.recorded = none ∧ st.elementInitialized = false ∧
    st.region = List.replicate st.regionLen 0 ∧
    ∃ w, ZeroCopy.lookup ph.core st.pool.toPool st.grantKey = some (.writer w) ∧
      UnwrittenWriter w := by
  induction history with
  | grant ok =>
    have live := grantTransmit_live ok
    dsimp only [grantTransmit] at ok
    rw [ite_eq_right_of_eq_false _ _ (by simp [live])] at ok
    iterate 9 split at ok <;> try contradiction
    rename_i k q granted
    split at ok <;> try contradiction
    rename_i w found
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl, rfl, rfl, rfl, w, found, allocated_writer _ _ _ _ _ _ _ granted found⟩
  | shorten _ ok ih =>
    obtain ⟨phase, len, init, region, w, found, empty⟩ := ih
    simp only [shortenTransmit, found, Bind.bind, Option.bind, guard, pure] at ok
    iterate 3 split at ok <;> try contradiction
    rename_i q edited
    cases ok
    exact ⟨phase, len, init, region, cut_writer _ _ _ _ _ _ found empty edited⟩

/-- A successful profile write ends the grant history, even for absent or empty payloads.
No physical cut at any length is then possible. -/
theorem writeTransmit_ends_grant {ph : ProfileHandle} {decode : MetadataDecoder}
    (st t : TransmitState ph decode) (d : Metadata.Decoded) (raw body : Bytes)
    (span : Option (Nat × Nat)) (ok : writeTransmit st d raw body span = some t) :
    t.phase = .initialized ∧ ¬ ReachableGrant t ∧ ∀ n, shortenTransmit t n = none := by
  have initialized : t.phase = .initialized := by
    have peel {c : Prop} [Decidable c] {v : Option (TransmitState ph decode)}
        (h : (if c then none else v) = some t) : v = some t := by
      split at h <;> first | contradiction | exact h
    unfold writeTransmit at ok
    by_cases len : raw.length = st.metaLen <;> by_cases roundtrip : decode raw = some d <;>
      simp only [len, roundtrip, ↓reduceDIte] at ok
    all_goals repeat' first | contradiction | replace ok := peel ok | split at ok
    all_goals cases ok
    all_goals rfl
  refine ⟨initialized, ?_, ?_⟩
  · intro history
    exact TransmitPhase.noConfusion (initialized.symm.trans (reachableGrant_unwritten history).1)
  · intro n
    cases cut : shortenTransmit t n with
    | none => rfl
    | some u =>
      have granted := (shortenTransmit_requires_granted_sender t u n cut).1
      rw [initialized] at granted
      contradiction

private def pinned (p : ZeroCopy.Pool) : Prop :=
  ∀ t ∈ p.port.tickets, ∃ m, p.cells[t.key.index]? = some ⟨t.key.generation, .shared m⟩

private theorem consistent_pins (h : Handle) (p : ZeroCopy.Pool)
    (ok : Transport.ZeroCopy.consistent h p) : pinned p := by
  intro t mem
  simp only [Transport.ZeroCopy.consistent, Bool.and_eq_true, List.all_eq_true] at ok
  have shared := (ok.1.2 t mem).2
  split at shared <;> try contradiction
  rename_i m found
  exact ⟨m, lookup_cell h p t.key _ found⟩

private theorem writer_exclusive (p : ZeroCopy.Pool) (k : Key) (w : ZeroCopy.Slot)
    (pins : pinned p) (cell : p.cells[k.index]? = some ⟨k.generation, .writer w⟩)
    (t : Ticket) (mem : t ∈ p.port.tickets) : t.key.index ≠ k.index := by
  obtain ⟨m, shared⟩ := pins t mem
  intro eq
  rw [eq, cell] at shared
  cases congrArg ZeroCopy.Cell.owner (Option.some.inj shared)

private theorem publication_origin (r : Route) (port : Port) (k : Key) (ev : Signal)
    (t : Ticket) (mem : t ∈ (publish r port k ev).port.tickets) :
    t ∈ port.tickets ∨ t.key = k := by
  dsimp only [publish] at mem
  split at mem <;> try exact Or.inl mem
  split at mem <;> try exact Or.inl mem
  split at mem <;> try exact Or.inl mem
  simp only [enqueue, Port.tickets, List.mem_append, List.mem_filter, List.mem_map] at mem ⊢
  rcases mem with (((⟨old, _⟩ | ⟨i, _, rfl⟩) | held) | pending)
  · exact Or.inl (.inl (.inl old))
  · exact Or.inr rfl
  · exact Or.inl (.inl (.inr held))
  · exact Or.inl (.inr pending)

private theorem submit_pins (h : Handle) (p : ZeroCopy.Pool) (k : Key)
    (ev : Signal) (w : ZeroCopy.Slot) (pins : pinned p)
    (found : Transport.ZeroCopy.lookup h p k = some (.writer w)) :
    pinned (ZeroCopy.submit h p k h.route.number ev).2 := by
  have cell := lookup_cell h p k _ found
  have returned : pinned ((ZeroCopy.giveBack h p k).getD p) := by
    simp only [ZeroCopy.giveBack, found]
    intro t mem
    obtain ⟨m, shared⟩ := pins t mem
    have ne := writer_exclusive p k w pins cell t mem
    exact ⟨m, by simp [Ne.symm ne, shared]⟩
  unfold ZeroCopy.submit
  split <;> try exact returned
  split <;> try exact pins
  simp only [found]
  split <;> try exact returned
  split <;> try exact returned
  let port := (publish h.route p.port k ev).port
  let cells := p.cells.set k.index ⟨k.generation, .shared (ZeroCopy.materialize w)⟩
  intro t mem
  change t ∈ port.tickets at mem
  have before : ∃ m, cells[t.key.index]? = some ⟨t.key.generation, .shared m⟩ := by
    rcases publication_origin h.route p.port k ev t mem with old | fresh
    · obtain ⟨m, shared⟩ := pins t old
      have ne := writer_exclusive p k w pins cell t old
      exact ⟨m, by simp [cells, Ne.symm ne, shared]⟩
    · rw [fresh]
      exact ⟨_, List.getElem?_set_self (lookup_cell_lt h p k _ found)⟩
  obtain ⟨m, atIndex⟩ := before
  have keep : port.tickets.any (·.key.index == t.key.index) :=
    List.any_eq_true.mpr ⟨t, mem, by simp⟩
  refine ⟨m, ?_⟩
  change (cells.zipIdx.map (ZeroCopy.reclaim port))[t.key.index]? = _
  simp [List.getElem?_zipIdx, atIndex, ZeroCopy.reclaim, keep]

private theorem grant_vacancy (h : Handle) (p q : ZeroCopy.Pool) (n : Nat)
    (attrs : Message) (k : Key) (granted : Transport.ZeroCopy.grant h p n attrs = .ok (k, q)) :
    ∃ gen, p.cells[k.index]? = some ⟨gen, .free⟩ := by
  simp only [Transport.ZeroCopy.grant, Bind.bind, Except.bind, pure, Except.pure] at granted
  split at granted <;> try contradiction
  split at granted <;> try contradiction
  split at granted <;> try contradiction
  rename_i c i found
  have vacant := List.find?_some found
  have cell := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  cases granted
  cases c
  simp only [ZeroCopy.available, beq_iff_eq] at vacant
  exact ⟨_, by simpa [vacant] using cell⟩

/-- Executed submissions require a consistent ledger and an exclusive physical writer.
A ticket for the same index is disqualifying even if its generation differs. -/
theorem published_exclusive {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (ok : publishTransmit st ev = .ok out) :
    Transport.ZeroCopy.consistent ph.core st.pool.toPool ∧
      (∀ t ∈ st.pool.port.tickets, t.key.index ≠ st.grantKey.index) ∧
      out.state.pool.toPool =
        (ZeroCopy.submit ph.core st.pool.toPool st.grantKey ph.core.route.number ev).2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, writer⟩ := published_link st ev out ok
  obtain ⟨w, found, _⟩ := published_frame_self_admits st ev out ok
  simp only [writerAgreement, found, grantMatches, Bool.and_eq_true] at writer
  have cons : Transport.ZeroCopy.consistent ph.core st.pool.toPool := by
    repeat' first | exact writer | replace writer := writer.1
  refine ⟨cons, writer_exclusive _ _ _ (consistent_pins _ _ cons)
    (lookup_cell _ _ _ _ found), ?_⟩
  dsimp only [publishTransmit] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals rfl

/-- After any status, each surviving queue entry, lease or deferred return pins the
exact shared generation. Even the raw allocator cannot issue that physical index. -/
theorem published_no_early_regrant {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (ok : publishTransmit st ev = .ok out)
    (t : Ticket) (mem : t ∈ out.state.pool.port.tickets) :
    (∃ m, out.state.pool.cells[t.key.index]? = some ⟨t.key.generation, .shared m⟩) ∧
    ∀ n attrs fresh q,
      Transport.ZeroCopy.grant ph.core out.state.pool.toPool n attrs = .ok (fresh, q) →
      fresh.index ≠ t.key.index := by
  obtain ⟨cons, _, actual⟩ := published_exclusive st ev out ok
  obtain ⟨w, found, _⟩ := published_frame_self_admits st ev out ok
  have pins : pinned out.state.pool.toPool := by
    rw [actual]
    exact submit_pins _ _ _ ev w (consistent_pins _ _ cons) found
  refine ⟨pins t mem, ?_⟩
  intro n attrs fresh q granted eq
  obtain ⟨m, shared⟩ := pins t mem
  obtain ⟨gen, vacant⟩ := grant_vacancy _ _ _ _ _ _ granted
  rw [eq, shared] at vacant
  cases congrArg ZeroCopy.Cell.owner (Option.some.inj vacant)

/-- The profile allocator cannot bypass the raw vacancy rule. This also covers
a pool supplied directly with outstanding tickets in any phase. -/
theorem grant_skips_interest (ph : ProfileHandle) (decode : MetadataDecoder)
    (input : MappedPool) (r : Limits) (hb base mLen requested : Nat) (attrs : Message)
    (st : TransmitState ph decode)
    (ok : grantTransmit ph decode input r hb base mLen requested attrs = .ok st)
    (t : Ticket) (mem : t ∈ input.port.tickets) :
    st.grantKey.index ≠ t.key.index := by
  have live := grantTransmit_live ok
  dsimp only [grantTransmit] at ok
  rw [ite_eq_right_of_eq_false _ _ (by simp [live])] at ok
  iterate 7 split at ok <;> try contradiction
  rename_i check
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i k p granted
  have bound : input.bound = (ph.core.route, ph.core.capability) := by
    by_cases eq : input.bound = (ph.core.route, ph.core.capability)
    · exact eq
    · simp [Transport.ZeroCopy.grant, eq] at granted
      contradiction
  simp [bound] at check
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  change k.index ≠ t.key.index
  intro eq
  obtain ⟨m, shared⟩ := consistent_pins _ _ check t mem
  obtain ⟨_, free⟩ := grant_vacancy _ _ _ _ _ _ granted
  rw [eq, shared] at free
  cases congrArg ZeroCopy.Cell.owner (Option.some.inj free)

/-- A channel's address space admits at least one valid non-null, 8-byte-aligned disjoint
placement of the 40-byte user header and a maximum-length byte region (`minLayoutEnd`). -/
theorem channel_fits_both (ch : BoundChannel) :
    let len := ch.limits.metadata + ch.limits.payload + ch.limits.alignment - 1
    minLayoutEnd len ≤ ch.limits.addressMax ∧
      ∃ hb base, mapped ch.limits hb base len = true := by
  have ok := ch.limitsMatched
  unfold checkLimitsForHandle at ok
  repeat' first | contradiction | split at ok
  rename_i h1 h2 _ h4 h5
  have hEnd := Nat.le_of_not_lt h5
  refine ⟨hEnd, ((ch.limits.metadata + ch.limits.payload + ch.limits.alignment - 1) / 8 + 1) * 8,
    1, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq, not_or] at h1 h2 h4
  have hAlign : 0 < ch.limits.alignment := by have := h1.1.2; simp [alignmentOk] at this; omega
  have hObj : ch.limits.metadata + ch.limits.payload + ch.limits.alignment - 1 ≤
      ch.limits.objectMax := by
    simp only [representable, Bool.and_eq_true, decide_eq_true_eq] at h4
    exact h4.2.1.1.2
  simp only [minLayoutEnd] at hEnd
  simp only [mapped, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- Strict one-past-MAX endpoint checks enforce non-null bases, non-wrapping `base + size ≤
addressMax` for both the 40-byte header and the region, and exclude every shared byte in
either placement order. -/
theorem mapped_disjoint (r : Limits) (hb base len : Nat) (ok : mapped r hb base len) :
    hb + 40 ≤ r.addressMax ∧ base + len ≤ r.addressMax ∧
      (hb + 40 ≤ base ∨ base + len ≤ hb) := by
  simp only [mapped, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  omega

/-- Every `mapped` placement has strictly positive user-header and byte-region bases. -/
theorem mapped_nonnull (r : Limits) (hb base len : Nat) (ok : mapped r hb base len) :
    0 < hb ∧ 0 < base := by
  simp only [mapped, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1.1.1, ok.1.1.1.1.2⟩

/-- No ingress can expose metadata from a region overlapping its own user header. -/
theorem physical_disjoint (r : Limits) (f : Frame) (transfer : Metadata.Transfer)
    (ok : physical r f = .ok transfer) :
    f.headerBase + 40 ≤ f.base ∨ f.base + f.region.length ≤ f.headerBase := by
  unfold physical at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i fits
  exact (mapped_disjoint r _ _ _ (by simpa using fits)).2.2

/-- Changing both public copies of a base cannot circumvent preflight, for any
submission result including loss of the acknowledgement. -/
theorem published_disjoint {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (ok : publishTransmit st ev = .ok out) :
    out.frame.headerBase + 40 ≤ out.frame.base ∨
      out.frame.base + out.frame.region.length ≤ out.frame.headerBase := by
  obtain ⟨_, _, _, _, _, _, _, phys, _⟩ := published_link st ev out ok
  cases hp : physical st.limits out.frame with
  | error _ => simp [hp, Except.toOption] at phys
  | ok transfer => exact physical_disjoint _ _ _ hp

/-- All four half-open ranges are disjoint for any two distinct active indices.
These include the full tail, even when the payload was shortened or is absent. -/
theorem cross_cell_disjoint (p : MappedPool) (ok : p.separated)
    (a b : Tenure) (ha : a ∈ p.live) (hb : b ∈ p.live) (ne : a.key.index ≠ b.key.index) :
    (a.headerBase + 40 ≤ b.headerBase ∨ b.headerBase + 40 ≤ a.headerBase) ∧
    (a.headerBase + 40 ≤ b.base ∨ b.base + b.regionLen ≤ a.headerBase) ∧
    (a.base + a.regionLen ≤ b.headerBase ∨ b.headerBase + 40 ≤ a.base) ∧
    (a.base + a.regionLen ≤ b.base ∨ b.base + b.regionLen ≤ a.base) := by
  simp only [MappedPool.separated, List.all_eq_true] at ok
  have sep := ok a ha b hb
  simpa [ne, Tenure.separate, apart, and_assoc] using sep

/-- The ledger has a full reservation for every non-vacant cell, regardless of
whether a writer, queued reader, active lease or deferred return holds it. -/
theorem occupied_record (p : MappedPool) (ok : p.covered) (i : Nat) (c : ZeroCopy.Cell)
    (atIndex : p.cells[i]? = some c) (busy : c.owner ≠ .free) :
    ∃ a ∈ p.live, a.key = ⟨p.bound.1.number, i, c.generation⟩ := by
  have cells := (Bool.and_eq_true_iff.mp ok).2
  have entry := List.all_eq_true.mp cells (c, i)
    (List.mem_zipIdx_iff_getElem?.mpr atIndex)
  simp only [busy, beq_iff_eq, Bool.or_eq_true, false_or, Option.isSome_iff_exists,
    MappedPool.record] at entry
  obtain ⟨a, found⟩ := entry
  have same := List.find?_some found
  exact ⟨a, List.mem_of_find?_eq_some found, eq_of_beq same⟩

/-- Grant adds precisely one new reservation. No occupied index or existing
placement can disappear while the new writer is acquired. -/
theorem grant_reserves (ph : ProfileHandle) (decode : MetadataDecoder)
    (p : MappedPool) (r : Limits) (hb base m n : Nat) (attrs : Message)
    (st : TransmitState ph decode)
    (ok : grantTransmit ph decode p r hb base m n attrs = .ok st) :
    p.covered ∧ st.pool.covered ∧ st.pool.separated ∧ st.pool.live = st.claim :: p.live ∧
    st.pool.record st.grantKey = some st.claim ∧ st.limits = profileLimits r ∧
    st.headerBase = hb ∧ st.base = base ∧ st.metaLen = m ∧
    st.regionLen = r.metadata + r.payload + r.alignment - 1 ∧
    ∀ a ∈ p.live, a.key.index ≠ st.grantKey.index := by
  have live := grantTransmit_live ok
  dsimp only [grantTransmit] at ok
  rw [ite_eq_right_of_eq_false _ _ (by simp [live])] at ok
  iterate 8 split at ok <;> try contradiction
  rename_i cover
  have valid : p.covered := by simpa using cover
  split at ok <;> try contradiction
  rename_i k q granted
  obtain ⟨_, vacant⟩ := grant_vacancy _ _ _ _ _ _ granted
  have ne : ∀ a ∈ p.live, a.key.index ≠ k.index := by
    intro a mem eq
    have occ := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 a mem
    simp [Tenure.occupied, eq, vacant] at occ
  have kept : p.live.filter (·.key.index != k.index) = p.live :=
    List.filter_eq_self.mpr fun a mem => by simp [ne a mem]
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i good
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at good
  cases ok
  refine ⟨valid, good.2, good.1, congrArg (List.cons _) kept, ?_,
    rfl, rfl, rfl, rfl, rfl, ne⟩
  unfold MappedPool.record
  change List.find? (fun a : Tenure => a.key == k) (_ :: _) = _
  rw [List.find?_cons]
  simp [TransmitState.claim]

/-- Physical shortening only changes the neutral extent. -/
theorem shorten_reserves {ph : ProfileHandle} {decode : MetadataDecoder}
    (st t : TransmitState ph decode) (n : Nat) (ok : shortenTransmit st n = some t) :
    authorized st ∧ t.pool.live = st.pool.live ∧ t.claim = st.claim := by
  simp only [shortenTransmit, Bind.bind, Option.bind, guard, pure] at ok
  iterate 3 split at ok <;> try contradiction
  rename_i checked
  split at ok <;> try contradiction
  cases ok
  split at checked <;> try contradiction
  rename_i guardOk
  exact ⟨checked_tenure _ _ (Bool.and_eq_true_iff.mp guardOk).1, rfl, rfl⟩

/-- Publication checks the same record and carries every surviving reservation
through the actual submit, including an exposed lost acknowledgement. -/
theorem publish_reserves {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (ok : publishTransmit st ev = .ok out) :
    authorized st ∧ ∀ a ∈ st.pool.live, a.occupied out.state.pool.toPool →
      a ∈ out.state.pool.live := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, writer⟩ := published_link st ev out ok
  unfold writerAgreement at writer
  split at writer <;> try contradiction
  simp only [Bool.and_eq_true] at writer
  refine ⟨checked_tenure _ _ writer.1.1.1.1.1.1, ?_⟩
  dsimp only [publishTransmit] at ok
  repeat' first | contradiction | split at ok
  all_goals
    cases ok
    intro a old busy
    exact List.mem_filter.mpr ⟨old, busy⟩

/-- A raw writer event is inert in the profile step, whatever the placement ledger holds. An
empty ledger has no shortcut: `grant`, `edit`, `send` and `giveBack` leave the whole mapped pool
unchanged, so none of them can reach the neutral ledger past `grantTransmit`, the wipe or
`returnUnsent` (`req~ssr-binding-iceoryx2-frame-wipe~1`). -/
theorem writer_events_inert (h : Handle) (p : MappedPool) (n : Nat) (m : Message) (k : Key)
    (op : ZeroCopy.Edit) (r : Nat) (ev : Signal) :
    MappedPool.step h p (.grant n m) = p ∧ MappedPool.step h p (.edit k op) = p ∧
    MappedPool.step h p (.send k r ev) = p ∧ MappedPool.step h p (.giveBack k) = p := by
  unfold MappedPool.step
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> rfl

/-- The committed form is inert on the same four writer events. -/
theorem writer_events_never_commit (h : Handle) (p : MappedPool) (n : Nat) (m : Message)
    (k : Key) (op : ZeroCopy.Edit) (r : Nat) (ev : Signal) :
    MappedPool.advance h p (.grant n m) = p ∧ MappedPool.advance h p (.edit k op) = p ∧
    MappedPool.advance h p (.send k r ev) = p ∧ MappedPool.advance h p (.giveBack k) = p := by
  obtain ⟨g, e, s, b⟩ := writer_events_inert h p n m k op r ev
  unfold MappedPool.advance
  simp only [g, e, s, b, ite_self, and_self]

/-- A pool that is not covered is frozen for every event, with or without reservations. An
occupied cell that no reservation names therefore cannot be stepped, drained or returned. -/
theorem uncovered_frozen (h : Handle) (p : MappedPool) (e : ZeroCopy.Event)
    (open_ : p.covered = false) :
    MappedPool.step h p e = p ∧ MappedPool.advance h p e = p := by
  have same : MappedPool.step h p e = p := by
    unfold MappedPool.step
    simp only [open_, Bool.not_false, ↓reduceIte]
  refine ⟨same, ?_⟩
  unfold MappedPool.advance
  simp only [same, ite_self]

/-- An empty placement ledger stays empty under every event. No step can mint a reservation,
and no event reaches the neutral ledger except through the receiver allowlist of a covered pool.
-/
theorem empty_ledger_stays_empty (h : Handle) (p : MappedPool) (e : ZeroCopy.Event)
    (empty : p.live = []) :
    (MappedPool.step h p e).live = [] ∧
      ((MappedPool.step h p e).toPool = p.toPool ∨
        (MappedPool.step h p e).toPool = Transport.ZeroCopy.step h p.toPool e) := by
  unfold MappedPool.step
  split
  · exact ⟨empty, .inl rfl⟩
  · cases e <;> first
      | exact ⟨empty, .inl rfl⟩
      | exact ⟨by change List.filter _ p.live = []; rw [empty]; rfl, .inr rfl⟩

/-- Any surviving tenure stays reserved across receipt, drop and physical completion.
This also covers a return that frees a different cell. -/
theorem step_reserves (h : Handle) (p : MappedPool) (e : ZeroCopy.Event)
    (a : Tenure) (old : a ∈ p.live) (busy : a.occupied (MappedPool.step h p e).toPool) :
    a ∈ (MappedPool.step h p e).live := by
  unfold MappedPool.step at busy ⊢
  split at busy <;> rename_i cond
  · simpa [cond] using old
  · simp only [cond]
    cases e <;> first | exact old | exact List.mem_filter.mpr ⟨old, busy⟩

/-- A new reservation excludes every occupied cell in the input pool. Neither
the active writer nor an outstanding publication has to be supplied by the caller. -/
theorem grant_excludes_occupied (ph : ProfileHandle) (decode : MetadataDecoder)
    (p : MappedPool) (r : Limits) (hb base m n : Nat) (attrs : Message)
    (st : TransmitState ph decode)
    (ok : grantTransmit ph decode p r hb base m n attrs = .ok st)
    (i : Nat) (c : ZeroCopy.Cell) (atIndex : p.cells[i]? = some c) (busy : c.owner ≠ .free) :
    ∃ a ∈ p.live, a.key = ⟨p.bound.1.number, i, c.generation⟩ ∧ a ∈ st.pool.live ∧
      (hb + 40 ≤ a.headerBase ∨ a.headerBase + 40 ≤ hb) ∧
      (hb + 40 ≤ a.base ∨ a.base + a.regionLen ≤ hb) ∧
      (base + st.regionLen ≤ a.headerBase ∨ a.headerBase + 40 ≤ base) ∧
      (base + st.regionLen ≤ a.base ∨ a.base + a.regionLen ≤ base) := by
  obtain ⟨cover, _, sep, retained, _, _, header, addr, _, _, distinct⟩ :=
    grant_reserves ph decode p r hb base m n attrs st ok
  obtain ⟨a, old, key⟩ := occupied_record p cover i c atIndex busy
  have survived : a ∈ st.pool.live := retained.symm ▸ List.mem_cons_of_mem _ old
  have fresh : st.claim ∈ st.pool.live := by rw [retained]; exact List.mem_cons_self
  refine ⟨a, old, key, survived, ?_⟩
  subst hb base
  exact cross_cell_disjoint _ sep _ _ fresh survived (Ne.symm (distinct a old))

/-- A receiver step on a covered pool has exactly the same custody result as the
neutral event. In particular the profile cannot shortcut drop or completion. -/
theorem receiver_projection (h : Handle) (p : MappedPool) (ok : p.covered)
    (t : Ticket) (i : Nat) (push : Bool) (ev : Signal) :
    (p.step h (.receive i push ev)).toPool =
      Transport.ZeroCopy.step h p.toPool (.receive i push ev) ∧
    (p.step h (.drop t)).toPool = Transport.ZeroCopy.step h p.toPool (.drop t) ∧
    (p.step h (.complete t)).toPool = Transport.ZeroCopy.step h p.toPool (.complete t) := by
  unfold MappedPool.step
  simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl⟩

/-- The actual token supplied to a successful write is erased at the original
mapped addresses in the still-owned intermediate state. Physical vacancy follows. -/
theorem original_token_erased {ph : ProfileHandle} {decode : MetadataDecoder}
    (g t done : TransmitState ph decode) (d : Metadata.Decoded) (raw body : Bytes)
    (off n : Nat) (write : writeTransmit g d raw body (some (off, n)) = some t)
    (returned : returnUnsent t = some done) :
    ∃ clean, wipeUnsent t = some clean ∧ clean.pool = t.pool ∧ clean.base = g.base ∧
      clean.region = List.replicate g.regionLen 0 ∧
      (∀ i, i < n → g.base + (off + i) < g.base + g.regionLen ∧
        clean.region[off + i]? = some 0) ∧
      done.pool.cells[g.grantKey.index]? = some ⟨g.grantKey.generation, .free⟩ := by
  obtain ⟨_, recd, key, tok, _, _, addr, len, _⟩ :=
    write_reserves g t d raw body _ write
  obtain ⟨a, clean, stored, wiped, same, k, ⟨w, found⟩, base, _, bytes, _, zero, back⟩ :=
    token_zero_before_vacancy t done returned
  rw [key, recd] at stored
  cases stored
  change t.base = g.base at addr
  change t.regionLen = g.regionLen at len
  refine ⟨clean, wiped, same, base.trans addr, ?_, ?_, ?_⟩
  · rw [← len]; exact bytes
  · rw [← len, ← addr]; exact zero off n tok
  · have lt := lookup_cell_lt _ _ _ _ found
    simp only [ZeroCopy.giveBack, found, pure, Option.some.injEq] at back
    rw [← key, ← k, ← back]
    simp [lt]

/-! ### Raw writer events and the wiped phase on the E03 pool -/

/-! ### Unknown-route precedence on the E03 pool -/

/-! ### Receive-only slot requests stop at the direction preflight -/

/-- Universally: on a known route a receive-only handle's grant is
`FAILED_PRECONDITION` for every requested size, so its oversize result never depends on the
size; on an unknown route it is `NOT_FOUND` for every size. -/
theorem receive_only_grant_size_independent (ph : ProfileHandle) (decode : MetadataDecoder)
    (p : MappedPool) (r : Limits) (headerBase base metaLen n n' : Nat) (attrs : Message)
    (hNoSend : ph.direction.hasSender = false) :
    grantTransmit ph decode p r headerBase base metaLen n attrs =
      grantTransmit ph decode p r headerBase base metaLen n' attrs := by
  cases live : ZeroCopy.routeKnown ph.core p.toPool
  · rw [grantTransmit_unknown_route_not_found _ _ _ _ _ _ _ _ _ live,
      grantTransmit_unknown_route_not_found _ _ _ _ _ _ _ _ _ live]
  · rw [grantTransmit_rejects_non_sender _ _ _ _ _ _ _ _ _ live hNoSend,
      grantTransmit_rejects_non_sender _ _ _ _ _ _ _ _ _ live hNoSend]

/-! ### Profile claim -/

/-- A profile claim carries the 64-bit target ABI, the recorded non-blank label, lockfile and
patch names, the 64-bit address ceiling with signed displacements, coherent ceilings and a
passing pairing check (`req~ssr-binding-iceoryx2-release-64-bit-abi~1`). -/
theorem profileClaim_requires_64bit (e : ReleaseEvidence) (r : Limits) (h : Handle)
    (claim : profileClaim e r h = true) :
    e.abiBits = 64 ∧ e.lockfile.isSome = true ∧ e.patchOrder.isSome = true ∧
      r.addressMax = 2^64 - 1 ∧ checkLimitsForHandle r h = none ∧
      e.recorded = true ∧ r.signedDisplacements = true ∧ r.coherent = true := by
  simp only [profileClaim, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at claim
  obtain ⟨⟨⟨⟨⟨bits, rec⟩, addr⟩, signed⟩, coh⟩, pair⟩ := claim
  have rec' := rec
  simp only [ReleaseEvidence.recorded, Bool.and_eq_true, Option.any_eq_true] at rec'
  obtain ⟨⟨_, ⟨l, hl, _⟩⟩, ⟨ps, hp, _⟩⟩ := rec'
  exact ⟨bits.1, by simp [hl], by simp [hp], addr, pair, rec, signed, coh⟩

/-- The profile is never claimed for a 32-bit target, whatever the evidence or the limits
(`req~ssr-binding-iceoryx2-no-32bit-claim~1`). -/
theorem no_32bit_profile_claim (e : ReleaseEvidence) (r : Limits) (h : Handle)
    (bits : e.abiBits = 32) : profileClaim e r h = false := by
  simp [profileClaim, bits]

/-- A release label without a recorded lockfile or patch order never stands for the claim
(`req~ssr-binding-iceoryx2-no-stock-label-claim~1`). -/
theorem no_label_only_profile_claim (e : ReleaseEvidence) (r : Limits) (h : Handle)
    (labelOnly : e.lockfile = none ∨ e.patchOrder = none) : profileClaim e r h = false := by
  rcases labelOnly with none | none <;>
    simp [profileClaim, ReleaseEvidence.recorded, none]

/-! #### The claim names its evidence and its ceilings -/

/-- An empty or whitespace-only lockfile identity never carries the claim
(`req~ssr-binding-iceoryx2-lockfile-recorded~1`). -/
theorem blank_lockfile_no_claim (e : ReleaseEvidence) (r : Limits) (h : Handle) (l : String)
    (lock : e.lockfile = some l) (blank : nonBlank l = false) : profileClaim e r h = false := by
  simp [profileClaim, ReleaseEvidence.recorded, lock, blank]

/-- A blank patch name anywhere in the recorded order never carries the claim
(`req~ssr-binding-iceoryx2-patch-order-recorded~1`). The empty order of an unpatched build is
not blank. -/
theorem blank_patch_no_claim (e : ReleaseEvidence) (r : Limits) (h : Handle)
    (ps : List String) (q : String) (order : e.patchOrder = some ps) (mem : q ∈ ps)
    (blank : nonBlank q = false) : profileClaim e r h = false := by
  have bad : ps.all nonBlank = false := by
    rw [List.all_eq_false]
    exact ⟨q, mem, by simp [blank]⟩
  simp [profileClaim, ReleaseEvidence.recorded, order, bad]

/-- A blank release label never carries the claim. -/
theorem blank_label_no_claim (e : ReleaseEvidence) (r : Limits) (h : Handle)
    (blank : nonBlank e.label = false) : profileClaim e r h = false := by
  simp [profileClaim, ReleaseEvidence.recorded, blank]

/-- Declared unsigned displacements never carry the 64-bit Rust claim, whose
single objects stop at `isize::MAX = 2^63 - 1`. -/
theorem unsigned_no_claim (e : ReleaseEvidence) (r : Limits) (h : Handle)
    (unsigned : r.signedDisplacements = false) : profileClaim e r h = false := by
  simp [profileClaim, unsigned]

/-- Incoherent limits never carry the claim. -/
theorem incoherent_no_claim (e : ReleaseEvidence) (r : Limits) (h : Handle)
    (bad : r.coherent = false) : profileClaim e r h = false := by
  simp [profileClaim, bad]

/-- Once alignment, payload, metadata and storage pair with the handle,
incoherent limits are refused exactly as `.width`, so `BoundChannel.bind` refuses them. -/
theorem incoherent_limits_width (r : Limits) (h : Handle)
    (align : r.alignment = h.route.alignment) (pow : alignmentOk r.alignment = true)
    (small : r.alignment < 2^64) (pay : r.payload = h.route.maxBytes) (pos : 0 < r.metadata)
    (zc : h.route.storage = .zeroCopy) (bad : r.coherent = false) :
    checkLimitsForHandle r h = some .width := by
  have hm : (r.metadata == 0) = false := by simp; omega
  have pow' : alignmentOk h.route.alignment = true := align ▸ pow
  have small' : h.route.alignment < 2^64 := align ▸ small
  simp [checkLimitsForHandle, align, pow', Nat.not_le.mpr small', pay, hm, zc, bad]

/-- Every bound channel carries coherent limits. -/
theorem channel_coherent (ch : BoundChannel) : ch.limits.coherent = true := by
  have ok := ch.limitsMatched
  unfold checkLimitsForHandle at ok
  cases hc : ch.limits.coherent
  · simp only [hc, Bool.not_false, Bool.true_or, ↓reduceIte] at ok
    repeat' first | contradiction | split at ok
  · rfl

/-- A complete record for another release cannot substantiate the pinned profile. -/
theorem wrong_release_no_claim (e : ReleaseEvidence) (r : Limits) (h : Handle)
    (wrong : e.label ≠ "0.11.0") : profileClaim e r h = false := by
  simp [profileClaim, wrong]

/-- Binding a route requires exact extent agreement, coherent width and sufficient
address space for the whole aligned layout, including the header. -/
theorem channel_binding_iff (h : ProfileHandle) (r : Limits) (decode : MetadataDecoder) :
    (∃ ch, BoundChannel.bind h r decode = .ok ch) ↔
      r.alignment = h.core.route.alignment ∧ alignmentOk r.alignment = true ∧
      r.alignment < 2^64 ∧ r.payload = h.core.route.maxBytes ∧ 0 < r.metadata ∧
      h.core.route.storage = .zeroCopy ∧ r.coherent = true ∧ representable r = true ∧
      minLayoutEnd (r.metadata + r.payload + r.alignment - 1) ≤ r.addressMax := by
  have iff : (∃ ch, BoundChannel.bind h r decode = .ok ch) ↔
      checkLimitsForHandle r h.core = none := by
    unfold BoundChannel.bind
    split <;> simp_all
  rw [iff]
  simp [checkLimitsForHandle]
  grind

/-- The named reason at bind time distinguishes bad alignment from the subsequent
extent and width checks, even on a request failing all three. -/
theorem channel_alignment_first (h : ProfileHandle) (r : Limits) (decode : MetadataDecoder) :
    BoundChannel.bind h r decode = .error .alignment ↔
      r.alignment ≠ h.core.route.alignment ∨ alignmentOk r.alignment = false ∨
        2^64 ≤ r.alignment := by
  have iff : BoundChannel.bind h r decode = .error .alignment ↔
      checkLimitsForHandle r h.core = some .alignment := by
    unfold BoundChannel.bind
    split <;> simp_all
  rw [iff]
  simp [checkLimitsForHandle]
  grind

/-! ### Strict one-past-MAX bounds, `sampleToNativeFrame` soundness, and `SourceAccess`
protected delivery refusal proofs -/

/-- A 40-byte header whose one-past endpoint exceeds `addressMax` (`hb + 40 > addressMax`,
such as `hb = 2^64 - 40` on 64-bit) is rejected by `mapped`. -/
theorem mapped_rejects_one_past_header_overflow (r : Limits) (hb base len : Nat)
    (hOver : r.addressMax < hb + 40) : mapped r hb base len = false := by
  cases h : mapped r hb base len with
  | false => rfl
  | true =>
    have hD := mapped_disjoint r hb base len h
    omega

/-- A byte region whose one-past endpoint exceeds `addressMax` (`base + len > addressMax`) is
rejected by `mapped`. -/
theorem mapped_rejects_one_past_region_overflow (r : Limits) (hb base len : Nat)
    (hOver : r.addressMax < base + len) : mapped r hb base len = false := by
  cases h : mapped r hb base len with
  | false => rfl
  | true =>
    have hD := mapped_disjoint r hb base len h
    omega

/-- Whenever neutral `projectSample` succeeds under `profileLimits r`, `sampleToNativeFrame`
also succeeds (never failing inside `Native.acquireRecords`) and preserves every projected
field verbatim. -/
theorem sampleToNativeFrame_ok_of_projectSample (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (proj : ProjectedSample)
    (ok : projectSample (profileLimits r) s = .ok proj) :
    ∃ nf, sampleToNativeFrame r s sender status encoding writer = .ok nf ∧
      nf.base = proj.payloadBase ∧ nf.capacity = proj.capacity ∧
      nf.initialized = proj.initialized ∧ nf.generation = proj.generation ∧
      nf.exclusive = proj.exclusive ∧ nf.packet.bytes = toWireBytes proj.payloadBytes ∧
      nf.packet.present = proj.present := by
  have hS := projectSample_sound (profileLimits r) s proj ok
  have hFits : (0 + 0 ≤ proj.enclosing ∧ 0 + proj.metadataLen ≤ proj.enclosing) := by
    omega
  have hMetaLe : proj.metadataLen ≤ proj.enclosing := by omega
  have hAcq :
      UPProtocol.Wires.Native.acquireRecords proj.enclosing ⟨0, 0⟩ ⟨0, proj.metadataLen⟩
        true true =
      some (.acquired proj.enclosing ⟨0, 0⟩ ⟨0, proj.metadataLen⟩ true true rfl hFits) := by
    simp [UPProtocol.Wires.Native.acquireRecords, hMetaLe]
  refine ⟨{
      packet := ⟨toWireBytes proj.payloadBytes, sender, status, encoding, proj.present⟩
      base := proj.payloadBase
      capacity := proj.capacity
      writer := writer
      generation := proj.generation
      initialized := proj.initialized
      exclusive := proj.exclusive
      records := .acquired proj.enclosing ⟨0, 0⟩ ⟨0, proj.metadataLen⟩ true true rfl hFits
    }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [sampleToNativeFrame, ok, hAcq]

/-- Soundness of `sampleToNativeFrame`: every projected `UPProtocol.Wires.Native.Frame` has
non-zero aligned header and payload addresses, strict non-overflowing one-past-MAX header,
region, and payload ranges (`base + size ≤ addressMax`), a valid initialized prefix
(`payloadBytes.length ≤ initialized ≤ capacity`), matching pool generation, and
`exclusive = s.access.directBorrowAllowed`. -/
theorem sampleToNativeFrame_sound (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (nf : UPProtocol.Wires.Native.Frame)
    (ok : sampleToNativeFrame r s sender status encoding writer = .ok nf) :
    0 < s.frame.headerBase ∧ s.frame.headerBase + 40 ≤ r.addressMax ∧
    0 < s.frame.base ∧ s.frame.base + s.frame.region.length ≤ r.addressMax ∧
    (s.frame.headerBase + 40 ≤ s.frame.base ∨
      s.frame.base + s.frame.region.length ≤ s.frame.headerBase) ∧
    0 < nf.base ∧ nf.base % s.alignment = 0 ∧ alignmentOk s.alignment = true ∧
    nf.packet.bytes.length ≤ nf.initialized ∧ nf.initialized ≤ nf.capacity ∧
    nf.base + nf.capacity ≤ r.addressMax ∧ nf.base + nf.packet.bytes.length ≤ r.addressMax ∧
    nf.generation = s.generation ∧ nf.exclusive = s.access.directBorrowAllowed := by
  unfold sampleToNativeFrame at ok
  cases hProj : projectSample (profileLimits r) s with
  | error why => simp [hProj] at ok
  | ok proj =>
    simp only [hProj] at ok
    cases hAcq :
        UPProtocol.Wires.Native.acquireRecords proj.enclosing ⟨0, 0⟩ ⟨0, proj.metadataLen⟩
          true true with
    | none => simp [hAcq] at ok
    | some records =>
      simp only [hAcq, Except.ok.injEq] at ok
      subst ok
      have hS := projectSample_sound (profileLimits r) s proj hProj
      simp only [profileLimits] at hS
      have hAlignEq : proj.alignment = s.alignment := by
        unfold projectSample at hProj
        cases hCk : checkSample (profileLimits r) s with
        | some why => simp [hCk] at hProj
        | none =>
          simp only [hCk, Except.ok.injEq] at hProj
          cases hProj
          rfl
      have hWireLen : (toWireBytes proj.payloadBytes).length = proj.payloadBytes.length :=
        List.length_map ..
      dsimp only
      refine ⟨hS.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.1, ?_, ?_, by omega, hS.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.1, by omega,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
      · rw [← hAlignEq]; exact hS.2.2.2.2.2.2.2.1
      · rw [← hAlignEq]; exact hS.2.2.2.2.2.2.2.2.1
      · rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- Every `iceoryx2` SHM sample accepted by `sampleToNativeFrame` also passes profile physical
admission (`physical r s.frame`), enforcing nonzero metadata (`m > 0`) and the enclosing
region ceiling `M + P + A - 1`. -/
theorem sampleToNativeFrame_implies_physical (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (nf : UPProtocol.Wires.Native.Frame)
    (ok : sampleToNativeFrame r s sender status encoding writer = .ok nf) :
    ∃ t, physical r s.frame = .ok t := by
  unfold sampleToNativeFrame at ok
  cases hProj : projectSample (profileLimits r) s with
  | error _ => simp [hProj] at ok
  | ok proj =>
    unfold projectSample at hProj
    cases hCk : checkSample (profileLimits r) s with
    | some _ => simp [hCk] at hProj
    | none =>
      unfold checkSample at hCk
      cases hFrame : checkedCheck (profileLimits r) s.frame with
      | some _ => simp [hFrame] at hCk
      | none =>
        simp only [hFrame] at hCk
        cases hMap : strictMapped (profileLimits r) s.frame.headerBase s.frame.base
            s.frame.region.length with
        | false => simp [hMap] at hCk
        | true =>
          have hRawCheck : Iceoryx2.check (profileLimits r) s.frame = none := by
            unfold checkedCheck at hFrame
            split at hFrame
            · cases hFrame
            · exact hFrame
          have hLayoutOk :
              checkLayout (profileLimits r) s.frame.base s.frame.region.length
                (layout (profileLimits r).order s.frame.headerBytes) = none := by
            unfold Iceoryx2.check at hRawCheck
            dsimp only at hRawCheck
            split at hRawCheck <;> try contradiction
            split at hRawCheck <;> try contradiction
            split at hRawCheck <;> try contradiction
            exact hRawCheck
          have hBnd : bounded (profileLimits r) s.frame.base s.frame.region.length
              (layout (profileLimits r).order s.frame.headerBytes) = true := by
            unfold checkLayout at hLayoutOk
            dsimp only at hLayoutOk
            split at hLayoutOk <;> try contradiction
            split at hLayoutOk <;> try contradiction
            split at hLayoutOk <;> try contradiction
            split at hLayoutOk <;> try contradiction
            rename_i hNotBnd
            cases hb : bounded (profileLimits r) s.frame.base s.frame.region.length
                (layout (profileLimits r).order s.frame.headerBytes)
            · exfalso; exact hNotBnd (by simp [hb])
            · rfl
          have hNotOverlap :
              ¬((layout (profileLimits r).order s.frame.headerBytes).offset <
                (layout (profileLimits r).order s.frame.headerBytes).metadata) := by
            unfold checkLayout at hLayoutOk
            dsimp only at hLayoutOk
            split at hLayoutOk <;> try contradiction
            split at hLayoutOk <;> try contradiction
            split at hLayoutOk <;> try contradiction
            assumption
          rw [UInt64.lt_iff_toNat_lt] at hNotOverlap
          simp only [profileLimits] at hNotOverlap
          simp only [bounded, profileLimits, Bool.not_true, Bool.false_or,
            decide_eq_true_eq] at hBnd
          have hMetaPos : 0 < (layout r.order s.frame.headerBytes).metadata.toNat :=
            of_decide_eq_true hBnd.2.1
          have hLenPos : 0 < s.frame.region.length := by omega
          simp only [strictMapped, decide_eq_true_eq] at hMap
          simp only [profileLimits] at hMap
          have hMapped : mapped r s.frame.headerBase s.frame.base s.frame.region.length = true := by
            simp only [mapped, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
            refine ⟨⟨⟨⟨⟨⟨⟨hMap.1, hMap.2.1⟩, hMap.2.2.1⟩, hMap.2.2.2.1⟩, hLenPos⟩,
              hMap.2.2.2.2.2.1⟩, hMap.2.2.2.2.1⟩, hMap.2.2.2.2.2.2⟩
          exact ⟨⟨s.frame.region.take (layout r.order s.frame.headerBytes).metadata.toNat,
              (layout r.order s.frame.headerBytes).payload.toNat⟩,
            by simp [physical, hRawCheck, hMapped]⟩

/-- Extract the profile metadata-nonzero and enclosing-ceiling bounds from `physical`. -/
private theorem physical_profile_bounds (r : Limits) (f : Frame) (t : Metadata.Transfer)
    (hPhys : physical r f = .ok t) :
    0 < (layout r.order f.headerBytes).metadata.toNat ∧
      f.region.length ≤ r.metadata + r.payload + r.alignment - 1 := by
  unfold physical at hPhys
  cases hChk : Iceoryx2.check (profileLimits r) f with
  | some _ => simp [hChk] at hPhys
  | none =>
    have hLayoutOk :
        checkLayout (profileLimits r) f.base f.region.length
          (layout (profileLimits r).order f.headerBytes) = none := by
      unfold Iceoryx2.check at hChk
      dsimp only at hChk
      split at hChk <;> try contradiction
      split at hChk <;> try contradiction
      split at hChk <;> try contradiction
      exact hChk
    have hBnd : bounded (profileLimits r) f.base f.region.length
        (layout (profileLimits r).order f.headerBytes) = true := by
      unfold checkLayout at hLayoutOk
      dsimp only at hLayoutOk
      split at hLayoutOk <;> try contradiction
      split at hLayoutOk <;> try contradiction
      split at hLayoutOk <;> try contradiction
      split at hLayoutOk <;> try contradiction
      rename_i hNotBnd
      cases hb : bounded (profileLimits r) f.base f.region.length
          (layout (profileLimits r).order f.headerBytes)
      · exfalso; exact hNotBnd (by simp [hb])
      · rfl
    simp only [bounded, profileLimits, Bool.not_true, Bool.false_or, Option.all_some,
      decide_eq_true_eq] at hBnd
    exact ⟨of_decide_eq_true hBnd.2.1, hBnd.2.2.2.2.2.2.2.2.2.1⟩

/-- Zero-metadata samples are refused by `sampleToNativeFrame` under mandatory `profileLimits`. -/
theorem sampleToNativeFrame_rejects_zero_metadata (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer)
    (hZero : (layout r.order s.frame.headerBytes).metadata.toNat = 0) :
    ∃ why, sampleToNativeFrame r s sender status encoding writer = .error why := by
  cases h : sampleToNativeFrame r s sender status encoding writer with
  | error why => exact ⟨why, rfl⟩
  | ok nf =>
    obtain ⟨t, hPhys⟩ := sampleToNativeFrame_implies_physical r s sender status encoding writer nf h
    have hPos := (physical_profile_bounds r s.frame t hPhys).1
    omega

/-- Samples whose enclosing byte region exceeds `M + P + A - 1` are refused by
`sampleToNativeFrame` under mandatory `profileLimits`. -/
theorem sampleToNativeFrame_rejects_enclosing_overflow (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer)
    (hOver : r.metadata + r.payload + r.alignment - 1 < s.frame.region.length) :
    ∃ why, sampleToNativeFrame r s sender status encoding writer = .error why := by
  cases h : sampleToNativeFrame r s sender status encoding writer with
  | error why => exact ⟨why, rfl⟩
  | ok nf =>
    obtain ⟨t, hPhys⟩ := sampleToNativeFrame_implies_physical r s sender status encoding writer nf h
    have hLe := (physical_profile_bounds r s.frame t hPhys).2
    omega

/-- Every present `iceoryx2` SHM sample projected via `sampleToNativeFrame` satisfies neutral
`UPProtocol.Wires.Native.storageOK`. -/
theorem sampleToNativeFrame_storageOK (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (nf : UPProtocol.Wires.Native.Frame)
    (ok : sampleToNativeFrame r s sender status encoding writer = .ok nf)
    (hPres : s.present = true) :
    UPProtocol.Wires.Native.storageOK nf = true := by
  have hS := sampleToNativeFrame_sound r s sender status encoding writer nf ok
  have hNfPres : nf.packet.present = true := by
    unfold sampleToNativeFrame at ok
    cases hProj : projectSample (profileLimits r) s with
    | error _ => simp [hProj] at ok
    | ok proj =>
      simp only [hProj] at ok
      cases hAcq :
          UPProtocol.Wires.Native.acquireRecords proj.enclosing ⟨0, 0⟩ ⟨0, proj.metadataLen⟩
            true true with
      | none => simp [hAcq] at ok
      | some _ =>
        simp only [hAcq, Except.ok.injEq] at ok
        subst ok
        unfold projectSample at hProj
        cases hCk : checkSample (profileLimits r) s with
        | some _ => simp [hCk] at hProj
        | none =>
          simp only [hCk, Except.ok.injEq] at hProj
          cases hProj
          exact hPres
  simp only [UPProtocol.Wires.Native.storageOK, hNfPres, Bool.true_and, decide_eq_true_eq]
  omega

/-- Every `iceoryx2` SHM sample projected via `sampleToNativeFrame` satisfies profile
`UPProtocol.Profile.Wires.Native.payloadContained` when `ctx.sharedPayloadOffset` names the
header's payload offset and `r.addressMax < ctx.addressLimit`. -/
theorem sampleToNativeFrame_payloadContained (ctx : UPProtocol.Profile.Wires.Native.ProfileContext)
    (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (nf : UPProtocol.Wires.Native.Frame)
    (ok : sampleToNativeFrame r s sender status encoding writer = .ok nf)
    (hOff : ctx.sharedPayloadOffset = some (layout r.order s.frame.headerBytes).offset.toNat)
    (hLim : r.addressMax < ctx.addressLimit) :
    UPProtocol.Profile.Wires.Native.payloadContained ctx nf = true := by
  unfold sampleToNativeFrame at ok
  cases hProj : projectSample (profileLimits r) s with
  | error _ => simp [hProj] at ok
  | ok proj =>
    have hS := projectSample_sound (profileLimits r) s proj hProj
    simp only [profileLimits] at hS
    have hMetaOff : proj.payloadOffset = (layout r.order s.frame.headerBytes).offset.toNat ∧
        proj.payloadBase = s.frame.base + proj.payloadOffset ∧
        proj.enclosing = s.frame.region.length := by
      unfold projectSample at hProj
      cases hCk : checkSample (profileLimits r) s with
      | some _ => simp [hCk] at hProj
      | none =>
        simp only [hCk, Except.ok.injEq] at hProj
        cases hProj
        exact ⟨rfl, rfl, rfl⟩
    simp only [hProj] at ok
    cases hAcq :
        UPProtocol.Wires.Native.acquireRecords proj.enclosing ⟨0, 0⟩ ⟨0, proj.metadataLen⟩
          true true with
    | none => simp [hAcq] at ok
    | some records =>
      simp only [hAcq, Except.ok.injEq] at ok
      subst ok
      have hMetaLe : proj.metadataLen ≤ proj.enclosing := by omega
      simp [UPProtocol.Wires.Native.acquireRecords, hMetaLe] at hAcq
      obtain ⟨_, rfl⟩ := hAcq
      have hWireLen : (toWireBytes proj.payloadBytes).length = proj.payloadBytes.length :=
        List.length_map ..
      simp only [UPProtocol.Profile.Wires.Native.payloadContained,
        UPProtocol.Profile.Wires.Native.recordEnd, hOff, Option.getD_some, Bool.and_eq_true,
        decide_eq_true_eq]
      omega

/-- A `SourceAccess` sample projected via `sampleToNativeFrame` has `exclusive = false` and
refuses every direct `UPProtocol.Wires.Native.Path.direct` view. -/
theorem sampleToNativeFrame_sourceAccess_refuses_direct (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (nf : UPProtocol.Wires.Native.Frame)
    (ok : sampleToNativeFrame r s sender status encoding writer = .ok nf)
    (hSA : s.access = .sourceAccess) :
    nf.exclusive = false ∧
      ∀ (t : UPProtocol.Wires.Native.Trust) (a : UPProtocol.Wires.Native.Agreement),
        UPProtocol.Wires.Native.permitted (.direct t) a nf = false := by
  have hS := sampleToNativeFrame_sound r s sender status encoding writer nf ok
  have hExcl : nf.exclusive = false := by
    rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2, hSA]
    rfl
  exact ⟨hExcl, fun t a => by simp [UPProtocol.Wires.Native.permitted, hExcl]⟩

/-- Any header or region whose one-past address overflows `addressMax` (`headerBase + 40 >
addressMax` or `base + size > addressMax`) is refused by `sampleToNativeFrame`. -/
theorem sampleToNativeFrame_rejects_one_past_overflow (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer)
    (hOver : r.addressMax < s.frame.headerBase + 40 ∨
      r.addressMax < s.frame.base + s.frame.region.length) :
    ∃ why, sampleToNativeFrame r s sender status encoding writer = .error why := by
  have hErr : ∃ why, projectSample (profileLimits r) s = .error why := by
    rcases hOver with hHdr | hReg
    · exact projectSample_rejects_one_past_header_overflow (profileLimits r) s hHdr
    · exact projectSample_rejects_one_past_region_overflow (profileLimits r) s hReg
  obtain ⟨why, hProj⟩ := hErr
  exact ⟨why, by simp [sampleToNativeFrame, hProj]⟩

/-- Plain (unprotected) routes are always refused first with `.unprotectedRoute` (`none`)
for every copy outcome (`.torn` or `.copied`), before inspecting the snapshot. -/
theorem admitSourceAccessProtected_plain_refused
    (a : UPProtocol.Wires.Native.Agreement) (nf : UPProtocol.Wires.Native.Frame)
    (copy : SourceCopyOutcome) (now : Option Nat) (operation : Unit → Bool) :
    admitSourceAccessProtected .plain a nf copy now operation =
      ⟨.refused .unprotectedRoute none, none⟩ := rfl

/-- End-to-end `receiveSourceAccessSample`: a plain (unprotected) route on any validly
projected SHM sample always resolves with `.refused .unprotectedRoute none` for every copy
outcome. -/
theorem receiveSourceAccessSample_plain_refused (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (nf : UPProtocol.Wires.Native.Frame)
    (a : UPProtocol.Wires.Native.Agreement) (copy : SourceCopyOutcome)
    (now : Option Nat) (operation : Unit → Bool)
    (ok : sampleToNativeFrame r s sender status encoding writer = .ok nf) :
    receiveSourceAccessSample r s sender status encoding writer .plain a copy now operation =
      .ok ⟨.refused .unprotectedRoute none, none⟩ := by
  simp [receiveSourceAccessSample, ok, admitSourceAccessProtected_plain_refused]

/-- A torn `SourceAccess` copy-out never yields a `.delivered` outcome for any mode
(plain or protected), agreement, frame, clock reading, or operation predicate. -/
theorem admitSourceAccessProtected_torn_never_delivered
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (nf : UPProtocol.Wires.Native.Frame) (now : Option Nat) (operation : Unit → Bool)
    (shape : UPProtocol.Wires.Native.Shape) (img : Bytes) :
    (admitSourceAccessProtected m a nf .torn now operation).outcome ≠ .delivered shape img := by
  cases m with
  | plain => simp [admitSourceAccessProtected]
  | ingress t =>
    unfold admitSourceAccessProtected
    dsimp only
    split
    · simp
    · split <;> simp
  | reply c tie =>
    unfold admitSourceAccessProtected
    dsimp only
    split
    · simp
    · split <;> simp

/-- End-to-end `receiveSourceAccessSample`: a torn `SourceAccess` copy-out never yields a
`.delivered` outcome for any sample, limits, mode, agreement, clock reading, or operation
predicate. -/
theorem receiveSourceAccessSample_torn_never_delivered (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer)
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (now : Option Nat) (operation : Unit → Bool)
    (res : ProtectedReceiveResult) (shape : UPProtocol.Wires.Native.Shape) (img : Bytes)
    (hOk : receiveSourceAccessSample r s sender status encoding writer m a .torn now
        operation = .ok res) :
    res.outcome ≠ .delivered shape img := by
  unfold receiveSourceAccessSample at hOk
  cases hProj : sampleToNativeFrame r s sender status encoding writer with
  | error _ => simp [hProj] at hOk
  | ok nf =>
    simp only [hProj, Except.ok.injEq] at hOk
    subst hOk
    exact admitSourceAccessProtected_torn_never_delivered m a nf now operation shape img

/-- On a protected route (`m ≠ .plain`) whose projected frame passes canonical pre-copy
admission (`(Native.assess m a nf now operation).admission.isSome = true`), a torn
`SourceAccess` copy-out resolves with `SourceAccessRefusal.invalidE2eIntegrity` and wire
refusal `.wire .corrupt`. -/
theorem sourceAccess_torn_protected_precopy_refused_integrity
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (nf : UPProtocol.Wires.Native.Frame) (now : Option Nat) (operation : Unit → Bool)
    (hProt : m ≠ .plain)
    (hPre : (UPProtocol.Wires.Native.assess m a nf now operation).admission.isSome = true) :
    admitSourceAccessProtected m a nf .torn now operation =
      ⟨.refused .invalidE2eIntegrity (some (.wire .corrupt)), none⟩ := by
  cases m with
  | plain => exact absurd rfl hProt
  | ingress t =>
    simp [admitSourceAccessProtected, hPre]
  | reply c tie =>
    simp [admitSourceAccessProtected, hPre]

/-- End-to-end `receiveSourceAccessSample`: on a protected route (`m ≠ .plain`) whose validly
projected frame passes canonical pre-copy admission, a torn `SourceAccess` copy-out yields
zero delivery and resolves with `invalidE2eIntegrity` (`.wire .corrupt`). -/
theorem receiveSourceAccessSample_torn_protected_precopy_refused_integrity
    (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) (nf : UPProtocol.Wires.Native.Frame)
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (now : Option Nat) (operation : Unit → Bool)
    (ok : sampleToNativeFrame r s sender status encoding writer = .ok nf)
    (hProt : m ≠ .plain)
    (hPre : (UPProtocol.Wires.Native.assess m a nf now operation).admission.isSome = true) :
    receiveSourceAccessSample r s sender status encoding writer m a .torn now operation =
      .ok ⟨.refused .invalidE2eIntegrity (some (.wire .corrupt)), none⟩ := by
  simp [receiveSourceAccessSample, ok,
    sourceAccess_torn_protected_precopy_refused_integrity m a nf now operation hProt hPre]

/-- Refinement of `admitSourceAccessProtected` to canonical `UPProtocol.Wires.Native.assess`:
a `.delivered shape image` outcome implies the route is protected (`m ≠ .plain`), the copy
completed intact (`copy = .copied image`), the projected payload is present with matching
length (`image.length = nf.packet.bytes.length`), the verified shape is a Value
(`shape.value = true`), and canonical `Native.assess` on the staged snapshot frame succeeded
with `.ok shape` and produced the returned report. -/
theorem admitSourceAccessProtected_delivered_refines_assess
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (nf : UPProtocol.Wires.Native.Frame) (copy : SourceCopyOutcome)
    (now : Option Nat) (operation : Unit → Bool)
    (res : ProtectedReceiveResult) (shape : UPProtocol.Wires.Native.Shape) (image : Bytes)
    (hRes : admitSourceAccessProtected m a nf copy now operation = res)
    (hDel : res.outcome = .delivered shape image) :
    let nf' : UPProtocol.Wires.Native.Frame :=
      { nf with packet := { nf.packet with bytes := toWireBytes image } }
    let rep := UPProtocol.Wires.Native.assess m a nf' now operation
    m ≠ .plain ∧ copy = .copied image ∧ nf.packet.present = true ∧
      image.length = nf.packet.bytes.length ∧ shape.value = true ∧
      rep.outcome = .ok shape ∧ res.report = some rep := by
  subst hRes
  cases m with
  | plain => simp [admitSourceAccessProtected] at hDel
  | ingress t =>
    cases copy with
    | torn =>
      exact absurd hDel
        (admitSourceAccessProtected_torn_never_delivered (.ingress t) a nf now operation shape image)
    | copied snapshot =>
      unfold admitSourceAccessProtected at hDel
      dsimp only at hDel
      split at hDel
      · split at hDel
        · simp at hDel
        · split at hDel <;> simp at hDel
      · rename_i hCond
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hCond
        have hPres : nf.packet.present = true := by
          cases hp : nf.packet.present
          · exfalso; exact hCond.1 hp
          · rfl
        have hLen : snapshot.length = nf.packet.bytes.length := Decidable.of_not_not hCond.2
        dsimp only [classifyProtectedReport] at hDel
        cases hOut :
            (UPProtocol.Wires.Native.assess (.ingress t) a
              { nf with packet := { nf.packet with bytes := toWireBytes snapshot } }
              now operation).outcome with
        | error why =>
          cases why with
          | wire fault => cases fault <;> simp [hOut] at hDel
          | _ => simp [hOut] at hDel
        | ok s' =>
          cases hVal : s'.value with
          | false => simp [hOut, hVal] at hDel
          | true =>
            simp only [hOut, hVal, ↓reduceIte, ProtectedDeliveryOutcome.delivered.injEq] at hDel
            obtain ⟨rfl, rfl⟩ := hDel
            refine ⟨by simp, rfl, hPres, hLen, hVal, hOut, ?_⟩
            have hNotBad : (!nf.packet.present || snapshot.length != nf.packet.bytes.length) = false := by
              simp [hPres, hLen]
            simp [admitSourceAccessProtected, hNotBad]
  | reply c tie =>
    cases copy with
    | torn =>
      exact absurd hDel
        (admitSourceAccessProtected_torn_never_delivered (.reply c tie) a nf now operation shape image)
    | copied snapshot =>
      unfold admitSourceAccessProtected at hDel
      dsimp only at hDel
      split at hDel
      · split at hDel
        · simp at hDel
        · split at hDel <;> simp at hDel
      · rename_i hCond
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hCond
        have hPres : nf.packet.present = true := by
          cases hp : nf.packet.present
          · exfalso; exact hCond.1 hp
          · rfl
        have hLen : snapshot.length = nf.packet.bytes.length := Decidable.of_not_not hCond.2
        dsimp only [classifyProtectedReport] at hDel
        cases hOut :
            (UPProtocol.Wires.Native.assess (.reply c tie) a
              { nf with packet := { nf.packet with bytes := toWireBytes snapshot } }
              now operation).outcome with
        | error why =>
          cases why with
          | wire fault => cases fault <;> simp [hOut] at hDel
          | _ => simp [hOut] at hDel
        | ok s' =>
          cases hVal : s'.value with
          | false => simp [hOut, hVal] at hDel
          | true =>
            simp only [hOut, hVal, ↓reduceIte, ProtectedDeliveryOutcome.delivered.injEq] at hDel
            obtain ⟨rfl, rfl⟩ := hDel
            refine ⟨by simp, rfl, hPres, hLen, hVal, hOut, ?_⟩
            have hNotBad : (!nf.packet.present || snapshot.length != nf.packet.bytes.length) = false := by
              simp [hPres, hLen]
            simp [admitSourceAccessProtected, hNotBad]

/-- End-to-end refinement of `receiveSourceAccessSample`: a `.delivered shape image` outcome
implies `sampleToNativeFrame` succeeded with some `nf` (which also passes `physical r s.frame`),
the route is protected (`m ≠ .plain`), `copy = .copied image`, `nf.packet.present = true`,
`image.length = nf.packet.bytes.length`, `shape.value = true`, and canonical
`UPProtocol.Wires.Native.assess` on the staged snapshot frame returned `rep` with
`rep.outcome = .ok shape` and `res.report = some rep`. -/
theorem receiveSourceAccessSample_delivered_refines_assess
    (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer)
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (copy : SourceCopyOutcome) (now : Option Nat) (operation : Unit → Bool)
    (res : ProtectedReceiveResult) (shape : UPProtocol.Wires.Native.Shape) (image : Bytes)
    (hOk : receiveSourceAccessSample r s sender status encoding writer m a copy now
        operation = .ok res)
    (hDel : res.outcome = .delivered shape image) :
    ∃ nf, sampleToNativeFrame r s sender status encoding writer = .ok nf ∧
      (∃ t, physical r s.frame = .ok t) ∧
      m ≠ .plain ∧ copy = .copied image ∧ nf.packet.present = true ∧
      image.length = nf.packet.bytes.length ∧ shape.value = true ∧
      let nf' : UPProtocol.Wires.Native.Frame :=
        { nf with packet := { nf.packet with bytes := toWireBytes image } }
      let rep := UPProtocol.Wires.Native.assess m a nf' now operation
      rep.outcome = .ok shape ∧ res.report = some rep := by
  unfold receiveSourceAccessSample at hOk
  cases hProj : sampleToNativeFrame r s sender status encoding writer with
  | error _ => simp [hProj] at hOk
  | ok nf =>
    simp only [hProj, Except.ok.injEq] at hOk
    have hPhys := sampleToNativeFrame_implies_physical r s sender status encoding writer nf hProj
    have hRef := admitSourceAccessProtected_delivered_refines_assess m a nf copy now operation
      res shape image hOk hDel
    exact ⟨nf, rfl, hPhys, hRef⟩

/-- Any verified non-Value shape (`shape.value = false`, such as a header-only `failed`,
`finalControl`, or `advisoryControl` reply) resolves as `.headerOnly shape` with no Value
image and preserves the canonical report. -/
theorem admitSourceAccessProtected_nonValue_headerOnly
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (nf : UPProtocol.Wires.Native.Frame) (snapshot : Bytes)
    (now : Option Nat) (operation : Unit → Bool)
    (shape : UPProtocol.Wires.Native.Shape)
    (hProt : m ≠ .plain) (hPres : nf.packet.present = true)
    (hLen : snapshot.length = nf.packet.bytes.length)
    (hOut : (UPProtocol.Wires.Native.assess m a
        { nf with packet := { nf.packet with bytes := toWireBytes snapshot } }
        now operation).outcome = .ok shape)
    (hNonVal : shape.value = false) :
    (admitSourceAccessProtected m a nf (.copied snapshot) now operation).outcome =
      .headerOnly shape := by
  have hNotBad : (!nf.packet.present || snapshot.length != nf.packet.bytes.length) = false := by
    simp [hPres, hLen]
  cases m with
  | plain => exact absurd rfl hProt
  | ingress t =>
    simp [admitSourceAccessProtected, classifyProtectedReport, hNotBad, hOut, hNonVal]
  | reply c tie =>
    simp [admitSourceAccessProtected, classifyProtectedReport, hNotBad, hOut, hNonVal]

/-- On a protected route (`m ≠ .plain`), an intact copy-out snapshot matching the present
projected extent whose canonical `Native.assess` fails with `.wire .corrupt` (E2E CRC or
framing failure) resolves with `SourceAccessRefusal.invalidE2eIntegrity` (`.wire .corrupt`). -/
theorem sourceAccess_corrupt_snapshot_refused_integrity
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (nf : UPProtocol.Wires.Native.Frame) (snapshot : Bytes)
    (now : Option Nat) (operation : Unit → Bool)
    (hProt : m ≠ .plain) (hPres : nf.packet.present = true)
    (hLen : snapshot.length = nf.packet.bytes.length)
    (hCorrupt : (UPProtocol.Wires.Native.assess m a
        { nf with packet := { nf.packet with bytes := toWireBytes snapshot } }
        now operation).outcome = .error (.wire .corrupt)) :
    (admitSourceAccessProtected m a nf (.copied snapshot) now operation).outcome =
      .refused .invalidE2eIntegrity (some (.wire .corrupt)) := by
  have hNotBad : (!nf.packet.present || snapshot.length != nf.packet.bytes.length) = false := by
    simp [hPres, hLen]
  cases m with
  | plain => exact absurd rfl hProt
  | ingress t =>
    simp [admitSourceAccessProtected, classifyProtectedReport, hNotBad, hCorrupt]
  | reply c tie =>
    simp [admitSourceAccessProtected, classifyProtectedReport, hNotBad, hCorrupt]

end UPProtocol.Profile.Transport.Iceoryx2
