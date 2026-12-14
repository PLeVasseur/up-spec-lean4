import UPProtocol.Spec.Profile.Transport.Iceoryx2

/-!
# Profile iceoryx2 transmit ownership, layout binding, self-admission and wipe-before-return proofs

Proves:
* Preflight vs executed submission separation (`uninitialized_cannot_publish`) and
  unconditional writer consumption, untouched post-submit frame bytes, and no post-submit
  wipe across every executed `publishTransmit` outcome — `.ok`, `.unavailable` (`linkDown`),
  and `.unknown` (`ackLost`) (`published_consumes_writer`,
  `publish_linkDown_returns_slot_without_wipe`, `publish_ackLost_withholds_until_drained`).
* Direction, sender-minimum, fixed metadata format, and bound codec round-trip checking
  (`grantTransmit_rejects_non_sender`, `writeTransmit_rejects_wrong_format`,
  `writeTransmit_rejects_short_payload_under_floor`,
  `writeTransmit_rejects_bad_codec_roundtrip`, `published_frame_self_admits` with NO
  independent decoder-agreement hypothesis).
* Token byte-span content verification and codec-indexed encoding witness closure
  (`writeTransmit_rejects_bad_token_span`, `e03_forged_token_rejected_witness_accepted`,
  `e03_r03_direction_floor_and_codec_regressions`).
* Direct `receive` limits-to-handle pairing (`receive_rejects_mismatched_alignment`,
  `receive_requires_matching_limits`, `p04_mismatched_alignment_refused`).
* Grant-fixed layout geometry and unsent wipe-before-return with physical observation
  separation (`grant_fixes_layout_in_write`, `unsent_return_wipes_region`,
  `tokens_indistinguishable_after_return`).

## Main theorems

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
-/

namespace UPProtocol.Profile.Transport.Iceoryx2

open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Iceoryx2

/-- A transmit state that has not reached `.initialized` fails preflight cleanly without
invoking `ZeroCopy.submit`. -/
theorem uninitialized_cannot_publish {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (hne : st.phase ≠ .initialized) :
    publishTransmit st ev = .error .notInitialized := by
  have hbf : (st.phase == .initialized) = false := beq_false_of_ne hne
  simp [publishTransmit, hbf]

/-- A non-sender profile handle (`!ph.direction.hasSender`, e.g. `.receive`) is rejected at
`grantTransmit` with `.failedPrecondition` before acquiring any pool slot. -/
theorem grantTransmit_rejects_non_sender (ph : ProfileHandle) (decode : MetadataDecoder)
    (p : ZeroCopy.Pool) (r : Limits) (headerBase base metaLen requested : Nat)
    (attrs : Message) (hNoSend : ph.direction.hasSender = false) :
    grantTransmit ph decode p r headerBase base metaLen requested attrs =
      .error .failedPrecondition := by
  simp [grantTransmit, hNoSend]

private theorem ucode_beq_false_of_ne {a b : UCode} (hne : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | exact absurd rfl hne | rfl

private theorem ucode_ok_beq : (UCode.ok == UCode.ok) = true := rfl

private theorem lookup_ne_writer_of_cell (h : Handle) (p : ZeroCopy.Pool) (k : Key)
    (c : ZeroCopy.Cell) (hc : p.cells[k.index]? = some c)
    (hNoW : ∀ w, c.owner ≠ .writer w) :
    ∀ w, ZeroCopy.lookup h p k ≠ some (.writer w) := by
  intro w hLook
  unfold ZeroCopy.lookup at hLook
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
    (hLook : ZeroCopy.lookup h p k = some c) : k.index < p.cells.length := by
  unfold ZeroCopy.lookup at hLook
  simp only [Bind.bind, Option.bind, guard, pure] at hLook
  cases hCond : (p.bound == (h.route, h.capability) && k.route == h.route.number) with
  | false => simp [hCond] at hLook
  | true =>
    simp only [hCond, ↓reduceIte] at hLook
    cases hc : p.cells[k.index]? with
    | none => simp [hc] at hLook
    | some _ => exact (List.getElem?_eq_some_iff.mp hc).1

private theorem giveBack_getD_not_writer (h : Handle) (p : ZeroCopy.Pool) (k : Key) :
    ∀ w, ZeroCopy.lookup h ((ZeroCopy.giveBack h p k).getD p) k ≠ some (.writer w) := by
  cases hLook : ZeroCopy.lookup h p k with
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
    ∀ w, ZeroCopy.lookup h p' k ≠ some (.writer w) := by
  unfold ZeroCopy.submit at hs
  cases hCl : p.port.closed with
  | true =>
    simp only [hCl, ↓reduceIte, Prod.mk.injEq] at hs
    rw [← hs.2]
    exact giveBack_getD_not_writer h p k
  | false =>
    simp only [hCl, Bool.false_eq_true, ↓reduceIte, hBound, bne_self_eq_false] at hs
    cases hLook : ZeroCopy.lookup h p k with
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
blocks any subsequent `ZeroCopy.edit`, `ZeroCopy.giveBack`, `returnUnsent` (never wiping
after submission), and second `publishTransmit`, and accurately reports ticket exposure. -/
theorem published_consumes_writer {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (ev : Signal) (out : SubmitOutcome ph decode)
    (ok : publishTransmit st ev = .ok out) :
    (out.code = .ok → out.state.phase = .published) ∧
    (out.code ≠ .ok → out.state.phase = .submitFailed out.code out.exposed) ∧
    out.frame.region = st.region ∧ out.frame.region.length = st.regionLen ∧
    out.state.region = st.region ∧
    out.exposed = out.state.pool.port.tickets.any (·.key == out.state.grantKey) ∧
    (∀ op, ZeroCopy.edit ph.core out.state.pool out.state.grantKey op = none) ∧
    ZeroCopy.giveBack ph.core out.state.pool out.state.grantKey = none ∧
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
                by_cases h6 : (!(Metadata.checkDecodedFor .sendOnly ph.core.route dec
                    st.currentPayloadLen ph.senderMin).isOk ||
                    !ph.acceptsSend
                      { dec.attributes with
                        payload := if dec.present == some true then
                          some ((st.region.drop st.payloadOffset).take st.currentPayloadLen)
                        else none }) = true
                · simp only [h6, ↓reduceIte] at ok; cases ok
                · simp only [h6, Bool.false_eq_true, ↓reduceIte] at ok
                  cases hs : ZeroCopy.submit ph.core st.pool st.grantKey
                      ph.core.route.number ev with
                  | mk code p' =>
                    simp only [hs, Except.ok.injEq] at ok
                    subst ok
                    simp only [Bool.and_eq_true, beq_iff_eq] at h3 h4
                    have hNoW := submit_any_not_writer ph.core st.pool p' st.grantKey
                      ph.core.route.number ev code h3.2 hs
                    refine ⟨?_, ?_, h4.1, h4.2, rfl, rfl, ?_, ?_, ?_, ?_⟩
                    · intro hOk
                      dsimp only at hOk
                      subst hOk
                      simp [ucode_ok_beq]
                    · intro hNe
                      have hbf := ucode_beq_false_of_ne hNe
                      simp [hbf]
                    · intro op
                      unfold ZeroCopy.edit
                      simp only [Bind.bind, Option.bind, guard, pure]
                      split
                      · cases hl : ZeroCopy.lookup ph.core p' st.grantKey with
                        | none => rfl
                        | some c =>
                          cases c with
                          | free => rfl
                          | shared _ => rfl
                          | writer w => exact absurd hl (hNoW w)
                      · rfl
                    · unfold ZeroCopy.giveBack
                      cases hl : ZeroCopy.lookup ph.core p' st.grantKey with
                      | none => simp
                      | some c =>
                        cases c with
                        | free => simp
                        | shared _ => simp
                        | writer w => exact absurd hl (hNoW w)
                    · by_cases hOk : code = .ok
                      · subst hOk; simp [ucode_ok_beq, returnUnsent]
                      · have hbf := ucode_beq_false_of_ne hOk
                        simp [hbf, returnUnsent]
                    · intro ev'
                      by_cases hOk : code = .ok
                      · subst hOk; simp [ucode_ok_beq, publishTransmit]
                      · have hbf := ucode_beq_false_of_ne hOk
                        simp [hbf, publishTransmit]

/-- Pre-exposure `linkDown` submission (P01 / C2): `publishTransmit` preserves
`.unavailable`, `exposed = false`, untouched frame bytes (never wiped after submission),
and the successor pool with the slot returned once and immediately re-grantable. -/
theorem publish_linkDown_returns_slot_without_wipe :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 11, source := src, storage := .zeroCopy, wire := .serialized,
        encoding := 1, maxBytes := 32, alignment := 8, slots := 1, depth := 2,
        receivers := [1], fixed := true, zeroLength := true }
    let cp : Capability :=
      { storage := .zeroCopy, maxBytes := 64, alignment := 16, slots := 2,
        zeroLength := true, backingBytes := 1024 }
    let lim : Limits := { order := .littleEndian, alignment := 8, metadata := 16, payload := 32 }
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let msg : Message :=
      { id := id, source := src, kind := .publish, encoding := some 1, payload := some [9, 8] }
    let dec : Metadata.Decoded :=
      { format := 0, attributes := { msg with payload := none }, present := some true }
    let codec : MetadataDecoder := fun bs => if bs == [1, 2, 3, 4] then some dec else none
    (match admitProfileRoute .sendOnly rt cp with
     | none => false
     | some ph =>
       match ZeroCopy.initial ph.core with
       | none => false
       | some p0 =>
         match grantTransmit ph codec p0 lim 64 128 4 2 msg with
         | .error _ => false
         | .ok st0 =>
           match writeTransmit st0 dec [1, 2, 3, 4] [9, 8] none with
           | none => false
           | some st1 =>
             match publishTransmit st1 .linkDown with
             | .error _ => false
             | .ok out =>
               out.code == .unavailable &&
               out.exposed == false &&
               out.state.phase == .submitFailed .unavailable false &&
               out.state.region == st1.region &&
               out.state.pool.returns == st1.pool.returns + 1 &&
               (returnUnsent out.state).isNone &&
               (ZeroCopy.grant ph.core out.state.pool 2 msg).isOk) = true := by
  decide +kernel

/-- Post-exposure `ackLost` submission (P01 / C2): `publishTransmit` preserves `.unknown`,
`exposed = true`, untouched frame bytes, and the successor pool pinning the slot until
the receiver dequeues, drops, and completes physical return (`grant` returns
`.resourceExhausted` throughout queued, held, and pending-return phases, and succeeds only
after physical completion). -/
theorem publish_ackLost_withholds_until_drained :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 11, source := src, storage := .zeroCopy, wire := .serialized,
        encoding := 1, maxBytes := 32, alignment := 8, slots := 1, depth := 2,
        receivers := [1], fixed := true, zeroLength := true }
    let cp : Capability :=
      { storage := .zeroCopy, maxBytes := 64, alignment := 16, slots := 2,
        zeroLength := true, backingBytes := 1024 }
    let lim : Limits := { order := .littleEndian, alignment := 8, metadata := 16, payload := 32 }
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let msg : Message :=
      { id := id, source := src, kind := .publish, encoding := some 1, payload := some [9, 8] }
    let dec : Metadata.Decoded :=
      { format := 0, attributes := { msg with payload := none }, present := some true }
    let codec : MetadataDecoder := fun bs => if bs == [1, 2, 3, 4] then some dec else none
    (match admitProfileRoute .sendOnly rt cp with
     | none => false
     | some ph =>
       let h := ph.core
       let isExhausted (p : ZeroCopy.Pool) : Bool :=
         match ZeroCopy.grant h p 2 msg with
         | .error .resourceExhausted => true
         | _ => false
       match ZeroCopy.initial h with
       | none => false
       | some p0 =>
         match grantTransmit ph codec p0 lim 64 128 4 2 msg with
         | .error _ => false
         | .ok st0 =>
           match writeTransmit st0 dec [1, 2, 3, 4] [9, 8] none with
           | none => false
           | some st1 =>
             match publishTransmit st1 .ackLost with
             | .error _ => false
             | .ok out =>
               let p1 := out.state.pool
               let k := st1.grantKey
               let tk : Ticket := ⟨k, 1⟩
               let blockedQueued := isExhausted p1
               let p2 := ZeroCopy.advance h p1 (.receive 1 false .normal)
               let blockedHeld := isExhausted p2
               let p3 := ZeroCopy.advance h p2 (.drop tk)
               let blockedPending := isExhausted p3
               let p4 := ZeroCopy.advance h p3 (.complete tk)
               let regrantedAfterComplete := (ZeroCopy.grant h p4 2 msg).isOk
               out.code == .unknown &&
               out.exposed == true &&
               out.state.phase == .submitFailed .unknown true &&
               out.state.region == st1.region &&
               (returnUnsent out.state).isNone &&
               blockedQueued && blockedHeld && blockedPending &&
               p4.returns == st1.pool.returns + 1 && regrantedAfterComplete) = true := by
  decide +kernel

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

/-- Concrete E03 closure: a record declaring token `"abc"` with a 1-byte zero metadata
slice and empty span `(1, 0)` is rejected by `writeTransmit`, whereas a codec-indexed
`MetadataEncodingWitness` carrying the genuine prefixed bytes `[0, 0x61, 0x62, 0x63]` with
token span `(1, 3)` is accepted by `writeTransmitWithWitness`. -/
theorem e03_forged_token_rejected_witness_accepted :
    let badRejected : Bool :=
      match ZeroCopy.initial e03SendHandle.core with
      | none => false
      | some p0 =>
        match grantTransmit e03SendHandle e03PrefixedDecoder p0 e03Limits 64 128 1 2
            e03RequestMsg with
        | .error _ => false
        | .ok st0 => (writeTransmit st0 e03Decoded [0] [9, 8] (some (1, 0))).isNone
    let goodAccepted : Bool :=
      match ZeroCopy.initial e03SendHandle.core with
      | none => false
      | some p0 =>
        match grantTransmit e03SendHandle e03PrefixedDecoder p0 e03Limits 64 128 4 2
            e03RequestMsg with
        | .error _ => false
        | .ok st0 =>
          (writeTransmitWithWitness st0 e03PrefixedWitness [9, 8]).isSome
    badRejected = true ∧ goodAccepted = true := by
  decide +kernel

/-- R03 regressions on the E03 route:
1. A receive-only handle is refused at `grantTransmit` with `.failedPrecondition`.
2. A send-only handle with `senderMin = some 8` refuses a 2-byte payload `[9, 8]` even with
   valid prefixed metadata.
3. Under `e03PrefixedDecoder` (requiring `[0, 97, 98, 99]`), unprefixed `[97, 98, 99]` is
   refused at `writeTransmit` even though the token span `(0, 3)` matches `"abc"`.
4. With valid prefixed metadata `[0, 97, 98, 99]` via `e03PrefixedWitness`, write, publish,
   and `BoundChannel.receive` all succeed; a different decoder refuses the emitted frame. -/
theorem e03_r03_direction_floor_and_codec_regressions :
    let recvRejected : Bool :=
      match e03CheckedHandle .receive with
      | none => false
      | some ph =>
        match ZeroCopy.initial ph.core with
        | none => false
        | some p0 =>
          match grantTransmit ph e03PrefixedDecoder p0 e03Limits 64 128 4 2 e03RequestMsg with
          | .error .failedPrecondition => true
          | _ => false
    let floor8Rejected : Bool :=
      match e03CheckedHandle .sendOnly (some 8) with
      | none => false
      | some ph =>
        match ZeroCopy.initial ph.core with
        | none => false
        | some p0 =>
          match grantTransmit ph e03PrefixedDecoder p0 e03Limits 64 128 4 2 e03RequestMsg with
          | .error _ => false
          | .ok st0 =>
            (writeTransmit st0 e03Decoded [0, 0x61, 0x62, 0x63] [9, 8] (some (1, 3))).isNone
    let badPrefixRejected : Bool :=
      match ZeroCopy.initial e03SendHandle.core with
      | none => false
      | some p0 =>
        match grantTransmit e03SendHandle e03PrefixedDecoder p0 e03Limits 64 128 3 2
            e03RequestMsg with
        | .error _ => false
        | .ok st0 =>
          (writeTransmit st0 e03Decoded [0x61, 0x62, 0x63] [9, 8] (some (0, 3))).isNone
    let goodPublishAndSelfAdmit : Bool :=
      let ch := e03CheckedChannel
      match ZeroCopy.initial ch.handle with
      | none => false
      | some p0 =>
        match ch.grantTransmit p0 64 128 4 2 e03RequestMsg with
        | .error _ => false
        | .ok st0 =>
          match ch.writeTransmitWithWitness st0 e03PrefixedWitness [9, 8] with
          | none => false
          | some st1 =>
            match ch.publishTransmit st1 with
            | .error _ => false
            | .ok out =>
              let wrongCodec : MetadataDecoder :=
                fun bs => if bs == [1, 0x61, 0x62, 0x63] then some e03Decoded else none
              let recvOk : Bool :=
                match ch.receive out.frame with
                | .ok m => m == e03RequestMsg
                | .error _ => false
              let wrongRefused : Bool :=
                match Iceoryx2.receive ch.limits ch.handle wrongCodec out.frame with
                | .error (.element .decode) => true
                | _ => false
              out.code == .ok && recvOk && wrongRefused
    recvRejected = true ∧ floor8Rejected = true ∧
    badPrefixRejected = true ∧ goodPublishAndSelfAdmit = true := by
  decide +kernel

/-- Direct `receive` refuses any call whose physical `r.alignment` disagrees with
`h.route.alignment` (closes P04). -/
theorem receive_rejects_mismatched_alignment (r : Limits) (h : Handle)
    (decode : MetadataDecoder) (f : Frame) (hMis : r.alignment ≠ h.route.alignment) :
    receive r h decode f = .error (.binding .alignment) := by
  have hne : (r.alignment != h.route.alignment) = true := bne_iff_ne.mpr hMis
  simp [receive, checkLimitsForHandle, hne]

/-- Any successful `receive` proves that `r` matched `h`'s alignment, payload bound, and
positive metadata limit. -/
theorem receive_requires_matching_limits (r : Limits) (h : Handle)
    (decode : MetadataDecoder) (f : Frame) (m : Message)
    (ok : receive r h decode f = .ok m) :
    r.alignment = h.route.alignment ∧ r.payload = h.route.maxBytes ∧ 0 < r.metadata := by
  unfold receive at ok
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

/-- Concrete P04 closure: supplying `alignment = 1` to direct `receive` on a handle
declaring `alignment = 8` with payload address `65` is rejected with
`.error (.binding .alignment)`. -/
theorem p04_mismatched_alignment_refused :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 12, source := src, storage := .zeroCopy, wire := .serialized,
        encoding := 1, maxBytes := 32, alignment := 8, zeroLength := true }
    let cp : Capability :=
      { storage := .zeroCopy, maxBytes := 64, alignment := 16, zeroLength := true,
        backingBytes := 1024 }
    let h : Handle := ⟨rt, cp, by decide⟩
    let badLim : Limits := { order := .littleEndian, alignment := 1, metadata := 16, payload := 32 }
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let msg : Message := { id := id, source := src, kind := .publish, encoding := some 1 }
    let dec : Metadata.Decoded := { format := 0, attributes := msg, present := some true }
    let hdr : Bytes := Iceoryx2.header .littleEndian ⟨1, 1, 2, 1⟩
    let frm : Frame := { headerBase := 8, headerBytes := hdr, base := 64, region := [1, 9, 8] }
    receive badLim h (fun _ => some dec) frm = .error (.binding .alignment) := by
  exact receive_rejects_mismatched_alignment _ _ _ _ (by decide)

private theorem field_of_slice (order : Endian) (bs : Bytes) (off : Nat) (x : UInt64)
    (hSlice : (bs.drop off).take 8 = Iceoryx2.word order x) :
    Iceoryx2.field order bs off = x := by
  unfold Iceoryx2.field
  rw [hSlice]
  apply UInt64.toNat_inj.mp
  have hx : x.toNat < 2^64 := x.toBitVec.isLt
  cases order <;>
    simp [Iceoryx2.word, little, List.range, List.range.loop,
      UInt64.toNat_add, UInt64.toNat_mul] <;>
    omega

private theorem layout_header_roundtrip (order : Endian) (hdr : Layout) :
    Iceoryx2.layout order (Iceoryx2.header order hdr) = hdr := by
  have hw (x : UInt64) : (Iceoryx2.word order x).length = 8 := by
    cases order <;> simp [Iceoryx2.word, little]
  have h8 : Iceoryx2.field order (Iceoryx2.header order hdr) 8 = hdr.metadata := by
    apply field_of_slice
    simp [Iceoryx2.header, hw]
  have h16 : Iceoryx2.field order (Iceoryx2.header order hdr) 16 = hdr.offset := by
    apply field_of_slice
    simp [Iceoryx2.header, hw]
  have h24 : Iceoryx2.field order (Iceoryx2.header order hdr) 24 = hdr.payload := by
    apply field_of_slice
    simp [Iceoryx2.header, hw, List.drop_append, List.drop_eq_nil_of_le]
  have h32 : Iceoryx2.field order (Iceoryx2.header order hdr) 32 = hdr.alignment := by
    apply field_of_slice
    simp [Iceoryx2.header, hw, List.drop_append, List.drop_eq_nil_of_le, List.take_of_length_le]
  cases hdr
  simp [Iceoryx2.layout, h8, h16, h24, h32]

private theorem profileLimits_idempotent (r : Limits) :
    profileLimits (profileLimits r) = profileLimits r := by
  rfl

private theorem compatibleFor_send_to_receive (r : Route) (d : Metadata.Decoded) (n : Nat)
    (sm : Option Nat) (hSend : Metadata.compatibleFor .sendOnly r d n sm = true) :
    Metadata.compatibleFor .receive r d n none = true := by
  unfold Metadata.compatibleFor at hSend ⊢
  cases he : r.effectiveExtents with
  | bounded =>
    cases hw : r.wire with
    | serialized =>
      simp only [he, hw, Metadata.routeMinimum, Metadata.wireMinimum, Metadata.receiveMinimum,
        Metadata.sendMinimum, Metadata.Direction.hasReceiver, ↓reduceIte, Bool.false_eq_true,
        Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hSend ⊢
      exact ⟨⟨⟨⟨hSend.1.1.1.1, hSend.1.1.1.2⟩, hSend.1.1.2⟩, hSend.1.2⟩,
        Or.inr (Nat.zero_le n)⟩
    | native id size align =>
      simpa [he, hw, Metadata.routeMinimum, Metadata.wireMinimum, Metadata.receiveMinimum,
        Metadata.sendMinimum, Metadata.Direction.hasReceiver] using hSend
  | single exact =>
    simpa [he, Metadata.routeMinimum] using hSend
  | dual lo hi =>
    simpa [he, Metadata.routeMinimum] using hSend

/-- Self-admission of an emitted frame (`02:T06` / R03): any frame written by `writeTransmit`
from a `grantTransmit` state and submitted by `publishTransmit` self-admits through
`receive` under matching limits and the state's bound `decode` with NO independent
decoder-agreement hypothesis, recovering the exact attributes and payload slice. -/
theorem published_frame_self_admits (ph : ProfileHandle) (decode : MetadataDecoder)
    (p0 : ZeroCopy.Pool) (r : Limits)
    (headerBase base metaLen requested : Nat) (attrs : Message)
    (st0 st1 : TransmitState ph decode) (dec : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tok : Option (Nat × Nat))
    (ev : Signal) (out : SubmitOutcome ph decode)
    (hGrant : grantTransmit ph decode p0 r headerBase base metaLen requested attrs = .ok st0)
    (hWrite : writeTransmit st0 dec metaBytes payloadBytes tok = some st1)
    (hPub : publishTransmit st1 ev = .ok out) :
    receive st0.limits ph.core decode out.frame =
      .ok { dec.attributes with payload := dec.attributes.encoding.map fun _ => payloadBytes } := by
  have hGrantFacts :
      st0.limits = profileLimits r ∧
      checkLimitsForHandle st0.limits ph.core = none ∧
      st0.metaLen ≤ st0.payloadOffset ∧
      st0.metaLen < 2^64 ∧
      st0.payloadOffset < 2^64 ∧
      st0.initialPayloadLen < 2^64 ∧
      st0.currentPayloadLen = st0.initialPayloadLen := by
    unfold grantTransmit at hGrant
    by_cases hDir : (!ph.direction.hasSender) = true
    · simp only [hDir, ↓reduceIte] at hGrant; cases hGrant
    · simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hGrant
      cases hLim : checkLimitsForHandle (profileLimits r) ph.core with
      | some _ => simp [hLim] at hGrant
      | none =>
        simp only [hLim, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hGrant
        split at hGrant; · cases hGrant
        split at hGrant; · cases hGrant
        split at hGrant; · cases hGrant
        split at hGrant; · cases hGrant
        rename_i _ _ hBounds _
        cases hg : ZeroCopy.grant ph.core p0 requested attrs with
        | error _ => simp [hg] at hGrant
        | ok kp =>
          simp only [hg, Except.ok.injEq] at hGrant
          subst hGrant
          have hOffLt : metaLen + ((profileLimits r).alignment -
              (base + metaLen) % (profileLimits r).alignment) %
                (profileLimits r).alignment < 2^64 := by
            by_cases hlt : metaLen + ((profileLimits r).alignment -
                (base + metaLen) % (profileLimits r).alignment) % (profileLimits r).alignment < 2^64
            · exact hlt
            · have hb : decide (metaLen + ((profileLimits r).alignment -
                  (base + metaLen) % (profileLimits r).alignment) %
                    (profileLimits r).alignment ≥ 2^64) = true :=
                decide_eq_true (Nat.le_of_not_lt hlt)
              simp [hb] at hBounds
          have hReqLt : requested < 2^64 := by
            by_cases hlt : requested < 2^64
            · exact hlt
            · have hb : decide (requested ≥ 2^64) = true :=
                decide_eq_true (Nat.le_of_not_lt hlt)
              simp [hb] at hBounds
          refine ⟨rfl, hLim, Nat.le_add_right _ _,
            Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hOffLt, hOffLt, hReqLt, rfl⟩
  obtain ⟨hLimEq, hLimMatch, hMetaLeOff, hMetaLt, hOffLt, hReqLt, hCurEq⟩ := hGrantFacts
  have hWriteFacts :
      st1.limits = st0.limits ∧
      st1.frame = some
        { headerBase := st0.headerBase
          headerBytes := Iceoryx2.header st0.limits.order
            ⟨UInt64.ofNat st0.metaLen, UInt64.ofNat st0.payloadOffset,
             UInt64.ofNat payloadBytes.length, UInt64.ofNat st0.alignment⟩
          base := st0.base
          region := metaBytes ++ List.replicate (st0.payloadOffset - st0.metaLen) 0 ++
            payloadBytes ++
            List.replicate (st0.regionLen - (st0.payloadOffset + payloadBytes.length)) 0 } ∧
      metaBytes.length = st0.metaLen ∧
      decode metaBytes = some dec ∧
      payloadBytes.length < 2^64 ∧
      (Metadata.checkDecodedFor .sendOnly ph.core.route dec payloadBytes.length
        ph.senderMin).isOk = true ∧
      Iceoryx2.check st0.limits
        { headerBase := st0.headerBase
          headerBytes := Iceoryx2.header st0.limits.order
            ⟨UInt64.ofNat st0.metaLen, UInt64.ofNat st0.payloadOffset,
             UInt64.ofNat payloadBytes.length, UInt64.ofNat st0.alignment⟩
          base := st0.base
          region := metaBytes ++ List.replicate (st0.payloadOffset - st0.metaLen) 0 ++
            payloadBytes ++
            List.replicate (st0.regionLen -
              (st0.payloadOffset + payloadBytes.length)) 0 } = none := by
    unfold writeTransmit at hWrite
    by_cases h1 : (!ph.direction.hasSender) = true
    · simp only [h1, ↓reduceIte] at hWrite; cases hWrite
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hWrite
      by_cases h2 : (st0.phase != .granted) = true
      · simp only [h2, ↓reduceIte] at hWrite; cases hWrite
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hWrite
        by_cases h3 : (!(st0.grantKey.route == ph.core.route.number &&
            st0.pool.bound == (ph.core.route, ph.core.capability))) = true
        · simp only [h3, ↓reduceIte] at hWrite; cases hWrite
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hWrite
          by_cases hML : metaBytes.length = st0.metaLen
          · simp only [hML, ↓reduceDIte] at hWrite
            by_cases h4 : (dec.attributes != st0.grantAttrs) = true
            · simp only [h4, ↓reduceIte] at hWrite; cases hWrite
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hWrite
              by_cases h5 : (!tokenBytesValid dec metaBytes tok) = true
              · simp only [h5, ↓reduceIte] at hWrite; cases hWrite
              · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hWrite
                by_cases hDec : decode metaBytes = some dec
                · simp only [hDec, ↓reduceDIte] at hWrite
                  cases hDecOk : (Metadata.checkDecodedFor .sendOnly ph.core.route dec
                      payloadBytes.length ph.senderMin).isOk with
                  | false => simp only [hDecOk, Bool.not_false, ↓reduceIte] at hWrite; cases hWrite
                  | true =>
                    simp only [hDecOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWrite
                    by_cases hAcc : (!ph.acceptsSend
                        { dec.attributes with
                          payload := if dec.present == some true then some payloadBytes
                                     else none }) = true
                    · simp only [hAcc, ↓reduceIte] at hWrite; cases hWrite
                    · simp only [hAcc, Bool.false_eq_true, ↓reduceIte] at hWrite
                      cases hPres : payloadPresentOk ph.core.route st0.initialPayloadLen
                          st0.currentPayloadLen dec.present payloadBytes with
                      | false =>
                        simp only [hPres, Bool.not_false, ↓reduceIte] at hWrite; cases hWrite
                      | true =>
                        simp only [hPres, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWrite
                        have hPL : payloadBytes.length < 2^64 := by
                          unfold payloadPresentOk at hPres
                          cases hp : dec.present with
                          | none => simp [hp] at hPres
                          | some b =>
                            cases b with
                            | false =>
                              have hEmpty : payloadBytes.isEmpty = true := by simpa [hp] using hPres
                              have : payloadBytes = [] := List.isEmpty_iff.mp hEmpty
                              subst this; decide
                            | true =>
                              simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hPres
                              omega
                        by_cases hFL : ((metaBytes ++
                            List.replicate (st0.payloadOffset - st0.metaLen) 0 ++
                            payloadBytes ++
                            List.replicate (st0.regionLen -
                              (st0.payloadOffset + payloadBytes.length)) 0).length !=
                            st0.regionLen) = true
                        · simp only [hFL, ↓reduceIte] at hWrite; cases hWrite
                        · simp only [hFL, Bool.false_eq_true, ↓reduceIte] at hWrite
                          cases hck : Iceoryx2.check st0.limits
                            { headerBase := st0.headerBase
                              headerBytes := Iceoryx2.header st0.limits.order
                                ⟨UInt64.ofNat st0.metaLen, UInt64.ofNat st0.payloadOffset,
                                 UInt64.ofNat payloadBytes.length, UInt64.ofNat st0.alignment⟩
                              base := st0.base
                              region := metaBytes ++
                                List.replicate (st0.payloadOffset - st0.metaLen) 0 ++
                                payloadBytes ++
                                List.replicate (st0.regionLen -
                                  (st0.payloadOffset + payloadBytes.length)) 0 } with
                          | some _ =>
                            simp only [hck, Option.isSome_some, ↓reduceIte] at hWrite; cases hWrite
                          | none =>
                            simp only [hck, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                              at hWrite
                            split at hWrite; · cases hWrite
                            simp only [Option.some.injEq] at hWrite
                            subst hWrite
                            exact ⟨rfl, rfl, hML, hDec, hPL, rfl, rfl⟩
                · simp only [hDec, ↓reduceDIte] at hWrite; cases hWrite
          · simp only [hML, ↓reduceDIte] at hWrite; cases hWrite
  obtain ⟨_, hSt1Frame, hMetaLenEq, hAgree, hPayLt, hDecOk, hCheckNone⟩ := hWriteFacts
  have hOutFrame : st1.frame = some out.frame := by
    unfold publishTransmit at hPub
    by_cases h1 : (!(st1.phase == .initialized && st1.elementInitialized &&
        st1.complementInitialized)) = true
    · simp only [h1, ↓reduceIte] at hPub; cases hPub
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hPub
      by_cases h2 : (!ph.direction.hasSender) = true
      · simp only [h2, ↓reduceIte] at hPub; cases hPub
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hPub
        by_cases h3 : (!(st1.grantKey.route == ph.core.route.number &&
            st1.pool.bound == (ph.core.route, ph.core.capability))) = true
        · simp only [h3, ↓reduceIte] at hPub; cases hPub
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hPub
          cases hm : st1.metadata with
          | none => simp [hm] at hPub
          | some dec' =>
            cases hsf : st1.frame with
            | none => simp [hm, hsf] at hPub
            | some fr =>
              simp only [hm, hsf] at hPub
              by_cases h4 : (!(fr.region == st1.region &&
                  fr.region.length == st1.regionLen)) = true
              · simp only [h4, ↓reduceIte] at hPub; cases hPub
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hPub
                by_cases h5 : (decode (st1.region.take st1.metaLen) != some dec') = true
                · simp only [h5, ↓reduceIte] at hPub; cases hPub
                · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hPub
                  by_cases h6 : (!(Metadata.checkDecodedFor .sendOnly ph.core.route dec'
                      st1.currentPayloadLen ph.senderMin).isOk ||
                      !ph.acceptsSend
                        { dec'.attributes with
                          payload := if dec'.present == some true then
                            some ((st1.region.drop st1.payloadOffset).take st1.currentPayloadLen)
                          else none }) = true
                  · simp only [h6, ↓reduceIte] at hPub; cases hPub
                  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hPub
                    cases hs : ZeroCopy.submit ph.core st1.pool st1.grantKey
                        ph.core.route.number ev with
                    | mk code p' =>
                      simp only [hs, Except.ok.injEq] at hPub
                      rw [← hPub]
  rw [hSt1Frame] at hOutFrame
  simp only [Option.some.injEq] at hOutFrame
  rw [← hOutFrame]
  have hProfEq : profileLimits st0.limits = st0.limits := by
    rw [hLimEq]; exact profileLimits_idempotent r
  let hdrLayout : Layout :=
    ⟨UInt64.ofNat st0.metaLen, UInt64.ofNat st0.payloadOffset,
     UInt64.ofNat payloadBytes.length, UInt64.ofNat st0.alignment⟩
  have hLay : Iceoryx2.layout st0.limits.order
      (Iceoryx2.header st0.limits.order hdrLayout) = hdrLayout :=
    layout_header_roundtrip st0.limits.order hdrLayout
  have hMetaToNat : (UInt64.ofNat st0.metaLen).toNat = st0.metaLen :=
    Nat.mod_eq_of_lt hMetaLt
  have hOffToNat : (UInt64.ofNat st0.payloadOffset).toNat = st0.payloadOffset :=
    Nat.mod_eq_of_lt hOffLt
  have hPayToNat : (UInt64.ofNat payloadBytes.length).toNat = payloadBytes.length :=
    Nat.mod_eq_of_lt hPayLt
  have hTakeMeta :
      (metaBytes ++ List.replicate (st0.payloadOffset - st0.metaLen) 0 ++
        payloadBytes ++
        List.replicate (st0.regionLen - (st0.payloadOffset + payloadBytes.length)) 0).take
        st0.metaLen = metaBytes := by
    rw [List.append_assoc, List.append_assoc, List.take_left' hMetaLenEq]
  have hSlicePay :
      ((metaBytes ++ List.replicate (st0.payloadOffset - st0.metaLen) 0 ++
        payloadBytes ++
        List.replicate (st0.regionLen - (st0.payloadOffset + payloadBytes.length)) 0).drop
        st0.payloadOffset).take payloadBytes.length = payloadBytes := by
    have hPreLen : (metaBytes ++ List.replicate (st0.payloadOffset - st0.metaLen) 0).length =
        st0.payloadOffset := by
      simp [hMetaLenEq]; omega
    rw [List.append_assoc (metaBytes ++ List.replicate (st0.payloadOffset - st0.metaLen) 0),
      List.drop_left' hPreLen, List.take_left]
  have hRecvDec : Metadata.checkDecodedFor .receive ph.core.route dec payloadBytes.length =
      .ok dec := by
    unfold Metadata.checkDecodedFor at hDecOk ⊢
    split at hDecOk; · simp [Except.isOk, Except.toBool] at hDecOk
    split at hDecOk; · simp [Except.isOk, Except.toBool] at hDecOk
    split at hDecOk; · simp [Except.isOk, Except.toBool] at hDecOk
    split at hDecOk; · simp [Except.isOk, Except.toBool] at hDecOk
    split at hDecOk; · simp [Except.isOk, Except.toBool] at hDecOk
    rename_i hFmt hFlds hPres hComp hFilt
    have hCompSend :
        Metadata.compatibleFor .sendOnly ph.core.route dec payloadBytes.length ph.senderMin =
          true := by
      cases hc : Metadata.compatibleFor .sendOnly ph.core.route dec payloadBytes.length
          ph.senderMin
      · simp [hc] at hComp
      · rfl
    have hCompRecv := compatibleFor_send_to_receive ph.core.route dec payloadBytes.length
      ph.senderMin hCompSend
    simp only [hFmt, ↓reduceIte, hFlds, hPres, hCompRecv, Bool.not_true, Bool.false_eq_true, hFilt]
  simp only [receive, hLimMatch, physical, hProfEq, Iceoryx2.extract, hCheckNone, hLay,
    hdrLayout, hMetaToNat, hOffToNat, hPayToNat, hTakeMeta, hSlicePay,
    library, Metadata.admission, Metadata.admissionFor, hAgree, hRecvDec,
    Metadata.view, Except.mapError]

/-- `writeTransmit` preserves the grant-fixed layout geometry (`metaLen`,
`payloadOffset`, `initialPayloadLen`, `alignment`, `regionLen`), retains all `regionLen`
bytes in the constructed `Frame`, guarantees decoder round-trip under the bound `decode`,
and guarantees `decoded.present = some false` has empty payload while
`decoded.present = some true` stays within `st.currentPayloadLen`. -/
theorem grant_fixes_layout_in_write {ph : ProfileHandle} {decode : MetadataDecoder}
    (st st' : TransmitState ph decode) (dec : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tok : Option (Nat × Nat))
    (ok : writeTransmit st dec metaBytes payloadBytes tok = some st') :
    st'.metaLen = st.metaLen ∧ st'.payloadOffset = st.payloadOffset ∧
    st'.initialPayloadLen = st.initialPayloadLen ∧ st'.alignment = st.alignment ∧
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
                    cases hPresOk : payloadPresentOk ph.core.route st.initialPayloadLen
                        st.currentPayloadLen dec.present payloadBytes with
                    | false => simp only [hPresOk, Bool.not_false, ↓reduceIte] at ok; cases ok
                    | true =>
                      simp only [hPresOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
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
                          refine ⟨rfl, rfl, rfl, rfl, rfl, hML, hDec, hFL, ⟨_, rfl, rfl, hFL⟩,
                            ?_, ?_⟩
                          · intro hp
                            unfold payloadPresentOk at hPresOk
                            have hEmpty : payloadBytes.isEmpty = true := by
                              simpa [hp] using hPresOk
                            exact List.isEmpty_iff.mp hEmpty
                          · intro hp
                            unfold payloadPresentOk at hPresOk
                            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hPresOk
                            exact hPresOk.1
              · simp only [hDec, ↓reduceDIte] at ok; cases ok
        · simp only [hML, ↓reduceDIte] at ok; cases ok

/-- Every unsent return clears metadata, token span, and proof-only grant token, and wipes
every byte in the accessible physical region to zero before returning the grant. -/
theorem unsent_return_wipes_region {ph : ProfileHandle} {decode : MetadataDecoder}
    (st st' : TransmitState ph decode) (ok : returnUnsent st = some st') :
    st'.phase = .returnedWiped ∧ st'.metadata = none ∧ st'.tokenSpan = none ∧
    st'.grantAttrs.token = none ∧
    st'.region = List.replicate st.regionLen 0 ∧ st'.region.all (· == 0) = true ∧
    st'.physicalObservation = ⟨List.replicate st.regionLen 0, none, .returnedWiped⟩ := by
  unfold returnUnsent at ok
  split at ok; · cases ok
  cases hGive : ZeroCopy.giveBack ph.core st.pool st.grantKey with
  | none => simp [hGive] at ok
  | some p' =>
    simp only [hGive, Option.some.injEq] at ok
    subst ok
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    simp [List.all_replicate]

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

end UPProtocol.Profile.Transport.Iceoryx2
