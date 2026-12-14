import UPProtocol.Spec.Profile.Transport.Iceoryx2

/-!
# Profile iceoryx2 transmit ownership, layout binding and wipe-before-return proofs

Proves, and: publication requires full initialization,
atomically consumes the underlying Zero-Copy pool writer slot so neither `edit` nor
`giveBack` nor `returnUnsent` can succeed on the published key, preserves the full `L`-byte
region, fixes layout geometry at grant time, and wipes every byte to zero on unsent return.

## Main theorems

* `uninitialized_cannot_publish`, `published_consumes_writer`,
  `grant_fixes_layout_in_write`, `unsent_return_wipes_region`,
  `tokens_indistinguishable_after_return`.
-/

namespace UPProtocol.Profile.Transport.Iceoryx2

open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Iceoryx2

/-- A transmit state that has not reached `.initialized` cannot publish. -/
theorem uninitialized_cannot_publish (h : Handle) (st : TransmitState) (ev : Signal)
    (hne : st.phase ≠ .initialized) :
    publishTransmit h st ev = none := by
  have hbf : (st.phase == .initialized) = false := beq_false_of_ne hne
  simp [publishTransmit, hbf, guard]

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

private theorem submit_ok_not_writer (h : Handle) (p p' : ZeroCopy.Pool) (k : Key)
    (route : Nat) (ev : Signal) (ok : ZeroCopy.submit h p k route ev = (.ok, p')) :
    ∀ w, ZeroCopy.lookup h p' k ≠ some (.writer w) := by
  unfold ZeroCopy.submit at ok
  split at ok; · simp at ok
  split at ok; · simp at ok
  split at ok
  · rename_i w0 hLook
    have hlt := lookup_cell_lt h p k (.writer w0) hLook
    dsimp only at ok
    split at ok; · simp at ok
    split at ok
    · simp only [Prod.mk.injEq] at ok
      obtain ⟨_, hp'⟩ := ok
      subst hp'
      have hGive : ZeroCopy.giveBack h p k =
          some { p with cells := p.cells.set k.index ⟨k.generation, .free⟩
                        returns := p.returns + 1 } := by
        simp [ZeroCopy.giveBack, hLook]
      rw [hGive]
      exact lookup_ne_writer_of_cell h _ k ⟨k.generation, .free⟩
        (by simp [List.getElem?_set_self hlt]) (fun _ h => by cases h)
    · simp only [Prod.mk.injEq] at ok
      obtain ⟨_, hp'⟩ := ok
      subst hp'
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
  · simp at ok

/-- Successful publication atomically consumes the pool writer slot and
preserves the full `L`-byte region: on the returned state, `ZeroCopy.edit`,
`ZeroCopy.giveBack`, `returnUnsent`, and a second `publishTransmit` all return `none`. -/
theorem published_consumes_writer (h : Handle) (st st' : TransmitState) (ev : Signal)
    (f : Frame) (ok : publishTransmit h st ev = some (f, st')) :
    st'.phase = .published ∧
    f.region = st.region ∧ f.region.length = st.regionLen ∧
    (∀ op, ZeroCopy.edit h st'.pool st'.grantKey op = none) ∧
    ZeroCopy.giveBack h st'.pool st'.grantKey = none ∧
    returnUnsent h st' = none ∧
    publishTransmit h st' ev = none := by
  unfold publishTransmit at ok
  simp only [Bind.bind, Option.bind, guard, pure] at ok
  cases h1 : (st.phase == .initialized && st.elementInitialized && st.complementInitialized) with
  | false => simp [h1] at ok
  | true =>
    simp only [h1, ↓reduceIte] at ok
    cases h2 : st.metadata.isSome with
    | false => simp [h2] at ok
    | true =>
      simp only [h2, ↓reduceIte] at ok
      cases h3 : (st.grantKey.route == h.route.number &&
          st.pool.bound == (h.route, h.capability)) with
      | false => simp [h3] at ok
      | true =>
        simp only [h3, ↓reduceIte] at ok
        cases hf : st.frame with
        | none => simp [hf] at ok
        | some fr =>
          simp only [hf] at ok
          cases h4 : (fr.region == st.region && fr.region.length == st.regionLen) with
          | false => simp [h4] at ok
          | true =>
            simp only [h4, ↓reduceIte] at ok
            cases hs : ZeroCopy.submit h st.pool st.grantKey h.route.number ev with
            | mk code p' =>
              simp only [hs] at ok
              cases h5 : (code == .ok) with
              | false => simp [h5] at ok
              | true =>
                have hCodeOk : code = .ok := by cases code <;> first | rfl | cases h5
                subst hCodeOk
                simp only [h5, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ok
                obtain ⟨rfl, rfl⟩ := ok
                have hNoW := submit_ok_not_writer h st.pool p' st.grantKey h.route.number ev hs
                simp only [Bool.and_eq_true, beq_iff_eq] at h4
                refine ⟨rfl, h4.1, h4.2, ?_, ?_, ?_, ?_⟩
                · intro op
                  unfold ZeroCopy.edit
                  simp only [Bind.bind, Option.bind, guard, pure]
                  split
                  · cases hl : ZeroCopy.lookup h p' st.grantKey with
                    | none => rfl
                    | some c =>
                      cases c with
                      | free => rfl
                      | shared _ => rfl
                      | writer w => exact absurd hl (hNoW w)
                  · rfl
                · unfold ZeroCopy.giveBack
                  cases hl : ZeroCopy.lookup h p' st.grantKey with
                  | none => simp
                  | some c =>
                    cases c with
                    | free => simp
                    | shared _ => simp
                    | writer w => exact absurd hl (hNoW w)
                · simp [returnUnsent, guard]
                · simp [publishTransmit, guard]

/-- `writeTransmit` preserves the grant-fixed layout geometry (`metaLen`,
`payloadOffset`, `initialPayloadLen`, `alignment`, `regionLen`), retains all `regionLen`
bytes in the constructed `Frame`, and guarantees `decoded.present = some false` has empty
payload while `decoded.present = some true` stays within `st.currentPayloadLen`. -/
theorem grant_fixes_layout_in_write (h : Handle) (st st' : TransmitState)
    (dec : Metadata.Decoded) (metaBytes payloadBytes : Bytes) (tok : Option (Nat × Nat))
    (ok : writeTransmit h st dec metaBytes payloadBytes tok = some st') :
    st'.metaLen = st.metaLen ∧ st'.payloadOffset = st.payloadOffset ∧
    st'.initialPayloadLen = st.initialPayloadLen ∧ st'.alignment = st.alignment ∧
    st'.regionLen = st.regionLen ∧ metaBytes.length = st.metaLen ∧
    st'.region.length = st.regionLen ∧
    (∃ f, st'.frame = some f ∧ f.region = st'.region ∧ f.region.length = st.regionLen) ∧
    (dec.present = some false → payloadBytes = []) ∧
    (dec.present = some true → payloadBytes.length ≤ st.currentPayloadLen) := by
  unfold writeTransmit at ok
  simp only [Bind.bind, Option.bind, guard, pure] at ok
  cases h1 : (st.phase == .granted) with
  | false => simp [h1] at ok
  | true =>
    simp only [h1, ↓reduceIte] at ok
    cases h2 : (st.grantKey.route == h.route.number &&
        st.pool.bound == (h.route, h.capability)) with
    | false => simp [h2] at ok
    | true =>
      simp only [h2, ↓reduceIte] at ok
      cases hMetaLen : (metaBytes.length == st.metaLen) with
      | false => simp [hMetaLen] at ok
      | true =>
        simp only [hMetaLen, ↓reduceIte] at ok
        cases h4 : (dec.attributes == st.grantAttrs) with
        | false => simp [h4] at ok
        | true =>
          simp only [h4, ↓reduceIte] at ok
          cases h5 : (dec.attributes.token.isNone || tok.isSome) with
          | false => simp [h5] at ok
          | true =>
            simp only [h5, ↓reduceIte] at ok
            cases h6 : (tok.all fun x => x.1 + x.2 ≤ st.metaLen) with
            | false => simp [h6] at ok
            | true =>
              simp only [h6, ↓reduceIte] at ok
              cases h7 : Metadata.fields dec with
              | false => simp [h7] at ok
              | true =>
                simp only [h7, ↓reduceIte] at ok
                cases h8 : Metadata.compatibleFor .sendOnly h.route dec payloadBytes.length with
                | false => simp [h8] at ok
                | true =>
                  simp only [h8, ↓reduceIte] at ok
                  have hML : metaBytes.length = st.metaLen := beq_iff_eq.mp hMetaLen
                  cases hp : dec.present with
                  | none => simp [hp] at ok
                  | some b =>
                    cases b with
                    | false =>
                      simp only [hp] at ok
                      cases hEmpty : payloadBytes.isEmpty with
                      | false => simp [hEmpty] at ok
                      | true =>
                        simp only [hEmpty, ↓reduceIte] at ok
                        cases hFullLen : ((metaBytes ++
                            List.replicate (st.payloadOffset - st.metaLen) (0 : UInt8) ++
                            payloadBytes ++
                            List.replicate (st.regionLen -
                              (st.payloadOffset + payloadBytes.length)) (0 : UInt8)).length ==
                            st.regionLen) with
                        | false => rw [hFullLen] at ok; simp at ok
                        | true =>
                          simp only [hFullLen, ↓reduceIte] at ok
                          cases hChk : (Iceoryx2.check st.limits
                            { headerBase := st.headerBase
                              headerBytes := Iceoryx2.header st.limits.order
                                ⟨UInt64.ofNat st.metaLen, UInt64.ofNat st.payloadOffset,
                                 UInt64.ofNat payloadBytes.length, UInt64.ofNat st.alignment⟩
                              base := st.base
                              region := metaBytes ++
                                List.replicate (st.payloadOffset - st.metaLen) (0 : UInt8) ++
                                payloadBytes ++
                                List.replicate (st.regionLen -
                                  (st.payloadOffset + payloadBytes.length))
                                  (0 : UInt8) }).isNone with
                          | false => rw [hChk] at ok; simp at ok
                          | true =>
                            simp only [hChk, ↓reduceIte] at ok
                            cases hE1 : ZeroCopy.edit h st.pool st.grantKey .initializeTail with
                            | none => simp [hE1] at ok
                            | some p1 =>
                              simp only [hE1] at ok
                              cases hE2 : ZeroCopy.edit h p1 st.grantKey (.length none) with
                              | none => simp [hE2] at ok
                              | some p2 =>
                                simp only [hE2] at ok
                                cases hE4 : ZeroCopy.edit h p2 st.grantKey
                                    (.fill h.capability.complement) with
                                | none => simp [hE4] at ok
                                | some p4 =>
                                  simp only [hE4, Option.some.injEq] at ok
                                  subst ok
                                  have hFL := beq_iff_eq.mp hFullLen
                                  refine ⟨rfl, rfl, rfl, rfl, rfl, hML, hFL,
                                    ⟨_, rfl, rfl, hFL⟩, ?_, ?_⟩
                                  · intro _; exact List.isEmpty_iff.mp hEmpty
                                  · intro hc; cases hc
                    | true =>
                      simp only [hp] at ok
                      by_cases hLe : payloadBytes.length ≤ st.currentPayloadLen
                      · simp only [hLe, ↓reduceIte] at ok
                        cases hFix : (!h.route.fixed ||
                            payloadBytes.length == st.initialPayloadLen) with
                        | false => simp [hFix] at ok
                        | true =>
                          simp only [hFix, ↓reduceIte] at ok
                          cases hFullLen : ((metaBytes ++
                              List.replicate (st.payloadOffset - st.metaLen) (0 : UInt8) ++
                              payloadBytes ++
                              List.replicate (st.regionLen -
                                (st.payloadOffset + payloadBytes.length)) (0 : UInt8)).length ==
                              st.regionLen) with
                          | false => rw [hFullLen] at ok; simp at ok
                          | true =>
                            simp only [hFullLen, ↓reduceIte] at ok
                            cases hChk : (Iceoryx2.check st.limits
                              { headerBase := st.headerBase
                                headerBytes := Iceoryx2.header st.limits.order
                                  ⟨UInt64.ofNat st.metaLen, UInt64.ofNat st.payloadOffset,
                                   UInt64.ofNat payloadBytes.length, UInt64.ofNat st.alignment⟩
                                base := st.base
                                region := metaBytes ++
                                  List.replicate (st.payloadOffset - st.metaLen) (0 : UInt8) ++
                                  payloadBytes ++
                                  List.replicate (st.regionLen -
                                    (st.payloadOffset + payloadBytes.length))
                                    (0 : UInt8) }).isNone with
                            | false => rw [hChk] at ok; simp at ok
                            | true =>
                              simp only [hChk, ↓reduceIte] at ok
                              cases hE1 : ZeroCopy.edit h st.pool st.grantKey
                                  (.write payloadBytes) with
                              | none => simp [hE1] at ok
                              | some p1 =>
                                simp only [hE1] at ok
                                cases hE2 : ZeroCopy.edit h p1 st.grantKey .initializeTail with
                                | none => simp [hE2] at ok
                                | some p2 =>
                                  simp only [hE2] at ok
                                  cases hE3 : ZeroCopy.edit h p2 st.grantKey
                                      (.length (some payloadBytes.length)) with
                                  | none => simp [hE3] at ok
                                  | some p3 =>
                                    simp only [hE3] at ok
                                    cases hE4 : ZeroCopy.edit h p3 st.grantKey
                                        (.fill h.capability.complement) with
                                    | none => simp [hE4] at ok
                                    | some p4 =>
                                      simp only [hE4, Option.some.injEq] at ok
                                      subst ok
                                      have hFL := beq_iff_eq.mp hFullLen
                                      refine ⟨rfl, rfl, rfl, rfl, rfl, hML, hFL,
                                        ⟨_, rfl, rfl, hFL⟩, ?_, ?_⟩
                                      · intro hc; cases hc
                                      · intro _; exact hLe
                      · simp [hLe] at ok

/-- Every unsent return clears metadata and token span and wipes every byte in the fixed
region to zero before returning the grant. -/
theorem unsent_return_wipes_region (h : Handle) (st st' : TransmitState)
    (ok : returnUnsent h st = some st') :
    st'.phase = .returnedWiped ∧ st'.metadata = none ∧ st'.tokenSpan = none ∧
    st'.region = List.replicate st.regionLen 0 ∧ st'.region.all (· == 0) = true := by
  unfold returnUnsent at ok
  simp only [Bind.bind, Option.bind, guard, pure] at ok
  cases h1 : (st.phase == .granted || st.phase == .initialized) with
  | false => simp [h1] at ok
  | true =>
    simp only [h1, ↓reduceIte] at ok
    cases hGive : ZeroCopy.giveBack h st.pool st.grantKey with
    | none => simp [hGive] at ok
    | some p' =>
      simp only [hGive, Option.some.injEq] at ok
      subst ok
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simp [List.all_replicate]

/-- Two unsent transmit states with different request token bytes produce identical wiped
regions upon return. -/
theorem tokens_indistinguishable_after_return (h : Handle) (st1 st2 st1' st2' : TransmitState)
    (sameLen : st1.regionLen = st2.regionLen)
    (ok1 : returnUnsent h st1 = some st1') (ok2 : returnUnsent h st2 = some st2') :
    st1'.region = st2'.region ∧ st1'.tokenSpan = none ∧ st2'.tokenSpan = none := by
  have w1 := unsent_return_wipes_region h st1 st1' ok1
  have w2 := unsent_return_wipes_region h st2 st2' ok2
  exact ⟨by rw [w1.2.2.2.1, w2.2.2.2.1, sameLen], w1.2.2.1, w2.2.2.1⟩

end UPProtocol.Profile.Transport.Iceoryx2
