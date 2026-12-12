import UPProtocol.Spec.Transport.LoLa

/-!
# LoLa numeric and byte round trips

## Main definitions

* `checkEnvelope`, `encode`, `handBack`, `pull`, `revisit`, `discard`, `complete`.

## Main theorems

* `round_trip`, `emitted_parts`, `envelope_round_trip`, `discard_once`.

## up-spec References

* `up-l1/bindings/lola/profile-and-sample-envelope.adoc`
  * `dsn~up-transport-lola-envelope-layout~1`
* `up-l1/bindings/lola/routing-hints-and-general-rules.adoc`
  * `dsn~up-transport-lola-hint-use~1`
  * `dsn~up-transport-lola-retained-discard-counted-at-most-once~1`
* `safety/requirements/up-rust/up-l1/bindings/lola/sample-envelope-and-refusals.adoc`
  * `req~ssr-binding-lola-envelope-checks~1`
  * `req~ssr-binding-lola-pull-refused-sample-one-work-unit~1`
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

/-- U03. An unused corrupt sample satisfies the neutral implication alone. -/
theorem unused_hint_counterexample (r : Limits) (base : Nat) :
    hintRestriction false r base [] = true ∧ checkEnvelope r base [] = none := by
  exact ⟨rfl,rfl⟩

/-- U03. With positive admission, truncation cannot be rescued by non-use of hints. -/
theorem no_short_envelope (r : Limits) (base : Nat) (bs : Bytes) (lt : bs.length < 24) :
    checkEnvelope r base bs = none := by
  have bad : decode (bs.take 24) = none := by
    generalize h : bs.take 24 = xs
    have small : xs.length < 24 := by rw [← h]; simp; omega
    unfold decode
    split
    · simp at small
    · rfl
  simp [checkEnvelope,bad]

/-- U04. Same absent fresh slot, same zero request, two final presence states. -/
theorem zero_presence_counterexample (m : Message) :
    let w : ZeroCopy.Slot := { requested := 0, extent := 0, sample := { message := m } }
    (ZeroCopy.record w none).2.requested = (ZeroCopy.record w (some 0)).2.requested ∧
    (ZeroCopy.materialize (ZeroCopy.record w none).2).payload = none ∧
    (ZeroCopy.materialize (ZeroCopy.record w (some 0)).2).payload = some [] := by
  exact ⟨rfl,rfl,rfl⟩

/-- U04. With an explicit intent bit disagreeing with the final slot, emission is refused. -/
theorem intent_required (r : Limits) (b : Nat) (rs : List Nat) (h : Handle)
    (w : ZeroCopy.Slot) (signal : Bool) (serialize : Message → Bytes)
    (bad : signal ≠ w.length.isSome) : encode r b rs h w signal serialize = none := by
  simp [encode, bad, guard]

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
  unfold checkEnvelope
  rw [emitted_header _ _ width]
  simp at sink
  simp [assembled_extent, emitted_parts, geometry, source, sink, guard]

/-- Discard removes the identity and charges the holding route, regardless of the hint. -/
theorem discard_once (s : Receiver) (id route : Nat) (bs : Bytes)
    (kept : s.retained.lookup id = some (route,bs)) :
    ∃ a, discard s id = some a ∧ a.counts = (route,.retainedLoss) :: s.counts ∧
      discard a id = none := by
  have dead : (s.retained.filter (·.1 != id)).lookup id = none := by
    simp [List.lookup_eq_none_iff]
    grind
  refine ⟨{ s with retained := s.retained.filter (·.1 != id)
                   pending := (id,bs) :: s.pending
                   counts := (route,.retainedLoss) :: s.counts },?_,rfl,?_⟩
  · simp [discard, kept]
  · simp [discard, dead]

end UPProtocol.Transport.LoLa
