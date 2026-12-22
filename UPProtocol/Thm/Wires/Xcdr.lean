import UPProtocol.Spec.Wires.Xcdr
import UPProtocol.Thm.Wires.Profile

/-!
# Appendable little-endian XCDR2

## Main definitions
`ready` checks declarations. `decode` validates all Booleans before extracting shared fields.

## Main theorems
`no_overread`, `decode_of_encode` and `reader_valid` cover bounds, round trips and defaults.

## up-spec References
* up-l1/wires/xcdrv2/types-and-encoding-headers.adoc (req~wire-xcdr2-types~1,
  req~wire-xcdr2-non-profile-refused~1, req~wire-xcdr2-encap-id~1,
  req~wire-xcdr2-delimiter-header-lsb-first~1).
* up-l1/wires/xcdrv2/encoding-body-and-length.adoc (req~wire-xcdr2-alignment~2,
  req~wire-xcdr2-length~1, req~wire-xcdr2-padding-zero~1).
* up-l1/wires/xcdrv2/decoding-and-validation.adoc (req~wire-xcdr2-decode-checks-first~1,
  req~wire-xcdr2-decode-boolean-byte~1, req~wire-xcdr2-value-after-checks~1).
* up-l1/wires/xcdrv2/type-evolution.adoc (req~wire-xcdr2-evolution~1,
  req~wire-xcdr2-ambiguous-length-refused~1, req~wire-xcdr2-fewer-fields-defaulted~3).
* up-l1/wires/xcdrv2/identity-versioning-and-examples.adoc (req~wire-xcdr2-identity~1).
-/

namespace UPProtocol.Wires.XCDR2

/-- Length selection among approved writers determines one field list. -/
theorem unique_fields (e : Endpoint) (s t : Schema) (ok : ready e = true)
    (hs : s ∈ writers e) (ht : t ∈ writers e) (same : bodyLength 8 s = bodyLength 8 t) :
    signature s = signature t := by
  have pair := (Bool.and_eq_true _ _).mp ok |>.2
  unfold unambiguous at pair
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp pair s hs) t ht) same

/-- Encoded body length is determined by the declaration alone. -/
theorem pack_length (pos : Nat) (s : Schema) (v : Value) (ok : wellFormed s v = true) :
    (pack pos s v).length = bodyLength pos s := by
  induction s generalizing pos v with
  | nil => cases v <;> simp_all [wellFormed, pack, bodyLength]
  | cons f fs ih =>
    cases v with
    | nil => contradiction
    | cons b bs =>
      simp only [wellFormed, Bool.and_eq_true] at ok
      have n : b.length = size f := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok.1).1
      simp [pack, n, bodyLength, ih _ bs ok.2, Nat.add_assoc]

/-- All planned reads, including the read that might reveal a bad Boolean, fit the buffer. -/
def ReadsFit (pos available : Nat) : Schema → Prop
  | [] => True
  | f :: fs =>
    let step := gap pos f + size f
    step ≤ available ∧ ReadsFit (pos + step) (available - step) fs

/-- The layout's exact body length suffices for every read in sequence. -/
theorem layout_bounded (pos available : Nat) (s : Schema) (room : bodyLength pos s ≤ available) :
    ReadsFit pos available s := by
  induction s generalizing pos available with
  | nil => trivial
  | cons f fs ih =>
    simp only [ReadsFit, bodyLength] at *
    exact ⟨by omega, ih _ _ (by omega)⟩

/-- Checked inputs respect the exact frame sum, the declaration and its body length. -/
theorem structural_sound (e : Endpoint) (bs : Bytes) (w : Schema)
    (ok : structural e bs = some w) :
    8 ≤ bs.length ∧ bs.take 2 = [0,9] ∧ bs.length = 8 + delimiter bs + trailer bs ∧
    bs.length % 4 = 0 ∧ w ∈ writers e ∧ bodyLength 8 w = delimiter bs := by
  unfold structural at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i sizeOK idOK sumOK multiple
  have selected := List.find?_some ok
  exact ⟨Nat.not_lt.mp sizeOK, Decidable.byContradiction idOK, Decidable.byContradiction sumOK,
    Decidable.byContradiction multiple, List.mem_of_find?_eq_some ok,
    of_decide_eq_true selected⟩

/-- The actual bounded body slice and every planned read fit the received bytes,
including when structural admission is followed by a Boolean refusal. -/
theorem no_overread (e : Endpoint) (bs : Bytes) (w : Schema)
    (ok : structural e bs = some w) :
    8 + (bodyBytes bs).length ≤ bs.length ∧
    (bodyBytes bs).length = delimiter bs ∧ ReadsFit 8 (bodyBytes bs).length w := by
  obtain ⟨_,_,len,_,_,sizeEq⟩ := structural_sound e bs w ok
  have exactSize : (bodyBytes bs).length = delimiter bs := by
    apply List.length_take_of_le
    rw [List.length_drop]
    omega
  exact ⟨by omega, exactSize, layout_bounded _ _ _ (by omega)⟩

/-- The encoded byte count is exactly eight plus body and final padding. -/
theorem frame_length (body : Bytes) :
    (frame body).length = 8 + body.length + padding body.length := by
  simp [frame]
  omega

/-- The LE delimiter recovers the complete body length without truncation. -/
theorem delimiter_frame (body : Bytes) (fits : body.length < 256 ^ 4) :
    delimiter (frame body) = body.length := by
  change readLE ((writeLE 4 body.length ++ (body ++ List.replicate (padding body.length) 0)).take 4)
    = body.length
  rw [List.take_left' (length_write_le _ _), read_write_le _ _ fits]

/-- Encapsulation options recover exactly the required trailing pad count. -/
theorem trailer_frame (body : Bytes) : trailer (frame body) = padding body.length := by
  change (BitVec.ofNat 8 (padding body.length)).toNat % 4 = padding body.length
  rw [BitVec.toNat_ofNat]
  unfold padding
  omega

/-- Stripping an encoded frame returns the original body, with no alignment tail. -/
theorem body_frame (body : Bytes) (fits : body.length < 256 ^ 4) :
    bodyBytes (frame body) = body := by
  rw [bodyBytes, delimiter_frame body fits]
  have skip : (frame body).drop 8 = body ++ List.replicate (padding body.length) 0 := by
    change (writeLE 4 body.length ++ (body ++ List.replicate (padding body.length) 0)).drop 4 = _
    exact List.drop_left' (length_write_le _ _)
  rw [skip, List.take_left]

/-- Structural admission of a frame with the reader's declared body length. -/
theorem structural_frame (e : Endpoint) (body : Bytes)
    (sizeEq : body.length = bodyLength 8 e.reader)
    (fits : body.length < 256 ^ 4) : structural e (frame body) = some e.reader := by
  have idOK : (frame body).take 2 = [0,9] := rfl
  have aligned : (8 + body.length + padding body.length) % 4 = 0 := by
    unfold padding
    omega
  unfold structural
  rw [frame_length, idOK, trailer_frame, delimiter_frame body fits]
  rw [sizeEq] at aligned
  simp [writers, sizeEq]
  omega

/-- A legal value has exactly one entry per schema field. -/
theorem arity (s : Schema) (v : Value) (ok : wellFormed s v = true) : v.length = s.length := by
  induction s generalizing v with
  | nil => cases v <;> simp_all [wellFormed]
  | cons f fs ih =>
    cases v with
    | nil => contradiction
    | cons b bs =>
      simp only [wellFormed, Bool.and_eq_true] at ok
      simp [ih bs ok.2]

/-- A canonical frame of any admitted writer selects a declaration with the same fields. -/
theorem writer_selected (e : Endpoint) (s : Schema) (body : Bytes)
    (setup : ready e = true) (admitted : s ∈ writers e)
    (sizeEq : body.length = bodyLength 8 s) (fits : body.length < 256 ^ 4) :
    ∃ w, structural e (frame body) = some w ∧ signature w = signature s := by
  have found : (structural e (frame body)).isSome = true := by
    have idOK : (frame body).take 2 = [0,9] := rfl
    have aligned : (8 + body.length + padding body.length) % 4 = 0 := by
      unfold padding
      omega
    unfold structural
    rw [frame_length, idOK, trailer_frame, delimiter_frame body fits]
    have large : ¬ 8 + body.length + padding body.length < 8 := by omega
    simp only [ite_eq_right large, ne_eq, not_true_eq_false, ite_false, aligned]
    exact List.find?_isSome.mpr ⟨s, admitted, by simp [sizeEq]⟩
  obtain ⟨w,checked⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨_,_,_,_,memberW,len⟩ := structural_sound e _ _ checked
  rw [delimiter_frame body fits, sizeEq] at len
  exact ⟨w,checked,unique_fields e w s setup memberW admitted len⟩

/-- The member-index ceiling is independent of byte length. -/
theorem field_limit {s : Schema} {n : Nat} (valid : validSchema n s = true) :
    s.length ≤ 268402688 := of_decide_eq_true ((Bool.and_eq_true _ _).mp valid).1

/-- Boundary proof for the distinct one-byte member case, at any local bound. -/
theorem reject_extra_member (s : Schema) (n : Nat) (sizeEq : s.length = 268402689) :
    validSchema n s = false := by
  unfold validSchema
  rw [sizeEq]
  rfl

/-- Successful encodings satisfy both the member limit and the exact size equation. -/
theorem encode_bounds (n : Nat) (s : Schema) (v : Value) (bs : Bytes)
    (ok : encode n s v = some bs) : s.length ≤ 268402688 ∧ bs.length = extent s := by
  unfold encode at ok
  split at ok
  · rename_i h
    obtain ⟨valid, legal⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain rfl := Option.some.inj ok
    exact ⟨field_limit valid, by rw [frame_length, pack_length _ _ _ legal, extent]⟩
  · contradiction

/-- Ready endpoints establish admission and compatibility for each individual alternative. -/
theorem admitted {e : Endpoint} (ok : ready e = true) {w : Schema} (mem : w ∈ writers e) :
    validSchema e.maxSize w = true ∧ compatible e.reader w = true :=
  (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 w mem)

/-- Even an unused writer at a ready endpoint must respect the field count. -/
theorem writer_limit {e : Endpoint} (ok : ready e = true) {w : Schema} (mem : w ∈ writers e) :
    w.length ≤ 268402688 := field_limit (admitted ok mem).1

/-- The reported maximum is the least bound on all admitted extents. -/
theorem maximum_exact (e : Endpoint) (n : Nat) :
    maxInput e ≤ n ↔ ∀ w ∈ writers e, extent w ≤ n := by
  have aux (xs : List Nat) (a : Nat) :
      xs.foldl max a ≤ n ↔ a ≤ n ∧ ∀ x ∈ xs, x ≤ n := by
    induction xs generalizing a with
    | nil => simp
    | cons _ _ ih => simp [ih, Nat.max_le, and_assoc]
  simp [maxInput, aux]

/-- The extraction trace has one entry per shared field and no entry for skipped data. -/
theorem extraction_count (p n : Nat) (w : Schema) (bs : Bytes) :
    (extract p n w bs).length = min n w.length := by
  induction w generalizing p n bs with
  | nil => cases n <;> simp [extract]
  | cons f fs ih => cases n <;> simp [extract, ih, Nat.succ_min_succ]

/-- A Boolean scan checks all octets of its requested slice, including the last. -/
theorem bool_run_exact (n : Nat) (bs : Bytes) (room : n ≤ bs.length) :
    boolRun n bs = (bs.take n).all (fun b => b == 0 || b == 1) := by
  induction n generalizing bs with
  | zero => simp [boolRun]
  | succ n ih =>
    cases bs with
    | nil => simp at room
    | cons b bs =>
      simp only [boolRun, List.take_succ_cons, List.all_cons, ih bs (by simpa using room)]

/-- The scan checks Boolean validity and every field has room after structural validation. -/
theorem scan_head (p : Nat) (f : Field) (fs : Schema) (bs : Bytes)
    (room : bodyLength p (f :: fs) ≤ bs.length) (ok : scan p (f :: fs) bs = true) :
    validBits f ((bs.drop (gap p f)).take (size f)) = true ∧
    scan (p + (gap p f + size f)) fs (bs.drop (gap p f + size f)) = true := by
  rw [bodyLength] at room
  have len : size f ≤ (bs.drop (gap p f)).length := by rw [List.length_drop]; omega
  rw [scan, bool_run_exact _ _ len, Bool.and_eq_true] at ok
  simpa [validBits, List.length_take_of_le len] using ok

/-- All legal packed values pass the Boolean scan, and only their first n fields are read. -/
theorem scan_pack (p : Nat) (s : Schema) (v : Value) (n : Nat) (legal : wellFormed s v = true) :
    scan p s (pack p s v) = true ∧ extract p n s (pack p s v) = v.take n := by
  induction s generalizing p n v with
  | nil => cases v <;> cases n <;> simp_all [wellFormed, extract, scan]
  | cons f fs ih =>
    cases v with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨valid, tail⟩ := (Bool.and_eq_true _ _).mp legal
      obtain ⟨len, bits⟩ := (Bool.and_eq_true _ _).mp valid
      have sizeEq := of_decide_eq_true len
      have fits (rest : Bytes) : size f ≤ (b ++ rest).length := by simp [sizeEq]
      specialize ih (p + (gap p f + size f)) bs (n - 1) tail
      constructor
      · rw [scan, pack]
        simp only [← List.drop_drop, List.drop_left' (List.length_replicate),
          List.drop_left' sizeEq, bool_run_exact _ _ (fits _), List.take_left' sizeEq,
          bits, ih.1, Bool.and_self]
      · cases n with
        | zero => rfl
        | succ k =>
          rw [extract, pack]
          simp only [← List.drop_drop, List.drop_left' (List.length_replicate),
            List.drop_left' sizeEq, List.take_left' sizeEq, List.take_succ_cons]
          exact congrArg (b :: ·) ih.2

/-- Writer selection with equal signatures cannot change validation or extraction. -/
theorem same_fields (s t : Schema) (p n : Nat) (bs : Bytes) (same : signature s = signature t) :
    scan p s bs = scan p t bs ∧ extract p n s bs = extract p n t bs ∧ s.length = t.length := by
  induction s generalizing t p n bs with
  | nil => cases t <;> simp_all [signature]
  | cons f fs ih =>
    cases t with
    | nil => simp [signature] at same
    | cons g gs =>
      simp only [signature, List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      obtain ⟨⟨_,kind,dims⟩,tail⟩ := same
      have kg : gap p f = gap p g := by simp [gap, kind]
      have sz : size f = size g := by simp [size, kind, dims]
      obtain ⟨a,b,c⟩ := ih gs (p + (gap p g + size g)) (n - 1)
        (bs.drop (gap p g + size g)) tail
      cases n <;> simp_all only [scan, extract, List.length_cons, Nat.add_sub_cancel, and_self]

/-- Across versions, the encoded prefix is retained and the missing reader suffix defaulted. -/
theorem decode_evolution (e : Endpoint) (s : Schema) (v : Value)
    (ok : ready e = true) (mem : s ∈ writers e) (legal : wellFormed s v = true) :
    (encode e.maxSize s v).bind (decode e) =
      some (v.take e.reader.length ++ (e.reader.drop s.length).map fallback) := by
  have valid := (admitted ok mem).1
  have len := pack_length 8 s v legal
  have fits : (pack 8 s v).length < 256 ^ 4 := by
    rw [len]
    simp only [validSchema, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.2.1.2.1
  obtain ⟨w,checked,same⟩ := writer_selected e s _ ok mem len fits
  obtain ⟨a,b,c⟩ := same_fields w s 8 e.reader.length (pack 8 s v) same
  obtain ⟨clean, values⟩ := scan_pack 8 s v e.reader.length legal
  simp [encode, valid, legal, decode, ok, checked, body_frame _ fits, a, clean, materialize,
    b, c, values, guard]

/-- Encoding at the reader schema round-trips every legal value with all bits intact. -/
theorem decode_of_encode (e : Endpoint) (v : Value) (ok : ready e = true)
    (legal : wellFormed e.reader v = true) :
    (encode e.maxSize e.reader v).bind (decode e) = some v := by
  rw [decode_evolution e _ _ ok (by simp [writers]) legal,
    List.take_of_length_le (Nat.le_of_eq (arity _ _ legal))]
  simp

/-- Independent success criterion, including nonzero padding and ignored option bits. -/
theorem decode_iff (e : Endpoint) (bs : Bytes) (ok : ready e = true) :
    (decode e bs).isSome = true ↔
      ∃ w, structural e bs = some w ∧ scan 8 w (bodyBytes bs) = true := by
  cases h : structural e bs with
  | none => simp [decode, ok, h]
  | some w => cases a : scan 8 w (bodyBytes bs) <;> simp [decode, ok, h, a, guard]

/-- Invalid Boolean data anywhere in the selected declaration prevents publication. -/
theorem invalid_boolean_refused (e : Endpoint) (bs : Bytes) (w : Schema)
    (h : structural e bs = some w) (bad : scan 8 w (bodyBytes bs) = false) :
    decode e bs = none := by
  simp [decode, h, bad, guard]

/-- A legal reader default consists of well-typed bits even when it is implicit. -/
theorem defaults_valid (e : Endpoint) (ok : ready e = true) (f : Field) (mem : f ∈ e.reader) :
    validBits f (fallback f) = true := by
  have valid := (admitted ok (show e.reader ∈ writers e by simp [writers])).1
  have entry := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp valid).2).2 f mem
  cases h : f.defaultBits with
  | none => simp [fallback, h, validBits]
  | some x =>
    have legal := (Bool.and_eq_true _ _).mp entry |>.2
    simpa [fallback, h] using legal

/-- Validation suffices for well-typed reader results in either direction of evolution. -/
theorem materialize_valid (r w : Schema) (p : Nat) (bs : Bytes)
    (same : agrees r w = true ∨ agrees w r = true)
    (defs : ∀ f ∈ r, validBits f (fallback f) = true)
    (len : bodyLength p w ≤ bs.length) (valid : scan p w bs = true) :
    wellFormed r (extract p r.length w bs ++ (r.drop w.length).map fallback) = true := by
  induction r generalizing w p bs with
  | nil => cases w <;> simp [extract, wellFormed]
  | cons f fs ih =>
    have tail : ∀ g ∈ fs, validBits g (fallback g) = true :=
      fun g h => defs g (List.mem_cons_of_mem _ h)
    cases w with
    | nil =>
      have aux (xs : Schema) (h : ∀ g ∈ xs, validBits g (fallback g) = true) :
          wellFormed xs (xs.map fallback) = true := by
        induction xs with
        | nil => rfl
        | cons a as recStep =>
          exact (Bool.and_eq_true _ _).mpr
            ⟨h a (by simp), recStep (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
      exact aux _ defs
    | cons g gs =>
      obtain ⟨head, rest⟩ := scan_head p g gs bs len valid
      simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at same
      have align : f.kind = g.kind ∧ f.dimensions = g.dimensions ∧
          (agrees fs gs = true ∨ agrees gs fs = true) := by grind
      rw [bodyLength] at len
      simp only [List.length_cons, extract, List.drop_succ_cons, List.cons_append, wellFormed,
        Bool.and_eq_true]
      exact ⟨by simpa [validBits, size, align.1, align.2.1] using head,
        ih gs _ _ align.2.2 tail (by rw [List.length_drop]; omega) rest⟩

/-- Every successful result is well formed at the reader, even for noncanonical frames. -/
theorem reader_valid (e : Endpoint) (bs : Bytes) (v : Value) (ok : decode e bs = some v) :
    wellFormed e.reader v = true := by
  unfold decode at ok
  split at ok
  · rename_i setup
    cases h : structural e bs with
    | none => simp [h] at ok
    | some w =>
      cases clean : scan 8 w (bodyBytes bs) with
      | false => simp [h, clean, guard] at ok; contradiction
      | true =>
        simp [h, clean, guard] at ok
        subst v
        obtain ⟨_,_,_,_,mem,len⟩ := structural_sound e bs w h
        have comp := (admitted setup mem).2
        rw [compatible, Bool.and_eq_true, Bool.or_eq_true] at comp
        obtain ⟨_,sizeEq,_⟩ := no_overread e bs w h
        exact materialize_valid _ _ _ _ comp.2 (defaults_valid e setup) (by omega) clean
  · contradiction

/-- Reader indices beyond the writer map to the declared default or the zero bit string. -/
theorem missing_field (r w : Schema) (bs : Bytes) (i : Nat) (short : w.length ≤ i)
    (existsAt : i < r.length) :
    (materialize r w bs)[i]? =
      r[i]?.map (fun f => f.defaultBits.getD (List.replicate (size f) 0)) := by
  rw [materialize, List.getElem?_append_right (by rw [extraction_count]; omega),
    extraction_count, Nat.min_eq_right (by omega), List.getElem?_map, List.getElem?_drop,
    Nat.add_sub_of_le short]
  rfl

/-- Every in-range shared field retains the writer bits at the same index. -/
theorem shared_index (e : Endpoint) (w : Schema) (v : Value) (i : Nat)
    (ok : ready e = true) (mem : w ∈ writers e) (legal : wellFormed w v = true)
    (reader : i < e.reader.length) (writer : i < w.length) :
    ((encode e.maxSize w v).bind (decode e)).bind (·[i]?) = v[i]? := by
  rw [decode_evolution _ _ _ ok mem legal, Option.bind_some]
  have lengthEq := arity w v legal
  rw [List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt reader]

/-- Row-major stride makes the last subscript contiguous, even inside a larger array. -/
theorem last_fastest {n : Nat} (i : Fin n) : ordinal (.axis i .scalar) = i.val := by
  simp [ordinal]

/-- Encoding a scalar and reading its bits recovers even signed zero and NaN payloads. -/
theorem scalar_bits {k : Primitive} (x : Scalar k) :
    readLE (flatten (ds := []) (fun _ => x)) = x.bits.toNat := by
  apply read_write_le
  rw [show 256 = 2^8 by decide, ← Nat.pow_mul]
  exact x.bits.isLt

/-- Field bytes coincide at every aligned offset. Internal padding is unconstrained. -/
def SameFields (p : Nat) : Schema → Bytes → Bytes → Prop
  | [], _, _ => True
  | f :: fs, a, b =>
    let step := gap p f + size f
    (a.drop (gap p f)).take (size f) = (b.drop (gap p f)).take (size f) ∧
      SameFields (p + step) fs (a.drop step) (b.drop step)

/-- The validator and extractor are insensitive to the contents of all alignment gaps. -/
theorem ignore_gaps (p n : Nat) (w : Schema) (a b : Bytes)
    (ha : bodyLength p w ≤ a.length) (hb : bodyLength p w ≤ b.length)
    (same : SameFields p w a b) :
    scan p w a = scan p w b ∧ extract p n w a = extract p n w b := by
  induction w generalizing p n a b with
  | nil => cases n <;> simp [scan, extract]
  | cons f fs ih =>
    rw [bodyLength] at ha hb
    rw [SameFields] at same
    have recEq := ih _ (n - 1) _ _ (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega) same.2
    constructor
    · rw [scan, scan, bool_run_exact _ _ (by rw [List.length_drop]; omega),
        bool_run_exact _ _ (by rw [List.length_drop]; omega), same.1, recEq.1]
    · cases n with
      | zero => rfl
      | succ k =>
        rw [extract, extract, same.1]
        exact congrArg (_ :: ·) recEq.2

/-- Options outside the pad count, internal gaps and trailing pad octets cannot affect decode. -/
theorem padding_irrelevant (e : Endpoint) (a b : Bytes)
    (len : a.length = b.length) (idEq : a.take 2 = b.take 2)
    (bodyEq : delimiter a = delimiter b) (pad : trailer a = trailer b)
    (fields : ∀ w ∈ writers e, bodyLength 8 w = delimiter a →
      SameFields 8 w (bodyBytes a) (bodyBytes b)) : decode e a = decode e b := by
  have eq : structural e a = structural e b := by simp [structural, len, idEq, bodyEq, pad]
  cases h : structural e a with
  | none => simp [decode, h, ← eq]
  | some w =>
    obtain ⟨_,_,_,_,mem,sz⟩ := structural_sound e a w h
    obtain ⟨_,la,_⟩ := no_overread e a w h
    obtain ⟨_,lb,_⟩ := no_overread e b w (eq.symm.trans h)
    obtain ⟨test,read⟩ := ignore_gaps 8 e.reader.length w (bodyBytes a) (bodyBytes b)
      (by omega) (by omega) (fields w mem sz)
    simp [decode, ← eq, h, test, materialize, read]

/-- On ready endpoints any matching admitted writer gives the same result as the search. -/
theorem any_writer (e : Endpoint) (bs : Bytes) (w : Schema) (ok : ready e = true)
    (mem : w ∈ writers e) (len : bodyLength 8 w = delimiter bs)
    (headOK : 8 ≤ bs.length ∧ bs.take 2 = [0,9] ∧
      bs.length = 8 + delimiter bs + trailer bs ∧ bs.length % 4 = 0) :
    decode e bs = if scan 8 w (bodyBytes bs) then some (materialize e.reader w (bodyBytes bs))
      else none := by
  obtain ⟨sizeOK, idOK, total, aligned⟩ := headOK
  have found : (structural e bs).isSome = true := by
    unfold structural
    rw [ite_eq_right (Nat.not_lt.mpr sizeOK), ite_eq_right (fun h => h idOK),
      ite_eq_right (fun h => h total), ite_eq_right (fun h => h aligned)]
    exact List.find?_isSome.mpr ⟨w,mem,decide_eq_true len⟩
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨_,_,_,_,mt,lt⟩ := structural_sound _ _ _ h
  obtain ⟨a,b,c⟩ := same_fields t w 8 e.reader.length (bodyBytes bs)
    (unique_fields e t w ok mt mem (lt.trans len.symm))
  cases test : scan 8 w (bodyBytes bs) <;> simp [decode, ok, h, a, test, materialize, b, c, guard]

/-- Permuting alternatives on a ready reader never changes a verdict or its data. -/
theorem permutation_invariant (e d : Endpoint) (bs : Bytes)
    (a : ready e = true) (b : ready d = true) (same : e.reader = d.reader)
    (perm : (writers e).Perm (writers d)) : decode e bs = decode d bs := by
  have aux (x y : Endpoint) (hx : ready x = true) (hy : ready y = true)
      (read : x.reader = y.reader) (p : (writers x).Perm (writers y))
      (w : Schema) (h : structural x bs = some w) : decode x bs = decode y bs := by
    obtain ⟨m,i,t,l,mem,len⟩ := structural_sound _ _ _ h
    rw [any_writer x bs w hx mem len ⟨m,i,t,l⟩,
      any_writer y bs w hy (p.mem_iff.mp mem) len ⟨m,i,t,l⟩, read]
  cases h : structural e bs with
  | some w => exact aux e d a b same perm w h
  | none =>
    cases g : structural d bs with
    | some w => exact (aux d e b a same.symm perm.symm w g).symm
    | none => simp [decode, h, g]

/-- Every fixed-width array slice uses exactly its cardinality times its primitive width. -/
theorem flatten_length {k : Primitive} {ds : List Nat} (a : Index ds → Scalar k) :
    (flatten a).length = ds.prod * width k := by
  induction ds with
  | nil => simp [flatten]
  | cons n ds ih =>
    rw [flatten,List.length_flatMap]
    simp [ih,List.map_const',List.sum_replicate_nat,Nat.mul_assoc]

/-- At every rank the actual encoded element starts at its row-major ordinal times width. -/
theorem flatten_position {k : Primitive} {ds : List Nat} (a : Index ds → Scalar k)
    (idx : Index ds) :
    ∃ pre post : Bytes, flatten a = pre ++ writeLE (width k) (a idx).bits.toNat ++ post ∧
      pre.length = ordinal idx * width k := by
  induction idx with
  | scalar => exact ⟨[],[],by simp [flatten],by simp [ordinal]⟩
  | @axis n ds i tail ih =>
    let rows := List.finRange n
    let row := fun j : Fin n => flatten (ds := ds) (fun is => a (.axis j is))
    obtain ⟨before,after,eq,len⟩ := ih (fun is => a (.axis i is))
    have hi : i.val < rows.length := by simp [rows]
    have atI : rows[i.val] = i := by simp [rows]
    have split : rows = rows.take i.val ++ i :: rows.drop (i.val + 1) := by
      conv => lhs; rw [← List.take_append_drop i.val rows]
      rw [List.drop_eq_getElem_cons hi, atI]
    refine ⟨(rows.take i.val).flatMap row ++ before,
      after ++ (rows.drop (i.val + 1)).flatMap row,?_,?_⟩
    · rw [flatten]
      change rows.flatMap row = _
      have ith : row i = _ := eq
      conv => lhs; rw [split,List.flatMap_append,List.flatMap_cons,ith]
      simp only [List.append_assoc]
    · rw [List.length_append, List.length_flatMap, len]
      simp [ordinal, row, flatten_length, List.map_const', List.sum_replicate_nat,
        Nat.min_eq_left (Nat.le_of_lt hi), Nat.add_mul, Nat.mul_assoc]

/-- A program member's full field record, including defaults and mandatory flag, is unchanged. -/
theorem member_mapping (xs : List Member) (i : Nat) (h : i < xs.length) :
    (xs.map Member.field)[i]? = some xs[i].field := by simp [h]

private def byteField (i : Nat) : Field :=
  {name := String.ofList (List.replicate (i+1) 'x'), kind := .u8}

/-- A 268402689 distinct byte fields fit in the byte budget yet fail admission. -/
theorem oversized_witness :
    ∃ s, (s.map Field.name).Nodup ∧ s.length = 268402689 ∧ extent s ≤ 268402700 ∧
      validSchema 268402700 s = false := by
  have count (xs : List Nat) (p : Nat) : bodyLength p (xs.map byteField) = xs.length := by
    induction xs generalizing p with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, bodyLength, ih, List.length_cons]
      simp [byteField,gap,size,width,Nat.add_comm,Nat.mod_one]
  have distinct (xs : List Nat) (ok : xs.Nodup) : ((xs.map byteField).map Field.name).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at ok
      rw [List.map_cons,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih ok.2⟩
      intro h
      obtain ⟨f,mem,eq⟩ := List.mem_map.mp h
      obtain ⟨y,inside,rfl⟩ := List.mem_map.mp mem
      have same : y = x := by simpa [byteField] using congrArg String.length eq
      exact ok.1 (same ▸ inside)
  refine ⟨(List.range 268402689).map byteField, distinct _ List.nodup_range,
    by rw [List.length_map,List.length_range],?_,reject_extra_member _ _ ?_⟩
  · rw [extent,count,List.length_range]
    decide
  · rw [List.length_map,List.length_range]

/-- Every field starts at the first offset at or after `pos` that is a multiple of
`min 4 (width f.kind)` (`req~wire-xcdr2-alignment~2`). -/
theorem alignment_start_multiple (pos : Nat) (f : Field) :
    let a := min 4 (width f.kind)
    (pos + gap pos f) % a = 0 ∧ gap pos f < a := by
  cases hk : f.kind <;> simp [gap, width, hk] <;> omega

/-- An array's alignment depends solely on its element primitive, never on its total width
(`req~wire-xcdr2-alignment~2`). -/
theorem alignment_array_uses_element (pos : Nat) (f : Field) (ds : List Nat) :
    gap pos { f with dimensions := ds } = gap pos { f with dimensions := [] } := rfl

/-- In a successful decode (all six byte checks passing), any reader field absent from the
admitted writer takes its declared default or implicit zero/false bits; on a failed check 6
boolean scan, `decode` refuses and returns no value (`req~wire-xcdr2-fewer-fields-defaulted~3`). -/
theorem fewer_fields_defaulted_on_success (e : Endpoint) (bs : Bytes) (w : Schema) (v : Value)
    (i : Nat) (hstruct : structural e bs = some w) (hok : decode e bs = some v)
    (hshort : w.length ≤ i) (hexists : i < e.reader.length) :
    v[i]? = e.reader[i]?.map fallback := by
  unfold decode at hok
  split at hok
  · rw [hstruct] at hok
    cases hscan : scan 8 w (bodyBytes bs) with
    | false => simp [hscan, guard, failure, Alternative.failure] at hok
    | true =>
      simp [hscan, guard] at hok
      subst v
      exact missing_field e.reader w (bodyBytes bs) i hshort hexists
  · contradiction

-- Concrete Stage 5 `#guard` checks for `req~wire-xcdr2-alignment~2`:
-- `u64` after `u8` (cursor at 9) aligns to 12 (congruent to 4 mod 8, gap 3, not 7).
private def fU8 : Field := ⟨"b", .u8, [], false, none⟩
private def fU16 : Field := ⟨"h", .u16, [], false, none⟩
private def fU32 : Field := ⟨"w", .u32, [], false, none⟩
private def fU64 : Field := ⟨"q", .u64, [], false, none⟩
private def fU16Arr2 : Field := ⟨"a", .u16, [2], false, none⟩
#guard gap 9 fU64 == 3 && 8 + bodyLength 8 [fU8, fU64] == 20
-- Array of two `u16` after `u8` aligns to 2 (starts at offset 10, gap 1, total body 6, not 8).
#guard gap 9 fU16Arr2 == 1 && bodyLength 8 [fU8, fU16Arr2] == 6
-- Incoming residues mod 2 for `u16` and mod 4 for `u32`/`u64`.
#guard [0, 1].map (fun r => (8 + r + gap (8 + r) fU16) % 2) == [0, 0]
#guard [0, 1, 2, 3].map (fun r => (8 + r + gap (8 + r) fU32) % 4) == [0, 0, 0, 0]
#guard [0, 1, 2, 3].map (fun r => (8 + r + gap (8 + r) fU64) % 4) == [0, 0, 0, 0]

-- Concrete Stage 5 `#guard` checks for `req~wire-xcdr2-fewer-fields-defaulted~3`:
-- Shorter writer `[bool]` decoded into reader `[bool, u16(default=0x3412), u8(no default)]`.
private def fBool : Field := ⟨"flag", .boolean, [], true, none⟩
private def fDefU16 : Field := ⟨"def16", .u16, [], false, some [0x12, 0x34]⟩
private def fZeroU8 : Field := ⟨"z8", .u8, [], false, none⟩
private def evolEp : Endpoint :=
  { reader := [fBool, fDefU16, fZeroU8], alternatives := [[fBool]], maxSize := 64 }
private def okShortFrame : Bytes := [0, 9, 0, 3, 1, 0, 0, 0, 1, 0, 0, 0]
private def badBoolFrame : Bytes := [0, 9, 0, 3, 1, 0, 0, 0, 2, 0, 0, 0]
#guard decode evolEp okShortFrame == some [[1], [0x12, 0x34], [0]]
#guard decode evolEp badBoolFrame == none

-- ============================================================================
-- SPW-3: Universal branch and boundary theorems for XCDR2 helpers
-- ============================================================================

-- 1. wellFormed

/-- Empty schema matches empty value list. -/
theorem wellFormed_nil_nil : wellFormed [] [] = true := rfl

/-- Extra value bytes beyond an empty schema fail `wellFormed`. -/
theorem wellFormed_nil_cons_false (b : Bytes) (bs : Value) :
    wellFormed [] (b :: bs) = false := rfl

/-- Missing value entries for a non-empty schema fail `wellFormed`. -/
theorem wellFormed_cons_nil_false (f : Field) (fs : Schema) :
    wellFormed (f :: fs) [] = false := rfl

/-- Any field whose head bytes fail `validBits` makes `wellFormed` return `false`. -/
theorem wellFormed_cons_bad_head_false (f : Field) (fs : Schema) (b : Bytes) (bs : Value)
    (h : validBits f b = false) :
    wellFormed (f :: fs) (b :: bs) = false := by
  simp [wellFormed, h]

/-- Valid head bits and well-formed tail satisfy `wellFormed`. -/
theorem wellFormed_cons_true (f : Field) (fs : Schema) (b : Bytes) (bs : Value)
    (hb : validBits f b = true) (ht : wellFormed fs bs = true) :
    wellFormed (f :: fs) (b :: bs) = true := by
  simp [wellFormed, hb, ht]

-- 2. agrees

/-- Every schema agrees with itself. -/
theorem agrees_refl (s : Schema) : agrees s s = true := by
  induction s with
  | nil => rfl
  | cons f fs ih => simp [agrees, ih]

/-- A non-empty shorter schema never agrees with an empty longer schema. -/
theorem agrees_cons_nil_false (f : Field) (fs : Schema) :
    agrees (f :: fs) [] = false := rfl

/-- An empty prefix rejects any suffix beginning with a mandatory field. -/
theorem agrees_nil_mandatory_false (f : Field) (fs : Schema) (h : f.mandatory = true) :
    agrees [] (f :: fs) = false := by
  simp [agrees, h]

/-- An empty prefix agrees with any suffix whose fields are all optional. -/
theorem agrees_nil_optional_true (fs : Schema) (h : ∀ f ∈ fs, f.mandatory = false) :
    agrees [] fs = true := by
  simp only [agrees, List.all_eq_true, Bool.not_eq_true']
  exact h

/-- A mismatch in name, primitive kind, or dimensions at the head falsifies `agrees`. -/
theorem agrees_cons_mismatch_false (f g : Field) (fs gs : Schema)
    (h : f.name ≠ g.name ∨ f.kind ≠ g.kind ∨ f.dimensions ≠ g.dimensions) :
    agrees (f :: fs) (g :: gs) = false := by
  have hne : ¬(f.name = g.name ∧ f.kind = g.kind ∧ f.dimensions = g.dimensions) := by
    rintro ⟨hn, hk, hd⟩
    rcases h with h | h | h
    · exact h hn
    · exact h hk
    · exact h hd
  simp [agrees, hne]

/-- Matching head signatures and agreeing tails satisfy `agrees`. -/
theorem agrees_cons_true (f g : Field) (fs gs : Schema) (hn : f.name = g.name)
    (hk : f.kind = g.kind) (hd : f.dimensions = g.dimensions) (ht : agrees fs gs = true) :
    agrees (f :: fs) (g :: gs) = true := by
  simp [agrees, hn, hk, hd, ht]

-- 3. boolRun

/-- Zero-length Boolean run succeeds on every byte list. -/
theorem boolRun_zero_true (bs : Bytes) : boolRun 0 bs = true := rfl

/-- Any positive Boolean run fails on an empty byte list. -/
theorem boolRun_succ_nil_false (n : Nat) : boolRun (n + 1) [] = false := rfl

/-- Any octet other than `0` or `1` at the head falsifies `boolRun (n + 1)`. -/
theorem boolRun_cons_invalid_byte_false (n : Nat) (b : BitVec 8) (bs : Bytes)
    (h0 : b ≠ 0) (h1 : b ≠ 1) :
    boolRun (n + 1) (b :: bs) = false := by
  simp only [boolRun, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact Or.inl ⟨h0, h1⟩

/-- Leading octet `0` preserves a valid `boolRun` tail. -/
theorem boolRun_cons_zero_true (n : Nat) (bs : Bytes) (h : boolRun n bs = true) :
    boolRun (n + 1) (0 :: bs) = true := by
  simp [boolRun, h]

/-- Leading octet `1` preserves a valid `boolRun` tail. -/
theorem boolRun_cons_one_true (n : Nat) (bs : Bytes) (h : boolRun n bs = true) :
    boolRun (n + 1) (1 :: bs) = true := by
  simp [boolRun, h]

-- 4. ordinal

/-- Scalar index has row-major ordinal `0`. -/
theorem ordinal_scalar : ordinal Index.scalar = 0 := rfl

/-- Exact recursive stride formula for `ordinal` along an outer axis. -/
theorem ordinal_axis (n : Nat) (dims : List Nat) (i : Fin n) (tail : Index dims) :
    ordinal (Index.axis i tail) = i.val * dims.prod + ordinal tail := rfl

/-- Every multi-dimensional index has row-major ordinal strictly below `ds.prod`. -/
theorem ordinal_lt_prod {ds : List Nat} (idx : Index ds) : ordinal idx < ds.prod := by
  induction idx with
  | scalar => simp [ordinal]
  | @axis n dims i tail ih =>
    simp only [ordinal, List.prod_cons]
    have hstep : (i.val + 1) * dims.prod ≤ n * dims.prod :=
      Nat.mul_le_mul_right dims.prod i.isLt
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega

/-- At outer coordinate `0`, `ordinal` equals the inner tail's ordinal. -/
theorem ordinal_axis_zero (n : Nat) (dims : List Nat) (hn : 0 < n) (tail : Index dims) :
    ordinal (Index.axis ⟨0, hn⟩ tail) = ordinal tail := by
  simp [ordinal]

/-- For a 1-D array, `ordinal` is exactly the axis coordinate `i.val`. -/
theorem ordinal_1d (n : Nat) (i : Fin n) :
    ordinal (Index.axis i Index.scalar) = i.val := by
  simp [ordinal]

-- 5. flatten

/-- Scalar `flatten` is exact little-endian serialization of the scalar's bits. -/
theorem flatten_scalar {k : Primitive} (a : Index [] → Scalar k) :
    flatten a = writeLE (width k) (a .scalar).bits.toNat := rfl

/-- Any zero outer dimension flattens to the empty byte list. -/
theorem flatten_zero_dim {k : Primitive} {rest : List Nat} (a : Index (0 :: rest) → Scalar k) :
    flatten a = [] := rfl

/-- A unit outer dimension `1 :: rest` flattens identically to its sole inner slice. -/
theorem flatten_one_dim {k : Primitive} {rest : List Nat} (a : Index (1 :: rest) → Scalar k) :
    flatten a = flatten (fun tail => a (.axis ⟨0, Nat.zero_lt_one⟩ tail)) := by
  simp [flatten, List.finRange_succ]

/-- Exact outer-axis expansion of `flatten` over `List.finRange n`. -/
theorem flatten_cons {k : Primitive} {n : Nat} {rest : List Nat}
    (a : Index (n :: rest) → Scalar k) :
    flatten a = (List.finRange n).flatMap fun i => flatten (fun tail => a (.axis i tail)) := rfl

end UPProtocol.Wires.XCDR2
