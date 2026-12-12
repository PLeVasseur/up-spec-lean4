import UPProtocol.Wires.E2EProfile

/-!
# Serialized payloads and little-endian appendable XCDR2

* up-l1/wires/serialized/format-and-encoding.adoc (oft-sid req~wire-serialized-one-format~1,
  req~wire-serialized-exact-size~1, req~wire-serialized-over-storage-refused~1) and
  up-l1/wires/serialized/decoding-refusals-and-examples.adoc
  (req~wire-serialized-decode-input-only~1, req~wire-serialized-refusal-cause-stated~1).
* up-l1/wires/xcdrv2/types-and-encoding-headers.adoc (req~wire-xcdr2-types~1,
  req~wire-xcdr2-encap-id~1, req~wire-xcdr2-delimiter-header-lsb-first~1).
* up-l1/wires/xcdrv2/encoding-body-and-length.adoc (req~wire-xcdr2-alignment~1,
  req~wire-xcdr2-length~1, req~wire-xcdr2-padding-zero~1).
* up-l1/wires/xcdrv2/decoding-and-validation.adoc (req~wire-xcdr2-decode-checks-first~1,
  req~wire-xcdr2-decode-boolean-byte~1, req~wire-xcdr2-value-after-checks~1).
* up-l1/wires/xcdrv2/type-evolution.adoc (req~wire-xcdr2-evolution~1,
  req~wire-xcdr2-ambiguous-length-refused~1, req~wire-xcdr2-fewer-fields-defaulted~1).
* up-l1/wires/xcdrv2/identity-versioning-and-examples.adoc (req~wire-xcdr2-identity~1).

Immutable byte lists represent owned value bits. Field boundaries and array dimensions
are declared out of band, before the first input. Arithmetic uses unbounded naturals.
-/

namespace UPProtocol.Wires.Serialized

/-- The four portable serialized-wire refusal causes. -/
inductive Failure where
  | unrepresentable | tooLarge | invalidInput | allocationFailed
  deriving DecidableEq, Repr

/-- Status mapping at the Language Library boundary. -/
def Failure.status : Failure → UCode
  | .unrepresentable | .invalidInput => .invalidArgument
  | .tooLarge => .outOfRange
  | .allocationFailed => .resourceExhausted

/-- Route declaration and this frame's storage grant are independent limits. -/
structure Limits where
  encoding : BitVec 16
  routeBound : Nat
  capacity : Nat

/-- Send a whole encoding or fail without exposing a partial frame. -/
def send (limits : Limits) (encoded : Option Bytes) (allocated : Bool) : Except Failure Bytes :=
  match encoded with
  | none => .error .unrepresentable
  | some bytes =>
    if bytes.length > limits.routeBound ∨ bytes.length > limits.capacity then .error .tooLarge
    else if !allocated then .error .allocationFailed
    else .ok bytes

/-- Only matching formats are decoded. An explicitly present empty list reaches the codec. -/
def read {α : Type} (limits : Limits) (encoding : BitVec 16) (bytes : Bytes)
    (allocated : Bool) (decode : Bytes → Option α) : Except Failure α :=
  if limits.encoding ≠ encoding ∨ bytes.length > limits.routeBound ∨ bytes.length > limits.capacity
    then .error .invalidInput
  else if !allocated then .error .allocationFailed
  else match decode bytes with
    | none => .error .invalidInput
    | some x => .ok x

/-- A successful send preserves every byte and respects both advertised bounds. -/
theorem send_bounded (l : Limits) (encoded : Option Bytes) (allocated : Bool) (out : Bytes)
    (ok : send l encoded allocated = .ok out) :
    encoded = some out ∧ out.length ≤ l.routeBound ∧ out.length ≤ l.capacity := by
  unfold send at ok
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all

/-- A successful typed read consumed exactly the supplied encoding under the declared ID. -/
theorem read_complete {α : Type} (l : Limits) (enc : BitVec 16) (bs : Bytes) (allocated : Bool)
    (decode : Bytes → Option α) (x : α) (ok : read l enc bs allocated decode = .ok x) :
    enc = l.encoding ∧ bs.length ≤ l.routeBound ∧ bs.length ≤ l.capacity ∧ decode bs = some x := by
  unfold read at ok
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all

end UPProtocol.Wires.Serialized

namespace UPProtocol.Wires.XCDR2

/-- Exactly the eleven fixed-width primitives. Signed and unsigned types remain distinct. -/
inductive Primitive where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64 | f32 | f64 | boolean
  deriving DecidableEq, Repr

/-- Wire width of one scalar or array element. -/
def width : Primitive → Nat
  | .boolean | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 | .f32 => 4
  | .i64 | .u64 | .f64 => 8

/-- Dimensions are outermost first. An empty dimension list denotes a scalar.
Values are little-endian integer or IEEE bit patterns with the last index varying fastest. -/
structure Field where
  name : String
  kind : Primitive
  dimensions : List Nat := []
  mandatory : Bool := false
  defaultBits : Option Bytes := none
  deriving DecidableEq, Repr

/-- Ordered declarations. A fieldless structure is legal. -/
abbrev Schema := List Field

/-- Each entry holds the complete bit representation of exactly one field. -/
abbrev Value := List Bytes

/-- Arrays have no count or per-element headers. -/
def size (f : Field) : Nat := width f.kind * f.dimensions.prod

/-- Internal padding aligns the next field to its primitive width capped at four. -/
def gap (pos : Nat) (f : Field) : Nat :=
  let a := min 4 (width f.kind)
  (a - pos % a) % a

/-- DHEADER counts internal alignment bytes but excludes the two headers and final pad. -/
def bodyLength (pos : Nat) : Schema → Nat
  | [] => 0
  | f :: fs =>
    let step := gap pos f + size f
    step + bodyLength (pos + step) fs

/-- Zero through three trailing bytes restore four-byte alignment. -/
def padding (n : Nat) : Nat := (4 - n % 4) % 4

/-- Every primitive bit pattern is legal except Boolean octets outside 00 and 01. -/
def validBits (f : Field) (bs : Bytes) : Bool :=
  decide (bs.length = size f) &&
    (decide (f.kind ≠ .boolean) || bs.all (fun b => b == 0 || b == 1))

/-- Exact arity and full-width value bits, with no defaults for malformed input. -/
def wellFormed : Schema → Value → Bool
  | [], [] => true
  | f :: fs, b :: bs => validBits f b && wellFormed fs bs
  | _, _ => false

/-- Every writer has unique field names, positive dimensions and well-typed defaults.
Its DHEADER must fit u32 and its complete frame must fit the local size representation. -/
def validSchema (limit : Nat) (s : Schema) : Bool :=
  let n := bodyLength 8 s
  decide ((s.map Field.name).Nodup ∧ n < 256 ^ 4 ∧ 8 + n + padding n ≤ limit) &&
    s.all fun f => f.dimensions.all (fun d => decide (0 < d)) &&
      match f.defaultBits with
      | none => true
      | some bs => validBits f bs

/-- Only field name, primitive kind and ordered dimensions decide a shared field's identity. -/
def signature (s : Schema) : List (String × Primitive × List Nat) :=
  s.map fun f => (f.name, f.kind, f.dimensions)

/-- The shorter list must be a nonempty prefix, except when both types are empty. -/
def extendsSchema (short long : Schema) : Bool :=
  decide (short ≠ [] ∨ long = []) &&
    (signature short).isPrefixOf (signature long) &&
    (long.drop short.length).all fun f => !f.mandatory

/-- Append-only evolution works in either direction. No numeric conversions are allowed. -/
def compatible (reader writer : Schema) : Bool :=
  extendsSchema reader writer || extendsSchema writer reader

/-- All writer alternatives come from setup. The reader itself is always a writer. -/
structure Endpoint where
  reader : Schema
  alternatives : List Schema
  maxSize : Nat
  deriving Repr

/-- The candidate writer set is closed before decoding. -/
def writers (e : Endpoint) : List Schema := e.reader :: e.alternatives

/-- Reject distinct field lists whose DHEADER lengths would be indistinguishable. -/
def unambiguous (e : Endpoint) : Bool :=
  (writers e).all fun s => (writers e).all fun t =>
    decide (bodyLength 8 s = bodyLength 8 t → signature s = signature t)

/-- Setup checks every writer against the reader and checks pairwise length ambiguity. -/
def ready (e : Endpoint) : Bool :=
  (writers e).all (fun w => validSchema e.maxSize w && compatible e.reader w) &&
    unambiguous e

/-- Length selection among approved writers determines one field list. -/
theorem unique_fields (e : Endpoint) (s t : Schema) (ok : ready e = true)
    (hs : s ∈ writers e) (ht : t ∈ writers e) (same : bodyLength 8 s = bodyLength 8 t) :
    signature s = signature t := by
  have pair := (Bool.and_eq_true _ _).mp ok |>.2
  unfold unambiguous at pair
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp pair s hs) t ht) same

/-- Encode aligned fields in order. The public encoder first checks wellFormed. -/
def pack (pos : Nat) : Schema → Value → Bytes
  | f :: fs, b :: bs =>
    List.replicate (gap pos f) 0 ++ (b ++ pack (pos + (gap pos f + size f)) fs bs)
  | _, _ => []

/-- Decode all writer fields including appended Boolean arrays. Check bounds before slicing. -/
def unpack (pos : Nat) : Schema → Bytes → Option Value
  | [], bs => if bs.isEmpty then some [] else none
  | f :: fs, bs =>
    let step := gap pos f + size f
    if step > bs.length then none
    else
      let bits := (bs.drop (gap pos f)).take (size f)
      if validBits f bits then
        (unpack (pos + step) fs (bs.drop step)).map (bits :: ·)
      else none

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

/-- Every legal sequence of fields survives alignment, packing and bounded decoding. -/
theorem unpack_pack (pos : Nat) (s : Schema) (v : Value) (ok : wellFormed s v = true) :
    unpack pos s (pack pos s v) = some v := by
  induction s generalizing pos v with
  | nil => cases v <;> simp_all [wellFormed, pack, unpack]
  | cons f fs ih =>
    cases v with
    | nil => contradiction
    | cons b bs =>
      simp only [wellFormed, Bool.and_eq_true] at ok
      have n : b.length = size f := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok.1).1
      have room : ¬ gap pos f + size f > (pack pos (f :: fs) (b :: bs)).length := by
        simp [pack, n]
      rw [unpack, ite_eq_right room, pack]
      simp only [← List.drop_drop, List.drop_left' (List.length_replicate),
        List.take_left' n, List.drop_left' n, ok.1, ite_true, ih _ bs ok.2, Option.map_some]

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

/-- Assemble 00 09, two options octets, unsigned LE DHEADER, body and zero padding. -/
def frame (body : Bytes) : Bytes :=
  let n := body.length
  0 :: 9 :: 0 :: BitVec.ofNat 8 (padding n) ::
    (writeLE 4 n ++ (body ++ List.replicate (padding n) 0))

/-- Encode one legal writer value after setup and representability checks. -/
def encode (limit : Nat) (s : Schema) (v : Value) : Option Bytes :=
  if validSchema limit s && wellFormed s v then some (frame (pack 8 s v)) else none

/-- Interpret the four delimiter octets only after short-input exclusion. -/
def delimiter (bs : Bytes) : Nat := readLE ((bs.drop 4).take 4)

/-- Only the low two bits of byte three count. All other option bits are ignored. -/
def trailer (bs : Bytes) : Nat := ((bs.drop 3).headD 0).toNat % 4

/-- Structural checks 1–5 short-circuit before any field is read. -/
def structural (e : Endpoint) (bs : Bytes) : Option Schema :=
  if bs.length < 8 then none
  else if bs.take 2 ≠ [0,9] then none
  else if bs.length ≠ 8 + delimiter bs + trailer bs then none
  else if bs.length % 4 ≠ 0 then none
  else (writers e).find? (fun w => decide (bodyLength 8 w = delimiter bs))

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

/-- Isolate only the declared body, never exposing the final padding to the field parser. -/
def bodyBytes (bs : Bytes) : Bytes := (bs.drop 8).take (delimiter bs)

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

/-- Supply declared defaults, otherwise zero, positive zero or false, including all elements. -/
def fallback (f : Field) : Bytes := f.defaultBits.getD (List.replicate (size f) 0)

/-- Retain shared fields. Discard verified extensions and default only missing suffix fields. -/
def project (reader : Schema) (values : Value) : Value :=
  values.take reader.length ++ (reader.drop values.length).map fallback

/-- Six checks guard publication of an owned value. Invalid setup disables the endpoint. -/
def decode (e : Endpoint) (bs : Bytes) : Option Value :=
  if ready e then do
    let w ← structural e bs
    let values ← unpack 8 w (bodyBytes bs)
    return project e.reader values
  else none

/-- Successful extraction verifies every Boolean, including arrays and skipped extensions. -/
theorem unpack_valid (pos : Nat) (w : Schema) (bs : Bytes) (v : Value)
    (ok : unpack pos w bs = some v) : wellFormed w v = true := by
  induction w generalizing pos bs v with
  | nil =>
    simp only [unpack] at ok
    split at ok <;> simp_all [wellFormed]
  | cons f fs ih =>
    simp only [unpack] at ok
    split at ok
    · contradiction
    split at ok
    · rename_i valid
      cases tail : unpack (pos + (gap pos f + size f)) fs (bs.drop (gap pos f + size f)) with
      | none => simp [tail] at ok
      | some vs =>
        simp [tail] at ok
        subst v
        exact Bool.and_eq_true _ _ |>.mpr ⟨valid, ih _ _ _ tail⟩
    · contradiction

/-- No published result can arise from an unapproved writer or a partial decode. -/
theorem decode_checked (e : Endpoint) (bs : Bytes) (v : Value) (ok : decode e bs = some v) :
    ready e = true ∧ ∃ w raw, structural e bs = some w ∧ w ∈ writers e ∧
      unpack 8 w (bodyBytes bs) = some raw ∧ wellFormed w raw = true ∧ v = project e.reader raw := by
  unfold decode at ok
  split at ok
  · rename_i setup
    cases checked : structural e bs with
    | none => simp [checked] at ok
    | some w =>
      cases fields : unpack 8 w (bodyBytes bs) with
      | none => simp [checked, fields] at ok
      | some raw =>
        simp [checked, fields] at ok
        exact ⟨setup, w, raw, rfl, (structural_sound e bs w checked).2.2.2.2.1,
          fields, unpack_valid _ _ _ _ fields, ok.symm⟩
  · contradiction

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
  rw [List.take_left' (length_writeLE _ _), read_writeLE _ _ fits]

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
    exact List.drop_left' (length_writeLE _ _)
  rw [skip, List.take_left]

/-- Structural admission of a frame with the reader's declared body length. -/
theorem structural_frame (e : Endpoint) (body : Bytes) (sizeEq : body.length = bodyLength 8 e.reader)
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

/-- All admitted values round-trip through the actual checked encoder and decoder
on a same-schema endpoint, even with additional declared writer alternatives. -/
theorem decode_of_encode (e : Endpoint) (v : Value) (setup : ready e = true)
    (legal : wellFormed e.reader v = true) :
    (encode e.maxSize e.reader v).bind (decode e) = some v := by
  have entry := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp setup).1 e.reader
    (by simp [writers])
  have valid := ((Bool.and_eq_true _ _).mp entry).1
  have sizeEq := pack_length 8 e.reader v legal
  have fits : (pack 8 e.reader v).length < 256 ^ 4 := by
    rw [sizeEq]
    unfold validSchema at valid
    exact (of_decide_eq_true ((Bool.and_eq_true _ _).mp valid).1).2.1
  have same : project e.reader v = v := by
    have n := arity e.reader v legal
    rw [project, List.take_of_length_le (Nat.le_of_eq n), List.drop_of_length_le (Nat.le_of_eq n.symm)]
    simp
  simp [encode, valid, legal, decode, setup, structural_frame e _ sizeEq fits,
    body_frame _ fits, unpack_pack _ _ _ legal, same]

/-- Writers with equal field lists decode identical bits, regardless of default annotations. -/
theorem same_fields_unpack (s t : Schema) (pos : Nat) (bs : Bytes)
    (same : signature s = signature t) : unpack pos s bs = unpack pos t bs := by
  induction s generalizing t pos bs with
  | nil => cases t <;> simp_all [signature]
  | cons f fs ih =>
    cases t with
    | nil => simp [signature] at same
    | cons g gs =>
      simp only [signature, List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      have tail : signature fs = signature gs := same.2
      simp only [unpack, validBits, size, gap, same.1.2.1, same.1.2.2, ih gs _ _ tail]
      rfl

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

/-- Across compatible versions, decoding a legal encoding returns exactly the shared
prefix and reader defaults, regardless of the ordering of the declared writer list. -/
theorem decode_evolution (e : Endpoint) (s : Schema) (v : Value)
    (setup : ready e = true) (admitted : s ∈ writers e) (legal : wellFormed s v = true) :
    (encode e.maxSize s v).bind (decode e) = some (project e.reader v) := by
  have entry := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp setup).1 s admitted
  have valid := ((Bool.and_eq_true _ _).mp entry).1
  have sizeEq := pack_length 8 s v legal
  have fits : (pack 8 s v).length < 256 ^ 4 := by
    rw [sizeEq]
    unfold validSchema at valid
    exact (of_decide_eq_true ((Bool.and_eq_true _ _).mp valid).1).2.1
  obtain ⟨w,checked,same⟩ := writer_selected e s _ setup admitted sizeEq fits
  simp [encode, valid, legal, decode, setup, checked, body_frame _ fits,
    same_fields_unpack w s _ _ same, unpack_pack _ _ _ legal]

private def word : Field := {name := "count", kind := .u32}
private def flag : Field := {name := "valid", kind := .boolean}
private def code : Field := {name := "code", kind := .u16}
private def old : Schema := [word,flag]
private def extended : Schema := [word,flag,code]
private def oldBits : Value := [[13,12,11,10],[1]]
private def oldFrame : Bytes := [0,9,0,3,5,0,0,0,13,12,11,10,1,0,0,0]
private def newFrame : Bytes := [0,9,0,0,8,0,0,0,13,12,11,10,1,0,0xef,0xbe]
private def olderReader : Endpoint := ⟨old,[extended],16⟩
private def newerReader : Endpoint := ⟨extended,[old],16⟩
private def limits : Serialized.Limits := ⟨0xf001,16,16⟩

-- Worked examples in identity-versioning-and-examples.adoc, including a changed
-- DHEADER with the same total payload length and a genuine fieldless type.
#guard encode 8 [] [] == some [0,9,0,0,0,0,0,0]
#guard decode ⟨[],[],8⟩ [0,9,0,0,0,0,0,0] == some []
#guard encode 16 [{name := "wide", kind := .u64}] [writeLE 8 0x0102030405060708] ==
  some [0,9,0,0,8,0,0,0,8,7,6,5,4,3,2,1]
#guard encode 24 [{name := "tag", kind := .u8}, {code with dimensions := [2,3]}]
  [[1],[1,1,2,1,3,1,1,2,2,2,3,2]] ==
  some [0,9,0,2,14,0,0,0,1,0,1,1,2,1,3,1,1,2,2,2,3,2,0,0]
#guard encode 16 old oldBits == some oldFrame
#guard encode 16 extended (oldBits ++ [[0xef,0xbe]]) == some newFrame
#guard decode olderReader newFrame == some oldBits
#guard decode newerReader oldFrame == some (oldBits ++ [[0,0]])
#guard decode ⟨[word,flag,{code with defaultBits := some [1,2]}],[old],16⟩ oldFrame ==
  some (oldBits ++ [[1,2]])
#guard decode newerReader (((newFrame.set 2 255).set 3 252).set 13 170) ==
  some (oldBits ++ [[0xef,0xbe]])
#guard decode olderReader (oldFrame.set 15 255) == some oldBits

-- Refuse each malformed structural case and exercise the sixth check on skipped booleans.
#guard (decode olderReader []).isNone
#guard (decode olderReader (oldFrame.set 1 8)).isNone
#guard (decode olderReader (oldFrame.set 7 255)).isNone
#guard (decode olderReader ((oldFrame.set 3 2).take 15)).isNone
#guard (decode olderReader (oldFrame.set 3 0 ++ [1,2,3,4])).isNone
#guard (decode olderReader [0,9,0,0,4,0,0,0,13,12,11,10]).isNone
#guard (decode olderReader (oldFrame.set 12 2)).isNone
#guard (decode ⟨[word],[old],16⟩ (oldFrame.set 12 2)).isNone
#guard (decode ⟨[word],[[word,{flag with dimensions := [2]}]],16⟩
  [0,9,0,2,6,0,0,0,13,12,11,10,1,2,0,0]).isNone
#guard (encode 16 old [[0,0,0,0],[2]]).isNone
#guard !ready ⟨old,[[word,flag,{code with mandatory := true}]],16⟩
#guard !ready ⟨old,[extended,[word,flag,{code with kind := .i16}]],16⟩
#guard !ready ⟨old,[],15⟩
#guard !compatible [] [word]
#guard !compatible [{code with dimensions := [2,3]}] [{code with dimensions := [3,2]}]
#guard !validSchema 100 [{flag with dimensions := [0]}]
#guard !validSchema 100 [code,code]
#guard (Serialized.send limits (encode 16 old oldBits) true).toOption == some oldFrame
#guard (Serialized.send {limits with capacity := 15} (some oldFrame) true).toOption.isNone
#guard (Serialized.read limits 0xf001 newFrame true (decode olderReader)).toOption == some oldBits
#guard (Serialized.read limits 0xf002 newFrame true (decode olderReader)).toOption.isNone
#guard (Serialized.read limits 0xf001 newFrame false (decode olderReader)).toOption.isNone

end UPProtocol.Wires.XCDR2
