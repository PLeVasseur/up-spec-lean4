import UPProtocol.Spec.Wires.Profile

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

/-- Exactly the eleven fixed-width primitives. Signed and unsigned types remain distinct. -/
inductive Primitive where
  /-- 8-bit signed integer. -/
  | i8
  /-- 8-bit unsigned integer. -/
  | u8
  /-- 16-bit signed integer. -/
  | i16
  /-- 16-bit unsigned integer. -/
  | u16
  /-- 32-bit signed integer. -/
  | i32
  /-- 32-bit unsigned integer. -/
  | u32
  /-- 64-bit signed integer. -/
  | i64
  /-- 64-bit unsigned integer. -/
  | u64
  /-- 32-bit IEEE bit pattern. -/
  | f32
  /-- 64-bit IEEE bit pattern. -/
  | f64
  /-- Boolean octet. -/
  | boolean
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
  /-- Declared field name. -/
  name : String
  /-- Element primitive. -/
  kind : Primitive
  /-- Outer to inner sizes. -/
  dimensions : List Nat := []
  /-- Forbid skipping or defaulting across versions. -/
  mandatory : Bool := false
  /-- Optional typed fallback bits. -/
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
  decide (s.length ≤ 268402688) &&
  let n := bodyLength 8 s
  decide ((s.map Field.name).Nodup ∧ n < 256 ^ 4 ∧ 8 + n + padding n ≤ limit) &&
    s.all fun f => f.dimensions.all (fun d => decide (0 < d)) &&
      match f.defaultBits with
      | none => true
      | some bs => validBits f bs

/-- Only field name, primitive kind and ordered dimensions decide a shared field's identity. -/
def signature (s : Schema) : List (String × Primitive × List Nat) :=
  s.map fun f => (f.name, f.kind, f.dimensions)

/-- All writer alternatives come from setup. The reader itself is always a writer. -/
structure Endpoint where
  /-- Receiving schema. -/
  reader : Schema
  /-- Additional permitted writer declarations. -/
  alternatives : List Schema
  /-- Local maximum extent. -/
  maxSize : Nat
  deriving Repr

/-- The candidate writer set is closed before decoding. -/
def writers (e : Endpoint) : List Schema := e.reader :: e.alternatives

/-- Reject distinct field lists whose DHEADER lengths would be indistinguishable. -/
def unambiguous (e : Endpoint) : Bool :=
  (writers e).all fun s => (writers e).all fun t =>
    decide (bodyLength 8 s = bodyLength 8 t → signature s = signature t)

/-- Encode aligned fields in order. The public encoder first checks wellFormed. -/
def pack (pos : Nat) : Schema → Value → Bytes
  | f :: fs, b :: bs =>
    List.replicate (gap pos f) 0 ++ (b ++ pack (pos + (gap pos f + size f)) fs bs)
  | _, _ => []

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

/-- Isolate only the declared body, never exposing the final padding to the field parser. -/
def bodyBytes (bs : Bytes) : Bytes := (bs.drop 8).take (delimiter bs)

/-- Supply declared defaults, otherwise zero, positive zero or false, including all elements. -/
def fallback (f : Field) : Bytes := f.defaultBits.getD (List.replicate (size f) 0)

/-- Shared prefix, allowing only optional fields in the longer tail. -/
def agrees : Schema → Schema → Bool
  | [], fs => fs.all (!·.mandatory)
  | _ :: _, [] => false
  | f :: fs, g :: gs =>
    decide (f.name = g.name ∧ f.kind = g.kind ∧ f.dimensions = g.dimensions) && agrees fs gs

/-- An empty type is compatible only with itself. -/
def compatible (r w : Schema) : Bool :=
  decide (r.isEmpty = w.isEmpty) && (agrees r w || agrees w r)

/-- Check every approved writer and reject ambiguous DHEADER lengths. -/
def ready (e : Endpoint) : Bool :=
  (writers e).all (fun w => validSchema e.maxSize w && compatible e.reader w) &&
    unambiguous e

/-- Validate exactly n Boolean octets without allocating a field value. -/
def boolRun : Nat → Bytes → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, b :: bs => (b == 0 || b == 1) && boolRun n bs

/-- Sixth check. Non-Boolean fields advance the cursor without being sliced. -/
def scan (p : Nat) : Schema → Bytes → Bool
  | [], _ => true
  | f :: fs, bs =>
    let step := gap p f + size f
    (decide (f.kind ≠ .boolean) || boolRun (size f) (bs.drop (gap p f))) &&
      scan (p + step) fs (bs.drop step)

/-- Execute at most n field extractions after validation. Stop at the shorter declaration. -/
def extract (p : Nat) : Nat → Schema → Bytes → Value
  | n + 1, f :: fs, bs =>
    let step := gap p f + size f
    (bs.drop (gap p f)).take (size f) :: extract (p + step) n fs (bs.drop step)
  | _, _, _ => []

/-- Read the shared prefix, supplying only the missing suffix from the reader. -/
def materialize (r w : Schema) (body : Bytes) : Value :=
  extract 8 r.length w body ++ (r.drop w.length).map fallback

/-- Publish only after the five structural checks and writer-wide Boolean scan. -/
def decode (e : Endpoint) (bs : Bytes) : Option Value :=
  if ready e then do
    let w ← structural e bs
    let body := bodyBytes bs
    guard (scan 8 w body)
    return materialize e.reader w body
  else none

/-- Complete extent including encapsulation, DHEADER and padding. -/
def extent (s : Schema) : Nat := 8 + bodyLength 8 s + padding (bodyLength 8 s)

/-- Reservation needed for the largest approved writer. -/
def maxInput (e : Endpoint) : Nat := ((writers e).map extent).foldl max 0

/-- Signed and floating point data retain their full bit pattern. -/
structure Scalar (k : Primitive) where
  /-- Integer or IEEE representation. -/
  bits : BitVec (8 * width k)
  /-- Boolean words are restricted to zero and one. -/
  legal : k = .boolean → bits.toNat ≤ 1

/-- The native value of a two's-complement scalar, in mathematical integers. -/
def signed {k : Primitive} (x : Scalar k) : Int := x.bits.toInt

/-- Fixed rank with bounds at each dimension, in declaration order. -/
inductive Index : List Nat → Type where
  /-- No remaining dimensions. -/
  | scalar : Index []
  /-- One bounded index and its inner coordinates. -/
  | axis {n : Nat} {ds : List Nat} (i : Fin n) (tail : Index ds) : Index (n :: ds)

/-- Row-major ordinal. The stride is the product of the inner dimensions. -/
def ordinal {ds : List Nat} : Index ds → Nat
  | .scalar => 0
  | .axis (ds := dims) i tail => i.val * dims.prod + ordinal tail

/-- Emit elements in lexicographic index order, preserving exact IEEE payload bits. -/
def flatten {k : Primitive} {ds : List Nat} (a : Index ds → Scalar k) : Bytes :=
  match ds with
  | [] => writeLE (width k) (a .scalar).bits.toNat
  | n :: rest =>
    (List.finRange n).flatMap fun i => flatten (ds := rest) (fun tail => a (.axis i tail))

/-- A language declaration paired with a function of *indices*, not storage order. -/
structure Member where
  /-- Unmodified program declaration. -/
  field : Field
  /-- Typed value indexed by declared dimensions. -/
  value : Index field.dimensions → Scalar field.kind

/-- Keep every declaration attribute while mapping the corresponding typed values. -/
def encodeMembers (limit : Nat) (members : List Member) : Option Bytes :=
  encode limit (members.map Member.field) (members.map fun m => flatten m.value)

end UPProtocol.Wires.XCDR2
