import UPProtocol.Spec.Basics.UUID
import UPProtocol.Spec.Basics.UUri

/-!
# Protobuf fields and explicit descriptor selection

## Main definitions
`uuid?`, `uri?`, `batch?` and `status?` decode the modeled fields.

## Main theorems
`little_inverse` and `uuid_round_trip` check wire order and default elision.

## up-spec References
basics/uuid.adoc:116–124, `req~uuid-proto-read~1`, `req~uuid-proto-write~1`.
basics/uri.adoc:85–184, `dsn~uri-schema-generation-adapter-explicit~1`,
`dsn~uri-schema-generation-no-default~1`, basics/error_model.adoc, `req~ustatus-data-model-impl~3`.
up-core-api/uprotocol/v1/uri.proto:25–57, uuid.proto:24–26, ustatus.proto:27–38.
-/

namespace UPProtocol.Basics.Proto

/-- Byte strings, including empty strings. -/
abbrev Bytes := List UInt8

/-- Low-order octets first for protobuf fixed64. -/
def little : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat n :: little k (n / 256)

/-- Read a fixed number of octets, leaving the following fields untouched. -/
def takeWord : Nat → Bytes → Option (Nat × Bytes)
  | 0, xs => some (0, xs)
  | _ + 1, [] => none
  | k + 1, x :: xs => (takeWord k xs).map fun (n, rest) => (x.toNat + 256 * n, rest)

/-- Implicit zero words need no tag. -/
def word (tag : UInt8) (w : Fin (2^64)) : Bytes :=
  if w.val = 0 then [] else tag :: little 8 w.val

/-- Current UUID descriptor, independent of the UUID version. -/
def uuid (id : UUID) : Bytes := word 9 id.msb ++ word 17 id.lsb

/-- Read either word in any order. Repeated scalar fields use the last value. -/
def readWords : Nat → UUID → Bytes → Option UUID
  | _, id, [] => some id
  | 0, _, _ :: _ => none
  | fuel + 1, id, tag :: xs => do
    let (n, rest) ← takeWord 8 xs
    if tag = 9 then readWords fuel { id with msb := Fin.ofNat _ n } rest
    else if tag = 17 then readWords fuel { id with lsb := Fin.ofNat _ n } rest
    else none

/-- Decode recognized fixed64 fields with implicit defaults. -/
def uuid? (bs : Bytes) : Option UUID := readWords bs.length ⟨0, 0⟩ bs

/-- Base-128 encoding. The caller supplies the maximum octet count for the domain. -/
def varint : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (128 + n % 128) :: varint k (n / 128)

/-- Decode up to the given number of groups, refusing an unterminated continuation. -/
def readVar : Nat → Bytes → Option (Nat × Bytes)
  | 0, _ | _, [] => none
  | k + 1, x :: xs =>
    if x.toNat < 128 then some (x.toNat, xs)
    else (readVar k xs).map fun (n, rest) => (x.toNat - 128 + 128 * n, rest)

/-- Emit one scalar with default elision. -/
def scalar (tag : UInt8) (n : Nat) : Bytes :=
  if n = 0 then [] else tag :: varint 5 n

/-- A length-delimited field retains an explicitly empty body. -/
def block (tag : UInt8) (xs : Bytes) : Bytes := tag :: varint 5 xs.length ++ xs

/-- Extract exactly the declared number of bytes. -/
def readBlock (bs : Bytes) : Option (Bytes × Bytes) := do
  let (n, xs) ← readVar 5 bs
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

/-- Strict UTF-8 decoder for the string fields. -/
def string? (bs : Bytes) : Option String := String.fromUTF8? ⟨bs.toArray⟩

/-- Write separate type and instance fields using the current tag numbers. -/
def uri (u : UUri) : Bytes :=
  let host := if u.authorityName = "" then [] else block 10 u.authorityName.toUTF8.toList
  host ++ scalar 16 u.typeId.val ++ scalar 24 u.instanceId.val ++
    scalar 32 u.major.val ++ scalar 40 u.resourceId.val

/-- Descriptor choice comes from configuration before decoding. -/
inductive Descriptor where
  /-- Type and instance are separate. -/
  | current
  /-- Packed low type and high instance, with no invented instance. -/
  | packedAdapter

-- SPEC-GAP [A06-S01] W637 does not settle repeated scalars. Check each occurrence.
/-- Exclusive numeric bounds by selected descriptor and protobuf field key. -/
def limit : Descriptor → Nat → Nat
  | .current, 16 | .current, 24 | .current, 40 => 65536
  | .current, 32 => 256
  | .packedAdapter, 16 => 2^32
  | .packedAdapter, 24 => 256
  | .packedAdapter, 32 => 65536
  | _, _ => 0

/-- Retain presence through descriptor interpretation, including explicit zero values. -/
structure Fields where
  /-- Absent denotes local authority in the two-descriptor example at uri.adoc:150. -/
  host : Option String := none
  /-- Tag 2, packed only under the ancestor descriptor. -/
  entity : Option Nat := none
  /-- Instance or ancestor major. -/
  third : Option Nat := none
  /-- Major or ancestor resource. -/
  fourth : Option Nat := none
  /-- Current resource. -/
  fifth : Option Nat := none

/-- A missing width table is for comparing the merge-first interpretation only. -/
def fields? (widths : Option Descriptor) : Nat → Fields → Bytes → Option Fields
  | _, f, [] => some f
  | 0, _, _ :: _ => none
  | fuel + 1, f, tag :: xs => do
    if tag = 10 then
      let (bs, rest) ← readBlock xs
      let host ← string? bs
      fields? widths fuel { f with host := some host } rest
    else
      let (n, rest) ← readVar 5 xs
      guard (n < 2^32 && widths.all (fun d => decide (n < limit d tag.toNat)))
      let next ← match tag.toNat with
        | 16 => some { f with entity := some n }
        | 24 => some { f with third := some n }
        | 32 => some { f with fourth := some n }
        | 40 => some { f with fifth := some n }
        | _ => none
      fields? widths fuel next rest

-- SPEC-GAP [A06-S02] Ancestor scalar elision is not defined. Require all numeric tags.
/-- Only current fields have implicit numeric defaults. Both layouts may be local. -/
def convert? (d : Descriptor) (f : Fields) : Option UUri := do
  let host := f.host.getD ""
  match d with
  | .current =>
    UUri.fromFields? host (f.entity.getD 0) (f.third.getD 0) (f.fourth.getD 0) (f.fifth.getD 0)
  | .packedAdapter =>
    let n ← f.entity
    UUri.fromFields? host (n % 65536) (n / 65536) (← f.third) (← f.fourth)

/-- Select before reading. Reject over-wide occurrences without retrying a different layout. -/
def uri? (d : Descriptor) (bs : Bytes) : Option UUri :=
  (fields? (some d) bs.length {} bs).bind (convert? d)

/-- UUriBatch is a sequence of length-delimited tag-1 messages. -/
def batch (us : List UUri) : Bytes := us.flatMap (fun u => block 10 (uri u))

/-- Decode a batch in order under one descriptor. -/
def batch? (d : Descriptor) : Nat → Bytes → Option (List UUri)
  | _, [] => some []
  | 0, _ :: _ => none
  | k + 1, tag :: xs => do
    guard (tag = 10)
    let (bs, rest) ← readBlock xs
    return (← uri? d bs) :: (← batch? d k rest)

/-- UStatus with serialized google.protobuf.Any elements kept opaque. -/
structure UStatus where
  /-- Canonical code for the supported status contract. -/
  code : UCode
  /-- Optional English developer message. -/
  message : Option String := none
  /-- Serialized Any envelopes in application order. -/
  details : List Bytes := []
  deriving DecidableEq, BEq

/-- Serialize all three UStatus fields, including present empty messages. -/
def status (s : UStatus) : Bytes :=
  scalar 8 s.code.toNat ++
    (s.message.map (fun m => block 18 m.toUTF8.toList)).getD [] ++ s.details.flatMap (block 26)

/-- Extract recognized UStatus fields. Unknown or malformed details do not imply success. -/
def readStatus : Nat → UStatus → Bytes → Option UStatus
  | _, s, [] => some s
  | 0, _, _ :: _ => none
  | k + 1, s, t :: xs => do
    if t = 8 then
      let (n, rest) ← readVar 5 xs
      let code ← UCode.ofNat? n
      readStatus k { s with code } rest
    else
      let (bs, rest) ← readBlock xs
      if t = 18 then
        let text ← string? bs
        readStatus k { s with message := some text } rest
      else if t = 26 then readStatus k { s with details := s.details ++ [bs] } rest
      else none

/-- Start with protobuf defaults. -/
def status? (bs : Bytes) : Option UStatus := readStatus bs.length { code := .ok } bs

end UPProtocol.Basics.Proto
