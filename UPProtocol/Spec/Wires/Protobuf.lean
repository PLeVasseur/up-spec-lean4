import UPProtocol.Spec.Basics.Fields
import UPProtocol.Spec.Basics.Rpc

/-!
# Protobuf wire format: descriptors, submessage merging, codecs and registrations

Protobuf is one serialized wire format among peers (`UPProtocol.Wires.Xcdr`,
`UPProtocol.Wires.Native`, `UPProtocol.Wires.E2E`). It is registered under payload encoding
identifier `2` (`basics/payload_encoding_registry.adoc`). The wire-format-agnostic domain it
encodes (`UPProtocol.Basics.UStatus`, `UUID`, `UUri`, `UAttributes`, `UMessage`) and the hooks it
instantiates (`UPProtocol.Basics.StatusCodec`, `UPProtocol.Basics.Rpc.Codec`,
`UPProtocol.Basics.Field`) live in `UPProtocol.Basics` and never name this module.

## Supported wire language
Every decoder in this module parses a closed protobuf wire language:
* Field keys are 32-bit unsigned varints (`readVar 5`) naming field numbers in `1 ..= 2^29 - 1`
  (`keyValid`) with wire types `0` (64-bit varint via `readU64`), `1` (8-byte `fixed64`), `2`
  (length-delimited with non-negative `int32` length via `readBlock`), `3`/`4` (well-nested
  start/end groups matched by field number via `skipGroups`), and `5` (4-byte `fixed32`).
* Unknown fields (field numbers outside the message's schema) are skipped by wire type via
  `skipFieldValue`, including balanced nested unknown groups. Unmatched or mismatched end-group
  tags, invalid field numbers, truncated bodies, and wire types `6`/`7` fail decoding.
* Known fields with a mismatched wire type fail decoding.
* String fields enforce strict UTF-8 (`String.fromUTF8?`).
* `UUri` numeric occurrences and `UAttributes.payload_encoding_id` occurrences are width-checked
  per occurrence before last-value-wins merging, including across merged submessage fragments.

## Main definitions
`uuid?`, `uri?`, `mergeUUri?`, `batch?`, `status?`, `uattributes?` and `umessage?` decode the
modeled protobuf messages; `writeStatus?`, `uattributes`, `writeAttributes?`, `umessage` and
`writeMessage?` provide current-descriptor encoding with shared representability predicates.
`rawOfDecoded`, `toDecoded`, `sendWireWith` and `sendBytesWith` connect `DecodedAttributes` and
`WireMessage` losslessly to the wire-agnostic checked submission `UPProtocol.Basics.sendRawWith`.
`statusCodec` and `rpcCodec` register this format with the `UStatus` and example-RPC hooks.
`renderField` and `renderFields` render format-neutral `UPProtocol.Basics.Field` schema values
with explicit defaults, for the service contracts in `UPProtocol.Execution`.

## Main theorems
See `UPProtocol.Thm.Wires.Protobuf` for universal proofs of `little_inverse`, `uuid_round_trip`,
`uri_round_trip`, `status_round_trip`, `writeStatus_round_trip`, `uattributes_round_trip`,
`umessage_round_trip`, `width_at_cursor`, `mergeUUri_rejects_bad_fragment`,
`umessage_rejects_overwidth_encoding` and `umessage_rejects_overwidth_endpoint`, the lawful
registrations `statusCodec_lawful` and `rpcCodec_lawful`, the explicit-default decode
equivalences `uriFields_decode_equiv` and `statusFields_decode_equiv`, plus the finite
regression vectors `unknown_fields_and_groups_skipped` and `umessage_fragment_width_rejected`.

## up-spec References
basics/uuid.adoc:133–148, `req~uuid-proto-read~1`, `req~uuid-proto-write~1`.
basics/uri.adoc:104–162,220–222,273–330, `req~uri-data-model-proto-read-width-type-id~2`,
`req~uri-data-model-proto-read-width-instance-id~2`,
`req~uri-data-model-proto-read-width-version-major~2`,
`req~uri-data-model-proto-read-width-resource-id~2`, `dsn~uri-schema-generation-no-trial~1`,
`dsn~uri-schema-generation-adapter-explicit~1`,
`dsn~uri-schema-generation-no-default~3`.
basics/uri.adoc:107–109,116–118, `req~uri-data-model-proto-write~1`,
`req~uri-data-model-proto-read~1`.
basics/error_model.adoc:37–93, `req~ustatus-data-model-impl~4`,
`req~ustatus-data-model-proto-read~2`, `req~ustatus-data-model-proto-write~2`.
basics/uattributes.adoc:63–85, `req~uattributes-data-model-proto-write~2`,
`req~uattributes-data-model-proto-read~2`, `req~uattributes-data-model-proto-read-width~2`.
basics/umessage.adoc:57–98, `req~umessage-data-model-proto-read~1`,
`req~umessage-data-model-proto-write~1`.
basics/payload_encoding_registry.adoc:100–217 (Protobuf registered as encoding `2`).
up-core-api/uprotocol/v1/uri.proto:25–58, uuid.proto:24–27, ustatus.proto:27–41,
uattributes.proto:29–73, umessage.proto:27–35.
-/

namespace UPProtocol.Wires.Protobuf

open UPProtocol.Basics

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

/-- Largest protobuf field number, `2^29 - 1`. -/
def maxField : Nat := 2^29 - 1

/-- A protobuf field key names a field number in `1..= 2^29 - 1`. -/
def keyValid (key : Nat) : Bool := decide (1 ≤ key / 8 ∧ key / 8 ≤ maxField)

/-- Unsigned 64-bit varint: at most ten groups and no overflow in the tenth byte. -/
def readU64 (bs : Bytes) : Option (Nat × Bytes) :=
  (readVar 10 bs).filter fun (n, _) => decide (n < 2^64)

/-- Extract exactly the declared number of bytes. A length is a non-negative `int32`. -/
def readBlock (bs : Bytes) : Option (Bytes × Bytes) := do
  let (n, xs) ← readVar 5 bs
  if n < 2^31 ∧ n ≤ xs.length then some (xs.take n, xs.drop n) else none

/-- Strict UTF-8 decoder for the string fields. -/
def string? (bs : Bytes) : Option String := String.fromUTF8? ⟨bs.toArray⟩

/-- Advance past open protobuf groups (wire types `3` / `4`) until every open group on the stack
closes with a matching field number. Each step consumes at least one field-key byte. -/
def skipGroups : Nat → List Nat → Bytes → Option Bytes
  | _, [], xs => some xs
  | 0, _ :: _, _ => none
  | fuel + 1, openField :: stack, bs => do
    let (key, rest) ← readVar 5 bs
    guard (keyValid key)
    let f := key / 8
    let wt := key % 8
    match wt with
    | 0 => let (_, after) ← readU64 rest; skipGroups fuel (openField :: stack) after
    | 1 => if 8 ≤ rest.length then skipGroups fuel (openField :: stack) (rest.drop 8) else none
    | 2 => let (_, after) ← readBlock rest; skipGroups fuel (openField :: stack) after
    | 3 => skipGroups fuel (f :: openField :: stack) rest
    | 4 => if f = openField then skipGroups fuel stack rest else none
    | 5 => if 4 ≤ rest.length then skipGroups fuel (openField :: stack) (rest.drop 4) else none
    | _ => none

/-- Advance past one unknown field body of the given protobuf wire type, including well-nested
groups (`wireType = 3` closed by a matching `wireType = 4`). -/
def skipFieldValue (field wireType : Nat) (xs : Bytes) : Option Bytes :=
  match wireType with
  | 0 => (readU64 xs).map (·.2)
  | 1 => if 8 ≤ xs.length then some (xs.drop 8) else none
  | 2 => (readBlock xs).map (·.2)
  | 3 => skipGroups xs.length [field] xs
  | 5 => if 4 ≤ xs.length then some (xs.drop 4) else none
  | _ => none

/-- Advance past one field body of the given protobuf wire type. For group start (`wireType = 3`),
supply the field number via `field`. -/
def skipField (wireType : Nat) (xs : Bytes) (field : Nat := 0) : Option Bytes :=
  skipFieldValue field wireType xs

/-- Read UUID fixed64 fields in any order, skipping well-formed unknown fields and balanced groups
by wire type. Repeated scalar fields use the last value; wrong wire types on fields `1`–`2` fail. -/
def readWords : Nat → UUID → Bytes → Option UUID
  | _, id, [] => some id
  | 0, _, _ :: _ => none
  | fuel + 1, id, x :: xs => do
    let (key, rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      guard (wt = 1)
      let (n, after) ← takeWord 8 rest
      readWords fuel { id with msb := Fin.ofNat _ n } after
    else if field = 2 then
      guard (wt = 1)
      let (n, after) ← takeWord 8 rest
      readWords fuel { id with lsb := Fin.ofNat _ n } after
    else
      let after ← skipFieldValue field wt rest
      readWords fuel id after

/-- Decode recognized fixed64 fields with implicit defaults, skipping skippable unknown fields. -/
def uuid? (bs : Bytes) : Option UUID := readWords bs.length ⟨0, 0⟩ bs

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
  /-- Tag 1. `none` means the tag did not occur; an explicitly encoded empty string is held. -/
  host : Option String := none
  /-- Tag 2, packed only under the ancestor descriptor. -/
  entity : Option Nat := none
  /-- Instance or ancestor major. -/
  third : Option Nat := none
  /-- Major or ancestor resource. -/
  fourth : Option Nat := none
  /-- Current resource. -/
  fifth : Option Nat := none
  deriving DecidableEq, BEq

/-- Whether a protobuf field number is a known numeric scalar under the selected descriptor. -/
def knownUriNumeric (widths : Option Descriptor) (field : Nat) : Bool :=
  match widths with
  | some .packedAdapter => field == 2 || field == 3 || field == 4
  | _ => field == 2 || field == 3 || field == 4 || field == 5

/-- A missing width table is for comparing the merge-first interpretation only. With a selected
descriptor, every occurrence of a known repeated scalar is width-checked before last-value-wins
merging (`req~uri-data-model-proto-read-width-type-id~2`,
`req~uri-data-model-proto-read-width-instance-id~2`,
`req~uri-data-model-proto-read-width-version-major~2`,
`req~uri-data-model-proto-read-width-resource-id~2`, basics/uri.adoc:121–162). Well-formed unknown
fields and balanced groups are skipped by wire type; known fields with mismatched wire types
fail. -/
def fields? (widths : Option Descriptor) : Nat → Fields → Bytes → Option Fields
  | _, f, [] => some f
  | 0, _, _ :: _ => none
  | fuel + 1, f, x :: xs => do
    let (key, rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      guard (wt = 2)
      let (sbs, after) ← readBlock rest
      let host ← string? sbs
      fields? widths fuel { f with host := some host } after
    else if knownUriNumeric widths field then
      guard (wt = 0)
      let (n, after) ← readVar 5 rest
      guard (n < 2^32 && widths.all (fun d => decide (n < limit d key)))
      let next ← match field with
        | 2 => some { f with entity := some n }
        | 3 => some { f with third := some n }
        | 4 => some { f with fourth := some n }
        | 5 => some { f with fifth := some n }
        | _ => none
      fields? widths fuel next after
    else
      let after ← skipFieldValue field wt rest
      fields? widths fuel f after

/-- `dsn~uri-schema-generation-no-default~3`. Only current fields have implicit defaults. The
ancestor conversion needs all four ancestor fields (authority tag 1, packed identifier tag 2,
major tag 3, resource tag 4) and fails instead of defaulting when a tag does not occur. A held
tag 2 supplies both halves, including a zero half; an explicitly encoded empty authority or zero
scalar is held. -/
def convert? (d : Descriptor) (f : Fields) : Option UUri := do
  match d with
  | .current =>
    UUri.fromFields? (f.host.getD "") (f.entity.getD 0) (f.third.getD 0) (f.fourth.getD 0)
      (f.fifth.getD 0)
  | .packedAdapter =>
    let host ← f.host
    let n ← f.entity
    UUri.fromFields? host (n % 65536) (n / 65536) (← f.third) (← f.fourth)

/-- Select before reading. Reject over-wide occurrences without retrying a different layout. -/
def uri? (d : Descriptor) (bs : Bytes) : Option UUri :=
  (fields? (some d) bs.length {} bs).bind (convert? d)

/-- Merge a sequence of length-delimited `UUri` submessage fragments under descriptor `d`,
enforcing per-occurrence width checks across every fragment before descriptor conversion. -/
def mergeUUri? (d : Descriptor) (fragments : List Bytes) : Option UUri := do
  let acc ← fragments.foldlM (fun f bs => fields? (some d) bs.length f bs) {}
  convert? d acc

/-- UUriBatch is a sequence of length-delimited tag-1 messages. -/
def batch (us : List UUri) : Bytes := us.flatMap (fun u => block 10 (uri u))

/-- Decode a batch in order under one descriptor, skipping well-formed unknown fields and groups. -/
def batch? (d : Descriptor) : Nat → Bytes → Option (List UUri)
  | _, [] => some []
  | 0, _ :: _ => none
  | k + 1, x :: xs => do
    let (key, rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      guard (wt = 2)
      let (ubs, after) ← readBlock rest
      return (← uri? d ubs) :: (← batch? d k after)
    else
      let after ← skipFieldValue field wt rest
      batch? d k after

/-- Envelope check for one serialized `google.protobuf.Any`: every field key names a field number
in `1..= 2^29 - 1`, every body is complete and within its wire-type bounds (including well-nested
unknown groups), `type_url` (field 1) is length-delimited UTF-8 and `value` (field 2) is
length-delimited. Embedded application contents stay opaque and an unknown type URL is accepted. -/
def anyEnvelope : Nat → Bytes → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k + 1, x :: xs =>
    match readVar 5 (x :: xs) with
    | none => false
    | some (key, rest) =>
      let field := key / 8
      let wireType := key % 8
      if !keyValid key then false
      else if field = 1 then
        wireType == 2 && match readBlock rest with
          | some (bs, r) => (string? bs).isSome && anyEnvelope k r
          | none => false
      else if field = 2 then
        wireType == 2 && match readBlock rest with
          | some (_, r) => anyEnvelope k r
          | none => false
      else match skipFieldValue field wireType rest with
        | some r => anyEnvelope k r
        | none => false

/-- A decodable `google.protobuf.Any` envelope. -/
def anyValid (bs : Bytes) : Bool := anyEnvelope bs.length bs

/-- Decode a protobuf `int32` varint, including the ten-byte sign-extended negative form. -/
def int32? (n : Nat) : Option Int32 :=
  if n < 2^31 then some (Int32.ofNat n)
  else if 2^64 - 2^31 ≤ n ∧ n < 2^64 then some (Int32.ofInt ((n : Int) - 2^64))
  else none

/-- Encode a protobuf `int32` varint. Negative values use the ten-byte sign-extended form. -/
def int32Bytes (v : Int32) : Bytes :=
  varint 10 (if 0 ≤ v.toInt then v.toInt.toNat else (2^64 + v.toInt).toNat)

/-- Serialize all three UStatus fields, including present empty messages. Implicit presence elides
a zero code. -/
def status (s : UStatus) : Bytes :=
  (if s.code = 0 then [] else 8 :: int32Bytes s.code) ++
    (s.message.map (fun m => block 18 m.toUTF8.toList)).getD [] ++ s.details.flatMap (block 26)

/-- Shared wire representability for `UStatus`: UTF-8 message and every valid `Any` detail fit
below `2^31` (`req~ustatus-data-model-proto-write~2`, `req~ustatus-data-model-proto-read~2`). -/
def statusRepresentable (s : UStatus) : Bool :=
  s.message.all (fun m => decide (m.toUTF8.size < 2^31)) &&
  s.details.all (fun d => anyValid d && decide (d.length < 2^31))

/-- Checked `UStatus` protobuf writer enforcing `statusRepresentable`. -/
def writeStatus? (s : UStatus) : Option Bytes :=
  if statusRepresentable s then some (status s) else none

/-- Extract `UStatus` fields, skipping well-formed unknown fields and balanced groups by wire type.
An unrecognized signed code is retained. A detail that is not a decodable `Any` envelope fails
decoding, and it never implies success. -/
def readStatus : Nat → UStatus → Bytes → Option UStatus
  | _, s, [] => some s
  | 0, _, _ :: _ => none
  | k + 1, s, x :: xs => do
    let (key, rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      guard (wt = 0)
      let (n, after) ← readU64 rest
      let code ← int32? n
      readStatus k { s with code } after
    else if field = 2 then
      guard (wt = 2)
      let (sbs, after) ← readBlock rest
      let text ← string? sbs
      readStatus k { s with message := some text } after
    else if field = 3 then
      guard (wt = 2)
      let (dbs, after) ← readBlock rest
      guard (anyValid dbs)
      readStatus k { s with details := s.details ++ [dbs] } after
    else
      let after ← skipFieldValue field wt rest
      readStatus k s after

/-- Start with protobuf defaults. An omitted code decodes to `0` (`Ok`). -/
def status? (bs : Bytes) : Option UStatus := readStatus bs.length { code := 0 } bs

/-- Intermediate accumulator for `UAttributes` protobuf decoding across merged submessage fragments
(`uattributes.proto:29–73`). Every occurrence of `payload_encoding_id` (tag 12) and every numeric
occurrence in nested `source`/`sink` `UUri` fragments is width-checked before merging. -/
structure WireAttributes where
  /-- Field 1 (`UUID`), merged across fragments. -/
  id : Option UUID := none
  /-- Field 2 (`UMessageType`), signed 32-bit open enum. -/
  kind : Int32 := 0
  /-- Field 3 (`UUri`), merged across fragments before descriptor conversion. -/
  source : Option Fields := none
  /-- Field 4 (`UUri`), merged across fragments before descriptor conversion. -/
  sink : Option Fields := none
  /-- Field 5 (`UPriority`), signed 32-bit open enum. -/
  priority : Int32 := 0
  /-- Field 6 (`uint32`), proto3 implicit presence. -/
  ttl : Fin (2^32) := 0
  /-- Field 7 (`optional uint32`), explicit presence. -/
  permissionLevel : Option (Fin (2^32)) := none
  /-- Field 8 (`optional UCode`), signed 32-bit open enum. -/
  commstatus : Option Int32 := none
  /-- Field 9 (`optional UUID`), merged across fragments. -/
  requestId : Option UUID := none
  /-- Field 10 (`optional string`), strict UTF-8. -/
  token : Option String := none
  /-- Field 11 (`optional string`), strict UTF-8. -/
  traceparent : Option String := none
  /-- Field 12 (`optional uint32`), every occurrence width-checked `< 65536`. -/
  encoding : Option Id16 := none
  deriving DecidableEq, BEq

/-- Finalized `UAttributes` wire record after `UUri` conversion on merged `source`/`sink`. -/
structure DecodedAttributes where
  /-- Field 1. -/
  id : Option UUID := none
  /-- Field 2. -/
  kind : Int32 := 0
  /-- Field 3. -/
  source : Option UUri := none
  /-- Field 4. -/
  sink : Option UUri := none
  /-- Field 5. -/
  priority : Int32 := 0
  /-- Field 6. -/
  ttl : Fin (2^32) := 0
  /-- Field 7. -/
  permissionLevel : Option (Fin (2^32)) := none
  /-- Field 8. -/
  commstatus : Option Int32 := none
  /-- Field 9. -/
  requestId : Option UUID := none
  /-- Field 10. -/
  token : Option String := none
  /-- Field 11. -/
  traceparent : Option String := none
  /-- Field 12. -/
  encoding : Option Id16 := none
  deriving DecidableEq, BEq

/-- Decoded `UMessage` wire record (`umessage.proto:27–35`). -/
structure WireMessage where
  /-- Field 1 (`UAttributes`); omitted or empty field 1 yields default attributes. -/
  attributes : DecodedAttributes
  /-- Field 2 (`optional bytes`), preserving absence versus present empty bytes. -/
  payload : Option Bytes := none
  deriving DecidableEq, BEq

/-- Parse and merge one `UAttributes` byte fragment into `a`, enforcing per-occurrence width checks
on `payload_encoding_id` (`req~uattributes-data-model-proto-read-width~2`) and on every nested
`source`/`sink` `UUri` fragment, while skipping well-formed unknown fields and balanced groups. -/
def readAttributes (d : Descriptor) : Nat → WireAttributes → Bytes → Option WireAttributes
  | _, a, [] => some a
  | 0, _, _ :: _ => none
  | fuel + 1, a, x :: xs => do
    let (key, rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let field := key / 8
    let wt := key % 8
    match field with
    | 1 =>
      guard (wt = 2)
      let (ubs, after) ← readBlock rest
      let id ← readWords ubs.length (a.id.getD ⟨0, 0⟩) ubs
      readAttributes d fuel { a with id := some id } after
    | 2 =>
      guard (wt = 0)
      let (n, after) ← readU64 rest
      let kind ← int32? n
      readAttributes d fuel { a with kind } after
    | 3 =>
      guard (wt = 2)
      let (ubs, after) ← readBlock rest
      let f ← fields? (some d) ubs.length (a.source.getD {}) ubs
      readAttributes d fuel { a with source := some f } after
    | 4 =>
      guard (wt = 2)
      let (ubs, after) ← readBlock rest
      let f ← fields? (some d) ubs.length (a.sink.getD {}) ubs
      readAttributes d fuel { a with sink := some f } after
    | 5 =>
      guard (wt = 0)
      let (n, after) ← readU64 rest
      let priority ← int32? n
      readAttributes d fuel { a with priority } after
    | 6 =>
      guard (wt = 0)
      let (n, after) ← readVar 5 rest
      if h : n < 2^32 then readAttributes d fuel { a with ttl := ⟨n, h⟩ } after else none
    | 7 =>
      guard (wt = 0)
      let (n, after) ← readVar 5 rest
      if h : n < 2^32 then readAttributes d fuel { a with permissionLevel := some ⟨n, h⟩ } after
      else none
    | 8 =>
      guard (wt = 0)
      let (n, after) ← readU64 rest
      let c ← int32? n
      readAttributes d fuel { a with commstatus := some c } after
    | 9 =>
      guard (wt = 2)
      let (ubs, after) ← readBlock rest
      let rid ← readWords ubs.length (a.requestId.getD ⟨0, 0⟩) ubs
      readAttributes d fuel { a with requestId := some rid } after
    | 10 =>
      guard (wt = 2)
      let (sbs, after) ← readBlock rest
      let tok ← string? sbs
      readAttributes d fuel { a with token := some tok } after
    | 11 =>
      guard (wt = 2)
      let (sbs, after) ← readBlock rest
      let tr ← string? sbs
      readAttributes d fuel { a with traceparent := some tr } after
    | 12 =>
      guard (wt = 0)
      let (n, after) ← readVar 5 rest
      if h : n < 65536 then readAttributes d fuel { a with encoding := some ⟨n, h⟩ } after
      else none
    | _ =>
      let after ← skipFieldValue field wt rest
      readAttributes d fuel a after

/-- Finalize merged `UAttributes` fragments by converting `source` and `sink` under `d`. -/
def finalizeAttributes (d : Descriptor) (a : WireAttributes) : Option DecodedAttributes := do
  let src ← a.source.mapM (convert? d)
  let dst ← a.sink.mapM (convert? d)
  return ⟨a.id, a.kind, src, dst, a.priority, a.ttl, a.permissionLevel, a.commstatus,
    a.requestId, a.token, a.traceparent, a.encoding⟩

/-- Decode a standalone `UAttributes` protobuf message under descriptor `d`. -/
def uattributes? (d : Descriptor) (bs : Bytes) : Option DecodedAttributes :=
  (readAttributes d bs.length {} bs).bind (finalizeAttributes d)

/-- Parse a `UMessage` wire stream, merging repeated field-1 (`attributes`) fragments and retaining
explicit presence on field 2 (`payload`), while skipping well-formed unknown fields and groups. -/
def readMessage (d : Descriptor) :
    Nat → WireAttributes × Option Bytes → Bytes → Option (WireAttributes × Option Bytes)
  | _, acc, [] => some acc
  | 0, _, _ :: _ => none
  | fuel + 1, (attrs, pay), x :: xs => do
    let (key, rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field = 1 then
      guard (wt = 2)
      let (abs, after) ← readBlock rest
      let attrs' ← readAttributes d abs.length attrs abs
      readMessage d fuel (attrs', pay) after
    else if field = 2 then
      guard (wt = 2)
      let (pbs, after) ← readBlock rest
      readMessage d fuel (attrs, some pbs) after
    else
      let after ← skipFieldValue field wt rest
      readMessage d fuel (attrs, pay) after

/-- Full `UMessage` protobuf byte decoder (`req~umessage-data-model-proto-read~1`): connects the
enclosing message reader and submessage merges directly to every nested `UAttributes` and `UUri`
per-occurrence width check. -/
def umessage? (d : Descriptor) (bs : Bytes) : Option WireMessage := do
  let (attrs, pay) ← readMessage d bs.length (({} : WireAttributes), none) bs
  let decoded ← finalizeAttributes d attrs
  return { attributes := decoded, payload := pay }

/-- Current-descriptor protobuf writer for `DecodedAttributes`, preserving optional defaults,
signed open enums and nested fields (`req~uattributes-data-model-proto-write~2`). -/
def uattributes (a : DecodedAttributes) : Bytes :=
  (a.id.map (fun i => block 10 (uuid i))).getD [] ++
  (if a.kind = 0 then [] else 16 :: int32Bytes a.kind) ++
  (a.source.map (fun u => block 26 (uri u))).getD [] ++
  (a.sink.map (fun u => block 34 (uri u))).getD [] ++
  (if a.priority = 0 then [] else 40 :: int32Bytes a.priority) ++
  scalar 48 a.ttl.val ++
  (a.permissionLevel.map (fun n => 56 :: varint 5 n.val)).getD [] ++
  (a.commstatus.map (fun c => 64 :: int32Bytes c)).getD [] ++
  (a.requestId.map (fun i => block 74 (uuid i))).getD [] ++
  (a.token.map (fun s => block 82 s.toUTF8.toList)).getD [] ++
  (a.traceparent.map (fun s => block 90 s.toUTF8.toList)).getD [] ++
  (a.encoding.map (fun e => 96 :: varint 5 e.val)).getD []

/-- Representability predicate for current-descriptor `DecodedAttributes` protobuf writing. -/
def attributesRepresentable (a : DecodedAttributes) : Bool :=
  a.source.all (fun u => decide (u.authorityName.toUTF8.size < 2^31 ∧ (uri u).length < 2^31)) &&
  a.sink.all (fun u => decide (u.authorityName.toUTF8.size < 2^31 ∧ (uri u).length < 2^31)) &&
  a.token.all (fun s => decide (s.toUTF8.size < 2^31)) &&
  a.traceparent.all (fun s => decide (s.toUTF8.size < 2^31))

/-- Checked current-descriptor `UAttributes` protobuf writer. -/
def writeAttributes? (a : DecodedAttributes) : Option Bytes :=
  if attributesRepresentable a then some (uattributes a) else none

/-- Current-descriptor protobuf writer for `WireMessage`, preserving absence versus present empty
payload (`req~umessage-data-model-proto-write~1`). -/
def umessage (m : WireMessage) : Bytes :=
  let ab := uattributes m.attributes
  (if ab.isEmpty then [] else block 10 ab) ++ (m.payload.map (block 18)).getD []

/-- Representability predicate for current-descriptor `WireMessage` protobuf writing. -/
def messageRepresentable (m : WireMessage) : Bool :=
  attributesRepresentable m.attributes && decide ((uattributes m.attributes).length < 2^31) &&
  m.payload.all (fun p => decide (p.length < 2^31))

/-- Checked current-descriptor `UMessage` protobuf writer. -/
def writeMessage? (m : WireMessage) : Option Bytes :=
  if messageRepresentable m then some (umessage m) else none

/-! ## Bridges from decoded protobuf records to wire-agnostic checked submission -/

/-- Lossless adapter from byte-decoded `DecodedAttributes` to `UPProtocol.Basics.Raw`, preserving
open enums, optional defaults and narrow payload encoding IDs
(`req~uattributes-data-model-proto-read~2`). -/
def rawOfDecoded (a : DecodedAttributes) : Raw :=
  ⟨a.kind, a.id, a.source, a.sink, a.priority, a.ttl, a.permissionLevel, a.token, a.requestId,
    a.commstatus, a.traceparent, a.encoding.map fun e => [Fin.ofNat _ e.val]⟩

/-- Convert typed `UAttributes` to `DecodedAttributes` for protobuf writing. -/
def toDecoded (a : UAttributes) : DecodedAttributes :=
  ⟨a.id, (descriptor a.kind).1, a.source, a.sink, a.priority, a.ttl, a.permissionLevel,
    a.commstatus, a.requestId, a.token, a.traceparent, a.encoding⟩

/-- Checked submission of a decoded `WireMessage` under an explicit traceparent policy. -/
def sendWireWith (policy : TraceExtensionPolicy) (m : WireMessage)
    (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) : Decision :=
  sendRawWith policy (rawOfDecoded m.attributes) m.payload early inside failure

/-- Checked submission of a decoded `WireMessage` under `knownPrefixPolicy`. -/
def sendWire (m : WireMessage) (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) : Decision :=
  sendWireWith knownPrefixPolicy m early inside failure

/-- Decode `UMessage` bytes under `d` and run checked submission only on success; malformed bytes
return `none` before send validation runs (`req~umessage-data-model-proto-read~1`). -/
def sendBytesWith (d : Descriptor) (policy : TraceExtensionPolicy) (bs : Bytes)
    (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) : Option Decision :=
  (umessage? d bs).map fun m => sendWireWith policy m early inside failure

/-- Decode `UMessage` bytes under `d` and run checked submission under `knownPrefixPolicy`. -/
def sendBytes (d : Descriptor) (bs : Bytes) (early : Option (RefusalCode × Nat))
    (inside : Bool) (failure : Option (RefusalCode × Nat)) : Option Decision :=
  sendBytesWith d knownPrefixPolicy bs early inside failure

/-! ## Registrations with the wire-agnostic hooks -/

/-- Protobuf payload encoding identifier (`basics/payload_encoding_registry.adoc`). -/
def encodingId : Id16 := 2

/-- Protobuf registration of the `UStatus` payload hook. A protobuf message with no fields
serializes to zero octets, so `encodeEmpty` is `[]`. -/
def statusCodec : StatusCodec := ⟨encodingId, statusRepresentable, status, status?, []⟩

/-- Protobuf registration of the example method contracts: `reading` is one `uint32` field 1. -/
def rpcCodec : UPProtocol.Basics.Rpc.Codec :=
  { statusCodec with reading := fun n => scalar 8 n.val }

/-! ## Explicit-default rendering of format-neutral schema fields -/

mutual
/-- Render one schema field with an explicit key, emitting defaults (including zero and empty)
with up to ten varint groups. -/
def renderField : Field → Bytes
  | .scalar t v => varint 10 (8 * t) ++ varint 10 v
  | .bytes t b => varint 10 (8 * t + 2) ++ varint 10 b.length ++ b
  | .fixed64 t v =>
    varint 10 (8 * t + 1) ++ (List.range 8).map fun i => (v.toNat / 256^i).toUInt8
  | .message t fs =>
    varint 10 (8 * t + 2) ++ varint 10 (renderFields fs).length ++ renderFields fs

/-- Render schema fields in order. -/
def renderFields : List Field → Bytes
  | [] => []
  | f :: fs => renderField f ++ renderFields fs
end

end UPProtocol.Wires.Protobuf

namespace UPProtocol.Wires.Protobuf.External

open UPProtocol.Basics

/-- Descriptor choice is made by the direction of travel, never by trial decoding. -/
inductive Schema where
  /-- Current five-field address. -/
  | split
  /-- All ancestor fields physically present. -/
  | strict
  /-- Explicitly negotiated proto3 defaults. -/
  | implicitLegacy
  deriving DecidableEq

/-- The observation retains raw occurrence information for diagnostics. -/
def addressView (schema : Schema) (bs : Bytes) : Option (Fields × UUri) := do
  let d := if schema == .split then Descriptor.current else .packedAdapter
  let f ← fields? (some d) bs.length {} bs
  let used := if schema == .implicitLegacy then
      { f with host := some (f.host.getD ""), entity := some (f.entity.getD 0),
               third := some (f.third.getD 0), fourth := some (f.fourth.getD 0) }
    else f
  return (f, ← convert? d used)

/-- Host substitution and bidirectional instance checking happen after raw interpretation. -/
def projectAddress (schema : Schema) (trusted : String) (rows : List (Id16 × Id16))
    (bs : Bytes) : Option UUri := do
  let (_, u) ← addressView schema bs
  guard (decide (rows.map Prod.fst).Nodup && decide (rows.map Prod.snd).Nodup)
  let actual ← rows.lookup u.instanceId
  guard ((rows.map Prod.swap).lookup actual == some u.instanceId)
  let v := { u with instanceId := actual,
                    authorityName := if u.authorityName.isEmpty then trusted else u.authorityName }
  guard (v.wellFormed && !v.authorityName.isEmpty && v.authorityName != "*" &&
    v.typeId != 65535 && v.instanceId != 0 && v.instanceId != 65535 && v.major != 255 &&
    v.resourceId != 65535)
  return v

/-- Reverse projection emits mandatory zero fields in strict mode and checks its own image. -/
def emitAddress (schema : Schema) (u : UUri) : Option Bytes := do
  guard (u.authorityName.toUTF8.size < 2^31)
  let field := fun (k : UInt8) (v : Nat) =>
    if schema == .strict then k :: varint 5 v else scalar k v
  let host := if schema == .strict || !u.authorityName.isEmpty then
      block 10 u.authorityName.toUTF8.toList else []
  let bs := if schema == .split then uri u else
    host ++ field 16 (u.typeId.val + 65536 * u.instanceId.val) ++
      field 24 u.major.val ++ field 32 u.resourceId.val
  guard ((addressView schema bs).map Prod.snd == some u)
  return bs

/-- Envelope identity includes generation and schema, distinct from payload packing. -/
structure Codec where
  /-- Negotiated outer codec. -/
  envelope : Nat
  /-- Installed generation. -/
  generation : Nat
  /-- Directional endpoint grammar. -/
  schema : Schema
  deriving DecidableEq

/-- Payload labels derive from packing, never from the envelope codec. -/
def payloadLabel (packed : Bool) : Nat := if packed then 1 else 2

/-- Route capability is independent of understanding an opaque payload. Only a
process-local SHM reference is confined to its original domain. Interpretation
requires an assigned portable ID or an applicable contract/private agreement. -/
def encodingGate (agreed : List Nat) (forwarding sameDomain : Bool) (n : Nat) : Bool :=
  agreed.contains n && n < 65536 &&
    (if forwarding then n != 8 || sameDomain else n ≤ 7 || (0xF000 ≤ n && n < 65535))

/-- An allowed opaque hop carries the original bytes and identifier without decoding. -/
def carry (routes : List Nat) (sameDomain : Bool) (n : Nat) (bs : Bytes) :
    Option (Nat × Bytes) :=
  if encodingGate routes true sameDomain n then some (n,bs) else none

/-- One allocation account covers repeated elements, nested backing and group context. -/
structure Budget where
  /-- Bytes still available including reserve growth. -/
  remaining : Nat
  /-- Permitted field occurrences. -/
  elements : Nat
  /-- Maximum nested scope. -/
  depth : Nat
  deriving DecidableEq

/-- Charge before reserve. Old and new capacities coexist during growth. -/
def chargeGrowth (s : Budget) (bytes old new : Nat) : Option Budget :=
  if s.elements = 0 ∨ old > new ∨ bytes + new > s.remaining then none
  else some { s with remaining := s.remaining - (bytes + new) + old, elements := s.elements - 1 }

/-- Descend only into descriptor-declared children. Payloads remain opaque. -/
inductive ObjectKind where
  /-- A message contains attributes. -/
  | message
  /-- Attributes contain UUIDs and URIs. -/
  | attributes
  /-- Status details contain Any envelopes. -/
  | status
  /-- UUID, UUri or Any. -/
  | leaf
  deriving DecidableEq

/-- Length delimiters alone never establish a nested object. -/
def nested : ObjectKind → Nat → Option ObjectKind
  | .message, 1 => some .attributes
  | .attributes, n => if [1,3,4,9].contains n then some .leaf else none
  | .status, 3 => some .leaf
  | _, _ => none

/-- Walk fields before expansion. Groups close on the exact number, never by depth alone.
A caller supplies the item cost for its descriptor, including backing growth. -/
def scanTree (cost : Nat → Nat) :
    ObjectKind → Nat → Budget → List Nat → Bytes → Option Budget
  | _, _, b, [], [] => some b
  | _, 0, _, _, _ | _, _, _, _ :: _, [] => none
  | schema, fuel + 1, b, stack, x :: xs => do
    let (key, rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let n := key / 8
    let wt := key % 8
    let a ← chargeGrowth b (cost n) 0 0
    if wt == 3 then
      guard (stack.length < min 64 b.depth)
      scanTree cost schema fuel a (n :: stack) rest
    else if wt == 4 then
      guard (stack.head? == some n)
      scanTree cost schema fuel a stack.tail rest
    else if wt == 2 then
      let (len, body) ← readVar 5 rest
      guard (len < 2^31 && len ≤ body.length && len ≤ a.remaining)
      let paid := { a with remaining := a.remaining - len }
      let child := if stack.isEmpty then nested schema n else none
      let next ← match child with
        | none => some paid
        | some kind => do
          guard (paid.depth > 0)
          let sub ← scanTree cost kind fuel {paid with depth := paid.depth - 1} [] (body.take len)
          pure {sub with depth := paid.depth}
      scanTree cost schema fuel next stack (body.drop len)
    else scanTree cost schema fuel a stack (← skipFieldValue n wt rest)

/-- Merge singular Any fields in wire order. A present empty value replaces an earlier
one. Unknown fields and groups do not change the selected scalar values. -/
def anyFields : Nat → Option String → Option Bytes → Bytes →
    Option (Option String × Option Bytes)
  | _, url, value, [] => some (url,value)
  | 0, _, _, _ :: _ => none
  | k+1, url, value, x :: xs => do
    let (key,rest) ← readVar 5 (x :: xs)
    guard (keyValid key)
    let field := key / 8
    let wt := key % 8
    if field == 1 || field == 2 then
      guard (wt == 2)
      let (bs,after) ← readBlock rest
      if field == 1 then anyFields k (some (← string? bs)) value after
      else anyFields k url (some bs) after
    else anyFields k url value (← skipFieldValue field wt rest)

/-- A typed contract requires the final exact URL and an explicit value. Preflight the
group stack at the same limit as the other external codec entry points. -/
def typedValue (name : String) (bs : Bytes) : Option Bytes := do
  guard (!name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '.' || c == '_'))
  let _ ← scanTree (fun _ => 0) .leaf bs.length ⟨bs.length,bs.length,64⟩ [] bs
  let (url,value) ← anyFields bs.length none none bs
  guard (url == some ("type.googleapis.com/" ++ name))
  value

/-- The top-level message shares all remaining credits with its nested objects. -/
def scanFields (cost : Nat → Nat) := scanTree cost .message

/-- Distinguish missing attributes from an explicit empty submessage. -/
def messageParts : Nat → Bool → Bytes → Option Bool
  | _, seen, [] => some seen
  | 0, _, _ :: _ => none
  | fuel + 1, seen, b :: bs => do
    let (key,rest) ← readVar 5 (b :: bs)
    guard (keyValid key)
    messageParts fuel (seen || key == 10) (← skipFieldValue (key / 8) (key % 8) rest)

/-- Freeze identity and physical size before decode, then validate the merged open kind. -/
def checkedMessage (expected supplied : Codec) (size : Option Nat) (budget : Budget)
    (bs : Bytes) : Option WireMessage := do
  guard (expected == supplied && expected.envelope == encodingId.val &&
    expected.schema == .split && size == some bs.length &&
    bs.length < 2^31 && bs.length ≤ budget.remaining)
  let _ ← scanFields (fun _ => 16) bs.length budget [] bs
  guard (messageParts bs.length false bs == some true)
  let m ← umessage? .current bs
  guard ([1,2,3,4].contains m.attributes.kind)
  return m

/-- Bounded output with a separately observable scrubbed region. -/
structure Output where
  /-- Original bytes plus successful output only. -/
  committed : Bytes
  /-- Cleared initialized but uncommitted storage. -/
  wiped : Bytes
  /-- Cleared temporary storage. -/
  scratch : Bytes
  /-- Callback and budget both succeeded. -/
  ok : Bool
  deriving DecidableEq

/-- Check the wide total before appending. A failed callback never commits its partial tail. -/
def appendChecked (saved written scratch : Bytes) (measured : Option Nat)
    (cap overhead : Nat) (callback : Bool) : Output :=
  let clean := List.replicate scratch.length (0 : UInt8)
  if callback && measured == some written.length && written.length < 2^31 &&
      saved.length + written.length + overhead ≤ min cap (2^31 - 1) then
    ⟨saved ++ written, [], clean, true⟩
  else ⟨saved, List.replicate written.length 0, clean, false⟩

/-- Actual message emission retains all twelve attributes and the optional payload. -/
def appendMessage (m : WireMessage) (packed : Bool) (saved : Bytes) (cap h : Nat) :
    Option Output := do
  guard (m.attributes.encoding.isSome == m.payload.isSome &&
    m.payload.all fun p => m.attributes.encoding.map Fin.val == some (payloadLabel packed) &&
      (!packed || anyValid p))
  let bs ← writeMessage? m
  return appendChecked saved bs [] (some bs.length) cap h true

/-- Length-prefixed blocks are checked before combining a batch or allocating a detail. -/
def blockCost (n : Nat) : Option Nat :=
  if n < 2^31 then some (1 + (varint 5 n).length + n) else none

/-- Include the initialized prefix and all protection bytes in a wide total. -/
def fitBlocks (sizes : List Nat) (count saved overhead limit : Nat) : Option Nat := do
  guard (sizes.length ≤ count)
  let costs ← sizes.mapM blockCost
  let n := saved + overhead + costs.sum
  guard (n ≤ limit && n < 2^31)
  return n

/-- Charge each nested Any before handing the complete status to the typed decoder. -/
def statusBounded (s : Budget) (bs : Bytes) : Option UStatus := do
  guard (bs.length ≤ s.remaining && bs.length < 2^31)
  let _ ← scanTree (fun _ => 16) .status bs.length s [] bs
  status? bs

/-- Inversion validates both the emitted descriptor and the exact forward projection. -/
def returnAddress (schema : Schema) (host : String) (rows : List (Id16 × Id16))
    (u : UUri) : Option Bytes := do
  let external ← (rows.map Prod.swap).lookup u.instanceId
  let bs ← emitAddress schema {u with instanceId := external}
  guard (projectAddress schema host rows bs == some u)
  return bs

/-- Reject missing reply images and stale calls without manufacturing a new lifetime. -/
def replyRoute (schema : Schema) (host : String) (rows : List (Id16 × Id16))
    (sender recipient : UUri) (birth now ttl : Nat) : Option (Bytes × Bytes × Nat) := do
  guard (birth ≤ now && 0 < ttl && now < birth + ttl && ttl < 2^32)
  return (← returnAddress schema host rows recipient, ← returnAddress schema host rows sender,
    birth + ttl - now)

end UPProtocol.Wires.Protobuf.External
