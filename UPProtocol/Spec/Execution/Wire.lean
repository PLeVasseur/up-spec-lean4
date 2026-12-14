import UPProtocol.Spec.Prelude
import UPProtocol.Spec.Basics.Proto

/-!
# Shared execution projections

## Main definitions
`Uri` uses decoded fields. `RawCode` and `ReceivedStatus` reuse the signed 32-bit wire status
representation from `UPProtocol.Spec.Basics.Proto` so unrecognized signed codes (such as `17`
or `-1`) reach callers intact while outbound `Status` codes remain canonical `UCode`.
`Proto` writes small protobuf field numbers and uint64 values.

## up-spec References
* basics/uri.adoc, req~uri-data-model-proto-read-width-version-major~2
* basics/error_model.adoc:196,208-214, `dsn~service-error-model-failed-rpc~3`
* basics/uattributes.adoc:750, `dsn~up-attributes-response-commstatus-unrecognized~1`
* up-core-api/uprotocol/v1/uri.proto, ustatus.proto, uuid.proto
-/

namespace UPProtocol.Execution

/-- Post-decoding UUri. Host grammar, normalization and lossless width checks precede this API. -/
structure Uri where
  /-- Authority name. -/
  host : String
  /-- Service type. -/
  service : UInt16
  /-- Instance number. -/
  instanceId : UInt16
  /-- Major version. -/
  major : UInt8
  /-- Resource number. -/
  resource : UInt16
  deriving DecidableEq, Repr

/-- Checked-use rule after host and width decoding, even for filters (uri.adoc §instance). -/
def Uri.valid (u : Uri) : Bool := u.instanceId != 0

/-- No wildcard component. Empty authority refers to the local system. -/
def Uri.concrete (u : Uri) : Bool :=
  u.valid && u.host != "*" && u.service != 65535 && u.instanceId != 65535 &&
    u.major != 255 && u.resource != 65535

/-- RPC method address. -/
def Uri.method (u : Uri) : Bool :=
  u.concrete && u.resource > 0 && u.resource < 32768

/-- Reply-to or notification sink. -/
def Uri.reply (u : Uri) : Bool := u.concrete && u.resource == 0

/-- Concrete publisher address. -/
def Uri.topic (u : Uri) : Bool := u.concrete && u.resource ≥ 32768

/-- Match a pattern against an address in a common authority context. -/
def Uri.accepts (p u : Uri) : Bool :=
  p.valid && u.valid && (p.host == "*" || p.host == u.host) &&
  (p.service == 65535 || p.service == u.service) &&
  (p.instanceId == 65535 || p.instanceId == u.instanceId) &&
  (p.major == 255 || p.major == u.major) &&
  (p.resource == 65535 || p.resource == u.resource)

/-- Opaque payload or encoded submessage. -/
abbrev Bytes := List UInt8

/-- Signed 32-bit wire commstatus code, retaining unrecognized codes. -/
abbrev RawCode := Int32

/-- Lift a canonical outbound `UCode` to its signed 32-bit wire number (`Basics.Proto.ofUCode`). -/
def RawCode.ofUCode (c : UCode) : RawCode := UPProtocol.Basics.Proto.ofUCode c

/-- Recover the canonical `UCode`, or `none` for any retained unrecognized signed number. -/
def RawCode.toUCode? (c : RawCode) : Option UCode :=
  if 0 ≤ c.toInt then UCode.ofNat? c.toInt.toNat else none

/-- True iff the received signed status is effective `Ok` (`0`). -/
def RawCode.isOk (c : RawCode) : Bool := c == 0

/-- Outbound canonical UStatus, preserving the encoded Any details. -/
structure Status where
  /-- Canonical code. -/
  code : UCode
  /-- Developer text. -/
  message : Option String := none
  /-- Encoded Any values. -/
  details : List Bytes := []
  deriving DecidableEq, Repr

/-- Received UStatus at the wire boundary, retaining unrecognized signed 32-bit codes,
isomorphic to `UPProtocol.Basics.Proto.UStatus`. -/
structure ReceivedStatus where
  /-- Raw signed 32-bit code (`0..16` canonical; any other value retained verbatim). -/
  code : RawCode
  /-- Developer text. -/
  message : Option String := none
  /-- Encoded Any values. -/
  details : List Bytes := []
  deriving DecidableEq, Repr

/-- Project a received status to `Basics.Proto.UStatus`. -/
def ReceivedStatus.toBasics (s : ReceivedStatus) : UPProtocol.Basics.Proto.UStatus :=
  ⟨s.code, s.message, s.details⟩

/-- Import a `Basics.Proto.UStatus` into the execution layer. -/
def ReceivedStatus.ofBasics (s : UPProtocol.Basics.Proto.UStatus) : ReceivedStatus :=
  ⟨s.code, s.message, s.details⟩

/-- Lift a canonical outbound `Status` to a `ReceivedStatus`. -/
def Status.toReceived (s : Status) : ReceivedStatus :=
  ⟨RawCode.ofUCode s.code, s.message, s.details⟩

/-- Raw UUID halves. -/
structure Id where
  /-- Most significant bits. -/
  high : UInt64
  /-- Least significant bits. -/
  low : UInt64
  deriving DecidableEq, Repr

/-- Unsigned most significant 48 bits of a UUIDv7, in milliseconds. -/
def Id.created (id : Id) : Nat := id.high.toNat / 65536

/-- Version 7 and the RFC variant. -/
def Id.valid (id : Id) : Bool :=
  id.high.toNat / 4096 % 16 == 7 && id.low.toNat / 2^62 == 2

namespace Proto

private def digits : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, v =>
    if v < 128 then [v.toUInt8] else (128 + v % 128).toUInt8 :: digits n (v / 128)

/-- Base-128 encoding for nonnegative wire values through 64 bits. -/
def varint (v : Nat) : Bytes := digits 10 v

/-- Varint field including explicit zero. -/
def scalar (tag v : Nat) : Bytes := varint (8 * tag) ++ varint v

/-- Length-delimited field including present empty values. -/
def blob (tag : Nat) (b : Bytes) : Bytes := varint (8 * tag + 2) ++ varint b.length ++ b

/-- Little-endian fixed64 field. -/
def fixed (tag : Nat) (v : UInt64) : Bytes :=
  varint (8 * tag + 1) ++ (List.range 8).map fun i => (v.toNat / 256^i).toUInt8

/-- Current five-field descriptor, including any explicit defaults. -/
def uri (u : Uri) : Bytes :=
  blob 1 u.host.toUTF8.data.toList ++ scalar 2 u.service.toNat ++
    scalar 3 u.instanceId.toNat ++ scalar 4 u.major.toNat ++ scalar 5 u.resource.toNat

/-- Canonical outbound UStatus with optional message and repeated details. -/
def status (s : Status) : Bytes :=
  scalar 1 s.code.toNat ++ s.message.toList.flatMap (fun m => blob 2 m.toUTF8.data.toList) ++
    s.details.flatMap (blob 3)

/-- Wire-encoded signed `UStatus` delegating to `Basics.Proto.status`. -/
def receivedStatus (s : ReceivedStatus) : Bytes :=
  UPProtocol.Basics.Proto.status s.toBasics

end Proto
end UPProtocol.Execution
