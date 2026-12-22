import UPProtocol.Spec.Prelude
import UPProtocol.Spec.Basics.Fields
import UPProtocol.Spec.Basics.Status
import UPProtocol.Spec.Basics.UUri

/-!
# Shared execution projections

## Main definitions
`Uri` enforces both instance validity and canonical host-only grammar + 128-character authority
length (`validHost`, delegating to `UPProtocol.Basics.UUri.hostOnly`) at `Uri.valid`, with
proof-carrying checked constructors `ValidHost` and `Uri.checked`. `RawCode` and `ReceivedStatus`
reuse the signed 32-bit status representation of the wire-format-agnostic
`UPProtocol.Basics.UStatus` so unrecognized signed codes (such as `17` or `-1`) reach callers
intact while outbound `Status` codes remain canonical `UCode`. `Uri.fields` and `Status.fields`
project to the shared format-neutral schema layouts `UPProtocol.Basics.uriFields` and
`UPProtocol.Basics.statusFields`; no serialized wire format is named in this layer, and service
contracts receive any byte codec they need as a `UPProtocol.Basics.StatusCodec` hook.

## up-spec References
* `basics/uri.adoc`: `req~uri-data-model-proto-read-width-version-major~2`,
  `dsn~uri-authority-name-length~2`, `dsn~uri-authority-name-length-reject~1`,
  `dsn~uri-host-only~3`, `dsn~uri-host-only-reject~2`
* `basics/error_model.adoc`: `dsn~service-error-model-failed-rpc~3`
* `basics/uattributes.adoc`: `dsn~up-attributes-response-commstatus-unrecognized~1`
* `basics/payload_encoding_registry.adoc` (payload encoding declared apart from the model)
* `up-core-api/uprotocol/v1/{uri,ustatus,uuid}.proto`
-/

namespace UPProtocol.Execution

/-- Allowed lowercase unreserved character in a non-literal authority. -/
def hostChar (c : Char) : Bool :=
  c.isLower || c.isDigit || c == '-' || c == '.' || c == '_' || c == '~'

/-- Canonical authority validation matching `UPProtocol.Basics.UUri.hostOnly` and the
128-character limit (`dsn~uri-authority-name-length~2`, `dsn~uri-authority-name-length-reject~1`,
`dsn~uri-host-only~3`, `dsn~uri-host-only-reject~2`): length `≤ 128`, no slash, and either
empty (local authority), wildcard `"*"`, lowercase unreserved host/IPv4, or bracketed
RFC 3986 IP literal delegated to `UPProtocol.Basics.UUri.hostOnly`. -/
def validHost (s : String) : Bool :=
  let cs := s.toList
  cs.length ≤ 128 &&
    match cs with
    | [] => true
    | ['*'] => true
    | '[' :: _ => UPProtocol.Basics.UUri.hostOnly s && !cs.contains '/'
    | _ => cs.all hostChar

/-- Proof-carrying validated authority name. -/
abbrev ValidHost := { s : String // validHost s = true }

/-- Post-decoding UUri. Checked operations validate both authority grammar/length and
nonzero `instanceId` via `Uri.valid` (or construct a proof-carrying `ValidUri` via
`Uri.checked`). -/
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

/-- Project an execution `Uri` to the canonical Layer-1 `UPProtocol.Basics.UUri`. -/
def Uri.toBasics (u : Uri) : UPProtocol.Basics.UUri :=
  ⟨u.host, ⟨u.service.toNat, u.service.toNat_lt⟩,
    ⟨u.instanceId.toNat, u.instanceId.toNat_lt⟩,
    ⟨u.major.toNat, u.major.toNat_lt⟩,
    ⟨u.resource.toNat, u.resource.toNat_lt⟩⟩

/-- Checked-use rule at the decoded boundary (`dsn~uri-entity-instance-id-reject~1`): enforces
both host-only grammar + 128-character authority limit (`validHost`) and `instanceId ≠ 0`,
matching `UPProtocol.Basics.UUri.wellFormed` identically. -/
def Uri.valid (u : Uri) : Bool := validHost u.host && u.instanceId != 0

/-- Proof-carrying checked `Uri` at the decoded boundary. -/
abbrev ValidUri := { u : Uri // u.valid = true }

/-- Checked `Uri` constructor enforcing authority grammar, 128-character limit, and nonzero
`instanceId` at entry (`dsn~uri-entity-instance-id-reject~1`, `dsn~uri-host-only-reject~2`). -/
def Uri.checked (host : String) (service instanceId : UInt16) (major : UInt8)
    (resource : UInt16) : Option ValidUri :=
  let u : Uri := ⟨host, service, instanceId, major, resource⟩
  if h : u.valid = true then some ⟨u, h⟩ else none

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

/-- Lift a canonical outbound `UCode` to its signed 32-bit wire number (`Basics.ofUCode`). -/
def RawCode.ofUCode (c : UCode) : RawCode := UPProtocol.Basics.ofUCode c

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
isomorphic to `UPProtocol.Basics.UStatus`. -/
structure ReceivedStatus where
  /-- Raw signed 32-bit code (`0..16` canonical; any other value retained verbatim). -/
  code : RawCode
  /-- Developer text. -/
  message : Option String := none
  /-- Encoded Any values. -/
  details : List Bytes := []
  deriving DecidableEq, Repr

/-- Project a received status to `Basics.UStatus`. -/
def ReceivedStatus.toBasics (s : ReceivedStatus) : UPProtocol.Basics.UStatus :=
  ⟨s.code, s.message, s.details⟩

/-- Import a `Basics.UStatus` into the execution layer. -/
def ReceivedStatus.ofBasics (s : UPProtocol.Basics.UStatus) : ReceivedStatus :=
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

/-- Five-field `UUri` schema value with explicit defaults (including an empty authority and zero
scalars), as carried inside service payloads (`UPProtocol.Basics.uriFields`). -/
def Uri.fields (u : Uri) : List UPProtocol.Basics.Field :=
  UPProtocol.Basics.uriFields u.host u.service.toNat u.instanceId.toNat u.major.toNat
    u.resource.toNat

/-- Canonical outbound `UStatus` schema value with explicit defaults (including `code = 0`),
optional message and repeated details (`UPProtocol.Basics.statusFields`). -/
def Status.fields (s : Status) : List UPProtocol.Basics.Field :=
  UPProtocol.Basics.statusFields s.code.toNat s.message s.details

/-- Checked provider diagnostics under the registered status codec `c`. Retained receive bytes
remain lossless. -/
def Status.write? (c : UPProtocol.Basics.StatusCodec) (s : Status) : Option Bytes :=
  c.write? s.toReceived.toBasics

end UPProtocol.Execution
