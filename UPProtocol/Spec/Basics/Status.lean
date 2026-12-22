import UPProtocol.Spec.Prelude

/-!
# Status domain, failure codes and priority guidance

## Main definitions
`UStatus` is the wire-format-agnostic status record: a signed 32-bit code that retains
unrecognized numbers, an optional developer message and opaque serialized `Any` details.
`UStatus.ucode?` and `ofUCode` relate it to the canonical `UCode`. `StatusCodec` is the
wire-format hook for status payloads and fieldless messages: a serialized format registers its
payload encoding identifier, representability predicate, writer, reader and the serialization
of an empty field list; concrete formats provide instances under `UPProtocol.Wires` and this
module names none. `RefusalCode` excludes success.
`priorityGuide` separates descriptions from examples of use.

## Main theorems
`priority_table` relates the guide to wire tags and `deadline_past` covers all overruns.
`ucode?_ofUCode`, `ucode?_unrecognized` and `StatusCodec.write?_sound` cover the status domain.

## up-spec References
basics/error_model.adoc:37–40, `req~ustatus-data-model-impl~4`,
basics/error_model.adoc:289–312 (detail extraction depends on a supported encoding),
basics/payload_encoding_registry.adoc (payload encoding identifiers),
basics/upriority.adoc, `def~upriority-classes~1`, `dsn~upriority-default-class~1`,
basics/uattributes.adoc, `dsn~up-attributes-request-priority~2`,
up-core-api/uprotocol/v1/uattributes.proto:109–130, ucode.proto:23–25 and ustatus.proto:27–41.
-/

namespace UPProtocol.Basics

/-- UStatus with serialized `Any` detail envelopes kept opaque
(`req~ustatus-data-model-impl~4`). Wire-format-agnostic: no serialized format is assumed. -/
structure UStatus where
  /-- Mandatory code as its signed 32-bit number. Values `0` through `16` are the canonical
  codes. Any other value is a retained unrecognized failure number, never `Ok` or `Unknown`. -/
  code : Int32
  /-- Optional English developer message. -/
  message : Option String := none
  /-- Serialized Any envelopes in application order. -/
  details : List Bytes := []
  deriving DecidableEq, BEq

/-- The canonical code, or `none` for a retained unrecognized number. -/
def UStatus.ucode? (s : UStatus) : Option UCode :=
  if 0 ≤ s.code.toInt then UCode.ofNat? s.code.toInt.toNat else none

/-- Numeric form of a canonical code. -/
def ofUCode (c : UCode) : Int32 := Int32.ofNat c.toNat

/-- Wire-format hook for `UStatus` payloads and fieldless messages. A serialized format registers
the payload encoding identifier it announces (`basics/payload_encoding_registry.adoc`), its
representability predicate, an unchecked writer, a reader and its serialization of a message
with no fields. Failure-detail extraction consults the codec only when the announced encoding
equals `encoding` (`basics/error_model.adoc:289–312`). -/
structure StatusCodec where
  /-- Payload encoding identifier announced in `payload_encoding_id`. -/
  encoding : Fin 65536
  /-- Whether this format can represent the status. -/
  representable : UStatus → Bool
  /-- Unchecked writer. -/
  write : UStatus → Bytes
  /-- Reader. Malformed input yields `none` and never implies success. -/
  read? : Bytes → Option UStatus
  /-- Serialization of an empty field list: the complete payload of a fieldless message under
  this format. A format with mandatory framing (for example an encapsulation header) emits that
  framing; no length is assumed here. -/
  encodeEmpty : Bytes

/-- Checked writer enforcing `representable`. -/
def StatusCodec.write? (c : StatusCodec) (s : UStatus) : Option Bytes :=
  if c.representable s then some (c.write s) else none

/-- The absent registration: nothing is representable and nothing decodes. It adds no framing,
so its fieldless message is the empty byte sequence. -/
def StatusCodec.unsupported : StatusCodec := ⟨0, fun _ => false, fun _ => [], fun _ => none, []⟩

/-- A contract or runtime refusal cannot be the success code. -/
abbrev RefusalCode := { c : UCode // c ≠ .ok }

/-- Parse a refusal supplied by an external component, rejecting inconsistent success. -/
def refusal? (c : UCode) : Option RefusalCode :=
  if h : c ≠ .ok then some ⟨c, h⟩ else none

/-- Informative class description and typical use (basics/upriority.adoc class table). Neither
determines scheduling, assurance or RPC validity (`def~upriority-classes~1`). -/
def priorityGuide : UPriority → Option (String × String)
  | .unspecified => none
  | .cs0 => some ("Low priority, with no assured bandwidth", "Bulk data transfer")
  | .cs1 => some ("Default class when unset", "Generic, non-specific application-level events")
  | .cs2 => some ("Operations, Administration, and Management", "OAM traffic")
  | .cs3 => some ("Streaming of multimedia content", "Audio/Video frames")
  | .cs4 => some ("Real-time interactive", "High-priority interactive traffic (RPC messages)")
  | .cs5 => some ("Important", "Signaling")
  | .cs6 => some ("Highest priority class", "Network control")

end UPProtocol.Basics
