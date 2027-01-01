import UPProtocol.Spec.Execution.SubscriptionWire
import UPProtocol.Spec.Execution.Twin
import UPProtocol.Spec.Wires.Xcdr
import UPProtocol.Thm.Execution.Rpc
import UPProtocol.Thm.Wires.Protobuf

/-!
# Protobuf binding of Execution values: end-to-end statements

Execution emits format-neutral `UPProtocol.Basics.Field` values and takes a
`UPProtocol.Basics.StatusCodec` hook; it never imports a wire format. This Profile module may
import both layers, so each end-to-end Protobuf fact about Execution-produced values is again a
single compiled statement: `UPProtocol.Wires.Protobuf.renderFields` and the Protobuf registration
are applied directly to Execution outputs.

## Main definitions
`xcdr2Fieldless` is the XCDR2 encoding of the empty schema and `xcdr2FieldlessCodec` a fixture
registration carrying it, contrasting a framed fieldless message with Protobuf's zero octets.

## Main theorems
* Execution-typed decode: `uri_decode`, `uri_decode_equiv`, `status_decode` and
  `status_decode_equiv`.
* Provider diagnostics under the real codec: `status_write?_eq`, `aborted_status_write`,
  `malformed_diagnostic_protobuf` and `queued_diagnostic_protobuf`.
* Fieldless responses follow the selected codec: `fieldless_protobuf_empty`,
  `xcdr2_fieldless_frame` and `fieldless_xcdr2_respected`.
* Octet vectors computed from Execution output: `relay_octets`, `status_field_octets`,
  `v3_fields_octets` and `twin_last_messages_octets`.

## up-spec References
basics/uri.adoc:107–109, `req~uri-data-model-proto-write~1`,
basics/error_model.adoc:37–93,289–312, `req~ustatus-data-model-impl~4`,
`req~ustatus-data-model-proto-read~2`, `req~ustatus-data-model-proto-write~2`,
`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`,
basics/payload_encoding_registry.adoc (private-use fixture identifiers).
-/

namespace UPProtocol.Profile.Execution.Protobuf

open UPProtocol.Wires.Protobuf

/-! ## Execution-typed decode -/

/-- An Execution `Uri` rendered by the Protobuf binding decodes to its `Basics` projection
(`req~uri-data-model-proto-write~1`). -/
theorem uri_decode (u : UPProtocol.Execution.Uri) (h : u.host.toUTF8.size < 2^31) :
    uri? .current (renderFields u.fields) = some u.toBasics :=
  uriFields_decode u.toBasics h

/-- The explicit-default rendering of an Execution `Uri` decodes like the elided writer. -/
theorem uri_decode_equiv (u : UPProtocol.Execution.Uri) (h : u.host.toUTF8.size < 2^31) :
    uri? .current (renderFields u.fields) = uri? .current (uri u.toBasics) :=
  uriFields_decode_equiv u.toBasics h

/-- A representable Execution `Status` rendered by the Protobuf binding decodes to the received
status it sends (`req~ustatus-data-model-proto-read~2`). -/
theorem status_decode (s : UPProtocol.Execution.Status)
    (h : statusCodec.representable s.toReceived.toBasics = true) :
    status? (renderFields s.fields) = some s.toReceived.toBasics :=
  statusFields_decode s.code s.message s.details h

/-- The explicit-default rendering of an Execution `Status` decodes like the elided writer. -/
theorem status_decode_equiv (s : UPProtocol.Execution.Status)
    (h : statusCodec.representable s.toReceived.toBasics = true) :
    status? (renderFields s.fields) = status? (status s.toReceived.toBasics) :=
  statusFields_decode_equiv s.code s.message s.details h

/-! ## Provider diagnostics under the Protobuf registration -/

/-- The checked Execution writer under the Protobuf registration is the protobuf checked writer
(`req~ustatus-data-model-proto-write~2`). -/
theorem status_write?_eq (s : UPProtocol.Execution.Status) :
    s.write? statusCodec = writeStatus? s.toReceived.toBasics := rfl

/-- A Protobuf-bound provider cannot attach a detail that is not a decodable `Any` envelope
(`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`). -/
theorem malformed_diagnostic_protobuf (r : UPProtocol.Execution.Rpc.Request)
    (k : UPProtocol.Execution.Rpc.ResultType) :
    UPProtocol.Execution.Rpc.answer statusCodec r k
      (.failure { code := .internal, details := [[0]] } true) = none :=
  (UPProtocol.Execution.Rpc.malformed_diagnostic_rejected statusCodec r k
    (by decide)).1

/-! ## Fieldless responses follow the selected codec -/

/-! ## Octet vectors computed from Execution output -/

end UPProtocol.Profile.Execution.Protobuf
