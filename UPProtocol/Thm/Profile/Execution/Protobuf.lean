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

/-- The aborted provider status is written as `[8, 10]` and read back by the Protobuf binding. -/
theorem aborted_status_write :
    (⟨.aborted, none, []⟩ : UPProtocol.Execution.Status).write? statusCodec = some [8, 10] ∧
    statusCodec.read? [8, 10] =
      some (⟨.aborted, none, []⟩ : UPProtocol.Execution.Status).toReceived.toBasics := by
  decide

/-- A Protobuf-bound provider cannot attach a detail that is not a decodable `Any` envelope
(`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`). -/
theorem malformed_diagnostic_protobuf (r : UPProtocol.Execution.Rpc.Request)
    (k : UPProtocol.Execution.Rpc.ResultType) :
    UPProtocol.Execution.Rpc.answer statusCodec r k
      (.failure { code := .internal, details := [[0]] } true) = none :=
  (UPProtocol.Execution.Rpc.malformed_diagnostic_rejected statusCodec r k
    malformed_detail_vector.1).1

/-- The whole queued-diagnostic trace (`UPProtocol.Execution.Rpc.queued_diagnostic_refusals` and
`queued_diagnostic_delivery`) holds with the real Protobuf registration as the provider codec:
the checked writer emits the frame body `[8, 10]`, the reader accepts it, the queued reply,
refusals, timeout naming and deliveries are unchanged. -/
theorem queued_diagnostic_protobuf :
    UPProtocol.Execution.Rpc.queuedDiagnosticHolds statusCodec = true := by decide +kernel

/-! ## Fieldless responses follow the selected codec (`OPT1B-R2-1`) -/

/-- Under Protobuf a fieldless response is zero octets end to end: the provider queues `[]`, the
caller receives a present empty OK payload, and a framed body is refused as a substitution. -/
theorem fieldless_protobuf_empty :
    UPProtocol.Execution.Rpc.fieldlessObserved statusCodec (some []) =
      ([some []], some { code := 0, bytes := some [] }, []) ∧
    UPProtocol.Execution.Rpc.fieldlessObserved statusCodec (some [0, 9, 0, 0, 0, 0, 0, 0]) =
      ([some []], none, [.failedPrecondition]) := by decide +kernel

/-- The XCDR2 encoding of the empty schema, as octets. -/
def xcdr2Fieldless : UPProtocol.Basics.Bytes :=
  ((UPProtocol.Wires.XCDR2.encode 8 [] []).getD []).map fun b => b.toNat.toUInt8

/-- Fixture registration in the private-use range `0xF002` (`basics/payload_encoding_registry.adoc`)
whose fieldless message is the XCDR2 empty-schema frame. No status detail is representable. -/
def xcdr2FieldlessCodec : UPProtocol.Basics.StatusCodec :=
  { UPProtocol.Basics.StatusCodec.unsupported with
    encoding := 0xF002, encodeEmpty := xcdr2Fieldless }

/-- XCDR2 represents the fieldless message as an eight-octet frame (encapsulation header and
zero DHEADER) that its structural reader accepts, and it rejects the zero-length body. -/
theorem xcdr2_fieldless_frame :
    xcdr2Fieldless = [0, 9, 0, 0, 0, 0, 0, 0] ∧
    UPProtocol.Wires.XCDR2.decode ⟨[], [], 8⟩ [0, 9, 0, 0, 0, 0, 0, 0] = some [] ∧
    UPProtocol.Wires.XCDR2.decode ⟨[], [], 8⟩ [] = none := by decide +kernel

/-- `OPT1B-R2-1`. A format whose fieldless message is nonempty is respected on both neutral
paths: `UPProtocol.Basics.Rpc.Outcome.bytes` and the Execution provider emit the XCDR2 frame, the
caller receives it, and the Protobuf zero-length body is refused. Protobuf itself still yields
`[]` (`fieldless_protobuf_empty`, `UPProtocol.Wires.Protobuf.statusCodec_encodeEmpty`). -/
theorem fieldless_xcdr2_respected :
    UPProtocol.Basics.Rpc.Outcome.empty.bytes
        { xcdr2FieldlessCodec with reading := fun _ => [] } = some [0, 9, 0, 0, 0, 0, 0, 0] ∧
    UPProtocol.Execution.Rpc.fieldlessObserved xcdr2FieldlessCodec (some xcdr2Fieldless) =
      ([some xcdr2Fieldless], some { code := 0, bytes := some xcdr2Fieldless }, []) ∧
    UPProtocol.Execution.Rpc.fieldlessObserved xcdr2FieldlessCodec (some []) =
      ([some xcdr2Fieldless], none, [.failedPrecondition]) := by decide +kernel

/-! ## Octet vectors computed from Execution output -/

private def topic : UPProtocol.Execution.Uri := ⟨"b", 7, 1, 1, 32768⟩

/-- The three uSubscription relay bodies render to the exact protobuf octets. -/
theorem relay_octets :
    (UPProtocol.Execution.Subscription.relay .v3 "a" 1 2 topic .stop {}).map
        (renderFields ·.body) =
      some [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2] ∧
    (UPProtocol.Execution.Subscription.relay .v4 "a" 1 2 topic .start
        { period := some 50 }).map (renderFields ·.body) =
      some [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 24, 50] ∧
    (UPProtocol.Execution.Subscription.relay .v3 "a" 1 2 topic .start
        { period := some 0 }).map (renderFields ·.body) =
      some [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 26, 2, 24, 0] := by
  decide +kernel

/-- The v3 and v4 subscription status fields render to the exact protobuf octets. -/
theorem status_field_octets :
    renderField (UPProtocol.Execution.Subscription.statusField .v3 .active) = [10, 2, 8, 2] ∧
    renderField (UPProtocol.Execution.Subscription.statusField .v4 .active) = [16, 3] := by
  decide +kernel

/-- The v3 subscribe attributes render to the exact protobuf octets. -/
theorem v3_fields_octets :
    renderFields (UPProtocol.Execution.Subscription.v3Fields ⟨{ period := some 50 }, [[8, 1]]⟩) =
      [26, 6, 18, 2, 8, 1, 24, 50] := by decide +kernel

private def hub : UPProtocol.Execution.Uri := ⟨"hub", 7, 1, 1, 32768⟩
private def retained : UPProtocol.Execution.Twin.Publication :=
  { topic := hub, id := ⟨28672, 9223372036854775808⟩, data := some (7, []) }
private def caller : UPProtocol.Execution.Twin.Access := ⟨"a", [hub], 0, false, none⟩

/-- The uTwin `GetLastMessages` response computed by the Execution model renders to the exact
74-octet protobuf vector. -/
theorem twin_last_messages_octets :
    renderFields (UPProtocol.Execution.Twin.payload [UPProtocol.Execution.Twin.get caller
      (UPProtocol.Execution.Twin.receive UPProtocol.Execution.Twin.empty retained) hub]) =
      [18, 72, 10, 15, 10, 3, 104, 117, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2,
       18, 2, 8, 0, 26, 49, 10, 45, 10, 18, 9, 0, 112, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0,
       128, 16, 1, 26, 15, 10, 3, 104, 117, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 40, 2, 48,
       0, 96, 7, 18, 0] := by decide +kernel

end UPProtocol.Profile.Execution.Protobuf
