import UPProtocol.Spec.Transport.Routes

/-!
# Ordered metadata admission for LoLa and iceoryx2

## Main definitions

`Transfer`, `Decoded`, `admission`, `view`.

## Main theorems

See `UPProtocol.Thm.Transport.LoLa` for `fields_first` and `refusal_hides_payload`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/storage/issued-storage-and-metadata-admission.adoc`
  * `req~ssr-metadata-checks-ordered~1`
* `safety/requirements/up-rust/up-l1/bindings/storage/metadata-transfer-and-refused-samples.adoc`
  * `req~ssr-metadata-check-route-admits-family~1`
  * `req~ssr-metadata-check-route-admits-layout~1`
-/

namespace UPProtocol.Transport.Metadata

/-- The complete transfer to the element. The binding retains the payload. -/
structure Transfer where
  /-- Physically verified extent. -/
  metadata : Bytes
  /-- Physical payload length, including zero. -/
  length : Nat
  deriving DecidableEq

/-- Decoder output for a format with independent presence and required route descriptors. -/
structure Decoded where
  /-- Identity of the decoded format. -/
  format : Nat := 0
  /-- Attributes only. A decoder injecting payload data fails check two. -/
  attributes : Message
  /-- A missing required bit differs from an explicit absence. -/
  present : Option Bool
  /-- Named wire, family and layout are required by this format. -/
  wire : Option Wire := some .serialized
  /-- Payload family. -/
  family : Option Nat := some 0
  /-- Metadata layout identity. -/
  layout : Option Nat := some 0
  deriving DecidableEq

/-- One element cause per check, in evaluation order. -/
inductive Failure where
  /-- Wrong format or undecodable bytes. -/
  | decode
  /-- Missing fields, range errors or presence contradiction. -/
  | required
  /-- Payload length without encoding. -/
  | presence
  /-- Wire, family, layout or extent not admitted. -/
  | route
  /-- Receive filter mismatch. -/
  | filter
  deriving DecidableEq

/-- Represent presence with an empty marker for validation without consulting payload bytes. -/
def fields (d : Decoded) : Bool :=
  let m := d.attributes
  m.payload.isNone && d.present.isSome && d.wire.isSome && d.layout.isSome &&
    d.family.isSome && { m with payload := if d.present == some true then some [] else none }.valid

/-- Route compatibility is separate from source and sink filters. -/
def compatible (r : Route) (d : Decoded) (n : Nat) : Bool :=
  d.wire == some r.wire && d.family == some r.family && d.layout == some r.metadataLayout &&
    n ≤ r.maxBytes && (r.zeroLength || n != 0 || d.present == some false) &&
    match r.wire with
    | .serialized => true
    | .native _ size _ => d.attributes.encoding == some r.encoding && n == size

/-- The first failure ends admission. No receive filter runs on an earlier refusal. -/
def admission (r : Route) (parse : Bytes → Option Decoded) (t : Transfer) :
    Except Failure Decoded :=
  match parse t.metadata with
  | none => .error .decode
  | some d =>
    if d.format != r.metadataFormat then .error .decode
    else if !fields d then .error .required
    else if d.attributes.encoding.isNone && t.length != 0 then .error .presence
    else if !compatible r d t.length then .error .route
    else if d.attributes.source != r.source || d.attributes.sink != r.sink then .error .filter
    else .ok d

/-- Only the successful branch may request a payload slice from binding custody. -/
def view (decision : Except Failure Decoded) (payload : Unit → Bytes) :
    Except Failure Message :=
  match decision with
  | .error cause => .error cause
  | .ok d => .ok { d.attributes with payload := d.attributes.encoding.map fun _ => payload () }

end UPProtocol.Transport.Metadata
