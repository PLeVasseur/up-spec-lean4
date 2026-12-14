import UPProtocol.Spec.Transport.Routes

/-!
# Profile ordered metadata admission for LoLa and iceoryx2

## Main definitions

`Direction`, `receiveMinimum`, `Transfer`, `Decoded`, `Failure`, `fields`, `compatible`,
`compatibleFor`, `admission`, `admissionFor`, `view`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.LoLa` and `UPProtocol.Thm.Profile.Transport.Routes`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/storage/issued-storage-and-metadata-admission.adoc`
  * `req~ssr-metadata-checks-ordered~1`
* `safety/requirements/up-rust/up-l1/bindings/storage/metadata-transfer-and-refused-samples.adoc`
  * `req~ssr-metadata-check-route-admits-family~1`
  * `req~ssr-metadata-check-route-admits-layout~1`
* `safety/requirements/up-rust/up-l1/payload-paths/route-admission-and-refusals.adoc`
-/

namespace UPProtocol.Profile.Transport.Metadata

open UPProtocol.Transport

/-- Route direction determines the required receive payload minimum. -/
inductive Direction where
  /-- Send-only route (PA4 send-only case may disable zero-length). -/
  | sendOnly
  /-- Receive-only route (pull or push receiver). -/
  | receive
  /-- Bidirectional route (includes a receiver). -/
  | bidirectional
  deriving DecidableEq, Repr

/-- Whether a route direction includes a receiver. -/
def Direction.hasReceiver : Direction → Bool
  | .sendOnly => false
  | .receive | .bidirectional => true

/-- Derived minimum logical payload length from wire, direction, and optional serialized
sender minimum. Native routes derive their type's size `N`; serialized
receive routes always admit 0-byte present payloads; send-only serialized routes honor any
declared numeric `senderMin` or fall back to `0` (`zeroLength = true`) / `1` (`false`). -/
def wireMinimum (w : Wire) (dir : Direction) (zeroLength : Bool)
    (senderMin : Option Nat := none) : Nat :=
  match w with
  | .native _ size _ => size
  | .serialized =>
    if dir.hasReceiver then 0
    else match senderMin with
      | some n => n
      | none => if zeroLength then 0 else 1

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

/-- Direction-aware route compatibility. Serialized receivers always
accept a present empty payload (`n = 0`), independently of `r.zeroLength`. -/
def compatibleFor (dir : Direction) (r : Route) (d : Decoded) (n : Nat)
    (senderMin : Option Nat := none) : Bool :=
  let minBytes := wireMinimum r.wire dir r.zeroLength senderMin
  d.wire == some r.wire && d.family == some r.family && d.layout == some r.metadataLayout &&
    n ≤ r.maxBytes && (d.present == some false || minBytes ≤ n) &&
    match r.wire with
    | .serialized => true
    | .native _ size _ => d.attributes.encoding == some r.encoding && n == size

/-- Receive-direction route compatibility (default profile receive path). -/
def compatible (r : Route) (d : Decoded) (n : Nat) : Bool :=
  compatibleFor .receive r d n

/-- Direction-aware ordered metadata admission. First failure stops evaluation. -/
def admissionFor (dir : Direction) (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) : Except Failure Decoded :=
  match parse t.metadata with
  | none => .error .decode
  | some d =>
    if d.format != r.metadataFormat then .error .decode
    else if !fields d then .error .required
    else if d.attributes.encoding.isNone && t.length != 0 then .error .presence
    else if !compatibleFor dir r d t.length then .error .route
    else if d.attributes.source != r.source || d.attributes.sink != r.sink then .error .filter
    else .ok d

/-- The first failure ends admission. No receive filter runs on an earlier refusal. -/
def admission (r : Route) (parse : Bytes → Option Decoded) (t : Transfer) :
    Except Failure Decoded :=
  admissionFor .receive r parse t

/-- Only the successful branch may request a payload slice from binding custody. -/
def view (decision : Except Failure Decoded) (payload : Unit → Bytes) :
    Except Failure Message :=
  match decision with
  | .error cause => .error cause
  | .ok d => .ok { d.attributes with payload := d.attributes.encoding.map fun _ => payload () }

end UPProtocol.Profile.Transport.Metadata
