import UPProtocol.Spec.Transport.Routes

/-!
# Profile ordered metadata admission for LoLa and iceoryx2

## Main definitions

`Direction`, `sendMinimum`, `receiveMinimum`, `wireMinimum`, `routeMinimum`,
`effectiveBindingMin`, `PayloadSpec`, `Transfer`, `Decoded`, `Failure`, `fields`,
`formatMatches`, `compatible`, `compatibleFor`, `checkDecodedFor`, `admission`,
`admissionFor`, `view`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.LoLa` and `UPProtocol.Thm.Profile.Transport.Routes`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/storage/issued-storage-and-metadata-admission.adoc`
  * `req~ssr-metadata-checks-ordered~1`
* `safety/requirements/up-rust/up-l1/bindings/storage/metadata-transfer-and-refused-samples.adoc`
  * `req~ssr-metadata-check-route-admits-family~1`
  * `req~ssr-metadata-check-route-admits-layout~1`
* `safety/requirements/up-rust/up-l1/payload-paths/route-admission-and-refusals.adoc`
  * `req~ssr-route-admitted~1`
* `safety/requirements/up-rust/up-l1/wires/frame-metadata-contract.adoc`
  * `req~ssr-wire-metadata-format~1`
* `safety/requirements/up-rust/up-l1/wires/serialized/format-and-encoding.adoc`
  * `req~ssr-wire-smallest-encoding~2`
-/

namespace UPProtocol.Profile.Transport.Metadata

open UPProtocol.Transport

/-- Route direction determines which directional payload minima are required at setup. -/
inductive Direction where
  /-- Send-only route (uses send direction only). -/
  | sendOnly
  /-- Receive-only route (pull or push receiver; uses receive direction only). -/
  | receive
  /-- Bidirectional route (uses both send and receive directions). -/
  | bidirectional
  deriving DecidableEq, Repr

/-- Whether a route direction includes a receiver. -/
def Direction.hasReceiver : Direction → Bool
  | .sendOnly => false
  | .receive | .bidirectional => true

/-- Whether a route direction includes a sender. -/
def Direction.hasSender : Direction → Bool
  | .sendOnly | .bidirectional => true
  | .receive => false

/-- Derived send-direction minimum payload length. Unprotected native routes derive their
type size `N`; serialized routes use any declared numeric `senderMin` and default to `0`
when unstated (never inventing `1` from `zeroLength = false`). -/
def sendMinimum (w : Wire) (senderMin : Option Nat := none) : Nat :=
  match w with
  | .native _ size _ => size
  | .serialized => senderMin.getD 0

/-- Derived receive-direction minimum payload length. Unprotected native routes derive their
type size `N`; serialized receive routes always accept 0-byte present payloads. -/
def receiveMinimum (w : Wire) : Nat :=
  match w with
  | .native _ size _ => size
  | .serialized => 0

/-- Derived minimum logical payload length from wire, direction, and optional serialized
sender minimum. Native routes derive their type's size `N`; serialized receive and
bidirectional routes accept `0` on receive; send-only serialized routes honor any declared
numeric `senderMin` and default to `0` when unstated (never inventing `1`). For
bidirectional routes, setup checks `receiveMinimum` and `sendMinimum` separately. -/
def wireMinimum (w : Wire) (dir : Direction) (_zeroLength : Bool)
    (senderMin : Option Nat := none) : Nat :=
  if dir.hasReceiver then receiveMinimum w else sendMinimum w senderMin

/-- Effective numeric minimum payload length supported by a binding capability, combining
the neutral `zeroLength` flag (which enforces at least `1` when `false`) with any
explicit numeric `bindingMin` floor (for PA4, PA5, PA8, and PA9 checks). -/
def effectiveBindingMin (c : Capability) (bindingMin : Option Nat := none) : Nat :=
  max (if c.zeroLength then 0 else 1) (bindingMin.getD 0)

/-- Profile payload extent bounds distinguishing unprotected wires (serialized with optional
declared sender minimum, or native size `N`) from native protection composition routes
(topic/request exact extent `E`, or response admitting both answer extent `H` and value
extent `E`). -/
inductive PayloadSpec where
  /-- Unprotected serialized or native wire with optional serialized sender minimum. -/
  | wire (w : Wire) (senderMin : Option Nat := none)
  /-- Protected native topic or request route requiring outer extent `E`. -/
  | protectedNativeTopic (extentE : Nat)
  /-- Protected native response route admitting answer extent `H` and value extent `E`. -/
  | protectedNativeResponse (headerH extentE : Nat)
  deriving DecidableEq

/-- Smallest payload required in the send direction for a `PayloadSpec`. -/
def PayloadSpec.sendMin : PayloadSpec → Nat
  | .wire w sm => sendMinimum w sm
  | .protectedNativeTopic extentE => extentE
  | .protectedNativeResponse headerH _ => headerH

/-- Smallest payload required in the receive direction for a `PayloadSpec`. -/
def PayloadSpec.receiveMin : PayloadSpec → Nat
  | .wire w _ => receiveMinimum w
  | .protectedNativeTopic extentE => extentE
  | .protectedNativeResponse headerH _ => headerH

/-- Upper bound required to fit the largest declared extent of a `PayloadSpec`. -/
def PayloadSpec.requiredBound : PayloadSpec → Nat
  | .wire (.native _ size _) _ => size
  | .wire .serialized _ => 0
  | .protectedNativeTopic extentE => extentE
  | .protectedNativeResponse _ extentE => extentE

/-- Whether a `PayloadSpec`'s internal ordering invariants hold (`H ≤ E` for responses). -/
def PayloadSpec.wellFormed : PayloadSpec → Bool
  | .wire _ _ => true
  | .protectedNativeTopic _ => true
  | .protectedNativeResponse headerH extentE => headerH ≤ extentE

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

/-- Shared Check 1 fixed-format guard: decoded metadata format must match the route's
selected metadata format (`req~ssr-wire-metadata-format~1`). -/
@[simp] def formatMatches (r : Route) (d : Decoded) : Bool :=
  d.format == r.metadataFormat

/-- Represent presence with an empty marker for validation without consulting payload bytes. -/
def fields (d : Decoded) : Bool :=
  let m := d.attributes
  m.payload.isNone && d.present.isSome && d.wire.isSome && d.layout.isSome &&
    d.family.isSome && { m with payload := if d.present == some true then some [] else none }.valid

/-- Effective minimum logical payload length for a route in direction `dir`, derived from
the route's admitted `effectiveExtents` (using `wireMinimum` for `.bounded` serialized
routes, `exact` for `.single exact`, and `lo` for `.dual lo hi`). -/
def routeMinimum (r : Route) (dir : Direction) (senderMin : Option Nat := none) : Nat :=
  match r.effectiveExtents with
  | .bounded => wireMinimum r.wire dir r.zeroLength senderMin
  | .single exact => exact
  | .dual lo _ => lo

/-- Direction-aware route compatibility using the route's admitted `effectiveExtents`
predicate shared with neutral `Route.accepts`. Serialized receivers always accept a
present empty payload (`n = 0`), send-only checks enforce any declared `senderMin`, and
single/dual-extent native routes admit only their setup-admitted outer extents. -/
def compatibleFor (dir : Direction) (r : Route) (d : Decoded) (n : Nat)
    (senderMin : Option Nat := none) : Bool :=
  let minBytes := routeMinimum r dir senderMin
  d.wire == some r.wire && d.family == some r.family && d.layout == some r.metadataLayout &&
    r.effectiveExtents.admits r.maxBytes n &&
    (d.present == some false || minBytes ≤ n) &&
    match r.wire with
    | .serialized => true
    | .native _ _ _ => d.attributes.encoding == some r.encoding

/-- Receive-direction route compatibility (default profile receive path). -/
def compatible (r : Route) (d : Decoded) (n : Nat) : Bool :=
  compatibleFor .receive r d n

/-- Shared ordered metadata admissibility checks (1: format, 2: required fields, 3: presence
and length agreement, 4: route compatibility, 5: source/sink filter), factored so both
receive admission (`admissionFor`) and transmit preparation (`writeTransmit`) enforce the
exact same format and field guards. -/
@[simp] def checkDecodedFor (dir : Direction) (r : Route) (d : Decoded) (len : Nat)
    (senderMin : Option Nat := none) : Except Failure Decoded :=
  if !formatMatches r d then .error .decode
  else if !fields d then .error .required
  else if d.attributes.encoding.isNone && len != 0 then .error .presence
  else if !compatibleFor dir r d len senderMin then .error .route
  else if d.attributes.source != r.source || d.attributes.sink != r.sink then .error .filter
  else .ok d

/-- Direction-aware ordered metadata admission. First failure stops evaluation. -/
def admissionFor (dir : Direction) (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) (senderMin : Option Nat := none) : Except Failure Decoded :=
  match parse t.metadata with
  | none => .error .decode
  | some d => checkDecodedFor dir r d t.length senderMin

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
