import UPProtocol.Spec.Transport.Classic

/-!
# Classic binding projections and representation limits

## Main definitions

`serviceName`, `iceCompatible`, `zenoh`, `cloud`, `mqtt`, `restoreTtl`, `restoreBody`.

## Main theorems

See `UPProtocol.Thm.Transport.Classic` for proofs of the following results.
`canonical_ttl`, `nonempty_round_trip`, `sink_property`.

## up-spec References

* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-attributes-mapping~4`
  * `dsn~up-transport-mqtt5-ttl-receiver-expiry~1`
* `up-l1/bindings/zenoh.adoc`
  * `dsn~up-transport-zenoh-key-expr~2`
  * `dsn~up-transport-zenoh-attributes-version-order~1`
  * `dsn~up-transport-zenoh-attributes-protobuf-encoding~1`
* `up-l1/bindings/cloudevents.adoc`
  * `dsn~ce-ttl-plevel-sender-range~1`
  * `dsn~ce-payload-opaque-carriage-datacontenttype~1`
  * `dsn~ce-ttl-plevel-receiver-negative~1`
  * `dsn~cloudevents-uattributes-mapping-table~1`
* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-service-name~2`
-/

namespace UPProtocol.Transport.Classic

/-- RFC 9562 network byte order. -/
def idBytes (id : Id) : Bytes :=
  (little 8 id.high.toNat).reverse ++ (little 8 id.low.toNat).reverse

/-- Lower-case, hyphenated UUID independent of machine word order. -/
def idText (id : Id) : String :=
  let chars := (idBytes id).flatMap fun b =>
    let ds := (hex b.toNat).toLower.toList
    if ds.length == 1 then '0' :: ds else ds
  String.intercalate "-" ([(0,8),(8,4),(12,4),(16,4),(20,12)].map fun (i,n) =>
    String.ofList ((chars.drop i).take n))

/-- Names from the protobuf ce_name options. -/
def typeText : UMessageType → String
  | .unspecified => ""
  | .publish => "up-pub.v1"
  | .notification => "up-not.v1"
  | .request => "up-req.v1"
  | .response => "up-res.v1"

/-- Absent priority produces no property. -/
def priorityText (p : UPriority) : Option String :=
  if p == .unspecified then none else some ("CS" ++ toString (p.rank - 1))

/-- All three segmented middleware bindings substitute the local host when needed. -/
def segments (name : String) (u : Uri) : String :=
  (if u.authority.isEmpty then name else u.authority) ++ "/" ++ u.path

/-- In-vehicle MQTT topic. A Publish sink never adds another five segments. -/
def topic (name : String) (m : Message) : String :=
  segments name m.source ++
    if m.kind == .publish then "" else (m.sink.map ("/" ++ segments name ·)).getD ""

/-- The Classic iceoryx2 request ServiceName uses only the method address. -/
def serviceName (name : String) (m : Message) : String :=
  "up/" ++ if m.kind == .request then segments name (m.sink.getD m.source) else topic name m

/-- Abstract field kinds of an iceoryx2 shared-memory representation. -/
inductive Member where
  /-- Fixed inline byte array. -/
  | inlineBytes (size : Nat)
  /-- Dynamic heap reference. -/
  | heap
  /-- Embedded pointer. -/
  | pointer
  /-- Outside resource handle. -/
  | external
  /-- Nonstatic borrow. -/
  | borrowed
  deriving DecidableEq

/-- Require matching, self-contained layouts and the pub/sub API at both peers. -/
def iceCompatible (sender receiver : List Member) (pubSub : Bool) : Bool :=
  pubSub && sender == receiver && sender.all fun
    | .inlineBytes _ => true
    | _ => false

/-- W637 also requires evidence against the deployed middleware release and shared memory ABI. -/
def iceAdmitted (sender receiver : List Member) (pubSub typeContract relocatable : Bool) : Bool :=
  iceCompatible sender receiver pubSub && typeContract && relocatable

/-- Zenoh priority in ascending order, with the default class left to the deployment. -/
def zenohPriority (p : UPriority) : Option String :=
  ["BACKGROUND", "DATA_LOW", "DATA", "DATA_HIGH", "INTERACTIVE_LOW",
    "INTERACTIVE_HIGH", "REAL_TIME"][p.rank - 1]?.filter (fun _ => p != .unspecified)

/-- Protocol version followed by protobuf metadata, then opaque body bytes. -/
structure Resource where
  /-- Zenoh key expression. -/
  key : String
  /-- One Zenoh v1 buffer, with no inner delimiter. -/
  attachment : Bytes
  /-- Zenoh traffic class. -/
  priority : Option String
  /-- Opaque transport payload. -/
  body : Bytes
  deriving DecidableEq

/-- Read the version first and require at least one attribute byte. -/
def zenohAttributes : Option Bytes → Option Bytes
  | some (1 :: x :: xs) => some (x :: xs)
  | _ => none

/-- Hand decoded attributes to validation without changing their payload encoding. -/
def zenohReceive (attachment : Option Bytes) (body : Bytes) (parse : Bytes → Option Message) :
    Option Message := do
  let raw ← zenohAttributes attachment
  let m ← parse raw
  guard (m.payload.isNone && (m.encoding.isSome || body.isEmpty))
  Option.guard Message.valid { m with payload := m.encoding.map (fun _ => body) }

/-- Build the single version-prefixed Zenoh v1 buffer using the supplied codec. -/
def zenoh (encodeAttrs : Message → Bytes) (name : String) (m : Message) : Option Resource :=
  if !m.valid then none else
    let pad := if m.kind == .publish then "/{}/{}/{}/{}/{}" else ""
    let attrs := encodeAttrs { m with payload := none }
    if attrs.isEmpty then none else
    some { key := "up/" ++ topic name m ++ pad
           attachment := 1 :: attrs
           priority := zenohPriority m.priority, body := m.bytes }

/-- Generated protobuf accessor for field 6. -/
def ttlAccessor (x : Option Nat) : Nat := x.getD 0

/-- A proto3 scalar has already lost presence. W637 omits zero at this boundary. -/
def implicitTtl (n : Nat) : Option Nat := if n == 0 then none else some n

/-- CloudEvent core strings, optional extension strings and typed CE Integer properties. -/
structure CloudEvent where
  /-- Core and extension text attributes. -/
  strings : List (String × String)
  /-- Presence-preserving CE Integer values. -/
  integers : List (String × Nat)
  /-- Optional binary data. -/
  data : Option Bytes
  deriving DecidableEq

/-- Retain explicit zero for every present integer property. -/
def property {α : Type} (k : String) (x : Option α) : List (String × α) :=
  x.toList.map (k, ·)

/-- Decode a signed CloudEvents TTL or permission level before unsigned narrowing. -/
def cloudUInt (n : Int) : Option UInt32 :=
  if n < 0 || n > 2147483647 then none else some (UInt32.ofNat n.toNat)

/-- Convert a presence-aware input to a CloudEvent, checking signed bounds first. -/
def cloud (m : Message) : Except UCode CloudEvent :=
  if !m.valid then .error .invalidArgument
  else if !image .cloudEvents m then .error .outOfRange
  else
    let content := m.payload.map fun _ => "application/octet-stream"
    let ss := property "datacontenttype" content ++ [("specversion","1.0"),
      ("id",idText m.id), ("type",typeText m.kind),
      ("source",m.source.render)] ++ property "sink" (m.sink.map Uri.render) ++
      property "priority" (priorityText m.priority) ++ property "token" m.token ++
      property "reqid" (m.requestId.map idText) ++ property "traceparent" m.trace
    let ns := property "ttl" m.ttl ++ property "plevel" m.permission ++
      property "commstatus" (m.status.map UCode.toNat) ++ property "pformat" m.encoding
    .ok ⟨ss, ns, m.payload⟩

/-- Convert from an implicit-presence source, retaining all positive TTL scalars. -/
def cloudProto (m : Message) : Except UCode CloudEvent :=
  cloud { m with ttl := implicitTtl (ttlAccessor m.ttl) }

-- SPEC-GAP [A07-U05]: MQTT omits even present empty optional strings.
/-- MQTT's lossy string mapping. -/
def nonempty (x : Option String) : Option String := x.filter (!·.isEmpty)

/-- MQTT 5 packet fields relevant to uProtocol. -/
structure Packet where
  /-- MQTT topic name. -/
  target : String
  /-- PUBLISH User Properties. -/
  properties : List (String × String)
  /-- Message Expiry Interval in seconds. -/
  expiry : Option Nat
  /-- Request UUID in network order. -/
  correlation : Option Bytes
  /-- Decimal payload encoding ID. -/
  contentType : Option String
  /-- Unchanged packet bytes. -/
  body : Bytes
  deriving DecidableEq

/-- Map attributes using the presence table as a guard on the formatting clauses. -/
def properties (m : Message) : List (String × String) :=
  [("uP","1"), ("1",idText m.id), ("2",typeText m.kind), ("3",m.source.render)] ++
    property "4" (m.sink.map Uri.render) ++ property "5" (priorityText m.priority) ++
    property "6" ((m.ttl.filter (· > 0)).map toString) ++
    property "7" (m.permission.map toString) ++
    property "8" (m.status.map (toString ∘ UCode.toNat)) ++
    property "10" (nonempty m.token) ++ property "11" (nonempty m.trace)

/-- Construct a packet after validation and the contractual remote destination check. -/
def mqtt (name : String) (remote : Bool) (m : Message) : Except UCode Packet :=
  if !m.valid || (remote && m.sink.isNone) then .error .invalidArgument
  else
    let target := if remote then
        (if m.source.authority.isEmpty then name else m.source.authority) ++ "/" ++
        (if let some u := m.sink then
          if u.authority.isEmpty then name else u.authority else "")
      else topic name m
    .ok { target, properties := properties m
          expiry := (m.ttl.filter (· > 0)).map fun n => (n + 999) / 1000
          correlation := m.requestId.map idBytes
          contentType := m.encoding.map toString, body := m.bytes }

/-- Reject duplicate/malformed original TTL. Legacy intervals must fit without wrap. -/
def restoreTtl (original : List String) (interval : Option Nat) : Option Nat := do
  match original, interval with
  | [], none => return 0
  | [], some s => Option.guard (fun n => 0 < n && n < 2^32) (1000 * s)
  | [v], _ =>
    let n ← v.toNat?
    guard (v == toString n && n > 0 && n < 2^32)
    return n
  | _, _ => none

/-- Absence of Content Type requires zero packet bytes. -/
def restoreBody (content : Option String) (bs : Bytes) :
    Option (Option Nat × Option Bytes) := do
  match content with
  | none => if bs.isEmpty then some (none, none) else none
  | some s =>
    let n ← s.toNat?
    guard (n ≤ 65535)
    return (some n, some bs)

/-- Durable connection settings and subscription log. -/
structure Session where
  /-- Configurable Clean Start bit. -/
  cleanStart : Bool
  /-- Session Expiry Interval in seconds. -/
  sessionExpiry : UInt32
  /-- Last subscribed topic filters. -/
  topics : List String
  /-- Connection status. -/
  connected : Bool
  deriving DecidableEq

/-- On loss reconnect, then replay subscriptions exactly when the broker lost its session. -/
def reconnect (s : Session) (present : Bool) : Session × List String :=
  ({ s with connected := true }, if present then [] else s.topics)

end UPProtocol.Transport.Classic
