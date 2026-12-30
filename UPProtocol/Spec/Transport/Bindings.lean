import UPProtocol.Spec.Transport.Classic

/-!
# Classic binding projections and representation limits

## Main definitions

`serviceName`, `iceCompatible`, `iceAdmitted`, `zenoh`, `cloud`, `CloudData`, `CloudInput`,
`uncloudInput`, `mqtt`, `restoreTtl`, `unsignedDecimalText`, `signedDecimalText`,
`restoreBodyWith`, `restoreBody`, `restoreOptionalString`, `TextParser`, `unique`, `uncloud`,
`unmqtt`, `Session.required`, `Session.syncFilters`, `Session.ackSubscribe`,
`Session.ackUnsubscribe`,
`mqttServiceFilters`, `SubscriptionActions`, `diffFilters`, `Session`, `reconnect`.

## Main theorems

See `UPProtocol.Thm.Transport.Classic` for proofs of the following results.
`canonical_ttl`, `mqtt_strings`, `mqtt_string_three_way_round_trip`, `sink_property`,
`cloud_round_trip`, `mqtt_round_trip`, `reconnect_session_absent`, `reconnect_session_present_mem`.

## up-spec References

* `basics/upriority.adoc`
  * `dsn~upriority-default-class~1`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-error-invalid-parameter~2`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-attributes-mapping~6`
  * `dsn~up-transport-mqtt5-property-presence-receipt~1`
  * `dsn~up-transport-mqtt5-permission-level-decimal~1`
  * `dsn~up-transport-mqtt5-commstatus-decimal~1`
  * `dsn~up-transport-mqtt5-segment-authority-value~2`
  * `dsn~up-transport-mqtt5-segment-authority-wildcard~1`
  * `dsn~up-transport-mqtt5-segment-resource-wildcard~1`
  * `dsn~up-transport-mqtt5-e2e-topic-filter-publish~2`
  * `dsn~up-transport-mqtt5-e2e-topic-filter-directed~2`
  * `dsn~up-transport-mqtt5-d2d-topic-filter~1`
  * `dsn~up-transport-mqtt5-ttl-receiver-expiry~1`
  * `dsn~up-transport-mqtt5-ttl-receiver-zero-interval~2`
  * `dsn~up-transport-mqtt5-content-type-receiver~1`
  * `dsn~up-transport-mqtt5-content-type-receiver-present-encoding-id~2`
  * `req~up-transport-mqtt5-resubscribe~2`
* `up-l1/bindings/zenoh.adoc`
  * `dsn~up-transport-zenoh-key-expr~2`
  * `dsn~up-transport-zenoh-segment-authority-empty~1`
  * `dsn~up-transport-zenoh-attributes-version-order~2`
  * `dsn~up-transport-zenoh-attributes-protobuf-encoding~2`
* `up-l1/bindings/cloudevents.adoc`
  * `dsn~ce-ttl-plevel-sender-range~1`
  * `dsn~ce-pformat-receiver-range~1`
  * `dsn~ce-payload-opaque-carriage-datacontenttype~2`
  * `dsn~ce-payload-inbound-octets~1`
  * `dsn~ce-payload-inbound-encoding-id~1`
  * `dsn~ce-payload-inbound-reject-typed-payload~1`
  * `dsn~ce-ttl-plevel-receiver-negative~1`
  * `dsn~cloudevents-uattributes-mapping-table~2`
* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-service-name~2`
  * `dsn~up-transport-iceoryx2-uuri-encoding-authority~1`
-/

namespace UPProtocol.Transport.Classic

/-- Checked Classic iceoryx2 ServiceName constructor: requests emit only the method address, while
all other kinds emit `topic name m`. Refuses an invalid message or any unchecked local host
substitute when an emitted segment has an empty authority
(`dsn~up-transport-iceoryx2-service-name~2`,
`dsn~up-transport-iceoryx2-uuri-encoding-authority~1`). -/
def serviceName (name : String) (m : Message) : Option String :=
  if !m.valid || !substitutionOk .iceoryx name m then none
  else some ("up/" ++
    if m.kind == .request then segments name (m.sink.getD m.source) else topic name m)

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

/-- `iceAdmitted` also requires evidence against the deployed middleware release and shared
memory ABI. -/
def iceAdmitted (sender receiver : List Member) (pubSub typeContract relocatable : Bool) : Bool :=
  iceCompatible sender receiver pubSub && typeContract && relocatable

/-- The effective class: an absent or unspecified priority is CS1
(`basics/upriority.adoc:46–48`, `dsn~upriority-default-class~1`). -/
def effectivePriority (p : UPriority) : UPriority := if p == .unspecified then .cs1 else p

/-- Zenoh priority in ascending order, mapped from the effective class. An
unspecified priority maps to DATA_LOW, exactly like explicit CS1. -/
def zenohPriority (p : UPriority) : String :=
  match effectivePriority p with
  | .unspecified | .cs1 => "DATA_LOW"
  | .cs0 => "BACKGROUND"
  | .cs2 => "DATA"
  | .cs3 => "DATA_HIGH"
  | .cs4 => "INTERACTIVE_LOW"
  | .cs5 => "INTERACTIVE_HIGH"
  | .cs6 => "REAL_TIME"

/-- Protocol version followed by protobuf metadata, then opaque body bytes. -/
structure Resource where
  /-- Zenoh key expression. -/
  key : String
  /-- One Zenoh v1 buffer, with no inner delimiter. -/
  attachment : Bytes
  /-- Zenoh traffic class of the effective priority. -/
  priority : String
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

/-- Build the single version-prefixed Zenoh v1 buffer using the supplied codec, requiring a
concrete `hostNameOk` substitute (`substitutionOk .zenoh`) whenever any emitted segment has an
empty authority (`dsn~up-transport-zenoh-segment-authority-empty~1`). -/
def zenoh (encodeAttrs : Message → Bytes) (name : String) (m : Message) : Option Resource :=
  if !m.valid || !substitutionOk .zenoh name m then none else
    let pad := if m.kind == .publish then "/{}/{}/{}/{}/{}" else ""
    let attrs := encodeAttrs { m with payload := none }
    if attrs.isEmpty then none else
    some { key := "up/" ++ topic name m ++ pad
           attachment := 1 :: attrs
           priority := zenohPriority m.priority, body := m.bytes }

/-- Generated protobuf accessor for field 6. -/
def ttlAccessor (x : Option Nat) : Nat := x.getD 0

/-- A proto3 scalar has already lost presence. `implicitTtl` omits zero at this boundary. -/
def implicitTtl (n : Nat) : Option Nat := if n == 0 then none else some n

/-- CloudEvent core strings, optional extension strings and signed CE Integer properties.
`data` represents binary payload octets (`binary_data` or `data_base64`) only; typed data
variants are represented explicitly in `CloudData` / `CloudInput` and rejected at `uncloudInput`. -/
structure CloudEvent where
  /-- Core and extension text attributes. -/
  strings : List (String × String)
  /-- Presence-preserving signed 32-bit CE Integer values. -/
  integers : List (String × Int)
  /-- Optional binary data (`binary_data` / `data_base64` only). -/
  data : Option Bytes
  deriving DecidableEq

/-- Inbound CloudEvents payload data variants at the parser boundary
(`dsn~ce-payload-inbound-reject-typed-payload~1`): only absence or opaque binary octets are
admissible; typed alternatives (`text_data`, `proto_data`, JSON `data`) are always rejected. -/
inductive CloudData where
  /-- No payload data property present. -/
  | absent
  /-- Opaque binary payload (`binary_data` or `data_base64`), including empty bytes. -/
  | binary (bytes : Bytes)
  /-- Typed CloudEvents payload (`text_data`, `proto_data`, or JSON `data`), always rejected. -/
  | typed
  deriving DecidableEq

/-- Inbound CloudEvent at the wire/parser boundary distinguishing absent, binary, and typed
payload variants (`dsn~ce-payload-inbound-reject-typed-payload~1`). -/
structure CloudInput where
  /-- Core and extension text attributes. -/
  strings : List (String × String)
  /-- Presence-preserving signed 32-bit CE Integer values. -/
  integers : List (String × Int)
  /-- Observed payload data variant. -/
  data : CloudData
  deriving DecidableEq

/-- Project an inbound `CloudInput` to a binary-only `CloudEvent`, rejecting any typed payload
variant before message reconstruction (`dsn~ce-payload-inbound-reject-typed-payload~1`). -/
def CloudInput.toCloudEvent (i : CloudInput) : Except UCode CloudEvent :=
  match i.data with
  | .absent => .ok ⟨i.strings, i.integers, none⟩
  | .binary bs => .ok ⟨i.strings, i.integers, some bs⟩
  | .typed => .error .invalidArgument

/-- Decode a signed CloudEvents TTL or permission level before unsigned narrowing. -/
def cloudUInt (n : Int) : Option UInt32 :=
  if n < 0 || n > 2147483647 then none else some (UInt32.ofNat n.toNat)

/-- Convert a presence-aware input to a CloudEvent, preserving signed `commstatus` verbatim
and checking non-negative signed bounds on `ttl` and `permission`. -/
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
    let ns := property "ttl" (m.ttl.map Int.ofNat) ++
      property "plevel" (m.permission.map Int.ofNat) ++
      property "commstatus" (m.status.map Int32.toInt) ++
      property "pformat" (m.encoding.map Int.ofNat)
    .ok ⟨ss, ns, m.payload⟩

/-- Convert from an implicit-presence source, retaining all positive TTL scalars. -/
def cloudProto (m : Message) : Except UCode CloudEvent :=
  cloud { m with ttl := implicitTtl (ttlAccessor m.ttl) }

/-- Reconstruct an optional MQTT 5 User Property string distinctly across absent (`none`),
present-empty (`some ""`), and present-nonempty (`some s`), rejecting duplicate keys
-/
def restoreOptionalString (props : List (String × String)) (key : String) :
    Option (Option String) :=
  match props.filter (·.1 == key) with
  | [] => some none
  | [(_, v)] => some (some v)
  | _ => none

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

/-- Construct a packet after validation and the shared intrinsic domain check (`mqttDomain`).
Off-vehicle D2D evaluates original sink eligibility before any local substitution and substitutes
only `source` after eligibility holds. -/
def mqtt (name : String) (remote : Bool) (m : Message) : Except UCode Packet :=
  if !m.valid then .error .invalidArgument
  else if !mqttDomain name remote m then .error .outOfRange
  else
    .ok { target := mqttTarget name remote m, properties := properties m
          expiry := mqttExpiry m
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

/-- Unsigned ASCII decimal grammar (one or more digits, leading zeros permitted, no sign). -/
def unsignedDecimalText (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

/-- Signed ASCII decimal grammar (optional leading `-`, then one or more digits). -/
def signedDecimalText (s : String) : Bool :=
  match s.toList with
  | '-' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | ds => !ds.isEmpty && ds.all Char.isDigit

/-- Shared MQTT 5 Content Type and payload decoder: absent Content Type requires zero packet
bytes; present Content Type requires unsigned decimal digits in `0..65535` and yields a present
(possibly zero-length) payload (`dsn~up-transport-mqtt5-content-type-receiver~1`,
`dsn~up-transport-mqtt5-content-type-receiver-present-encoding-id~2`). -/
def restoreBodyWith (parseNat : String → Option Nat) (content : Option String) (bs : Bytes) :
    Option (Option Nat × Option Bytes) := do
  match content with
  | none => if bs.isEmpty then some (none, none) else none
  | some s =>
    guard (unsignedDecimalText s)
    let n ← parseNat s
    guard (n ≤ 65535)
    return (some n, some bs)

/-- Absence of Content Type requires zero packet bytes. -/
def restoreBody (content : Option String) (bs : Bytes) :
    Option (Option Nat × Option Bytes) :=
  restoreBodyWith String.toNat? content bs

/-- Trusted text-parser contract for the Classic receive inverses (`uncloud`, `unmqtt`). The
inverses delegate URI, UUID, decimal and correlation-byte parsing to these functions; the round-trip
theorems assume, pointwise for the values actually carried, that each parser inverts the
corresponding sender rendering. Malformed text simply fails to parse and is refused. -/
structure TextParser where
  /-- Parse a rendered `UUri`. -/
  uri : String → Option Uri
  /-- Parse a hyphenated UUID case-insensitively. Only emission requires lower case. -/
  id : String → Option Id
  /-- Parse 16 network-order Correlation Data bytes. -/
  idBytes : Bytes → Option Id
  /-- Parse an unsigned decimal. -/
  nat : String → Option Nat
  /-- Parse a signed decimal. -/
  int : String → Option Int

/-- Exactly-once lookup of a mapped key: absent, present once, or a duplicate (refused). -/
def unique {α : Type} (xs : List (String × α)) (k : String) : Except UCode (Option α) :=
  match xs.filter (·.1 == k) with
  | [] => .ok none
  | [(_, v)] => .ok (some v)
  | _ => .error .invalidArgument

/-- Require a mandatory mapped value. -/
def required {α : Type} : Option α → Except UCode α
  | some a => .ok a
  | none => .error .invalidArgument

/-- Parse an optional textual field, refusing malformed text. -/
def parseOpt {α β : Type} (f : α → Option β) : Option α → Except UCode (Option β)
  | none => .ok none
  | some s => match f s with
    | some a => .ok (some a)
    | none => .error .invalidArgument

/-- The message type named by a `ce_name` text. -/
def kindOf (s : String) : Option UMessageType :=
  [UMessageType.publish, .notification, .request, .response].find? (typeText · == s)

/-- The priority named by a `CSn` text; absence means unspecified. -/
def priorityOf : Option String → Except UCode UPriority
  | none => .ok .unspecified
  | some s =>
    match [UPriority.cs0, .cs1, .cs2, .cs3, .cs4, .cs5, .cs6].find? (priorityText · == some s) with
    | some p => .ok p
    | none => .error .invalidArgument

/-- A signed 32-bit status, refused outside the Int32 range. -/
def statusOf (n : Int) : Except UCode Int32 :=
  if -2147483648 ≤ n ∧ n ≤ 2147483647 then .ok (Int32.ofInt n) else .error .invalidArgument

/-- A received unsigned CE Integer (`ttl`, `plevel`): negative values are rejected before any
unsigned conversion (`dsn~ce-ttl-plevel-receiver-negative~1`). -/
def ceUnsigned (n : Int) : Except UCode Nat :=
  match cloudUInt n with
  | some v => .ok v.toNat
  | none => .error .invalidArgument

/-- Mapped CloudEvents string attribute names. -/
def ceStringAttrs : List String :=
  ["specversion", "id", "type", "source", "sink", "priority", "token", "reqid",
   "traceparent", "datacontenttype"]

/-- Mapped CloudEvents integer attribute names. -/
def ceIntAttrs : List String :=
  ["ttl", "plevel", "commstatus", "pformat"]

/-- Validate that every mapped CloudEvents attribute appears only in its required collection
(no string-typed integer attribute, no integer-typed string attribute, no cross-list duplicates)
and at most once, while preserving unrelated extensions. -/
def ceAttrsWellTyped (e : CloudEvent) : Bool :=
  ceStringAttrs.all (fun k =>
    (e.integers.filter (·.1 == k)).isEmpty && (e.strings.filter (·.1 == k)).length ≤ 1) &&
  ceIntAttrs.all (fun k =>
    (e.strings.filter (·.1 == k)).isEmpty && (e.integers.filter (·.1 == k)).length ≤ 1)

/-- Receive inverse of `cloud` on binary-only `CloudEvent` values under a trusted text-parser
contract. Validates mapped attribute kind and uniqueness across both collections before extraction
(preserving unrelated extensions); requires `specversion` `"1.0"`; rejects negative `ttl`/`plevel`;
keeps `commstatus` as a signed Int32; accepts any unique incoming text `datacontenttype` or its
absence (`dsn~ce-payload-inbound-octets~1`, `dsn~ce-payload-inbound-encoding-id~1`); requires
binary `data` presence iff integer `pformat` in `0..65535` is present
(`dsn~ce-pformat-receiver-range~1`); preserves present-empty strings distinct from absence; and
validates the reconstructed message. -/
def uncloud (P : TextParser) (e : CloudEvent) : Except UCode Message := do
  if !ceAttrsWellTyped e then throw .invalidArgument
  let spec ← unique e.strings "specversion"
  if spec != some "1.0" then throw .invalidArgument
  let id ← required (← parseOpt P.id (← unique e.strings "id"))
  let kind ← required ((← unique e.strings "type").bind kindOf)
  let source ← required (← parseOpt P.uri (← unique e.strings "source"))
  let sink ← parseOpt P.uri (← unique e.strings "sink")
  let priority ← priorityOf (← unique e.strings "priority")
  let token ← unique e.strings "token"
  let requestId ← parseOpt P.id (← unique e.strings "reqid")
  let trace ← unique e.strings "traceparent"
  let _ ← unique e.strings "datacontenttype"
  let ttl ← (← unique e.integers "ttl").mapM ceUnsigned
  let permission ← (← unique e.integers "plevel").mapM ceUnsigned
  let status ← (← unique e.integers "commstatus").mapM statusOf
  let pformat ← unique e.integers "pformat"
  let encoding ← pformat.mapM fun n =>
    if 0 ≤ n ∧ n ≤ 65535 then (.ok n.toNat : Except UCode Nat) else .error .invalidArgument
  if e.data.isSome != encoding.isSome then throw .invalidArgument
  let m : Message := { id, kind, source, sink, priority, ttl, permission, status, requestId,
                       token, trace, encoding, payload := e.data }
  if !m.valid then throw .invalidArgument
  return m

/-- Receive inverse at the full CloudEvents parser boundary, rejecting typed payload variants
(`text_data`, `proto_data`, JSON `data`) before delegating to `uncloud`
(`dsn~ce-payload-inbound-reject-typed-payload~1`). -/
def uncloudInput (P : TextParser) (i : CloudInput) : Except UCode Message := do
  let e ← i.toCloudEvent
  uncloud P e

/-- Unsigned decimal through the trusted parser, accepting any non-empty ASCII digit spelling
(`dsn~up-transport-mqtt5-permission-level-decimal~1`,
`dsn~up-transport-mqtt5-content-type-receiver~1`). -/
def decimal (P : TextParser) (s : String) : Except UCode Nat :=
  if !unsignedDecimalText s then .error .invalidArgument
  else match P.nat s with
    | some n => .ok n
    | none => .error .invalidArgument

/-- Signed decimal through the trusted parser, accepting optional `-` followed by ASCII digits
(`dsn~up-transport-mqtt5-commstatus-decimal~1`). -/
def signed (P : TextParser) (s : String) : Except UCode Int :=
  if !signedDecimalText s then .error .invalidArgument
  else match P.int s with
    | some n => .ok n
    | none => .error .invalidArgument

/-- Whole-packet receive inverse of `mqtt` under a trusted text-parser contract. The version
marker `uP` must be `1`; every mapped User Property key (`uP`, `1`-`8`, `10`, `11`) is read
exactly once (duplicates refused); TTL reconstruction delegates to strict `restoreTtl`
(`dsn~up-transport-mqtt5-ttl-receiver-expiry~1`,
`dsn~up-transport-mqtt5-ttl-receiver-zero-interval~2`); `permission_level` (`7`) accepts unsigned
decimal text within `u32`; `commstatus` (`8`) accepts signed decimal text kept as `Int32`
(`dsn~up-transport-mqtt5-property-presence-receipt~1`,
`dsn~up-transport-mqtt5-permission-level-decimal~1`,
`dsn~up-transport-mqtt5-commstatus-decimal~1`); Content Type and payload share `restoreBodyWith`
(unsigned decimal `0..65535` with present payload, or absent with empty body); and the
reconstructed message must pass validation. -/
def unmqtt (P : TextParser) (p : Packet) : Except UCode Message := do
  let marker ← unique p.properties "uP"
  if marker != some "1" then throw .invalidArgument
  let id ← required (← parseOpt P.id (← unique p.properties "1"))
  let kind ← required ((← unique p.properties "2").bind kindOf)
  let source ← required (← parseOpt P.uri (← unique p.properties "3"))
  let sink ← parseOpt P.uri (← unique p.properties "4")
  let priority ← priorityOf (← unique p.properties "5")
  let ttlText ← unique p.properties "6"
  let ttlRaw ← required (restoreTtl ttlText.toList p.expiry)
  let permission ← (← unique p.properties "7").mapM (decimal P)
  if permission.any (· ≥ 2^32) then throw .invalidArgument
  let status ← ((← unique p.properties "8").mapM (signed P)) >>= fun x => x.mapM statusOf
  let token ← unique p.properties "10"
  let trace ← unique p.properties "11"
  let requestId ← parseOpt P.idBytes p.correlation
  let (encoding, payload) ← required (restoreBodyWith P.nat p.contentType p.body)
  let m : Message := { id, kind, source, sink, priority
                       ttl := if ttlRaw == 0 then none else some ttlRaw
                       permission, status, requestId, token, trace, encoding, payload }
  if !m.valid then throw .invalidArgument
  return m

/-- Checked deduplicated MQTT 5 Topic Filters projected from `Service.listeners` for the configured
MQTT deployment (`mqttLocal` or `mqttRemote`). -/
def mqttServiceFilters (s : Service) : Option (List String) :=
  match s.config.mapping with
  | .mqttLocal => do
    let lists ← s.listeners.mapM fun r => mqttLocalFilters s.config.emissionName r.pattern
    return lists.flatten.eraseDups
  | .mqttRemote => do
    let f ← mqttRemoteFilter s.config.emissionName
    return if s.listeners.isEmpty then [] else [f]
  | _ => none

/-- Reconciled MQTT 5 broker `SUBSCRIBE` and `UNSUBSCRIBE` actions
(`req~up-transport-mqtt5-resubscribe~2`). -/
structure SubscriptionActions where
  /-- Topic Filters to send in MQTT 5 `SUBSCRIBE` packets. -/
  subscribe : List String := []
  /-- Topic Filters to send in MQTT 5 `UNSUBSCRIBE` packets. -/
  unsubscribe : List String := []
  deriving DecidableEq

/-- Missing and stale filters. An uncertain filter may be present or absent, so issue the
operation that establishes its desired state regardless of the last acknowledgement. -/
def reconcileFilters (active acknowledged uncertain : List String) : SubscriptionActions :=
  let act := active.eraseDups
  { subscribe := act.filter fun f => !acknowledged.contains f || uncertain.contains f
    unsubscribe := (acknowledged ++ uncertain).eraseDups.filter (!act.contains ·) }

/-- Exact difference when the broker state is known. -/
def diffFilters (active acknowledged : List String) : SubscriptionActions :=
  reconcileFilters active acknowledged []

/-- Durable MQTT 5 settings, desired subscriptions, last confirmed state and unresolved
requests. Each issued pair identifies a filter and the batch that last targeted it.
The model assumes ordered broker processing per connection with explicit positive and
rejected SUBACK settlement (`req~up-transport-mqtt5-resubscribe~2`). -/
structure Session where
  /-- Configurable Clean Start bit. -/
  cleanStart : Bool
  /-- Session Expiry Interval in seconds. -/
  sessionExpiry : UInt32
  /-- Currently required Topic Filters projected from active registrations. -/
  active : List String := []
  /-- Topic Filters last acknowledged by the broker in the current session. -/
  acknowledged : List String := []
  /-- Topic Filters installed at unacceptable QoS/capabilities or retaining unresolved broker
  membership across `Session Present = true` or superseded `UNSUBSCRIBE` requests, requiring
  retry while wanted or broker `UNSUBSCRIBE` cleanup once removed. -/
  downgraded : List String := []
  /-- Latest unresolved SUBSCRIBE per filter, retained through disconnection. -/
  issuedSubscribe : List (String × Nat) := []
  /-- Latest unresolved UNSUBSCRIBE per filter, retained through disconnection. -/
  issuedUnsubscribe : List (String × Nat) := []
  /-- Logical batch number, monotonically increasing across connections and session resets. -/
  lastIssue : Nat := 0
  /-- Connection status. -/
  connected : Bool := false
  deriving DecidableEq

/-- Filters whose broker membership is unknown or locally unacceptable (unresolved requests or
filters recorded in `downgraded`). -/
def Session.uncertain (s : Session) : List String :=
  (s.issuedSubscribe ++ s.issuedUnsubscribe).map Prod.fst ++ s.downgraded

/-- Final desired work, including offline edits that have never been issued. -/
def Session.required (s : Session) : SubscriptionActions :=
  reconcileFilters s.active s.acknowledged s.uncertain

/-- Desired subscriptions still to confirm. -/
def Session.pendingSubscribe (s : Session) : List String := s.required.subscribe

/-- Desired removals still to confirm. -/
def Session.pendingUnsubscribe (s : Session) : List String := s.required.unsubscribe

/-- Losing the connection preserves unresolved requests even if desired filters change. -/
def Session.disconnect (s : Session) : Session := { s with connected := false }

/-- Record a nonempty batch under the resulting session's `lastIssue`. A later request
for the same filter supersedes its earlier ticket, including across direction changes.
When a new `SUBSCRIBE` supersedes an in-flight `UNSUBSCRIBE`, retain uncertainty in
`downgraded` until a subsequent positive `SUBACK` or `UNSUBACK` settles the broker state. -/
private def issue (s : Session) (a : SubscriptionActions) : Session × SubscriptionActions :=
  let touched := a.subscribe ++ a.unsubscribe
  let id := s.lastIssue + 1
  let superseded :=
    (s.issuedUnsubscribe.filter fun x => a.subscribe.contains x.1).map Prod.fst
  let update := fun (old : List (String × Nat)) (new : List String) =>
    (old.filter fun x => !touched.contains x.1) ++ new.map (·, id)
  ({ s with downgraded := if superseded.isEmpty then s.downgraded
                          else (s.downgraded ++ superseded).eraseDups
            issuedSubscribe := update s.issuedSubscribe a.subscribe
            issuedUnsubscribe := update s.issuedUnsubscribe a.unsubscribe
            lastIssue := if touched.isEmpty then s.lastIssue else id }, a)

/-- Update desired filters. Offline edits never create or erase issued work. While connected,
issue a new request only if the same operation is not already outstanding for that filter. -/
def Session.syncFilters (s : Session) (filters : List String) : Session × SubscriptionActions :=
  let t := { s with active := filters.eraseDups }
  if !t.connected then (t, {}) else
    issue t {
      subscribe := t.pendingSubscribe.filter fun f => (t.issuedSubscribe.lookup f).isNone
      unsubscribe := t.pendingUnsubscribe.filter fun f => (t.issuedUnsubscribe.lookup f).isNone }

/-- Synchronize desired active filters from `Service.listeners` via `mqttServiceFilters`. -/
def Session.syncFromService (s : Session) (svc : Service) :
    Option (Session × SubscriptionActions) :=
  (mqttServiceFilters svc).map s.syncFilters

/-- Confirm a SUBACK only for the outstanding filter and issue number on this connection. -/
def Session.ackSubscribe (s : Session) (f : String) (id : Nat) : Session :=
  if s.connected && s.issuedSubscribe.lookup f == some id then
    { s with acknowledged := (s.acknowledged ++ [f]).eraseDups
             downgraded := s.downgraded.filter (· != f)
             issuedSubscribe := s.issuedSubscribe.filter (·.1 != f) }
  else s

/-- Clear an outstanding SUBSCRIBE after a broker-rejected or unusable SUBACK on this
connection. When `brokerInstalled` is true (positive SUBACK `0x00..0x02` failing local QoS
or capability checks), remove `f` from `acknowledged` and record it in `downgraded` so retry
and broker `UNSUBSCRIBE` cleanup remain pending. When `brokerInstalled` is false (negative
SUBACK in `subackRefusals`), preserve `acknowledged` and `downgraded` unchanged because
MQTT 5.0 §3.8.4 leaves any existing broker subscription intact. -/
def Session.rejectSubscribe (s : Session) (f : String) (id : Nat)
    (brokerInstalled : Bool := false) : Session :=
  if s.connected && s.issuedSubscribe.lookup f == some id then
    if brokerInstalled then
      { s with acknowledged := s.acknowledged.filter (· != f)
               downgraded := (s.downgraded ++ [f]).eraseDups
               issuedSubscribe := s.issuedSubscribe.filter (·.1 != f) }
    else
      { s with issuedSubscribe := s.issuedSubscribe.filter (·.1 != f) }
  else s

/-- Confirm an UNSUBACK only for the outstanding filter and issue number on this connection. -/
def Session.ackUnsubscribe (s : Session) (f : String) (id : Nat) : Session :=
  if s.connected && s.issuedUnsubscribe.lookup f == some id then
    { s with acknowledged := s.acknowledged.filter (· != f)
             downgraded := s.downgraded.filter (· != f)
             issuedUnsubscribe := s.issuedUnsubscribe.filter (·.1 != f) }
  else s

/-- On resume, force every uncertain filter toward its final desired state and preserve prior
uncertainty in `downgraded` until the resumed ticket settles positively. A new broker session
instead starts empty. Retire all old tickets before issuing the new batch
(`req~up-transport-mqtt5-resubscribe~2`). -/
def reconnect (s : Session) (present : Bool) : Session × SubscriptionActions :=
  let actions := if present then s.required else diffFilters s.active []
  issue { s with active := s.active.eraseDups, connected := true
                 acknowledged := if present then s.acknowledged.eraseDups else []
                 downgraded := if present then s.uncertain.eraseDups else []
                 issuedSubscribe := [], issuedUnsubscribe := [] } actions

end UPProtocol.Transport.Classic

namespace UPProtocol.Transport.Classic.Broker

/-- Names are bounded by middleware bytes, not Unicode character count. -/
def iceName (localHost : String) (m : Message) : Option String :=
  (serviceName localHost m).filter (fun x => x.utf8ByteSize ≤ 255)

/-- Zenoh operators and recursive wildcards cannot occur in literal authority segments. -/
def zenohHostOk (host : String) : Bool :=
  hostNameOk host && !host.toList.any (fun c => "/*$?#{}".toList.contains c)

/-- Eleven canonical segments for PUT. Publish scope remains encoded in metadata. -/
def putKey (host : String) (m : Message) : Option String := do
  guard (m.valid && substitutionOk .zenoh host m &&
    (substitutedAddresses .zenoh m).all (fun u => zenohHostOk (emitted host u)))
  let pad := if m.kind == .publish then "/{}/{}/{}/{}/{}" else ""
  let key := "up/" ++ topic host m ++ pad
  guard ((key.splitOn "/").length == 11)
  return key

/-- Only the current generation of a PUT can enqueue an admitted message. -/
def admitPut (host : String) (isPut : Bool) (installed supplied now : Nat)
    (res : Resource) (parse : Bytes → Option Message) : Option Message := do
  guard (isPut && installed == supplied)
  let m ← zenohReceive (some res.attachment) res.body parse
  guard (putKey host m == some res.key && m.fresh now)
  return m

/-- Validate a complete image independently of the other side of the match. A
Publish sink is five placeholders. Only patterns admit whole-field wildcards. -/
def keyShape (pattern : Bool) (parts : List String) : Bool :=
  let sink := parts.drop 6
  parts.length == 11 && parts.head? == some "up" &&
    (!sink.contains "{}" || sink.all (· == "{}")) &&
    (parts.zipIdx.all fun (v,i) =>
      if i == 0 then true
      else if pattern && v == "*" then true
      else if i ≥ 6 && v == "{}" then true
      else if i == 1 || i == 6 then zenohHostOk v
      else
        let major := i == 4 || i == 9
        !v.isEmpty && v.length ≤ (if major then 2 else 4) &&
          v != (if major then "FF" else "FFFF") && ((i != 3 && i != 8) || v != "0") &&
          (v.length == 1 || !v.startsWith "0") &&
          v.toList.all (fun c => c.isHexDigit && !c.isLower))

/-- Whole-segment filter compilation. Numeric fields use minimal uppercase hex. -/
def compiledMatch (pattern key : List String) (registered cap : Nat) : Bool :=
  registered < cap && keyShape true pattern && keyShape false key &&
    (pattern.zip key).all (fun (p,v) => p == "*" || p == v)

/-- Bounded per-priority queue outcomes are local observations only. -/
inductive Offer where
  /-- Cancelled or listener gone. -/
  | stopped
  /-- Retry on capacity wake. -/
  | blocked
  /-- Observable congestion loss. -/
  | dropped
  /-- Committed locally. -/
  | queued (priority : Nat)
  deriving DecidableEq

/-- The stock descending codes map CS0 through CS6 to 7 through 1. -/
def congestion (p : UPriority) (n cap : Nat) (blockOnFull cancelled : Bool) : Offer :=
  if cancelled then .stopped
  else if n ≥ cap then if blockOnFull then .blocked else .dropped
  else .queued (8 - (effectivePriority p).rank)

/-- Refusal preserves the old slab. Only a live attested POSIX provider may issue a loan. -/
def replaceSlab (old new : Bytes) (request alignment cap : Nat)
    (posix attested live : Bool) : Bool × Bytes :=
  if posix && attested && live && 0 < alignment && (alignment &&& (alignment - 1)) == 0 &&
      request ≤ cap && new.length == request then (true,new) else (false,old)

/-- Explicit TTL dialect. Legacy seconds are accepted only under the bounded profile. -/
inductive Dialect where
  /-- Stage 5. -/
  | strict
  /-- v1.6 alpha.7. -/
  | legacy
  deriving DecidableEq

/-- Exact transmit dialect, omitting field 6 only for integral legacy seconds. -/
def publishPacket (dialect : Dialect) (host : String) (remote : Bool)
    (m : Message) : Except UCode Packet := do
  let p ← mqtt host remote m
  if dialect == .legacy && m.ttl.getD 0 % 1000 == 0 then
    return { p with properties := p.properties.filter (·.1 != "6") }
  return p

/-- An original millisecond value wins even if a broker reports zero interval. -/
def ttlReceipt (d : Dialect) (raw : List String) (sec : Option Nat) : Option (Nat × Bool) := do
  guard (sec.all (· < 2^32))
  if raw.isEmpty && sec.isSome && d != .legacy then none
  else return (← restoreTtl raw sec, raw.isEmpty && sec.isSome)

/-- UTF-8 is decoded by the String boundary. Exclude null, controls and noncharacters. -/
def mqttText (s : String) : Bool :=
  mqttStringOk s && s.toList.all fun c =>
    let n := c.toNat
    n ≥ 32 && (n < 127 || n > 159) && (n < 64976 || n > 65007) && n % 65536 < 65534

/-- Exact PUBLISH extent for the mapped fields. PFI has a two-byte property cost. -/
def packetExtent (p : Packet) (qos : Nat) (pid : Option Nat) (pfi : Option Nat)
    (limit backing : Nat) : Option Nat := do
  guard (qos ≤ 2 && (if qos == 0 then pid.isNone else pid.any (fun x => 0 < x && x < 65536)) &&
    pfi.all (· ≤ 1) && (pfi != some 1 || (String.fromUTF8? ⟨p.body.toArray⟩).isSome) &&
    !p.target.isEmpty && mqttText p.target && !p.target.contains '+' && !p.target.contains '#' &&
    p.properties.all (fun x => mqttText x.1 && mqttText x.2) && p.contentType.all mqttText &&
    p.correlation.all (·.length == 16) && p.expiry.all (· < 2^32))
  let props := p.properties.foldl (fun n x => n + 1 + mqttStringSize x.1 + mqttStringSize x.2) 0 +
    (if p.expiry.isSome then 5 else 0) + (if p.correlation.isSome then 19 else 0) +
    (p.contentType.map (fun x => 1 + mqttStringSize x)).getD 0 + (if pfi.isSome then 2 else 0)
  let rem := mqttStringSize p.target + (if qos > 0 then 2 else 0) + varIntSize props +
    props + p.body.length
  let total := 1 + varIntSize rem + rem
  guard (rem ≤ 268435455 && total ≤ limit && total ≤ backing)
  return total

/-- A checked PUBLISH uses the original UUID clock and reconstructs the actual routing target.
The trusted emitter resolves shorthand. A D2D destination must match the receiving
authority independently. Response Topic cannot override the sink. -/
def receivePacket (parser : TextParser) (d : Dialect) (emitter receiver : String) (remote : Bool)
    (p : Packet) (qos : Nat) (pid pfi : Option Nat) (limit backing now : Nat) :
    Except UCode Message := do
  let some _ := packetExtent p qos pid pfi limit backing | throw .outOfRange
  let raw := (p.properties.filter (·.1 == "6")).map Prod.snd
  let some (ttl,_) := ttlReceipt d raw p.expiry | throw .invalidArgument
  let m ← unmqtt parser p
  -- unmqtt has checked unique keys, parsed decimals, in-width URIs and presence.
  if !mqttDomain emitter remote m || p.target != mqttTarget emitter remote m ||
      (p.properties.lookup "1").map String.toLower != some (idText m.id) ||
      m.ttl.getD 0 != ttl then throw .invalidArgument
  if remote && (m.sink.map Uri.authority != some receiver ||
      emitted emitter m.source != emitter) then throw .invalidArgument
  if !m.fresh now then throw .deadlineExceeded
  return if remote then {m with source.authority := emitter} else m

/-- Protocol state retains ambiguity across a lost acknowledgment. -/
inductive Phase where
  /-- QoS 1. -/
  | puback
  /-- QoS 2 first exchange. -/
  | pubrec
  /-- PUBREL issued. Retain the broker’s PUBREC observation through replay. -/
  | pubcomp (zeroRecipients : Bool)
  /-- No positive recipient count is inferred. -/
  | done (zeroRecipients : Bool)
  /-- Terminal broker result. -/
  | refused (reason : Nat)
  deriving DecidableEq

/-- An attempt is bound to a connection epoch and a quarantined packet identifier. -/
structure Attempt where
  /-- Connection generation. -/
  epoch : Nat
  /-- Packet identifier. -/
  packet : Nat
  /-- Next expected exchange. -/
  phase : Phase
  deriving DecidableEq

/-- Only the packet-specific acknowledgment advances the attempt. -/
def acknowledgedStep (a : Attempt) (epoch packet kind reason : Nat) : Option Attempt := do
  guard (epoch == a.epoch && packet == a.packet && packet > 0 && packet < 65536)
  let allowed := [0,0x10,0x80,0x83,0x87,0x90,0x91,0x97,0x99]
  let phase ← match a.phase with
    | .puback => do
      guard (kind == 4 && allowed.contains reason)
      pure (if reason ≥ 128 then Phase.refused reason else .done (reason == 16))
    | .pubrec => do
      guard (kind == 5 && allowed.contains reason)
      pure (if reason ≥ 128 then Phase.refused reason else .pubcomp (reason == 16))
    | .pubcomp zero => do
      guard (kind == 7 && (reason == 0 || reason == 0x92))
      pure (if reason == 0 then Phase.done zero else .refused reason)
    | _ => none
  return { a with phase }

/-- Reject stale, negative or insufficient SUBACKs before installing a filter.
Callers that also need to release the outstanding ticket on a broker-rejected SUBACK use
`settleSubscribe`. -/
def grantFilter (s : Session) (f : String) (issueId minimum grant : Nat)
    (hasShared noLocal wildAvailable sharedAvailable idAvailable useId : Bool) :
    Option Session := do
  guard (s.connected && s.issuedSubscribe.lookup f == some issueId && minimum ≤ grant &&
    grant ≤ 2 && (!hasShared || (sharedAvailable && !noLocal)) && (!useId || idAvailable) &&
    (wildAvailable || (!f.contains '+' && !f.contains '#')))
  return s.ackSubscribe f issueId

/-- OASIS MQTT 5.0 §3.9.3 Table 3-8 SUBACK failure reason codes. -/
def subackRefusals : List Nat :=
  [0x80, 0x83, 0x87, 0x8F, 0x91, 0x97, 0x9E, 0xA1, 0xA2]

/-- Settle an in-flight SUBACK for the active ticket `(f, issueId)` on this connection.
Returns `none` when offline, stale, or given a reason code outside OASIS MQTT 5.0 §3.9.3
SUBACK codes (`0x00..0x02` and `subackRefusals`); a `none` result indicates a malformed or
out-of-table broker packet rather than a valid refusal and leaves the in-flight ticket
unchanged for protocol-error disconnect handling. Returns `some (true, s.ackSubscribe f issueId)`
on an accepted grant, and `some (false, s.rejectSubscribe f issueId (grant ≤ 2))` when a live
valid SUBACK is negative, insufficient, or fails negotiated broker capability checks. -/
def settleSubscribe (s : Session) (f : String) (issueId minimum grant : Nat)
    (hasShared noLocal wildAvailable sharedAvailable idAvailable useId : Bool) :
    Option (Bool × Session) := do
  guard (s.connected && s.issuedSubscribe.lookup f == some issueId &&
    (grant ≤ 2 || subackRefusals.contains grant))
  match grantFilter s f issueId minimum grant hasShared noLocal wildAvailable
      sharedAvailable idAvailable useId with
  | some granted => return (true, granted)
  | none => return (false, s.rejectSubscribe f issueId (grant ≤ 2))

/-- Yield on takeover and require a credential change after authorization failure. -/
def retryAt (now delay deadline remaining reason : Nat) (closed refreshed : Bool) : Option Nat :=
  if !closed && remaining > 0 && delay > 0 && now + delay ≤ deadline &&
      ![0x8E,0x95].contains reason && (reason != 0x87 || refreshed) then some (now + delay)
  else none

/-- Retain packet attempts and duplicate history independently from filter state. -/
structure Connection where
  /-- Broker subscription knowledge. -/
  session : Session
  /-- Transport incarnation. -/
  epoch : Nat
  /-- Oldest first, including uncertain submissions. -/
  pending : List Attempt
  /-- Packet IDs and inclusive exclusion times. -/
  quarantine : List (Nat × Nat)
  /-- Inbound QoS 2 ownership. True means PUBREL received, PUBCOMP still owed. -/
  received : List (Nat × Bool)
  /-- Absolute ping response deadline. -/
  pingDue : Option Nat
  /-- Forbid reconnect and further exposure. -/
  closing : Bool
  /-- Outstanding user invocations. -/
  callbacks : Nat
  deriving DecidableEq

/-- QoS zero settles at the write. Other levels reserve an ID before exposure. -/
def startPublish (c : Connection) (qos pid now cap : Nat) : Option Connection := do
  guard (c.session.connected && !c.closing && qos ≤ 2)
  if qos == 0 then
    guard (pid == 0)
    return c
  guard (0 < pid && pid < 65536 && c.pending.length < cap &&
    !c.pending.any (·.packet == pid) && !c.quarantine.any (fun x => x.1 == pid && now ≤ x.2))
  let phase := if qos == 1 then Phase.puback else .pubrec
  return { c with pending := c.pending ++ [⟨c.epoch,pid,phase⟩] }

/-- Keep unresolved attempts ordered. Quarantine an ID only at terminal settlement. -/
def settlePublish (c : Connection) (epoch pid kind reason now delay : Nat) :
    Option (Phase × Connection) := do
  guard (c.session.connected && c.epoch == epoch)
  let old ← c.pending.find? (·.packet == pid)
  let next ← acknowledgedStep old epoch pid kind reason
  if let .pubcomp _ := next.phase then
    return (next.phase, { c with pending := c.pending.replace old next })
  let held := (pid,now+delay) :: c.quarantine.filter (fun x => now ≤ x.2)
  return (next.phase, { c with pending := c.pending.erase old, quarantine := held })

/-- A ping timeout disconnects, preserving uncertainty and unsubscribe debt. -/
def pingTick (c : Connection) (now : Nat) : Connection :=
  if c.pingDue.any (· < now) then { c with session := c.session.disconnect } else c

/-- An owned PID cannot run the listener twice, regardless of the DUP flag. -/
def incomingOnce (c : Connection) (pid cap : Nat) (_dup : Bool) : Bool × Connection :=
  if c.closing || !c.session.connected || pid == 0 || pid ≥ 65536 ||
      (c.received.lookup pid).isSome || c.received.length ≥ cap then (false,c)
  else (true, { c with received := (pid,false) :: c.received })

/-- PUBREL is idempotent. Repetition cannot allocate a second return or callback. -/
def incomingRel (c : Connection) (epoch pid : Nat) : Connection :=
  if c.session.connected && c.epoch == epoch then
    {c with received := c.received.replace (pid,false) (pid,true)}
  else c

/-- Only a completed PUBCOMP write for this link releases the owned PID. -/
def incomingComp (c : Connection) (epoch pid : Nat) (written : Bool) : Connection :=
  if c.session.connected && c.epoch == epoch && written then
    {c with received := c.received.erase (pid,true)}
  else c

/-- Close is available offline. Deferred callbacks prevent premature destruction. -/
def closeLink (c : Connection) : Connection × Bool :=
  ({ c with closing := true, session := c.session.disconnect }, c.callbacks == 0)

/-- Each local queue contains full canonical PUTs. A blocked writer owns its message. -/
structure Scheduler where
  /-- Listener fence. -/
  generation : Nat
  /-- Admission stopped. -/
  closed : Bool
  /-- Priority and immutable content. -/
  jobs : List (Nat × Message)
  /-- Observable congestion. -/
  dropped : Nat
  /-- Independent receive pump. -/
  inbound : List Message
  deriving DecidableEq

/-- Bounded priority submission. Neither blocking nor cancellation mutates receive progress. -/
def enqueuePut (s : Scheduler) (host : String) (generation cap : Nat)
    (blockOnFull cancelled : Bool) (m : Message) : Offer × Scheduler :=
  let rank := 8 - (effectivePriority m.priority).rank
  let used := (s.jobs.filter (·.1 == rank)).length
  let stop := cancelled || s.closed || s.generation != generation || (putKey host m).isNone
  match congestion m.priority used cap blockOnFull stop with
  | .queued i => (.queued i,{s with jobs := s.jobs ++ [(i,m)]})
  | .dropped => (.dropped,{s with dropped := s.dropped + 1})
  | other => (other,s)

/-- A waiting writer does not own the receive pump. A stale listener cannot dequeue. -/
def dispatchInbound (s : Scheduler) (g : Nat) : Option (Message × Scheduler) := do
  guard (!s.closed && s.generation == g)
  let m :: rest := s.inbound | none
  return (m,{s with inbound := rest})

/-- The local completion records transfer to the transport only. -/
def flushOne (s : Scheduler) : Option (Message × Scheduler) := do
  guard (!s.closed)
  let i ← (s.jobs.map Prod.fst).min?
  let job ← s.jobs.find? (·.1 == i)
  return (job.2,{s with jobs := s.jobs.erase job})

/-- Freeze the actual packet, backing size and attempt together before a direct write. -/
def prepareWrite (c : Connection) (d : Dialect) (host : String) (remote : Bool) (m : Message)
    (qos granted pid now cap limit backing : Nat) (pfi : Option Nat) :
    Except UCode (Packet × Nat × Connection) := do
  if qos > granted || granted > 2 then throw .unimplemented
  let p ← publishPacket d host remote m
  let some size := packetExtent p qos (if qos == 0 then none else some pid) pfi limit backing
    | throw .outOfRange
  if !m.fresh now then throw .deadlineExceeded
  let some reserved := startPublish c qos pid now cap | throw .resourceExhausted
  return (p,size,reserved)

/-- The only replay entry checks disconnect and negotiated Session Present. MQTT 5
§3.1.2.11.2 reserves the all-ones interval for sessions that never expire. Broker wildcard
and shared capabilities apply across both active filters and emitted subscription actions.
Without Session Present, old attempts are returned as uncertain, never replayed, and
quarantined through `now + delay` inclusive alongside still-active prior quarantines. -/
def recoverSession (c : Connection) (present wild shared : Bool) (lostAt now : Nat)
    (delay : Nat := 0) :
    Option (Connection × List Attempt × List Attempt × SubscriptionActions) := do
  guard (!c.session.connected && lostAt ≤ now &&
    (!present || c.session.sessionExpiry.toNat == 0xFFFFFFFF ||
      now < lostAt + 1000 * c.session.sessionExpiry.toNat))
  guard (!c.closing && (!present || (!c.session.cleanStart && c.session.sessionExpiry > 0)))
  let (session,actions) := reconnect c.session present
  let filterAllowed (f : String) : Bool :=
    (wild || (!f.contains '#' && !f.contains '+')) &&
    (shared || !f.startsWith "$share/")
  guard (c.session.active.all filterAllowed &&
    (actions.subscribe ++ actions.unsubscribe).all filterAllowed)
  let replay := if present then c.pending.map (fun a => { a with epoch := c.epoch+1 }) else []
  let held := c.quarantine.filter (fun x => now ≤ x.2)
  let quarantine :=
    if present then held
    else (c.pending.map fun a => (a.packet, now + delay)) ++ held
  let next := { c with session, epoch := c.epoch+1, pending := replay, quarantine,
                       pingDue := none, received := if present then c.received else [] }
  return (next,replay,if present then [] else c.pending,actions)

end UPProtocol.Transport.Classic.Broker
