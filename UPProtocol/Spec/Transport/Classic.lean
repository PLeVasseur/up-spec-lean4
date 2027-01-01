import UPProtocol.Spec.Transport.Message

/-!
# Classic admission, FIFO reception and listener lifetimes

## Main definitions

`gate`, `send`, `complete`, `Pattern.valid`, `register`, `scan`, `dispatch`, `PendingUnregister`,
`UnregisterResult`, `resumeUnregister`, `startUnregister`, `unregister`, `hostNameOk`, `mqttHostOk`,
`hostNameOkFor`, `configure`, `substitutedAddresses`, `substitutionOk`, `mqttStringOk`,
`mqttTarget`, `mqttRemainingLength`, `mqttPacketSize`, `mqttWireOk`, `mqttDomain`,
`exceedsMqttPacketLimit`, `segments`, `topic`, `properties`, `mqttFilterAuthority`, `mqttFilterUri`,
`mqttLocalFilters`, `mqttRemoteFilter`, `captureUnregister`, `PendingUnregister.blocked`,
`resolveAuthority`, `authorityDenied`, `patternDenied`, `messageDenied`, `registerChecked`,
`Service.drainingKey`, `arriveChecked`, `startUnregisterDraining`, `resumeUnregisterDraining`.

## Main theorems

See `UPProtocol.Thm.Transport.Classic` for proofs of the following results.
`validation_first`, `handover_exact`, `first_match`, `unregister_cancels`, `no_start_after`,
`no_start_while_unregistered`, `outside_waits_for_marked`, `mutual_self_unregister_completes`,
`resume_removed_not_found`, `configured_host_nonempty`, `configured_host_checked`,
`checked_segments_nonempty`, `checked_segments_nonwildcard`, `mqtt_wire_limits_out_of_range`,
`mqtt_packet_limit_step4`.

## up-spec References

* `basics/uri.adoc`
  * `def~uri-text-grammar~1`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
  * `dsn~utransport-send-refusal-order-in-domain-not-unrepresentable~1`
  * `dsn~utransport-send-error-unrepresentable~1`
  * `dsn~utransport-send-handed-over~1`
  * `dsn~utransport-receive-least-recent~1`
  * `dsn~utransport-registerlistener-idempotent~2`
  * `req~utransport-registerlistener-prevent-unauthorized-access~2`
  * `req~utransport-registerlistener-permission-denied~1`
  * `dsn~utransport-unregisterlistener-error-notfound~2`
  * `dsn~utransport-unregisterlistener-error-invalid-parameter~2`
  * `dsn~utransport-unregisterlistener-no-self-wait~2`
  * `dsn~utransport-unregisterlistener-stop-invoking-listeners~2`
  * `dsn~utransport-unregisterlistener-completes-after-inflight~2`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-segment-authority-value~2`
  * `dsn~up-transport-mqtt5-segment-authority-wildcard~1`
  * `dsn~up-transport-mqtt5-segment-resource-wildcard~1`
  * `dsn~up-transport-mqtt5-e2e-topic-filter-publish~2`
  * `dsn~up-transport-mqtt5-e2e-topic-filter-directed~2`
  * `dsn~up-transport-mqtt5-d2d-topic-filter~1`
  * `dsn~up-transport-mqtt5-attributes-mapping~6`
* `up-l1/bindings/zenoh.adoc`
  * `dsn~up-transport-zenoh-segment-authority-empty~1`
* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-uuri-encoding-authority~1`
-/

namespace UPProtocol.Transport.Classic

/-- Selected Classic profile. Only off-vehicle MQTT has a prior destination check here. -/
inductive Mapping where
  /-- CloudEvents 1.0. -/
  | cloudEvents
  /-- In-vehicle MQTT 5. -/
  | mqttLocal
  /-- Off-vehicle MQTT 5. -/
  | mqttRemote
  /-- Zenoh pub/sub. -/
  | zenoh
  /-- Classic iceoryx2. -/
  | iceoryx
  deriving DecidableEq

/-- A typed refusal cannot be confused with successful transfer. -/
inductive Refusal where
  /-- Invalid UMessage. -/
  | validation
  /-- Missing remote MQTT destination. -/
  | destination
  /-- No intrinsic image. -/
  | domain
  /-- Determinable source violation. -/
  | authority
  /-- Negotiated limit exceeded. -/
  | negotiated
  /-- Link unavailable. -/
  | link
  /-- No confirmation of transfer. -/
  | unacknowledged
  deriving DecidableEq

/-- Status and causal classification stay separate, even when two statuses coincide. -/
def Refusal.code : Refusal → UCode
  | .validation | .destination => .invalidArgument
  | .domain => .outOfRange
  | .authority => .permissionDenied
  | .negotiated => .resourceExhausted
  | .link => .unavailable
  | .unacknowledged => .unknown

/-- Immutable Classic settings. The ACL and CAP inputs come from the authenticated session. -/
structure Config where
  /-- Selected transport encoding. -/
  mapping : Mapping
  /-- Local authority for OPTIONAL omitted-sink matching only. -/
  localName : Option String := none
  /-- Checked local host/authority name substituted for an empty `authority_name` when emitting
  MQTT topic, Zenoh key-expression and iceoryx2 ServiceName segments
  (`dsn~up-transport-zenoh-segment-authority-empty~1`,
  `dsn~up-transport-iceoryx2-uuri-encoding-authority~1`). Distinct from `localName`. -/
  hostName : Option String := none
  /-- Known authorized source names, if available. -/
  senders : Option (List String) := none
  /-- Authorities barred at registration. -/
  denied : List String := []
  /-- Authenticated principal to claimed permission level. -/
  claims : List (Nat × Nat) := []
  /-- Negotiated payload ceiling (payload bytes only, distinct from `maxPacketBytes`). -/
  maxBytes : Nat := 65536
  /-- Optional broker-negotiated MQTT 5 Maximum Packet Size in total encoded packet bytes
  (CONNACK Maximum Packet Size), enforced at step 4 independently of payload `maxBytes`
  (`dsn~up-transport-mqtt5-attributes-mapping~6`, `dsn~utransport-send-refusal-order~1`). -/
  maxPacketBytes : Option Nat := none
  /-- Configured MQTT 5 PUBLISH QoS level (`0`, `1`, or `2`; default `0`). QoS 1/2 adds the
  two-byte Packet Identifier to `mqttRemainingLength` and `mqttPacketSize`, matching
  `Broker.packetExtent`. -/
  mqttQos : Nat := 0
  /-- Whether MQTT 5 PUBLISH packets carry a Payload Format Indicator property (`+2` property
  bytes in `mqttPropertyBytes`, `mqttRemainingLength`, and `mqttPacketSize`, matching
  `Broker.packetExtent`). -/
  mqttHasPfi : Bool := false
  /-- Total simultaneous registrations. -/
  limit : Nat := 8
  /-- Registrations per exact pattern. -/
  perPattern : Nat := 4
  /-- Listener delivery supported. -/
  push : Bool := true
  /-- Receive operation supported. -/
  pull : Bool := true
  /-- Whether an earlier contractual pre-mapping check refuses missing remote MQTT sinks with
  `InvalidArgument` before the intrinsic D2D domain check. -/
  rejectMissingRemoteSink : Bool := false
  deriving DecidableEq

/-- MQTT 5 topic-forbidden characters (`dsn~up-transport-mqtt5-segment-authority-value~2`). -/
def mqttForbidden (c : Char) : Bool := c == '+' || c == '#' || c == '/' || c == '\x00'

/-- MQTT 5 UTF-8 Encoded String domain (`dsn~up-transport-mqtt5-attributes-mapping~6`): at most
`65,535` encoded bytes and no `U+0000`. Lean strings are always well-formed UTF-8. -/
def mqttStringOk (s : String) : Bool := s.utf8ByteSize ≤ 65535 && !s.toList.contains '\x00'

/-- A usable concrete local authority name: non-empty, not the wildcard `*`, and valid under the
UUri authority grammar (`def~uri-text-grammar~1`), admitting RFC 3986 IPvFuture literals such as
`[v1.a+b]`. -/
def hostNameOk (s : String) : Bool :=
  !s.isEmpty && s != "*" && host s

/-- An MQTT 5 emission authority: a usable concrete local authority that also avoids MQTT 5
topic-forbidden characters (`+`, `#`, `/`, `NUL`) and fits the MQTT 5 UTF-8 Encoded String domain
(`dsn~up-transport-mqtt5-segment-authority-value~2`). -/
def mqttHostOk (s : String) : Bool :=
  hostNameOk s && !s.toList.any mqttForbidden && mqttStringOk s

/-- Zenoh key-expression operators and recursive wildcards forbidden in literal authority
segments (`dsn~up-transport-zenoh-key-expr~2`,
`dsn~up-transport-zenoh-segment-authority-empty~1`). -/
def zenohForbidden (c : Char) : Bool := "/*$?#{}".toList.contains c

/-- A Zenoh emission authority: a usable concrete local authority that also avoids Zenoh
key-expression operator characters (`/`, `*`, `$`, `?`, `#`, `{`, `}`). -/
def zenohHostOk (s : String) : Bool :=
  hostNameOk s && !s.toList.any zenohForbidden

/-- Binding-specific checked emission host predicate: MQTT 5 mappings enforce `mqttHostOk`,
Zenoh enforces `zenohHostOk` (rejecting key-expression operators such as IPvFuture `$`/`*`),
and iceoryx2 enforces concrete UUri authority validity (`hostNameOk`)
(`dsn~up-transport-zenoh-segment-authority-empty~1`,
`dsn~up-transport-iceoryx2-uuri-encoding-authority~1`). -/
def hostNameOkFor (p : Mapping) (s : String) : Bool :=
  match p with
  | .mqttLocal | .mqttRemote => mqttHostOk s
  | .zenoh => zenohHostOk s
  | .iceoryx => hostNameOk s
  | .cloudEvents => true

/-- Mappings that encode address segments and therefore need the local host name for an empty
`authority_name`. -/
def Mapping.segmented : Mapping → Bool
  | .cloudEvents => false
  | _ => true

/-- Emission host name used for empty-authority substitution. -/
def Config.emissionName (c : Config) : String := c.hostName.getD ""

/-- Setup rejects a transport with neither delivery method, a segmented mapping without a
binding-checked emission host resolver (`hostNameOkFor`), and an MQTT mapping with `mqttQos > 2`,
so emission never produces an empty authority segment or unsupported QoS. Optional omitted-sink
matching (`localName`) stays optional. -/
def configure (c : Config) : Option Config :=
  Option.guard (fun s => (s.push || s.pull) &&
    (!s.mapping.segmented || s.hostName.any (hostNameOkFor s.mapping)) &&
    (s.mapping != .mqttLocal && s.mapping != .mqttRemote || s.mqttQos ≤ 2)) c

/-- Look up claimed uPL by authenticated principal, independently of message attributes. -/
def claimedLevel (c : Config) (principal : Nat) : Option Nat := c.claims.lookup principal

/-- Authority segment value emitted for one address, substituting the local name if empty. -/
def emitted (name : String) (u : Uri) : String := if u.authority.isEmpty then name else u.authority

/-- Addresses whose authority segment is emitted (and may require local host substitution) by
mapping `p` for message `m`. Off-vehicle MQTT substitutes only `source` (its `sink` is checked
un-substituted by `mqttRemoteEligible`); Classic iceoryx2 requests emit only the method address. -/
def substitutedAddresses (p : Mapping) (m : Message) : List Uri :=
  match p with
  | .cloudEvents => []
  | .mqttRemote => [m.source]
  | .mqttLocal | .zenoh =>
    m.source :: if m.kind == .publish then [] else m.sink.toList
  | .iceoryx =>
    if m.kind == .request then [m.sink.getD m.source]
    else m.source :: if m.kind == .publish then [] else m.sink.toList

/-- Whether every emitted address of `m` under mapping `p` that requires local host substitution
receives a binding-checked `hostNameOkFor p` substitute. -/
def substitutionOk (p : Mapping) (name : String) (m : Message) : Bool :=
  (substitutedAddresses p m).all fun u => !u.authority.isEmpty || hostNameOkFor p name

/-- Off-vehicle D2D eligibility on the original `UMessage` BEFORE any local substitution:
`sink` must be present with a non-empty, non-wildcard original `authority`. -/
def mqttRemoteEligible (m : Message) : Bool :=
  match m.sink with
  | some u => !u.authority.isEmpty && u.authority != "*"
  | none => false

/-- Every authority segment an MQTT 5 topic for this message carries. Local substitution
applies to `source` and to in-vehicle directed `sink`, never to an off-vehicle D2D `sink`
-/
def mqttAuthorities (name : String) (remote : Bool) (m : Message) : List String :=
  emitted name m.source ::
    if remote then (m.sink.map Uri.authority).toList
    else if m.kind != .publish then (m.sink.map (emitted name)).toList
    else []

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

/-- Retain explicit zero for every present integer property. -/
def property {α : Type} (k : String) (x : Option α) : List (String × α) :=
  x.toList.map (k, ·)

/-- Map attributes using literal presence for optional strings (`10`, `11`) and signed decimal
formatting for `commstatus` (`8`). -/
def properties (m : Message) : List (String × String) :=
  [("uP","1"), ("1",idText m.id), ("2",typeText m.kind), ("3",m.source.render)] ++
    property "4" (m.sink.map Uri.render) ++ property "5" (priorityText m.priority) ++
    property "6" ((m.ttl.filter (· > 0)).map toString) ++
    property "7" (m.permission.map toString) ++
    property "8" (m.status.map fun n => toString n.toInt) ++
    property "10" m.token ++ property "11" m.trace

/-- MQTT Topic Name: the two-segment D2D topic off-vehicle, the in-vehicle topic otherwise. -/
def mqttTarget (name : String) (remote : Bool) (m : Message) : String :=
  if remote then emitted name m.source ++ "/" ++ (m.sink.map Uri.authority).getD ""
  else topic name m

/-- Message Expiry Interval in seconds, rounded up, omitted for an absent or zero TTL. -/
def mqttExpiry (m : Message) : Option Nat := (m.ttl.filter (· > 0)).map fun n => (n + 999) / 1000

/-- Encoded size of an MQTT 5 UTF-8 Encoded String (two-byte length prefix). -/
def mqttStringSize (s : String) : Nat := 2 + s.utf8ByteSize

/-- Encoded size of an MQTT 5 Variable Byte Integer (MQTT 5 §1.5.5). -/
def varIntSize (n : Nat) : Nat :=
  if n < 128 then 1 else if n < 16384 then 2 else if n < 2097152 then 3 else 4

/-- Encoded PUBLISH property bytes: User Properties, Message Expiry Interval, Correlation Data
(16 bytes), Content Type, and optional Payload Format Indicator (`+2` bytes when `hasPfi` is
`true`, consistent with `Broker.packetExtent`). -/
def mqttPropertyBytes (m : Message) (hasPfi : Bool := false) : Nat :=
  (properties m).foldl (fun acc p => acc + 1 + mqttStringSize p.1 + mqttStringSize p.2) 0 +
    (if (mqttExpiry m).isSome then 5 else 0) + (if m.requestId.isSome then 19 else 0) +
    (m.encoding.map fun e => 1 + mqttStringSize (toString e)).getD 0 +
    (if hasPfi then 2 else 0)

/-- Remaining Length of the encoded MQTT 5 PUBLISH packet at the given `qos` (`+2` bytes for
Packet Identifier when `qos > 0`) and optional Payload Format Indicator (`+2` property bytes when
`hasPfi` is `true`): Topic Name, optional Packet Identifier, property length, properties and
payload (MQTT 5 §3.3, consistent with `Broker.packetExtent`). -/
def mqttRemainingLength (name : String) (remote : Bool) (m : Message)
    (qos : Nat := 0) (hasPfi : Bool := false) : Nat :=
  let props := mqttPropertyBytes m hasPfi
  mqttStringSize (mqttTarget name remote m) + (if qos > 0 then 2 else 0) +
    varIntSize props + props + m.bytes.length

/-- Total encoded byte size of the MQTT 5 PUBLISH packet at the given `qos` and optional Payload
Format Indicator: fixed header byte, Variable Byte Integer size of Remaining Length, and
Remaining Length itself (MQTT 5 §2.1, §3.3, consistent with `Broker.packetExtent`). -/
def mqttPacketSize (name : String) (remote : Bool) (m : Message)
    (qos : Nat := 0) (hasPfi : Bool := false) : Nat :=
  let rem := mqttRemainingLength name remote m qos hasPfi
  1 + varIntSize rem + rem

/-- Whole-PUBLISH fixed wire limits (`dsn~up-transport-mqtt5-attributes-mapping~6`): `qos ≤ 2`,
the Topic Name and every mapped UTF-8 string property (including Content Type) is an MQTT 5
UTF-8 Encoded String, the Message Expiry Interval fits four bytes, and the Remaining Length
stays within the Variable Byte Integer maximum `268,435,455`. Broker-negotiated limits stay out
of this test. -/
def mqttWireOk (name : String) (remote : Bool) (m : Message)
    (qos : Nat := 0) (hasPfi : Bool := false) : Bool :=
  qos ≤ 2 &&
    mqttStringOk (mqttTarget name remote m) &&
    (properties m).all (fun p => mqttStringOk p.1 && mqttStringOk p.2) &&
    m.encoding.all (fun e => mqttStringOk (toString e)) &&
    (mqttExpiry m).all (· < 2^32) &&
    mqttRemainingLength name remote m qos hasPfi ≤ 268435455

/-- One domain test shared by the gate, `image`, and `mqtt`.
Off-vehicle D2D requires original sink eligibility before any substitution, every emitted segment
needing substitution requires a `hostNameOk` local host, every emitted authority segment must avoid
MQTT 5 topic-forbidden characters (`+`, `#`, `/`, NUL), and the whole PUBLISH must respect MQTT 5's
fixed wire limits (`dsn~up-transport-mqtt5-attributes-mapping~6`). -/
def mqttDomain (name : String) (remote : Bool) (m : Message)
    (qos : Nat := 0) (hasPfi : Bool := false) : Bool :=
  let mapping := if remote then Mapping.mqttRemote else .mqttLocal
  (!remote || mqttRemoteEligible m) &&
    substitutionOk mapping name m &&
    (mqttAuthorities name remote m).all (fun a => !a.toList.any mqttForbidden) &&
    mqttWireOk name remote m qos hasPfi

/-- Zenoh emission domain: every emitted segment needing substitution receives a `zenohHostOk`
local host and every emitted authority segment avoids Zenoh key-expression operators
(`/*$?#{}`), aligned with `Broker.putKey`. -/
def zenohDomain (name : String) (m : Message) : Bool :=
  substitutionOk .zenoh name m &&
    (substitutedAddresses .zenoh m).all (fun u => zenohHostOk (emitted name u))

/-- CE Integer range, checked local-host substitution for segmented mappings, MQTT remote D2D
eligibility, MQTT authority characters, MQTT 5 fixed wire limits and Zenoh literal authority
constraints are intrinsic. `name` is the emission host substituted into eligible empty-authority
segments. -/
def image (p : Mapping) (m : Message) (name : String := "")
    (qos : Nat := 0) (hasPfi : Bool := false) : Bool :=
  match p with
  | .cloudEvents => m.ttl.getD 0 < 2^31 && m.permission.getD 0 < 2^31
  | .mqttRemote => mqttDomain name true m qos hasPfi
  | .mqttLocal => mqttDomain name false m qos hasPfi
  | .zenoh => zenohDomain name m
  | .iceoryx => substitutionOk .iceoryx name m

/-- Whether `m` exceeds the optional broker-negotiated MQTT 5 Maximum Packet Size (`maxPacketBytes`)
for `c`'s selected MQTT mapping, configured `mqttQos`, and `mqttHasPfi` at Classic step 4. -/
def exceedsMqttPacketLimit (c : Config) (m : Message) : Bool :=
  match c.mapping, c.maxPacketBytes with
  | .mqttLocal, some lim => mqttPacketSize c.emissionName false m c.mqttQos c.mqttHasPfi > lim
  | .mqttRemote, some lim => mqttPacketSize c.emissionName true m c.mqttQos c.mqttHasPfi > lim
  | _, _ => false

/-- Resolve an empty (local) authority to the checked host name `hostName` (the name substituted
for an empty authority) before any allowlist or denylist is consulted. A non-empty authority is
unchanged, and the optional omitted-sink matching name `localName` is never read. -/
def resolveAuthority (c : Config) (a : String) : String :=
  if a.isEmpty then c.hostName.getD "" else a

/-- A filter authority is barred when it, or the local authority it resolves to, is denied. The
wildcard `*` is barred whenever any authority is denied, since it would match that authority's
traffic (`req~utransport-registerlistener-prevent-unauthorized-access~2`). -/
def authorityDenied (c : Config) (a : String) : Bool :=
  c.denied.contains a || c.denied.contains (resolveAuthority c a) ||
    (a == "*" && !c.denied.isEmpty)

/-- A message from or to a denied (resolved) authority, which no listener may consume. -/
def messageDenied (c : Config) (m : Message) : Bool :=
  let barred := fun a => c.denied.contains a || c.denied.contains (resolveAuthority c a)
  barred m.source.authority || m.sink.any (fun u => barred u.authority)

/-- Apply send validation, optional earlier contractual refusal, intrinsic mapping domain,
authority check and negotiated limits (payload `maxBytes` and optional broker-negotiated MQTT
`maxPacketBytes`) in Classic refusal order (`dsn~utransport-send-refusal-order~1`,
`dsn~utransport-send-error-unrepresentable~1`). Emission uses the checked host resolver
`hostName`, never the optional omitted-sink matching name. The authority check judges the
resolved source authority (`resolveAuthority`), so an empty local authority is checked as the
local host it denotes. -/
def gate (c : Config) (m : Message) : Option Refusal :=
  if !m.valid then some .validation
  else if c.mapping == .mqttRemote && c.rejectMissingRemoteSink && m.sink.isNone then
    some .destination
  else if !image c.mapping m c.emissionName c.mqttQos c.mqttHasPfi then some .domain
  else if c.senders.any (fun names => !names.contains (resolveAuthority c m.source.authority)) then
    some .authority
  else if m.bytes.length > c.maxBytes || exceedsMqttPacketLimit c m then some .negotiated
  else none

/-- An invocation returns immediately. Communication completion requires a later event. -/
inductive Call where
  /-- Local rejection. -/
  | rejected (reason : Refusal)
  /-- Waiting for the protocol outcome. -/
  | pending (message : Message)
  deriving DecidableEq

/-- The message reaches the protocol queue only after successful admission. -/
def send (c : Config) (m : Message) : Call :=
  match gate c m with
  | some r => .rejected r
  | none => .pending m

/-- Protocol events distinguish a failure before exposure from uncertainty after it. -/
inductive Handover where
  /-- No available link. -/
  | disconnected
  /-- Exposure possible without acknowledgement. -/
  | lostAck
  /-- Protocol accepted the message. -/
  | transferred
  deriving DecidableEq

/-- A successful completion includes the exact transferred value. -/
def complete : Call → Handover → Except Refusal Message
  | .rejected r, _ => .error r
  | .pending _, .disconnected => .error .link
  | .pending _, .lostAck => .error .unacknowledged
  | .pending m, .transferred => .ok m

/-- LocalUriProvider keeps the entity's first four components fixed. -/
def resourceAt (entity : Uri) (id : UInt16 := 0) : Uri := { entity with resource := id.toNat }

/-- Source is required even for middleware subscriptions that can omit it. -/
structure Pattern where
  /-- Source filter including wildcard components. -/
  source : Uri
  /-- Omission enables local Publish matching. -/
  sink : Option Uri := none
  deriving DecidableEq

/-- Valid push resource combinations, including authority-targeted Publish filters
(`source.resource >= 0x8000` with an authority-only sink `//B/FFFF/FFFF/FF/FFFF` or
`//*/FFFF/FFFF/FF/FFFF`). -/
def Pattern.valid (p : Pattern) : Bool :=
  let s := p.source.resource
  p.source.valid && p.sink.all Uri.valid &&
    match p.sink.map Uri.resource with
    | none => 32768 ≤ s
    | some 0 => s != 0
    | some 65535 =>
      s == 65535 ||
        (32768 ≤ s && p.sink.any fun u => !u.authority.isEmpty && u == authorityOnly u.authority)
    | some k => s == 0 && k ≤ 32767

/-- Apply omitted-sink semantics consistently on both delivery methods. -/
def Pattern.accepts (p : Pattern) (name : Option String) (m : Message) : Bool :=
  p.source.accepts m.source && match p.sink, m.sink with
    | none, none => true
    | none, some u => m.kind == .publish && name == some u.authority &&
        u == authorityOnly u.authority
    | some s, some u => s.accepts u
    | _, _ => false

/-- Scan in arrival order. Preserve unmatched traffic and consume malformed PDUs. -/
def scan (p : Pattern) (name : Option String) (now : Nat) :
    List (Option Message) → Option Message × List (Option Message)
  | [] => (none, [])
  | none :: xs => scan p name now xs
  | some m :: xs =>
    if !m.valid || !m.fresh now then scan p name now xs
    else if p.accepts name m then (some m, xs)
    else
      let (found, rest) := scan p name now xs
      (found, some m :: rest)

/-- Registration equality includes listener identity as well as both filters. -/
structure Registration where
  /-- Both address filters. -/
  pattern : Pattern
  /-- Listener object identity. -/
  listener : Nat
  deriving DecidableEq

/-- A callback instance has its own identity for self-unregistration. -/
structure Invocation where
  /-- Originating registration. -/
  key : Registration
  /-- Registration generation of the tuple at commitment, distinct from the tuple key: a later
  registration of the same tuple has a new generation. -/
  generation : Nat
  /-- Message committed to this callback. -/
  message : Message
  /-- Unique invocation number. -/
  number : Nat
  deriving DecidableEq

/-- A waiting `unregisterListener` invocation bound to the exact registration generation it started
removing (`dsn~utransport-unregisterlistener-error-notfound~2`,
`dsn~utransport-unregisterlistener-completes-after-inflight~2`,
`dsn~utransport-unregisterlistener-no-self-wait~2`). -/
structure PendingUnregister where
  /-- Targeted registration tuple. -/
  key : Registration
  /-- Registration generation captured when unregistration began. -/
  generation : Nat
  /-- Validated inside identity at start. Outside and unmatched callers retain `none`. -/
  caller : Option Nat
  deriving DecidableEq

/-- Listener obligations and asynchronous work are distinct from the pull FIFO. -/
structure Service where
  /-- Immutable transport settings. -/
  config : Config
  /-- Active registrations. -/
  listeners : List Registration := []
  /-- Arrival-ordered packets, including undecodable entries. -/
  fifo : List (Option Message) := []
  /-- Committed callbacks awaiting dispatch. -/
  owed : List Invocation := []
  /-- Callbacks that have entered user code. -/
  running : List Invocation := []
  /-- Next unused invocation identity. -/
  next : Nat := 0
  /-- Current generation of each active registration. -/
  generations : List (Registration × Nat) := []
  /-- Next unused registration generation. -/
  nextGeneration : Nat := 0
  /-- Running invocations from within which `unregisterListener` for their own registration
  has been called (`dsn~utransport-unregisterlistener-no-self-wait~2`). -/
  unregistering : List Nat := []
  /-- Registration generations whose unregistration has started and not yet completed. Checked
  arrivals commit no new invocation to them (`startUnregisterDraining`). -/
  draining : List (Registration × Nat) := []
  /-- Exact waiting token retained by the compatibility `unregister` wrapper. -/
  pendingUnregister : List PendingUnregister := []
  deriving DecidableEq

/-- Current generation of a tuple; an inactive tuple has none. -/
def generation (s : Service) (k : Registration) : Option Nat := s.generations.lookup k

/-- Checked MQTT 5 Topic Filter authority segment: `*` maps to `+`, empty authority substitutes a
checked `mqttHostOk` local host, and concrete authorities with MQTT 5 topic-forbidden characters
are rejected without escaping or broadening (`dsn~up-transport-mqtt5-segment-authority-wildcard~1`,
`dsn~up-transport-mqtt5-segment-authority-value~2`). -/
def mqttFilterAuthority (name a : String) : Option String :=
  if a == "*" then some "+"
  else if a.isEmpty then if mqttHostOk name then some name else none
  else if host a && !a.toList.any mqttForbidden && mqttStringOk a then some a
  else none

/-- Checked 5-level MQTT 5 Topic Filter projection of one `Uri` filter, encoding wildcard fields as
`+` (`dsn~up-transport-mqtt5-segment-resource-wildcard~1`). -/
def mqttFilterUri (name : String) (u : Uri) : Option String := do
  guard u.valid
  let auth ← mqttFilterAuthority name u.authority
  let t := if u.service == 65535 then "+" else hex u.service
  let i := if u.instanceId == 65535 then "+" else hex u.instanceId
  let v := if u.major == 255 then "+" else hex u.major
  let r := if u.resource == 65535 then "+" else hex u.resource
  let out := auth ++ "/" ++ t ++ "/" ++ i ++ "/" ++ v ++ "/" ++ r
  guard (mqttStringOk out)
  return out

/-- Whether all four numeric path components of `u` are wildcards (able to match authority-only
Publish sinks). -/
def allPathWildcard (u : Uri) : Bool :=
  u.service == 65535 && u.instanceId == 65535 && u.major == 255 && u.resource == 65535

/-- Exact local filters. Publish uses only the source. A sink with wildcard path fields
can match Publish even when its literal authority is forbidden in a directed Topic Name.
In that case only the five-level filter exists. The sink still constrains local matching
(`dsn~up-transport-mqtt5-e2e-topic-filter-publish~2`,
`dsn~up-transport-mqtt5-e2e-topic-filter-directed~2`). -/
def mqttLocalFilters (name : String) (p : Pattern) : Option (List String) := do
  guard p.valid
  let src ← mqttFilterUri name p.source
  match p.sink with
  | none => return [src]
  | some u =>
    if allPathWildcard u && u.authority.toList.any mqttForbidden then return [src]
    let snk ← mqttFilterUri name u
    let dir := src ++ "/" ++ snk
    guard (mqttStringOk dir)
    if allPathWildcard u then return [src, dir] else return [dir]

/-- Exact checked off-vehicle D2D MQTT 5 Topic Filter `+/{local.authority}`
(`dsn~up-transport-mqtt5-d2d-topic-filter~1`). -/
def mqttRemoteFilter (name : String) : Option String :=
  if mqttHostOk name then
    let out := "+/" ++ name
    if mqttStringOk out then some out else none
  else none

/-- Check the same exact filters used by session synchronization before adding a listener. -/
def Config.supportsPattern (c : Config) (p : Pattern) : Bool :=
  match c.mapping with
  | .mqttLocal => (mqttLocalFilters c.emissionName p).isSome
  | .mqttRemote => (mqttRemoteFilter c.emissionName).isSome
  | _ => true

/-- A registration pattern whose source or sink filter authority is barred. -/
def patternDenied (c : Config) (p : Pattern) : Bool :=
  authorityDenied c p.source.authority || p.sink.any (fun u => authorityDenied c u.authority)

/-- Repeats are idempotent. Refuse a new unsupported MQTT projection atomically, after
the ordinary validity, capacity and access checks, before allocating a generation. -/
def register (s : Service) (k : Registration) : UCode × Service :=
  let c := s.config
  let used := s.listeners.filter (·.pattern == k.pattern)
  if !c.push then (.unimplemented, s)
  else if !k.pattern.valid then (.invalidArgument, s)
  else if s.listeners.contains k then (.ok, s)
  else if s.listeners.length ≥ c.limit || used.length ≥ c.perPattern then (.resourceExhausted, s)
  else if patternDenied c k.pattern then (.permissionDenied, s)
  else if !c.supportsPattern k.pattern then (.outOfRange, s)
  else (.ok, { s with listeners := k :: s.listeners
                      generations := (k, s.nextGeneration) :: s.generations
                      nextGeneration := s.nextGeneration + 1 })

/-- Both waiting APIs fence the exact current generation. An old token cannot
block a fresh replacement. -/
def retiring (s : Service) (k : Registration) : Bool :=
  s.draining.any (fun (d,g) => d == k && generation s k == some g) ||
    s.pendingUnregister.any (fun p => p.key == k && generation s k == some p.generation)

/-- An idempotent repeat is safe only outside the retirement interval. -/
def registerChecked (s : Service) (k : Registration) : UCode × Service :=
  if retiring s k then (.failedPrecondition, s) else register s k

/-- Commit one invocation per matching registration and append to a supported pull queue. -/
def arrive (s : Service) (pdu : Option Message) (now : Nat) : Service :=
  let c := s.config
  let denied := pdu.any (messageDenied c)
  let listeners := s.listeners.filter fun k => pdu.any fun m =>
    !denied && m.valid && m.fresh now && k.pattern.accepts c.localName m
  let calls := listeners.zipIdx s.next |>.filterMap fun (k,i) =>
    pdu.map (⟨k, ((generation s k).getD 0), ·, i⟩)
  { s with
    owed := s.owed ++ calls
    next := s.next + calls.length
    fifo := if c.pull && !denied then s.fifo ++ [pdu] else s.fifo }

/-- After validating and authorizing the pattern, purge denied FIFO entries before matching.
A pull that runs out of candidates reports NotFound. -/
def receive (s : Service) (p : Pattern) (now : Nat) : Except UCode Message × Service :=
  if !s.config.pull then (.error .unimplemented, s)
  else if !p.valid then (.error .invalidArgument, s)
  else if patternDenied s.config p then (.error .permissionDenied, s)
  else if !s.config.supportsPattern p then (.error .outOfRange, s)
  else
    let clean := s.fifo.filter fun pdu => !pdu.any (messageDenied s.config)
    let (m, rest) := scan p s.config.localName now clean
    (m.elim (.error .notFound) Except.ok, { s with fifo := rest })

/-- Recheck expiry at invocation time, even for previously committed work. Only work committed
under the tuple's current generation can start, and never for a message from or to a denied
authority (`messageDenied`), whichever registration committed it. -/
def dispatch (s : Service) (now : Nat) : Option Invocation × Service :=
  match s.owed with
  | [] => (none, s)
  | call :: xs =>
    if s.listeners.contains call.key && generation s call.key == some call.generation &&
        call.message.fresh now && !messageDenied s.config call.message then
      (some call, { s with owed := xs, running := call :: s.running })
    else (none, { s with owed := xs })

/-- Returning a callback releases only that invocation. -/
def returned (s : Service) (i : Nat) : Service :=
  { s with running := s.running.filter (·.number != i)
           unregistering := s.unregistering.filter (· != i) }

/-- Outcome of starting or resuming a generation-bound `unregisterListener` call. -/
inductive UnregisterResult where
  /-- Unregistration completed with a status code. -/
  | done (code : UCode)
  /-- Unregistration must wait on in-flight callbacks of `pending.generation`. -/
  | waiting (pending : PendingUnregister)
  deriving DecidableEq

/-- Classify the caller once, against the running callbacks of the target tuple and generation. -/
def captureUnregister (s : Service) (k : Registration) (g : Nat) (caller : Option Nat) :
    PendingUnregister :=
  let inside := s.running.any fun i =>
    i.key == k && i.generation == g && some i.number == caller
  ⟨k, g, if inside then caller else none⟩

/-- Only an inside origin may skip self and marked peers. Marks are live, origin is fixed. -/
def PendingUnregister.blocked (p : PendingUnregister) (s : Service) : Bool :=
  s.running.any fun i =>
    i.key == p.key && i.generation == p.generation &&
      (p.caller.isNone || (some i.number != p.caller && !s.unregistering.contains i.number))

/-- Resume with the exact token returned by `startUnregister`. A caller's return clears its
live mark without changing its origin. Cancel queued work only for the active target generation.
After its barrier clears, remove that generation or return `NotFound` with no state change. -/
def resumeUnregister (s : Service) (p : PendingUnregister) : UnregisterResult × Service :=
  let ending := fun (i : Invocation) => i.key == p.key && i.generation == p.generation
  let active := s.listeners.contains p.key && generation s p.key == some p.generation
  let marks := if active then
    ((s.running.filter fun i =>
      ending i && some i.number == p.caller && !s.unregistering.contains i.number).map
      (·.number)).eraseDups
    else []
  let cancelled := if active then
    { s with owed := s.owed.filter (fun i => !ending i)
             unregistering := marks ++ s.unregistering }
    else s
  if p.blocked s then
    (.waiting p, cancelled)
  else if active then
    (.done .ok, { cancelled with listeners := cancelled.listeners.erase p.key
                                 generations := cancelled.generations.filter (·.1 != p.key) })
  else (.done .notFound, s)

/-- Start a generation-bound unregistration for the tuple's current generation. Returns `.waiting p`
with the captured generation token when completion must wait on in-flight callbacks, and `.done c`
when unregistration resolves immediately. -/
def startUnregister (s : Service) (k : Registration) (caller : Option Nat) :
    UnregisterResult × Service :=
  if !s.config.push then (.done .unimplemented, s)
  else if !k.pattern.valid then (.done .invalidArgument, s)
  else if !s.listeners.contains k then (.done .notFound, s)
  else match generation s k with
  | some g => resumeUnregister s (captureUnregister s k g caller)
  | none => (.done .ok, { s with listeners := s.listeners.erase k
                                 generations := s.generations.filter (·.1 != k) })

/-- Unregistration of the current generation via `startUnregister`. Queued work committed to the
ending generation is cancelled at the first call. Outside callers wait for every running call of
that generation, including marked ones
(`dsn~utransport-unregisterlistener-completes-after-inflight~2`). Inside callers exclude self and
already-marked peers (`dsn~utransport-unregisterlistener-no-self-wait~2`). This compatibility
wrapper retains every waiting token in the successor. Use `resumePending` with that token
to finish the original generation even after a replacement. `NotFound` applies to
valid filter pairs only (`dsn~utransport-unregisterlistener-error-notfound~2`). -/
def unregister (s : Service) (k : Registration) (caller : Option Nat) : Option UCode × Service :=
  match startUnregister s k caller with
  | (.done code, s') => (some code, s')
  | (.waiting p, t) => (none, { t with pendingUnregister := p :: t.pendingUnregister })

/-- Resume one saved call. An unknown token leaves all registrations and other waits intact. -/
def resumePending (s : Service) (p : PendingUnregister) : Option UCode × Service :=
  if !s.pendingUnregister.contains p then (some .notFound, s)
  else match resumeUnregister s p with
    | (.waiting _, t) => (none, t)
    | (.done code, t) => (some code, { t with pendingUnregister := t.pendingUnregister.erase p })

/-- Whether the registration's current generation is draining. -/
def Service.drainingKey (s : Service) (k : Registration) : Bool :=
  s.draining.any fun (d, g) => d == k && generation s k == some g

/-- Exclude draining registrations. The underlying arrival rejects denied traffic for
both callback commitments and FIFO retention. -/
def arriveChecked (s : Service) (pdu : Option Message) (now : Nat) : Service :=
  let shown := s.listeners.filter fun k => !s.drainingKey k
  { arrive { s with listeners := shown } pdu now with listeners := s.listeners }

/-- Start unregistration as `startUnregister` does and, while it waits, record the ending
generation as draining, so checked arrivals stop committing to it. Completion clears the mark.
Under continuous traffic the barrier then only waits for invocations started before the start,
never for fresh ones (`dsn~utransport-unregisterlistener-completes-after-inflight~2`,
`dsn~utransport-unregisterlistener-stop-invoking-listeners~2`). -/
def startUnregisterDraining (s : Service) (k : Registration) (caller : Option Nat) :
    UnregisterResult × Service :=
  match startUnregister s k caller with
  | (.waiting p, t) =>
    (.waiting p, { t with draining := (p.key, p.generation) :: t.draining.filter (·.1 != p.key) })
  | (.done code, t) => (.done code, { t with draining := t.draining.filter (·.1 != k) })

/-- Resume as `resumeUnregister` does, clearing the token's own draining mark
`(p.key, p.generation)` once the call completes. A stale token completing with `NotFound` keeps
a replacement generation's live mark, so arrivals still commit nothing to a generation that is
draining. -/
def resumeUnregisterDraining (s : Service) (p : PendingUnregister) :
    UnregisterResult × Service :=
  match resumeUnregister s p with
  | (.waiting q, t) => (.waiting q, t)
  | (.done code, t) =>
    (.done code, { t with draining := t.draining.filter (· != (p.key, p.generation)) })

end UPProtocol.Transport.Classic
