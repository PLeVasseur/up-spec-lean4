import UPProtocol.Spec.Transport.Message

/-!
# Classic admission, FIFO reception and listener lifetimes

## Main definitions

`gate`, `send`, `complete`, `Pattern.valid`, `register`, `scan`, `dispatch`, `unregister`,
`hostNameOk`, `configure`, `substitutedAddresses`, `substitutionOk`, `mqttStringOk`, `mqttTarget`,
`mqttRemainingLength`, `mqttWireOk`, `mqttDomain`, `segments`, `topic`, `properties`.

## Main theorems

See `UPProtocol.Thm.Transport.Classic` for proofs of the following results.
`validation_first`, `handover_exact`, `first_match`, `unregister_cancels`, `no_start_after`,
`outside_waits_for_marked`, `mutual_self_unregister_completes`, `configured_host_nonempty`,
`checked_segments_nonempty`, `mqtt_wire_limits_out_of_range`.

## up-spec References

* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
  * `dsn~utransport-send-error-unrepresentable~1`
  * `dsn~utransport-send-handed-over~1`
  * `dsn~utransport-receive-least-recent~1`
  * `dsn~utransport-registerlistener-idempotent~2`
  * `dsn~utransport-unregisterlistener-error-notfound~2`
  * `dsn~utransport-unregisterlistener-error-invalid-parameter~2`
  * `dsn~utransport-unregisterlistener-no-self-wait~2`
  * `dsn~utransport-unregisterlistener-stop-invoking-listeners~2`
  * `dsn~utransport-unregisterlistener-completes-after-inflight~2`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-segment-authority-value~2`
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
  /-- Negotiated payload ceiling. -/
  maxBytes : Nat := 65536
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

/-- A usable emission host name: non-empty, not the wildcard, free of MQTT topic-forbidden
characters and a representable MQTT 5 string. -/
def hostNameOk (s : String) : Bool :=
  !s.isEmpty && s != "*" && !s.toList.any mqttForbidden && mqttStringOk s

/-- Mappings that encode address segments and therefore need the local host name for an empty
`authority_name`. -/
def Mapping.segmented : Mapping → Bool
  | .cloudEvents => false
  | _ => true

/-- Emission host name used for empty-authority substitution. -/
def Config.emissionName (c : Config) : String := c.hostName.getD ""

/-- Setup rejects a transport with neither delivery method, and a segmented mapping without a
checked emission host resolver, so emission never produces an empty authority segment. Optional
omitted-sink matching (`localName`) stays optional. -/
def configure (c : Config) : Option Config :=
  Option.guard (fun s => (s.push || s.pull) &&
    (!s.mapping.segmented || s.hostName.any hostNameOk)) c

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
receives a checked `hostNameOk` substitute. -/
def substitutionOk (p : Mapping) (name : String) (m : Message) : Bool :=
  (substitutedAddresses p m).all fun u => !u.authority.isEmpty || hostNameOk name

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
(16 bytes) and Content Type. -/
def mqttPropertyBytes (m : Message) : Nat :=
  (properties m).foldl (fun acc p => acc + 1 + mqttStringSize p.1 + mqttStringSize p.2) 0 +
    (if (mqttExpiry m).isSome then 5 else 0) + (if m.requestId.isSome then 19 else 0) +
    (m.encoding.map fun e => 1 + mqttStringSize (toString e)).getD 0

/-- Remaining Length of the encoded QoS 0 PUBLISH packet: Topic Name, property length, properties
and payload (MQTT 5 §3.3). -/
def mqttRemainingLength (name : String) (remote : Bool) (m : Message) : Nat :=
  let props := mqttPropertyBytes m
  mqttStringSize (mqttTarget name remote m) + varIntSize props + props + m.bytes.length

/-- Whole-PUBLISH fixed wire limits (`dsn~up-transport-mqtt5-attributes-mapping~6`): the Topic
Name and every mapped UTF-8 string property (including Content Type) is an MQTT 5 UTF-8 Encoded
String, the Message Expiry Interval fits four bytes, and the Remaining Length stays within the
Variable Byte Integer maximum `268,435,455`. Broker-negotiated limits stay out of this test. -/
def mqttWireOk (name : String) (remote : Bool) (m : Message) : Bool :=
  mqttStringOk (mqttTarget name remote m) &&
    (properties m).all (fun p => mqttStringOk p.1 && mqttStringOk p.2) &&
    m.encoding.all (fun e => mqttStringOk (toString e)) &&
    (mqttExpiry m).all (· < 2^32) &&
    mqttRemainingLength name remote m ≤ 268435455

/-- One domain test shared by the gate, `image`, and `mqtt`.
Off-vehicle D2D requires original sink eligibility before any substitution, every emitted segment
needing substitution requires a `hostNameOk` local host, every emitted authority segment must avoid
MQTT 5 topic-forbidden characters (`+`, `#`, `/`, NUL), and the whole PUBLISH must respect MQTT 5's
fixed wire limits (`dsn~up-transport-mqtt5-attributes-mapping~6`). -/
def mqttDomain (name : String) (remote : Bool) (m : Message) : Bool :=
  let mapping := if remote then Mapping.mqttRemote else .mqttLocal
  (!remote || mqttRemoteEligible m) &&
    substitutionOk mapping name m &&
    (mqttAuthorities name remote m).all (fun a => !a.toList.any mqttForbidden) &&
    mqttWireOk name remote m

/-- CE Integer range, checked local-host substitution for segmented mappings, MQTT remote D2D
eligibility, MQTT authority characters and MQTT 5 fixed wire limits are intrinsic. `name` is the
emission host substituted into eligible empty-authority segments. -/
def image (p : Mapping) (m : Message) (name : String := "") : Bool :=
  match p with
  | .cloudEvents => m.ttl.getD 0 < 2^31 && m.permission.getD 0 < 2^31
  | .mqttRemote => mqttDomain name true m
  | .mqttLocal => mqttDomain name false m
  | .zenoh => substitutionOk .zenoh name m
  | .iceoryx => substitutionOk .iceoryx name m

/-- Apply send validation, optional earlier contractual refusal, intrinsic mapping domain,
authority check and negotiated limits in Classic refusal order
(`dsn~utransport-send-refusal-order~1`, `dsn~utransport-send-error-unrepresentable~1`).
Emission uses the checked host resolver `hostName`, never the optional omitted-sink matching
name. -/
def gate (c : Config) (m : Message) : Option Refusal :=
  if !m.valid then some .validation
  else if c.mapping == .mqttRemote && c.rejectMissingRemoteSink && m.sink.isNone then
    some .destination
  else if !image c.mapping m c.emissionName then some .domain
  else if c.senders.any (fun names => !names.contains m.source.authority) then some .authority
  else if m.bytes.length > c.maxBytes then some .negotiated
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

/-- All seven valid push resource combinations. -/
def Pattern.valid (p : Pattern) : Bool :=
  let s := p.source.resource
  p.source.valid && p.sink.all Uri.valid &&
    match p.sink.map Uri.resource with
    | none => 32768 ≤ s
    | some 0 => s != 0
    | some 65535 => s == 65535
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
  deriving DecidableEq

/-- Current generation of a tuple; an inactive tuple has none. -/
def generation (s : Service) (k : Registration) : Option Nat := s.generations.lookup k

/-- Registration repeats do not acquire another place or create duplicate obligations. -/
def register (s : Service) (k : Registration) : UCode × Service :=
  let c := s.config
  let used := s.listeners.filter (·.pattern == k.pattern)
  if !c.push then (.unimplemented, s)
  else if !k.pattern.valid then (.invalidArgument, s)
  else if s.listeners.contains k then (.ok, s)
  else if s.listeners.length ≥ c.limit || used.length ≥ c.perPattern then (.resourceExhausted, s)
  else if c.denied.contains k.pattern.source.authority ||
      k.pattern.sink.any (fun u => c.denied.contains u.authority) then (.permissionDenied, s)
  else (.ok, { s with listeners := k :: s.listeners
                      generations := (k, s.nextGeneration) :: s.generations
                      nextGeneration := s.nextGeneration + 1 })

/-- Commit one invocation per matching registration and append to a supported pull queue. -/
def arrive (s : Service) (pdu : Option Message) (now : Nat) : Service :=
  let c := s.config
  let listeners := s.listeners.filter fun k => pdu.any fun m =>
    m.valid && m.fresh now && k.pattern.accepts c.localName m
  let calls := listeners.zipIdx s.next |>.filterMap fun (k,i) =>
    pdu.map (⟨k, ((generation s k).getD 0), ·, i⟩)
  { s with
    owed := s.owed ++ calls
    next := s.next + calls.length
    fifo := if c.pull then s.fifo ++ [pdu] else s.fifo }

/-- A pull that runs out of candidates reports NotFound. -/
def receive (s : Service) (p : Pattern) (now : Nat) : Except UCode Message × Service :=
  if !s.config.pull then (.error .unimplemented, s)
  else
    let (m, rest) := scan p s.config.localName now s.fifo
    (m.elim (.error .notFound) Except.ok, { s with fifo := rest })

/-- Recheck expiry at invocation time, even for previously committed work. Only work committed
under the tuple's current generation can start. -/
def dispatch (s : Service) (now : Nat) : Option Invocation × Service :=
  match s.owed with
  | [] => (none, s)
  | call :: xs =>
    if s.listeners.contains call.key && generation s call.key == some call.generation &&
        call.message.fresh now then
      (some call, { s with owed := xs, running := call :: s.running })
    else (none, { s with owed := xs })

/-- Returning a callback releases only that invocation. -/
def returned (s : Service) (i : Nat) : Service :=
  { s with running := s.running.filter (·.number != i)
           unregistering := s.unregistering.filter (· != i) }

/-- Unregistration of the current generation (R3-D1204/R3-D1207). Queued work committed
to the ending generation is cancelled at the first call, never delivered to it or to a later
registration of the tuple. For an outside caller (one not matching a live running invocation of
the ending generation), completion waits for every running call of that generation, including any
that already called `unregisterListener`
(`dsn~utransport-unregisterlistener-completes-after-inflight~2`). Only an inside caller excludes
its own invocation and already-marked peers of that generation
(`dsn~utransport-unregisterlistener-no-self-wait~2`). Earlier generations never block completion.
None means completion must wait. The NotFound sentence applies to valid filter pairs only
(`dsn~utransport-unregisterlistener-error-notfound~2`). -/
def unregister (s : Service) (k : Registration) (caller : Option Nat)
    : Option UCode × Service :=
  if !s.config.push then (some .unimplemented, s)
  else if !k.pattern.valid then (some .invalidArgument, s)
  else if !s.listeners.contains k then (some .notFound, s)
  else
    let g := generation s k
    let ending := fun (i : Invocation) => i.key == k && some i.generation == g
    let inside := s.running.any fun i => ending i && some i.number == caller
    let marks := ((s.running.filter fun i =>
      ending i && some i.number == caller && !s.unregistering.contains i.number).map
      (·.number)).eraseDups
    let cancelled := { s with owed := s.owed.filter (fun i => !ending i)
                              unregistering := marks ++ s.unregistering }
    if s.running.any (fun i => ending i &&
        (!inside || (some i.number != caller && !s.unregistering.contains i.number))) then
      (none, cancelled)
    else (some .ok, { cancelled with listeners := s.listeners.erase k
                                     generations := s.generations.filter (·.1 != k) })

end UPProtocol.Transport.Classic
