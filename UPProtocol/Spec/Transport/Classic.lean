import UPProtocol.Spec.Transport.Message

/-!
# Classic admission, FIFO reception and listener lifetimes

## Main definitions

`gate`, `send`, `complete`, `Pattern.valid`, `register`, `scan`, `dispatch`, `unregister`.

## Main theorems

See `UPProtocol.Thm.Transport.Classic` for proofs of the following results.
`validation_first`, `handover_exact`, `first_match`, `unregister_cancels`, `no_start_after`.

## up-spec References

* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-segment-authority-value~2`
  * `dsn~utransport-unregisterlistener-error-notfound~2`
  * `dsn~utransport-unregisterlistener-error-invalid-parameter~2`
  * `dsn~utransport-send-handed-over~1`
  * `dsn~utransport-receive-least-recent~1`
  * `dsn~utransport-registerlistener-idempotent~2`
  * `dsn~utransport-unregisterlistener-no-self-wait~1`
  * `dsn~utransport-unregisterlistener-stop-invoking-listeners~2`
  * `dsn~utransport-unregisterlistener-completes-after-inflight~1`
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
  /-- Local authority for omitted-sink matching. -/
  localName : Option String := none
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

/-- Setup rejects a transport with neither delivery method. -/
def configure (c : Config) : Option Config := Option.guard (fun s => s.push || s.pull) c

/-- Look up claimed uPL by authenticated principal, independently of message attributes. -/
def claimedLevel (c : Config) (principal : Nat) : Option Nat := c.claims.lookup principal

/-- MQTT 5 topic-forbidden characters (`dsn~up-transport-mqtt5-segment-authority-value~2`). -/
def mqttForbidden (c : Char) : Bool := c == '+' || c == '#' || c == '/' || c == '\x00'

/-- Authority segment value emitted for one address, substituting the local name if empty. -/
def emitted (name : String) (u : Uri) : String := if u.authority.isEmpty then name else u.authority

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

/-- One domain test shared by the gate, `image`, and `mqtt`.
Off-vehicle D2D requires original sink eligibility before any substitution, and every
emitted authority segment must avoid MQTT 5 topic-forbidden characters (`+`, `#`, `/`, NUL). -/
def mqttDomain (name : String) (remote : Bool) (m : Message) : Bool :=
  (!remote || mqttRemoteEligible m) &&
    (mqttAuthorities name remote m).all fun a => !a.toList.any mqttForbidden

/-- CE Integer range, MQTT remote D2D eligibility and MQTT authority characters are intrinsic.
`name` is the local authority substituted into eligible MQTT segments. -/
def image (p : Mapping) (m : Message) (name : String := "") : Bool :=
  match p with
  | .cloudEvents => m.ttl.getD 0 < 2^31 && m.permission.getD 0 < 2^31
  | .mqttRemote => mqttDomain name true m
  | .mqttLocal => mqttDomain name false m
  | _ => true

/-- Apply send validation, optional earlier contractual refusal, intrinsic mapping domain,
authority check and negotiated limits in Classic refusal order. -/
def gate (c : Config) (m : Message) : Option Refusal :=
  if !m.valid then some .validation
  else if c.mapping == .mqttRemote && c.rejectMissingRemoteSink && m.sink.isNone then
    some .destination
  else if !image c.mapping m (c.localName.getD "") then some .domain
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
  { s with running := s.running.filter (·.number != i) }

/-- Unregistration of the current generation (R3-D1204/R3-D1207). Queued work committed
to the ending generation is cancelled, never delivered to it or to a later registration of the
tuple. Completion waits only for other running calls of that generation, never for the calling
invocation or for calls of an earlier generation. None means completion must wait. The NotFound
sentence applies to valid filter pairs only (`dsn~utransport-unregisterlistener-error-notfound~2`).
-/
def unregister (s : Service) (k : Registration) (caller : Option Nat)
    : Option UCode × Service :=
  if !s.config.push then (some .unimplemented, s)
  else if !k.pattern.valid then (some .invalidArgument, s)
  else if !s.listeners.contains k then (some .notFound, s)
  else
    let g := generation s k
    let ending := fun (i : Invocation) => i.key == k && some i.generation == g
    let cancelled := { s with owed := s.owed.filter (fun i => !ending i) }
    if s.running.any (fun i => ending i && some i.number != caller) then (none, cancelled)
    else (some .ok, { cancelled with listeners := s.listeners.erase k
                                     generations := s.generations.filter (·.1 != k) })

end UPProtocol.Transport.Classic
