import UPProtocol.Spec.Transport.Correlation

/-!
# SOME/IP delivery, generated replies and refusal accounting

## Main definitions

`judge`, `reverseClaim`, `sendRequest`, `deliver`, `unregisterPush`, `dispatchPush`,
`returnedPush`, `sendEvent`, `ingest`, `tick`.

## Main theorems

See `UPProtocol.Thm.Transport.SomeIp` for proofs of the following results.
`generated_echo`, `reverse_count`, `retry_claims`.

## up-spec References

* `up-l1/bindings/someip/inbound-admission.adoc`
  * `dsn~up-transport-someip-request-list~2`
* `up-l1/bindings/someip/caller-results-and-notifications.adoc`
  * `dsn~up-transport-someip-results-return-first~1`
  * `dsn~up-transport-someip-results~3`
  * `dsn~up-transport-someip-result-row7-unavailable~3`
* `up-l1/bindings/someip/service-translation-delivery.adoc`
  * `req~up-transport-someip-push-commit-all-or-none~1`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-event-session~1`
-/

namespace UPProtocol.Transport.SomeIp

/-- Atomic all-listener commit, bounded pull retention or an externally settled leg. -/
def deliver (s : Service) (m : Message) (now : Nat) : Transfer × Service :=
  let a := s.classic
  if !m.valid || !m.fresh now then (.refused,s)
  else match s.mechanism with
    | .leg result => (result,s)
    | .pull =>
      if !a.config.pull || a.fifo.length ≥ s.bound then (.refused,s)
      else (.accepted,{ s with classic := { a with fifo := a.fifo ++ [some m] } })
    | .push =>
      let b := Classic.arrive a (some m) now
      if !a.config.push || b.owed.length == a.owed.length || b.owed.length > s.bound then
        (.refused,s)
      else (.accepted,{ s with classic := { b with fifo := a.fifo } })

/-- Dispatch one owed push callback (starting it if fresh, or discharging it if expired). -/
def dispatchPush (s : Service) (now : Nat) : Option Classic.Invocation × Service :=
  let (inv, c) := Classic.dispatch s.classic now
  (inv, { s with classic := c })

/-- Record return of a running push callback invocation. -/
def returnedPush (s : Service) (i : Nat) : Service :=
  { s with classic := Classic.returned s.classic i }

/-- Translator push unregistration barrier (`req~up-transport-someip-delivery-acceptance~2`,
). Unlike ordinary `Classic.unregister`, committed `owed` invocations are never
cancelled: completion waits until every owed invocation of the ending generation has started
or been discharged by expiry at dispatch, and every other running invocation of that
generation has returned (exempting only `caller`). Returns `none` while waiting. -/
def unregisterPush (s : Service) (k : Classic.Registration) (caller : Option Nat) :
    Option UCode × Service :=
  let a := s.classic
  if !a.config.push then (some .unimplemented, s)
  else if !k.pattern.valid then (some .invalidArgument, s)
  else if !a.listeners.contains k then (some .notFound, s)
  else
    let g := Classic.generation a k
    let ending := fun (i : Classic.Invocation) => i.key == k && some i.generation == g
    if a.owed.any ending || a.running.any (fun i => ending i && some i.number != caller) then
      (none, s)
    else
      let cleaned := { a with
        listeners := a.listeners.erase k
        generations := a.generations.filter (·.1 != k) }
      (some .ok, { s with classic := cleaned })

/-- Offer a claimed answer again only while its original deadline still permits delivery. -/
def offer (c : Contract) (s : Service) (n now : Nat) : Service :=
  match byTenure s.cache n with
  | some e => match e.phase with
    | .forwardOffer answer =>
      if now > e.deadline then { s with cache := expire c s.cache n now }
      else
        let (result,t) := deliver s answer now
        -- A forward offer never produces a generated wire reply; the last argument is inert.
        { t with cache := (endOffer c t.cache n now result .accepted).2 }
    | _ => s
  | none => s

/-- Input barrier: IN5 may count a refusal, generate a reply, or privately reserve a request. -/
inductive Decision where
  /-- Refuse without a wire response. -/
  | silent (cause : Count)
  /-- Generate a single protocol reply. -/
  | reply (code : UInt8)
  /-- Reserve the unique inbound key. -/
  | reserve (client : Client) (body : Option Bytes) (key : Received)
  deriving DecidableEq

/-- Request-only first-match classification for a single deployed service and method. -/
def judge (c : Contract) (s : Cache) (ctx : Context) (w : Wire) : Decision :=
  let k : Received := ⟨ctx.remote,ctx.server,w.client,w.session⟩
  let client := c.clients.find? fun x => x.id == w.client && x.remote == ctx.remote
  if w.kind != 0 then .silent .unknownType
  else if w.code != 0 then .silent .returnCode
  else if w.session == 0 then .silent .session
  else if !wireDomain .method w.resource.toNat then .silent .range
  else match image c with
    | none => .silent .service
    | some ids =>
      if c.server != ctx.server || ids.service != w.service then .silent .service
      else if ids.major != w.major then .reply 8
      else if c.kind != .request || ids.resource != w.resource then .reply 3
      else match client, c.input.decode w.body with
        | none, _ => .silent .identity
        | _, none => .silent .body
        | some x, some body =>
          if s.pending.any (·.key == .incoming k) || (find s (.incoming k)).isSome then
            .silent .repeated
          else if full s then .silent .capacity
          else .reserve x body k

/-- Reconstruction occurs only after the repeat and capacity gates. -/
def reserve (c : Contract) (s : Cache) (r : Runtime) (w : Wire)
    (result : Transfer) : Cache :=
  match judge c s r.ctx w with
  | .silent why => count s why
  | .reply code => offerGenerated s (generated w code) result
  | .reserve client body k =>
    match makeId r.now (2 * s.next) with
    | none => count s .capacity
    | some id =>
      let m : Message := { id, source := client.uri, sink := some c.address, kind := .request
                           priority := c.priority, ttl := some c.ttl
                           encoding := c.input.encoding, payload := body }
      let d : Draft := ⟨.incoming k,s.next,m,w,r.ctx.association,c⟩
      { s with pending := d :: s.pending, next := s.next + 1 }

/-- The caller may answer reentrantly between activation and settlement. -/
def receiveRequest (c : Contract) (s : Service) (r : Runtime) (w : Wire)
    (generatedResult : Transfer) : Service :=
  let n := s.cache.next
  let a := activate (reserve c s.cache r w generatedResult) n
  match byTenure a n with
  | none => { s with cache := a }
  | some e =>
    let (result,t) := deliver { s with cache := a } e.draft.request r.now
    { t with cache := (settle c t.cache n r.now result generatedResult).2 }

/-- Reverse lookup excludes prepared, released, expired and already claimed occurrences. -/
def selected (s : Cache) (m : Message) (now : Nat) : Option Entry :=
  let found := (live s.journal).find? fun (k,e) => match k with
    | .outgoing .. => false
    | .incoming _ => m.requestId == some e.draft.request.id && matchable e now
  found.map Prod.snd

/-- Caller rows 1–7 for a response. Uses the contract captured on the reverse entry so an
alternate contract cannot override slots or status mappings. Row 7 applies to a
response only when the selected entry's stored client connection is known closed, disconnected
or unreachable before the transfer; otherwise the response proceeds to transfer
(`dsn~up-transport-someip-result-row7-unavailable~3`, `dsn~up-transport-someip-results~3`). -/
def reversePreflight (c : Contract) (s : Cache) (r : Runtime) (m : Message) :
    Except UCode (Entry × Wire) := do
  if !m.valid || m.kind != .response then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some e := selected s m r.now | throw .notFound
  if e.draft.request.sink != some m.source || m.sink != some e.draft.request.source then
    throw .notFound
  let orig := e.draft.contract
  if orig != c || orig.address != m.source || orig.server != r.ctx.server then throw .outOfRange
  let some w := reverseWire orig e.draft.wire m | throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  if e.draft.connection.any r.closedClients.contains then throw .unavailable
  return (e,w)

/-- Single RV6/RV11 count on refusal. A successful claim retains the original endpoint key. -/
def reverseClaim (c : Contract) (s : Cache) (r : Runtime) (m : Message) :
    Except UCode Wire × Cache :=
  match reversePreflight c s r m with
  | .error code => (.error code,count s .responseRefused)
  | .ok (e,w) => (.ok w,store s { e with phase := .reverseOffer w })

/-- Delivery context returned alongside the unchanged SOME/IP wire. A Notification is
transferred only within its destination's declared single-recipient binding; a Publish needs no
particular peer and may reach every current subscriber. -/
inductive DeliveryContext where
  /-- Exactly the destination uEntity and no other. -/
  | single (destination : Uri)
  /-- Every current subscriber of a Publish. -/
  | fanout
  deriving DecidableEq

/-- Recipients reached by a context, given the current subscriber set. -/
def DeliveryContext.recipients (subscribers : List Uri) : DeliveryContext → List Uri
  | .single d => [d]
  | .fanout => subscribers

/-- Event image with an explicit subscriber set for Notification row 7
(`dsn~up-transport-someip-result-row7-unavailable~3`). Row 7 refuses a Notification only when the
available subscription state establishes that its bound subscriber is absent; when that state is
`delayed`, the Notification proceeds within its single-recipient binding. -/
def sendEventCore (c : Contract) (s : Cache) (r : Runtime) (m : Message) (subscribers : List Uri)
    (delayed : Bool := false) : Except UCode (Wire × Cache) := do
  if !m.valid then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some ids := image c | throw .outOfRange
  if (checkContract c).isSome || ![.publish,.notification].contains c.kind ||
      m.kind != c.kind || m.source != c.address || c.server != r.ctx.server ||
      !c.input.accepts m || m.sink.any (fun u => !c.recipients.contains u) ||
      (!c.segment && m.bytes.length > c.maxBody) || m.bytes.length + 8 ≥ 2^32 then
    throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  if m.kind == .notification && !delayed && (!r.offered || !m.sink.any subscribers.contains) then
    throw .unavailable
  let active := c.eventSessions || m.bytes.length > c.maxBody
  let session := if active then successor s.eventSession else 0
  let w : Wire := { service := ids.service, resource := ids.resource, client := 0, session
                    kind := 2, major := ids.major, body := m.bytes
                    length := UInt32.ofNat (8 + m.bytes.length) }
  return (w, if active then { s with eventSession := session } else s)

/-- The context a message is delivered in: its destination alone for a Notification. -/
def contextFor (m : Message) : Option DeliveryContext :=
  if m.kind = .notification then m.sink.map .single else some .fanout

/-- Send with the explicit delivery context returned next to the unchanged wire. -/
def sendEventCtx (c : Contract) (s : Cache) (r : Runtime) (m : Message) (subscribers : List Uri)
    (delayed : Bool := false) : Except UCode (Wire × DeliveryContext × Cache) := do
  let (w, t) ← sendEventCore c s r m subscribers delayed
  let some ctx := contextFor m | throw .invalidArgument
  return (w, ctx, t)

/-- The wire and cache result with fully known subscription state. -/
def sendEvent (c : Contract) (s : Cache) (r : Runtime) (m : Message) (subscribers : List Uri) :
    Except UCode (Wire × Cache) :=
  sendEventCore c s r m subscribers

/-- Recipient context selects only a Notification. Inbound Publish is always sinkless. -/
def eventMessage (c : Contract) (r : Runtime) (n : Nat) (w : Wire)
    (recipient : Option Uri) : Option Message := do
  let ids ← image c
  guard (c.kind == .publish || c.kind == .notification)
  guard (w.code == 0 && w.service == ids.service && w.resource == ids.resource)
  guard (w.major == ids.major && c.server == r.ctx.server)
  guard (c.kind != .notification || recipient.any c.recipients.contains)
  let sink := if c.kind == .notification then recipient else none
  let payload ← c.input.decode w.body
  let id ← makeId r.now (2 * n)
  let m : Message := { id, source := c.address, sink, kind := c.kind
                       priority := c.priority, ttl := some c.ttl, encoding := c.input.encoding
                       payload }
  Option.guard Message.valid m

/-- No subscriber alone does not count as an event failure on a push leg. -/
def receiveEvent (c : Contract) (s : Service) (r : Runtime) (w : Wire)
    (recipient : Option Uri) : Service :=
  match eventMessage c r s.cache.next w recipient with
  | none => { s with cache := count s.cache .eventRefused }
  | some m =>
    let a := { s with cache := { s.cache with next := s.cache.next + 1 } }
    let (result,b) := deliver a m r.now
    let noListener := !s.classic.listeners.any fun k =>
      k.pattern.accepts s.classic.config.localName m
    if result == .accepted || (s.mechanism == .push && noListener) then b
    else { b with cache := count b.cache .eventNotDelivered }

/-- Application pipeline for a checked contract. The stack owns SD and reassembly evidence. -/
def ingest (c : Contract) (s : Service) (r : Runtime) (bs : Bytes)
    (more := false) (assembly := Reassembly.pending) (recipient : Option Uri := none)
    (generatedResult := Transfer.accepted) (sd : Option SdStack := none) : Service :=
  let refused := fun cause => { s with cache := count s.cache cause }
  if (setupError c s).isSome then s else
    match inbound c r.ctx bs more assembly with
    | .control =>
      if sd.bind (sdResult · bs) == some true then refused .declined else s
    | .withheld => s
    | .discarded => refused .framing
    | .badProtocol => refused .badProtocol
    | .unknownType => refused .unknownType
    | .unsupportedSegment | .reassemblyFailed => refused .unsupportedSegment
    | .noReturn => refused .noReturn
    | .dispatch w =>
      if w.kind == 0 then receiveRequest c s r w generatedResult
      else if w.kind == 2 then receiveEvent c s r w recipient
      else { s with cache := forward c s.cache r w }

/-- Claim a pending timeout once and record the actual offer result on that tenure. -/
def offerTimeout (s : Service) (n now : Nat) : Service :=
  let b := s.cache
  match b.due.lookup n with
  | none => s
  | some m =>
    let (result,a) := deliver s m now
    let done := { b with due := b.due.filter (·.1 != n), timeouts := m :: b.timeouts,
                          outcomes := (n,result) :: b.outcomes }
    { a with cache := if result == .accepted then done else count done .timeoutFailed }

/-- Settlement and clock observations use the same terminal offer transition. -/
def tick (c : Contract) (s : Service) (n now : Nat) (wireResult := Transfer.accepted) : Service :=
  offerTimeout { s with cache := expire c s.cache n now wireResult } n now

/-- Even late reentrant settlement must complete the service-level offer. -/
def settleRequest (c : Contract) (s : Service) (n now : Nat) (result generated : Transfer) :
    UCode × Service :=
  let (code,a) := settle c s.cache n now result generated
  (code,offerTimeout { s with cache := a } n now)

/-- Request dispatch consumes a scope with checked reuse and delivery declarations. -/
def sendRequest (d : Deployment) (r : Runtime) (m : Message)
    (outcome : Transfer) (settledAt : Nat) : UCode × Service :=
  match prepare d r m with
  | .error e => (e,d.service)
  | .ok (draft,a) =>
    -- Outgoing keys never produce a generated wire reply; the last argument is inert.
    settleRequest d.contract { d.service with cache := a } draft.tenure settledAt outcome .accepted

end UPProtocol.Transport.SomeIp
