import UPProtocol.Spec.Transport.Correlation

/-!
# SOME/IP delivery, generated replies and refusal accounting

## Main definitions

`judge`, `reverseClaim`, `sendRequest`, `deliver`, `sendEvent`, `ingest`, `tick`.

## Main theorems

See `UPProtocol.Thm.Transport.SomeIp` for proofs of the following results.
`generated_echo`, `reverse_count`, `retry_claims`.

## up-spec References

* `up-l1/bindings/someip/inbound-admission.adoc`
  * `dsn~up-transport-someip-request-list~1`
* `up-l1/bindings/someip/caller-results-and-notifications.adoc`
  * `dsn~up-transport-someip-results-return-first~1`
* `up-l1/bindings/someip/service-translation-delivery.adoc`
  * `req~up-transport-someip-push-commit-all-or-none~1`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-event-session~1`
-/

namespace UPProtocol.Transport.SomeIp

/-- Acceptance chooses exactly one mechanism, including in dual-mode deployments. -/
inductive Mechanism where
  /-- Commit every matching invocation. -/
  | push
  /-- Retain in a bounded pull store. -/
  | pull
  /-- Send on a documented UTransport leg. -/
  | leg (outcome : Transfer)
  deriving DecidableEq

/-- The translator's committed callback set and retained pull FIFO share Classic matching. -/
structure Service where
  /-- Attempt and count history. -/
  cache : Cache := {}
  /-- Listener commitments and pull store. -/
  classic : Classic.Service
  /-- Documented acceptance mechanism. -/
  mechanism : Mechanism
  /-- Local pull or callback capacity. -/
  bound : Nat
  deriving DecidableEq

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

/-- Offer a claimed answer again only while its original deadline still permits delivery. -/
def offer (c : Contract) (s : Service) (n now : Nat) : Service :=
  match byTenure s.cache n with
  | some e => match e.phase with
    | .forwardOffer answer =>
      if now > e.deadline then { s with cache := expire c s.cache n now }
      else
        let (result,t) := deliver s answer now
        { t with cache := (endOffer c t.cache n now result).2 }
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
      let d : Draft := ⟨.incoming k,s.next,m,w,r.ctx.association⟩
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
    { t with cache := (settle c t.cache n r.now result).2 }

/-- Reverse lookup excludes prepared, released, expired and already claimed occurrences. -/
def selected (s : Cache) (m : Message) (now : Nat) : Option Entry :=
  let found := (live s.journal).find? fun (k,e) => match k with
    | .outgoing .. => false
    | .incoming _ => m.requestId == some e.draft.request.id && matchable e now
  found.map Prod.snd

/-- Caller rows 1–7 for a response. Provider-specific equality is checked separately. -/
def reversePreflight (c : Contract) (s : Cache) (r : Runtime) (m : Message) :
    Except UCode (Entry × Wire) := do
  if !m.valid || m.kind != .response then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some e := selected s m r.now | throw .notFound
  if e.draft.request.sink != some m.source || m.sink != some e.draft.request.source then
    throw .notFound
  if c.address != m.source || c.server != r.ctx.server then throw .outOfRange
  let some w := reverseWire c e.draft.wire m | throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  if !r.offered then throw .unavailable
  return (e,w)

/-- Single RV6/RV11 count on refusal. A successful claim retains the original endpoint key. -/
def reverseClaim (c : Contract) (s : Cache) (r : Runtime) (m : Message) :
    Except UCode Wire × Cache :=
  match reversePreflight c s r m with
  | .error code => (.error code,count s .responseRefused)
  | .ok (e,w) => (.ok w,store s { e with phase := .reverseOffer w })

/-- Event image with an explicit subscriber set for Notification row 7. -/
def sendEvent (c : Contract) (s : Cache) (r : Runtime) (m : Message) (subscribers : List Uri) :
    Except UCode (Wire × Cache) := do
  if !m.valid then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some ids := image c | throw .outOfRange
  if (checkContract c).isSome || ![.publish,.notification].contains c.kind ||
      m.kind != c.kind || m.source != c.address || c.server != r.ctx.server ||
      !c.input.accepts m || m.sink.any (fun u => !c.recipients.contains u) ||
      (!c.segment && m.bytes.length > c.maxBody) || m.bytes.length + 8 ≥ 2^32 then
    throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  if m.kind == .notification && !m.sink.any subscribers.contains then throw .unavailable
  let active := c.eventSessions || m.bytes.length > c.maxBody
  let session := if active then successor s.eventSession else 0
  let w : Wire := { service := ids.service, resource := ids.resource, client := 0, session
                    kind := 2, major := ids.major, body := m.bytes
                    length := UInt32.ofNat (8 + m.bytes.length) }
  return (w, if active then { s with eventSession := session } else s)

/-- Bind a Notification to one destination. A Publish may have no sink. -/
def eventMessage (c : Contract) (r : Runtime) (n : Nat) (w : Wire)
    (recipient : Option Uri) : Option Message := do
  let ids ← image c
  guard (c.kind == .publish || c.kind == .notification)
  guard (w.code == 0 && w.service == ids.service && w.resource == ids.resource)
  guard (w.major == ids.major && c.server == r.ctx.server)
  guard (if c.kind == .notification then recipient.any c.recipients.contains
    else recipient.all c.recipients.contains)
  let payload ← c.input.decode w.body
  let id ← makeId r.now (2 * n)
  let m : Message := { id, source := c.address, sink := recipient, kind := c.kind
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
    (generatedResult := Transfer.accepted) : Service :=
  let refused := fun cause => { s with cache := count s.cache cause }
  if (checkContract c).isSome then s else
    match inbound c r.ctx bs more assembly with
    | .control | .withheld => s
    | .discarded => refused .framing
    | .badProtocol => refused .badProtocol
    | .unknownType => refused .unknownType
    | .unsupportedSegment | .reassemblyFailed => refused .unsupportedSegment
    | .noReturn => refused .noReturn
    | .dispatch w =>
      if w.kind == 0 then receiveRequest c s r w generatedResult
      else if w.kind == 2 then receiveEvent c s r w recipient
      else { s with cache := forward c s.cache r w }

/-- The stack reports a subscription NACK only after SD admission. -/
def subscriptionNack (s : Cache) (admitted : Bool) : Cache :=
  if admitted then count s .declined else s

/-- Original request transfer with the selected stack result kept for the caller. -/
def sendRequest (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (outcome : Transfer) (settledAt : Nat) : UCode × Cache :=
  match prepare c s r m with
  | .error e => (e,s)
  | .ok (d,a) => settle c a d.tenure settledAt outcome

/-- Expire a request, delivering a generated timeout through the chosen local mechanism once. -/
def tick (c : Contract) (s : Service) (n now : Nat) (wireResult := Transfer.accepted) : Service :=
  let b := expire c s.cache n now wireResult
  if b.timeouts.length == s.cache.timeouts.length then { s with cache := b }
  else match b.timeouts with
    | [] => { s with cache := b }
    | m :: _ =>
      let (result,a) := deliver { s with cache := b } m now
      let base := { b with counts := s.cache.counts }
      if result == .accepted then { a with cache := base }
      else { a with cache := count base .timeoutFailed }

end UPProtocol.Transport.SomeIp
