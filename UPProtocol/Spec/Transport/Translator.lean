import UPProtocol.Spec.Transport.Correlation

/-!
# SOME/IP delivery, generated replies and refusal accounting

## Main definitions

`judge`, `reverseClaim`, `sendRequest`, `deliver`, `unregisterPush`, `dispatchPush`,
`returnedPush`, `sendEvent`, `ingest`, `tick`, `deliverChecked`, `startUnregisterPushDraining`,
`resumeUnregisterPushDraining`.

## Main theorems

See `UPProtocol.Thm.Transport.SomeIp` for proofs of the following results.
`generated_echo`, `reverse_count`, `retry_claims`, `sequential_unregister_push`,
`ingest_tick_reoffers`.

## up-spec References

* `up-l1/bindings/someip/inbound-admission.adoc`
  * `dsn~up-transport-someip-request-list~2`
* `up-l1/bindings/someip/caller-results-and-notifications.adoc`
  * `dsn~up-transport-someip-results-return-first~1`
  * `dsn~up-transport-someip-results~4`
  * `dsn~up-transport-someip-counted-events~3`
  * `dsn~up-transport-someip-send-unregistered-refused~1`
  * `dsn~up-transport-someip-result-row7-unavailable~3`
* `up-l1/bindings/someip/forward-entry-lifecycle.adoc`
  * `dsn~up-transport-someip-fw5-response-offered~1`
  * `dsn~up-transport-someip-fw8-reoffer-until-terminal~1`
* `up-l1/bindings/someip/service-translation-delivery.adoc`
  * `req~up-transport-someip-delivery-acceptance~3`
  * `req~up-transport-someip-unregistered-listener-not-invoked~1`
  * `req~up-transport-someip-push-commit-all-or-none~1`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-event-session~1`
  * `dsn~up-transport-someip-event-session-zero~1`
  * `dsn~up-transport-someip-event-session-active~2`
* `up-l3/usubscription/v4/someip-sd.adoc`
  * `dsn~up-transport-someip-sub-nack-declined-counted~1`
  * `dsn~up-transport-someip-sub-nack-declined-counted-at-most-once~1`
  * `dsn~up-transport-someip-sub-selector-correlation~2`
* `up-l1/utransport.adoc`
  * `dsn~utransport-unregisterlistener-error-notfound~2`
  * `dsn~utransport-unregisterlistener-completes-after-inflight~2`
  * `dsn~utransport-unregisterlistener-no-self-wait~2`
-/

namespace UPProtocol.Transport.SomeIp

/-- Denied messages cannot enter any leg. A matching drain blocks the whole push until
removal completes. Capacity is checked against the entire batch before committing any debt. -/
def deliverChecked (s : Service) (m : Message) (now : Nat) : Transfer × Service :=
  let a := s.classic
  if Classic.messageDenied a.config m || !m.valid || !m.fresh now then (.refused,s)
  else match s.mechanism with
    | .leg result => (result,s)
    | .pull =>
      if !a.config.pull || a.fifo.length ≥ s.bound then (.refused,s)
      else (.accepted,{ s with classic := { a with fifo := a.fifo ++ [some m] } })
    | .push =>
      let blocked := a.listeners.any fun k =>
        a.drainingKey k && k.pattern.accepts a.config.localName m
      let b := Classic.arriveChecked a (some m) now
      if blocked || !a.config.push || b.owed.length == a.owed.length || b.owed.length > s.bound then
        (.refused,s)
      else (.accepted,{ s with classic := { b with fifo := a.fifo } })

/-- The compatibility entry uses the identical admission and atomic commit. -/
def deliver (s : Service) (m : Message) (now : Nat) : Transfer × Service :=
  deliverChecked s m now

/-- Dispatch one owed push callback (starting it if fresh, or discharging it if expired). -/
def dispatchPush (s : Service) (now : Nat) : Option Classic.Invocation × Service :=
  let (inv, c) := Classic.dispatch s.classic now
  (inv, { s with classic := c })

/-- Record return of a running push callback invocation. -/
def returnedPush (s : Service) (i : Nat) : Service :=
  { s with classic := Classic.returned s.classic i }

/-- Translator push unregistration barrier (`req~up-transport-someip-delivery-acceptance~3`).
Unlike ordinary `Classic.unregister`, committed `owed` invocations are never cancelled:
completion waits until every owed invocation of the ending generation has started or been
discharged by expiry at dispatch (`ttl > 0` and `t_current > t_id + ttl`). Provided `callers`
are validated against running invocations of the ending generation; valid in-callback callers
are deduplicated and persisted in `classic.unregistering` even on wait, and marks are reused
only for a live inside caller (`dsn~utransport-unregisterlistener-no-self-wait~2`). An outside
caller waits for every running invocation of the ending generation, including marked ones.
This one-step view returns `none` while waiting. To retain the original generation across
steps use `startUnregisterPushMany` and `resumeUnregisterPush`. -/
def unregisterPushMany (s : Service) (k : Classic.Registration) (callers : List Nat) :
    Option UCode × Service :=
  let a := s.classic
  if !a.config.push then (some .unimplemented, s)
  else if !k.pattern.valid then (some .invalidArgument, s)
  else if !a.listeners.contains k then (some .notFound, s)
  else
    let g := Classic.generation a k
    let ending := fun (i : Classic.Invocation) => i.key == k && some i.generation == g
    let liveCallers :=
      (a.running.filter fun i => ending i && callers.contains i.number).map (·.number)
    let inside := !liveCallers.isEmpty
    let newMarks := (liveCallers.filter fun n => !a.unregistering.contains n).eraseDups
    let marked : Classic.Service := { a with unregistering := newMarks ++ a.unregistering }
    let blocked := fun (i : Classic.Invocation) =>
      ending i && (!inside ||
        (!liveCallers.contains i.number && !a.unregistering.contains i.number))
    if a.owed.any ending || a.running.any blocked then
      (none, { s with classic := marked })
    else
      let cleaned := { marked with
        listeners := a.listeners.erase k
        generations := a.generations.filter (·.1 != k) }
      (some .ok, { s with classic := cleaned })

/-- Single-caller push unregistration barrier delegating to `unregisterPushMany`. -/
def unregisterPush (s : Service) (k : Classic.Registration) (caller : Option Nat) :
    Option UCode × Service :=
  unregisterPushMany s k caller.toList

/-- Start one push removal, marking all validated simultaneous callers. The token freezes
the origin at start. Other inside callers remain exempt while their live marks persist.
Each independent caller can also start separately with `startUnregisterPush`. -/
def startUnregisterPushMany (s : Service) (k : Classic.Registration) (callers : List Nat) :
    Classic.UnregisterResult × Service :=
  match unregisterPushMany s k callers with
  | (some code,t) => (.done code,t)
  | (none,t) =>
    match Classic.generation s.classic k with
    | none => (.done .notFound,s)
    | some g =>
      let inside := s.classic.running.find? fun i =>
        i.key == k && i.generation == g && callers.contains i.number
      (.waiting (Classic.captureUnregister s.classic k g (inside.map (·.number))),t)

/-- Begin a resumable single-caller push removal. Keep the returned token on wait. -/
def startUnregisterPush (s : Service) (k : Classic.Registration) (caller : Option Nat) :
    Classic.UnregisterResult × Service :=
  startUnregisterPushMany s k caller.toList

/-- Resume only the original generation. Use Classic's in-flight barrier with the original
caller and current marks, but never cancel a committed push. A replacement is left intact. -/
def resumeUnregisterPush (s : Service) (p : Classic.PendingUnregister) :
    Classic.UnregisterResult × Service :=
  let a := s.classic
  let owed := a.owed.any fun i => i.key == p.key && i.generation == p.generation
  if owed || p.blocked a then (.waiting p,s)
  else if !a.listeners.contains p.key || Classic.generation a p.key != some p.generation then
    (.done .notFound,s)
  else
    let cleaned := { a with listeners := a.listeners.erase p.key
                            generations := a.generations.filter (·.1 != p.key) }
    (.done .ok,{ s with classic := cleaned })

/-- Begin a resumable push removal as `startUnregisterPush` does and, while it waits, mark the
ending generation as draining, so `deliverChecked` commits nothing new to it. The barrier then
waits only for invocations owed or running at the start, which all start or expire, so
continuous traffic cannot hold completion off (`req~up-transport-someip-delivery-acceptance~3`,
`req~up-transport-someip-unregistered-listener-not-invoked~1`). -/
def startUnregisterPushDraining (s : Service) (k : Classic.Registration) (caller : Option Nat) :
    Classic.UnregisterResult × Service :=
  match startUnregisterPush s k caller with
  | (.waiting p, t) =>
    (.waiting p, { t with classic := { t.classic with
      draining := (p.key, p.generation) :: t.classic.draining.filter (·.1 != p.key) } })
  | (.done code, t) =>
    (.done code, { t with classic := { t.classic with
      draining := t.classic.draining.filter (·.1 != k) } })

/-- Resume as `resumeUnregisterPush` does, clearing the token's own draining mark
`(p.key, p.generation)` once the call completes. A stale token completing with `NotFound` keeps
a replacement generation's live mark, so `deliverChecked` still owes nothing new to it. -/
def resumeUnregisterPushDraining (s : Service) (p : Classic.PendingUnregister) :
    Classic.UnregisterResult × Service :=
  match resumeUnregisterPush s p with
  | (.waiting q, t) => (.waiting q, t)
  | (.done code, t) =>
    (.done code, { t with classic := { t.classic with
      draining := t.classic.draining.filter (· != (p.key, p.generation)) } })

/-- Scheduled re-offer timestamps after `firstAt` while `t ≤ deadline`, followed by `deadline + 1`
so FW10 terminates any unaccepted claim once the original deadline passes. A replay of a retained
answer passes the service's own documented schedule (`Service.offerSchedule`), the interval
`offer` uses for the stored next due timestamp. -/
def scheduledTimes (sched : OfferSchedule) (firstAt deadline : Nat) : List Nat :=
  let step := max 1 sched.interval
  let count := if firstAt < deadline then (deadline - firstAt) / step else 0
  ((List.range count).map fun i => firstAt + (i + 1) * step) ++ [deadline + 1]

/-- Offer a claimed answer again only while its original deadline still permits delivery.
On a refused offer within the deadline (FW8), retains the answer and advances the per-tenure
next due timestamp by `max 1 s.offerSchedule.interval` without backdating. On FW7, FW9 or FW10,
`release` clears the scheduled re-offer entry. -/
def offer (c : Contract) (s : Service) (n now : Nat) : Service :=
  match byTenure s.cache n with
  | some e => match e.phase with
    | .forwardOffer answer =>
      if now > e.deadline then { s with cache := expire c s.cache n now }
      else
        let (result,t) := deliverChecked s answer now
        -- A forward offer never produces a generated wire reply; the last argument is inert.
        let c1 := (endOffer c t.cache n now result .accepted).2
        let c2 := if result == .refused then
            scheduleReoffer c1 n (now + max 1 t.offerSchedule.interval)
          else c1
        { t with cache := c2 }
    | _ => s
  | none => s

/-- Drive a claimed forward entry `n` along scheduled timestamps until a terminal outcome
(FW7 accepted, FW9 indeterminate, or FW10 expired) is reached. Returns the final service and
the timestamps at which an offer or terminal expiry ran. -/
def runOfferSchedule (c : Contract) (s : Service) (n : Nat) (times : List Nat)
    (env : Nat → Service → Service := fun _ s => s) : Service × List Nat :=
  times.foldl (fun (acc : Service × List Nat) t =>
    let (cur, log) := acc
    match byTenure cur.cache n with
    | some e => match e.phase with
      | .forwardOffer _ => (offer c (env t cur) n t, log ++ [t])
      | _ => acc
    | none => acc) (s, [])

/-- Identify the newly claimed forward entry if `forward` transitions a matchable entry on `w`. -/
def claimedByForward (c : Contract) (s : Cache) (r : Runtime) (w : Wire) : Option Entry :=
  let k := Key.outgoing (scope c r.ctx w.client) w.session
  match find s k with
  | some e =>
    if matchable e r.now then
      match byTenure (forward c s r w) e.draft.tenure with
      | some e' => match e'.phase with
        | .forwardOffer _ => some e'
        | _ => none
      | none => none
    else none
  | none => none

/-- FW5 claim followed immediately by the mandatory first offer to uProtocol delivery
(`dsn~up-transport-someip-fw5-response-offered~1`). A duplicate, unmatched, or FW6-refused
answer triggers no offer. -/
def receiveAnswer (c : Contract) (s : Service) (r : Runtime) (w : Wire) : Service :=
  let claimed := forward c s.cache r w
  match claimedByForward c s.cache r w with
  | some e' => offer c { s with cache := claimed } e'.draft.tenure r.now
  | none => { s with cache := claimed }

/-- End-to-end forward answer handling: FW5 claim with immediate first offer, followed by
scheduled FW8 re-offers until FW7, FW9 or FW10 terminates the entry
(`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`). The re-offer times come from the
service's documented schedule `s.offerSchedule`, the same interval `offer` and `tick` use for the
stored next due timestamp, so a replay cannot run ahead of the service's own eligibility decision.
The original deadline and the retained answer are unchanged. -/
def driveForwardAnswer (c : Contract) (s : Service) (r : Runtime)
    (w : Wire) (env : Nat → Service → Service := fun _ s => s) : Service × List Nat :=
  match claimedByForward c s.cache r w with
  | none => ({ s with cache := forward c s.cache r w }, [])
  | some e' =>
    let afterFirst := offer c { s with cache := forward c s.cache r w } e'.draft.tenure r.now
    let (final, reoffers) := runOfferSchedule c afterFirst e'.draft.tenure
      (scheduledTimes s.offerSchedule r.now e'.deadline) env
    (final, r.now :: reoffers)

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
  let k : Received :=
    ⟨ctx.remote, ctx.server, w.client, w.session,
     if c.reuse == .association then ctx.association else none⟩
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
      else if c.reuse == .association && ctx.association.isNone then .silent .identity
      else match client, c.input.decode w.body with
        | none, _ => .silent .identity
        | _, none => .silent .body
        | some x, some body =>
          if k.connection.any s.lost.contains || s.pending.any (·.key == .incoming k) ||
              (find s (.incoming k)).isSome then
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
    if blocked c s (.incoming k) r.now then count s .repeated
    else match makeId r.now (2 * s.next) with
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
    let (result,t) := deliverChecked { s with cache := a } e.draft.request r.now
    { t with cache := (settle c t.cache n r.now result generatedResult).2 }

/-- Reverse lookup excludes prepared, released, expired and already claimed occurrences. -/
def selected (s : Cache) (m : Message) (now : Nat) : Option Entry :=
  let found := (live s.journal).find? fun (k,e) => match k with
    | .outgoing .. => false
    | .incoming _ => m.requestId == some e.draft.request.id && matchable e now
  found.map Prod.snd

/-- Stored remote client endpoint of an incoming reverse entry, when present. -/
def Entry.remoteEndpoint (e : Entry) : Option Endpoint :=
  match e.draft.key with
  | .incoming rk => some rk.remote
  | .outgoing .. => none

/-- Row 7 peer-absence check for a reverse entry: true iff the entry's stored client association
is known closed (`r.closedClients`), its stored affinity-bound association is fenced in `s.lost`,
OR its stored remote client endpoint (including for a connectionless entry with `connection = none`)
is known unreachable (`unreachableEndpoints`). -/
def reverseClientAbsent (s : Cache) (r : Runtime) (e : Entry)
    (unreachableEndpoints : List Endpoint := []) : Bool :=
  e.draft.connection.any r.closedClients.contains ||
    (e.draft.contract.reuse == .association && e.draft.connection.any s.lost.contains) ||
    e.remoteEndpoint.any unreachableEndpoints.contains

/-- Caller rows 1–7 for a response. Uses the contract captured on the reverse entry so an
alternate contract cannot override slots or status mappings. Row 7 applies to a response when
the selected entry's stored client association or remote client endpoint (connectionless or
connection-oriented) is known closed, disconnected or unreachable before transfer; otherwise the
response proceeds to transfer (`dsn~up-transport-someip-result-row7-unavailable~3`,
`dsn~up-transport-someip-results~4`). -/
def reversePreflight (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (unreachableEndpoints : List Endpoint := []) : Except UCode (Entry × Wire) := do
  if !m.valid || m.kind != .response then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some e := selected s m r.now | throw .notFound
  if e.draft.request.sink != some m.source || m.sink != some e.draft.request.source then
    throw .notFound
  let orig := e.draft.contract
  if orig != c || orig.address != m.source || orig.server != r.ctx.server ||
      (!orig.lossDeclared && m.trace.isSome) then throw .outOfRange
  let some w := reverseWire orig e.draft.wire m | throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  if reverseClientAbsent s r e unreachableEndpoints then throw .unavailable
  return (e,w)

/-- Single RV6/RV11 count on refusal. A successful claim retains the original endpoint key. -/
def reverseClaim (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (unreachableEndpoints : List Endpoint := []) : Except UCode Wire × Cache :=
  match reversePreflight c s r m unreachableEndpoints with
  | .error code => (.error code,count s .responseRefused)
  | .ok (e,w) => (.ok w,store s { e with phase := .reverseOffer w })

/-- Delivery context returned alongside the unchanged SOME/IP wire. A Notification is
transferred only within its destination's declared single-recipient binding; a sinkless Publish
may reach every current subscriber; a Publish with a sink authority selects the subscriber
endpoints mapped by the contract for that authority. -/
inductive DeliveryContext where
  /-- Exactly the destination uEntity and no other. -/
  | single (destination : Uri)
  /-- Every current subscriber of a sinkless Publish. -/
  | fanout
  /-- Subscriber endpoints selected by a Publish sink's authority. -/
  | selected (authority : String) (endpoints : List Endpoint)
  deriving DecidableEq

/-- Recipients reached by a context, given the current subscriber set. -/
def DeliveryContext.recipients (subscribers : List Uri) : DeliveryContext → List Uri
  | .single d => [d]
  | .fanout => subscribers
  | .selected authority _ => subscribers.filter (·.authority == authority)

/-- Subscriber endpoints reached by a Publish context, given the current subscribed endpoints. -/
def DeliveryContext.selectedSubscribers (subscribedEndpoints : List Endpoint) :
    DeliveryContext → List Endpoint
  | .single _ => []
  | .fanout => subscribedEndpoints
  | .selected _ eps => subscribedEndpoints.filter eps.contains

/-- Allocate once for an original logical event. The stack uses this same wire Session ID
for all fan-out copies and TP segments. Inactive unsegmented messages leave all cursors alone. -/
def eventSession (s : Cache) (domain : Nat) (active : Bool) : UInt16 × Cache :=
  if active then
    let session := successor ((s.eventCursors.lookup domain).getD 0)
    let cursors := (domain,session) :: s.eventCursors.filter (·.1 != domain)
    (session,{ s with eventCursors := cursors })
  else (0,s)

/-- Event image with an explicit subscriber set for Notification row 7
(`dsn~up-transport-someip-result-row7-unavailable~3`, `dsn~up-transport-someip-results~4`).
Row 4 refuses a Notification sink absent from `c.recipients` or a Publish sink whose authority
`c.selectedEndpoints` maps to no endpoint. Row 7 refuses a Notification only when the available
subscription state establishes that its bound subscriber is absent; a Publish is never refused
at row 7 even when no selected endpoint is currently subscribed. -/
def sendEventCore (c : Contract) (s : Cache) (r : Runtime) (m : Message) (subscribers : List Uri)
    (delayed : Bool := false) : Except UCode (Wire × Cache) := do
  if !m.valid then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some ids := image c | throw .outOfRange
  let sinkInvalid := match m.kind, m.sink with
    | .notification, some u => !c.recipients.contains u
    | .notification, none => true
    | .publish, some u => (c.selectedEndpoints u.authority).isNone
    | .publish, none => false
    | _, _ => true
  if (checkContract c).isSome || ![.publish,.notification].contains c.kind ||
      m.kind != c.kind || m.source != c.address || c.server != r.ctx.server ||
      !c.input.accepts m || sinkInvalid ||
      (!c.segment && m.bytes.length > c.maxBody) || m.bytes.length + 8 ≥ 2^32 then
    throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  if m.kind == .notification && !delayed && (!r.offered || !m.sink.any subscribers.contains) then
    throw .unavailable
  let active := c.eventSessions || m.bytes.length > c.maxBody
  let (session,next) := eventSession s c.eventDomain active
  let w : Wire := { service := ids.service, resource := ids.resource, client := 0, session
                    kind := 2, major := ids.major, body := m.bytes
                    length := UInt32.ofNat (8 + m.bytes.length) }
  return (w,next)

/-- The context a message is delivered in: its destination alone for a Notification, the
contract-selected subscriber endpoints for a Publish with a sink authority, or unrestricted
subscriber fanout for a sinkless Publish. -/
def contextFor (c : Contract) (m : Message) : Option DeliveryContext :=
  if m.kind = .notification then m.sink.map .single
  else match m.sink with
    | none => some .fanout
    | some u => (c.selectedEndpoints u.authority).map (.selected u.authority)

/-- Send with the explicit delivery context returned next to the unchanged wire. -/
def sendEventCtx (c : Contract) (s : Cache) (r : Runtime) (m : Message) (subscribers : List Uri)
    (delayed : Bool := false) : Except UCode (Wire × DeliveryContext × Cache) := do
  let (w, t) ← sendEventCore c s r m subscribers delayed
  let some ctx := contextFor c m | throw .outOfRange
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
    let (result,b) := deliverChecked a m r.now
    let noListener := !s.classic.listeners.any fun k =>
      k.pattern.accepts s.classic.config.localName m
    if result == .accepted || (s.mechanism == .push && noListener) then b
    else { b with cache := count b.cache .eventNotDelivered }

/-- Apply a selector result only to its unique origin. A repeated Ack cannot trigger a second
stop, while a preceding Nack marks the attempt expired without suppressing a subsequent late-Ack
cleanup stop (aligning with `Direct.handleAcks`). Active users are the policy's subscription
records, since an individual Ack alone cannot establish an aggregate selector subscription. -/
def applySdResult (s : Service) (key : SdKey) (ack : Bool) : Service :=
  match s.selector with
  | none => s
  | some policy =>
    match sdAttribute key policy with
    | none => s
    | some a =>
      let applied := s.sdApplied.any fun (x, b) =>
        x.requestId == a.requestId && x.attemptId == a.attemptId && x.key == key && (b || !ack)
      if applied then s
      else
        let policy' :=
          if ack then policy
          else
            { policy with
              attempts := policy.attempts.map fun x =>
                if x.requestId == a.requestId && x.attemptId == a.attemptId && x.key == key
                then { x with expired := true } else x }
        let late := if ack then sdLateAckDecision key policy else none
        { s with selector := some policy'
                 sdApplied := (a, ack) :: s.sdApplied
                 lateAcks := late.toList ++ s.lateAcks }

/-- Counting is per admitted Nack, independently of whether selector attribution succeeds. -/
def observeSdEntry (s : Service) : SdObservation → Service
  | .other => s
  | .ack key => applySdResult s key true
  | .nack key => applySdResult { s with cache := count s.cache .declined } key false

/-- Application pipeline for a checked contract. The stack owns SD and reassembly evidence. -/
def ingest (c : Contract) (s : Service) (r : Runtime) (bs : Bytes)
    (more := false) (assembly := Reassembly.pending) (recipient : Option Uri := none)
    (generatedResult := Transfer.accepted) (sd : Option SdStack := none) : Service :=
  let refused := fun cause => { s with cache := count s.cache cause }
  if (setupError c s).isSome then s else
    match inbound c r.ctx bs more assembly with
    | .control =>
      match sd.bind (sdResult · bs) with
      | none => s
      | some entries => entries.foldl observeSdEntry s
    | .withheld => s
    | .discarded => refused .framing
    | .badProtocol => refused .badProtocol
    | .unknownType => refused .unknownType
    | .unsupportedSegment | .reassemblyFailed => refused .unsupportedSegment
    | .noReturn => refused .noReturn
    | .dispatch w =>
      if w.kind == 0 then receiveRequest c s r w generatedResult
      else if w.kind == 2 then receiveEvent c s r w recipient
      else receiveAnswer c s r w

/-- Claim a pending timeout once and record the actual offer result on that tenure. -/
def offerTimeout (s : Service) (n now : Nat) : Service :=
  let b := s.cache
  match b.due.lookup n with
  | none => s
  | some m =>
    let (result,a) := deliverChecked s m now
    let done := { b with due := b.due.filter (·.1 != n), timeouts := m :: b.timeouts,
                          outcomes := (n,result) :: b.outcomes }
    { a with cache := if result == .accepted then done else count done .timeoutFailed }

/-- Settlement and clock observations drive both due FW8 re-offers (at most once per tick when
`dueAt ≤ now ≤ e.deadline`, never backdating) and terminal expiry / one-shot FW11 timeout offers
(`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`). -/
def tick (c : Contract) (s : Service) (n now : Nat) (wireResult := Transfer.accepted) : Service :=
  let s1 := match byTenure s.cache n with
    | some e => match e.phase with
      | .forwardOffer _ =>
        if now ≤ e.deadline then
          match s.cache.reoffers.lookup n with
          | some dueAt => if dueAt ≤ now then offer c s n now else s
          | none => s
        else s
      | _ => s
    | none => s
  offerTimeout { s1 with cache := expire c s1.cache n now wireResult } n now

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

namespace UPProtocol.Transport.SomeIp.Direct

/-- Result separates control observations, incomplete framing, TP state and delivery. -/
inductive Input where
  /-- Incomplete TCP. -/
  | need
  /-- Invalid or truncated unit. -/
  | bad
  /-- Exact directional TCP cookie. -/
  | magic
  /-- Fully validated by the selected SD stack. -/
  | discovery (entries : List SdObservation)
  /-- Gap remains. -/
  | segment (held : Flow)
  /-- Complete unit before IN5. -/
  | application (w : Wire) (wasSegmented : Bool)
  deriving DecidableEq

/-- Never pass a prefix or overlong TCP concatenation to the unit parser. -/
def ingestOne (link : Link) (frameCap : Nat) (bs : Bytes) (ctx : Context) (sd : SdStack)
    (tp : Bool) (limits : Limits) (others now : Nat) (held : Option Flow) : Input × Bytes :=
  match splitUnit link frameCap bs with
  | .wait => (.need, bs)
  | .reject => (.bad, [])
  | .emit unit rest =>
    let result := match parse unit with
      | none => Input.bad
      | some w =>
        if w.protocol != 1 || w.length.toNat != 8 + w.body.length then .bad
        else if w.service == 65535 && w.resource == 0x8100 then
          ((sdResult sd unit).map Input.discovery).getD .bad
        else if w.service == 65535 then
          if link != .udp && cookie ctx w then .magic else .bad
        else if [0,2,128,129].contains w.kind then .application w false
        else if link != .udp then .bad
        else match reassemble tp limits others now ctx w held with
          | (.dispatch out, none) => .application out true
          | (.withheld, some f) => .segment f
          | _ => .bad
    (result, rest)

/-- TP provenance must be authorized by this method. Permission to reassemble
does not enlarge the deployed limit for a plain unit. -/
def frameAllowed (c : Contract) (w : Wire) (segmented : Bool) : Bool :=
  if segmented then c.segment else decide (w.body.length ≤ c.maxBody)

/-- A server compacts elapsed or fenced releases and checks all history before reconstruction,
including a released incoming key and optional bounded history capacity. -/
def serverStep (c : Contract) (s : Cache) (r : Runtime) (w : Wire) (result : Transfer)
    (wasSegmented := false) (historyCap : Option Nat := none) : Cache :=
  let s := compactReleases s r.now
  if w.protocol != 1 || w.length.toNat != w.body.length + 8 then count s .framing
  else match judge c s r.ctx w with
    | .reserve _ _ k =>
      if !frameAllowed c w wasSegmented then count s .framing
      else if blocked c s (.incoming k) r.now then count s .repeated
      else if historyCap.any (fun cap =>
          s.releases.length + s.pending.length + (live s.journal).length ≥ cap) then
        count s .capacity
      else reserve c s r w result
    | .reply code => offerGenerated s (generated w code) result
    | .silent reason => count s reason

/-- Keep the ordered request refusals (including wrong version and unknown method).
Only a reservation candidate can enter the service under this framing agreement. -/
def requestAllowed (c : Contract) (cache : Cache) (r : Runtime) (w : Wire) (seg : Bool) : Bool :=
  match judge c cache r.ctx w with
  | .reserve _ _ _ => frameAllowed c w seg
  | _ => true

/-- Derive the failure-body framing policy from the contract's optional failure slot. -/
def failurePolicy (c : Contract) : SomeIpFailureBodyPolicy :=
  match c.failure with
  | none => .emptyOnly
  | some slot => .declaredError81 (slot.encoding.getD 0) slot.limit

/-- All roles use the same deployment and outer image checks. -/
def dispatchUnit (d : Deployment) (t : InstanceTable) (r : Runtime) (s : Ready)
    (eventId : SomeIpEventIdPolicy) (group : UInt16) (recipient : Option Uri)
    (w : Wire) (wasSegmented : Bool) (result : Transfer)
    (allowedEncodings : List Nat := defaultDirectEncodings)
    (historyCap : Option Nat := none) : Option Service := do
  let c := d.contract
  let i ← image c
  guard (c.server == r.ctx.server && instancePair t c.server i c.address.instanceId &&
    (slotEncodings c).all (fun n => n ≤ 65535 && allowedEncodings.contains n) &&
    w.protocol == 1 && w.length.toNat == 8 + w.body.length)
  if w.kind == 0 then
    guard (c.kind == .request && requestAllowed c d.service.cache r w wasSegmented)
    let id := d.service.cache.next
    let cache := activate (serverStep c d.service.cache r w result wasSegmented historyCap) id
    let some e := byTenure cache id | return { d.service with cache }
    let (status,next) := deliverChecked { d.service with cache } e.draft.request r.now
    return { next with cache := (settle c next.cache id r.now status result).2 }
  guard (i.service == w.service && i.major == w.major && i.resource == w.resource)
  if w.kind == 2 then
    guard (c.kind != .request && frameAllowed c w wasSegmented &&
      eventImage eventId (c.address.resource == 0x8000) w.resource &&
      eventEligible eventId (c.eventSessions || wasSegmented) w &&
      readyFor s ⟨c.server,i.service,i.instanceId,i.major,group⟩ true)
    return receiveEvent c d.service r w recipient
  guard (c.kind == .request && frameAllowed c w wasSegmented)
  let (_, body) ← replyBody (failurePolicy c) c.success w allowedEncodings
  guard ((answerSlot c w).any (·.2 == body))
  return receiveAnswer c d.service r w

/-- Callback admission copies only the checked range and pins its generation. -/
structure Callbacks where
  /-- Token generation. -/
  generation : Nat
  /-- Reject all new work during drain. -/
  closing : Bool
  /-- Distinct callbacks with bounded private copies. -/
  pinned : List (Nat × Bytes)
  deriving DecidableEq

/-- Admission is atomic. No reuse while a callback retains its payload. -/
def callbackStep (s : Callbacks) (gen id limit cap : Nat) (data : Option (Bytes × Nat)) :
    Option Callbacks := do
  guard (gen == s.generation)
  match data with
  | none =>
    guard ((s.pinned.lookup id).isSome)
    return { s with pinned := s.pinned.filter (·.1 != id) }
  | some (bs,n) =>
    guard (!s.closing && n ≤ bs.length && n ≤ limit && s.pinned.length < cap &&
      (s.pinned.lookup id).isNone)
    return { s with pinned := (id,bs.take n) :: s.pinned }

/-- Invalidate the old callback token at quiescence only. -/
def recycle (s : Callbacks) : Option Callbacks :=
  if s.closing && s.pinned.isEmpty then some ⟨s.generation + 1,false,[]⟩ else none

/-- A local timeout fences only this attempt. Keep the selector through the duplicate window. -/
def timeoutAttempt (s : History) (id : Nat) : History :=
  if s.resolved.contains id then s else
  let mark := fun (a : SdAttempt) => if a.attemptId == id then {a with expired := true} else a
  {s with rows := s.rows.map (fun (a,t) => (mark a,t)), retired := s.retired.map mark}

/-- Selector reclamation never shrinks a still-attributable request. -/
def History.members (s : History) : List SdAttempt := s.rows.map Prod.fst ++ s.retired

/-- A NACK or timeout is terminal. A late cleanup ACK also counts as resolved,
so the independent failure bit must be clear for every original member. -/
def History.complete (s : History) (id : Nat) : Bool :=
  s.members.all fun a => a.requestId != id || (!a.expired && s.resolved.contains a.attemptId)

/-- Restore completed requests across batches. The external active list supplies
older subscribed requests whose correlation history is already gone. -/
def History.users (s : History) : List (Nat × SdTarget) :=
  (s.members.filter (fun a => s.complete a.requestId)).map fun a => (a.requestId,a.key.target)

/-- ACKs are processed in wire order. Each step consults the full completion evidence,
including the results of earlier batches and intervening selector compactions. -/
def handleAcks (s : History) (now : Nat) (active : List (Nat × SdTarget)) :
    List SdObservation → History × List (Option SdTarget × Option SdTarget)
  | [] => (s,[])
  | .ack k :: rest =>
    let (next,e) := acceptSdAck s now (s.users ++ active) k
    let (final,es) := handleAcks next now active rest
    (final,e :: es)
  | .nack k :: rest =>
    let rows := s.rows.filter (fun a => now ≤ a.2)
    match sdAttribute k ⟨rows.map Prod.fst,active⟩ with
    | some a => handleAcks (timeoutAttempt s a.attemptId) now active rest
    | none => handleAcks s now active rest
  | .other :: rest => handleAcks s now active rest

/-- Use the checked reverse entry and its stored request for every application failure,
preserving caller refusal row order (Rows 1–4 before Row 5 `DeadlineExceeded` and Row 7
`Unavailable`). A bodyless error (`encoding = none`, `payload = none`) on a contract with an
optional failure slot emits an empty nonzero `RESPONSE 0x80` matching `reverseWire`. -/
def issueFailure (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (unreachableEndpoints : List Endpoint := [])
    (allowedEncodings : List Nat := defaultDirectEncodings) :
    Except UCode (Wire × Cache) := do
  if !m.valid || m.kind != .response then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some e := selected s m r.now | throw .notFound
  if e.draft.request.sink != some m.source || m.sink != some e.draft.request.source then
    throw .notFound
  let orig := e.draft.contract
  if orig != c || orig.address != m.source || orig.server != r.ctx.server then
    throw .outOfRange
  let some status := m.effectiveStatus | throw .outOfRange
  if status == .ok || (!orig.lossDeclared && m.trace.isSome) then throw .outOfRange
  let some w :=
    if m.encoding.isNone && m.payload.isNone && orig.failure.isSome then
      reverseWire orig e.draft.wire m
    else if m.encoding != (orig.failure.bind Slot.encoding) then none
    else match reverseWire orig e.draft.wire m with
      | none => none
      | some _ => failureWire (failurePolicy orig) e.draft.wire (encodeCode orig status)
          m.payload allowedEncodings
    | throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  if reverseClientAbsent s r e unreachableEndpoints then throw .unavailable
  return (w,store s { e with phase := .reverseOffer w })

/-- Admit the actual event once, before any copies or segments can escape. -/
def issueEvent (c : Contract) (s : Cache) (r : Runtime) (m : Message) (subs : List Uri)
    (table : InstanceTable) (p : SomeIpEventIdPolicy) (ready : Ready) (group : UInt16)
    (allowedEncodings : List Nat := defaultDirectEncodings) :
    Except UCode (Wire × DeliveryContext × Cache) := do
  if !m.valid then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some i := image c | throw .outOfRange
  if !instancePair table r.ctx.server i c.address.instanceId ||
      !eventImage p (c.address.resource == 0x8000) i.resource ||
      (!c.lossDeclared && (m.trace.isSome || m.token.isSome || m.permission.isSome)) ||
      !(slotEncodings c).all (fun n => n ≤ 65535 && allowedEncodings.contains n) then
    throw .outOfRange
  let (w,d,next) ← sendEventCtx c s r m subs
  if !readyFor ready ⟨c.server,i.service,i.instanceId,i.major,group⟩
      (c.kind == .notification) then throw .unavailable
  if !eventEligible p (c.eventSessions || m.bytes.length > c.maxBody) w then throw .outOfRange
  return (w,d,next)

end UPProtocol.Transport.SomeIp.Direct
