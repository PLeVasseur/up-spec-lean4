import UPProtocol.Spec.Execution

/-!
# Walk the execution traces

## Main definitions
Each section starts with a small deployment. Change a clock, event order or policy
and re-run the file to inspect a boundary. All checks use the executable layer.

## up-spec References
* up-l2/api.adoc:303-538 and up-l2/execution/notifications-abandonment-and-timers.adoc
* up-l2/api.adoc:731-733 `dsn~communication-layer-rpc-client-terminal-event~2` (first qualifying
  terminal event, delivery at `t = D`) and up-l2/api.adoc:819-821
  `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2` (`DeadlineExceeded` strictly
  after `D` or on a failed required deadline-clock read)
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc and up-l2/dispatchers/README.adoc
* up-l3/usubscription/v3/README.adoc and up-l3/usubscription/v4/overview-and-subscriber.adoc
* up-l3/udiscovery/v3/{service,client}.adoc and up-l3/utwin/v2/README.adoc
-/

namespace UPProtocol.Execution.Examples

private def client : Uri := ⟨"a", 5, 1, 1, 0⟩
private def method : Uri := ⟨"b", 7, 1, 1, 1⟩
private def topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
private def uuid (ms : Nat) : Id :=
  ⟨(ms * 65536 + 28672).toUInt64, 9223372036854775808⟩

namespace Calls
open Rpc

private def call : Invocation :=
  { method, source := client, micros := 1, payload := some [42] }

private def valid (i : Invocation) : Bool :=
  match prepare 0 100 i with
  | .ok _ => true
  | .error _ => false

#guard valid call
#guard valid { call with micros := 4294967295000, priority := some .cs6 }
#guard !valid { call with micros := 4294967295001 }
#guard !valid { call with micros := -1 }
#guard !valid { call with micros := 0 }
#guard !valid { call with priority := some .cs3 }
#guard !valid { call with source := method }
#guard !valid { call with method := { method with instanceId := 65535 } }

private def setup : List (Nat × Event) :=
  [(100, .register method .empty), (100, .invoke false call),
   (100, .act false 0 (.submit .ok)), (100, .receive 0), (100, .dispatch 0),
   (100, .unregister), (100, .complete (.success []) .ok)]
private def delivery (es : List (Nat × Event)) : Option Delivery :=
  ((run es).slots false).bind Slot.observed

#guard (run setup).traffic.map Request.ttl = [1]
#guard (run setup).traffic.map Request.payload = [some [42]]
#guard (run setup).replies.map Response.priority = [.cs4]
#guard delivery (setup ++ [(101, .deliver false 0 1), (120, .act false 0 .observe)]) =
  some ⟨0, some [], none, none, none⟩
#guard delivery (setup ++ [(102, .deliver false 0 1), (103, .act false 0 .observe)]) =
  some (Delivery.ofUCode .deadlineExceeded)
#guard delivery (setup ++ [(99, .deliver false 0 1), (101, .act false 0 .observe)]) = none
#guard (run (setup ++ [(101, .dispatch 0)])).refusals = [.notFound]
#guard (run (setup.take 5 ++ [(100, .dispatch 0)])).refusals = [.resourceExhausted]
#guard (run (setup.take 6 ++ [(100, .complete (.success []) .unavailable)])).replies = []

-- Late transport receipt is rejected with DeadlineExceeded before handler dispatch.
#guard (run [(100, .register method .record), (100, .invoke false call),
  (100, .act false 0 (.submit .ok)), (102, .receive 0), (102, .dispatch 0)]).dispatched = []

private def failedSend : List (Nat × Event) :=
  [(0, .invoke false call), (0, .act false 0 (.submit .unavailable)),
   (10, .act false 0 .poll), (11, .act false 0 .observe)]
#guard (run failedSend).traffic = []
#guard delivery failedSend = some (Delivery.ofUCode .unavailable)
#guard (run [(0, .invoke true { call with micros := 0 }),
  (0, .act true 0 (.submit .ok))]).traffic = []
#guard (run [(0, .invoke true call), (0, .act true 0 (.abandon {})),
  (0, .act true 0 (.submit .ok))]).traffic = []

-- Stale timer fired at t = 1 (within TTL 1) does not expire slot false; past D (t = 2),
-- any action including abandon closes the call with DeadlineExceeded.
private def two : List (Nat × Event) :=
  [(0, .invoke false call), (0, .invoke true call), (0, .act false 0 .notify),
   (0, .act true 1 (.register 9)), (0, .act false 0 (.register 8)),
   (0, .act false 0 (.arm 1)), (0, .act false 0 (.register 7)),
   (1, .act false 0 (.fire 1))]
#guard ((run two).slots false).map Slot.wakes = some [8]
-- A pending registration for 42 followed by a runtime submit failure wakes 42.
private def pending42 : List (Nat × Event) :=
  [(0, .invoke false call), (0, .act false 0 (.register 42))]
#guard ((run (pending42 ++ [(0, .act false 0 (.submit .unavailable))])).slots false).map
  Slot.wakes = some [42]
#guard ((run (pending42 ++ [(0, .act false 0 (.submit .unavailable))])).slots false).bind
  Slot.reg = none
#guard ((run two).slots false).bind Slot.outcome = none
#guard ((run two).slots true).bind Slot.reg = some ⟨1, 9, true⟩
#guard (run (two ++ [(1, .act true 1 .lose), (1, .invoke true call)])).refusals =
  [.resourceExhausted]
-- Abandon strictly past D commits DeadlineExceeded and separates handle disposal.
#guard ((run (two ++ [(2, .act false 0 (.abandon {}))])).slots false).bind Slot.outcome =
  some (.delivered (Delivery.ofUCode .deadlineExceeded))

private def slow : Pass := { ready := [.request, .result], waiting := [.result] }
private def cleanup : List (Nat × Event) :=
  setup ++ [(100, .act false 0 (.abandon slow)),
    (101, .act false 0 (.cleanup { ready := [.result, .request] })),
    (102, .act false 0 (.cleanup { ready := [.callback] }))]
#guard ((run cleanup).slots false).map Slot.released = some [.request, .result, .callback]
#guard (run cleanup).dispatched = [0]
#guard ((run (cleanup ++ [(102, .invoke false call), (103, .act false 0 .poll)])).slots false
  ).bind Slot.outcome = none

#guard !valid { call with method := { method with instanceId := 0 } }
#guard valid { call with method := { method with service := 0 } }
#guard delivery (setup ++ [(102, .act false 0 .peerDeath), (103, .act false 0 .observe)]) =
  some (Delivery.ofUCode .deadlineExceeded)
#guard delivery (setup ++ [(101, .act false 0 .peerDeath), (102, .act false 0 .observe)]) =
  some (Delivery.ofUCode .unavailable)
private def dropped := run (setup ++ [(101, .deliver false 0 1),
  (102, .act false 0 (.abandon slow)), (103, .act false 0 .observe),
  (104, .act false 0 (.cleanup { ready := [.result, .callback] }))])
#guard (dropped.slots false).bind Slot.observed = none
#guard (dropped.slots false).map available = some true
#guard ((run (setup ++ [(100, .act false 0 .poll)])).slots false).bind Slot.reg =
  some ⟨1, 0, true⟩
private def reversed : Response :=
  { id := 1, reqid := 0, source := method, sink := client, ttl := 1, priority := .cs4
    code := some (RawCode.ofUCode .unavailable), body := some [18, 1, 120, 8, 14]
    parsed := some { code := RawCode.ofUCode .unavailable, message := some "x" }
    arrival := .terminal }
#guard (consume reversed).details = reversed.parsed
#guard (consume { reversed with code := some (RawCode.ofUCode .internal) }).details = none
#guard (consume { reversed with code := some (RawCode.ofUCode .internal) }).mismatchedDetails =
  reversed.parsed
-- Unrecognized signed 32-bit wire codes (17, -1) reach caller verbatim.
#guard (consume { reversed with code := some 17 }).code = 17
#guard (consume { reversed with code := some (-1) }).code = -1

private def armed := run (setup ++ [(100, .act false 0 (.register 9)),
  (100, .act false 0 (.register 10)), (101, .deliver false 0 1)])
#guard (armed.slots false).map Slot.wakes = some [10]
-- Refused/unprotected responses NEVER populate advisory; admitted `.advisory k`
-- survives later ordinary refusals in `timeoutReason`.
private def protectedCall := run [(0, .invoke false { call with protectedRoute := true }),
  (0, .act false 0 (.submit .ok)),
  (0, .act false 0 (.response { reversed with arrival := .advisory 4 })),
  (1, .act false 0 (.response { reversed with
    code := none, arrival := .refused .unauthenticated })),
  (2, .act false 0 .poll)]
#guard (protectedCall.slots false).map timeoutReason = some (.advisory 4)
#guard (protectedCall.slots false).map Slot.refused = some 1

end Calls

namespace Routes
open Streamer

private def route : Route :=
  { id := 3, source := client, encoding := some (9, [65535]), slots := 1 }
private def frame : Frame :=
  { id := uuid 10, kind := .request, source := client, sink := some method, ttl := 2 }
private def take (f : Frame) : Input :=
  { event := .receiveFrame (.message f) .available .worker, wall := some 12 }
private def wait : Input := { event := .receiveFrame (.message frame) .full .worker }
private def refuse : Input := take { frame with payload := .serialized 1 [] }
private def closed : Input := { event := .close (.tripped 7) }
private def start : Input := { event := .start 0, wall := some 12 }
private def done : Input := { event := .finish 0 .success }
private def reverseFailed : Reverse := { submit := .unavailable }

#guard checkPayload route (.serialized 65535 [0]) = none
#guard checkPayload route (.serialized 65534 [0]) = some (.encoding 9)
#guard checkPayload route (.native 1 4 4 9) = some .native
#guard checkPayload { route with ingress := .slot, names := [1] } (.native 1 4 4 9) = none
#guard limits route { frame with kind := .unspecified } = some .envelope
#guard limits { route with maxToken := 0 } { frame with token := some [1] } = some .token
#guard limits { route with maxPayload := 0 } { frame with payload := .serialized 65535 [1] } =
  some .payload
#guard faithful route frame (transfer route frame)
#guard !faithful route frame { transfer route frame with copies := 2 }
#guard !faithful route frame { transfer route frame with decoded := true }
#guard !faithful route frame { transfer route frame with frame := { frame with protection := 7 } }
#guard expiry frame (some 12) = none
#guard expiry frame (some 13) = some .expired
#guard expiry frame none = some .clock
#guard expiry { frame with ttl := 0 } none = none
-- Unreadable clock beats closed gate and encoding filter.
#guard refusal route true none frame = some .clock
#guard refusal route false none { frame with payload := .serialized 1 [1] } = some .clock
#guard (run route [take frame, start, done, closed]).journal 0 =
  some (.forwarded (transfer route frame))
#guard rpc ((run route [refuse]).journal 0) = some .sent
#guard rpc ((run route [{ refuse with reverse := reverseFailed }]).journal 0) = some .failed
#guard rpc ((run route [{ refuse with reverse := { enabled := false } }]).journal 0) =
  some .skipped
-- An unmatched source touches no route.
private def foreign := { frame with source := { client with host := "c" } }
#guard (run route [closed, take foreign]).journal 0 = none
#guard (run route [closed, take foreign]).next = 0
#guard (run route [take foreign]).occupied = []
#guard (ingest ⟨[(route, {})], 0, 0, []⟩ foreign .available (some 0) .worker {}).unreserved = 1
#guard (ingest ⟨[(route, {})], 0, 0, []⟩ foreign .available (some 0) .worker {}).unsentRpc = 1
#guard ((ingest ⟨[(route, {})], 0, 0, []⟩ foreign .available (some 0) .worker {}).routes.map
  (·.2.next)) = [0]
#guard ((ingest ⟨[(route, {}), ({ route with id := 4, source := topic }, {})], 0, 0, []⟩ frame
  .available (some 0) .worker {}).routes.map (·.2.next)) = [1, 0]
#guard (run route [wait, wait]).parked = [0]
#guard (run { route with overflow := .oldest } [wait, wait]).parked = [1]
#guard counter (run { route with overflow := .oldest } [wait, wait]) .full = 1
-- Eviction victim classified under full precedence (expired/clock/gated/full).
private def early : Frame := { frame with id := uuid 0, ttl := 1 }
private def late : Frame := { frame with id := uuid 4, ttl := 100 }
private def evicted := run { route with overflow := .oldest }
  [{ event := .receiveFrame (.message early) .full .worker, wall := some 0 },
   { event := .receiveFrame (.message late) .full .worker, wall := some 4 }]
#guard counter evicted .expired = 1 && counter evicted .full = 0
private def victimStatus : Option UCode :=
  match evicted.journal 0 with
  | some (.discarded l) => (l.rpc.bind (·.generated)).map (·.status)
  | _ => none
#guard victimStatus = some .deadlineExceeded
#guard (run route [wait, closed]).parked = [0]
#guard (run route [wait, closed, { event := .drain 0 }, { event := .release 0 },
  { event := .release 0 }]).released = [0]
-- Open-route drain drops expired parked ticket as expired.
#guard (run route [wait, { event := .drain 0, wall := some 14 }]).parked = []
#guard (run route [closed, { event := .close .disabled }]).causes = [.tripped 7, .disabled]
#guard failed { route with eligible := [] } .unavailable true 1 = .refuse (.failed .unavailable)
#guard failed route .invalidArgument true 1 = .refuse (.failed .invalidArgument)
#guard failed route .unavailable false 1 = .refuse (.failed .unavailable)
#guard (run route [take frame, start, { event := .finish 0 .ackLost },
  start, done]).physical = [0, 0]

private def pub : Frame := { frame with kind := .publish, source := topic, sink := none }
private def targeted := { pub with sink := some ⟨"car", 65535, 65535, 255, 65535⟩ }
#guard envelope targeted
#guard !envelope { pub with status := some (RawCode.ofUCode .ok) }
#guard !envelope { pub with trace := some "broken" }
#guard !envelope { pub with kind := .notification, sink := some client, permission := some 1 }
#guard !envelope { frame with kind := .response, source := method, sink := some client,
                                reqid := some frame.id, token := some [] }
#guard rpc ((run route [take { frame with id := ⟨0, 0⟩ }]).journal 0) = some .skipped
-- Timely-started submit returning `.success` is ALWAYS final (zero loss, zero violation).
#guard (run route [take frame, start, { done with wall := some 14 }]).physical = [0]
#guard (run route [take frame, start, { done with wall := some 14 }]).violations = []
#guard (run route [take frame, start, { done with wall := some 14 }]).busy = none
#guard (run { route with capacity := 1 } [take frame, take frame, take frame]).next = 1
#guard (run { route with capacity := 1 } [refuse, take frame]).next = 1
#guard (run { route with capacity := 1 } [refuse, { event := .release 0 }, take frame]).next = 2

private def collision : Frame :=
  { frame with claimed := true
               metadata := { raw := [1, 0, 0, 0], sameMeaning := false, changed := true,
                             conversion := some [0, 0, 0, 1] } }
#guard limits route collision = none
#guard (transfer route collision).metadata = [0, 0, 0, 1]
#guard !(transfer route collision).claimed
#guard !(transfer route collision).rebuilt
#guard (transfer { route with outputLayout := 2 } frame).rebuilt
#guard !(transfer { route with outputLayout := 2 } frame).converted
#guard limits route { frame with metadata := { update := true } } = some .metadata
#guard checkPayload { route with ingress := .slot, names := [1], nativePath := .invalid }
  (.native 1 4 4 9) = some .native
#guard (transfer { route with nativePath := .sourceAccess }
  { frame with payload := .native 1 4 4 9 }).readPath = some .sourceAccess

private def multi := shared { route with capacity := 1 } route {} {} 2 1
  [(true, take frame), (true, take frame), (true, start), (false, take frame)]
#guard multi.left.occupied = [0] && multi.right.occupied = [0]
#guard multi.spentLeft = 2 && multi.spentRight = 1
#guard (run { route with source := topic } [take targeted, start, done]).physical = [0]
#guard (run { route with source := topic }
  [take { pub with trace := some "broken" }, start, done]).physical = []
#guard (run route [take { frame with id := ⟨0, 0⟩ }]).attemptsLog = []
private def badFormat := run route [take frame, start,
  { event := .finish 0 (.failure .invalidArgument) }]
#guard counter badFormat (.failed .unknown) = 1
#guard match badFormat.journal 0 with
  | some (.discarded d) =>
    (d.rpc.bind Report.generated).map ErrorReply.status == some .invalidArgument
  | _ => false

end Routes

namespace Directory
open Subscription

private def v3 : Policy := { version := .v3 }
private def dflt : Policy := {}
private def started : List Event := [.join 1 {}, .reply 0 (Reply.ok dflt .active)]
private def renew : List Event := started ++ [.leave 1, .join 2 {}, .join 3 {}]
private def delayed : List Event := [.join 1 {}, .tick 300001, .timer 0, .queue 0]
private def newLease : Options := { expiry := some 1000, period := some 50 }

#guard (run {} [.join 1 {}, .join 2 {}]).next = 1
#guard (run {} renew).next = 4
-- Single current start (id 3); superseded start 2 neither decides status nor retries.
#guard (run {} (renew ++ [.tick 300000, .timer 3, .reply 3 (Reply.ok dflt .active)])).read 3 =
  .active
#guard (run {} (renew ++ [.reply 2 (Reply.ok dflt .active)])).read 3 = .pending
#guard (run {} (delayed ++ [.leave 1, .retry 0])).next = 2
#guard (run {} (delayed ++ [.reset 0, .retry 0])).calls = []
#guard (run { v3 with v3Timeout := 1 } [.join 1 {}]).calls.map Call.due = [300000]
#guard (run { v3 with v3Timeout := 400000 } delayed).calls.map Call.phase = [.live]
#guard (run {} [.join 1 {}, .reply 0 .failure, .recover]).next = 2
#guard (run v3 [.join 1 {}, .reply 0 .failure, .recover]).next = 1
#guard (run {} [.join 1 {}, .reply 0 (Reply.ok dflt .pending)]).remotePending
#guard (run {} [.join 1 {}, .reply 0 (.success none (some dflt.topic))]).log.getLast? =
  some .protocolError
#guard (run {} [.leave 9]).log = [.ok]
#guard (run {} (started ++ [.join 1 newLease, .restart, .fetch])).log.getLast? =
  some (.fetched [⟨dflt.topic, ⟨1, newLease⟩, .active⟩])
#guard (run {} (started ++ [.tick 1001, .join 1 newLease])).read 1 = .active
#guard (run {} (started ++ [.tick 1001, .join 1 newLease])).log.getLast? =
  some (.error .invalidArgument)
-- Last v4 holder expiring with pending start sends ONE stop.
#guard sends (run {} [.join 1 newLease, .tick 1001]) = [(.start, 0), (.stop, 1)]
-- 100 ms holder then 10 ms holder; start 1 supersedes start 0.
private def slowOpts : Options := { period := some 100 }
private def fastOpts : Options := { period := some 10 }
#guard (run {} [.join 1 slowOpts, .join 2 fastOpts, .peer 1, .peer 0]).peer = some fastOpts
#guard ((run {} [.join 1 slowOpts, .join 2 fastOpts, .tick 300001, .timer 1, .queue 1,
  .retry 1]).calls.head?.map Call.options) = some fastOpts
-- Ordered peer ignores delayed older stop even across reset.
#guard (run {} [.join 1 {}, .leave 1, .join 1 {}, .peer 2,
  .reply 2 (Reply.ok dflt .active), .peer 1]).peer = some {}
#guard (run {} [.join 1 {}, .leave 1, .reset 0, .join 2 {}, .peer 2,
  .reply 2 (Reply.ok dflt .active), .peer 1]).peer = some {}
#guard (run {} [.join 1 {}, .leave 1, .peer 1, .peer 0]).peer = none
#guard (run {} [.join 1 {}, .leave 1, .peer 0, .peer 1]).peer = none
#guard (run v3 [.join 1 {}, .leave 1]).log.contains
  (.update ⟨v3.topic, { client := 1 }, .off⟩)
#guard (run {} (started ++ [.join 1 newLease, .join 2 {}, .sample, .tick 1, .sample])
  ).log.reverse.take 3 = [.sampled 2, .sampled 1, .sampled 2]
#guard validTopic .v4 { topic with instanceId := 65535 }
#guard !validTopic .v3 { topic with instanceId := 65535 }
#guard (relay .v3 "a" 65535 2 topic .start {}).isNone
#guard (relay .v4 "a" 1 65535 topic .stop {}).isNone
#guard (fields .v3 topic .start newLease).map Prod.fst = [1, 3]
#guard (fields .v4 topic .start newLease).map Prod.fst = [1, 2, 3]
#guard (fields .v4 topic .stop newLease).map Prod.fst = [1]
#guard (relay .v3 "a" 1 2 topic .stop {}).map Relay.bytes =
  some [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2]
#guard ((run {} [.join 1 {}]).calls.filterMap (encodeCall { peerInstance := 2 })).map Relay.sink =
  [⟨"b", 0, 2, 4, 1⟩]
#guard (relay .v4 "a" 1 2 topic .start { period := some 50 }).map Relay.bytes =
  some [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 24, 50]
#guard statusBytes .v3 .active = [10, 2, 8, 2]
#guard statusBytes .v4 .active = [16, 3]
#guard decode .v4 (some 9) = none

#guard !validTopic .v4 { topic with instanceId := 0 }
#guard (relay .v4 "a" 0 1 topic .start {}).isNone
#guard (relay .v3 "a" 1 0 topic .start {}).isNone
#guard (relay .v3 "a" 1 2 topic .start { period := some 0 }).map Relay.bytes =
  some [10, 13, 10, 1, 98, 16, 7, 24, 1, 32, 1, 40, 128, 128, 2, 26, 2, 24, 0]
#guard v3Fields ⟨{ period := some 50 }, [[8, 1]]⟩ = [(3, [26, 6, 18, 2, 8, 1, 24, 50])]
private def past := [Event.tick 6, .join 1 { expiry := some 5 }, .fetch]
#guard (run v3 past).log.getLast? = some (.fetched [])
#guard (run v3 past).next = 0
#guard (run v3 ([.join 1 {}] ++ past)).holders = []
private def stale := [Event.join 1 {}, .peer 0, .reply 0 (Reply.ok dflt .active), .leave 1,
  .join 2 { expiry := some 5 }, .tick 6, .peer 2]
#guard (run { indefinite := false } stale).peer = some {}
#guard (run { indefinite := false } stale).log.getLast? = some (.rejected 2 .invalidArgument)
#guard (run { indefinite := false } (stale ++ [.peer 1])).peer = none
private def paced : Options := { period := some 100 }
private def repeatJoin := run {} [.join 1 paced, .reply 0 (Reply.ok dflt .active), .sample,
  .tick 1, .join 1 paced, .sample]
#guard repeatJoin.log.count (.sampled 1) = 1
#guard repeatJoin.log.count (.publish ⟨dflt.topic, ⟨1, paced⟩, .active⟩) = 1
#guard (run {} [.watch 1, .unwatch 1, .join 1 {},
  .query (.v4 { topic := some topic, subscriber := some 2 })]).log.getLast? = some (.fetched [])
-- Versioned query shapes and topic validation.
private def v3Policy : Policy := { version := .v3 }
private def wildMajor : Uri := { v3Policy.topic with major := 255 }
#guard (run v3Policy [.join 1 {}, .query (.v3 (.topic wildMajor))]).log.getLast? =
  some (.error .invalidArgument)
#guard ((run v3Policy [.join 1 {}, .query (.v3 (.topic v3Policy.topic))]).log.getLast?.any
  fun o => match o with | .fetched rows => rows.length == 1 | _ => false)
#guard (run v3Policy [.join 1 {}, .query (.v3 (.subscriber 1))]).log.getLast?.any
  fun o => match o with | .fetched rows => rows.length == 1 | _ => false
#guard (run v3Policy [.query (.v4 {})]).log.getLast? = some (.error .invalidArgument)
#guard (run {} [.query (.v3 (.subscriber 1))]).log.getLast? = some (.error .invalidArgument)
#guard (run {} [.join 1 {}, .query (.v4 { topic := some { topic with major := 255 } })]).log
  |>.getLast? |>.any fun o => match o with | .fetched rows => rows.isEmpty | _ => false
private def wildDefault : Uri := { dflt.topic with major := 255 }
#guard (run {} [.join 1 {}, .query (.v4 { topic := some wildDefault })])
  |>.log.getLast? |>.any fun o => match o with | .fetched rows => rows.length == 1 | _ => false
#guard (run { v3Policy with topic := wildMajor } [.watch 1]).log = [.error .invalidArgument]
#guard (run { v3Policy with topic := wildMajor } [.unwatch 1]).log = [.error .invalidArgument]
#guard (run v3Policy [.watch 1]).observers = [1]
-- Invalid remote endpoints cannot emit logical sends or mutate peer.
private def zeroPeer : Policy := { peerInstance := 0, localInstance := 0 }
#guard wireSends (run {} [.join 1 {}]) = [0] && sends (run {} [.join 1 {}]) = [(.start, 0)]
#guard sends (run zeroPeer [.join 1 {}]) = []
#guard wireSends (run zeroPeer [.join 1 {}]) = []
#guard (run zeroPeer [.join 1 {}, .peer 0]).peer = none
#guard (dflt.activate matches .ok _) && (zeroPeer.activate matches .error .invalidArgument)

#guard (run {} [.join 1 {}, .reply 0 (.success (some 4) (some dflt.topic)), .recover]).next = 1
#guard (run {} [.join 1 {}, .leave 1, .join 2 {}, .reply 0 (Reply.ok dflt .active)]).read 2 =
  .pending
#guard (run {} [.watch 1, .join 1 {}, .reset 0]).log.reverse.take 3 =
  [.ok, .observe 1 ⟨dflt.topic, { client := 1 }, .off⟩,
    .notify ⟨dflt.topic, { client := 1 }, .off⟩]
#guard (run {} [.join 1 {}, .reset 3]).read 1 = .pending

end Directory

namespace Search
open Discovery

private def query : Query := ⟨.find, some ⟨"*", 7, 65535, 255, 0⟩, true, true, 1, 500, [], false⟩
private def localHit : Entry := fromParent 0 0 500 (.service method) .localAuth
private def localSearch := start query 0 [localHit] false
private def complete := visit localSearch 499 (.root [localHit])
private def record : Topic :=
  ⟨topic, 32768, "Speed", "SpeedV1", ["front"], some 1, 4294967295⟩
private def record2 : Topic :=
  ⟨{ topic with resource := 32769 }, 32769, "Accel", "AccelV1", ["front"], some 1, 0⟩
private def writer : Writer := ⟨7, ["b"], true, false⟩
private def other : Row := ⟨8, record, 10, none⟩
private def sync : Sync := ⟨7, topic⟩

#guard stub query = none
#guard stub { query with pattern := some method } = some .invalidArgument
#guard (start { query with pattern := some method } 0 [] false).complete
#guard stub { query with pattern := some { method with service := 65535 } } =
  some .invalidArgument
#guard stub { query with pattern := none } = some .invalidArgument
#guard (visit localSearch 1 (.finish (fun _ => none))).result = none
#guard remaining complete = 1
-- Half-open validity `[received, untilMs)` — fresh at 499, expired at 500!
#guard (visit complete 499 (.finish (fun _ => none))).result = some (.data [.service method])
#guard (visit complete 500 (.finish (fun _ => none))).result = some (.error .notFound)
#guard (visit localSearch 501 (.finish (fun _ => none))).result = some (.error .deadlineExceeded)
#guard !fresh 99 (fromParent 0 100 1 (.topic record))
#guard fresh 4294967294999 (fromParent 0 10 0 (.topic record))
#guard !fresh 4294967295000 (fromParent 0 10 0 (.topic record))
#guard produced 500 500
#guard (replicate true writer 10 (some 1) [record] [other]).2.length = 2
#guard (replicate true writer 10 (some 0) [record] [other]).2 = [other]
#guard (replicate true writer 10 (some 0) [record] [⟨7, record, 0, none⟩, other]).2 = [other]
#guard (replicate true { writer with directChild := false } 10 none [record] []).1.toOption =
  none
#guard (reexport 1001 ⟨7, record, 0, some 2000⟩).isNone
-- Genuine wildcard query (`resource = 65535`) matching TWO valid
-- topics (`32768` and `32769`) routed through `select` + `resolveWith`.
private def topicsQuery : Query :=
  { query with method := .topics, pattern := some { topic with resource := 65535 } }
private def shortRow : Entry :=
  ⟨.topic { record with ttl := 1 }, 0, some 1000, some 1000, .parentFresh, 0, 0, 0⟩
private def foreverRow : Entry :=
  ⟨.topic record2, 0, none, none, .parentFresh, 0, 0, 0⟩
#guard resolveWith (fun _ => none) topicsQuery 101
  (select topicsQuery 101 [shortRow, foreverRow]) 100 = .error .unavailable
#guard (match resolveWith
    (fun e => some { e with untilMs := some 6101, metadataUntil := some 6101 })
    topicsQuery 101 (select topicsQuery 101 [shortRow, foreverRow]) 100 with
  | .data xs => xs.map Item.key == [shortRow.key, foreverRow.key]
  | .error _ => false)
-- Reconciliation with explicit full-scope assurance & response origin.
#guard (resync true sync 8 { next := fun _ => 9 } (.success [record] true 8 none)).upward.length = 1
#guard (resync false sync 8 { next := fun _ => 9 } (.success [record] true 8 none)).upward = []
#guard (resync true sync 8 { rows := [other] } (.failure .notFound true)).rows = [other]
#guard !valid { query with pattern := some { method with instanceId := 0 } }
#guard stub { query with method := .topics, pattern := some topic } = none
#guard !Topic.valid { record with id := 9 }
#guard Topic.valid { record with permission := none }
#guard record != { record with resources := [] }
#guard { record with permission := none } != { record with permission := some 0 }
#guard (replicate true writer 0 none [{ record with ttl := 1 }] []).2.filter (current 1000) = []
#guard (replicate true writer 0 none [{ record with uri := { topic with instanceId := 0 } }]
  []).1.toOption = none
private def one := resync false sync 8 {} (.success [record] true 8 none)
private def both := resync false { sync with child := 8 } 8 one (.success [record] true 8 none)
#guard both.rows.map Row.child = [8, 7]
#guard both.upward.length = 1
#guard outbound localSearch = some 500
#guard outbound { localSearch with now := 500 } = none

end Search

namespace Cache
open Twin

private def a : Publication := { topic, id := uuid 12, data := some (7, [42]) }
private def b : Publication := { topic, id := uuid 11, data := some (7, []) }
private def wrong : Publication := { b with topic := { topic with resource := 32769 } }
private def peer : Peer := ⟨"b", [topic], receive empty a⟩
private def access : Access := ⟨"a", [topic], 12, false, some peer⟩
private def localOnly : Access := { access with peer := none }
private def arrivals : List Event := [.ingress a, .ingress b, .egress a]

#guard arrivals.foldl (step [topic]) empty topic = some b
#guard arrivals.foldl (step []) empty topic = none
#guard (arrivals ++ [Event.evict topic]).foldl (step [topic]) empty topic = none
#guard (arrivals ++ [Event.restart, Event.restore [a]]).foldl (step [topic]) empty topic = some a
#guard (get access (receive empty b) topic).message = some a
#guard (get localOnly (receive empty b) topic).status.code = .notFound
#guard (get { localOnly with useStale := true } (receive empty b) topic).message = some b
#guard (get localOnly (fun _ => some wrong) topic).message = none
#guard (get { access with peer := some { peer with device := "c" } } empty topic).message = none
#guard (get { access with peer := some { peer with permitted := [] } } empty topic).message = none
#guard (get { access with permitted := [] } empty topic).status.code = .permissionDenied
#guard (consume (get localOnly empty topic)).toOption = none
#guard (batch true access empty [topic, topic]).toOption.map List.length = some 1
#guard (batch true access empty []).toOption = none
#guard ((batch false access empty [topic, topic]).toOption.map List.length) = some 2
-- Any invalid URI (method, wildcard, zero instance) rejects the whole batch.
#guard (batch true access (receive empty a) [topic, method]).toOption = none
#guard (batch false access empty [{ topic with major := 255 }]).toOption = none
#guard (batch true access empty [{ topic with instanceId := 0 }]).toOption = none
#guard decode (encode [get access empty topic]) = some [get access empty topic]
#guard (get { access with staleBefore := 100 } empty topic).message = some a
#guard fromFields a none (some []) = none
#guard fromFields a (some 7) none = none
#guard step [topic] empty (.restore [{ a with id := ⟨0, 0⟩ }]) topic = none
#guard (get access (fun _ => some { a with id := ⟨0, 0⟩ }) topic).message = some a
#guard match consume ⟨topic, { code := .ok }, none⟩ with
  | .error .malformed => true
  | _ => false
#guard (findResult topic [get access empty wrong.topic, get access empty topic]).toOption = some a
private def fixture : Publication :=
  { topic := { topic with host := "hub" }, id := uuid 0, data := some (7, []) }
private def fixtureAccess := { localOnly with permitted := [fixture.topic], staleBefore := 0 }

#guard bytes [get fixtureAccess (receive empty fixture) fixture.topic] =
  [18,72,10,15,10,3,104,117,98,16,7,24,1,32,1,40,128,128,2,
   18,2,8,0,26,49,10,45,10,18,9,0,112,0,0,0,0,0,0,17,0,0,0,0,0,0,0,128,
   16,1,26,15,10,3,104,117,98,16,7,24,1,32,1,40,128,128,2,40,2,48,0,96,7,18,0]

#guard match consume ⟨topic, { code := .ok }, some wrong⟩ with
  | .error .malformed => true
  | _ => false
#guard match consume (get localOnly empty topic) with
  | .error (.remote s) => s.code == .notFound
  | _ => false

end Cache

section UpwardDiscovery
--  (`dsn~dispatcher-rpc-error-commstatus-permission-denied~3`,
-- `dsn~dispatcher-rpc-error-commstatus-internal~3`): route-only authorization denial maps to
-- `PermissionDenied`, and unmapped send failures (`OutOfRange`) map to `Internal`.
#guard Streamer.code .routeUnauthorized == .permissionDenied
#guard Streamer.code (.failed .outOfRange) == .internal
#guard Streamer.code (.failed .unknown) == .unknown

--  (`def~discovery-upward-candidate-set~1`,
-- `dsn~discovery-upward-replication-branch-winner~1`,
-- `dsn~discovery-reconciliation-snapshot-branch-winners~1`,
-- `dsn~discovery-upward-replication-last-winner-removed~1`):
-- G1 (rank 2 grantee, prio 0) beats G2 (rank 2 grantee, prio 1) and uLDS (rank 3 child);
-- once G1, G2, and uLDS are removed, a surviving uCDS parent cache still serves locally
-- while upwardWinner is `none` and removal is scheduled!
private def upTopic : Uri := ⟨"ecu1", 0x8123, 1, 2, 0x8000⟩
private def upRec (perm : UInt32) : Discovery.Topic :=
  ⟨upTopic, 0x8000, "A", "Msg", [], some perm, 60⟩
private def upG1 : Discovery.Entry :=
  ⟨.topic (upRec 3), 0, none, none, .directGrantee, 0, 0, 1⟩
private def upG2 : Discovery.Entry :=
  ⟨.topic (upRec 1), 0, none, none, .directGrantee, 0, 1, 2⟩
private def upChild : Discovery.Entry :=
  ⟨.topic (upRec 1), 0, none, none, .childReplicated, 0, 0, 7⟩
private def upParentCache : Discovery.Entry :=
  ⟨.topic (upRec 1), 0, some 5000, some 5000, .parentCached, 0, 0, 99⟩
private def upQ : Discovery.Query := ⟨.topics, some upTopic, false, true, 3, 1000, [], false⟩

#guard Discovery.upwardWinner 100 upTopic [upParentCache, upChild, upG2, upG1] == some upG1
#guard Discovery.upwardWinner 100 upTopic [upParentCache, upChild, upG2] == some upG2
#guard Discovery.upwardWinner 100 upTopic [upParentCache, upChild] == some upChild
#guard Discovery.upwardWinner 100 upTopic [upParentCache] == none
#guard Discovery.reconciliationSnapshot upQ 100 [upParentCache] == []
#guard (Discovery.select upQ 100 [upParentCache]).length == 1
#guard Discovery.upwardRemovalNeeded [upTopic] 100 [upParentCache] == [upTopic]
end UpwardDiscovery

section ReconciliationScoping
--  (`dsn~discovery-query-evaluation-order~2`,
-- `dsn~discovery-reconciliation-snapshot-branch-winners~1`,
-- `dsn~discovery-getservicetopics-wildcard-support~3`): uDDS holds a surviving parent-cached A
-- and a live branch-owned B on one wildcard pattern. An ordinary query returns `[A, B]`; the
-- child-recognized reconciliation read scopes stage 3 to ranks 1–3 and returns only `[B]`, and
-- with A alone it answers `NotFound`.
private def recTopicB : Uri := ⟨"ecu1", 0x8123, 1, 2, 0x8001⟩
private def recRecB : Discovery.Topic := ⟨recTopicB, 0x8001, "B", "Msg", [], some 1, 60⟩
private def recB : Discovery.Entry := ⟨.topic recRecB, 0, none, none, .childReplicated, 0, 0, 7⟩
private def recWild : Uri := ⟨"ecu1", 0x8123, 1, 2, 0xFFFF⟩
private def recQ : Discovery.Query := ⟨.topics, some recWild, false, true, 3, 1000, [], false⟩
private def itemKeys : Discovery.Result → List Uri
  | .data xs => xs.map Discovery.Item.key
  | .error _ => []
#guard itemKeys (Discovery.resolve recQ 100 (Discovery.select recQ 100 [upParentCache, recB])) ==
  [upTopic, recTopicB]
#guard itemKeys (Discovery.reconciliationResolve recQ 100 [upParentCache, recB]) == [recTopicB]
#guard Discovery.reconciliationResolve recQ 100 [upParentCache] == .error .notFound
#guard Discovery.resolve recQ 100 (Discovery.select recQ 100 [upParentCache]) != .error .notFound
end ReconciliationScoping

section ReconciliationPrecedence
-- Recognized parent reconciliation read with either `recursive` value versus an ordinary
-- recursive wildcard query (`dsn~discovery-query-evaluation-order~2`,
-- `dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
-- `dsn~discovery-recursive-async~5`, `dsn~discovery-reconciliation-snapshot-branch-winners~1`).
private def rpWild : Uri := ⟨"*", 0x8123, 1, 2, 0xFFFF⟩
private def rpRecFalse : Discovery.Query := ⟨.topics, some rpWild, false, true, 3, 1000, [], true⟩
private def rpRecTrue : Discovery.Query := ⟨.topics, some rpWild, true, true, 3, 1000, [], true⟩
private def rpOrdTrue : Discovery.Query := ⟨.topics, some rpWild, true, true, 3, 1000, [], false⟩
private def rpFinish : Discovery.Hop := .finish (fun _ => none)
-- Cached rank-4 A alone at non-root child: both reconciliation reads stay local-only (no parent
-- query) and return NotFound.
#guard Discovery.outbound (Discovery.start rpRecFalse 100 [upParentCache] false) == none
#guard Discovery.outbound (Discovery.start rpRecTrue 100 [upParentCache] false) == none
#guard (Discovery.visit (Discovery.start rpRecFalse 100 [upParentCache] false) 100 rpFinish).result
  == some (.error .notFound)
#guard (Discovery.visit (Discovery.start rpRecTrue 100 [upParentCache] false) 100 rpFinish).result
  == some (.error .notFound)
-- With live branch B added: both reconciliation reads stay local-only and return [B] only.
#guard ((Discovery.visit (Discovery.start rpRecFalse 100 [upParentCache, recB] false) 100
  rpFinish).result.map itemKeys) == some [recTopicB]
#guard ((Discovery.visit (Discovery.start rpRecTrue 100 [upParentCache, recB] false) 100
  rpFinish).result.map itemKeys) == some [recTopicB]
-- Ordinary recursive wildcard caller at non-root child: ascends, waits for parent branch, and
-- times out with DeadlineExceeded rather than returning [A] or NotFound.
#guard Discovery.outbound (Discovery.start rpOrdTrue 100 [upParentCache] false) == some 1000
#guard (Discovery.visit (Discovery.start rpOrdTrue 100 [upParentCache] false) 100 rpFinish).result
  == none
#guard (Discovery.visit (Discovery.start rpOrdTrue 100 [upParentCache] false) 1101 rpFinish).result
  == some (.error .deadlineExceeded)
-- Stage 5 `dsn~discovery-recursive-async~5`: parent reply lacking assured full visibility
-- terminates immediately as a failed branch (`Unavailable`), never returning partial local data.
#guard (Discovery.visit (Discovery.start rpOrdTrue 100 [upParentCache] false) 150
  (.parent [recB] false)).result == some (.error .unavailable)
end ReconciliationPrecedence

section Tier1BRegressions
-- Tier-1B regression (RPC-01): strict `t > D` deadline boundary; delivery at exact equality
-- `t = D` succeeds, while abandoning at `t = D + 1` commits `DeadlineExceeded` first.
private def t1bCall : Rpc.Invocation := { method, source := client, micros := 10000 }
private def t1bStart : Rpc.Slot :=
  Rpc.drive (Rpc.beginCall 0 0 100 t1bCall) 0 100 (.submit .ok)
private def t1bOkResp : Rpc.Response :=
  ⟨1, 0, method, client, 10, .cs4, some (RawCode.ofUCode .ok), some [1], none, .terminal⟩
#guard (Rpc.drive t1bStart 0 110 (.response t1bOkResp)).outcome ==
  some (.delivered ⟨0, some [1], none, none, none⟩) &&
  (Rpc.drive t1bStart 0 111 (.abandon {})).outcome ==
  some (.delivered (Rpc.Delivery.ofUCode .deadlineExceeded))

-- Tier-1B regression (RPC-05): failed required deadline-clock read records `clockFailed = true`
-- and `DeadlineExceeded` while preserving the last admitted advisory ahead of ordinary refusals.
private def t1bProt : Rpc.Slot :=
  Rpc.drive (Rpc.beginCall 0 0 100 { t1bCall with protectedRoute := true }) 0 100 (.submit .ok)
private def t1bAdv : Rpc.Response :=
  { t1bOkResp with code := some (RawCode.ofUCode .aborted), arrival := .advisory 5 }
private def t1bOrd : Rpc.Response :=
  { t1bOkResp with code := some (RawCode.ofUCode .aborted), arrival := .refused .unauthenticated }
private def t1bClockSlot : Rpc.Slot :=
  Rpc.drive (Rpc.drive (Rpc.drive t1bProt 0 101 (.response t1bAdv)) 0 102 (.response t1bOrd))
    0 103 .clockFailed
#guard t1bClockSlot.clockFailed &&
  t1bClockSlot.outcome == some (.delivered (Rpc.Delivery.ofUCode .deadlineExceeded)) &&
  Rpc.timeoutReason t1bClockSlot == .advisory 5

-- Tier-1B regression (DISC-01): distinct equal-rank writers on one topic produce an order-
-- independent deterministic winner in `Discovery.upwardWinner`.
private def t1bTopic : Uri := ⟨"ecu1", 0x8123, 1, 2, 0x8002⟩
private def t1bRec (p : UInt32) : Discovery.Topic :=
  ⟨t1bTopic, 0x8002, "T", "Msg", [], some p, 60⟩
private def t1bW1 : Discovery.Entry := ⟨.topic (t1bRec 2), 0, none, none, .directGrantee, 0, 0, 1⟩
private def t1bW2 : Discovery.Entry := ⟨.topic (t1bRec 1), 0, none, none, .directGrantee, 0, 0, 2⟩
#guard Discovery.upwardWinner 100 t1bTopic [t1bW1, t1bW2] == some t1bW1 &&
  Discovery.upwardWinner 100 t1bTopic [t1bW2, t1bW1] == some t1bW1

-- Every incoming parent/root row becomes `.parentFresh` at the child: parent-local authority,
-- direct-grantee and child-replicated provenance never enters the child's own branch.
private def t1bParentLocal : Discovery.Entry := { t1bW1 with provenance := .localAuth }
#guard (Discovery.markFreshHop t1bParentLocal).provenance == .parentFresh &&
  (Discovery.markFreshHop t1bW1).provenance == .parentFresh &&
  (Discovery.markFreshHop { t1bW1 with provenance := .parentCached }).provenance == .parentFresh
#guard Discovery.Provenance.inBranch .localAuth &&
  !Discovery.Provenance.inBranch (Discovery.markFreshHop t1bParentLocal).provenance

-- Tier-1B regression (SUB-04): stop retry retains the logical stop command identity `stopCmdOf`.
-- Settlement is attributed to the logical stop at `U1`, observed at the exact boundary `t = D`
-- BEFORE `U2` arrives; `U2` is then idempotent (no send, debt or second settlement).
private def t1bSubPol : Subscription.Policy := { orderedPeer := false, rpcTimeout := some 360000 }
private def t1bRetry : List Subscription.Event :=
  [.join 1 {}, .leave 1, .tick 300001, .timer 1, .queue 1, .retry 1]
private def t1bRetrySt := Subscription.run t1bSubPol t1bRetry
private def t1bU1 := Subscription.run t1bSubPol (t1bRetry ++ [.tick 360000, .reply 1 .confirmed])
private def t1bSettled := Subscription.run t1bSubPol
  (t1bRetry ++ [.tick 360000, .reply 1 .confirmed, .reply 2 .confirmed])
#guard t1bRetrySt.stopCmdOf 1 == some 0 && t1bRetrySt.stopCmdOf 2 == some 0
-- Control: before `U1` the stop is pending, the retry sibling is live and debt is owed.
#guard t1bRetrySt.pendingStops == [0] && t1bRetrySt.debt &&
  t1bRetrySt.calls.map (·.id) == [2] && t1bRetrySt.settledStops.isEmpty
-- After `U1` alone: settled `[0]`, no pending sibling, no debt.
#guard t1bU1.settledStops == [0] && t1bU1.pendingStops.isEmpty && t1bU1.calls.isEmpty &&
  !t1bU1.debt
-- `U2` adds no send, transmission, debt or second settlement.
#guard t1bSettled.settledStops == [0] && !t1bSettled.debt && t1bSettled.calls.isEmpty &&
  Subscription.sends t1bSettled == Subscription.sends t1bU1 &&
  Subscription.wireSends t1bSettled == Subscription.wireSends t1bU1
end Tier1BRegressions

end UPProtocol.Execution.Examples

/-! ## Host-grammar regressions relocated from `Spec/Execution/Wire.lean` (B20)

Concrete regression guards for `04:WIRE-01` (T2 host grammar and T3 128-character authority
limit), moved verbatim out of the Spec module so `Spec/` carries no executable tests. -/

namespace UPProtocol.Execution

#guard validHost "a*b" = false
#guard Uri.topic ⟨"a*b", 7, 1, 1, 32768⟩ = false
#guard validHost (String.ofList (List.replicate 129 'a')) = false
#guard Uri.topic ⟨String.ofList (List.replicate 129 'a'), 7, 1, 1, 32768⟩ = false
#guard validHost (String.ofList (List.replicate 128 'a')) = true
#guard Uri.topic ⟨String.ofList (List.replicate 128 'a'), 7, 1, 1, 32768⟩ = true
#guard validHost "VCU.example" = false
#guard validHost "" = true
#guard Uri.topic ⟨"", 7, 1, 1, 32768⟩ = true
#guard validHost "*" = true
#guard Uri.valid ⟨"*", 7, 1, 1, 32768⟩ = true
#guard Uri.topic ⟨"*", 7, 1, 1, 32768⟩ = false
#guard validHost "[2001:db8::1]" = true
#guard (Uri.checked "a*b" 7 1 1 32768).isNone = true
#guard (Uri.checked "vcu.example" 7 0 1 32768).isNone = true
#guard (Uri.checked "vcu.example" 7 1 1 32768).isSome = true

end UPProtocol.Execution
