import UPProtocol.Spec.Execution

/-!
# Walk the execution traces

## Main definitions
Each section starts with a small deployment. Change a clock, event order or policy
and re-run the file to inspect a boundary. All checks use the executable layer.

## up-spec References
* up-l2/api.adoc:303-483 and up-l2/execution/notifications-abandonment-and-timers.adoc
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
   (100, .act false 0 (.submit .ok)), (100, .dispatch 0), (100, .unregister),
   (100, .complete (.success []) .ok)]
private def delivery (es : List (Nat × Event)) : Option Delivery :=
  ((run es).slots false).bind Slot.observed

#guard (run setup).traffic.map Request.ttl = [1]
#guard (run setup).traffic.map Request.payload = [some [42]]
#guard (run setup).replies.map Response.priority = [.cs4]
#guard delivery (setup ++ [(101, .deliver false 0 1), (120, .act false 0 .observe)]) =
  some ⟨.ok, some [], none⟩
#guard delivery (setup ++ [(102, .deliver false 0 1), (103, .act false 0 .observe)]) =
  some { code := .deadlineExceeded }
#guard delivery (setup ++ [(99, .deliver false 0 1), (101, .act false 0 .observe)]) = none
#guard (run (setup ++ [(101, .dispatch 0)])).refusals = [.notFound]
#guard (run (setup.take 4 ++ [(100, .dispatch 0)])).refusals = [.resourceExhausted]
#guard (run (setup.take 5 ++ [(100, .complete (.success []) .unavailable)])).replies = []

private def failedSend : List (Nat × Event) :=
  [(0, .invoke false call), (0, .act false 0 (.submit .unavailable)),
   (10, .act false 0 .poll), (11, .act false 0 .observe)]
#guard (run failedSend).traffic = []
#guard delivery failedSend = some { code := .unavailable }
#guard (run [(0, .invoke true { call with micros := 0 }),
  (0, .act true 0 (.submit .ok))]).traffic = []
#guard (run [(0, .invoke true call), (0, .act true 0 (.abandon {})),
  (0, .act true 0 (.submit .ok))]).traffic = []

private def two : List (Nat × Event) :=
  [(0, .invoke false call), (0, .invoke true call), (0, .act false 0 .notify),
   (0, .act true 1 (.register 9)), (0, .act false 0 (.register 8)),
   (0, .act false 0 (.arm 1)), (0, .act false 0 (.register 7)),
   (2, .act false 0 (.fire 1))]
#guard ((run two).slots false).map Slot.wakes = some [8]
#guard ((run two).slots false).bind Slot.outcome = none
#guard ((run two).slots true).bind Slot.reg = some ⟨1, 9, true⟩
#guard (run (two ++ [(3, .act true 1 .lose), (3, .invoke true call)])).refusals =
  [.resourceExhausted]

private def slow : Pass := { ready := [.request, .result], waiting := [.result] }
private def cleanup : List (Nat × Event) :=
  setup ++ [(100, .act false 0 (.abandon slow)),
    (101, .act false 0 (.cleanup { ready := [.result, .request] })),
    (102, .act false 0 (.cleanup { ready := [.callback] }))]
#guard ((run cleanup).slots false).map Slot.released = some [.request, .result, .callback]
#guard (run cleanup).dispatched = [0]
#guard ((run (cleanup ++ [(102, .invoke false call), (110, .act false 0 .poll)])).slots false
  ).bind Slot.outcome = none

#guard !valid { call with method := { method with instanceId := 0 } }
#guard valid { call with method := { method with service := 0 } }
#guard delivery (setup ++ [(102, .act false 0 .peerDeath), (103, .act false 0 .observe)]) =
  some { code := .deadlineExceeded }
#guard delivery (setup ++ [(101, .act false 0 .peerDeath), (102, .act false 0 .observe)]) =
  some { code := .unavailable }
private def dropped := run (setup ++ [(101, .deliver false 0 1),
  (102, .act false 0 (.abandon slow)), (103, .act false 0 .observe),
  (104, .act false 0 (.cleanup { ready := [.result, .callback] }))])
#guard (dropped.slots false).bind Slot.observed = none
#guard (dropped.slots false).map available = some true
#guard ((run (setup ++ [(100, .act false 0 .poll)])).slots false).bind Slot.reg =
  some ⟨1, 0, true⟩
private def reversed : Response :=
  { id := 1, reqid := 0, source := method, sink := client, ttl := 1, priority := .cs4
    code := some .unavailable, body := some [18, 1, 120, 8, 14]
    parsed := some { code := .unavailable, message := some "x" } }
#guard (consume reversed).details = reversed.parsed
#guard (consume { reversed with code := some .internal }).details = none

private def armed := run (setup ++ [(100, .act false 0 (.register 9)),
  (100, .act false 0 (.register 10)), (101, .deliver false 0 1)])
#guard (armed.slots false).map Slot.wakes = some [10]
private def protectedCall := run [(0, .invoke false { call with protectedRoute := true }),
  (0, .act false 0 (.submit .ok)), (0, .act false 0 (.response reversed)),
  (1, .act false 0 (.response { reversed with code := none })), (2, .act false 0 .poll)]
#guard (protectedCall.slots false).bind timeoutReason = some .unavailable
#guard (protectedCall.slots false).map Slot.refused = some 2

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
private def done : Input := { event := .finish 0 .success true }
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
#guard (run route [take frame, start, done, closed]).journal 0 =
  some (.forwarded (transfer route frame))
#guard rpc ((run route [refuse]).journal 0) = some .sent
#guard rpc ((run route [{ refuse with reverse := reverseFailed }]).journal 0) = some .failed
#guard rpc ((run route [{ refuse with reverse := { enabled := false } }]).journal 0) =
  some .skipped
#guard rpc ((run route [closed, take { frame with source := { client with host := "c" } }
  ]).journal 0) = some .skipped
#guard (run route [wait, wait]).parked = [0]
#guard (run { route with overflow := .oldest } [wait, wait]).parked = [1]
#guard counter (run { route with overflow := .oldest } [wait, wait]) .full = 1
#guard (run route [wait, closed]).parked = [0]
#guard (run route [wait, closed, { event := .drain 0 }, { event := .release 0 },
  { event := .release 0 }]).released = [0]
#guard (run route [closed, { event := .close .disabled }]).causes = [.tripped 7, .disabled]
#guard failed { route with eligible := [] } .unavailable true 1 = .refuse (.failed .unavailable)
#guard failed route .invalidArgument true 1 = .refuse (.failed .invalidArgument)
#guard failed route .unavailable false 1 = .refuse (.failed .unavailable)
#guard (run route [take frame, start, { event := .finish 0 .ackLost false },
  start, done]).physical = [0, 0]

private def pub : Frame := { frame with kind := .publish, source := topic, sink := none }
private def targeted := { pub with sink := some ⟨"car", 65535, 65535, 255, 65535⟩ }
#guard envelope targeted
#guard !envelope { pub with status := some .ok }
#guard !envelope { pub with trace := some "broken" }
#guard !envelope { pub with kind := .notification, sink := some client, permission := some 1 }
#guard !envelope { frame with kind := .response, source := method, sink := some client,
                                reqid := some frame.id, token := some [] }
#guard rpc ((run route [take { frame with id := ⟨0, 0⟩ }]).journal 0) = some .skipped
#guard (run route [take frame, start, { done with wall := some 14 }]).physical = []
#guard (run route [take frame, start, { done with wall := some 14 }]).busy = some 0
#guard (run route [take frame, start, { event := .finish 0 .success false,
                                        wall := some 14 }]).physical = [0]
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
  { event := .finish 0 (.failure .invalidArgument) true }]
#guard counter badFormat (.failed .unknown) = 1
#guard match badFormat.journal 0 with
  | some (.discarded d) =>
    (d.rpc.bind Report.generated).map ErrorReply.status == some .invalidArgument
  | _ => false

end Routes

namespace Directory
open Subscription

private def v3 : Policy := { version := .v3 }
private def started : List Event := [.join 1 {}, .reply 0 (.success (some 3))]
private def renew : List Event := started ++ [.leave 1, .join 2 {}, .join 3 {}]
private def timeouts : List Event := [.tick 300001, .timer 3, .queue 3, .retry 3,
  .timer 2, .queue 2, .retry 2]
private def delayed : List Event := [.join 1 {}, .tick 300001, .timer 0, .queue 0]
private def newLease : Options := { expiry := some 1000, period := some 50 }

#guard (run {} [.join 1 {}, .join 2 {}]).next = 1
#guard (run {} renew).next = 4
#guard (run {} (renew ++ timeouts)).calls.map Call.id = [5, 4]
#guard (run {} (renew ++ [.tick 300000, .timer 2, .reply 2 (.success (some 3))])).read 3 =
  .active
#guard (run {} (delayed ++ [.leave 1, .retry 0])).next = 2
#guard (run {} (delayed ++ [.reset 0, .retry 0])).calls = []
#guard (run { v3 with v3Timeout := 1 } [.join 1 {}]).calls.map Call.due = [300000]
#guard (run { v3 with v3Timeout := 400000 } delayed).calls.map Call.phase = [.live]
#guard (run {} [.join 1 {}, .reply 0 .failure, .recover]).next = 2
#guard (run v3 [.join 1 {}, .reply 0 .failure, .recover]).next = 1
#guard (run {} [.join 1 {}, .reply 0 (.success (some 2))]).remotePending
#guard (run {} [.join 1 {}, .reply 0 (.success none)]).log.getLast? = some .protocolError
#guard (run {} [.leave 9]).log = [.ok]
#guard (run {} (started ++ [.join 1 newLease, .restart, .fetch])).log.getLast? =
  some (.fetched [⟨({} : Policy).topic, ⟨1, newLease⟩, .active⟩])
#guard (run {} (started ++ [.tick 1001, .join 1 newLease])).read 1 = .active
#guard (run {} (started ++ [.tick 1001, .join 1 newLease])).log.getLast? =
  some (.error .invalidArgument)
#guard (run {} [.join 1 newLease, .tick 1001]).calls = []
#guard (run {} [.join 1 {}, .leave 1, .peer 1, .peer 0]).peer = some {}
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
private def stale := [Event.join 1 {}, .peer 0, .reply 0 (.success (some 3)), .leave 1,
  .join 2 { expiry := some 5 }, .tick 6, .peer 2]
#guard (run { indefinite := false } stale).peer = some {}
#guard (run { indefinite := false } stale).log.getLast? = some (.rejected 2 .invalidArgument)
#guard (run { indefinite := false } (stale ++ [.peer 1])).peer = none
private def paced : Options := { period := some 100 }
private def repeatJoin := run {} [.join 1 paced, .reply 0 (.success (some 3)), .sample,
  .tick 1, .join 1 paced, .sample]
#guard repeatJoin.log.count (.sampled 1) = 1
#guard repeatJoin.log.count (.publish ⟨({} : Policy).topic, ⟨1, paced⟩, .active⟩) = 1
#guard (run {} [.watch 1, .unwatch 1, .join 1 {}, .query topic (some 2)]).log.getLast? =
  some (.fetched [])

#guard (run {} [.join 1 {}, .reply 0 (.success (some 4)), .recover]).next = 1
#guard (run {} [.join 1 {}, .leave 1, .join 2 {}, .reply 0 (.success (some 3))]).read 2 =
  .pending
#guard (run {} [.watch 1, .join 1 {}, .reset 0]).log.reverse.take 3 =
  [.ok, .observe 1 ⟨({} : Policy).topic, { client := 1 }, .off⟩,
    .notify ⟨({} : Policy).topic, { client := 1 }, .off⟩]
#guard (run {} [.join 1 {}, .reset 3]).read 1 = .pending

end Directory

namespace Search
open Discovery

private def query : Query := ⟨.find, some ⟨"*", 7, 65535, 255, 0⟩, true, true, 1, 500, []⟩
private def localHit : Entry := fromParent false 0 0 500 (.service method)
private def localSearch := start query 0 [localHit] false
private def complete := visit localSearch 499 (.root [localHit])
private def record : Topic :=
  ⟨topic, 32768, "Speed", "SpeedV1", ["front"], some 1, 4294967295⟩
private def writer : Writer := ⟨7, ["b"], true, false⟩
private def other : Row := ⟨8, record, 10, none⟩
private def sync : Sync := ⟨7, topic⟩

#guard stub query = none
#guard stub { query with pattern := some method } = some .invalidArgument
#guard (start { query with pattern := some method } 0 [] false).complete
#guard stub { query with pattern := some { method with service := 65535 } } =
  some .invalidArgument
#guard stub { query with pattern := none } = some .invalidArgument
#guard (visit localSearch 1 .finish).result = none
#guard remaining complete = 1
#guard (visit complete 500 .finish).result = some (.data [.service method])
#guard (visit localSearch 501 .finish).result = some (.error .deadlineExceeded)
#guard !fresh 99 (fromParent false 0 100 1 (.topic record))
#guard fresh 4294967295000 (fromParent true 0 10 0 (.topic record))
#guard !fresh 4294967295001 (fromParent true 0 10 0 (.topic record))
#guard produced 500 500
#guard (replicate true writer 10 (some 1) [record] [other]).2.length = 2
#guard (replicate true writer 10 (some 0) [record] [other]).2 = [other]
#guard (replicate true writer 10 (some 0) [record] [⟨7, record, 0, none⟩, other]).2 = [other]
#guard (replicate true { writer with directChild := false } 10 none [record] []).1.toOption =
  none
#guard (reexport 1001 ⟨7, record, 0, some 2000⟩).isNone
#guard (resync true sync 8 { next := fun _ => 9 } (.success [record])).upward.length = 1
#guard (resync false sync 8 { next := fun _ => 9 } (.success [record])).upward = []
#guard (resync true sync 8 { rows := [other] } (.failure .notFound)).rows = [other]
#guard !valid { query with pattern := some { method with instanceId := 0 } }
#guard stub { query with method := .topics, pattern := some topic } = none
#guard !Topic.valid { record with id := 9 }
#guard Topic.valid { record with permission := none }
#guard record != { record with resources := [] }
#guard { record with permission := none } != { record with permission := some 0 }
#guard (replicate true writer 0 none [{ record with ttl := 1 }] []).2.filter (current 1001) = []
#guard (replicate true writer 0 none [{ record with uri := { topic with instanceId := 0 } }]
  []).1.toOption = none
private def one := resync false sync 8 {} (.success [record])
private def both := resync false { sync with child := 8 } 8 one (.success [record])
#guard both.rows.map Row.child = [8, 7]
#guard both.upward.length = 2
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
end UPProtocol.Execution.Examples
