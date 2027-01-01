import UPProtocol.Spec.Execution
import UPProtocol.Examples.Execution.Discovery
import UPProtocol.Examples.Execution.Rpc
import UPProtocol.Examples.Execution.Service
import UPProtocol.Examples.Execution.Streamer
import UPProtocol.Examples.Execution.Subscription
import UPProtocol.Examples.Execution.Twin
import UPProtocol.Examples.Execution.Wire

/-!
# Walk the execution traces

## Main definitions
Each section starts with a small deployment. Change a clock, event order or policy
and re-run the file to inspect a boundary. All checks use the executable layer.

## up-spec References
* up-l2/api.adoc:525-536,922-960 (`req~rpc-request-gate-order~1`,
  `req~rpc-client-prewire-branches~1`)
* up-l2/execution/notifications-abandonment-and-timers.adoc
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc:905-911
  `req~wire-e2e-client-response-status-agreement~3`
* up-l2/api.adoc:731-733 `dsn~communication-layer-rpc-client-terminal-event~2` (first qualifying
  terminal event, acceptance at `t = D` while pending) and up-l2/api.adoc:819-821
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

-- Fixtures below use tenure 0. Bind the exact packet, its age sample and acceptance time.
private def checks : Rpc.Prerequisites := ⟨true, true, true, true⟩

private def checkedArrival (r : Rpc.Request) (serial born wall t : Nat) (a : Rpc.Response)
    (outer : Rpc.Outer) (wire : Rpc.ResponseWire) : Rpc.Arrival :=
  let c : Rpc.ResponseCopy := ⟨serial, a, outer, some born, some wall⟩
  ⟨c, ⟨r, 0, t, c, checks, wire⟩⟩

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

private def exampleRequest (start : Nat) (prot : Bool) : Request :=
  ⟨0, start, method, client, 1, .cs4, some [42], prot, false⟩

private def receipt (t : Nat) : RequestReceipt :=
  ⟨exampleRequest 100 false, t, checks, .plain, false, true, .unchecked, true⟩

private def deliverAt (t : Nat) : Event :=
  let a : Response := ⟨1, 0, method, client, 1, .cs4, some 0, some [], none⟩
  .deliver 0 0 1 (checkedArrival (exampleRequest 100 false) 1 100 t t a .plain .plainChecked)

private def setup : List (Nat × Event) :=
  [(100, .register method .empty), (100, .invoke 0 call),
   (100, .act 0 0 (.submit .ok)), (100, .receive 0 (receipt 100)), (100, .dispatch 0),
   (100, .unregister), (100, .complete (.success []) .ok 100)]

private def delivery (es : List (Nat × Event)) : Option Delivery :=
  ((run es).slots 0).bind Slot.observed

#guard (run setup).traffic.map Request.ttl = [1]
#guard (run setup).traffic.map Request.payload = [some [42]]
#guard (run setup).replies.map (fun p => p.response.priority) = [.cs4]
#guard delivery (setup ++ [(101, deliverAt 101), (120, .act 0 0 .observe)]) =
  some ⟨0, some [], none, none, none, none⟩
#guard delivery (setup ++ [(102, deliverAt 102), (103, .act 0 0 .observe)]) =
  some (Delivery.ofUCode .deadlineExceeded)
#guard delivery (setup ++ [(99, deliverAt 99), (101, .act 0 0 .observe)]) = none
#guard (run (setup ++ [(101, .dispatch 0)])).refusals = [.notFound]
#guard (run (setup.take 5 ++ [(100, .dispatch 0)])).refusals = [.resourceExhausted]
#guard (run (setup.take 6 ++ [(100, .complete (.success []) .unavailable 100)])).replies = []

-- Late transport receipt is rejected with DeadlineExceeded before handler dispatch.
#guard (run [(100, .register method .record), (100, .invoke 0 call),
  (100, .act 0 0 (.submit .ok)), (102, .receive 0 (receipt 102)),
  (102, .dispatch 0)]).dispatched = []

private def failedSend : List (Nat × Event) :=
  [(0, .invoke 0 call), (0, .act 0 0 (.submit .unavailable)),
   (10, .act 0 0 .poll), (11, .act 0 0 .observe)]
#guard (run failedSend).traffic = []
#guard delivery failedSend = some (Delivery.ofUCode .unavailable)
#guard (run [(0, .invoke 1 { call with micros := 0 }),
  (0, .act 1 0 (.submit .ok))]).traffic = []
#guard (run [(0, .invoke 1 call), (0, .act 1 0 (.abandon {})),
  (0, .act 1 0 (.submit .ok))]).traffic = []

-- Stale timer fired at t = 1 (within TTL 1) does not expire slot 0; past D (t = 2),
-- any action including abandon closes the call with DeadlineExceeded. Three concurrent
-- caller slots (0, 1, 2) operate independently without a 2-slot cap.
private def two : List (Nat × Event) :=
  [(0, .invoke 0 call), (0, .invoke 1 call), (0, .invoke 2 call), (0, .act 0 0 .notify),
   (0, .act 1 1 (.register 9)), (0, .act 0 0 (.register 8)),
   (0, .act 0 0 (.arm 1)), (0, .act 0 0 (.register 7)),
   (1, .act 0 0 (.fire 1))]
#guard ((run two).slots 0).map Slot.wakes = some [8]
#guard ((run two).slots 2).map Slot.tenure = some 2
-- A pending registration for 42 followed by a runtime submit failure wakes 42.
private def pending42 : List (Nat × Event) :=
  [(0, .invoke 0 call), (0, .act 0 0 (.register 42))]
#guard ((run (pending42 ++ [(0, .act 0 0 (.submit .unavailable))])).slots 0).map
  Slot.wakes = some [42]
#guard ((run (pending42 ++ [(0, .act 0 0 (.submit .unavailable))])).slots 0).bind
  Slot.reg = none
#guard ((run two).slots 0).bind Slot.outcome = none
#guard ((run two).slots 1).bind Slot.reg = some ⟨1, 9, true⟩
#guard (run (two ++ [(1, .act 1 1 .lose), (1, .invoke 1 call)])).refusals =
  [.resourceExhausted]
-- Abandon strictly past D commits DeadlineExceeded and separates handle disposal.
#guard ((run (two ++ [(2, .act 0 0 (.abandon {}))])).slots 0).bind Slot.outcome =
  some (.delivered (Delivery.ofUCode .deadlineExceeded))

private def slow : Pass := { ready := [.request, .result], waiting := [.result] }
private def cleanup : List (Nat × Event) :=
  setup ++ [(100, .act 0 0 (.abandon slow)),
    (101, .act 0 0 (.cleanup { ready := [.result, .request] })),
    (102, .act 0 0 (.cleanup { ready := [.callback] }))]
#guard ((run cleanup).slots 0).map Slot.released = some [.request, .result, .callback]
#guard (run cleanup).dispatched = [0]
#guard ((run (cleanup ++ [(102, .invoke 0 call), (103, .act 0 0 .poll)])).slots 0
  ).bind Slot.outcome = none

#guard !valid { call with method := { method with instanceId := 0 } }
#guard valid { call with method := { method with service := 0 } }
#guard delivery (setup ++ [(102, .act 0 0 .peerDeath), (103, .act 0 0 .observe)]) =
  some (Delivery.ofUCode .deadlineExceeded)
#guard delivery (setup ++ [(101, .act 0 0 .peerDeath), (102, .act 0 0 .observe)]) =
  some (Delivery.ofUCode .unavailable)
private def dropped := run (setup ++ [(101, deliverAt 101),
  (102, .act 0 0 (.abandon slow)), (103, .act 0 0 .observe),
  (104, .act 0 0 (.cleanup { ready := [.result, .callback] }))])
#guard (dropped.slots 0).bind Slot.observed = none
#guard (dropped.slots 0).map available = some true
#guard ((run (setup ++ [(100, .act 0 0 .poll)])).slots 0).bind Slot.reg =
  some ⟨1, 0, true⟩
private def reversed : Response :=
  { id := 1, reqid := 0, source := method, sink := client, ttl := 1, priority := .cs4
    code := some (RawCode.ofUCode .unavailable), body := some [18, 1, 120, 8, 14]
    parsed := some { code := RawCode.ofUCode .unavailable, message := some "x" } }
#guard (consume reversed).details = reversed.parsed
#guard (consume { reversed with code := some (RawCode.ofUCode .internal) }).details = none
#guard (consume { reversed with code := some (RawCode.ofUCode .internal) }).mismatchedDetails =
  reversed.parsed
-- Unrecognized signed 32-bit wire codes (17, -1) reach caller verbatim.
#guard (consume { reversed with code := some 17 }).code = 17
#guard (consume { reversed with code := some (-1) }).code = -1

private def armed := run (setup ++ [(100, .act 0 0 (.register 9)),
  (100, .act 0 0 (.register 10)), (101, deliverAt 101)])
#guard (armed.slots 0).map Slot.wakes = some [10]
-- Refused/unprotected responses NEVER populate advisory; admitted `.advisory k`
-- survives later ordinary refusals in `timeoutReason`.
private def protectedCall := run [(0, .invoke 0 { call with protectedRoute := true }),
  (0, .act 0 0 (.submit .ok)),
  (0, .act 0 0 (.response (checkedArrival (exampleRequest 0 true) 1 0 0 0
    { reversed with code := some 10, body := none, parsed := none }
    .header (.advisory .aborted 4)))),
  (1, .act 0 0 (.response (checkedArrival (exampleRequest 0 true) 2 0 1 1
    { reversed with code := none, parsed := none } .plain .unchecked))),
  (2, .act 0 0 .poll), (3, .act 0 0 .observe)]
#guard (protectedCall.slots 0).map timeoutReason = some (.advisory 4)
#guard (protectedCall.slots 0).map Slot.refused = some 1

#guard (protectedCall.slots 0).bind Slot.observed =
  some { code := 4, timeout := some (.advisory 4) }

-- Losing the handle leaves the runtime free to accept a response. No owner is released.
private def forgotten := run (setup ++ [(100, .act 0 0 .lose), (101, deliverAt 101),
  (102, .act 0 0 .observe), (103, .act 0 0 (.cleanup slow))])
#guard (forgotten.slots 0).any fun s =>
  s.forgotten && !s.dropped && s.observed.isNone && s.released.isEmpty && !available s &&
    s.outcome == some (.delivered { code := 0, bytes := some [] })

end Calls

namespace Routes
open Streamer

private def route : Route :=
  { id := 3, source := client, encoding := some (9, [65535]), slots := 1, monitors := [7] }
private def frame : Frame :=
  { id := uuid 10, kind := .request, source := client, sink := some method, ttl := 2 }
private def take (f : Frame) : Input :=
  { event := .receiveFrame (.message f) .available .worker, wall := some 12 }
private def wait : Input := { event := .receiveFrame (.message frame) .full .worker }
private def refuse : Input := take { frame with payload := .serialized 1 [] }
private def closed : Input := { event := .close (.tripped 0 7) }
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
#guard let u := ingest ⟨[(route, {})], 0, 0, []⟩ foreign .available (some 0) .worker {}
  u.unreserved == 1 && u.unreservedLog.map (·.transportCalls) == [0] &&
  (match u.unreservedLog.head?.bind UnreservedEvent.generation with
   | some (.generated a) => a.status == .internal && a.fresh == .unreserved 0
   | _ => false)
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
#guard let state := run route [closed, { event := .close .disabled }]
  state.gate == some (.tripped 0 7) && (routeReport route state).records ==
    [(.disabled, ⟨true, 1, false⟩), (.tripped 0 7, ⟨true, 1, false⟩)]
#guard failed { route with eligible := [] } .unavailable true 1 = .refuse (.failed .unavailable)
#guard failed route .invalidArgument true 1 = .refuse (.failed .invalidArgument)
#guard failed route .unavailable false 1 = .refuse (.retentionFull .unavailable)
-- Default route does not silently retry `.ackLost`; only explicit `.unknown` opt-in retries.
#guard (run route [take frame, start, { event := .finish 0 .ackLost },
  start, done]).physical = [0]
#guard (run { route with transient := [.unavailable, .unknown],
                         eligible := [.unavailable, .unknown] }
  [take frame, start, { event := .finish 0 .ackLost }, start, done]).physical = [0, 0]

private def pub : Frame := { frame with kind := .publish, source := topic, sink := none }
private def targeted := { pub with sink := some ⟨"car", 65535, 65535, 255, 65535⟩ }
#guard envelope targeted
#guard !envelope { pub with status := some (RawCode.ofUCode .ok) }
#guard !envelope { pub with trace := some "broken" }
#guard !envelope { pub with kind := .notification, sink := some client, permission := some 1 }
#guard !envelope { frame with kind := .response, source := method, sink := some client,
                                reqid := some frame.id, token := some [] }
#guard rpc ((run route [take { frame with id := ⟨0, 0⟩ }]).journal 0) = some .skipped
-- Timely eligibility plus late success gives one forward and zero reverse attempts.
#guard (run route [take frame, start, { done with wall := some 14 }]).physical = [0]
#guard let s := run route [take frame, start, { done with wall := some 14 }]
  (s.tx 0).length == 1 && s.journal 0 == some (.forwarded (transfer route frame)) &&
  s.attemptsLog == [] && counter s .expired == 0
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

-- Three coverage states of the protection claim
-- (`req~up-streamer-carrier-metadata-conversion-no-protection-claim-on-input-change~1`).
private def detector : MetadataSemantics :=
  { decodeEgress := fun _ _ => some ([], 0), coveredInputChanged := fun _ a _ b => a != b }
private def guarded : Frame := { frame with claimed := true, metadata := { raw := [1] } }
private def reencoded : Frame :=
  { guarded with metadata := { raw := [1], sameMeaning := false, conversion := some [2] } }
-- Verified unchanged: bound evidence reports the reused bytes as unchanged, the claim survives.
#guard (transfer { route with semantics := detector } guarded).claimed
#guard (transfer { route with semantics := detector, outputLayout := 2 } guarded).claimed
-- Changed: the same evidence reports the converted bytes, the claim is cleared.
#guard !(transfer { route with semantics := detector, outputLayout := 2 } reencoded).claimed
-- Unknown: a route binding no semantics has no evidence. It clears the claim for reused
-- identical bytes, for a relocation and for a conversion alike.
#guard !(transfer route guarded).claimed
#guard !(transfer { route with outputLayout := 2 } guarded).claimed
#guard !(transfer { route with outputLayout := 2 } reencoded).claimed
#guard (transfer { route with outputLayout := 2 } reencoded).metadata = [2]
-- Without evidence a specified sound conversion is selected over raw reuse. Otherwise the
-- reusable bytes are placed afresh. Both stay faithful and neither keeps the claim.
#guard let f := { guarded with metadata := { raw := [1], conversion := some [2] } }
  let t := transfer route f
  t.converted && t.metadata == [2] && !t.claimed && faithful route f t
#guard let t := transfer route guarded
  !t.converted && t.metadata == [1] && !t.claimed && faithful route guarded t
#guard let f := { guarded with metadata := { raw := [1], conversion := some [2] } }
  let t := transfer { route with semantics := detector } f
  !t.converted && t.metadata == [1] && t.claimed
-- Two-hop control: a bound detector clears the claim at the converting hop, while the stale
-- original frame presented to the next hop would still carry it.
private def strict : MetadataSemantics :=
  { decodeEgress := fun layout data =>
      if ((layout == 1 || layout == 3) && data == [1]) ||
         ((layout == 2 || layout == 3) && data == [2]) then some ([9], 17) else none
    coveredInputChanged := fun _ a _ b => a != b }
private def original : Frame :=
  { guarded with layout := 1, metadata := { raw := [1], conversion := some [2] }
                 meaning := [9], protection := 17 }
private def intoGateway : Route := { route with outputLayout := 2, semantics := strict }
private def onward : Route := { route with outputLayout := 3, semantics := strict }
#guard let t := transfer intoGateway original
  t.converted && !t.claimed && t.frame.claimed && t.metadata == [2] && t.layout == 2 &&
    faithful intoGateway original t
#guard let t := transfer onward original
  t.claimed && t.metadata == [1] && faithful onward original t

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
-- At five minutes the v4 service timer can win. A reply serialized first still activates.
-- The superseded start 2 cannot decide status in either case.
#guard (run {} (renew ++ [.tick 300000, .reply 3 (Reply.ok dflt .active), .timer 3])).read 3 =
  .active
#guard (run {} (renew ++ [.tick 300000, .timer 3, .reply 3 (Reply.ok dflt .active)])).read 3 =
  .pending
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
  some (.fetched [⟨dflt.topic, ⟨1, ⟨"a", 1, 1, 1, 0⟩, newLease⟩, .active⟩])
#guard (run {} (started ++ [.tick 1001, .join 1 newLease])).read 1 = .active
#guard (run {} (started ++ [.tick 1001, .join 1 newLease])).log.getLast? =
  some (.error .invalidArgument)
-- Last v4 holder expiring with pending start sends ONE stop.
#guard sends (run {} [.join 1 newLease, .tick 1001]) = [(.start, 0), (.stop, 1)]
-- A departing v4 peer client owes the stop only when it leaves nobody tracked. A client
-- served directly on the publisher's host withholds it. V3 stops a pending member regardless.
private def directKey : Uri := ⟨"b", 80, 1, 2, 0⟩
#guard sends (run {} [.join 1 {}, .leave 1]) = [(.start, 0), (.stop, 1)]
#guard sends (run {} [.joinUri 7 directKey {}, .join 1 {}, .leave 1]) = [(.start, 0)]
#guard (run {} [.joinUri 7 directKey {}, .join 1 {}, .leave 1]).read 7 = .active
#guard sends (run v3 [.join 7 {}, .join 1 {}, .leave 1]) = [(.start, 0), (.stop, 1)]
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
  (.update ⟨v3.topic, ⟨1, ⟨"a", 1, 1, 1, 0⟩, {}⟩, .off⟩)
#guard (run {} (started ++ [.join 1 newLease, .join 2 {}, .sample, .tick 1, .sample])
  ).log.reverse.take 3 = [.sampled 2, .sampled 1, .sampled 2]
#guard validTopic .v4 { topic with instanceId := 65535 }
#guard !validTopic .v3 { topic with instanceId := 65535 }
#guard (relay .v3 "a" 65535 2 topic .start {}).isNone
#guard (relay .v4 "a" 1 65535 topic .stop {}).isNone
#guard (fields .v3 topic .start newLease).map UPProtocol.Basics.Field.tag = [1, 3]
#guard (fields .v4 topic .start newLease).map UPProtocol.Basics.Field.tag = [1, 2, 3]
#guard (fields .v4 topic .stop newLease).map UPProtocol.Basics.Field.tag = [1]
#guard (relay .v3 "a" 1 2 topic .stop {}).map Relay.body = some [.message 1 topic.fields]
#guard ((run {} [.join 1 {}]).calls.filterMap (encodeCall { peerInstance := 2 })).map Relay.sink =
  [⟨"b", 0, 2, 4, 1⟩]
#guard (relay .v4 "a" 1 2 topic .start { period := some 50 }).map Relay.body =
  some [.message 1 topic.fields, .scalar 3 50]
#guard statusField .v3 .active = .message 1 [.scalar 1 2]
#guard statusField .v4 .active = .scalar 2 3
#guard decode .v4 (some 9) = none

#guard !validTopic .v4 { topic with instanceId := 0 }
#guard (relay .v4 "a" 0 1 topic .start {}).isNone
#guard (relay .v3 "a" 1 0 topic .start {}).isNone
#guard (relay .v3 "a" 1 2 topic .start { period := some 0 }).map Relay.body =
  some [.message 1 topic.fields, .message 3 [.scalar 3 0]]
#guard v3Fields ⟨{ period := some 50 }, [[8, 1]]⟩ = [.message 3 [.bytes 2 [8, 1], .scalar 3 50]]
#guard topic.fields = [.bytes 1 [98], .scalar 2 7, .scalar 3 1, .scalar 4 1, .scalar 5 32768]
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
#guard repeatJoin.log.count (.publish ⟨dflt.topic, ⟨1, ⟨"a", 1, 1, 1, 0⟩, paced⟩, .active⟩) = 1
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
  [.ok, .observeUri ⟨"a", 1, 1, 1, 0⟩ ⟨dflt.topic, ⟨1, ⟨"a", 1, 1, 1, 0⟩, {}⟩, .off⟩,
    .notify ⟨dflt.topic, ⟨1, ⟨"a", 1, 1, 1, 0⟩, {}⟩, .off⟩]
#guard (run {} [.join 1 {}, .reset 3]).read 1 = .pending

end Directory

namespace Search
open Discovery

private def here : Host := ⟨"b", by decide⟩
private def above : Host := ⟨"root", by decide⟩
private def site : Site := { host := here, parent := some above }
private def top : Site := { host := above, parent := none }
private def instanceUri : Uri := { method with resource := 0 }
private def query : Query :=
  { site, policy := fun _ => .visible, method := .find, pattern := some ⟨"*", 7, 65535, 255, 0⟩
    recursive := true, permitted := true, level := 1, ttl := 500 }
private def localHit : Entry := fromParent 0 0 500 (.service instanceUri) .localAuth
private def localSearch := start query 0 [localHit]
private def grant : Dispatch := ⟨here, above, .find, query.pattern, 0, 500⟩
private def complete := visit localSearch 499
  (.root ⟨top, [localHit], ⟨grant, true⟩, some (0, 499)⟩)
private def freshReply := visit localSearch 499 (.root ⟨top, [localHit], ⟨grant, true⟩, none⟩)
#guard (visit freshReply 500 .finish).result = some (.data [.service instanceUri])
-- FindServices returns concrete instance URIs. A method is never itself a service hit.
private def findAt (resource : UInt16) (rows : List Entry) : Option Result :=
  let q := { query with recursive := false, pattern := some { method with resource } }
  (visit (start q 0 rows) 1 .finish).result
private def badHit := fromParent 0 0 500 (.service method) .localAuth
#guard findAt 0 [badHit, localHit] == some (.data [.service instanceUri])
#guard findAt 65535 [badHit, localHit] == some (.data [.service instanceUri])
#guard findAt 1 [badHit, localHit] == some (.error .notFound)
#guard (visitTimed localSearch none .finish).result == some (.error .deadlineExceeded)
-- Neither an unassured miss nor an unassured hit can complete the recursive query.
#guard [[], [localHit]].all fun rows =>
  (visit localSearch 499 (.root ⟨top, rows, ⟨grant, false⟩, none⟩)).result ==
    some (.error .unavailable)

-- Server denial must reach the caller through a tied response while the RPC is pending.
private def denied := { query with permitted := false }
private def pending := invoke denied 0 0 client [1] "a"
private def deniedAt (t : Nat) : Rpc.Action :=
  let dest : Uri := ⟨"b", 1, 1, 3, 1⟩
  let req : Rpc.Request := ⟨0, 0, dest, client, 500, .cs4, some [1], false, false⟩
  let code := RawCode.ofUCode .permissionDenied
  let resp : Rpc.Response := ⟨1, 0, dest, client, 500, .cs4, some code, none, none⟩
  .response (checkedArrival req 1 10 t t resp .absent .unchecked)
#guard stub denied == none && (start denied 0 []).result == some (.error .permissionDenied)
#guard committed pending == none
#guard committed (observe pending 500 (deniedAt 500)) ==
  some (Rpc.Delivery.ofUCode .permissionDenied)
#guard committed (observe pending 501 (deniedAt 501)) ==
  some (Rpc.Delivery.ofUCode .deadlineExceeded)
#guard committed (observe (observe pending 500 .poll) 501 .poll) ==
  some (Rpc.Delivery.ofUCode .deadlineExceeded)

private def record : Topic :=
  ⟨topic, 32768, "Speed", "SpeedV1", ["front"], some 1, 4294967295⟩
private def record2 : Topic :=
  ⟨{ topic with resource := 32769 }, 32769, "Accel", "AccelV1", ["front"], some 1, 0⟩
private def writer : Writer := ⟨7, ["b"], true, false⟩
private def other : Row := ⟨8, record, 10, none, .childReplicated⟩
private def db : Registry := { site }
private def sync := beginSync db 7 ⟨"leaf", by decide⟩ topic

#guard stub query = none
#guard stub { query with pattern := some method } = some .invalidArgument
#guard (start { query with pattern := some method } 0 []).complete
private def badType :=
  { query with recursive := false, pattern := some { method with service := 65535 } }
#guard stub badType == none
#guard (start badType 0 []).result == some (.error .invalidArgument)
#guard stub { query with pattern := none } = some .invalidArgument
#guard (visit localSearch 1 .finish).result = none
#guard remaining complete = 1
-- Half-open validity `[received, untilMs)` — fresh at 499, expired at 500!
#guard (visit complete 499 .finish).result = some (.data [.service instanceUri])
#guard (visit (start { query with recursive := false, pattern := some method } 0 [localHit])
  0 .finish).result == some (.error .notFound)
#guard (visit complete 500 .finish).result = some (.error .notFound)
#guard (visit localSearch 501 .finish).result = some (.error .deadlineExceeded)
#guard !fresh 99 (fromParent 0 100 1 (.topic record))
#guard fresh 4294967294999 (fromParent 0 10 0 (.topic record))
#guard !fresh 4294967295000 (fromParent 0 10 0 (.topic record))
#guard produced 500 500
private def withOther := { db with rows := [other] }
#guard (replicate true writer 10 (some 1) [.put record] withOther).2.rows.length = 2
#guard (replicate true writer 10 (some 0) [⟨topic, none⟩] withOther).2.rows = [other]
#guard (replicate true writer 10 (some 0) [⟨topic, none⟩]
  { db with rows := [⟨7, record, 0, none, .childReplicated⟩, other] }).2.rows = [other]
#guard (replicate true { writer with directChild := false } 10 none [.put record] db).1.toOption =
  none
#guard (reexport 1001 ⟨7, record, 0, some 2000, .childReplicated⟩).isNone
-- Two matching topics share a wildcard pattern. Only the subsecond winner needs renewal.
private def topicsQuery : Query :=
  { query with method := .topics, pattern := some { topic with resource := 65535 } }
private def shortRow := fromParent 0 0 0 (.topic { record with ttl := 1 }) .localAuth
private def foreverRow := fromParent 0 0 0 (.topic record2) .localAuth
private def renewed := fromParent 101 101 0 (.topic { record with ttl := 6 }) .localAuth 1
private def two := start topicsQuery 0 [shortRow, foreverRow]
#guard (visit two 101 .finish).result == some (.error .unavailable)
#guard (visit two 101 (.finish fun _ => some (.branch renewed))).result ==
  some (.data [.topic { record with ttl := 6 }, .topic record2])
-- Reconciliation with explicit full-scope assurance & response origin.
private def later := { db with next := fun _ => 9 }
#guard (resync true sync 8 later (.success sync [record] true 8)).upward.length = 1
#guard (resync false sync 8 later (.success sync [record] true 8)).upward = []
#guard (resync true sync 8 withOther (.failure sync .notFound true)).rows = [other]
#guard !valid { query with pattern := some { method with instanceId := 0 } }
#guard stub { query with method := .topics, pattern := some topic } = none
#guard !Topic.valid { record with id := 9 }
#guard Topic.valid { record with permission := none }
#guard record != { record with resources := [] }
#guard { record with permission := none } != { record with permission := some 0 }
#guard (replicate true writer 0 none [.put { record with ttl := 1 }] db).2.rows.filter
  (current 1000) = []
#guard (replicate true writer 0 none [.put { record with uri := { topic with instanceId := 0 } }]
  db).1.toOption = none
private def one := resync false sync 8 db (.success sync [record] true 8)
private def syncTwo := beginSync one 8 ⟨"leaf2", by decide⟩ topic
private def both := resync false syncTwo 8 one (.success syncTwo [record] true 8)
#guard both.rows.map Row.child = [8, 7]
#guard both.upward.length = 1
#guard outbound localSearch = some grant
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
private def arrivals : List Event := [.ingress a .stored, .ingress b .stored, .egress a]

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
-- Failed replacement invalidates this key alone, even when stale reads are enabled.
private def failedStore :=
  step [topic, wrong.topic] (receive (receive empty a) wrong) (.ingress b .failed)
#guard failedStore topic = none
#guard failedStore wrong.topic = some wrong
#guard (get { localOnly with useStale := true } failedStore topic).status.code = .notFound

private def fixture : Publication :=
  { topic := { topic with host := "hub" }, id := uuid 0, data := some (7, []) }
private def fixtureAccess := { localOnly with permitted := [fixture.topic], staleBefore := 0 }

-- The response as format-neutral schema fields. Its exact protobuf octets are checked with the
-- Protobuf wire format in `UPProtocol.Examples.Wires`.
#guard payload [get fixtureAccess (receive empty fixture) fixture.topic] =
  [.message 2 [.message 1 (UPProtocol.Basics.uriFields "hub" 7 1 1 32768),
    .message 2 (UPProtocol.Basics.statusFields 0 none []),
    .message 3 [.message 1 [.message 1 [.fixed64 1 28672, .fixed64 2 9223372036854775808],
      .scalar 2 1, .message 3 (UPProtocol.Basics.uriFields "hub" 7 1 1 32768), .scalar 5 2,
      .scalar 6 0, .scalar 12 7], .bytes 2 []]]]

#guard match consume ⟨topic, { code := .ok }, some wrong⟩ with
  | .error .malformed => true
  | _ => false
#guard match consume (get localOnly empty topic) with
  | .error (.remote s) => s.code == .notFound
  | _ => false

end Cache

section UpwardDiscovery
--  (`dsn~dispatcher-rpc-error-commstatus-permission-denied~3`,
-- `dsn~dispatcher-rpc-error-commstatus-internal~3`), dispatcher-only authorization maps to
-- `PermissionDenied`, and unmapped send failures (`OutOfRange`) map to `Internal`.
#guard Streamer.code .routeUnauthorized == .permissionDenied
#guard Streamer.code (.failed .outOfRange) == .internal
#guard Streamer.code (.failed .unknown) == .unknown

--  (`def~discovery-upward-candidate-set~1`,
-- `dsn~discovery-upward-replication-branch-winner~1`,
-- `dsn~discovery-reconciliation-snapshot-branch-winners~1`,
-- `dsn~discovery-upward-replication-last-winner-removed~1`):
-- Grantee G1 (priority 0) beats grantee G2 (priority 1) and the lower-ranked child.
-- The remaining parent cache serves local queries only. Removal additionally requires a
-- live winner lost in the mutation and evidence the parent could still hold it.
private def upTopic : Uri := ⟨"ecu1", 0x8123, 1, 2, 0x8000⟩
private def upRec (perm : UInt32) : Discovery.Topic :=
  ⟨upTopic, 0x8000, "A", "Msg", [], some perm, 60⟩
private def upSite : Discovery.Site :=
  { host := ⟨"ecu1", by decide⟩, parent := some ⟨"domain", by decide⟩
    priority := fun w => if w == 2 then 1 else 0 }
private def upG1 := Discovery.fromParent 0 0 0 (.topic (upRec 3)) .directGrantee 0 0 none 1
private def upG2 := Discovery.fromParent 0 0 0 (.topic (upRec 1)) .directGrantee 0 1 none 2
private def upChild := Discovery.fromParent 0 0 0 (.topic (upRec 1)) .childReplicated 0 0 none 7
private def upParentCache :=
  Discovery.fromParent 0 0 5000 (.topic (upRec 1)) .parentCached 0 0 (some 5000) 99
private def upQ : Discovery.Query :=
  { site := upSite, policy := fun _ => .visible, method := .topics, pattern := some upTopic
    recursive := false, permitted := true, level := 1, ttl := 1000 }

#guard Discovery.upwardWinner upSite 100 upTopic [upParentCache, upChild, upG2, upG1] == some upG1
#guard Discovery.upwardWinner upSite 100 upTopic [upParentCache, upChild, upG2] == some upG2
#guard Discovery.upwardWinner upSite 100 upTopic [upParentCache, upChild] == some upChild
#guard Discovery.upwardWinner upSite 100 upTopic [upParentCache] == none
#guard Discovery.reconciliationSnapshot upQ 100 [upParentCache] == []
#guard (Discovery.select upQ 100 [upParentCache]).length == 1
private def previous : Discovery.Row := ⟨7, upRec 1, 0, some 60000, .childReplicated⟩
private def unsent : Discovery.Registry := { site := upSite, rows := [previous] }
#guard !Discovery.upwardRemovalNeeded unsent (unsent.reset 100) 100 upTopic
private def prior : Discovery.Registry :=
  { site := upSite, rows := [previous]
    sent := fun k => if k == upTopic then some previous else none
    advertised := fun k => if k == upTopic then [previous] else [] }
#guard Discovery.upwardRemovalNeeded prior (prior.reset 100) 100 upTopic
#guard !Discovery.upwardRemovalNeeded prior (prior.reset 60000) 60000 upTopic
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
private def recB := Discovery.fromParent 0 0 0 (.topic recRecB) .childReplicated 0 0 none 7
private def recWild : Uri := ⟨"ecu1", 0x8123, 1, 2, 0xFFFF⟩
private def recQ : Discovery.Query := { upQ with pattern := some recWild }
private def itemKeys : Discovery.Result → List Uri
  | .data xs => xs.map Discovery.Item.key
  | .error _ => []
#guard itemKeys (Discovery.resolve recQ 100 [upParentCache, recB] 1000) == [upTopic, recTopicB]
#guard itemKeys (Discovery.reconciliationResolve recQ 100 [upParentCache, recB] 1000) ==
  [recTopicB]
#guard Discovery.reconciliationResolve recQ 100 [upParentCache] 1000 == .error .notFound
#guard Discovery.resolve recQ 100 [upParentCache] 1000 != .error .notFound
end ReconciliationScoping

section ReconciliationPrecedence
-- Recognized parent reconciliation read with either `recursive` value versus an ordinary
-- recursive wildcard query (`dsn~discovery-query-evaluation-order~2`,
-- `dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
-- `dsn~discovery-recursive-async~5`, `dsn~discovery-reconciliation-snapshot-branch-winners~1`).
private def rpWild : Uri := ⟨"*", 0x8123, 1, 2, 0xFFFF⟩
private def rpRecFalse := { upQ with pattern := some rpWild, parentReconciliation := true }
private def rpRecTrue := { rpRecFalse with recursive := true }
private def rpOrdTrue := { rpRecTrue with parentReconciliation := false }
private def rpDomain : Discovery.Site :=
  { host := ⟨"domain", by decide⟩, parent := some ⟨"central", by decide⟩ }
private def rpDispatch : Discovery.Dispatch :=
  ⟨upSite.host, rpDomain.host, .topics, some rpWild, 100, 1000⟩
private def rpFinish : Discovery.Hop := .finish (fun _ => none)
-- With only parent-cached A at a non-root child, both reconciliation reads stay local
-- and return NotFound.
#guard Discovery.outbound (Discovery.start rpRecFalse 100 [upParentCache]) == none
#guard Discovery.outbound (Discovery.start rpRecTrue 100 [upParentCache]) == none
#guard (Discovery.visit (Discovery.start rpRecFalse 100 [upParentCache]) 100 rpFinish).result
  == some (.error .notFound)
#guard (Discovery.visit (Discovery.start rpRecTrue 100 [upParentCache]) 100 rpFinish).result
  == some (.error .notFound)
-- With live branch B added: both reconciliation reads stay local-only and return [B] only.
#guard ((Discovery.visit (Discovery.start rpRecFalse 100 [upParentCache, recB]) 100
  rpFinish).result.map itemKeys) == some [recTopicB]
#guard ((Discovery.visit (Discovery.start rpRecTrue 100 [upParentCache, recB]) 100
  rpFinish).result.map itemKeys) == some [recTopicB]
-- Ordinary recursive wildcard caller at non-root child: ascends, waits for parent branch, and
-- times out with DeadlineExceeded rather than returning [A] or NotFound.
#guard Discovery.outbound (Discovery.start rpOrdTrue 100 [upParentCache]) == some rpDispatch
#guard (Discovery.visit (Discovery.start rpOrdTrue 100 [upParentCache]) 100 rpFinish).result
  == none
#guard (Discovery.visit (Discovery.start rpOrdTrue 100 [upParentCache]) 1101 rpFinish).result
  == some (.error .deadlineExceeded)
-- Stage 5 `dsn~discovery-recursive-async~5`: parent reply lacking assured full visibility
-- terminates immediately as a failed branch (`Unavailable`), never returning partial local data.
#guard (Discovery.visit (Discovery.start rpOrdTrue 100 [upParentCache]) 150
  (.parent ⟨rpDomain, [recB], ⟨rpDispatch, false⟩, none⟩)).result == some (.error .unavailable)
end ReconciliationPrecedence

section DeadlinesDiscoveryAndRetries
-- Strict `t > D` deadline boundary; delivery at exact equality
-- `t = D` succeeds, while abandoning at `t = D + 1` commits `DeadlineExceeded` first.
private def t1bRequest (prot : Bool) : Rpc.Request :=
  ⟨0, 100, method, client, 10, .cs4, none, prot, false⟩

private def t1bCall : Rpc.Invocation := { method, source := client, micros := 10000 }
private def t1bStart : Rpc.Slot :=
  Rpc.drive (Rpc.beginCall 0 0 100 t1bCall) 0 100 (.submit .ok)
private def t1bOkResp : Rpc.Response :=
  ⟨1, 0, method, client, 10, .cs4, some (RawCode.ofUCode .ok), some [1], none⟩
#guard (Rpc.drive t1bStart 0 110 (.response
    (checkedArrival (t1bRequest false) 1 100 110 110 t1bOkResp .plain .plainChecked))).outcome ==
  some (.delivered ⟨0, some [1], none, none, none, none⟩) &&
  (Rpc.drive t1bStart 0 111 (.abandon {})).outcome ==
  some (.delivered (Rpc.Delivery.ofUCode .deadlineExceeded))

-- Competing events at D = 110. Fire the live waiter's timer, then try each order of
-- acceptance and explicit abandonment. A committed delivery survives later handle disposal.
private def atDeadline (es : List Rpc.Action) : Rpc.Slot :=
  es.foldl (fun s a => Rpc.drive s 0 110 a) (Rpc.drive t1bStart 0 100 (.register 9))
private def acceptAtD : Rpc.Action :=
  .response (checkedArrival (t1bRequest false) 1 100 110 110 t1bOkResp .plain .plainChecked)
private def cancelAtD : Rpc.Action := .abandon {}
#guard (atDeadline [.fire 1]).wakes == [9] && (atDeadline [.fire 1]).outcome.isNone
#guard (atDeadline [.fire 1, acceptAtD]).outcome == some (.delivered (Rpc.consume t1bOkResp))
#guard (atDeadline [cancelAtD, acceptAtD]).outcome == some .abandoned
#guard (atDeadline [acceptAtD, cancelAtD]).outcome == some (.delivered (Rpc.consume t1bOkResp))
#guard (atDeadline [acceptAtD, cancelAtD]).dropped
#guard (atDeadline [.clockFailed, acceptAtD]).outcome ==
  some (.delivered (Rpc.Delivery.ofUCode .deadlineExceeded))

-- Failed required deadline-clock read records `clockFailed = true`
-- and `DeadlineExceeded` while preserving the last admitted advisory ahead of ordinary refusals.
private def t1bProt : Rpc.Slot :=
  Rpc.drive (Rpc.beginCall 0 0 100 { t1bCall with protectedRoute := true }) 0 100 (.submit .ok)
private def t1bAdv : Rpc.Response :=
  { t1bOkResp with code := some (RawCode.ofUCode .aborted), body := none }
private def t1bOrd : Rpc.Response :=
  { t1bOkResp with code := some (RawCode.ofUCode .aborted) }
private def t1bClockSlot : Rpc.Slot :=
  Rpc.drive (Rpc.drive (Rpc.drive t1bProt 0 101 (.response
    (checkedArrival (t1bRequest true) 1 100 101 101 t1bAdv .header (.advisory .aborted 5))))
    0 102 (.response
      (checkedArrival (t1bRequest true) 2 100 102 102 t1bOrd .header
        (.rejected .unauthenticated))))
    0 103 .clockFailed
#guard t1bClockSlot.clockFailed &&
  t1bClockSlot.outcome == some (.delivered { code := 4, timeout := some (.advisory 5) }) &&
  Rpc.timeoutReason t1bClockSlot == .advisory 5

-- A proposed refusal tag cannot supply missing admission evidence. Check the exact
-- copy, the kind and the effective outer status independently on the protected route.
private def refusalAtD (k : Nat) (code : Option RawCode) : Rpc.Arrival :=
  checkedArrival (t1bRequest true) 1 100 110 110
    { t1bOkResp with code, body := none } .header (.final .aborted k)
private def tryRefusal (a : Rpc.Arrival) := Rpc.drive t1bProt 0 110 (.response a)
#guard (tryRefusal (refusalAtD 999 (some 10))).lastRefusal == some .corrupt
#guard (tryRefusal (refusalAtD 1 none)).lastRefusal == some .statusMismatch
#guard (tryRefusal (refusalAtD 1 (some 0))).outcome.isNone
#guard (tryRefusal (refusalAtD 1 (some 10))).outcome ==
  some (.delivered { code := 10, finalRefusalKind := some 1 })
#guard (tryRefusal (refusalAtD 1 (some 0))).lastRefusal == some .statusMismatch
#guard let x := refusalAtD 1 (some 10)
  let s := tryRefusal { x with packet := { x.packet with serial := 2 } }
  s.outcome.isNone && s.processed.isEmpty

-- Distinct equal-rank writers on one topic produce an order-
-- independent deterministic winner in `Discovery.upwardWinner`.
private def t1bTopic : Uri := ⟨"ecu1", 0x8123, 1, 2, 0x8002⟩
private def t1bRec (p : UInt32) : Discovery.Topic :=
  ⟨t1bTopic, 0x8002, "T", "Msg", [], some p, 60⟩
private def tiedSite := { upSite with priority := fun _ => 0 }
private def t1bW1 := Discovery.fromParent 0 0 0 (.topic (t1bRec 2)) .directGrantee 0 0 none 1
private def t1bW2 := Discovery.fromParent 0 0 0 (.topic (t1bRec 1)) .directGrantee 0 0 none 2
#guard Discovery.upwardWinner tiedSite 100 t1bTopic [t1bW1, t1bW2] == some t1bW1 &&
  Discovery.upwardWinner tiedSite 100 t1bTopic [t1bW2, t1bW1] == some t1bW1

-- Only an encodable winner becomes fresh parent data. The first hop loses a whole second.
private def t1bParentLocal : Discovery.Entry := { t1bW1 with provenance := .localAuth }
private def asFresh (e : Discovery.Entry) :=
  Discovery.encodeHop tiedSite 100 100 1000 (e.qualify rpDomain.host)
#guard (asFresh t1bParentLocal).map (·.provenance) == some .parentFresh &&
  (asFresh t1bW1).map (·.provenance) == some .parentFresh &&
  (asFresh { t1bW1 with provenance := .parentCached }).map (·.provenance) == some .parentFresh
#guard Discovery.Provenance.inBranch .localAuth &&
  (asFresh t1bParentLocal).any (fun e => !e.provenance.inBranch && e.metadataUntil == some 59100)

-- Stop retry retains the logical stop command identity `stopCmdOf`.
-- Settlement is attributed to the logical stop at `U1`, observed at the exact boundary `t = D`
-- BEFORE `U2` arrives; `U2` is then idempotent (no send, debt or second settlement).
private def t1bSubPol : Subscription.Policy := { orderedPeer := false, rpcTimeout := some 360000 }
private def t1bRetry : List Subscription.Event :=
  [.join 1 {}, .leave 1, .tick 300000, .timer 1, .queue 1, .retry 1]
-- Supplied service timeout at 300000 leaves the first RPC eligible through 360000.
private def t1bRetrySt := Subscription.run t1bSubPol t1bRetry
private def t1bU1 := Subscription.run t1bSubPol (t1bRetry ++ [.tick 360000, .reply 1 .confirmed])
private def t1bSettled := Subscription.run t1bSubPol
  (t1bRetry ++ [.tick 360000, .reply 1 .confirmed, .reply 2 .confirmed])
#guard t1bRetrySt.stopCmdOf 1 == some 0 && t1bRetrySt.stopCmdOf 2 == some 0
-- Control: before `U1` the stop is pending, the retry sibling is live and debt is owed.
#guard t1bRetrySt.pendingStops == [0] && t1bRetrySt.debt &&
  t1bRetrySt.calls.map (·.id) == [2] && t1bRetrySt.settledStops.isEmpty
#guard let late := Subscription.run t1bSubPol (t1bRetry ++ [.tick 360001, .reply 1 .confirmed])
  late.debt && late.calls.map (·.id) == [2] && late.settledStops.isEmpty
-- After `U1` alone: settled `[0]`, no pending sibling, no debt.
#guard t1bU1.settledStops == [0] && t1bU1.pendingStops.isEmpty && t1bU1.calls.isEmpty &&
  !t1bU1.debt
-- `U2` adds no send, transmission, debt or second settlement.
#guard t1bSettled.settledStops == [0] && !t1bSettled.debt && t1bSettled.calls.isEmpty &&
  Subscription.sends t1bSettled == Subscription.sends t1bU1 &&
  Subscription.wireSends t1bSettled == Subscription.wireSends t1bU1
end DeadlinesDiscoveryAndRetries

end UPProtocol.Execution.Examples

/-! ## Wire authority host grammar

The guards check the host grammar and the 128-character authority limit
for both standalone hosts and topic URIs. -/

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

/-! ## Cross-layer authority and schema-field regressions -/

#guard !validHost "[::1_2.0.0.1]"
#guard (Uri.checked "[::1_2.0.0.1]" 1 1 1 1).isNone = true
#guard (Uri.checked "[::2_5.0.0.1]" 1 1 1 0x8000).isNone = true
#guard (Uri.checked "[::ffff:192.0.2.1]" 1 1 1 0x8000).isSome = true

private def sharedAuthorityCases : List (String × Bool) :=
  [ ("", true), ("*", true), ("a*b", false), ("**", false),
    ("vcu.example", true), ("192.0.2.1", true), ("VCU.example", false),
    ("host:80", false), ("a/b", false), ("é", false),
    ("[::1_2.0.0.1]", false), ("[::2_5.0.0.1]", false), ("[::01.0.0.1]", false),
    ("[::ffff:192.0.2.1]", true), ("[::ffff:0.0.0.0]", true),
    ("[::ffff:256.0.0.1]", false), ("[::ffff:.1.1.1]", false),
    ("[2001:db8::1]", true), ("[2001:DB8::1]", true),
    ("[1:2:3:4:5:6:7:8]", true), ("[1::2::3]", false),
    ("[1:2:3:4:5:6:7:8::]", false), ("[::1]:80", false), ("[::1%25en0]", false),
    ("[v1.a:b]", true), ("[V1.fe80:1]", true), ("[v.a]", false), ("[v1.]", false),
    ("[v1.a/b]", false),
    (String.ofList (List.replicate 128 'a'), true),
    (String.ofList (List.replicate 129 'a'), false) ]

#guard sharedAuthorityCases.all fun (s, ok) =>
  validHost s == ok && (Uri.mk s 1 1 1 1).valid == ok &&
    (Uri.mk s 1 1 1 1).toBasics.wellFormed == ok

-- Execution payloads are format-neutral schema fields; byte rendering and decode equivalence
-- belong to each serialized wire format under `UPProtocol.Wires` (for example
-- `UPProtocol.Thm.Wires.Protobuf.uriFields_decode_equiv`).
#guard (Status.fields ⟨.ok, none, []⟩) = [.scalar 1 0]
#guard let u0 : Uri := ⟨"", 0, 0, 0, 0⟩
  u0.fields = UPProtocol.Basics.uriFields "" 0 0 0 0
#guard let st : Status := ⟨.unavailable, some "offline", [[10, 1, 97]]⟩
  st.fields = [.scalar 1 14, .bytes 2 "offline".toUTF8.data.toList, .bytes 3 [10, 1, 97]]

end UPProtocol.Execution
