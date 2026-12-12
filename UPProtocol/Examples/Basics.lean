import UPProtocol.Spec.Basics

/-!
# Executable Basics walkthrough

## Main definitions
Run the scenarios in order, from decoding through runtime accounting and cleanup.

## Main theorems
See `UPProtocol.Thm.Basics` for general laws. These guards exercise concrete decisions.

## up-spec References
basics/uri.adoc `dsn~uri-path-mapping~4`, basics/uuid.adoc `dsn~uuid-spec~2`,
basics/uattributes.adoc `def~umessage-send-validation-set~1`,
basics/ownership.adoc `req~sdk-owned-frame-held-not-reused~1`,
basics/resources/startup-memory.adoc `req~sdk-memory-within-region~1`,
basics/resources/heap-classes-and-permits.adoc `req~sdk-heap-route-class-checked~1`.
-/

namespace UPProtocol.Basics.Examples

section Address
open UUri

private def localMethod : UUri := ⟨"", 0xC0, 1, 3, 0xF1⟩

#guard fromFields? "" 1 0 0 0 = some ⟨"", 1, 0, 0, 0⟩
#guard !(UUri.mk "" 1 0 0 0).wellFormed
#guard fromFields? "" 65536 1 0 0 = none
#guard fromFields? "" 1 65536 1 0 = none
#guard fromFields? "" 1 1 256 0 = none
#guard fromFields? "" 1 1 1 65536 = none
#guard parse? "/00c0/0001/03/00f1" = some localMethod
#guard localMethod.canonical? = some "up:/C0/1/3/F1"
#guard localMethod.canonical? ≠ some "up:/00C0/1/3/f1"
#guard parse? "up:///C0/1/3/F1" = none
#guard parse? "up://VCU.example/C0/1/3/F1" = none
#guard parse? "/00001/1/3/F1" = none
#guard parse? "/1/0/3/F1" = none
#guard parse? "/1/1/3/F1?x" = none
#guard parse? "//vcu.example/B10/10A2/1A/8000" = some ⟨"vcu.example", 0xB10, 0x10A2, 0x1A, 0x8000⟩
#guard hostOnly "[::ffff:192.0.2.1]" && hostOnly "[v1.a:b]"
#guard !hostOnly "[1::2::3]" && !hostOnly "[1:2:3:4:5:6:7:8::]" && !hostOnly "[::1]:80"
#guard ({ localMethod with authorityName := String.ofList (List.replicate 128 'a') }).wellFormed
#guard !({ localMethod with authorityName := String.ofList (List.replicate 129 'a') }).wellFormed
#guard all.rawAccepts localMethod && !localMethod.rawAccepts all
#guard !localMethod.rawAccepts { localMethod with instanceId := anyId }
#guard !localMethod.rawAccepts { localMethod with authorityName := "*" }
#guard !localMethod.rawAccepts { localMethod with resourceId := 0xFFFF }
#guard ({ localMethod with resourceId := 0x7FFF }).method
#guard ({ localMethod with resourceId := 0x8000 }).topic
#guard ({ localMethod with resourceId := 0xFFFE }).topic
#guard ¬all.topic

#guard all.checkedMatch { localMethod with instanceId := 0 } = none
#guard all.checkedMatch localMethod = some true
#guard localMethod.checkedMatch { localMethod with resourceId := 1 } = some false
#guard parse? "UP:/a/1/f/00Ff" = some ⟨"", 10, 1, 15, 255⟩
#guard !hostOnly "[::ffff:01.1.1.1]" && !hostOnly "[::ffff:.1.1.1]"
#guard !hostOnly "é" && !hostOnly "[::1%25en0]"
#guard !hostOnly "[1:2:3:4:5:6:7:8:9]" && hostOnly "[1:2:3:4:5:6:7:8]"
#guard hasCategory "acme.MyService" && !hasCategory "MyService"
#guard version? 254 = some 254 && (version? 255).isNone && (version? 256).isNone

end Address

section Identifier
open V7

private def sample : V7 := ⟨0x0190F0A41B2C, 0xD3E, 0x0F40123456789ABC⟩
private def first : V7 := ⟨1000, 0, 42⟩
private def lastTick : V7 := ⟨1000, 4095, 42⟩

#guard sample.pack = UUID.mk 0x0190F0A41B2C7D3E 0x8F40123456789ABC
#guard sample.pack.timestamp = 1722024205100
#guard sample.pack.isV7
#guard !(UUID.mk 0x550E8400E29B41D4 0xA716446655440000).isV7
#guard !(UUID.mk 0x7000 0xC000000000000000).isV7
#guard first.next? 1000 0 = some ⟨1000, 1, 0⟩
#guard first.next? 999 1 = none
#guard lastTick.next? 1000 1 = none
#guard lastTick.next? 1001 1 = some ⟨1001, 0, 1⟩
#guard !first.pack.expired none 1000000
#guard !first.pack.expired (some 0) 1000000
#guard !first.pack.expired (some 500) 1500
#guard first.pack.expired (some 500) 1501
#guard !(V7.mk 0xFFFFFFFFFFFF 0 0).pack.expired (some 0xFFFFFFFF) (0xFFFFFFFFFFFF + 0xFFFFFFFF)

#guard issue? [] 0 0 1 = some ⟨0, 0, 1⟩
#guard issue? [] 0 (2^48 - 1) (2^62 - 1) = some ⟨0xffffffffffff, 0, 2^62 - 1⟩
#guard issue? [] 0 (2^48) 0 = none
#guard issue? [] 0 0 (2^62) = none
#guard issue? [first] 0 1000 7 = none
#guard issue? [first] 1 1000 7 = some ⟨1000, 1, 7⟩
#guard issue? [lastTick] 1 1000 7 = none
#guard issue? [lastTick] 1 999 7 = none
#guard issue? [lastTick] 1 1001 7 = some ⟨1001, 0, 7⟩
#guard (UUID.mk 0x17000 0x8010101010101a1a).text = "00000000-0001-7000-8010-101010101a1a"
#guard UUID.parse? "550E8400-E29B-41D4-A716-446655440000" =
  some ⟨0x550E8400E29B41D4, 0xA716446655440000⟩
#guard UUID.parse? "00000000-0001-7000-8010-101010101a1g" = none
#guard UUID.parse? "0000000-00001-7000-8010-101010101a1a" = none
#guard UUID.parse? "{00000000-0001-7000-8010-101010101a1a}" = none

end Identifier

section Encoding
open Proto

#guard uuid ⟨0, 0⟩ = []
#guard uuid ⟨0x102, 0⟩ = [9, 2, 1, 0, 0, 0, 0, 0, 0]
#guard uuid? [17, 3, 0, 0, 0, 0, 0, 0, 0] = some ⟨0, 3⟩
#guard uuid? [9, 1] = none
#guard uuid? [8, 1] = none
#guard uri? .current [10, 0, 16, 1, 24, 1, 32, 1, 40, 251, 195, 2] =
  some ⟨"", 1, 1, 1, 0xa1fb⟩
#guard uri? .current [16, 128, 128, 4] = none
#guard uri? .current [10, 2, 97] = none
#guard uri? .current [10, 1, 255] = none
#guard uri? .current [16, 1, 24, 1, 32, 1] = some ⟨"", 1, 1, 1, 0⟩
#guard uri? .packedAdapter [16, 1, 24, 1, 32, 1] = some ⟨"", 1, 0, 1, 1⟩
#guard uri? .packedAdapter [24, 1] = none
private def uris : List UUri := [⟨"vcu.my_vin", 257, 420, 1, 32768⟩, UUri.all, localMethod]
#guard batch? .current (batch uris).length (batch uris) = some uris
#guard batch? .current 1 [10, 2, 0] = none
private def detail : UStatus := ⟨.unavailable, some "offline", [[10, 1, 97]]⟩
#guard status? (status detail) = some detail
#guard status? [8, 14] = some { code := .unavailable }
#guard status? [8] = none

end Encoding

section Messaging
open Rpc

private def topic : UUri := ⟨"vehicle", 1, 1, 1, 32768⟩
private def client : UUri := ⟨"", 1, 1, 1, 0⟩
private def request : UAttributes :=
  { kind := .request, id := some first.pack, source := some client, sink := some localMethod,
    priority := 5, ttl := 10 }
private def call : UMessage := ⟨some request, none⟩
private def responseId := (V7.mk 1005 0 7).pack
private def answer := reply request responseId .empty
private def published : UAttributes :=
  { kind := .publish, id := some first.pack, source := some topic }
private def checkRequest (a : UAttributes) : Bool := canSend ⟨some a, none⟩

#guard !canSend ⟨none, none⟩
#guard canSend call && canSend answer && checkRequest published
#guard checkRequest { published with sink := some { UUri.all with authorityName := "fleet" } }
#guard !checkRequest { published with sink := some UUri.all }
#guard !checkRequest { published with sink := some { UUri.all with authorityName := "" } }
#guard checkRequest { published with kind := .notification, sink := some client }
#guard !checkRequest { published with kind := .notification }
#guard !checkRequest { published with permissionLevel := some 0 }
#guard !checkRequest { published with token := some "" }
#guard !checkRequest { request with commstatus := some 0 }
#guard !checkRequest { request with requestId := some responseId }
#guard !checkRequest { request with ttl := 0 }
#guard !checkRequest { request with priority := 0 }
#guard !checkRequest { request with priority := 4 }
#guard !checkRequest { request with priority := 8 }
#guard checkRequest { published with priority := -1 }
#guard !checkRequest { request with source := some UUri.all }
#guard !checkRequest { request with id := some ⟨0, 0⟩ }
#guard !checkRequest { request with traceparent := some "!" }
#guard checkRequest { request with traceparent := some "" }
#guard traceValue "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
#guard !traceValue "00-4BF92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
#guard !traceValue "00-00000000000000000000000000000000-00f067aa0ba902b7-01"
#guard !traceValue "00-4bf92f3577b34da6a3ce929d0e0e4736-0000000000000000-01"
#guard !traceValue "ff-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
#guard !traceValue "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-x"
#guard traceValue "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-x"
#guard (decode? { encode request with kind := -1 }).isNone
#guard (decode? { encode request with kind := 5 }).isNone
#guard (decode? { encode request with kind := 0 }).any (fun a => !checkRequest a)
#guard (decode? { encode request with encoding := some 65536 }).isNone
#guard (decode? { encode request with encoding := some 65535 }).isSome
#guard (decode? { encode request with commstatus := some (-10) }).bind (·.commstatus) =
  some (-10)
#guard encode { request with permissionLevel := some 0 } ≠ encode request
#guard descriptor .request = (2, some "up-req.v1")
#guard descriptor .notification = (4, some "up-not.v1")
#guard effectivePriority 0 = 2 && originatePriority none = 5
#guard Proto.scalar 48 0 = []
#guard canSend ⟨some { published with encoding := some 65535 }, some []⟩
#guard !canSend ⟨some published, some []⟩
#guard !checkRequest { published with encoding := some 0 }
#guard send ⟨none, none⟩ (some (.aborted, 12)) false (some (.unavailable, 13)) = .invalid
#guard send call (some (.aborted, 12)) false none = .earlier .aborted 12
#guard send call none false (some (.unavailable, 13)) = .outOfRange
#guard send call none true (some (.unavailable, 13)) = .runtime .unavailable 13
#guard send call none true none = .handed call

private def alter (f : UAttributes → UAttributes) (m : UMessage) : UMessage :=
  { m with attributes := m.attributes.map f }
private def badJson : UMessage :=
  { alter (fun a => { a with encoding := some 3 }) answer with payload := some [255] }
private def offline := Outcome.offline (some (none, []))
private def unavailable := reply request responseId offline
private def unknown := alter (fun a => { a with commstatus := some 99 }) answer
private def missing := alter (fun a => { a with commstatus := none }) answer
private def wrongId := alter (fun a => { a with requestId := some responseId }) answer

#guard canSend badJson && !conforms request .empty badJson
#guard conforms request .empty answer && answer.payload == some []
#guard answer.attributes.bind (·.encoding) = some 2
#guard unavailable.payload = some [8, 14]
#guard conforms request offline unavailable
#guard !conforms request offline { unavailable with payload := some [8, 3] }
#guard !conforms request (.reading 42) { answer with payload := some [8, 41] }
#guard (reply request responseId (.reading 42)).payload = some [8, 42]
#guard conforms request (.offline none) (reply request responseId (.offline none))
#guard consume request unavailable true = some (.failed 14 (some { code := .unavailable }))
#guard consume request unavailable false = some (.failed 14 none)
#guard consume request unknown true = some (.failed 99 (some { code := .ok }))
#guard consume request missing true = some (.success (some []))
#guard consume request wrongId true = none
#guard canSend (alter (fun a => { a with ttl := 0, priority := 0 }) answer)
#guard !canSend (alter (fun a => { a with token := some "" }) answer)
#guard !canSend (alter (fun a => { a with requestId := none }) answer)
#guard !canSend (alter (fun a => { a with requestId := some ⟨0, 0⟩ }) answer)
#guard (produce? call .empty [] 0 1005 7).isSome
#guard (produce? call .empty [] 0 1000 42).isNone
#guard (produce? call .empty [⟨1005, 0, 7⟩] 0 1005 7).isNone

private def observeCall (clock : Clock) (events : List (Nat × Nat × Rpc.Event)) :
    Option Rpc.Result := do
  let active ← start? call clock
  let .done r := events.foldl (fun c e => advance e.1 e.2.1 e.2.2 c) active | none
  return r

#guard (deliver? call 1010).isSome && (deliver? call 1011).isNone
#guard (deliver? answer 1011).isSome && (deliver? answer 1016).isNone
#guard observeCall .wall [(1010, 500, .received answer), (3000, 2000, .observe)] =
  some (.success (some []))
#guard observeCall .wall [(1011, 500, .received answer)] = some .timeout
#guard observeCall (.monotonic 490) [(1011, 500, .received answer)] = some (.success (some []))
#guard observeCall (.monotonic 490) [(1008, 501, .received answer)] = some .timeout
#guard observeCall .wall [(1008, 0, .received wrongId)] = none
#guard observeCall .wall [(1002, 0, .stop .cancelled), (1011, 0, .observe)] =
  some (.stopped .cancelled)
#guard waitResult 8 9 "passed" none (some "late") = some "passed"
#guard waitResult 8 9 "passed" (some "accepted") none = some "accepted"

end Messaging

section Slots
open Ownership

private def key : Key := ⟨1, 2⟩
private def lease : Token := ⟨key, 1, 0, 9⟩
private def other : Token := ⟨key, 1, 1, 8⟩
private def publish : List Ownership.Event := [.grant 2, .write 2 1 answer, .expose 2 1 2]
private def failed := publish ++ [.deliver 9, .finish 1 .unavailable]
private def drained := failed ++ [.discard, .release 9 lease true]
private def execute (es : List Ownership.Event) := run key {} es

#guard (ownedSend 3 3 answer true).accessible (.original 3) = none
#guard (ownedSend 3 3 answer true).accessible (.copy 3) = some answer
#guard (ownedSend 3 3 answer false).returned = some (.original 3, answer)
#guard (ownedSend 3 3 call false).returned = some (.original 3, call)
#guard (execute failed).any (fun s => decide (read? s 9 lease = some answer))
#guard (execute failed).any (fun s => (read? s 8 lease).isNone)
#guard (execute (failed ++ [.grant 3])).isNone
#guard (execute (failed ++ [.write 2 1 call])).isNone
#guard (execute (failed ++ [.release 9 lease false, .grant 3])).isNone
#guard (execute (drained ++ [.grant 3])).isNone
#guard (execute (drained ++ [.complete lease, .grant 3])).isSome
#guard (execute (drained ++ [.complete lease, .complete lease])).isNone
#guard (execute (failed ++ [.deliver 8, .release 9 lease false])).any
  (fun s => decide (read? s 8 other = some answer))
#guard (execute (failed ++ [.release 9 lease false, .deliver 9])).any
  (fun s => (read? s 9 lease).isNone)
#guard (execute (failed ++ [.release 9 lease false, .deliver 9, .release 9 lease false])).isNone
#guard (execute [.grant 1, .giveBack 1 1, .grant 1, .giveBack 1 1]).isNone
#guard (execute [.grant 1, .write 1 1 answer, .expose 1 1 0, .finish 1 .aborted, .grant 2]).isSome
#guard (execute (failed ++ [.decode 9 lease, .release 9 lease false, .discard, .grant 3])).any
  (fun s => decoded? s 9 lease == some [] && (decoded? s 8 lease).isNone)
#guard (execute (failed ++ [.decode 9 lease, .decode 9 lease])).isNone
#guard (execute (failed ++ [.release 9 { lease with key := ⟨2, 2⟩ } false])).isNone

end Slots

section Memory
open Startup

private def region : Region := ⟨1, 64, 64, 8⟩
private def fragmented : Figures := { regions := [region, ⟨2, 256, 64, 0⟩] }
private def fitsOne : Object := ⟨1, 1, 72, 56, 8⟩
private def placed := { fragmented with objects := [fitsOne] }
private def startMemory : Memory := { linked := fragmented }
private def walk (es : List Startup.Event) : Memory := es.foldl step startMemory
private def twoOps : List Startup.Event := [.beginOp 1, .beginOp 2, .startSeal, .observe 2]
private def waiting : List Startup.Event := [.beginOp 1, .request 1 11 2, .startSeal]
private def early := waiting ++ [.returned 11 2 (.region ⟨3, 320, 32, 0⟩), .complete]
private def late := early ++ [.finish 11 false]
private def finalReport := report (walk late) 100

#guard demand 10 3 8 2 5 = 44
#guard (reserve? fragmented { fitsOne with size := 96 }).isNone
#guard reserve? fragmented fitsOne = some placed
#guard (reserve? fragmented { fitsOne with start := 64 }).isNone
#guard (reserve? fragmented { fitsOne with start := 73, size := 4 }).isNone
#guard (reserve? placed { fitsOne with id := 2 }).isNone
#guard (reserve? fragmented { fitsOne with align := 0 }).isNone
#guard (reserve? { regions := [⟨1, 2^64 - 8, 16, 0⟩] }
  { fitsOne with start := 2^64 - 8, size := 16 }).isNone
#guard !(reachable (walk [.beginOp 1, .place fitsOne]) 1)
#guard reachable (walk [.beginOp 1, .place fitsOne, .startSeal, .complete, .initialize 1]) 1
#guard (walk (twoOps ++ [.place { fitsOne with id := 2 }])).stage 2 = some .sealed
#guard (walk (twoOps ++ [.place fitsOne, .complete])).linked = placed
#guard (walk (twoOps ++ [.complete, .place fitsOne])).linked = fragmented
#guard (walk (twoOps ++ [.request 1 11 2])).pending = []
#guard (walk [.startSeal, .complete, .beginOp 3]).stage 3 = none
#guard (walk early).pending.length = 1
#guard !(report (walk early) 100).final
#guard (walk late).stage 1 = some .unlinked
#guard finalReport.final && !finalReport.lowerBound && finalReport.bytes == 32
#guard finalReport.linked = fragmented
#guard (report (walk late) 32).lowerBound && (report (walk late) 16).bytes == 16
#guard (walk (late ++ [.returned 11 2 (.region region), .finish 11 false])).retained.length = 1
#guard (walk (waiting ++ [.returned 11 3 (.region region)])).pending.lookup 11 =
  some ⟨1, 2, .outstanding⟩
#guard (walk (waiting ++ [.returned 11 2 (.refusal .unavailable), .finish 11 false])).stage 1 =
  some (.denied .unavailable)
#guard (walk (waiting ++ [.finish 11 true, .complete])).stage 1 = some .abnormal
#guard (walk [.beginOp 1, .place fitsOne, .interrupt 1, .startSeal, .complete]).linked = placed
#guard (walk (waiting ++ [.returned 11 2 (.region ⟨3, 320, 32, 0⟩), .finish 11 false,
  .observe 1, .place fitsOne])).linked.regions.length = 3
#guard (walk [.beginOp 1, .request 1 11 2, .beginOp 2, .request 2 12 2, .startSeal, .complete,
  .returned 11 2 (.region region), .finish 11 false, .finish 11 false]).pending.length = 1

end Memory

section Fleet
open Transition

private def a : Input := ⟨1, 10, 4⟩
private def b : Input := ⟨2, 20, 4⟩
private def c : Input := ⟨3, 30, 5⟩
private def fleet : Fleet := { live := [a, b, c], memory := fun _ => startMemory }
private def one : Plan := { succeeded := [a], multi := false }
private def stopAtB : Plan := { succeeded := [a], failed := some b, later := [c] }
private def part := start fleet stopAtB

#guard (start? fleet { succeeded := [] }).isNone
#guard (start? fleet { succeeded := [a, a] }).isNone
#guard (start? fleet one).isSome
#guard (start? fleet stopAtB).isSome
#guard (prepare (start fleet one).fleet ⟨b⟩ 77).2
#guard !(prepare (start fleet one).fleet ⟨a⟩ 77).2
#guard (part.fleet.memory 4).phase = .sealing
#guard (return? part).isNone
#guard (return? (complete part)).isSome
#guard (complete part).fleet.entered = [a]
#guard (complete part).fleet.live = [c]
#guard ((complete part).fleet.memory 4).phase = .frozen
#guard ((complete part).fleet.memory 5).phase = .openMemory
#guard (register? (complete part).fleet ⟨4, 40, 4⟩).isNone
#guard (return? (complete (start fleet { succeeded := [a, b, c] }))).isSome

end Fleet

section HeapAdmission
open Heap HeapClass

private def safeEnd : Ending := ⟨some false, some false⟩
private def policy : Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    safeEnd, safeEnd, safeEnd, some [1, 2]⟩
private def waitingPolicy : Policy :=
  { policy with processLoss := none, acquisition := .unknown, release := .waits (some 42) none }
private def path : Heap.Path := ⟨31, 12, 4, 22, policy⟩
private def releasePath : Heap.Path := ⟨32, 15, 7, 23, waitingPolicy⟩
private def scope : Scope := ⟨9, .binding 8, peers, [path]⟩
private def permit : Permit := ⟨"lock-record", scope, .derived 1024, .derived 1280⟩
private def wrongBuild : Permit :=
  { permit with scope := { scope with config := { peers with build := "other" } } }
private def emptyEntry : Entry := { declaration := { stated := some .class1NoHeap } }
private def bindingEntry : Entry :=
  { middleware := some peers, paths := [path]
    declaration :=
      { stated := some .class2PermittedMiddleware, paths := [path], permit := some permit,
        domains := [(12, 4)] } }
private def destroying : Entry :=
  { endings := [releasePath]
    declaration :=
      { stated := some .class3SerializedAllocation, paths := [releasePath], domains := [(15, 7)] } }
private def wire : Wire := ⟨7, emptyEntry, emptyEntry, false, true⟩
private def nativeRoute : Route :=
  { id := 9, native := true, declared := some .class2PermittedMiddleware,
    transport := (8, bindingEntry), wires := [wire] }
private def mixed : Route :=
  { nativeRoute with
    native := false, declared := some .class3SerializedAllocation,
    wires := [{ wire with decoder := destroying }], setup := [(.source 35, waitingPolicy)],
    owned := [2], privateEndings := [2] }
private def withPermit (r : Route) (p : Option Permit) : Route :=
  let e := r.transport.2
  { r with transport := (8, { e with declaration := { e.declaration with permit := p } }) }
private def allowed (r : Route) (a : Attachment := .eachPart) : Bool :=
  (Heap.prepare r a).toOption.isSome
private def summary? (r : Route) : Option Heap.Report :=
  (Heap.prepare r .eachPart).toOption.map (fun cert => startupReport r cert)
private def obligation : Requirement := ⟨.decode 7, some 32, .survive, true, some 1⟩

#guard rank .class2PermittedMiddleware = 2 ∧ rank .class3SerializedAllocation = 3
#guard allowed nativeRoute
#guard allowed mixed
#guard (summary? mixed).any (fun summary => summary.bindingAllocates && summary.wireAllocates &&
  !summary.providerAllocates && summary.setup.length == 1 && summary.exposure.length == 1 &&
  summary.failures.length == 2 && summary.sites.length == 3)
#guard (summary? mixed).any (fun summary =>
  summary.sites.any (fun site => decide (site.entry.declaration.permit = some permit)))
#guard !allowed (withPermit mixed none)
#guard !allowed (withPermit nativeRoute (some wrongBuild))
#guard !allowed (withPermit nativeRoute (some { permit with peak := .measured 1280 }))
#guard !allowed (withPermit nativeRoute (some { permit with live := .absent }))
#guard !matchesScope scope { permit with scope := { scope with paths := [] } }
#guard !matchesScope scope
  { permit with scope := { scope with paths := [{ path with domain := 3 }] } }
#guard !matchesScope scope
  { permit with scope := { scope with paths := [{ path with trigger := 2 }] } }
#guard !matchesScope scope
  { permit with scope := { scope with paths := [{ path with contract := 9 }] } }
#guard !matchesScope scope
  { permit with scope := { scope with config := { peers with patch := "3" } } }
#guard !matchesScope scope
  { permit with scope := { scope with config := { peers with config := "q" } } }
#guard !allowed { nativeRoute with wires := [] }
#guard !allowed { nativeRoute with declared := some .class1NoHeap }
#guard !allowed { nativeRoute with declared := some .class3SerializedAllocation }
#guard !allowed { nativeRoute with providers := [(1, destroying)] }
#guard !allowed { nativeRoute with transport := (8, destroying) }
#guard allowed { nativeRoute with wires := [{ wire with encoder := destroying }] }
#guard !allowed { nativeRoute with wires := [{ wire with decoder := destroying }] }
private def absent : Entry := { declaration := { stated := none } }
private def missingHalf := { nativeRoute with wires := [{ wire with encoder := absent }] }
#guard issues missingHalf .eachPart = [⟨9, some (.encode 7), .missingClass⟩]
#guard issues { nativeRoute with transport := (8, { bindingEntry with dependencies := [4] }) }
  .eachPart = [⟨9, some (.binding 8), .dependency⟩]
#guard issues { nativeRoute with lazyPrimitives := [22] } .eachPart =
  [⟨9, none, .lazyState 22⟩]
#guard allowed { nativeRoute with lazyPrimitives := [22], forced := [22] }
#guard !allowed { mixed with privateEndings := [] }
#guard !allowed { mixed with guarantees := [obligation] }
#guard allowed { mixed with guarantees := [{ obligation with required := false }] }
#guard (summary? { mixed with guarantees := [{ obligation with required := false }] }).any
  (fun report => report.scopes.any (fun g => !g.established && !g.admitted && !g.request.required))
#guard !allowed { mixed with
  wires := [{ wire with decoder := { destroying with sharedAllocation := true } }] }
#guard !supports waitingPolicy .acquire && !supports waitingPolicy .release
#guard !supports waitingPolicy .survive && !supports waitingPolicy .recover

private def provider : Entry :=
  { bindingEntry with
    providerPolicy := some policy,
    declaration := { bindingEntry.declaration with policy := some policy, permit := none } }
private def providerRoute : Route :=
  { nativeRoute with native := false, transport := (8, emptyEntry), providers := [(1, provider)] }
private def attributed (p : Permit) : Entry :=
  { provider with declaration := { provider.declaration with permit := some p } }

#guard allowed providerRoute .bindingOnly && !allowed providerRoute .eachPart
#guard !allowed { providerRoute with providers := [(1, attributed permit)] }
#guard allowed { providerRoute with
  providers := [(1, attributed { permit with scope := { scope with actor := .provider 1 } })] }
#guard !allowed { providerRoute with native := true } .bindingOnly

end HeapAdmission

section Accounting
open Heap

private def requestFor (obj : Lifecycle) : Heap.Request := ⟨21, 42, path, obj, [42, 7]⟩
private def add (obj : Lifecycle) : Heap.Event := .reserve (requestFor obj) none
private def steady : List Heap.Event := (List.range 8).map fun i => add (.active i)
private def peak := steady ++ [add (.transition 1), add (.transition 2)]
private def held (es : List Heap.Event) := run? scope permit es
private def outcome (es : List Heap.Event) (e : Heap.Event) : Option Heap.Result :=
  (held es).map fun b => (Heap.step b e).2
private def grant : Ticket := ⟨scope, permit.name, 0, requestFor (.active 0)⟩
private def pending := [add (.active 0), Heap.Event.defer grant]
private def reissued := pending ++ [.finish grant, add (.active 0)]

#guard (initial? scope wrongBuild).isNone
#guard (initial? { scope with route := 10 } permit).isNone
#guard (initial? { scope with config := { peers with active := 1 } } permit).isNone
#guard outcome [] (add (.active 0)) = some (.granted grant)
#guard outcome [] (.reserve { requestFor (.active 0) with path := releasePath } none) =
  some (.refused .outside)
#guard outcome steady (add (.active 8)) = some (.refused .liveLimit)
#guard (held peak).any (fun b => b.held.length == 10 && activeCount b.held == 8)
#guard outcome peak (add (.transition 3)) = some (.refused .peak)
#guard outcome peak (add (.active 0)) = some (.refused .duplicate)
#guard outcome [add (.transition 1), add (.transition 2)] (add (.transition 3)) =
  some (.refused .overlapLimit)
#guard outcome pending (.defer grant) = some (.refused .invalidTicket)
#guard outcome pending (.release grant) = some (.refused .invalidTicket)
#guard outcome pending (.finish grant) = some .released
#guard outcome reissued (.finish grant) = some (.refused .invalidTicket)
#guard (held reissued).any (fun b => b.held.map (·.generation) == [1])
#guard outcome pending (.finish { grant with scope := { scope with route := 2 } }) =
  some (.refused .invalidTicket)
#guard (held pending).any (fun b => b.held.length == 1 && b.pending.length == 1)
#guard outcome pending (.reserve (requestFor (.active 1)) (some .resourceExhausted)) =
  some (.refused (.provider (requestFor (.active 1)) .resourceExhausted))
#guard (held (pending ++ [.reserve (requestFor (.active 1)) (some .unavailable)])).any
  (fun b => decide (b.held = [grant] ∧ b.pending = [grant]))

end Accounting
end UPProtocol.Basics.Examples
