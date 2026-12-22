import UPProtocol.Spec.Basics
import UPProtocol.Thm.Basics.UAttributes

/-!
# Executable Basics walkthrough

## Main definitions
Run the scenarios in order, from decoding through runtime accounting and cleanup.

## Main theorems
See `UPProtocol.Thm.Basics` for general laws. These guards exercise concrete decisions.

## up-spec References
basics/uri.adoc `dsn~uri-path-mapping~4`, basics/uuid.adoc `dsn~uuid-spec~2`,
basics/uri.adoc `req~uri-entity-type-id-registry-assignment~1`,
basics/uattributes.adoc `def~umessage-send-validation-set~2`,
`dsn~up-attributes-response-commstatus-default~1`, `dsn~up-attributes-ttl-timeout~3`,
basics/error_model.adoc `dsn~service-error-model-success-commstatus~1`,
`dsn~service-error-model-success-payload~2`,
`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`,
basics/ownership.adoc `req~sdk-owned-frame-held-not-reused~3`,
basics/resources/startup-memory.adoc `req~sdk-memory-within-region~1`,
basics/resources/heap-classes-and-permits.adoc `req~sdk-heap-route-class-checked~2`.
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

#guard eligible 0xFF = some .core && eligible 0x100 = some .covesa
#guard eligible 0xFFF = some .covesa && (eligible 0x1000).isNone && (eligible 0x7FFF).isNone
#guard eligible 0x8000 = some .vendor && eligible 0xFFFE = some .vendor
#guard (eligible 0xFFFF).isNone
#guard parse? "up://[2001:DB8::1]/1/1/1/1" = some ⟨"[2001:DB8::1]", 1, 1, 1, 1⟩
#guard (UUri.mk "[2001:DB8::1]" 1 1 1 1).canonical? = some "up://[2001:DB8::1]/1/1/1/1"
#guard !(UUri.mk "[2001:DB8::1]" 1 1 1 1).rawAccepts ⟨"[2001:db8::1]", 1, 1, 1, 1⟩

end Address

section Registries
open Registry

#guard nameValid .core "core.climate" && !nameValid .core "Core.climate" &&
  !nameValid .vendor "CoRe.climate"
#guard nameValid .vendor "corex.climate" && !nameValid .vendor "acme..climate"
#guard !nameValid .vendor "acme.é" && !nameValid .vendor "acme.climate/"
#guard nameAvailable [("Acme.Climate", 2)] .vendor "ACME.climate" 2
#guard !nameAvailable [("Acme.Climate", 2)] .vendor "ACME.climate" 3
#guard encodingClass 0 = .contract ∧ encodingClass 0x100 = .registry
#guard encodingClass 0xE123 = .reserved ∧ encodingClass 0xFFFF = .reserved
#guard encodingClass 0xF042 = .privateUse ∧ encodingClass 0xFFFE = .privateUse
#guard installLevel true 1 [some 0] && installLevel false 1 [none, some 1]
#guard !installLevel false 1 [some 2, none, some 0]

end Registries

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
#guard uri? .packedAdapter [16, 1, 24, 1, 32, 1] = none
#guard uri? .packedAdapter [10, 0, 16, 1, 24, 1, 32, 1] = some ⟨"", 1, 0, 1, 1⟩
#guard uri? .packedAdapter [24, 1] = none
#guard uri? .packedAdapter [16, 129, 128, 4, 24, 0] = none
#guard uri? .packedAdapter [16, 129, 128, 4, 32, 0] = none
#guard uri? .packedAdapter [10, 0, 16, 129, 128, 4, 24, 0, 32, 0] = some ⟨"", 1, 1, 0, 0⟩
#guard uri? .current [16, 1, 16, 2] = some ⟨"", 2, 0, 0, 0⟩
#guard [(16, 65536), (24, 65536), (32, 256), (40, 65536)].all fun pair =>
  let wide := scalar pair.1 pair.2
  let good := scalar pair.1 1
  (uri? .current (wide ++ good)).isNone && (uri? .current (good ++ wide)).isNone
private def uris : List UUri := [⟨"vcu.my_vin", 257, 420, 1, 32768⟩, UUri.all, localMethod]
#guard batch? .current (batch uris).length (batch uris) = some uris
#guard batch? .current 1 [10, 2, 0] = none
private def detail : UStatus := ⟨ofUCode .unavailable, some "offline", [[10, 1, 97]]⟩
#guard status? (status detail) = some detail
#guard status? [8, 14] = some { code := ofUCode .unavailable }
#guard status? [8] = none
-- The single byte 0x80 has no complete field key, so it is not an Any envelope.
#guard status? [8, 14, 26, 1, 128] = none
#guard !anyValid [128] && anyValid [10, 1, 97] && anyValid []
#guard status? [8, 17] = some { code := 17 } && (UStatus.mk 17 none []).ucode? == none

-- Round trips preserve optional defaults and unknown signed enums before kind validation.
private def nested : DecodedAttributes :=
  { id := some first.pack, kind := -1, source := some localMethod, sink := some localMethod,
    priority := -2, permissionLevel := some 0, commstatus := some (-17), requestId := some ⟨0, 0⟩,
    token := some "", traceparent := some "", encoding := some 0 }
#guard (writeAttributes? nested).bind (uattributes? .current) = some nested
#guard [none, some []].all fun payload =>
  let m : WireMessage := ⟨nested, payload⟩
  (writeMessage? m).any fun bs =>
    umessage? .current bs == some m && sendBytes .current bs none true none == some .invalid
#guard writeMessage? ⟨nested, none⟩ ≠ writeMessage? ⟨nested, some []⟩
#guard (writeStatus? detail).bind status? = some detail
#guard (writeStatus? { detail with details := [[128]] }).isNone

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
#guard !checkRequest { published with priority := -1 }
#guard !checkRequest { published with priority := 8 }
#guard !checkRequest { published with kind := .notification, sink := some client, priority := 8 }
#guard checkRequest { published with priority := 0 }
#guard checkRequest { published with priority := 7 }
#guard checkRequest { request with priority := 7 }
#guard priorityGuide .cs2 = some ("Operations, Administration, and Management", "OAM traffic")
#guard priorityGuide .cs3 = some ("Streaming of multimedia content", "Audio/Video frames")
#guard priorityGuide .cs5 = some ("Important", "Signaling")
#guard priorityGuide .cs6 = some ("Highest priority class", "Network control")
#guard !isWithinDeadline 999 8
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
-- A NUL, space or control character after a dash is outside the header character
-- domain for every version; an extension premise is applied only to the extension text.
#guard !traceValue "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-\x00"
#guard !traceValue "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a b"
#guard !traceValueWith (fun ext => ext == ['a', 'b'])
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-x"
#guard traceValueWith (fun ext => ext == ['a', '-', 'b'])
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a-b"
#guard (decode? { encode request with kind := -1 }).isNone
#guard (decode? { encode request with kind := 5 }).isNone
#guard (decode? { encode request with kind := 0 }).any (fun a => !checkRequest a)
#guard (decode? { encode request with encoding := some [65536] }).isNone
#guard (decode? (withEncoding (encode request) [65536, 1])).isNone
#guard (decode? (withEncoding (encode request) [1, 65536])).isNone
#guard (decode? (withEncoding (encode request) [1, 0])).bind (·.encoding) = some 0
#guard (decode? { encode request with encoding := some [65535] }).isSome
#guard (decode? { encode request with commstatus := some (-10) }).bind (·.commstatus) =
  some (-10)
#guard encode { request with permissionLevel := some 0 } ≠ encode request
#guard Registry.carried 0 { request with permissionLevel := some 0 }
#guard !Registry.carried 0 request
#guard descriptor .request = (2, some "up-req.v1")
#guard descriptor .notification = (4, some "up-not.v1")
#guard effectivePriority 0 = 2 && originatePriority none = 5
#guard Proto.scalar 48 0 = []
#guard canSend ⟨some { published with encoding := some 65535 }, some []⟩
#guard !canSend ⟨some published, some []⟩
#guard !checkRequest { published with encoding := some 0 }
private def aborted : RefusalCode := ⟨.aborted, by decide⟩
private def down : RefusalCode := ⟨.unavailable, by decide⟩
#guard (refusal? .ok).isNone
#guard refusal? .aborted = some aborted
#guard sendRaw { encode request with kind := 99 } none none true none = .invalid
#guard sendRaw { encode request with kind := 0 } none (some (aborted, 12)) false none = .invalid
#guard sendRaw (encode request) none none true none = .handed call
#guard (Proto.writeMessage? ⟨{ toDecoded request with kind := -1 }, none⟩).any fun bs =>
  sendBytes .current bs none true none == some .invalid
#guard send ⟨none, none⟩ (some (aborted, 12)) false (some (down, 13)) = .invalid
#guard send call (some (aborted, 12)) false none = .earlier aborted 12
#guard send call none false (some (down, 13)) = .outOfRange
#guard send call none true (some (down, 13)) = .runtime down 13
#guard send call none true none = .handed call

-- Both observations come from the same valid request and the same runtime failure.
#guard let failure := some (down, 13)
       let before := executeSend call none true failure .preHandover
       let after := executeSend call none true failure .postHandover
       !before.handedOver && after.handedOver && before.decision == after.decision &&
         after.decision == send call none true failure && after.decision == .runtime down 13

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
#guard consume request unavailable true =
  some (.failed 14 (.matched { code := Proto.ofUCode .unavailable }))
#guard consume request unavailable false = some (.failed 14 .absent)
#guard consume request unknown true = some (.failed 99 (.diagnosticOnly { code := 0 }))
#guard consume request { unavailable with payload := some [8, 3] } true =
  some (.failed 14 (.diagnosticOnly { code := 3 }))
#guard consume request { unavailable with payload := some [8] } true = some (.failed 14 .absent)
#guard consume request { unknown with payload := some [8, 99] } true =
  some (.failed 99 (.matched { code := 99 }))
#guard (produce? call offline [] 0 1005 7).any fun (out, _) =>
  out == unavailable && out.payload.bind Proto.status? == some { code := 14 }
#guard consume request missing true = some (.success (some []))
#guard consume request wrongId true = none
#guard canSend (alter (fun a => { a with ttl := 0, priority := 0 }) answer)
#guard !canSend (alter (fun a => { a with priority := 8 }) answer)
-- Priority and TTL copies are provider duties, not part of the client key.
#guard consume request (alter (fun a => { a with priority := 6 }) answer) true =
  some (.success (some []))
#guard consume request (alter (fun a => { a with ttl := 0 }) answer) true =
  some (.success (some []))
#guard !conforms request .empty (alter (fun a => { a with ttl := 0 }) answer)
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
#guard observeCall .wall [(1002, 0, .stop .cancel), (1011, 0, .observe)] =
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

private def intake : Intake := ⟨32, 64, 8, true, true, true⟩
private def region : Region := ⟨1, 64, 64, 8, intake, .staticNonHeap⟩
private def fragmented : Figures :=
  { budget := 128, regions := [region, ⟨2, 256, 64, 0, intake, .staticNonHeap⟩] }
private def fitsOne : Object := ⟨1, 1, 72, 56, 8, .other⟩
private def placed := { fragmented with objects := [fitsOne] }
private def backingEnd : Heap.Ending := ⟨some false, some false⟩
private def backingPolicy : Heap.Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    backingEnd, backingEnd, backingEnd, some [1]⟩
private def src2 : BackingSource := ⟨2, .staticNonHeap, backingPolicy, backingPolicy⟩
private def startMemory : Memory := { linked := fragmented, sources := [src2] }
private def walk (es : List Startup.Event) : Memory := es.foldl advance startMemory
private def twoOps : List Startup.Event := [.beginOp 1, .beginOp 2, .startSeal, .observe 2]
private def waiting : List Startup.Event := [.beginOp 1, .request 1 11 2, .startSeal]
private def early := waiting ++
  [.returned 11 2 (.region ⟨3, 320, 32, 0, intake, .staticNonHeap⟩), .complete]
private def late := early ++ [.finish 11 false]
private def finalReport := report (walk late) 100

#guard demand 10 3 8 2 5 = 44
#guard (reserve? fragmented { fitsOne with size := 96 }).isNone
#guard reserve? fragmented fitsOne = some placed
#guard (reserve? fragmented { fitsOne with start := 64 }).isNone
#guard (reserve? fragmented { fitsOne with start := 73, size := 4 }).isNone
#guard (reserve? placed { fitsOne with id := 2 }).isNone
#guard (reserve? fragmented { fitsOne with align := 0 }).isNone
#guard (reserve? { budget := 128, regions := [⟨1, 2^64 - 8, 16, 0, intake, .staticNonHeap⟩] }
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
#guard finalReport.linked = some fragmented
#guard (report (walk late) 32).lowerBound && (report (walk late) 16).bytes == 16
#guard (walk (late ++ [.returned 11 2 (.region region), .finish 11 false])).retained.length = 1
#guard (walk (waiting ++ [.returned 11 3 (.region region)])).pending.lookup 11 =
  some ⟨1, 2, .outstanding, src2.origin, some src2⟩
#guard (walk (waiting ++ [.returned 11 2 (.refusal down), .finish 11 false])).stage 1 =
  some (.denied .unavailable)
#guard (walk (waiting ++ [.finish 11 true, .complete])).stage 1 = some .abnormal
#guard (walk [.beginOp 1, .place fitsOne, .interrupt 1, .startSeal, .complete]).linked = placed
#guard (walk (waiting ++ [.returned 11 2 (.region ⟨3, 320, 32, 0, intake, .staticNonHeap⟩),
  .finish 11 false,
  .observe 1, .place fitsOne])).linked.regions.length = 3
#guard (walk [.beginOp 1, .request 1 11 2, .beginOp 2, .request 2 12 2, .startSeal, .complete,
  .returned 11 2 (.region region), .finish 11 false, .finish 11 false]).pending.length = 1

private def intakeTrace (r : Region) (atByte : Nat) :=
  (Startup.run { linked := { budget := 128 }, sources := [src2] } [
  .beginOp 8, .request 8 11 2, .returned 11 2 (.region r), .finish 11 false,
  .place ⟨8, 1, atByte, 8, 8, .other⟩, .initialize 8]).1

#guard reachable (intakeTrace region 72) 8
#guard !reachable (intakeTrace { region with base := 0, overhead := 0 } 0) 8
#guard (intakeTrace { region with base := 0 } 8).linked.regions = []
#guard !linkable { budget := 128 } { region with size := 65 }
#guard !linkable { budget := 128 } { region with size := 31 }
#guard !linkable { budget := 128 } { region with base := 65 }
#guard !linkable { budget := 128 } { region with base := 2^64 - 8 }
#guard !linkable { budget := 128 }
  { region with grant := { intake with exclusiveLifetime := false } }
#guard !linkable { budget := 128 }
  { region with grant := { intake with resident := false } }
#guard linkable { budget := 128 }
  { region with grant := { intake with resident := false, pageable := false } }
#guard (Startup.run startMemory [.startSeal, .beginOp 1]).2 = [none, some .sealed]
#guard (Startup.run startMemory [.startSeal, .complete, .beginOp 1]).2 =
  [none, none, some .sealed]
#guard (walk [.startSeal, .beginOp 1, .place fitsOne]).linked = fragmented
#guard (walk [.startSeal, .raceBegin 1, .place fitsOne]).linked = placed
#guard (walk [.startSeal, .raceBegin 1, .observe 1, .place fitsOne]).linked = fragmented
#guard (report (walk twoOps) 64).linked = none ∧ (report (walk twoOps) 64).final
#guard (report (walk (twoOps ++ [.place fitsOne, .complete])) 64).linked = some placed

-- The checked initializer uses the computed budget and starts empty.
private def layout : Load := ⟨1, 0, 0, 0, 0, 0, 0⟩
#guard (Memory.initial layout).linked.budget = placedBudget layout
#guard (Memory.initial layout).linked.objects = [] ∧ (Memory.initial layout).linked.regions = []
private def fromInitial (es : List Startup.Event) :=
  (Startup.run (Memory.initial layout {} [src2]) es).1
private def linkThenPlace (o : Object) : List Startup.Event :=
  [.beginOp 8, .request 8 11 2, .returned 11 2 (.region region), .finish 11 false, .place o]
#guard reachable (fromInitial (linkThenPlace ⟨8, 1, 72, 8, 8, .other⟩ ++ [.initialize 8])) 8
-- A second placement of the same interval from the initializer is refused by name.
#guard (fromInitial (linkThenPlace ⟨8, 1, 72, 8, 8, .other⟩ ++ [.initialize 8, .beginOp 9,
  .place ⟨9, 1, 72, 8, 8, .other⟩])).stage 9 = some .noSpace
-- An arbitrary supplied start can already hold two reservations of one interval.
private def doubled : Figures :=
  { budget := 128, regions := [region], objects :=
    [⟨8, 1, 72, 8, 8, .other⟩, ⟨9, 1, 72, 8, 8, .other⟩] }
#guard doubled.objects.all fun o => doubled.regions.any fun r => decide (fits o r)
#guard !decide (separate ⟨8, 1, 72, 8, 8, .other⟩ ⟨9, 1, 72, 8, 8, .other⟩)

#guard placedBudget ⟨4, 2, 3, 2, 2, 2, 0⟩ = 2016
#guard placedBudget ⟨4, 2, 3, 2, 2, 2, 32⟩ = 2048
#guard (reserve? { fragmented with budget := 63 } fitsOne).isNone
#guard (reserve? { fragmented with budget := 64 } fitsOne).isSome
#guard retainedForecast [some 32, none] = none && finalReport.bytes == 32
#guard retainedForecast [some 32, some 64] = some 96

end Memory

section Fleet
open Transition

-- Schedule-only controls. These never mint runtime handles or emit reports.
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
#guard (prepare (start fleet one).fleet (Handle.setup b) 77).2 = .recorded
#guard (prepare (start fleet one).fleet (Handle.setup a) 77).2 = .stale
#guard (part.fleet.memory 4).phase = .sealing
#guard (scheduleReturn? part).isNone
#guard (scheduleReturn? (complete part)).isSome
#guard (complete part).fleet.entered = [a]
#guard (complete part).fleet.live = [c]
#guard ((complete part).fleet.memory 4).phase = .frozen
#guard ((complete part).fleet.memory 5).phase = .openMemory
#guard (register (complete part).fleet ⟨4, 40, 4⟩).2 = .sealed
#guard (register fleet b).2 = .duplicate
#guard (register fleet ⟨4, 40, 4⟩).2 = .recorded
#guard (prepare (prepare fleet (Handle.setup b) 1).1 (Handle.setup b) 1).2 = .duplicate
#guard (scheduleReturn? (complete (start fleet { succeeded := [a, b, c] }))).isSome
-- A consumed failed setup number cannot be recycled on fresh memory.
#guard (complete part).fleet.consumed = [b]
#guard (register (complete part).fleet ⟨9, 20, 6⟩).2 = .duplicate
#guard (register (complete part).fleet ⟨2, 99, 6⟩).2 = .duplicate
#guard (register (complete part).fleet ⟨9, 99, 6⟩).2 = .recorded

-- Build an actual shared layout from empty memory. A named static bank supplies the
-- region. Each frame and the single table header gets its own completed placement.
open Startup

private def frames (n : Nat) : Load := { Load.zero with queued := n }
private def populate (n : Nat) (src : BackingSource := src2)
    (origins : OriginPolicy := {}) : Memory :=
  let size := placedBudget (frames n)
  let bank : Region := ⟨1, 4096, size, 0, ⟨size, size, 16, true, false, true⟩, src.origin⟩
  let head : List Startup.Event :=
    [.beginOp 0, .request 0 1 src.id, .returned 1 src.id (.region bank), .finish 1 false,
     .place ⟨0, 1, 4096 + 256 * n, 72, 16, .tableHeader⟩, .initialize 0]
  let rest := (List.range n).flatMap fun i =>
    [Startup.Event.beginOp (i+1), .place ⟨i+1, 1, 4096 + 256*i, 256, 16, .queuedFrame⟩,
      .initialize (i+1)]
  (Startup.run (Memory.initial (frames n) origins [src]) (head ++ rest)).1

private def bankSite : Heap.SetupSite :=
  { actor := .source 2, acquisition := backingPolicy, disposition := backingPolicy }
private def fixedPart : Heap.Entry :=
  { teardown := .absent, teardownAllocates := false,
    declaration := { stated := some .class1NoHeap } }
private def checkedRoute : Heap.Route :=
  { id := 77, native := false, declared := some .class1NoHeap, transport := (4, fixedPart),
    wires := [⟨1, fixedPart, fixedPart, false, true⟩], setup := [bankSite], allocating := [] }
private def registerAll (m : Memory) : Fleet :=
  [a, b, c].foldl (fun f x => (register f x).1) { live := [], memory := fun _ => m }
private def planned (m : Memory) (route := checkedRoute) : Fleet :=
  [a, b, c].foldl (fun f x => (prepareRoute f (Handle.setup x) route).1) (registerAll m)
private def enter (f : Fleet) (p : Plan) : Option AdmittedReturn :=
  (startAdmitted? f (fun _ => frames 4) p).bind (return? ∘ completeAdmitted)

#guard placedBudget (frames 4) == 1104 && placedBudget (frames 8) == 2128
#guard match startAdmitted (planned (Memory.initial (frames 4))) (fun _ => frames 4) one with
  | .error (.insufficientBacking 4 required 1104) => required == frames 4
  | _ => false
#guard sufficient (populate 4) (frames 4)
-- Alter one resource's count, extent or declared alignment while keeping the budget.
#guard let f := (populate 4).linked
       [ResourceKind.other, .queuedFrame].all fun kind =>
         let changed := f.objects.map fun o =>
           if o.id == 1 then { o with kind } else o
         coversLoad { f with objects := changed } (frames 4) == (kind == .queuedFrame)
#guard let f := (populate 4).linked
       let weaken := fun size align => { f with objects := f.objects.map fun o =>
         if o.id == 1 then { o with size, align } else o }
       !coversLoad (weaken 255 16) (frames 4) && !coversLoad (weaken 256 8) (frames 4)
#guard let f := registerAll (populate 4)
       let bare := (prepare f (Handle.setup a) 77).1
       ((start? bare one).bind (scheduleReturn? ∘ complete)).any (fun x => x.1 == [a]) &&
         match startAdmitted bare (fun _ => frames 4) one with
         | .error (.missingRouteRecord 10 77) => true
         | _ => false

-- An entry checks simultaneous peaks, including the previous owner's committed peak
-- even when the second caller supplies zero for that previous setup.
#guard [(a, b), (b, a)].all fun (x, y) =>
  let p : Plan := { succeeded := [x, y] }
  let small := planned (populate 4)
  let short := fun result => match result with
    | Except.error (TransitionError.insufficientBacking 4 required 1104) => required == frames 8
    | _ => false
  short (startAdmitted small (fun _ => frames 4) p) &&
    (enter (planned (populate 8)) p).any (fun ret =>
      ret.handles.map (·.input) == [x, y] && ret.reports.map (·.1) == [x, y]) &&
    (startAdmitted? small (fun _ => frames 4) { succeeded := [x] }).any fun firstCall =>
      short (startAdmitted (completeAdmitted firstCall).call.fleet
        (fun id => if id == y.setup then frames 4 else Load.zero) { succeeded := [y] })

-- Only the successful prefix receives runtime handles and transport reports.
#guard (startAdmitted? (planned (populate 4)) (fun _ => frames 4) stopAtB).any fun st =>
  (return? st).isNone && (return? (completeAdmitted st)).any fun ret =>
    ret.failed == some b && ret.later == [c] && ret.handles.map (·.input) == [a] &&
      ret.reports.map (·.1) == [a] && ret.reports.all fun (_, report) =>
        report.setup == [bankSite] && report.routes.length == 1
#guard (enter (planned (populate 4) { checkedRoute with setup := [] }) one).isNone
#guard (enter (planned (populate 4) { checkedRoute with setup :=
  [{ bankSite with disposition := { backingPolicy with processLoss := none } }] }) one).isNone
-- The same supplier ID under a different origin needs both authorization and disclosure.
private def provider2 : BackingSource := { src2 with origin := .declaredProvider 2 }
#guard (populate 4 provider2).linked.regions.isEmpty
#guard let m := populate 4 provider2 { staticOnly := false, declaredProviders := [2] }
       let site := { bankSite with actor := .provider 2 }
       sufficient m (frames 4) && m.history.any (fun record =>
         record.provider == 2 && record.contract == some provider2 &&
           record.outcome == .linked 1) &&
         (enter (planned m) one).isNone &&
         (enter (planned m { checkedRoute with setup := [site] }) one).any fun ret =>
           ret.reports.any fun (_, report) => report.setup == [site]

end Fleet

section HeapAdmission
open Heap HeapClass

private def safeEnd : Ending := ⟨some false, some false⟩
private def policy : Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    safeEnd, safeEnd, safeEnd, some [1, 2]⟩
private def waitingPolicy : Policy :=
  { policy with processLoss := none, acquisition := .silent, release := .waits (some 42) none }
private def path : Heap.Path := ⟨31, 12, 4, 22, policy⟩
private def releasePath : Heap.Path := ⟨32, 15, 7, 23, waitingPolicy⟩
private def scope : Scope := ⟨9, .binding 8, peers, [path], []⟩
private def permit : Permit := ⟨"lock-record", scope, .derived 1024, .derived 1280⟩
private def wrongBuild : Permit :=
  { permit with scope := { scope with config := { peers with build := "other" } } }
private def emptyEntry : Entry :=
  { teardownAllocates := false, declaration := { stated := some .class1NoHeap } }
private def bindingEntry : Entry :=
  { middleware := some peers, paths := [path]
    declaration :=
      { stated := some .class2PermittedMiddleware, paths := [path], permit := some permit,
        domains := [(12, 4)] } }
private def destroying : Entry :=
  { teardownAllocates := false, endings := [⟨releasePath, .ending⟩]
    declaration :=
      { stated := some .class3SerializedAllocation, paths := [releasePath], domains := [(15, 7)] } }
private def wire : Wire := ⟨7, emptyEntry, emptyEntry, false, true⟩
private def riskyBindingLocal : Entry :=
  let risky := { path with policy := { policy with processLoss := some true } }
  { bindingEntry with
    paths := [risky]
    declaration := { bindingEntry.declaration with
      paths := [risky]
      permit := some { permit with scope := { scope with paths := [risky] } } } }
private def nativeRoute : Route :=
  { id := 9, native := true, declared := some .class2PermittedMiddleware,
    transport := (8, bindingEntry), wires := [wire], allocating := [.binding 8] }
private def mixed : Route :=
  { nativeRoute with
    native := false, declared := some .class3SerializedAllocation,
    wires := [{ wire with decoder := destroying }],
    setup := [{actor := .source 35, acquisition := waitingPolicy, disposition := waitingPolicy}],
    owned := [2], privateEndings := [2], allocating := [.binding 8, .decode 7] }
private def withPermit (r : Route) (p : Option Permit) : Route :=
  let e := r.transport.2
  { r with transport := (8, { e with declaration := { e.declaration with permit := p } }) }
private def allowed (r : Route) : Bool := (Heap.prepare r).toOption.isSome
-- Pure preview of report content. Only checked entry emits a transport report.
private def summary? (r : Route) : Option Heap.Report :=
  (Heap.prepare r).toOption.map (fun cert => startupReport r cert)
private def obligation : Requirement := ⟨.decode 7, .trigger 32, .acquire, true, some 1⟩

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
  { permit with scope := { scope with paths := [⟨{ path with domain := 3 }, .both⟩] } }
#guard !matchesScope scope
  { permit with scope := { scope with paths := [⟨{ path with trigger := 2 }, .both⟩] } }
#guard !matchesScope scope
  { permit with scope := { scope with paths := [⟨{ path with contract := 9 }, .both⟩] } }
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
-- The permit must also cover the reached dependency.
#guard issues { nativeRoute with transport := (8, { bindingEntry with dependencies := [4] }) }
  .eachPart = [⟨9, some (.binding 8), .dependency⟩, ⟨9, some (.binding 8), .permit⟩]
#guard issues { nativeRoute with lazyPrimitives := [22] } .eachPart =
  [⟨9, none, .lazyState 22⟩]
#guard allowed { nativeRoute with lazyPrimitives := [22], forced := [22] }
#guard !allowed { mixed with privateEndings := [] }
#guard !allowed { mixed with guarantees := [obligation] }
#guard allowed { mixed with guarantees := [{ obligation with required := false }] }
-- An inactive (false, false, false) scope may be omitted from the report.
#guard (summary? { mixed with guarantees := [{ obligation with required := false }] }).any
  (fun report => report.scopes.all (fun g => g.request.key != obligation.key))
#guard !allowed { mixed with
  wires := [{ wire with decoder := { destroying with sharedAllocation := true } }] }
#guard !supports waitingPolicy .acquire && !supports waitingPolicy .release
#guard !localNonTermination waitingPolicy && !supports waitingPolicy .recover
#guard localNonTermination policy

-- Unknown wait capability with a contract-backed finite deadline keeps both facts.
-- an unsupported operation is inapplicable, never `no` (`def~sdk-heap-policy-evidence-state~1`).
private def unknownButBounded : Policy := { policy with release := .unknown none (some true) }
#guard unknownButBounded.release.canWait == .unknown
#guard unknownButBounded.release.deadline == .established true
#guard !supports unknownButBounded .release
#guard (Wait.unsupported).canWait == .notApplicable
#guard (Wait.immediate).canWait == .established false
#guard !supports { policy with release := .unsupported } .release

-- Scope status is enumerated from evidence, not from requests
-- (`def~sdk-guarantee-scope-status~3`, `req~sdk-heap-startup-report-guarantee-status~3`).
private def releaseWaits : Policy := { policy with release := .waits (some 42) (some true) }
private def bindingWith (p : Policy) (svc : Option Service := none) : Entry :=
  let q := { path with policy := p }
  { bindingEntry with
    paths := [q], service := svc
    declaration := { bindingEntry.declaration with
      paths := [q], permit := some { permit with scope := { scope with paths := [q] } } } }
private def evidenced (svc : Option Service := none) (gs : List Requirement := []) : Route :=
  { nativeRoute with
    transport := (8, bindingWith releaseWaits svc), guarantees := gs,
    mechanisms := [⟨.binding 8, .acquire, 13⟩, ⟨.binding 8, .release, 13⟩] }
private def rowFor (r : Report) (k : ScopeKey) : List (Bool × Bool × Bool) :=
  (r.scopes.filter (fun c => c.request.key == k)).map
    (fun c => (c.request.required, c.established, c.admitted))
private def bindAcq : ScopeKey := ⟨.binding 8, .part, .acquire⟩
private def bindRel : ScopeKey := ⟨.binding 8, .part, .release⟩
private def isolatedService : Service :=
  ⟨77, .immediate, true, [.bounded, .releases, .transfers, .accounting, .health, .slots]⟩
-- No request at all: the established immediate acquisition is still reported as (F, T, F).
#guard allowed (evidenced)
#guard (summary? (evidenced)).any fun r =>
  rowFor r bindAcq == [(false, true, false)] && rowFor r bindRel == []
-- A valid isolated release service establishes release and appears in the report.
#guard (summary? (evidenced (some isolatedService))).any fun r =>
  rowFor r bindRel == [(false, true, false)]
-- The same key requested twice with opposite required bits yields one merged admitted row.
private def twice : Route := evidenced none
  [⟨.binding 8, .part, .acquire, true, some 13⟩, ⟨.binding 8, .part, .acquire, false, none⟩]
#guard (summary? twice).any fun r => rowFor r bindAcq == [(true, true, true)]
-- A required unestablished scope is a named setup refusal (true, false, false), not a report.
#guard issues (evidenced none [⟨.binding 8, .part, .release, true, some 13⟩]) .eachPart =
  [⟨9, some (.binding 8), .conflict bindRel⟩]

-- Route-level allocation declarations, keyed by part and direction.
#guard issues { nativeRoute with allocating := [] } .eachPart =
  [⟨9, some (.binding 8), .undeclaredAllocation⟩]
#guard derived { nativeRoute with allocating := [] } = .class2PermittedMiddleware
#guard issues { nativeRoute with allocating := [.binding 8, .decode 7] } .eachPart =
  [⟨9, some (.decode 7), .spuriousAllocation⟩]
private def encoderRoute (declared : List Actor) : Route :=
  { mixed with wires := [⟨7, destroying, emptyEntry, true, true⟩], allocating := declared }
#guard derived (encoderRoute []) = .class3SerializedAllocation
#guard allowed (encoderRoute [.binding 8, .encode 7])
#guard issues (encoderRoute [.binding 8]) .eachPart =
  [⟨9, some (.encode 7), .undeclaredAllocation⟩]

-- Survival composes over the whole domain; a binding-only local fact is not enough.
private def quietDecoder : Wire :=
  { wire with decoder := { emptyEntry with teardown := .absent } }
private def survivalRoute (claim : SurvivalClaim) : Route :=
  { nativeRoute with wires := [quietDecoder], survival := [claim] }
private def wholeDomain : SurvivalClaim := ⟨[.binding 8, .decode 7], true⟩
#guard allowed (survivalRoute wholeDomain)
#guard (summary? (survivalRoute wholeDomain)).any fun r => r.survival == [(wholeDomain, true)]
#guard !allowed (survivalRoute ⟨[.binding 8], true⟩)
#guard issues (survivalRoute ⟨[.binding 8], true⟩) .eachPart =
  [⟨9, none, .survival ⟨[.binding 8], true⟩ [.outside (.decode 7)]⟩]
#guard allowed (survivalRoute ⟨[.binding 8], false⟩)
#guard !allowed { survivalRoute wholeDomain with transport := (8, riskyBindingLocal) }
#guard !survives { mixed with survival := [] } ⟨[.binding 8, .decode 7, .source 35], true⟩
#guard !allowed { nativeRoute with wires := [wire], survival := [wholeDomain] }

-- A claim can explicitly cover another decoder in the same process. Check the
-- deployment, including a resolved but adverse peer and a missing peer.
private def extended : SurvivalClaim := ⟨.decode 17 :: wholeDomain.domain, true⟩
private def peerDecoder (p : Policy) : Route :=
  { checkedRoute with id := 78, setup := [], wires :=
      [⟨17, fixedPart, { fixedPart with teardown := .code p }, false, true⟩] }
#guard let r := survivalRoute extended
       let adverse := peerDecoder { policy with processLoss := some true }
       !survives r extended && survivesIn r [(peerDecoder policy).peer] extended &&
         !survivesIn r [adverse.peer] extended &&
         survivesIn (survivalRoute wholeDomain) [adverse.peer] wholeDomain

private def provider : Entry :=
  { bindingEntry with
    providerPolicy := some policy,
    declaration := { bindingEntry.declaration with policy := some policy, permit := none } }
private def providerRoute : Route :=
  { nativeRoute with native := false, transport := (8, emptyEntry), providers := [(1, provider)],
                     allocating := [.provider 1] }
private def attributed (p : Permit) : Entry :=
  { provider with declaration := { provider.declaration with permit := some p } }

#guard issues providerRoute .bindingOnly = []
#guard issues providerRoute .eachPart = [⟨9, some (.provider 1), .permit⟩]
#guard !allowed providerRoute && (summary? providerRoute).isNone
#guard !allowed { providerRoute with providers := [(1, attributed permit)] }
#guard allowed { providerRoute with
  providers := [(1, attributed { permit with scope := { scope with actor := .provider 1 } })] }
#guard !allowed { providerRoute with native := true }

-- SG17–SG18. Destruction is a strictly smaller scope than the whole decoder.
private def decodedReq : Requirement := ⟨.decode 7, .decoded, .release, true, none⟩
private def decoderRoute (td : Teardown) (req : Requirement) : Route :=
  { nativeRoute with wires := [{ wire with decoder := { emptyEntry with teardown := td } }]
                     guarantees := [req] }

#guard !allowed (decoderRoute .unknown decodedReq)
#guard !allowed (decoderRoute .absent { decodedReq with scope := .part })
#guard !allowed (decoderRoute .absent { decodedReq with property := .acquire })
#guard allowed (decoderRoute .absent decodedReq)
#guard (summary? { decoderRoute .absent decodedReq with guarantees := [] }).any fun r =>
  r.scopes.length == 2 &&
    r.scopes.all (fun g => !g.request.required && g.established && !g.admitted)
#guard allowed (decoderRoute .absent { decodedReq with property := .cleanup })
#guard !allowed (decoderRoute (.code waitingPolicy) { decodedReq with mechanism := some 13 })
#guard allowed (decoderRoute (.code policy) { decodedReq with mechanism := some 13 })
#guard actual { emptyEntry with teardown := .code waitingPolicy } = .class1NoHeap
#guard (summary? (decoderRoute .absent { decodedReq with required := false })).any fun r =>
  r.scopes.any fun g => !g.request.required && g.established && !g.admitted

-- A separate waiting frame return leaves absent decoded destruction alone.
private def separateReturn : Route :=
  let dec := { destroying with
    teardown := .absent, endings := []
    independentEndings := [⟨releasePath, .ending⟩] }
  { mixed with wires := [{ wire with decoder := dec }] }
#guard allowed { separateReturn with guarantees :=
  [decodedReq, { decodedReq with property := .cleanup }] }
#guard !allowed { separateReturn with guarantees :=
  [{ decodedReq with scope := .trigger 32, mechanism := some 13 }] }

-- An immediate path cannot erase an adverse declaration on provider 9.
private def acquiring : Requirement := ⟨.provider 9, .part, .acquire, true, some 13⟩
private def slow := { policy with acquisition := .waits (some 7) none }
private def provider9 (contract : Policy) : Entry :=
  { provider with
    providerPolicy := some contract
    declaration := { provider.declaration with
      policy := some contract
      permit := some { permit with scope := { scope with actor := .provider 9 } } } }
private def declared9 (contract : Policy) :=
  { providerRoute with providers := [(9, provider9 contract)], guarantees := [acquiring],
                       allocating := [.provider 9] }

#guard allowed (declared9 policy)
#guard issues (declared9 slow) .eachPart = [⟨9, some (.provider 9), .conflict acquiring.key⟩]
#guard allowed { declared9 slow with guarantees := [] }
#guard allowed { nativeRoute with guarantees := [{ acquiring with actor := .binding 8 }] }
#guard allowed { mixed with
  wires := [⟨7, destroying, emptyEntry, true, false⟩],
  guarantees := [⟨.encode 7, .trigger 32, .cleanup, true, some 13⟩],
  allocating := [.binding 8, .encode 7] }

-- Startup backing is reviewed but does not lift the runtime maximum.
private def setupReq : Requirement := ⟨.source 35, .startup, .acquire, true, some 13⟩
private def sourceRoute (get dispose : Policy) (req : Requirement) : Route :=
  { nativeRoute with
    setup := [{actor := .source 35, acquisition := get, disposition := dispose,
               dispositionAllocates := false}],
    guarantees := [req] }

#guard let r := sourceRoute policy waitingPolicy setupReq
       !allowed { r with setup := r.setup.map fun s => { s with dispositionAllocates := true } }

#guard allowed (sourceRoute policy waitingPolicy setupReq)
#guard !allowed (sourceRoute slow policy setupReq)
#guard !allowed (sourceRoute policy policy { setupReq with mechanism := none })
#guard !allowed (sourceRoute policy waitingPolicy { setupReq with property := .release })
#guard allowed (sourceRoute slow policy { setupReq with property := .release })
#guard derived (sourceRoute slow policy setupReq) = derived nativeRoute
#guard (summary? (sourceRoute policy waitingPolicy setupReq)).any fun r =>
  r.scopes.any fun g => g.request.required && g.established && g.admitted

-- The very same failure policy only defeats recovery if it can allocate.
#guard let r := sourceRoute policy waitingPolicy { setupReq with property := .recover }
       allowed r && !allowed { r with setup := r.setup.map fun site =>
         { site with dispositionAllocates := true } }

-- A release service must protect all six categories and retain every pending charge.
private def service : Service :=
  ⟨13, .immediate, true, [.bounded, .releases, .transfers, .accounting, .health, .slots]⟩
private def serviceRoute (alt : Option Service) : Route :=
  { mixed with
    wires := [{ wire with decoder := { destroying with service := alt } }]
    guarantees := [{ obligation with property := .release, mechanism := some 13 }] }

#guard allowed (serviceRoute (some service))
#guard !allowed (serviceRoute none)
-- Evidence is resolved once per key: a valid reviewed service of the part establishes
-- release whatever mechanism the request names, and setup agrees with the report row.
#guard allowed (serviceRoute (some { service with id := 14 }))
#guard (summary? (serviceRoute (some { service with id := 14 }))).any fun r =>
  r.scopes.any fun g => g.request.key == ⟨.decode 7, .trigger 32, .release⟩ &&
    g.request.mechanism == some 14 && g.established && g.admitted
#guard !allowed (serviceRoute (some { service with handoff := .waits (some 42) none }))
#guard !allowed (serviceRoute (some { service with chargedUntilCompletion := false }))
#guard service.isolated.all fun k =>
  !allowed (serviceRoute (some { service with isolated := service.isolated.erase k }))

--  mixed route, with the binding's exposure and known refusal visible separately.
private def riskyPath := { path with policy := { policy with processLoss := some true } }
private def riskyBinding : Entry :=
  { bindingEntry with
    paths := [riskyPath]
    declaration := { bindingEntry.declaration with
      paths := [riskyPath]
      permit := some { permit with scope := { scope with paths := [riskyPath] } } } }
private def provider3 : Entry :=
  { destroying with
    providerPolicy := some waitingPolicy
    declaration := { destroying.declaration with policy := some waitingPolicy } }
private def fixedProvider : Entry :=
  { emptyEntry with
    providerPolicy := some policy
    declaration := { emptyEntry.declaration with policy := some policy } }

#guard (summary? { mixed with
  transport := (8, riskyBinding),
  providers := [(3, provider3), (4, fixedProvider)],
  allocating := [.binding 8, .decode 7, .provider 3] }).any fun r =>
  r.bindingAllocates && r.providerAllocates && r.wireAllocates && r.sites.length == 5 &&
  decide (r.level = .class3SerializedAllocation ∧
    (Actor.binding 8, riskyPath) ∈ r.exposure ∧ (Actor.binding 8, riskyPath) ∈ r.failures)
#guard (summary? { providerRoute with
  declared := some .class3SerializedAllocation,
  providers := [(3, provider3)], allocating := [.provider 3] }).any fun r =>
  r.providerAllocates && !r.bindingAllocates && !r.wireAllocates

end HeapAdmission

section Accounting
open Heap

private def requestFor (obj : Lifecycle) : Heap.Request :=
  let id := match obj with
    | .active i => 2 * i
    | .transition i => 2 * i + 1
  ⟨21, id, path, obj, [42, 7], ⟨(12, 4), 1, true, true, false⟩, 9⟩
private def add (obj : Lifecycle) : Heap.Event := .reserve (requestFor obj) none
private def steady : List Heap.Event := (List.range 8).map fun i => add (.active i)
private def peak := steady ++ [add (.transition 1), add (.transition 2)]
private def held (es : List Heap.Event) := run? scope permit es
private def outcome (es : List Heap.Event) (e : Heap.Event) : Option Heap.Result :=
  (held es).map fun b => (Heap.step b e).2
private def grant : Ticket := ⟨scope, permit.name, 0, requestFor (.active 0)⟩
private def pending := [add (.active 0), Heap.Event.defer grant]
private def freshRequest := { requestFor (.active 0) with operation := 22 }
private def reissued := pending ++ [.finish grant, .reserve freshRequest none]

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
private def exhausted : RefusalCode := ⟨.resourceExhausted, by decide⟩
#guard outcome pending (.reserve (requestFor (.active 1)) (some exhausted)) =
  some (.refused (.provider (requestFor (.active 1)) exhausted))
#guard (held (pending ++ [.reserve (requestFor (.active 1)) (some down)])).any
  (fun b => decide (b.held = [grant] ∧ b.pending = [grant]))

private def deniedRequest := requestFor (.active 1)
private def alternate := { path with allocator := 13, domain := 11 }
private def second := { deniedRequest with
  path := alternate, call := { deniedRequest.call with selected := (13, 11) } }
private def both := { scope with paths := [path, alternate] }
private def refusedBook := run? both { permit with scope := both }
  [.reserve deniedRequest (some exhausted)]

#guard refusedBook.any fun b =>
  decide ((Heap.step b (.reserve second none)).2 = .refused .closed)
#guard refusedBook.any fun b =>
  decide ((Heap.step b (.reserve deniedRequest none)).2 = .refused .closed)
#guard refusedBook.any fun b =>
  (Heap.step b (.reserve { second with operation := 22 } none)).1.held.length == 1
#guard outcome (pending ++ [.finish grant]) (add (.active 0)) = some (.refused .closed)
#guard outcome [] (.reserve { deniedRequest with
  call := { deniedRequest.call with context := 3 } } (some down)) = some (.refused .precheck)
#guard outcome [] (.reserve { deniedRequest with
  call := { deniedRequest.call with prechecked := false } } none) = some (.refused .precheck)
#guard outcome [] (.reserve { deniedRequest with
  call := { deniedRequest.call with conditionsSupported := false } } none) =
  some (.refused .precheck)
#guard outcome [] (.reserve { deniedRequest with
  call := { deniedRequest.call with selected := (12, 5) } } none) = some (.refused .outside)
#guard [none, some []].all fun contexts =>
  let impossible : Path := { path with policy := { policy with contexts } }
  let listed := { scope with paths := [impossible] }
  (initial? listed { permit with scope := listed }).any fun b =>
    let r := { deniedRequest with path := impossible }
    decide ((Heap.step b (.reserve r none)).2 = .refused .precheck)

private def original : Hold := { owner := 9, ticket := grant, size := 2 }
private def moving : Attempt := ⟨1, 9, 0, grant.request.call, .resize 64 true⟩
private def moved := (operate original moving none).1
private def release : Attempt := ⟨2, 9, 1, grant.request.call, .release⟩
private def refusedRelease := (operate moved release (some down)).1
private def released := (operate refusedRelease { release with operation := 3 } none).1

#guard current moved 9 1 && !current moved 9 0 && moved.size == 64
#guard !mayCall moved { release with caller := 10 }
#guard !mayCall moved { release with evidence := { release.evidence with selected := (12, 8) } }
#guard !mayCall moved { release with evidence := { release.evidence with context := 99 } }
#guard current refusedRelease 9 1 && !mayCall refusedRelease release
#guard released.released && !current released 9 1 && !mayCall released release
#guard outcome [add (.active 0)] (.release released.ticket) = some .released
#guard outcome [add (.active 0), .release released.ticket] (.release released.ticket) =
  some (.refused .invalidTicket)

-- The book checks a live grant before use. Release discharges it in one transition.
private def granted := held [add (.active 0)]
private def forged : Ticket := { grant with scope := { scope with route := 10 } }
#guard granted.any fun b => (b.hold? 9 grant).isSome && (b.hold? 9 forged).isNone
#guard granted.any fun b => decide ((operateIn b { original with ticket := forged } release
  none).2.2 = some .invalidTicket)
#guard granted.any fun b =>
  let next := operateIn b original { release with revision := 0 } none
  next.2.1.released && next.1.held.isEmpty && next.2.2.isNone
#guard (held pending).any fun b => (b.hold? 9 grant).isNone
#guard refusedBook.any fun b => (b.hold? 9 ⟨both, permit.name, 0, deniedRequest⟩).isNone

-- Resize only the book's authenticated record. A denied second resize preserves the
-- initialized extension as well as the original prefix, even after reconstruction.
#guard granted.any fun book =>
  let grow := { moving with action := .resize 5 true (fun i => UInt8.ofNat (i + 10)) }
  let (next, h, ok) := operateIn book original grow none
  let retry := { moving with operation := 2, revision := 1 }
  let (kept, same, err) := operateIn next h retry (some down)
  ok.isNone && h.revision == 1 && h.contents == [42, 7, 10, 11, 12] &&
    (match err with | some (.provider _ _) => true | _ => false) &&
    same.contents == h.contents && same.size == 5 && same.revision == 1 &&
    (kept.hold? 9 grant) == some same && kept.held == [grant]
-- Zero size requires affirmative support and still leaves exactly one final release.
#guard granted.any fun book =>
  let zero := { moving with action := .resize 0 true }
  let supported := { zero with evidence := { zero.evidence with zeroResizeSupported := true } }
  let (unchanged, old, refused) := operateIn book original zero none
  let (next, h, ok) := operateIn book original supported none
  let (done, ended, result) := operateIn next h release none
  refused == some .precheck && old == original && unchanged.held == [grant] &&
    ok.isNone && h.size == 0 && h.contents.isEmpty && next.held == [grant] &&
    next.hold? 9 grant == some h && result.isNone && ended.released && done.held.isEmpty &&
    (operateIn done h release none).2.2 == some .invalidTicket

end Accounting

/-! ### W0C-HAMMERFIX-A1 `H2-08`: a bare trailing `-` after later-version flags

The default reading keeps the pinned W3C rule (flags end the value or are followed by `-`); the
opt-in `nonEmptyExtensionPolicy` refuses the empty extension. Version `00` refuses it either way. -/
#guard traceValueKnownPrefix "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-"
#guard !traceValueWithPolicy nonEmptyExtensionPolicy
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-"
#guard traceValueWithPolicy nonEmptyExtensionPolicy
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-x"
#guard traceValueWithPolicy nonEmptyExtensionPolicy
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
#guard !traceValueKnownPrefix "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-"

end UPProtocol.Basics.Examples

/-! ## Additional Basics checks

After Encoding, Messaging, Slots, Memory, Fleet, HeapAdmission and Accounting,
`Checks` covers correlation, timing and byte boundaries. `Checks.Funds` exercises permits
and ledger operations. `Checks.Lease` isolates each reason to block a new grant. -/

namespace UPProtocol.Basics.Examples.Checks

open Rpc

/-- The sealed client-correlation example: a CS4 request at 1,000 ms with TTL 500. -/
def q : UAttributes :=
  { kind := .request, id := some (V7.mk 1000 0 1).pack,
    source := some ⟨"app.example", 0x8002, 1, 1, 0⟩,
    sink := some ⟨"hvac.example", 0x8000, 1, 1, 1⟩, priority := 5, ttl := 500 }
/-- Receiver input with omitted status. The receiver defaults it to Ok. -/
def r : UAttributes :=
  { kind := .response, id := some (V7.mk 1001 0 2).pack,
    source := q.sink, sink := q.source, requestId := q.id, priority := 5, ttl := 500 }
/-- A message without payload. -/
def msg (a : UAttributes) : UMessage := ⟨some a, none⟩
/-- Offer an arrival at 1,100 ms, then observe at 1,501 ms, past the deadline. -/
def callTrace (a : UAttributes) (e : UMessage → Rpc.Event := Rpc.Event.received) :
    Option Rpc.Result := do
  let c ← start? (msg q) .wall
  match advance 1501 0 .observe (advance 1100 0 (e (msg a)) c) with
  | .done x => some x
  | _ => none

/-- Receiver defaulting preserves the absence of a payload. -/
theorem clientKey_control : canSend (msg r) ∧ callTrace r = some (.success none) := by
  decide +kernel

/-- The provider sends explicit Ok and a present empty Protobuf body. Removing only the
status breaks conformance while leaving the client's observed success unchanged. -/
theorem clientKey_providerOk :
    let ok := reply q (V7.mk 1001 0 2).pack .empty
    let omitted : UMessage := ⟨some { r with encoding := some 2 }, some []⟩
    ok.attributes = some { r with commstatus := some 0, encoding := some 2 } ∧
    ok.payload = some [] ∧ conforms q .empty ok ∧ conforms q .empty omitted = false ∧
    consume q ok true = some (.success (some [])) ∧
    consume q omitted true = some (.success (some [])) ∧
    conforms q .empty (msg r) = false := by decide +kernel

/-- a zero-TTL reply violates the provider copy duty yet is correlated and accepted. -/
theorem clientKey_zeroTTL : let t := { r with ttl := 0 }
    canSend (msg t) ∧ clientKey q t ∧ providerReply q t = false ∧
      callTrace t = some (.success none) := by decide +kernel

/-- a changed priority with raw status −1 is correlated and fails with that code. -/
theorem clientKey_changedPriority : let t := { r with priority := 6, commstatus := some (-1) }
    canSend (msg t) ∧ clientKey q t ∧ callTrace t = some (.failed (-1) .absent) := by decide +kernel

/-- Correlation ignores the response ID. Positive TTL needs a v7 timestamp for delivery,
so neutral `advance` leaves this call pending until expiry. `canSend` is a separate check. -/
theorem clientKey_noOwnId : let t := { r with id := none }
    clientKey q t ∧ canSend (msg t) = false ∧ callTrace t = some .timeout := by decide +kernel

/-- At the call deadline a zero TTL bypasses the ID lookup. A positive TTL needs a
timestamp. The v7 control is also at its own inclusive delivery limit. -/
theorem clientKey_deadline :
    let v4 : UUID := ⟨0x4000, 2^63⟩
    let v7 := (V7.mk 1000 0 2).pack
    let active := Call.active q .wall 1500
    let receive := fun id ttl =>
      advance 1500 0 (.received (msg { r with id, ttl })) active
    [none, some v4, some v7].all (fun id => receive id 0 == .done (.success none)) ∧
    receive none 500 = active ∧ receive (some v4) 500 = active ∧
    receive (some v7) 500 = .done (.success none) ∧ receive (some v7) 499 = active := by
  decide +kernel

/--  negative controls: a wrong source, a different authority or a wrong `requestId`
passes isolated send validation but is uncorrelated, so the call expires. -/
theorem clientKey_uncorrelated :
    [{ r with source := some ⟨"hvac.example", 0x8000, 1, 1, 2⟩ },
     { r with source := some ⟨"hvac2.example", 0x8000, 1, 1, 1⟩ },
     { r with requestId := some (V7.mk 999 0 3).pack }].all
      (fun t => canSend (msg t) && !clientKey q t && callTrace t == some .timeout) := by
  decide +kernel

/-- an admitted advisory with status 10 keeps the call pending until expiry, while an
admitted final response with identical fields commits `Aborted`. -/
theorem rpcState_advisory : let t := { r with commstatus := some 10 }
    classifyArrival canSend .advisory 1100 (msg t) = .held (msg t) .advisory ∧
    classifyArrival canSend .provisional 1100 (msg t) = .held (msg t) .provisional ∧
    classifyArrival (fun _ => false) (.terminal true) 1100 (msg t) = .held (msg t) .refused ∧
    callTrace t (classifyArrival canSend .advisory 1100) = some .timeout ∧
    callTrace t (classifyArrival canSend .provisional 1100) = some .timeout ∧
    callTrace t (classifyArrival canSend (.terminal false) 1100) = some .timeout ∧
    callTrace t (classifyArrival (fun _ => false) (.terminal true) 1100) = some .timeout ∧
    callTrace t (classifyArrival canSend (.terminal true) 1100) =
      some (.failed 10 .absent) := by decide +kernel

/-- Cancellation between arrival and acceptance wins. No later acceptance changes it. -/
theorem rpcState_cancelBeforeAcceptance :
    let m := msg { r with commstatus := some 10 }
    let offer := classifyArrival canSend (.terminal false) 1100 m
    let accept := classifyArrival canSend (.terminal true) 1102 m
    let active := Call.active q .wall 1500
    let pending := advance 1100 0 offer active
    offer = .held m .provisional ∧ accept = .received m ∧ pending = active ∧
    advance 1102 0 accept pending = .done (.failed 10 .absent) ∧
    advance 1102 0 accept (advance 1101 0 (.stop .cancel) pending) =
      .done (.stopped .cancelled) := by decide +kernel

/-- A call that committed expiry. -/
def timedOut : Call → Bool
  | .done .timeout => true
  | _ => false

/-- a failed required clock read expires a pending call even before the deadline. -/
theorem rpcState_clockFailed :
    (start? (msg q) .wall).any (fun c => timedOut (advance 1100 0 .clockFailed c)) ∧
    (start? (msg q) (.monotonic 0)).any (fun c => timedOut (advance 0 0 .clockFailed c)) ∧
    (start? (msg q) .wall).any (fun c => !timedOut (advance 1100 0 .observe c)) := by
  decide +kernel

/-- stops carry failures only; cancellation commits `Cancelled` and survives. -/
theorem rpcState_stop : (∀ s : Stop, s.code ≠ .ok) ∧
    callTrace r (fun _ => .stop .cancel) = some (.stopped .cancelled) ∧
    callTrace r (fun _ => .stop (.sendFailed ⟨.unavailable, by decide⟩)) =
      some (.stopped .unavailable) := by
  refine ⟨fun s => ?_, by decide +kernel, by decide +kernel⟩
  cases s with
  | cancel => decide
  | sendFailed c => exact c.property
  | peerFailed c => exact c.property

/--  control: generic waits keep committed results and honor the exact bound. -/
theorem rpcState_timing : waitResult 20 20 0 none (some 2) = some 2 ∧
    waitResult 20 21 0 (some 2) none = some 2 ∧ waitResult 20 21 0 none (some 2) = some 0 := by
  decide +kernel

/-- Key `2^32` names field `2^29`, one above the protobuf limit. -/
def badKey : Proto.Bytes := [128, 128, 128, 128, 16, 0]
/-- A ten-byte varint whose tenth byte overflows `2^64`. -/
def bigVar : Proto.Bytes := [128, 128, 128, 128, 128, 128, 128, 128, 128, 2]

/-- an out-of-range field number and a 64-bit overflow make the envelope malformed, so
status decoding and the provider gate refuse it. -/
theorem protoAny_overflows :
    Proto.readVar 5 badKey = some (2^32, [0]) ∧ Proto.anyValid badKey = false ∧
    Proto.readU64 bigVar = none ∧ Proto.anyValid (24 :: bigVar) = false ∧
    (Proto.status? (Proto.block 26 badKey)).isNone ∧
    (produce? (msg q) (.offline (some (none, [badKey]))) [] 0 1002 1).isNone := by
  decide +kernel

/--  positive controls: an unknown type URL, the largest field number and the largest
unsigned 64-bit value are accepted, and the producer admits a valid envelope. -/
theorem protoAny_controls :
    Proto.anyValid [10, 1, 97] ∧ Proto.anyValid [248, 255, 255, 255, 15, 0] ∧
    Proto.anyValid (24 :: [255, 255, 255, 255, 255, 255, 255, 255, 255, 1]) ∧
    Proto.anyValid [0] = false ∧
    (produce? (msg q) (.offline (some (none, [[10, 1, 97]]))) [] 0 1002 1).isSome ∧
    (produce? (msg q) (.offline (some (none, [[128]]))) [] 0 1002 1).isNone := by
  decide +kernel

/-- Service type zero is core-eligible. Zero is outside method and released-major ranges.
The reserved service range and wildcard endpoints are unavailable for assignment. -/
theorem option_options :
    UUri.described 0 1 32768 ∧ UUri.described 65535 1 32768 = false ∧
    UUri.described 65535 0 65535 = false ∧ UUri.described 4096 1 32768 = false ∧
    UUri.described 1 0 32768 = false ∧ UUri.described 1 1 0xFFFF = false ∧
    UUri.described 1 0x7FFF 0x8000 ∧ UUri.described 0x8000 1 0xFFFE ∧
    UUri.breakingSuccessor 254 = .newIdentity ∧ UUri.breakingSuccessor 253 = .bump 254 ∧
    UUri.releasedMajor 0 = false ∧ UUri.releasedMajor 254 ∧ UUri.releasedMajor 255 = false := by
  decide +kernel

/-- One eight-byte list with an explicitly present empty authority. -/
def sameBytes : Proto.Bytes := [10, 0, 16, 1, 24, 1, 32, 1]

/-- the same bytes decode to two distinct UUris; the six-byte form fails the adapter. -/
theorem m10_twoMeanings :
    Proto.uri? .current sameBytes = some ⟨"", 1, 1, 1, 0⟩ ∧
    Proto.uri? .packedAdapter sameBytes = some ⟨"", 1, 0, 1, 1⟩ ∧
    Proto.uri? .current sameBytes ≠ Proto.uri? .packedAdapter sameBytes ∧
    Proto.uri? .packedAdapter [16, 1, 24, 1, 32, 1] = none := by decide +kernel

/-- Raw input retains all tag-12 values. Overflow rejects submission, and the same
overflow in bytes rejects the enclosing read. A valid sequence takes its last value. -/
theorem m11_mergeBoundary :
    sendBytes .current [10, 4, 96, 128, 128, 4, 10, 2, 96, 1] none true none = none ∧
    decode? (withEncoding (encode q) [65536, 1]) = none ∧
    decode? (withEncoding (encode q) [1, 65536]) = none ∧
    sendRaw (withEncoding (encode q) [65536, 1]) (some []) none true none = .invalid ∧
    sendRaw (withEncoding (encode q) [2, 1]) (some []) none true none =
      .handed ⟨some { q with encoding := some 1 }, some []⟩ := by decide +kernel

-- Real byte fragments exercise enclosing rejection before validation. Both endpoint tags
-- carry the same overflowing major, even though a later fragment supplies a valid major.
#guard [26, 34].all fun tag =>
  let fragment := fun n => Proto.block 10 (Proto.block tag (Proto.scalar 32 n))
  let bad := fragment 256
  let good := fragment 1
  (sendBytes .current (bad ++ good) none true none).isNone &&
    (sendBytes .current (good ++ bad) none true none).isNone
#guard sendBytes .current [10, 1] none true none = none
#guard [none, some []].all fun payload =>
  let a := { q with encoding := payload.map fun _ => 0 }
  (Proto.writeMessage? ⟨toDecoded a, payload⟩).any fun bs =>
    sendBytes .current bs none true none == some (.handed ⟨some a, payload⟩)

-- the assurance tag is no longer exported by the shared prelude.
/-- error: Unknown identifier `UPProtocol.SafetyLevel` -/
#guard_msgs in
#check UPProtocol.SafetyLevel

end UPProtocol.Basics.Examples.Checks

namespace UPProtocol.Basics.Examples.Checks.Funds

open Heap

/-- Safe ending. -/
def ending : Ending := ⟨some false, some false⟩
/-- A policy excluding process loss and waiting. -/
def pol : Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    ending, ending, ending, some [3]⟩
/-- One reached middleware path. -/
def path : Heap.Path := ⟨3, 5, 7, 11, pol⟩
/-- The binding's exact scope with no reached dependency. -/
def sc : Scope := ⟨1, .binding 1, peers, [path], []⟩
/-- Its named permit. -/
def license : Permit := ⟨"P", sc, .derived 1024, .derived 1280⟩
/-- Supported call evidence. -/
def evidence : CallEvidence := ⟨(5, 7), 3, true, true, false⟩
/-- One reservation. -/
def req : Heap.Request := ⟨0, 0, path, .active 1, [42], evidence, 9⟩
/-- A moving resize at revision 0. -/
def move : Attempt := ⟨1, 9, 0, evidence, .resize 64 true⟩
/-- A release presenting the original revision 0. -/
def dropOld : Attempt := ⟨2, 9, 0, evidence, .release⟩
/-- A release presenting the moved revision 1. -/
def dropNew : Attempt := ⟨2, 9, 1, evidence, .release⟩

theorem good : matchesScope sc license = true := by
  have a : !"P".trimAscii.isEmpty := by cbv
  have b : !"middleware".trimAscii.isEmpty := by cbv
  have c : !"1.0.2".trimAscii.isEmpty := by cbv
  have d : !"eight-peers".trimAscii.isEmpty := by cbv
  simp only [matchesScope, license, sc, peers, a, b, c, d]
  decide +kernel

/-- A book holding one granted charge. -/
def grant := run? sc license [.reserve req none]

/-- Move, then present the stale revision-0 hold, then reconstruct from the book. -/
def staleTrace : Option (Nat × Bool × Bool × Bool × Bool) := do
  let b ← grant
  let t ← b.held.head?
  let h ← b.hold? 9 t
  let (b', h', failure) := operateIn b h move none
  let (b'', _, bad) := operateIn b' h dropOld none
  let h₂ ← b'.hold? 9 t
  return (h'.revision, failure.isNone, bad == some .invalidTicket, b''.held.isEmpty, h₂ == h')

/-- after a moving resize the stale revision-0 hold is refused and keeps the charge,
and reconstruction returns the moved revision-1 hold. -/
theorem ledger_staleRefused : staleTrace = some (1, true, true, false, true) := by
  simp only [staleTrace, grant, run?, initial?, dite_eq_left good]
  rfl

/-- Release the moved hold through its current record. -/
def currentTrace : Option (Bool × Bool × Bool) := do
  let b ← grant
  let t ← b.held.head?
  let h ← b.hold? 9 t
  let (b', h', _) := operateIn b h move none
  let (b'', h'', ok) := operateIn b' h' dropNew none
  return (ok.isNone, h''.released, b''.held.isEmpty)

/--  positive control: the current revision releases and discharges in one step. -/
theorem ledger_currentAccepted : currentTrace = some (true, true, true) := by
  simp only [currentTrace, grant, run?, initial?, dite_eq_left good]
  rfl

/-- Refuse a release, then reconstruct the hold and retry the same attempt ID. -/
def replay : Option (Bool × Bool × Bool) := do
  let b ← grant
  let t ← b.held.head?
  let h ← b.hold? 9 t
  let (b', h', err) := operateIn b h dropOld (some ⟨.unavailable, by decide⟩)
  let again ← b'.hold? 9 t
  return (err.isSome, mayCall again dropOld,
    (operateIn b' again dropOld none).2.2 == some .precheck)

/-- reconstruction remembers the spent attempt, so the same ID cannot dispatch again. -/
theorem ledger_spentRemembered : replay = some (true, false, true) := by
  simp only [replay, grant, run?, initial?, dite_eq_left good]
  rfl

/-- Another caller cannot reconstruct a recorded hold. -/
def otherOwner : Option Bool := do
  let b ← grant
  let t ← b.held.head?
  let h ← b.hold? 9 t
  let (b', _, _) := operateIn b h move none
  return (b'.hold? 10 t).isNone

/-- once recorded, a hold belongs to its owner. -/
theorem ledger_otherOwner : otherOwner = some true := by
  simp only [otherOwner, grant, run?, initial?, dite_eq_left good]
  rfl

/-- A part with no heap. -/
def plain : Entry := { declaration := { stated := some .class1NoHeap }, teardown := .absent }
/-- A Class 2 middleware part with an optional permit. -/
def mw (p : Option Permit) : Entry :=
  { paths := [path]
    middleware := some peers
    declaration :=
      { stated := some .class2PermittedMiddleware
        paths := [path]
        domains := [(5, 7)]
        permit := p } }
/-- A receive-only Class 1 route. -/
def base : Route :=
  { id := 1, native := false, declared := some .class1NoHeap, transport := (1, plain),
    wires := [⟨2, plain, plain, false, true⟩], allocating := [] }
/-- The same route with a declared, unused Class 2 encoder and no permit. -/
def unused : Route := { base with wires := [⟨2, mw none, plain, false, true⟩] }
/-- The same encoder in use. -/
def sending : Route :=
  { unused with
    wires := [⟨2, mw none, plain, true, true⟩]
    declared := some .class2PermittedMiddleware
    allocating := [.encode 2] }

/-- an unused Class 2 encoder needs no permit; both directions stay declared. -/
theorem permit_unusedNoPermit :
    issues base .eachPart = [] ∧ derived unused = .class1NoHeap ∧ issues unused .eachPart = [] ∧
    (prepare unused).toOption.isSome := by decide +kernel

/--  negative control: the same encoder in use without a permit is refused by name. -/
theorem permit_usedNeedsPermit :
    issues sending .eachPart = [⟨1, some (.encode 2), .permit⟩] := by decide +kernel

/-- an unused direction must still state its class. -/
theorem permit_unusedStillDeclared :
    issues { base with wires := [⟨2, { plain with declaration := { stated := none } }, plain,
      false, true⟩] } .eachPart = [⟨1, some (.encode 2), .missingClass⟩] := by decide +kernel

/-- A provider that may end the process during cleanup. -/
def exposure : Policy := { pol with cleanup := ⟨some false, some true⟩ }
/-- A provider entry with a matching declaration. -/
def prov (p : Policy) : Entry :=
  { plain with
    providerPolicy := some p
    declaration := { plain.declaration with policy := some p } }
/-- A survival claim covering every part. -/
def claim : SurvivalClaim := ⟨[.binding 1, .decode 2, .provider 3], true⟩
/-- A route using that provider. -/
def exposed (p : Policy) (cs : List SurvivalClaim) : Route :=
  { base with providers := [(3, prov p)], survival := cs }

/-- the provider's cleanup exposure defeats the claim and is named on refusal. -/
theorem provider_hiddenProvider :
    localNonTermination exposure = false ∧ survives (exposed exposure [claim]) claim = false ∧
    issues (exposed exposure [claim]) .eachPart =
      [⟨1, none, .survival claim [.provider (.provider 3)]⟩] ∧
    (prepare (exposed exposure [claim])).toOption.isNone := by decide +kernel

/--  positive controls: a safe provider survives, and without a claim the exposed
provider is admitted as before. -/
theorem provider_controls :
    survives (exposed pol [claim]) claim ∧ (prepare (exposed pol [claim])).toOption.isSome ∧
    (prepare (exposed exposure [])).toOption.isSome := by decide +kernel

/-- a provider with no stated policy cannot be part of a surviving domain. -/
theorem provider_silentProvider :
    survives { base with providers := [(3, plain)], survival := [claim] } claim = false := by
  decide +kernel

/-- Acquisition demand on the binding with no mechanism of its own. -/
def acq : Requirement := ⟨.binding 1, .part, .acquire, true, none⟩
/-- A Class 2 binding with recorded mechanism 7 for acquisition. -/
def equipped : Route :=
  { base with
    declared := some .class2PermittedMiddleware
    transport := (1, mw (some license))
    allocating := [.binding 1]
    mechanisms := [⟨.binding 1, .acquire, 7⟩] }
/-- The same route requiring the guarantee without repeating the mechanism. -/
def demanded : Route := { equipped with guarantees := [acq] }

theorem bindingCovered : covered 1 ⟨.binding 1, true, mw (some license)⟩ = true := by
  simp only [covered, mw, Option.any_some, coveredBy, siteScope, operations,
    Option.any_none, Bool.or_false]
  exact good
private theorem bindingValid :
    attachmentsValid 1 ⟨.binding 1, true, mw (some license)⟩ = true := by
  simp only [attachmentsValid, mw, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, suppliedJustified, Option.all_some, Option.all_none, siteScope, operations,
    Bool.and_true]
  exact (Bool.and_eq_true _ _).mpr ⟨by decide, good⟩

/-- setup, refusal flags and the report share one per-key resolution, so the
recorded mechanism satisfies the demand and the row is admitted. -/
theorem evidence_evidenceUnified :
    issues demanded .eachPart = [] ∧ keyEstablished demanded acq.key ∧
    (statusRow demanded acq.key).admitted ∧ conflicts demanded = [] := by
  simp only [issues, issuesIn, conflicts, statusRow, statusRowIn, inventory, demanded, equipped,
    base, List.flatMap_cons, faults, bindingCovered, bindingValid]
  decide +kernel

/--  negative control: without any mechanism the required key is one named conflict,
and an unprepared route admits nothing. -/
theorem evidence_unestablished :
    let bare := { demanded with mechanisms := [] }
    issues bare .eachPart = [⟨1, some (.binding 1), .conflict acq.key⟩] ∧
      (statusRow bare acq.key).admitted = false := by
  simp only [issues, issuesIn, conflicts, statusRow, statusRowIn, inventory, demanded, equipped,
    base, List.flatMap_cons, faults, bindingCovered, bindingValid]
  decide +kernel

/-- An invalid service with ID 9. -/
def broken : Service := ⟨9, .silent, false, []⟩
/-- The binding with no recorded mechanism. -/
def bare : Route := { equipped with mechanisms := [] }
/-- The same binding carrying the invalid service. -/
def stray : Route :=
  { bare with transport := (1, { bare.transport.2 with service := some broken }) }

/-- an unrelated invalid service never establishes acquisition or release. -/
theorem evidence_unrelatedService :
    broken.valid = false ∧ keyEstablished bare acq.key = false ∧
    keyEstablished stray acq.key = false ∧ keyMechanism stray acq.key = none ∧
    keyEstablished stray ⟨.binding 1, .part, .release⟩ = false := by decide +kernel

/-- Add reached dependency 44 to the deployment and declaration. -/
def addDep (e : Entry) : Entry :=
  { e with dependencies := [44], declaration := { e.declaration with dependencies := [44] } }
/-- The binding's deployment gains dependency 44 while the permit is unchanged. -/
def needsDep : Route := { equipped with transport := (1, addDep (mw (some license))) }

theorem depUncovered : covered 1 ⟨.binding 1, true, addDep (mw (some license))⟩ = false := by
  simp only [covered, addDep, mw, Option.any_some, coveredBy, siteScope, operations,
    Option.any_none, Bool.or_false]
  simp [matchesScope, license, sc]
private theorem depInvalid :
    attachmentsValid 1 ⟨.binding 1, true, addDep (mw (some license))⟩ = false := by
  simp [attachmentsValid, addDep, mw, suppliedJustified, siteScope, operations, matchesScope,
    license, sc]

/-- the permit no longer covers a dependency it does not name. -/
theorem scope_dependencyBound :
    issues needsDep .eachPart = [⟨1, some (.binding 1), .permit⟩] := by
  simp only [issues, issuesIn, conflicts, inventory, needsDep, equipped, base, List.flatMap_cons,
    faults, depUncovered, depInvalid]
  decide +kernel

/-- The encoder's exact scope on the same route. -/
def scEnc : Scope := ⟨1, .encode 2, peers, [path], []⟩
-- An unused encoder may omit a permit. Attaching the binding's permit instead fails,
-- while changing only the scope to the encoder's own scope succeeds.
private def withEncoderPermit (p : Permit) : Route :=
  { unused with wires := [⟨2, mw (some p), plain, false, true⟩] }
#guard issues (withEncoderPermit license) .eachPart = [⟨1, some (.encode 2), .permit⟩]
#guard (prepare (withEncoderPermit { license with scope := scEnc })).toOption.isSome

/-- One shared record covering both participants with combined demand. -/
def shared : Shared := ⟨"S", [sc, scEnc], .derived 2048, .derived 2560⟩
/-- A Class 2 part referencing a shared permit. -/
def mwShared (sh : Shared) : Entry :=
  { mw none with declaration := { (mw none).declaration with shared := some sh } }
/-- Binding and used encoder both reference the shared record. -/
def sharedRoute (sh : Shared) : Route :=
  { equipped with
    transport := (1, mwShared sh)
    wires := [⟨2, mwShared sh, plain, true, true⟩]
    allocating := [.binding 1, .encode 2] }

--  positive control: a shared record listing both participants and their combined
-- live and peak demand admits both.
#guard issues (sharedRoute shared) .eachPart = []
--  negative controls: an omitted participant, a single participant's demand or a
-- duplicated participant is refused.
#guard issues (sharedRoute ⟨"S", [sc], .derived 1024, .derived 1280⟩) .eachPart =
  [⟨1, some (.encode 2), .permit⟩, ⟨1, none, .sharedRecord "S"⟩]
#guard issues (sharedRoute { shared with live := .derived 1024 }) .eachPart =
  [⟨1, some (.binding 1), .permit⟩, ⟨1, some (.encode 2), .permit⟩, ⟨1, none, .sharedRecord "S"⟩]
#guard issues (sharedRoute { shared with members := [sc, scEnc, sc] }) .eachPart =
  [⟨1, some (.binding 1), .permit⟩, ⟨1, some (.encode 2), .permit⟩, ⟨1, none, .sharedRecord "S"⟩]
#guard issues (sharedRoute { shared with members := [sc, { scEnc with dependencies := [44] }] })
  .eachPart = [⟨1, some (.encode 2), .permit⟩, ⟨1, none, .sharedRecord "S"⟩]

-- Tier-1B regression (L01): differing shared permit records under one name produce a route-level
-- `.sharedRecord` fault even if each participant's own record lists that participant.
#guard (issues { sharedRoute shared with
    wires := [⟨2, mwShared { shared with live := .derived 4096 }, plain, true, true⟩] }
  .eachPart).contains ⟨1, none, .sharedRecord "S"⟩

-- Tier-1B regression (L04 / `def~sdk-guarantee-scope-status~3` /
-- `req~sdk-heap-startup-report-guarantee-status~3`): a route with an established required scope
-- and an unestablished required scope is refused at setup with no startup report and marks neither
-- scope admitted.
private def partialFailRoute : Route :=
  { demanded with
    guarantees := [acq, ⟨.binding 1, .part, .release, true, none⟩] }
#guard (summary? partialFailRoute).isNone &&
  !(statusRow partialFailRoute acq.key).admitted &&
  !(statusRow partialFailRoute ⟨.binding 1, .part, .release⟩).admitted

-- Distinguish a missing permit from an unestablished release on the checked setup path.
#guard let f := registerAll (populate 4)
       let h := Transition.Handle.setup a
       let invalid := { sending with id := 12 }
       match Transition.prepareRoute f h invalid, Transition.prepareRoute f h partialFailRoute with
       | (x, .refused left), (y, .refused right) =>
         x.prepared == f.prepared && y.prepared == f.prepared &&
         x.routes.isEmpty && y.routes.isEmpty && left.route == 12 && right.route == 1 &&
         left.issues == [⟨12, some (.encode 2), .permit⟩] && left.diagnostic.isEmpty &&
         right.issues == [⟨1, some (.binding 1), .conflict ⟨.binding 1, .part, .release⟩⟩] &&
         right.diagnostic.length == 1 && right.diagnostic.all fun row =>
           row.request.key == ⟨.binding 1, .part, .release⟩ &&
             row.request.required && !row.established && !row.admitted
       | _, _ => false

end UPProtocol.Basics.Examples.Checks.Funds

namespace UPProtocol.Basics.Examples.Checks.Lease

open Ownership

/-- One slot key. -/
def k : Key := ⟨2, 3⟩
/-- A receiver token. -/
def t : Token := ⟨k, 1, 0, 4⟩
private def leased : List Ownership.Event := [.grant 1, .write 1 1 (msg q), .expose 1 1 2,
  .finish 1 .unavailable, .deliver 4]
/-- A failed send after deferred release, with one queued hold and one pending return. -/
def es : List Ownership.Event := leased ++ [.release 4 t true]

/-- Discard the only queued hold. The live lease alone blocks regrant until release.
In the deferred branch, the queue and the pending return independently block reuse. -/
theorem m11_queue :
    let drained := leased ++ [.discard]
    (run k {} drained).any (fun s =>
      s.queued == 0 && s.live == [t] && s.pending.isEmpty && read? s 4 t == some (msg q)) ∧
    (run k {} (drained ++ [.grant 3])).isNone ∧
    (run k {} (drained ++ [.release 4 t false, .grant 3])).isSome ∧
    (run k {} es).any (fun s => s.live.isEmpty && s.queued == 1 && s.pending == [t]) ∧
    (run k {} (es ++ [.grant 3])).isNone ∧ (run k {} (es ++ [.complete t, .grant 3])).isNone ∧
    (run k {} (es ++ [.discard, .grant 3])).isNone ∧
    (run k {} (es ++ [.complete t, .discard, .grant 3])).isSome := by decide +kernel

/-- Async eviction exchanges the queued hold for another return. Completing the released
lease cannot also retire the eviction token. A synchronous discard creates no debt. -/
theorem m11_eviction :
    let debt : Token := ⟨k, 1, 1, 0⟩
    let pending := es ++ [.evict, .complete t]
    (run k {} pending).any (fun s =>
      s.queued == 0 && s.live.isEmpty && s.pending == [debt]) ∧
    (run k {} (pending ++ [.grant 3])).isNone ∧
    (run k {} (pending ++ [.complete t])).isNone ∧
    (run k {} (pending ++ [.evict])).isNone ∧
    (run k {} (pending ++ [.complete debt, .grant 3])).isSome ∧
    (run k {} (pending ++ [.complete debt, .complete debt])).isNone ∧
    (run k {} (es ++ [.discard, .complete t, .grant 3])).isSome := by decide +kernel

end UPProtocol.Basics.Examples.Checks.Lease

--  `dsn~up-attributes-ttl-timeout~3`: under a positive TTL a non-v7 ID is ineligible,
-- with no timestamp read from non-v7 bits. A zero TTL never expires.
#guard UPProtocol.Basics.UUID.expired ⟨0, 0⟩ (some 5) 0
#guard !UPProtocol.Basics.UUID.expired ⟨0, 0⟩ (some 0) 0

-- Tier-1B regression (LB-X1): unified W3C traceparent validation rejects all-zero trace/parent
-- IDs and uppercase hex, accepts valid version 00, and routes version > 00 extensions through
-- `TraceExtensionPolicy`.
#guard UPProtocol.Basics.traceValueWithPolicy UPProtocol.Basics.knownPrefixPolicy
    "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" &&
  !UPProtocol.Basics.traceValueWithPolicy UPProtocol.Basics.knownPrefixPolicy
    "00-00000000000000000000000000000000-00f067aa0ba902b7-01" &&
  !UPProtocol.Basics.traceValueWithPolicy UPProtocol.Basics.knownPrefixPolicy
    "00-4BF92F3577B34DA6A3CE929D0E0E4736-00f067aa0ba902b7-01" &&
  !UPProtocol.Basics.traceValueWithPolicy (fun _ _ => false)
    "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" &&
  UPProtocol.Basics.traceValueWithPolicy UPProtocol.Basics.knownPrefixPolicy
    "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext"

/-! ## Traceparent regressions relocated from `Spec/Basics/UAttributes.lean` (B20)

Concrete regression guards for `01:L12` / `LB-X1` (`dsn~up-attributes-traceparent~3`), moved
verbatim out of the Spec module so `Spec/` carries no executable tests. They exercise the
policy-parameterized validator `traceValueWithPolicy` (absent suffix `none` versus empty suffix
`some ""`), the known-prefix default `traceValueKnownPrefix`, and the optional-field wrapper. -/

namespace UPProtocol.Basics

#guard traceValueWithPolicy (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true
#guard traceValueWithPolicy (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = false
#guard traceValueWithPolicy (fun v ext => v == ['0', '1'] && ext == some "")
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = true
#guard traceValueWithPolicy (fun v ext => v == ['0', '1'] && ext == some "extra")
  "02-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-extra" = false
#guard traceValueKnownPrefix "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true
#guard traceValueKnownPrefix "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" = false
#guard traceValueKnownPrefix "ff-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = false
#guard traceValueKnownPrefix
    "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\x00b" = false
#guard traceValueKnownPrefix "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb" = false
#guard traceValueKnownPrefix "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a b" = false
#guard traceValueOptional knownPrefixPolicy "" = true
#guard traceValueKnownPrefix "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" = true

/-! ## Shared cross-layer authority and IPv4-tail regressions (`M1` / `S4-1`, `S4-2`) -/

#guard !UUri.ipv4Tail "1_2.0.0.1"
#guard !UUri.ipv4Tail "01.0.0.1"
#guard !UUri.ipv4Tail ""
#guard UUri.ipv4Tail "192.0.2.1" && UUri.ipv4Tail "0.0.0.0"
#guard !UUri.hostOnly "[::1_2.0.0.1]"
#guard UUri.parse? "//[::1_2.0.0.1]/1/1/1/1" = none
#guard UUri.parse? "//[::2_5.0.0.1]/1/1/1/8000" = none
#guard UUri.parse? "//[::ffff:192.0.2.1]/1/1/1/8000" =
  some ⟨"[::ffff:192.0.2.1]", 1, 1, 1, 0x8000⟩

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

#guard sharedAuthorityCases.all fun (s, ok) => (UUri.mk s 1 1 1 1).wellFormed == ok

end UPProtocol.Basics
