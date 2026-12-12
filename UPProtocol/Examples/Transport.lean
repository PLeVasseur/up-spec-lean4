import UPProtocol.Spec.Transport
import UPProtocol.Thm.Transport

/-!
# Executable transport scenarios

## Main definitions

Local fixtures exercise admission, copies, leases, both sample formats and SOME/IP retries.

## Main theorems

The guards below illustrate the results in `UPProtocol.Thm.Transport` on concrete inputs.

## up-spec References

* `basics/uattributes.adoc`
  * `def~umessage-send-validation-set~1`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
* `up-l1/utransport-owned/overview-and-send.adoc`
  * `req~utransport-owned-send-one-copy~1`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-send-multi-receiver-overflow~1`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-live-uniqueness~1`
* `up-l1/bindings/lola/profile-and-sample-envelope.adoc`
  * `dsn~up-transport-lola-envelope-layout~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/cell-reuse-and-teardown.adoc`
  * `req~ssr-binding-iceoryx2-t-reserves-h-before-reserved~1`
-/

namespace UPProtocol.Transport.Examples

open Classic

/-! ## Presence, validation, asynchronous handover and Classic subscriptions -/

private def empty := { publication with payload := some [], encoding := some 65535 }
private def malformed := { empty with encoding := none }
private def config : Config :=
  { mapping := .cloudEvents, localName := some "local", limit := 1, claims := [(7,3)] }

#guard publication.valid && empty.valid && !malformed.valid
#guard !{ empty with encoding := some 65536 }.valid
#guard !{ publication with id := ⟨1,2⟩ }.valid
#guard !{ publication with source := ⟨"HOST",0,0,1,0x8000⟩ }.valid
#guard host "[2001:db8::1]" && !host "[::1]:2" && !host "host:80"
#guard !traceValid "00-00000000000000000000000000000000-b7ad6b7169203331-01"
#guard traceValid "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
#guard (validate empty).isSome && (validate malformed).isNone
#guard gate config malformed == some .validation
#guard gate { config with senders := some [] } publication == some .authority
#guard gate { config with maxBytes := 0 } { empty with payload := some [3] } == some .negotiated
#guard send config publication == .pending publication
#guard (complete (send config empty) .transferred).toOption == some empty
#guard (complete (send config empty) .lostAck).toOption.isNone
#guard claimedLevel config 7 == some 3
#guard (configure { config with pull := false, push := false }).isNone
#guard (resourceAt publication.source).resource == 0
#guard (resourceAt publication.source 17).authority == "device1"

private def localTopic := { publication with sink := some (authorityOnly "local"), ttl := some 5 }
private def listener := { registration with listener := 8 }
private def service := (register { config } registration).2
private def fifo := arrive (arrive (arrive service none 1001) (some malformed) 1002)
  (some localTopic) 1003

#guard localTopic.valid && localTopic.fresh 1005 && !localTopic.fresh 1006
#guard (register service registration).1 == .ok
#guard (register service listener).1 == .resourceExhausted
#guard (register { config := { config with denied := ["device1"] } } listener).1 ==
  .permissionDenied
#guard (receive fifo registration.pattern 1005).1.toOption == some localTopic
#guard (receive fifo registration.pattern 1006).2.fifo.isEmpty
#guard (dispatch fifo 1006).1.isNone
#guard (unregister queued registration none).1.isNone
#guard (unregister (dispatch queued 1000).2 registration none).1.isNone
#guard (unregister (dispatch queued 1000).2 registration (some 0)).1 == some .ok
#guard (dispatch (unregister (dispatch queued 1000).2 registration (some 0)).2 1001).1.isNone

/-! ## Binding vectors at the presence boundaries -/

#guard (cloudProto { publication with ttl := some 0 }).toOption.map CloudEvent.integers == some []
#guard (cloud { empty with encoding := some 0 }).toOption.bind
  (·.strings.lookup "datacontenttype") == some "application/octet-stream"
#guard ((cloud publication).toOption.bind (·.strings.lookup "datacontenttype")).isNone
#guard (unregister service ⟨⟨resourceAt publication.source,none⟩,13⟩ none).1 ==
  some .invalidArgument

#guard serviceName "local" SomeIp.request == "up/service/3/1/1/7"
#guard serviceName "local" publication == "up/device1/3BA/1/3/9876"
#guard iceAdmitted [.inlineBytes 8] [.inlineBytes 8] true true true
#guard !iceAdmitted [.inlineBytes 8] [.inlineBytes 8] true false true
-- The W637 Zenoh vector supplies the codec pair. Only the outer framing is modeled.
private def zenohVector : Bytes :=
  [0x01,0x0A,0x12,0x09,0xE6,0x71,0x00,0x00,0x00,0x00,0x93,0x01,0x11,0x10,
   0xD4,0xC3,0xE6,0x17,0xEF,0x42,0x93,0x10,0x01,0x1A,0x0B,0x10,0xAB,0x21,
   0x18,0x01,0x20,0x03,0x28,0xCD,0x81,0x02,0x28,0x02,0x60,0x07]
private def zenohFields : Message :=
  { id := ⟨0x01930000000071E6,0x9342EF17E6C3D410⟩, source := ⟨"",0x10AB,1,3,0x80CD⟩
    kind := .publish, priority := .cs1, encoding := some 7 }
private def zenohEmpty := { zenohFields with payload := some [] }

#guard zenohVector.length == 40 && zenohAttributes (some zenohVector) == some zenohVector.tail
#guard (zenoh (fun _ => zenohVector.tail) "local" zenohEmpty).map Resource.attachment ==
  some zenohVector
#guard zenohReceive (some zenohVector) [] (fun bs => if bs == zenohVector.tail then
  some zenohFields else none) == some zenohEmpty
#guard zenohAttributes (some [1]) == none && zenohAttributes (some [2,7]) == none
#guard zenohAttributes (some [1,7]) == some [7]
#guard zenohReceive (some [1,7]) [] (fun _ => some publication) == some publication
#guard (zenohReceive (some [1,7]) [1] (fun _ => some publication)).isNone
#guard !iceCompatible [.pointer] [.pointer] true
#guard (zenoh (fun _ => [7]) "local" empty).map Resource.attachment == some [1,7]
#guard (zenoh (fun _ => [7]) "local" publication).map Resource.key ==
  some "up/device1/3BA/1/3/9876/{}/{}/{}/{}/{}"
#guard zenohPriority .cs4 == some "INTERACTIVE_LOW"
#guard cloudUInt (-1) == none && cloudUInt 0 == some 0
#guard cloudUInt 2147483647 == some 2147483647 && cloudUInt 2147483648 == none
#guard (cloud { publication with ttl := some 2147483647 }).toOption.isSome
#guard (cloud { publication with ttl := some 2147483648 }).toOption.isNone
#guard (cloud { SomeIp.request with permission := some 2147483648 }).toOption.isNone
#guard (cloud { publication with ttl := some 0 }).toOption.map CloudEvent.integers ==
  some [("ttl",0)]
#guard (mqtt "local" true publication).toOption.isNone
#guard (mqtt "local" true localTopic).toOption.map Packet.target == some "device1/local"
#guard (mqtt "local" false empty).toOption.map Packet.contentType == some (some "65535")
#guard (mqtt "local" false { publication with ttl := some 1500 }).toOption.map Packet.expiry ==
  some (some 2)
#guard restoreTtl ["1500"] (some 1) == some 1500
#guard restoreTtl ["1","1"] none == none
#guard restoreTtl ["01"] (some 2) == none
#guard restoreTtl [] (some 4294968) == none && restoreTtl [] (some 0) == none
#guard restoreTtl [] (some 1) == some 1000
#guard (mqtt "local" false localTopic).toOption.map Packet.target == some "device1/3BA/1/3/9876"
#guard (zenoh (fun m => if m.sink.isSome then [4] else []) "local" localTopic).map
  Resource.attachment == some [1,4]
#guard restoreBody none [] == some (none,none)
#guard restoreBody (some "0") [] == some (some 0,some [])
#guard restoreBody none [3] == none && restoreBody (some "65536") [] == none
private def withToken := { SomeIp.request with token := some "" }
#guard withToken.valid && withToken != SomeIp.request
#guard (mqtt "local" false SomeIp.request).toOption.isSome
#guard (mqtt "local" false SomeIp.request).toOption == (mqtt "local" false withToken).toOption
#guard (reconnect ⟨false,60,["topic"],false⟩ false).2 == ["topic"]
#guard (reconnect ⟨false,60,["topic"],false⟩ true).2.isEmpty

/-! ## Real preparation, crossing and copy lifetimes -/

private def route : Route :=
  { number := 23, source := publication.source, storage := .owned, encoding := 9 }
private def cap : Capability := { storage := .owned }
private def own : Handle := ⟨route,cap,by decide⟩
private def bytes := { publication with encoding := some 9, payload := some [2,4,6] }
private def loanRoute := { route with storage := .zeroCopy, receivers := [0,1] }
private def lender := { cap with storage := .zeroCopy }
private def pullOnly : Handle := ⟨route,{ cap with methods := [.pull] },by decide⟩
#guard (control pullOnly {} .binding .activate).1 == some .failedPrecondition
#guard (control pullOnly { closed := true } .binding .activate).1 == some .unimplemented
#guard (control pullOnly { closed := true } .library .activate).1 == some .notFound
private def loan : Handle := ⟨loanRoute,lender,by decide⟩
private def fixed : Handle := ⟨{ loanRoute with fixed := true },lender,by decide⟩
private def nativeRoute := { route with wire := .native 7 8 8 }
private def native : Handle := ⟨nativeRoute,{ cap with layouts := [7] },by decide⟩
private def traceRoute := { route with paths := [⟨.send,[1],none⟩,⟨.trace,[2],none⟩] }
private def traceHandle : Handle := ⟨traceRoute,{ cap with complement := [1,2] },by decide⟩

#guard (setup nativeRoute cap).map Diagnosis.setting == some (.layout 7)
#guard (setup traceRoute cap).map Diagnosis.setting == some (.complement .send)
#guard (setup { route with depth := 7 } { cap with backingBytes := 0 }).map Diagnosis.code ==
  some .invalidArgument
#guard (setup route { cap with backingBytes := 0 }).map Diagnosis.code == some .failedPrecondition
#guard (setup route { cap with wireAllocates := true }).map Diagnosis.setting == some .heap
#guard (admitRoute { loanRoute with policy := .wait } { lender with policies := [.wait] }).isNone
#guard (consume traceHandle { message := publication, complement := [1] } .trace).isNone
#guard (consume traceHandle { message := publication, complement := [2] } .trace).isSome
#guard (readFrame own bytes true some).calls == 1
#guard (readFrame own empty true some).calls == 0
#guard (readFrame own publication true some).code == .invalidArgument
#guard (readFrame loan malformed false some).code == .invalidArgument
#guard (readFrame loan bytes false (fun _ => none)).value == some bytes

private def crossing : Adapter.Offer :=
  { route, direction := .toClassic, kind := .publish, encoding := some 9
    maxBytes := 8, copies := 1, allocations := 1 }
private def origin := Adapter.deposit {} .toClassic bytes
private def cross (outcome : Adapter.Outcome) :=
  Adapter.cross own origin 0 (some [crossing]) outcome

#guard (cross .delivered).1 == .downstream .delivered (some 1)
#guard (cross .delivered).2.live.lookup 0 == none && (cross .delivered).2.ended == [0]
#guard (cross (.refused .unavailable "link")).1 ==
  .downstream (.refused .unavailable "link") none
#guard (cross (.partialDelivery [3] "loss")).1 ==
  .downstream (.partialDelivery [3] "loss") none
#guard (cross (.lost "drop")).2.live.isEmpty && (cross (.lost "drop")).2.ended == [1,0]
#guard (Adapter.cross native origin 0 (some [crossing]) .delivered).2 == origin
#guard (Adapter.reasons native .toFrame malformed []).length == 3
#guard (Adapter.reasons own .toClassic empty [crossing]).length == 1
#guard (Adapter.cross own origin 0 none .delivered).1 == .bypass

private def sender := ((Owned.allocate own {} bytes).map Prod.snd).getD {}
private def sent := (Owned.send own sender 0 .normal).2
private def lost := (Owned.send own sender 0 .ackLost).2
private def received := ((Owned.receive own sent 0 false).toOption.map Prod.snd).getD {}
private def afterClose := (Owned.manage own received .close).2

#guard sent.copies == [⟨0,1,3⟩]
#guard sent.live.lookup 0 == none
#guard (Owned.send own sent 0 .normal).1 == .failedPrecondition
#guard lost.live.lookup 0 == sender.live.lookup 0 && lost.port.queued.length == 1
#guard (Owned.send own lost 0 .normal).1 == .resourceExhausted
#guard Owned.attempts own 0 sender [.linkDown,.normal,.normal] ==
  [.unavailable,.ok,.failedPrecondition]
#guard (Owned.receive own sent 0 false .overrun).toOption.isNone
#guard received.copies == [⟨1,2,3⟩,⟨0,1,3⟩]
#guard Owned.read afterClose 2 == some bytes
#guard (Owned.readHeld own afterClose 2 true some).value == some bytes
#guard (Owned.readHeld native afterClose 2 true some).calls == 0
#guard (Owned.release own afterClose 2).map (fun a => (Owned.readHeld own a 2 true some).calls) ==
  some 0
#guard ((Owned.release own afterClose 2).bind (Owned.read · 2)).isNone
#guard ((Owned.release own afterClose 2).bind (Owned.release own · 2)).isNone
#guard (Owned.typedSend own {} publication 0 (fun _ => some []) .normal).2.copies.isEmpty
#guard (Owned.typedSend own {} publication 3 (fun _ => none) .normal).2.live.isEmpty
#guard (Owned.typedSend own {} publication 1 (fun _ => some [7]) .linkDown).2.live.isEmpty

private def push : Handle := ⟨{ route with delivery := .borrowed },cap,by decide⟩
private def pushSender := ((Owned.allocate push {} bytes).map Prod.snd).getD {}
private def attached := (Owned.manage push pushSender (.attach 11)).2
private def active := (Owned.manage push attached .activate).2
private def pushing := (Owned.send push active 0 .normal).2
private def running := ((Owned.receive push pushing 0 true).toOption.map Prod.snd).getD {}
private def detached := (Owned.manage push running .detach running.port.running).2

#guard (Owned.manage push attached (.attach 12)).1 == some .alreadyExists
#guard (Owned.manage push active .activate).1 == some .failedPrecondition
#guard (Owned.manage push running .detach).1.isNone
#guard detached.port.sink.isNone && detached.port.running.isSome
#guard (Owned.read detached 2).isSome && (Owned.read (Owned.returned push detached) 2).isNone
#guard (teardown [active.port,running.port] running.port.running).1 == some .failedPrecondition
#guard (teardown [active.port,running.port] none).1.isNone
#guard (teardown [active.port,{ active.port with sink := some 22 }] none).2.all Port.closed

/-! ## Independent Zero-Copy tickets, stale generations and close -/

namespace Loans
open ZeroCopy

private def pool := (initial loan).getD { bound := (loanRoute,lender), cells := [] }
private def key : Key := ⟨23,0,1⟩
private def writer := ([.grant 3 bytes,.edit key (.write [2,4,6]),
  .edit key .initializeTail,.edit key (.length (some 3))] : List Event).foldl (advance loan) pool
private def published := advance loan writer (.send key 23 .normal)
private def alice : Ticket := ⟨key,0⟩
private def bob : Ticket := ⟨key,1⟩
private def taken := ([.receive 0 false .normal,.receive 1 false .normal] : List Event).foldl
  (advance loan) published
private def released := advance loan taken (.drop alice)
private def swept := advance loan writer (.control .close none)
private def closedSend := submit loan swept key 23 .normal

#guard consistent loan pool && freeCount loan pool == 2
#guard freeCount loan writer == 1 && consistent loan published
#guard published.port.queued == [alice,bob]
#guard read loan taken alice == some bytes && read loan taken bob == some bytes
#guard read loan taken ⟨{ key with generation := 0 },0⟩ == none
#guard read loan released alice == none && read loan released bob == some bytes
#guard (readHeld loan released alice true some).calls == 0
#guard (readHeld loan released bob true some).value == some bytes
#guard (readHeld loan released bob false some).calls == 0
#guard freeCount loan released == 1
#guard freeCount loan ((drain released).foldl (advance loan) released) == 2
#guard (advance loan published (.control .close none)).returns == 1
#guard (advance loan taken (.control .close none)).port.held.length == 2
#guard swept.port.closed && (edit loan swept key (.write [7])).isSome
#guard closedSend.1 == .notFound && closedSend.2.returns == 1
#guard (submit loan closedSend.2 key 23 .normal).2.returns == 1
#guard (grant loan swept 0 publication).toOption.isNone
#guard (advance loan swept (.control .close none)) == swept
#guard (submit loan writer key 22 .normal).1 == .invalidArgument
#guard (submit loan writer key 23 .ackLost).2.port.queued == [alice,bob]
#guard (grant loan pool 65 bytes).toOption.isNone
#guard (encode loan pool bytes 65 (fun _ => none)).1 == .outOfRange
#guard (encode loan pool bytes 3 (fun _ => none)).2.returns == 1
#guard (encode fixed { pool with bound := (fixed.route,lender) } bytes 3
  (fun _ => some [2,4,6])).1 == .ok
#guard (encode loan pool bytes 0 (fun _ => some [])).1 == .ok
#guard plan loanRoute { queued := [alice] } == [1]
#guard plan loanRoute { queued := [bob] } == [0]
#guard plan { loanRoute with policy := .atomic } { queued := [bob] } == []
#guard (publish loanRoute published.port key .normal).code == .resourceExhausted
#guard (publish { loanRoute with receivers := [] } {} key .normal).code == .ok
#guard (publish { loanRoute with receivers := [] } {} key .ackLost).exposed.isEmpty

private def retiring : Handle :=
  ⟨{ loanRoute with slots := 1, maxBytes := 8 },{ lender with generationLimit := 1 },by decide⟩
private def alternate : Handle := ⟨retiring.route,lender,by decide⟩
private def limited := (initial retiring).getD pool
private def lastGrant := advance retiring limited (.grant 0 publication)
private def exhausted := advance retiring lastGrant (.giveBack key)
private def shortened := edit loan writer key (.shortenTo 3)
private def cleared := (edit loan writer key (.length none)).bind (fun p => lookup loan p key)
private def zeroWriter := advance loan (advance loan pool (.grant 0 publication))
  (.edit key (.shortenTo 0))
private def expireBoth := (stop [published,taken] none).2

#guard freeCount retiring exhausted == 1
#guard (grant retiring exhausted 0 publication).toOption.map (·.1.generation) == some 2
#guard (grant loan exhausted 0 publication).toOption.isNone
#guard (grant alternate exhausted 0 publication).toOption.isNone
#guard (match takeNext loan pool.port 3 false with
  | .error .invalidArgument => true
  | _ => false)
#guard address loanRoute 0 != address { loanRoute with number := 24 } 0
private def partialGrant := ([.grant 1 bytes,.edit key (.write [7]),.edit key (.length (some 1))] :
  List Event).foldl (advance retiring) limited
#guard (submit retiring partialGrant key 23 .normal).1 == .invalidArgument
#guard (submit retiring partialGrant key 23 .normal).2.port.queued.isEmpty
private def exact := advance retiring partialGrant (.edit key (.shortenTo 1))
private def failure := submit retiring exact key 23 .linkDown
#guard failure.1 == .unavailable && freeCount retiring failure.2 == 1
#guard (grant retiring failure.2 1 bytes).toOption.map (·.1.generation) == some 2
#guard (submit retiring exact key 23 .normal).2.port.queued == [alice,bob]
private def borrowed : Handle := ⟨{ loanRoute with delivery := .borrowed },lender,by decide⟩
private def invalidPin := { pool with bound := (borrowed.route,lender)
                                      port := { running := some ⟨2,alice⟩ } }
private def pushPool := (initial borrowed).getD pool
private def inCall := ([.control (.attach 2) none,.control .activate none,.grant 3 bytes,
  .edit key (.write [2,4,6]),.edit key (.shortenTo 3),.edit key (.length (some 3)),
  .send key 23 .normal,.receive 0 true .normal] : List Event).foldl (step borrowed) pushPool
#guard consistent borrowed inCall && outcome borrowed inCall .returned == .applied
#guard (advance borrowed inCall .returned).port.pending == [alice]
#guard !consistent borrowed invalidPin && outcome borrowed invalidPin .returned == .rejected
#guard (grant retiring lastGrant 0 publication).toOption.isNone
#guard shortened.isSome && (shortened.bind (edit loan · key (.shortenTo 4))).isNone
#guard (shortened.bind (edit loan · key (.length (some 4)))).isNone
#guard (shortened.bind (edit loan · key (.length (some 3)))).isSome
#guard (shortened.bind (edit loan · key (.observe .send))).isSome
#guard (submit loan zeroWriter key 23 .normal).1 == .ok
#guard (submit loan zeroWriter key 23 .normal).2.port.queued == [alice,bob]
#guard (cleared.bind (fun c => match c with
  | .writer w => some w.length
  | _ => none)) == some none
#guard (lookup loan published key) == some (.shared bytes)
#guard (expireBoth.map (·.port.closed)) == [true,true]
#guard (expireBoth[1]?.bind (fun p => read loan p alice)) == some bytes
#guard (publish { loanRoute with policy := .evict } published.port
  { key with generation := 2 } .normal).port.queued.map (·.key.generation) == [2,2]

end Loans
/-! ## LoLa complete envelope and HU6 metadata hand-back -/

namespace Envelope
open LoLa

private def limits : Limits := { metadata := 12, payload := 64, alignment := 8 }
private def cfg : Setup := ⟨loan,limits,0,[8,16],.neutral,by decide⟩
private def rust : Setup := ⟨fixed,limits,0,[8,16],.rust,by decide⟩
private def emit (c : Setup) (request : Option Nat) (raw : Bytes) : Option Bytes := do
  let a ← acquire c bytes request raw
  let b ← edit a (.write bytes.bytes)
  let d ← edit b .initializeTail
  let e ← edit d (.length (some 3))
  encode e

private def oneByte (c : Setup) : Option Bytes := do
  let a ← acquire c bytes (some 4) [3]
  let b ← edit a (.write [7])
  let d ← edit b .initializeTail
  let e ← edit d (.length (some 1))
  encode e

#guard (oneByte cfg).isSome && (oneByte rust).isNone

private def envelope := (emit cfg (some 3) [3,4]).getD []
private def corrupt := envelope.set 24 255
private def attrs : Metadata.Decoded :=
  { attributes := { bytes with payload := none }, present := some true }
private def decodeAttrs (_ : Bytes) := some attrs
private def bad (d : Metadata.Decoded) :=
  match handBack loanRoute (fun _ => some d) ⟨[8],3⟩ with
  | .error cause => some cause
  | .ok _ => none
#guard bad { attrs with attributes := { SomeIp.request with sink := none } } == some .required
#guard bad { attrs with attributes := { attrs.attributes with encoding := some 65536 } } ==
  some .required
#guard bad { attrs with present := some false } == some .required
#guard bad { attrs with attributes := { attrs.attributes with payload := some [] } } ==
  some .required
#guard bad { attrs with format := 1, present := none } == some .decode
#guard bad { attrs with attributes := publication, present := some false, family := none } ==
  some .required
#guard bad { attrs with attributes := publication, present := some false, family := some 1 } ==
  some .presence
#guard bad { attrs with family := some 1 } == some .route
#guard bad { attrs with layout := some 1 } == some .route
#guard bad { attrs with wire := some (.native 1 3 1) } == some .route
#guard bad { attrs with attributes := { attrs.attributes with source.authority := "else" } } ==
  some .filter
#guard bad attrs == none
private def receiver : Receiver cfg := { queue := [corrupt,envelope] }
private def receivedFrame := pull cfg 2 decodeAttrs false receiver 2
private def retained := pull cfg 1 decodeAttrs true { queue := [envelope] } 1

#guard envelope.length > 24
#guard checkEnvelope limits 0 envelope == some (partsOf bytes [3,4])
#guard (checkEnvelope limits 1 envelope).isNone
#guard (checkEnvelope limits 8 envelope).isSome
#guard (checkEnvelope limits 0 corrupt).isNone
#guard (checkEnvelope limits 0 (envelope.take 23)).isNone
#guard (checkEnvelope limits 0 (envelope.set 5 1)).isNone
#guard !setupMaps limits 0 [1]
#guard (emit cfg none [3]).isNone
#guard (emit cfg (some 3) []).isNone
#guard (emit rust (some 3) [3]).isSome && (emit rust (some 4) [3]).isNone
#guard (emit cfg (some 4) [3]).isSome
#guard (rustSetup loan limits 0 [8]).isNone
#guard (rustSetup fixed { limits with alignment := 1 } 0 [8]).isNone
#guard hintUri "//device1/03ba/01/03/9876".toUTF8.data.toList == some publication.source
#guard (hintUri "up://device1/3BA/1/1/9876".toUTF8.data.toList).isNone
#guard receivedFrame.1 == .frame 1 bytes && receivedFrame.2.counts == [(23,.envelope)]
#guard ((complete receivedFrame.2 0).bind (complete · 0)).isNone
#guard ((release receivedFrame.2 1).bind (release · 1)).isNone
#guard (pull cfg 1 decodeAttrs false receiver 2).1 == .ownerLimit
#guard (pull cfg 2 decodeAttrs false receiver 1).1 == .workLimit
#guard (pull cfg 2 (fun _ => some { attrs with attributes := publication, present := some false })
  false receiver 2).2.counts ==
  [(23,.element .presence),(23,.envelope)]
#guard retained.1 == .frame 0 bytes
private def otherHint := envelope.set 26 97
private def kept := (pull cfg 1 decodeAttrs true { queue := [otherHint] } 1).2
#guard kept.retained == [(0,23,otherHint)]
#guard (discard kept 0).map Receiver.counts == some [(23,.retainedLoss)]
#guard ((discard kept 0).bind (discard · 0)).isNone
#guard (revisit cfg decodeAttrs kept 0).map Prod.fst == some (.frame 0 bytes)
#guard ((revisit cfg decodeAttrs kept 0).bind
  (fun p => discard p.2 0)).isNone

end Envelope

/-! ## Native header vectors and independent return cells -/

namespace BankTrace
open Iceoryx2

private def limits : Limits := { metadata := 32, payload := 64, alignment := 4 }
private def layoutA : Layout := ⟨21,24,1,8⟩
private def physicalFrame : Frame :=
  { headerBase := 8, headerBytes := header .littleEndian layoutA
    base := 8, region := List.replicate 25 7 }
private def wideGap := { physicalFrame with headerBytes := header .littleEndian ⟨16,24,1,8⟩ }
private def big := { limits with order := Endian.bigEndian }
private def bigFrame := write big 8 8 [1,2,3] [5] 2

#guard checkLayout limits 0 0 ⟨0,0,0,8⟩ == some .mappedAddress
#guard checkLayout limits 8 0 ⟨0,0,0,8⟩ == none
#guard check limits physicalFrame == none
#guard check limits wideGap == none
#guard check limits { physicalFrame with region := List.replicate 100 0 } == some .extent
#guard check limits { physicalFrame with base := 9 } == some .mappedAddress
#guard check limits { physicalFrame with headerBytes := physicalFrame.headerBytes.set 2 1 } ==
  some .reserved
#guard checkLayout limits 0 24 ⟨25,24,0,4⟩ == some .overlap
#guard checkLayout limits 0 24 ⟨12,24,0,3⟩ == some .alignment
#guard checkLayout { limits with addressMax := 255 } 0 24 ⟨12,24,0,256⟩ == some .width
#guard bigFrame.map (fun f => f.region) == some [1,2,3,0,5,0,0]
#guard (bigFrame.bind (fun f => (physical big f).toOption)) == some ⟨[1,2,3],1⟩
#guard (library loan (fun _ => some ⟨0,publication,some false,none,none,none⟩)
  ⟨[1],1⟩).toOption.isNone
#guard (Iceoryx2.receive limits loan (fun _ => none) physicalFrame).toOption.isNone

private def t (action : Action) (i := 0) : Event := { actor := .transport, action, cell := i }
private def w (action : Action) (i := 0) (tenure := 1) : Event :=
  { actor := .worker i tenure, action, cell := i }
private def start := [t .arrive,t .debit,t .reserve,t .pin,t .pop]
private def ready := start ++ [{ actor := .holder 0, action := .drop }]
private def produce := [w .claim,w .request,w .arbitrate,w .grant,w .acquire]
private def run (events : List Event) := events.foldl step (initial 2 1)
private def producing := run (ready ++ produce)
private def committed := step producing (w .commit)
private def released := step (step committed (w .finish)) (w .release)
private def quiescent := step (step released (w .disarm)) (w .decrement)
private def retired := [t .retire,t .seal,t .detach,
  { actor := .manager ⟨0,0⟩, action := .destroy },
  { actor := .manager ⟨0,0⟩, action := .acknowledge },t .replace].foldl step quiescent
private def done := step retired (w .done)
private def paused := (ready ++ produce ++ [w .commit,t .arrive,t .debit 1,t .reserve 1,
  t .pin 1,t .pop 1,{ actor := .holder 2, action := .drop, cell := 1 },
  w .claim 1 3,w .request 1 3]).foldl step (initial 2 1)
private def second := [w .finish,w .release,w .arbitrate 1 3,w .grant 1 3,w .acquire 1 3,
  w .commit 1 3].foldl step paused

private def fiveArrivals := (List.replicate 5 (t .arrive)).foldl step (initial 1 1)
#guard fiveArrivals.endpoints[0]?.map Endpoint.incoming == some [0]
#guard outcome fiveArrivals (t .arrive) == .disabled
#guard (Iceoryx2.configure 1 2 ⟨3,5,4⟩ 6 10).isNone
#guard (Iceoryx2.configure 1 2 ⟨3,5,5⟩ 5 10).isNone
#guard (Iceoryx2.configure 1 2 ⟨3,5,5⟩ 6 10).map Bank.reserved == some (6,10)
#guard (Iceoryx2.configure 2 6 ⟨4,8,8⟩ 24 48).map Bank.reserved == some (24,48)
#guard (Iceoryx2.configure 2 6 ⟨4,8,8⟩ 24 47).isNone
#guard (Iceoryx2.configure (2^63) 0 ⟨1,1,1⟩ 0 0).isNone
#guard outcome producing (w .commit) == .applied && outcome committed (w .commit) == .disabled
#guard (step committed (t .collect)).archived == [0]
#guard (workerStep (initial 0 0) (w .commit 0 0)
  { phase := .producing, sample := some 3, lease := some ⟨0,0⟩ }
  { producer := .granted 0 }).isNone
private def pinned := run [t .arrive,t .debit,t .reserve,t .pin]
private def boundLimits := { limits with alignment := 8 }
private def refused := receiveHead pinned 0 ⟨0,0⟩ loan boundLimits
  (fun _ => { physicalFrame with headerBytes := physicalFrame.headerBytes.set 0 1 })
  (fun _ => none)
private def failed := (refused.map Prod.snd).getD (initial 0 0)
#guard refused.isSome && (refused.bind Prod.fst).isNone
#guard failed.refusals == [(0,23,.binding .version)] && failed.debits == 1
#guard failed.cells[0]?.map Owner.phase == some .ready && pins failed ⟨0,0⟩ == 1
#guard (receiveHead failed 0 ⟨0,0⟩ loan boundLimits (fun _ => physicalFrame)
  (fun _ => none)).isNone
#guard (receiveHead pinned 0 ⟨0,0⟩ loan boundLimits (fun _ => physicalFrame)
  (fun _ => none)).map (·.2.refusals) == some [(0,23,.element .decode)]
#guard (receiveHead pinned 0 ⟨0,0⟩ loan boundLimits (fun _ => physicalFrame)
  (fun _ => some { attributes := publication, present := some false })).map (·.2.refusals) ==
  some [(0,23,.element .presence)]
#guard (receiveHead pinned 0 ⟨0,0⟩ loan boundLimits (fun _ => physicalFrame)
  (fun _ => some { attributes := { publication with encoding := some 9 },
                   present := some true })).bind Prod.fst ==
    some { publication with encoding := some 9, payload := some [7] }
private def returnedFailure := (produce ++ [w .commit,w .finish,w .release,w .disarm,
  w .decrement,w .done]).foldl step failed
#guard returnedFailure.refusals == failed.refusals && returnedFailure.repayments == [1]
#guard returnedFailure.endpoints[0]?.map Endpoint.returned == some [0]
#guard step (initial 0 1) (t .debit) == initial 0 1
#guard step (initial 1 1) (t .reserve) == initial 1 1
#guard used (run [t .debit,t .reserve,t .pin,t .pop]) == 0
#guard (run [t .debit,t .reserve,t .pin,t .pop]).repayments.isEmpty
#guard (run [t .debit,t .reserve,t .retire,t .seal,t .pin]).cells[0]?.map Owner.phase ==
  some .reserved
#guard (run ready).cells[0]?.map Owner.phase == some .ready
#guard step (run ready) (w .claim 1) == run ready
#guard committed.endpoints[0]?.map Endpoint.returned == some [0]
#guard committed.endpoints[0]?.map Endpoint.producer == some (.granted 0)
#guard step paused (w .arbitrate 1 3) == paused
#guard second.endpoints[0]?.map Endpoint.returned == some [0,2]
#guard pins released ⟨0,0⟩ == 1 && pins quiescent ⟨0,0⟩ == 0
#guard used retired == 1 && retired.endpoints[0]?.map Endpoint.incarnation == some 1
#guard done.repayments == [1] && used done == 0
#guard committed.debits == 1 && quiescent.debits == 1 && done.debits == 0
#guard retired.archived == [0] && retired.arrivals == [0] && conserved retired
#guard !valid { committed with debits := 0 }
#guard !valid { retired with archived := [] }
#guard (step done (w .done)).repayments == [1]
#guard (step done (t .reclaim)).cells[0]?.map Owner.tally == some 1
#guard (step producing (w (.fault .uncertain))).endpoints[0]?.map Endpoint.producer ==
  some (.granted 0)
#guard (step producing (w (.fault .uncommittedQuiescent))).endpoints[0]?.map Endpoint.producer ==
  some .free
#guard used (step producing (w (.fault .uncertain))) == 1
#guard (step producing (w (.fault .uncertain))).repayments.isEmpty

private def overflow := { (quiescent.cells[0]?).getD ({} : Owner) with tally := 4294967295 }
private def wrapped := step (setOwner quiescent 0 overflow) (w .done)
private def stale := step (step done (t .reclaim)) (t .debit)

#guard wrapped.cells[0]?.map Owner.tally == some 0 && wrapped.repayments == [1]
#guard step stale (w .release) == stale
#guard step stale (w .done) == stale
#guard (step (step producing (w (.fault .uncertain))) (w (.fault .uncertain))).cells[0]?.map
  Owner.faults == some [.uncertain]
#guard (run [t .retire,t .seal,t .detach,t .replace]).endpoints[0]?.map Endpoint.membership ==
  some .detached

end BankTrace
/-! ## SOME/IP protocol admission, settlement races and event delivery -/

namespace WireTrace
open SomeIp

private def outgoing := issue {} request 1000 .accepted
private def indeterminate := issue {} request 1000 .indeterminate
private def atTie := answer outgoing 1500 (answerBytes 1)
private def unknown := answer outgoing 1499 ((answerBytes 1).set 15 64)
private def stock : SomeIp.Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def bindKey : SomeIp.Key :=
  .outgoing ⟨17,method.server,none⟩ 1
private def prepared := (SomeIp.prepare (rpc 4) (runtime 1000) request).toOption.map Prod.snd
private def inFlight := activate (prepared.getD {}) 0
private def incoming := reserve method {} (runtime 1000) stock .accepted
private def active := activate incoming 0
private def reconstructed := (byTenure active 0).map (·.draft.request)
private def response := reply (reconstructed.getD request) ⟨0x44C7000,0x8000000000000012⟩ .ok
private def claimed := (reverseClaim method active (runtime 1100) response).2
private def reopened := (endOffer method claimed 0 1200 .refused).2
private def pushService : SomeIp.Service :=
  { classic := service, mechanism := .push, bound := 1 }
private def pullService := { pushService with mechanism := Mechanism.pull }
private def callId : Table := ⟨.method,[2,2],[(32767,1)]⟩
private def event : Contract :=
  { method with kind := .publish, address := publication.source }
private def eventWire : SomeIp.Wire :=
  { stock with service := 0x3BA, resource := 0x9876, major := 3, kind := 2
               client := 0, session := 0 }
private def expiryMethod := { method with expiry := some 1 }

#guard translate callId false 32767 == some 1 && translate callId true 1 == some 32767
#guard translate { callId with direct := [1] } false 32767 == none
#guard translate { callId with exceptions := [(32768,1)] } false 32768 == none
#guard (checkContract { method with expiry := some 6 }).isSome
#guard (checkContract { method with boundary := .association }).isSome
#guard (checkContract method true).isSome && (checkContract method false true).isSome
#guard checkContract { method with boundary := .missing } == some (.boundary method.address)
#guard setupError method { pullService with classic.config.pull := false
                                            classic.config.push := false
                                            mechanism := .leg .accepted } ==
  some (.delivery method.address)
private def extra := { method with tables := [⟨.method,[],[(32767,1)]⟩] }
#guard checkContract extra == none && mapped extra .method 7 == some 7
#guard (checkContract { method with tables := [⟨.method,[],[(32767,7)]⟩] }).isSome
#guard inbound method (runtime 1000).ctx [255,255,129] false == .discarded
#guard inbound method (runtime 1000).ctx [255,255,129,0] false == .control
#guard successor 65535 == 1 && successor 1 == 2
#guard parse stock.bytes == some stock
#guard inbound method (runtime 1000).ctx [0] true == .withheld
#guard inbound method (runtime 1000).ctx [0] false == .discarded
#guard inbound method (runtime 1000).ctx (stock.bytes.set 12 3) false == .badProtocol
#guard inbound method (runtime 1000).ctx (stock.bytes.set 14 1) false == .noReturn
#guard inbound method (runtime 1000).ctx (stock.bytes.set 14 32) false == .unsupportedSegment
#guard inbound { method with segment := true } (runtime 1000).ctx
  (stock.bytes.set 14 32) false (.assembled []) == .dispatch stock
#guard (reserve method {} (runtime 1000) { stock with session := 0, major := 8 } .refused).counts
  == [.session]
#guard (reserve method {} (runtime 1000) { stock with major := 2 } .refused).counts ==
  [.generatedFailed]
#guard (reserve method {} (runtime 1000) { stock with resource := 1 } .accepted).generatedOffers ==
  [generated { stock with resource := 1 } 3]
#guard (reserve method incoming (runtime 1000) stock .accepted).counts == [.repeated]
#guard (reserve method incoming (runtime 1000) { stock with body := [1] } .accepted).counts ==
  [.body]
#guard (reserve method { capacity := 0 } (runtime 1000) stock .accepted).counts == [.capacity]
#guard (receiveRequest method pushService (runtime 1000) stock .accepted).cache.counts ==
  [.requestNotDelivered]
#guard (receiveRequest method pullService (runtime 1000) stock .accepted).classic.fifo.length == 1
#guard (answer (prepared.getD {}) 1000 (answerBytes 1)).counts == [.unmatched]
#guard (answer outgoing 1501 (answerBytes 1)).counts == [.unmatched]
#guard correlation atTie 0 == some request.id
#guard (answer atTie 1500 (answerBytes 1)).counts == [.unmatched]
#guard unknown.counts == [.unlisted]
#guard (expire method unknown 0 1501).counts == [.answerNotDelivered,.unlisted]
#guard (expire method outgoing 0 1501).counts.isEmpty
#guard (expire method outgoing 0 1501).due.map (·.2.requestId) == [some request.id]
#guard (expire method inFlight 0 1501).due.isEmpty
#guard (settle method inFlight 0 1501 .accepted).2.due.length == 1
#guard (settle method inFlight 0 1501 .refused).2.due.isEmpty
#guard (endOffer method atTie 0 1500 .refused).2 == atTie
#guard (endOffer method atTie 0 1500 .indeterminate).2.counts == [.uncertain]
#guard (attemptsFor retried request.id).length == 2
#guard (SomeIp.prepare (rpc 4 { indeterminate with capacity := 1 })
  (runtime 1001) request).toOption.isNone
#guard (SomeIp.prepare (rpc 4 { wider := [bindKey] }) (runtime 1001) request).toOption.isNone
#guard (restart { method with boundary := .bound 10 } outgoing 1490 false).blockedUntil ==
  some 1500
#guard (settle method (restart method inFlight 1010 false) 0 1100 .accepted).2.cursor.isEmpty
#guard (reverseClaim method {} (runtime 1100) response).2.counts == [.responseRefused]
#guard (reverseClaim method active (runtime 1100)
  { response with source := { method.address with authority := "other" } }).2.counts ==
  [.responseRefused]
#guard reconstructed.any (providerReply · response)
#guard !reconstructed.any (providerReply · { response with ttl := some 1 })
#guard (reverseClaim method active (runtime 1100) response).1.toOption ==
  some (generated stock 0)
#guard (settle method reopened 0 1201 .refused).2 == reopened
#guard (endOffer method claimed 0 1501 .refused).2.counts == [.expired]
#guard (expire expiryMethod reopened 0 1501 .refused).counts == [.generatedFailed,.expired]
#guard (expire expiryMethod reopened 0 1501).generatedOffers == [generated stock 1]
#guard answerSlot method { stock with kind := 129 } == none
#guard answerSlot { method with failure := some ⟨some 9,3⟩ }
  { stock with kind := 129, code := 1 } == some (some 9,some [])
#guard answerSlot method { stock with kind := 128, code := 1, body := [4] } ==
  some (none,none)
#guard decodeCode method 64 == .unknown && decodeCode method 9 == .dataLoss
#guard (sendEvent event {} (runtime 1000) publication []).toOption.map Prod.fst == some eventWire
#guard (ingest event pushService (runtime 1000) eventWire.bytes).classic.owed.length == 1
#guard (ingest event pullService (runtime 1000) eventWire.bytes).classic.fifo.length == 1
#guard (ingest event { pullService with bound := 0 } (runtime 1000) eventWire.bytes).cache.counts
  == [.eventNotDelivered]
#guard (ingest event pushService (runtime 1000) (eventWire.bytes.set 15 1)).cache.counts ==
  [.eventRefused]

private def connection (n time : Nat) : Runtime :=
  { runtime time with ctx := { (runtime time).ctx with association := some n } }
private def affinity :=
  { method with affinity := true, connections := true, boundary := .association }
private def secured : Deployment := ⟨affinity,pullService,by decide⟩
private def connectionState :=
  (sendRequest secured (connection 5 1000) request .accepted 1000).2.cache
private def timeoutService := { pullService with cache := outgoing }
private def timedOut := tick method timeoutService 0 1501
private def eventOnly := { event with kind := .notification, recipients := [SomeIp.request.source] }
private def notification := { publication with kind := .notification, sink := some request.source }
private def badRequest := { request with priority := .cs2 }
private def deferred := answer inFlight 1100 (answerBytes 1)
private def freshAttempt := (settle method deferred 0 1102 .refused).2

#guard (sendRequest (rpc 1) (runtime 1000) request .indeterminate 1000).1 == .unavailable
#guard (sendRequest (rpc 1) (runtime 1000) badRequest .accepted 1000).1 == .invalidArgument
#guard (sendRequest (rpc 1) { runtime 1000 with offered := false } request .accepted 1000).1 ==
  .unavailable
#guard (sendRequest (rpc 1) (runtime 1501) request .accepted 1501).1 == .deadlineExceeded
#guard (attemptsFor connectionState request.id).length == 1
#guard (forward affinity (lose connectionState 5) (connection 6 1499)
  (generated stock 0)).counts == [.unmatched]
#guard (forward affinity (lose connectionState 5) (connection 5 1499)
  (generated stock 0)).counts == [.unmatched]
#guard (live timedOut.cache.journal).isEmpty && timedOut.classic.fifo.length == 1
#guard (tick method timedOut 0 1502).classic.fifo.length == 1
#guard (tick method { timeoutService with bound := 0 } 0 1501).cache.counts == [.timeoutFailed]
#guard correlation freshAttempt 0 == some request.id
private def candidate := [255,255,129,0] ++ stock.bytes.drop 4
private def testStack : SdStack := ⟨fun _ => true, fun _ => some true⟩
private def observeSd (bs : Bytes) (stack : SdStack) :=
  (ingest method pullService (runtime 1000) bs (sd := some stack)).cache.counts
#guard observeSd [255,255,129] testStack == [.framing]
#guard observeSd [255,255,129,0] testStack == []
#guard observeSd candidate { testStack with header := fun _ => false } == []
#guard observeSd candidate { testStack with body := fun _ => none } == []
#guard observeSd candidate testStack == [.declined]
private def unreachable := { runtime 1000 with offered := false }
#guard (match sendEvent eventOnly {} unreachable notification [request.source] with
  | .error .unavailable => true
  | _ => false)
#guard (sendEvent event {} unreachable publication []).toOption.isSome
private def pubContract := { event with recipients := [authorityOnly "local"] }
private def pubIn := ingest pubContract pullService (runtime 1000) eventWire.bytes
  (recipient := some (authorityOnly "local"))
#guard pubIn.classic.fifo.head?.join.map (fun m => (m.sink,m.priority)) == some (none,.cs1)
#guard (Classic.receive pubIn.classic registration.pattern 1000).1.toOption.isSome
#guard { pubContract with priorityOverride := some .cs5 }.priority == .cs5
#guard (sendEvent eventOnly {} (runtime 1000) notification []).toOption.isNone
#guard (sendEvent eventOnly {} (runtime 1000) notification [request.source]).toOption.isSome
#guard (reverseWire method stock
  { response with status := some .dataLoss, encoding := some 9, payload := some [5] }).map
    SomeIp.Wire.body ==
  some []
#guard (mqtt "client" false response).toOption.bind
  (fun p => p.properties.lookup "8") == some "0"

end WireTrace

/-! ## Native extent checks and the binding-owned suffix -/

private def nativeEmpty := { route with wire := .native 7 0 8 }
private def shortSlot : ZeroCopy.Slot :=
  { requested := 3, extent := 5, sample := { message := bytes } }

#guard !native.route.accepts bytes && !nativeEmpty.accepts publication
#guard nativeEmpty.accepts { bytes with payload := some [] }
#guard (ZeroCopy.shorten loanRoute shortSlot 3).map ZeroCopy.Slot.surrendered == some [0,0]
#guard (ZeroCopy.shorten fixed.route shortSlot 3).isNone
#guard !ZeroCopy.exactSize loanRoute { shortSlot with surrendered := [9] }
#guard (ZeroCopy.giveBack fixed Loans.writer Loans.key).isNone

end UPProtocol.Transport.Examples
