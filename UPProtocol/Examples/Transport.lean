import UPProtocol.Spec.Transport
import UPProtocol.Thm.Transport
import UPProtocol.Examples.Transport.Classic
import UPProtocol.Examples.Transport.Custody
import UPProtocol.Examples.Transport.Iceoryx2
import UPProtocol.Examples.Transport.LoLa
import UPProtocol.Examples.Transport.Message
import UPProtocol.Examples.Transport.SomeIp
import UPProtocol.Examples.Transport.ZeroCopy

/-!
# Executable transport scenarios

## Main definitions

Local fixtures exercise admission, copies, leases, both sample formats and SOME/IP retries.

## Main theorems

The guards below illustrate the results in `UPProtocol.Thm.Transport` on concrete inputs.

## up-spec References

* `basics/uattributes.adoc`
  * `def~umessage-send-validation-set~2`
* `up-l1/utransport.adoc`
  * `dsn~utransport-send-refusal-order~1`
  * `dsn~utransport-send-refusal-order-out-of-range~1`
* `up-l1/bindings/mqtt_5.adoc`
  * `dsn~up-transport-mqtt5-segment-authority-value~2`
* `up-l1/utransport-owned/overview-and-send.adoc`
  * `req~utransport-owned-send-one-copy~1`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-send-multi-receiver-overflow~1`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-live-uniqueness~1`
* `up-l1/bindings/lola/profile-and-sample-envelope.adoc`
  * `dsn~up-transport-lola-envelope-layout~1`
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
-- Held undelivered message: unregistration cancels it and completes; after
-- re-registration of the same tuple it is never delivered, while a later arrival is.
#guard (unregister queued registration none).1 == some .ok
#guard (unregister queued registration none).2.owed.isEmpty
private def reRegistered := (register (unregister queued registration none).2 registration).2
#guard (dispatch reRegistered 1000).1.isNone
#guard ((dispatch (arrive reRegistered (some publication) 1000) 1000).1.map
  (·.generation)) == some 1
#guard (unregister (dispatch queued 1000).2 registration none).1.isNone
#guard (unregister (dispatch queued 1000).2 registration (some 0)).1 == some .ok
#guard (dispatch (unregister (dispatch queued 1000).2 registration (some 0)).2 1001).1.isNone
-- Reentrant case: after self-unregistration and re-registration, the old running call (an
-- earlier generation) does not block a new unregistration of the tuple.
private def selfEnded := (unregister (dispatch queued 1000).2 registration (some 0)).2
#guard (unregister (register selfEnded registration).2 registration none).1 == some .ok

-- Even an unmatched caller number is an outside origin. Its wait survives removal.
#guard Id.run do
  let running := (dispatch queued 1000).2
  let (.waiting p,s) := startUnregister running registration (some 9) | return false
  let (.done .ok,gone) := startUnregister s registration (some 0) | return false
  let (.ok,again) := register gone registration | return false
  let done := returned again 0
  return p.caller.isNone && p.generation == 0 && generation done registration == some 1 &&
    (resumeUnregister again p).1 == .waiting p &&
    resumeUnregister (returned gone 0) p == (.done .notFound,returned gone 0) &&
    resumeUnregister done p == (.done .notFound,done)

/-! ## Binding vectors at the presence boundaries -/

#guard (cloudProto { publication with ttl := some 0 }).toOption.map CloudEvent.integers == some []
#guard (cloud { empty with encoding := some 0 }).toOption.bind
  (·.strings.lookup "datacontenttype") == some "application/octet-stream"
#guard ((cloud publication).toOption.bind (·.strings.lookup "datacontenttype")).isNone
#guard (unregister service ⟨⟨resourceAt publication.source,none⟩,13⟩ none).1 ==
  some .invalidArgument

#guard serviceName "local" SomeIp.request == some "up/service/3/1/1/7"
#guard serviceName "local" publication == some "up/device1/3BA/1/3/9876"
#guard iceAdmitted [.inlineBytes 8] [.inlineBytes 8] true true true
#guard !iceAdmitted [.inlineBytes 8] [.inlineBytes 8] true false true
-- The sealed 41-byte Zenoh vector (up-l1/bindings/zenoh.adoc:141–155) supplies the codec pair,
-- with the vendor-assigned source `up:/80AB/1/3/80CD`. Only the outer framing is modeled.
private def zenohVector : Bytes :=
  [0x01,0x0A,0x12,0x09,0xE6,0x71,0x00,0x00,0x00,0x00,0x93,0x01,0x11,0x10,
   0xD4,0xC3,0xE6,0x17,0xEF,0x42,0x93,0x10,0x01,0x1A,0x0C,0x10,0xAB,0x81,
   0x02,0x18,0x01,0x20,0x03,0x28,0xCD,0x81,0x02,0x28,0x02,0x60,0x07]
private def zenohFields : Message :=
  { id := ⟨0x01930000000071E6,0x9342EF17E6C3D410⟩, source := ⟨"",0x80AB,1,3,0x80CD⟩
    kind := .publish, priority := .cs1, encoding := some 7 }
private def zenohEmpty := { zenohFields with payload := some [] }
-- Control only: type `0x10AB` frames and decodes, but lies in the reserved range that
-- `req~uri-entity-type-id-registry-assignment~1` lets no author be assigned.
private def zenohReservedVector : Bytes :=
  [0x01,0x0A,0x12,0x09,0xE6,0x71,0x00,0x00,0x00,0x00,0x93,0x01,0x11,0x10,
   0xD4,0xC3,0xE6,0x17,0xEF,0x42,0x93,0x10,0x01,0x1A,0x0B,0x10,0xAB,0x21,
   0x18,0x01,0x20,0x03,0x28,0xCD,0x81,0x02,0x28,0x02,0x60,0x07]
private def zenohReservedFields := { zenohFields with source := ⟨"",0x10AB,1,3,0x80CD⟩ }

#guard zenohVector.length == 41 && zenohAttributes (some zenohVector) == some zenohVector.tail
#guard (zenoh (fun _ => zenohVector.tail) "local" zenohEmpty).map Resource.attachment ==
  some zenohVector
#guard zenohReceive (some zenohVector) [] (fun bs => if bs == zenohVector.tail then
  some zenohFields else none) == some zenohEmpty
#guard zenohFields.source.service == 0x80AB && Basics.UUri.eligible 0x80AB == some .vendor
#guard (zenohVector.drop 24).take 5 == [0x0C,0x10,0xAB,0x81,0x02]
#guard zenohReservedVector.length == 40 && zenohReservedVector != zenohVector &&
  zenohReservedVector.take 24 == zenohVector.take 24 &&
  zenohReservedVector.drop 28 == zenohVector.drop 29
#guard zenohReceive (some zenohReservedVector) [] (fun bs =>
  if bs == zenohReservedVector.tail then some zenohReservedFields else none) ==
    some { zenohReservedFields with payload := some [] }
#guard zenohReservedFields.source.service == 0x10AB && (Basics.UUri.eligible 0x10AB).isNone
#guard zenohAttributes (some [1]) == none && zenohAttributes (some [2,7]) == none
#guard zenohAttributes (some [1,7]) == some [7]
#guard zenohReceive (some [1,7]) [] (fun _ => some publication) == some publication
#guard (zenohReceive (some [1,7]) [1] (fun _ => some publication)).isNone
#guard !iceCompatible [.pointer] [.pointer] true
#guard (zenoh (fun _ => [7]) "local" empty).map Resource.attachment == some [1,7]
#guard (zenoh (fun _ => [7]) "local" publication).map Resource.key ==
  some "up/device1/3BA/1/3/9876/{}/{}/{}/{}/{}"
#guard zenohPriority .cs4 == "INTERACTIVE_LOW"
-- An unspecified priority uses the effective CS1 class.
#guard zenohPriority .unspecified == "DATA_LOW" && zenohPriority .cs1 == "DATA_LOW"
#guard (zenoh (fun _ => [7]) "local" { publication with priority := .unspecified }).map
  Resource.priority == some "DATA_LOW"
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
-- `dsn~up-transport-mqtt5-ttl-receiver-expiry~1` / `-zero-interval~2`: a unique valid TTL user
-- property governs whatever the Message Expiry Interval says, including `0`; only a zero
-- interval WITHOUT the property is rejected, and an invalid or duplicated property never falls
-- back to the interval.
#guard restoreTtl ["1500"] (some 0) == some 1500
#guard restoreTtl ["1500"] none == some 1500
#guard restoreTtl [] (some 0) == none
#guard restoreTtl ["1500", "1500"] (some 0) == none && restoreTtl ["0"] (some 2) == none
#guard (mqtt "local" false localTopic).toOption.map Packet.target == some "device1/3BA/1/3/9876"
#guard (zenoh (fun m => if m.sink.isSome then [4] else []) "local" localTopic).map
  Resource.attachment == some [1,4]
#guard restoreBody none [] == some (none,none)
#guard restoreBody (some "0") [] == some (some 0,some [])
#guard restoreBody none [3] == none && restoreBody (some "65536") [] == none

-- Exercise the packet inverse, including TTL's stricter decimal syntax.
private def decodePacket (m : Message) (update : Packet → Packet) : Option Message := do
  let packet ← (mqtt "service" false m).toOption
  (unmqtt fixtureParser (update packet)).toOption

private def changeProperty (m : Message) (key value : String) :=
  decodePacket m fun p =>
    { p with properties := p.properties.map fun (k,v) => (k, if k == key then value else v) }

private def permitted := { tokenRequest "t" with permission := some 7 }
#guard decodePacket responseFixture (fun p => { p with contentType := some "07" }) ==
  some responseFixture
#guard (decodePacket publication (fun p => { p with contentType := some "00" })).any fun m =>
  m.encoding == some 0 && m.payload == some []
#guard [none,some "",some "-1",some "+7",some "7x",some "65536"].all fun ct =>
  (decodePacket responseFixture (fun p => { p with contentType := ct })).isNone
#guard changeProperty permitted "7" "07" == some permitted
#guard (changeProperty permitted "7" "4294967296").isNone
#guard changeProperty responseFixture "8" "-01" == some responseFixture
#guard ["+1","0x1","2147483648","-2147483649"].all fun v =>
  (changeProperty responseFixture "8" v).isNone
#guard (changeProperty responseFixture "6" "0500").isNone

-- Binary CloudEvents inbound (`up-l1/bindings/cloudevents.adoc:473-486`): `datacontenttype` is
-- not a binary discriminator. Valid binary data with a valid `pformat` keeps the exact octets and
-- the encoding identifier whether the media type is the sender's, missing or different; only a
-- typed payload variant is refused.
private def ceBinary := { publication with payload := some [1, 2, 3], encoding := some 7 }
private def ceInput (f : List (String × String) → List (String × String)) (d : CloudData) :
    Option CloudInput :=
  (cloud ceBinary).toOption.map fun e => ⟨f e.strings, e.integers, d⟩
private def ceNoType (ss : List (String × String)) : List (String × String) :=
  ss.filter (·.1 != "datacontenttype")
private def ceReceived (f : List (String × String) → List (String × String)) (d : CloudData) :
    Option (Option Bytes × Option Nat) :=
  (ceInput f d).bind fun i =>
    (uncloudInput fixtureParser i).toOption.map fun m => (m.payload, m.encoding)
#guard ((cloud ceBinary).toOption.bind (·.strings.lookup "datacontenttype")) ==
  some "application/octet-stream"
#guard ceReceived id (.binary [1, 2, 3]) == some (some [1, 2, 3], some 7)
#guard ceReceived ceNoType (.binary [1, 2, 3]) == some (some [1, 2, 3], some 7)
#guard ceReceived (fun ss => ceNoType ss ++ [("datacontenttype", "text/plain")])
  (.binary [1, 2, 3]) == some (some [1, 2, 3], some 7)
#guard ceReceived id .typed == none

private def withToken := { SomeIp.request with token := some "" }
#guard withToken.valid && withToken != SomeIp.request
#guard (mqtt "local" false SomeIp.request).toOption.isSome
#guard (mqtt "local" false SomeIp.request).toOption != (mqtt "local" false withToken).toOption
#guard ((mqtt "local" false withToken).toOption.bind (·.properties.lookup "10")) == some ""
#guard ((mqtt "local" false SomeIp.request).toOption.bind (·.properties.lookup "10")) == none
-- One domain test for every emitted authority, including a local substitution.
private def ipFuture :=
  { localTopic with source := { localTopic.source with authority := "[v1.a+b]" } }
#guard ipFuture.valid
#guard (match mqtt "local" false ipFuture with | .error c => c == .outOfRange | .ok _ => false)
private def localSource := { localTopic with source := { localTopic.source with authority := "" } }
#guard (match mqtt "l+cal" false localSource with | .error c => c == .outOfRange | .ok _ => false)
#guard (mqtt "local" false localSource).toOption.isSome
#guard (mqtt "local" false
  { localTopic with source := { localTopic.source with authority := "[v1.ab]" } }).toOption.isSome

/-! ## MQTT authorities, filters and session recovery -/

private def localCfg : Config := { mapping := .mqttLocal, hostName := some "device1" }
private def plusHost := "[v1.a+b]"
private def plusSink := { publication with sink := some (authorityOnly plusHost) }
private def plusRequest :=
  { SomeIp.request with sink := some { SomeIp.method.address with authority := plusHost } }

-- Invalid syntax wins before mapping. A valid but unrepresentable segment is refused
-- only when the selected topic uses it and the gate reaches the mapping step.
private def authorityScope (c : Config) : Bool :=
  let invalid := ["abc#d","abc/d","abc\x00d"].all fun a =>
    gate c { localTopic with source := { localTopic.source with authority := a } } ==
      some .validation
  invalid && gate c ipFuture == some .domain && gate c plusRequest == some .domain &&
    gate c plusSink == (if c.mapping == .mqttLocal then none else some .domain)

#guard authorityScope localCfg && authorityScope remoteConfig
#guard gate { remoteConfig with rejectMissingRemoteSink := true }
  { ipFuture with sink := none } == some .destination
#guard mqttAuthorities "device1" false plusSink == ["device1"] &&
  mqttAuthorities "device1" true plusSink == ["device1",plusHost]
#guard [Mapping.zenoh,.iceoryx,.mqttLocal,.mqttRemote].all fun mapping =>
  let c : Config := { mapping, hostName := some plusHost }
  let allowed := mapping == .zenoh || mapping == .iceoryx
  (configure c).isSome == allowed && gate c localSource == (if allowed then none else some .domain)
    && (gate c ipFuture).isNone == allowed

-- Remaining Length grows by one and its encoded width grows by one at 128.
#guard [127,128].all fun n =>
  let m := { publication with source := ⟨"a",1,1,1,0x8000⟩, encoding := some 0,
                              payload := some [] }
  let p := { m with payload := some (List.replicate (n - mqttRemainingLength "a" false m) 0) }
  let size := if n == 127 then 129 else 131
  mqttRemainingLength "a" false p == n && mqttPacketSize "a" false p == size &&
    gate { localCfg with maxPacketBytes := some size } p == none &&
    gate { localCfg with maxPacketBytes := some (size - 1) } p == some .negotiated

private def fitsPacket (m : Message) : Bool :=
  let size := mqttPacketSize remoteConfig.emissionName true m
  gate { remoteConfig with maxPacketBytes := some size } m == none &&
    gate { remoteConfig with maxPacketBytes := some (size - 1) } m == some .negotiated
#guard fitsPacket (tokenRequest "t") && fitsPacket (tokenRequest ("".pushn 'a' 128))
#guard gate { remoteConfig with maxPacketBytes := some 1 } (tokenRequest "a\x00b") == some .domain

#guard mqttLocalFilters "device1" ⟨authorityOnly "*",some (authorityOnly "*")⟩ ==
  some ["+/+/+/+/+", "+/+/+/+/+/+/+/+/+/+"]
#guard mqttLocalFilters "device1" ⟨localSource.source,none⟩ == some ["device1/3BA/1/3/9876"]
#guard mqttRemoteFilter "device1" == some "+/device1"
#guard Id.run do
  let bad : Registration := ⟨⟨ipFuture.source,none⟩,13⟩
  let directed : Registration := ⟨⟨SomeIp.request.source,plusRequest.sink⟩,14⟩
  let (.ok,ready) := register { config := localCfg } registration | return false
  return register ready bad == (.outOfRange,ready) &&
    register ready directed == (.outOfRange,ready) &&
    mqttServiceFilters ready == some ["device1/3BA/1/3/9876"]

-- The broker sees the source filter alone. Both delivery paths check property 4 locally.
#guard Id.run do
  let pat : Pattern := ⟨authorityOnly "*",plusSink.sink⟩
  let (.ok,ready) := register { config := localCfg } ⟨pat,42⟩ | return false
  let .ok packet := mqtt "device1" false plusSink | return false
  let q := arrive (arrive ready (some localTopic) 1000) (some plusSink) 1000
  return packet.target == "device1/3BA/1/3/9876" &&
    packet.properties.lookup "4" == some (authorityOnly plusHost).render &&
    mqttServiceFilters ready == some ["+/+/+/+/+"] &&
    q.owed.map (·.message) == [plusSink] && (scan pat none 1000 q.fifo).1 == some plusSink

private def saved : Session :=
  { cleanStart := false, sessionExpiry := 60, active := ["topic"], acknowledged := ["topic"] }
#guard (reconnect saved false).2 == { subscribe := ["topic"] }
#guard (reconnect saved true).2 == {}

-- Lose a SUBACK, edit the desired set offline, then compare the two CONNACK outcomes.
#guard
  let connected := (reconnect saved true).1
  let (sent,_) := connected.syncFilters ["topic","A"]
  let (edited,offline) := sent.disconnect.syncFilters ["topic","B"]
  let (resumed,delta) := reconnect edited true
  let (reset,all) := reconnect edited false
  let (retry,replay) := reconnect sent.disconnect true
  offline == {} && edited.uncertain == ["A"] &&
    delta == { subscribe := ["B"], unsubscribe := ["A"] } &&
    all == { subscribe := ["topic","B"] } && replay == { subscribe := ["A"] } &&
    retry.ackSubscribe "A" sent.lastIssue == retry &&
    reset.acknowledged.isEmpty && resumed.ackSubscribe "A" sent.lastIssue == resumed &&
    ((resumed.ackSubscribe "B" resumed.lastIssue).ackUnsubscribe "A"
      resumed.lastIssue).required == {}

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
-- A bounded Owned message can be empty. A Zero-Copy writer starts with the full
-- grant, so its eight-byte route can promise index 7 but never index 8.
private def inspect8 :=
  { route with maxBytes := 8, paths := [⟨.send,[],none⟩,⟨.inspect,[],some [8]⟩] }
#guard (setup inspect8 cap).map Diagnosis.setting == some (.requiredExtent .inspect)
#guard (setup inspect8 cap).map Diagnosis.code == some .failedPrecondition
private def inspect7 := { inspect8 with paths := [⟨.send,[],none⟩,⟨.inspect,[],some [7]⟩] }
#guard (setup inspect7 cap).map Diagnosis.setting ==
  some (.requiredExtent .inspect)
#guard (setup { loanRoute with maxBytes := 8, paths := inspect7.paths } lender).isNone
#guard (setup { loanRoute with maxBytes := 8, paths := inspect8.paths } lender).map
  Diagnosis.setting == some (.requiredExtent .inspect)
#guard (consume traceHandle { message := publication, complement := [1] } .trace).isNone
#guard (consume traceHandle { message := publication, complement := [2] } .trace).isSome
#guard (readFrame own bytes true .ok).calls == 1
#guard (readFrame own empty true .ok).calls == 0
#guard (readFrame own publication true .ok).code == .invalidArgument
#guard (readFrame loan malformed false .ok).code == .invalidArgument
#guard (readFrame loan bytes false (fun _ => .error .invalidInput)).value == some bytes

private def crossing : Adapter.Offer :=
  { route, direction := .toClassic, kind := .publish, encoding := some 9
    maxBytes := 8, copies := 1, allocations := 1 }
private def origin := Adapter.deposit {} (.frame own) bytes
private def cross (outcome : Adapter.Outcome) :=
  Adapter.cross own origin 0 (some [crossing]) outcome

#guard (cross .delivered).1 == .downstream .delivered (some 1)
#guard (cross .delivered).2.live.lookup 0 == none && (cross .delivered).2.ended == [0]
#guard (cross (.refused .unavailable "link")).1 ==
  .downstream (.refused .unavailable "link") none
#guard (cross (.partialDelivery [3] "loss")).1 ==
  .downstream (.partialDelivery [3] "loss") none
#guard (cross (.lost "drop")).2.live.isEmpty && (cross (.lost "drop")).2.ended == [1,0]
-- Even a different route with the same number cannot take this frame.
#guard Adapter.cross native origin 0 (some [crossing]) .delivered ==
  (.refused [.routeMismatch (some 23) 23], origin)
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
#guard (Owned.readHeld own afterClose 2 true .ok).value == some bytes
#guard (Owned.readHeld native afterClose 2 true .ok).calls == 0
#guard (Owned.release own afterClose 2).map (fun a => (Owned.readHeld own a 2 true .ok).calls) ==
  some 0
#guard ((Owned.release own afterClose 2).bind (Owned.read · 2)).isNone
#guard ((Owned.release own afterClose 2).bind (Owned.release own · 2)).isNone
#guard (Owned.typedSend own {} publication 0 (fun _ => .ok []) .normal).arena.copies.isEmpty
#guard Owned.typedSend own {} publication 3 (fun _ => .error .invalidInput) .normal ==
  ⟨.invalidArgument,{},none⟩
-- Both transport failures return the original sender. A lost acknowledgement also
-- leaves an exposed copy. From either state the caller can release the sender once.
#guard
  let r := Owned.typedSend own {} publication 1 (fun _ => .ok [7]) .linkDown
  r.code == .unavailable && r.retained == some 0 && (r.arena.live.lookup 0).isSome &&
    (Owned.releaseSender own r.arena 0).isSome

private def typedAttempt (signal : Signal) :=
  Owned.typedSend own {} publication 3 (fun _ => .ok bytes.bytes) signal
#guard [Signal.linkDown,.ackLost].all fun signal =>
  let r := typedAttempt signal
  r.code == (if signal == .ackLost then .unknown else .unavailable) &&
    r.retained == some 0 && (sender.live.lookup 0).isSome &&
    r.arena.live.lookup 0 == sender.live.lookup 0 &&
    (Owned.releaseSender own r.arena 0).any fun a =>
      (a.live.lookup 0).isNone && (Owned.releaseSender own a 0).isNone
#guard (typedAttempt .ackLost).arena == lost && (typedAttempt .linkDown).arena == sender
#guard Owned.send own (typedAttempt .linkDown).arena 0 .normal == (.ok,sent)
#guard typedAttempt .normal == ⟨.ok,sent,none⟩
-- Typed codec failures keep their reason through every wrapper.
#guard (Owned.typedSend own {} publication 3 (fun _ => .error .allocationFailed) .normal) ==
  ⟨.resourceExhausted,{},none⟩
#guard (Owned.typedSend own {} publication 3 (fun _ => .error .tooLarge) .normal).code ==
  .outOfRange
#guard (Owned.typedSend own {} publication 3 (fun _ => .error .unrepresentable) .normal).code ==
  .invalidArgument
#guard (readFrame own bytes true (fun _ => .error .allocationFailed)).code == .resourceExhausted
#guard (readFrame own bytes true (fun _ => .error .tooLarge)).code == .outOfRange
-- A foreign arena is NotFound before size or codec, at any size.
private def stranger : Handle := ⟨{ route with number := 12 },cap,by decide⟩
#guard Adapter.cross stranger origin 0 (some [{ crossing with route := stranger.route }])
  .delivered == (.refused [.routeMismatch (some 23) 12],origin)
#guard (Owned.typedSend stranger sender publication 1 (fun _ => .ok [7]) .normal).code == .notFound
#guard (Owned.typedSend stranger sender publication 99 (fun _ => .ok [7]) .normal).code == .notFound
#guard (Owned.typedSend own sender publication 99 (fun _ => .ok [7]) .normal).code == .outOfRange
#guard (Owned.manage stranger sent .close) == (some .ok,sent)
#guard (Owned.manage stranger sent .activate) == (some .notFound,sent)
#guard match Owned.receive stranger sent 0 false with | .error .notFound => true | _ => false

-- A one-frame scan releases the rejected head. Only the returned arena has the right suffix.
#guard Id.run do
  let h : Handle := ⟨{ route with depth := 2 },{ cap with depth := 2 },by decide⟩
  let enqueueByte := fun (a : Owned.Arena) (v : UInt8) =>
    Owned.typedSend h a publication 1 (fun _ => .ok [v]) .normal
  let first := enqueueByte {} 11
  let second := enqueueByte first.arena 12
  let accepts := fun (m : Message) => m.bytes == [12]
  let (.error .resourceExhausted,next) := Owned.pullScan h second.arena 0 accepts .normal 1
    | return false
  let (.ok (some id),last) := Owned.pullScan h next 0 accepts .normal 1 | return false
  return first.code == .ok && second.code == .ok && next.port.queued.length == 1 &&
    !next.port.tickets.contains ⟨⟨23,1,1⟩,0⟩ && (Owned.read last id).map Message.bytes == some [12]

-- A refused sender has a checked, single-use release.
private def downLink := (Owned.send own sender 0 .linkDown).2
#guard downLink.live.lookup 0 == sender.live.lookup 0
#guard (Owned.release own downLink 0).isNone
#guard (Owned.releaseSender own downLink 0).any fun a =>
  a.live.lookup 0 == none && a.copies == downLink.copies && a.next == downLink.next &&
    (Owned.send own a 0 .normal).1 == .failedPrecondition &&
    (Owned.releaseSender own a 0).isNone
#guard (Owned.releaseSender stranger downLink 0).isNone
#guard (Owned.releaseSender own sent 0).isNone
-- Binding control steps, including a self-close, keep a borrowed block stable.
#guard (Owned.bindingHistory own received [(.close, none), (.close, none)]).live.lookup 2 ==
  received.live.lookup 2
#guard (received.live.lookup 2).isSome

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
#guard
  let selfClosed := (Owned.manage push running .close running.port.running).2
  let finished := Owned.returned push selfClosed
  selfClosed.port.closed && (Owned.manage push selfClosed .close).1.isNone &&
    finished.port.running.isNone && Owned.returned push finished == finished &&
    (Owned.manage push finished .close).1 == some .ok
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
#guard (readHeld loan released alice true .ok).calls == 0
#guard (readHeld loan released bob true .ok).value == some bytes
#guard (readHeld loan released bob false .ok).calls == 0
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
#guard (encode loan pool bytes 65 (fun _ => .error .invalidInput)).1 == .outOfRange
#guard (encode loan pool bytes 3 (fun _ => .error .invalidInput)).2.returns == 1
#guard (encode fixed { pool with bound := (fixed.route,lender) } bytes 3
  (fun _ => .ok [2,4,6])).1 == .ok
#guard (encode loan pool bytes 0 (fun _ => .ok [])).1 == .ok
-- Allocation failures also return the Zero-Copy grant.
#guard (encode loan pool bytes 3 (fun _ => .error .allocationFailed)).1 == .resourceExhausted
#guard (encode loan pool bytes 3 (fun _ => .error .allocationFailed)).2.returns == 1
#guard (encode fixed pool bytes 65 (fun _ => .ok [])).1 == .notFound
#guard (encode fixed pool bytes 3 (fun _ => .ok [1,2,3])).1 == .notFound
-- A one-byte bounded attempt on a variable route: the grant is the whole slot, but the
-- encoder's two-byte result exceeds the requested span, so OutOfRange, one return, no publish.
#guard (encodeAttempt loan pool bytes 1 (fun _ => .ok [7,8])).1 == .outOfRange
#guard (encodeAttempt loan pool bytes 1 (fun _ => .ok [7,8])).2.returns == pool.returns + 1
#guard (encodeAttempt loan pool bytes 1 (fun _ => .ok [7,8])).2.port == pool.port
#guard (encodeAttempt loan pool bytes 1 (fun n => .ok (List.replicate n 7))).1 == .ok
#guard (encodeAttempt fixed { pool with bound := (fixed.route,lender) } bytes 1
  (fun _ => .ok [7])).1 == .invalidArgument
-- Logical offsets translate into the admitted backing.
#guard offset loan.route 0 == loan.route.stride
#guard physicalByte 4096 loan.route 0 0 == 4096
#guard physicalByte 4096 loan.route 1 0 == 4096 + loan.route.stride
#guard physicalByte 4096 loan.route (loan.route.slots - 1) (loan.route.stride - 1) <
  4096 + loan.route.stride * loan.route.slots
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

-- A native initialization belongs to a single tenure. Serialized edits remain repeatable.
private def nativeLoan : Handle :=
  ⟨{ loanRoute with wire := .native 7 8 8, maxBytes := 8, fixed := true },
    { lender with layouts := [7] },by decide⟩
#guard Id.run do
  let some p := initial nativeLoan | return false
  let write := Event.edit key (.write (List.replicate 8 1))
  let first := advance nativeLoan (advance nativeLoan p (.grant 8 bytes)) write
  let again := Event.edit key (.write (List.replicate 8 2))
  let fresh := advance nativeLoan (advance nativeLoan first (.giveBack key)) (.grant 8 bytes)
  return outcome nativeLoan first again == .unchanged && advance nativeLoan first again == first &&
    outcome nativeLoan fresh (.edit { key with generation := 2 } (.write (List.replicate 8 2))) ==
      .applied && outcome loan writer (.edit key (.write [1,2,3])) == .applied

end Loans
/-! ## LoLa neutral sample envelope -/

namespace Envelope
open LoLa

private def limits : Limits := { metadata := 12, payload := 64, alignment := 8 }
private def cfg : Setup := ⟨loan,limits,64,[8,16],by decide⟩
private def fixedCfg : Setup := ⟨fixed,limits,64,[8,16],by decide⟩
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

#guard (oneByte cfg).isSome && (oneByte fixedCfg).isNone

private def envelope := (emit cfg (some 3) [3,4]).getD []
private def corrupt := envelope.set 24 255

#guard envelope.length > 24
#guard checkEnvelopeChecked limits 64 envelope == some (partsOf bytes [3,4])
#guard (checkEnvelopeChecked limits 1 envelope).isNone
#guard (checkEnvelopeChecked limits 8 envelope).isSome
#guard (checkEnvelopeChecked limits 64 corrupt).isNone
#guard (checkEnvelopeChecked limits 64 (envelope.take 23)).isNone
#guard (checkEnvelopeChecked limits 64 (envelope.set 5 1)).isNone
#guard !setupMaps limits 64 [1]
#guard (emit cfg none [3]).isNone
#guard (emit cfg (some 3) []).isNone
#guard (emit fixedCfg (some 3) [3]).isSome && (emit fixedCfg (some 4) [3]).isNone
#guard (emit cfg (some 4) [3]).isSome
#guard hintUri "//device1/03ba/01/03/9876".toUTF8.data.toList == some publication.source
#guard (hintUri "up://device1/3BA/1/1/9876".toUTF8.data.toList).isNone

-- An optional metadata field can be empty. The source hint is still mandatory.
private def optional := { limits with metadata := 0, metadataRequired := false }
private def optionalCfg : Setup := ⟨loan,optional,64,[8,16],by decide⟩
#guard !supported loan { optional with metadataRequired := true } 64 [8,16]
#guard !fits ⟨0,0,24,0,0⟩ optional 64 24
#guard (emit optionalCfg (some 3) []).any fun sample =>
  checkEnvelopeChecked optional 64 sample == some (partsOf bytes []) &&
    (checkEnvelopeChecked limits 64 sample).isNone
#guard (emit optionalCfg (some 3) [1]).isNone


/-! ### Checked inspection refuses a wildcard source hint

Assembled at base 8: the held diagnostic round-trips the all-wildcard source hint, the checked
diagnostic refuses it and keeps the concrete one, and the null base or alignment `3` is refused. -/
#guard
  let r : Limits := { metadata := 64, payload := 64, alignment := 8 }
  let wild : Parts := { source := "//*/FFFF/FFFF/FF/FFFF".toUTF8.data.toList, sink := []
                        metadata := [1], payload := [7] }
  let good : Parts := { wild with
    source := (⟨"ecua", 1, 1, 1, 0x8000⟩ : Uri).render.toUTF8.data.toList }
  let bsW := assemble wild (header wild 8 8)
  let bsG := assemble good (header good 8 8)
  checkEnvelope r 8 bsW == some wild && checkEnvelopeChecked r 8 bsW == none &&
  checkEnvelopeChecked r 8 bsG == some good && checkEnvelopeChecked r 0 bsG == none &&
  checkEnvelopeChecked { r with alignment := 3 } 8 bsG == none

end Envelope

/-! ## iceoryx2 neutral native header vectors -/

namespace HeaderTrace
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
#guard check limits { physicalFrame with region := List.replicate 100 0 } == none
#guard check { limits with enclosingMax := some 99 }
  { physicalFrame with region := List.replicate 100 0 } == some .extent
#guard check limits { physicalFrame with base := 9 } == some .mappedAddress
#guard check limits { physicalFrame with headerBytes := physicalFrame.headerBytes.set 2 1 } ==
  some .reserved
#guard checkLayout limits 0 24 ⟨25,24,0,4⟩ == some .overlap
#guard checkLayout limits 0 24 ⟨12,24,0,3⟩ == some .alignment
#guard checkLayout { limits with addressMax := 255 } 0 24 ⟨12,24,0,256⟩ == some .width
#guard bigFrame.map (fun f => f.region) == some [1,2,3,0,5,0,0]
#guard (bigFrame.bind (fun f => (extract big f).toOption)) == some ([1,2,3],1)

-- Object displacements and alignments have independent ceilings. Base 128 is
-- legal above the object ceiling, and the last accessible end may equal 255.
private def boundedLimits : Limits :=
  { metadata := 128, payload := 128, alignment := 8
    addressMax := 255, objectMax := 127, alignmentMax := 8 }
#guard checkLayout boundedLimits 121 127 ⟨127,127,0,8⟩ == none
#guard checkLayout boundedLimits 128 127 ⟨0,0,127,8⟩ == none
#guard checkLayout boundedLimits 128 127 ⟨1,64,63,8⟩ == none
#guard ([⟨128,127,0,8⟩,⟨1,128,0,8⟩,⟨0,0,128,8⟩,⟨1,64,64,8⟩] : List Layout).all fun h =>
  checkLayout boundedLimits 64 128 h == some .width
#guard checkLayout { boundedLimits with alignmentMax := 7 } 128 127 ⟨1,64,63,8⟩ ==
  some .width
#guard checkLayout boundedLimits 200 56 ⟨1,48,8,8⟩ == some .extent

end HeaderTrace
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
private def reopened := (endOffer method claimed 0 1200 .refused .accepted).2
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
#guard checkContract { method with boundary := .association } ==
  some (.affinity ⟨method.address,method.server,[17]⟩)
#guard checkContract { method with boundary := .association, affinity := true } ==
  some (.connectionless ⟨method.address,method.server,[17]⟩)
#guard (checkContract method true).isSome && (checkContract method false true).isSome
#guard checkContract { method with boundary := .missing } == some (.boundary method.address)
#guard setupError method { pullService with classic.config.pull := false
                                            classic.config.push := false
                                            mechanism := .leg .accepted } ==
  some (.delivery method.address)
private def extra := { method with tables := [⟨.method,[],[(32767,1)]⟩] }
#guard checkContract extra == none && mapped extra .method 7 == some 7
#guard checkContract { method with tables := [⟨.method,[],[(32767,7)]⟩] } ==
  some (.table .method (32767,7) (some (7,7)))
#guard checkContract { method with tables := [⟨.method,[],[(1,32767),(1,9),(3,4)]⟩] } ==
  some (.tableFaults .method [((1,32767),none),((1,32767),some (1,9))])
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
#guard (settle method inFlight 0 1501 .accepted .accepted).2.due.length == 1
#guard (settle method inFlight 0 1501 .refused .accepted).2.due.isEmpty
#guard (endOffer method atTie 0 1500 .refused .accepted).2 == atTie
#guard (endOffer method atTie 0 1500 .indeterminate .accepted).2.counts == [.uncertain]
#guard (attemptsFor retried request.id).length == 2
#guard (SomeIp.prepare (rpc 4 { indeterminate with capacity := 1 })
  (runtime 1001) request).toOption.isNone
#guard (SomeIp.prepare (rpc 4 { wider := [bindKey] }) (runtime 1001) request).toOption.isNone
private def timedMethod := { method with boundary := .bound 10 }
private def timedDeployment : Deployment :=
  ⟨timedMethod,pullService,declaredFor timedMethod,by decide,by decide⟩
private def timedState :=
  (sendRequest timedDeployment (runtime 1000) request .accepted 1000).2.cache
#guard quarantined (restart method timedState 1490 false) bindKey 1500
#guard !quarantined (restart method timedState 1490 false) bindKey 1501
#guard !quarantined (restart timedMethod outgoing 1490 false) bindKey 1500
#guard
  let a := restart method inFlight 1010 false
  let b := (settle method a 0 1100 .accepted .accepted).2
  assignedUnsettled a bindKey && (byTenure a 0).isNone &&
    (SomeIp.prepare (rpc 4 a) (runtime 1100) renewed).toOption.isNone &&
    b.cursor == [(⟨17,method.server,none⟩,1)] && !assignedUnsettled b bindKey &&
    candidate b ⟨17,method.server,none⟩ == 2 && b.journal.isEmpty &&
    (settle method b 0 1101 .indeterminate .accepted).2 == b

-- This second history restarts before activation, while the draft still occupies a slot.
#guard Id.run do
  let c := { method with boundary := .bound 100 }
  let .ok d := deploy c (rpc 4).service (declaredFor c) | return false
  let .ok (q,p) := SomeIp.prepare d (runtime 1000) request | return false
  let a := restart c p 1010 false
  let (_,b) := settleRequest c { d.service with cache := a } q.tenure 1011
    .indeterminate .accepted
  let s := restart c b.cache 1099 false
  let .ok retry := deploy c { b with cache := s } (declaredFor c) | return false
  let (.resourceExhausted,refused) := sendRequest retry (runtime 1100) renewed .accepted 1100
    | return false
  let stale := ingest c refused (runtime 1101) (answerBytes 1)
  let .error .resourceExhausted := SomeIp.prepare retry (runtime 1199) renewed | return false
  let .ok (z,_) := SomeIp.prepare retry (runtime 1200) renewed | return false
  return a.pending == [q] && byTenure b.cache q.tenure == some ⟨q,1500,.openCall⟩ &&
    stale.classic.fifo.isEmpty && stale.cache.counts == [.unmatched] &&
    z.key == q.key && z.tenure != q.tenure
#guard (reverseClaim method {} (runtime 1100) response).2.counts == [.responseRefused]
#guard (reverseClaim method active (runtime 1100)
  { response with source := { method.address with authority := "other" } }).2.counts ==
  [.responseRefused]
#guard reconstructed.any (providerReply · response)
#guard !reconstructed.any (providerReply · { response with status := none })
#guard !reconstructed.any fun q => providerReply q { response with id := q.id }
#guard !reconstructed.any (providerReply · { response with ttl := some 1 })
#guard (reverseClaim method active (runtime 1100) response).1.toOption ==
  some (generated stock 0)
#guard (settle method reopened 0 1201 .refused .accepted).2 == reopened
#guard (endOffer method claimed 0 1501 .refused .refused).2.counts == [.expired]
--  +. Immediate RV10 expiry uses the stored tenure contract's expiry
-- (not caller's) and records the generated offer's own outcome exactly once.
private def expiryIncoming := reserve expiryMethod {} (runtime 1000) stock .accepted
private def expiryActive := activate expiryIncoming 0
private def expiryClaimed := (reverseClaim expiryMethod expiryActive (runtime 1100) response).2
private def expiryReopened := (endOffer expiryMethod expiryClaimed 0 1200 .refused .accepted).2
#guard (endOffer expiryMethod claimed 0 1501 .refused .refused).2.counts == [.expired]
#guard (endOffer expiryMethod expiryClaimed 0 1501 .refused .refused).2.counts ==
  [.generatedFailed,.expired]
#guard (endOffer expiryMethod expiryClaimed 0 1501 .refused .indeterminate).2.counts ==
  [.generatedFailed,.expired]
#guard (endOffer expiryMethod expiryClaimed 0 1501 .refused .accepted).2.counts == [.expired]
#guard (endOffer expiryMethod expiryClaimed 0 1501 .refused .refused).2.generatedOffers.length == 1
#guard (settle expiryMethod expiryActive 0 1501 .accepted .refused).2.counts ==
  [.generatedFailed,.expired]
#guard (settle expiryMethod expiryActive 0 1501 .accepted .accepted).2.counts == [.expired]
#guard (expire expiryMethod expiryReopened 0 1501 .refused).counts == [.generatedFailed,.expired]
#guard (expire expiryMethod expiryReopened 0 1501).generatedOffers == [generated stock 1]
-- A separately valid contract cannot claim a tenure prepared under another one.
private def altContract := { method with success := { encoding := some 13, limit := 1 } }
private def answerWire := (parse (answerBytes 1)).getD stock
#guard (forward altContract outgoing (runtime 1050) answerWire).counts == [.mismatched]
#guard (forward altContract outgoing (runtime 1050) answerWire).journal == outgoing.journal
#guard correlation (forward method outgoing (runtime 1050) answerWire) 0 == some request.id
-- Deployment carries promises, route inventory and admitted encodings.
private def deployError (c : Contract) (s : SomeIp.Service) (d : Declared) :
    Option SetupError :=
  match deploy c s d with
  | .error e => some e
  | .ok _ => none
#guard deployError method pullService (declaredFor method) == none
#guard deployError method pullService ⟨[⟨⟨method.address,0⟩,true,false,[]⟩],[]⟩ ==
  some (.opaque ⟨method.address,0⟩)
#guard deployError method pullService ⟨[⟨⟨method.address,0⟩,false,true,[]⟩],[]⟩ ==
  some (.promise ⟨method.address,0⟩)
#guard deployError method pullService { declaredFor method with routes := [] } ==
  some (.route method.address)
#guard deployError altContract pullService { declaredFor altContract with encodings := [] } ==
  some (.slotEncoding method.address 13)
#guard deployError altContract pullService
  ⟨[⟨⟨method.address,1⟩,false,false,[13,99]⟩],[13,99]⟩ ==
  some (.encoding ⟨method.address,1⟩ 99)
#guard deployError altContract pullService
  ⟨[⟨⟨method.address,1⟩,false,false,[13]⟩],[13]⟩ == none
#guard deployError method pullService
  ⟨[⟨⟨method.address,1⟩,false,false,[99]⟩],[99]⟩ ==
  some (.encoding ⟨method.address,1⟩ 99)
#guard deployError { method with expiry := some 6 } pullService (declaredFor method) ==
  some (.status method.address)
#guard answerSlot method { stock with kind := 129 } == none
#guard answerSlot { method with failure := some ⟨some 9,3⟩ }
  { stock with kind := 129, code := 1 } == some (some 9,some [])
#guard answerSlot method { stock with kind := 128, code := 1, body := [4] } ==
  some (none,none)
#guard decodeCode method 64 == .unknown && decodeCode method 9 == .dataLoss
#guard (sendEvent event {} (runtime 1000) publication []).toOption.map Prod.fst == some eventWire
-- A shared event domain wraps once per event, independently of other domains and RPC.
#guard Id.run do
  let stream := { event with eventSessions := true, eventDomain := 10 }
  let start := { outgoing with eventCursors := [(10,65535)] }
  let .ok (first,s) := sendEvent stream start (runtime 1000) publication [] | return false
  let .ok (other,t) := sendEvent { stream with eventDomain := 11 } s (runtime 1000)
    publication [] | return false
  let .ok (last,u) := sendEvent stream t (runtime 1000) publication [] | return false
  return [first.session,other.session,last.session] == [1,1,2] &&
    u.cursor == outgoing.cursor && u.journal == outgoing.journal
#guard (ingest event pushService (runtime 1000) eventWire.bytes).classic.owed.length == 1
#guard (ingest event pullService (runtime 1000) eventWire.bytes).classic.fifo.length == 1
#guard (ingest event { pullService with bound := 0 } (runtime 1000) eventWire.bytes).cache.counts
  == [.eventNotDelivered]
#guard (ingest event pushService (runtime 1000) (eventWire.bytes.set 15 1)).cache.counts ==
  [.eventRefused]
#guard (eventMessage event (runtime 1000) 0 eventWire none).any fun m =>
  m.source == publication.source && m.kind == .publish && m.sink == none &&
    m.ttl == some event.ttl
#guard (eventMessage event (runtime 1000) 0 { eventWire with resource := 1 } none).isNone
#guard (receiveEvent event pullService (runtime 1000) eventWire none).cache.next == 1 &&
  (receiveEvent event pullService (runtime 1000) eventWire none).classic.fifo.length == 1
#guard (receiveEvent event pullService (runtime 1000) { eventWire with resource := 1 }
  none).cache.counts == [.eventRefused]

-- The translator keeps an owed callback through removal. Resume the same outside call
-- after dispatch, self-removal, re-registration and the end of the original callback.
#guard Id.run do
  let queuedPush := ingest event pushService (runtime 1000) eventWire.bytes
  let (.waiting p,waiting) := startUnregisterPush queuedPush registration none | return false
  let (some _,started) := dispatchPush waiting 1000 | return false
  let (.done .ok,removed) := startUnregisterPush started registration (some 0) | return false
  let (.ok,again) := register removed.classic registration | return false
  let replacement := { removed with classic := again }
  let done := returnedPush replacement 0
  return waiting.classic.owed.length == 1 && generation done.classic registration == some 1 &&
    (resumeUnregisterPush replacement p).1 == .waiting p &&
    resumeUnregisterPush done p == (.done .notFound,done)

private def connection (n time : Nat) : Runtime :=
  { runtime time with ctx := { (runtime time).ctx with association := some n } }
-- Row 7 checks the stored client association and endpoint independently.
-- An unrelated closure leaves a reachable client eligible for transfer.
private def assocActive := activate (reserve method {} (connection 7 1000) stock .accepted) 0
private def assocResponse := reply (((byTenure assocActive 0).map (·.draft.request)).getD request)
  ⟨0x44C7000,0x8000000000000012⟩ .ok
private def closedClient : Runtime := { connection 7 1100 with closedClients := [7] }
#guard match (reverseClaim method assocActive closedClient assocResponse).1 with
  | .error .unavailable => true
  | _ => false
#guard (reverseClaim method assocActive closedClient assocResponse).2.counts == [.responseRefused]
#guard (reverseClaim method assocActive closedClient assocResponse).2.journal == assocActive.journal
#guard (reverseClaim method assocActive (connection 7 1100) assocResponse).1.toOption.isSome
#guard (reverseClaim method assocActive { connection 7 1100 with closedClients := [8] }
  assocResponse).1.toOption.isSome
#guard
  let z := reverseClaim method assocActive (connection 7 1100) assocResponse
    [(runtime 1000).ctx.remote]
  (match z.1 with | .error .unavailable => true | _ => false) &&
    z.2.journal == assocActive.journal && z.2.counts == [.responseRefused]
private def affinity :=
  { method with affinity := true, connections := true, boundary := .association }
private def secured : Deployment := ⟨affinity,pullService,declaredFor affinity,by decide,by decide⟩
-- Express affinity cannot be paired with a conflicting explicit selection.
#guard checkContract { affinity with boundary := .bound 100 } ==
  some (.boundaryConflict method.address)
#guard checkContract { affinity with boundary := .missing } == none
private def connectionState :=
  (sendRequest secured (connection 5 1000) request .accepted 1000).2.cache
-- A request on association 5 refused before exposure leaves no assignment, yet the
-- registry still records 5; restart fences it and a new request on 5 is Unavailable.
private def refusedOn5 := (sendRequest secured (connection 5 1000) request .refused 1000).2.cache
#guard refusedOn5.assignments.isEmpty && refusedOn5.associations.contains 5
private def restarted5 := restart affinity refusedOn5 1001 true
#guard restarted5.lost.contains 5
private def afterRestart : Deployment :=
  ⟨affinity,{ pullService with cache := restarted5 },declaredFor affinity,by decide,by decide⟩
#guard (sendRequest afterRestart (connection 5 1002) request .accepted 1002).1 == .unavailable
#guard (restart affinity (connect {} 7) 1000 true).lost.contains 7
private def timeoutService := { pullService with cache := outgoing }
private def timedOut := tick method timeoutService 0 1501
private def eventOnly := { event with kind := .notification, recipients := [SomeIp.request.source] }
private def notification := { publication with kind := .notification, sink := some request.source }
private def badRequest := { request with priority := .cs2 }
private def deferred := answer inFlight 1100 (answerBytes 1)
private def freshAttempt := (settle method deferred 0 1102 .refused .accepted).2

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
private def testKey : SdKey := ⟨⟨method.server,3,1,1,1⟩,1⟩
private def testStack : SdStack := ⟨fun _ => true, fun _ => some [.nack testKey]⟩
private def observeSd (bs : Bytes) (stack : SdStack) :=
  (ingest method pullService (runtime 1000) bs (sd := some stack)).cache.counts
#guard observeSd [255,255,129] testStack == [.framing]
#guard observeSd [255,255,129,0] testStack == []
#guard observeSd candidate { testStack with header := fun _ => false } == []
#guard observeSd candidate { testStack with body := fun _ => none } == []
#guard observeSd candidate testStack == [.declined]
#guard observeSd candidate { testStack with body := fun _ => some [.ack testKey] } == []
#guard observeSd candidate
  { testStack with body := fun _ => some [.nack testKey,.other,.nack testKey] } ==
  [.declined,.declined]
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
-- Two eligible sinks give the same SOME/IP wire but distinct singleton contexts.
private def otherSink : Uri := { request.source with instanceId := 2 }
private def twoSinks :=
  { eventOnly with recipients := [request.source, otherSink], subsetSending := true }
private def ctxOf (m : Message) : Option DeliveryContext :=
  (sendEventCtx twoSinks {} (runtime 1000) m [request.source, otherSink]).toOption.map (·.2.1)
#guard ctxOf notification == some (.single request.source)
#guard ctxOf { notification with sink := some otherSink } == some (.single otherSink)
#guard (sendEventCtx twoSinks {} (runtime 1000) notification []).toOption.isNone
-- Delayed subscription state does not establish absence: the Notification proceeds singly.
#guard ((sendEventCtx twoSinks {} (runtime 1000) notification [] true).toOption.map (·.2.1)) ==
  some (.single request.source)
#guard ((sendEventCtx event {} (runtime 1000) publication []).toOption.map (·.2.1)) ==
  some .fanout
private def dataLossResponse : Message :=
  { response with status := some (statusOfCode UCode.dataLoss),
                  encoding := some 9, payload := some [5] }
#guard (reverseWire method stock dataLossResponse).map SomeIp.Wire.body == some []
#guard (mqtt "client" false response).toOption.bind
  (fun p => p.properties.lookup "8") == some "0"

end WireTrace

/-! ## Native extent checks and the binding-owned suffix -/

private def nativeEmpty := { route with wire := .native 7 0 8 }
private def shortSlot : ZeroCopy.Slot :=
  { requested := 3, extent := 5, sample := { message := bytes } }

#guard
  let r := { nativeRoute with wire := .native 7 4 4, maxBytes := 4, alignment := 4 }
  let c := { cap with layouts := [7], alignment := 8 }
  (setup r c).isNone && (setup { r with alignment := 8 } c).map Diagnosis.setting ==
    some (.layout 7)
#guard !native.route.accepts bytes && !nativeEmpty.accepts publication
#guard nativeEmpty.accepts { bytes with payload := some [] }
#guard (ZeroCopy.shorten loanRoute shortSlot 3).map ZeroCopy.Slot.surrendered == some [0,0]
#guard (ZeroCopy.shorten fixed.route shortSlot 3).isNone
#guard !ZeroCopy.exactSize loanRoute { shortSlot with surrendered := [9] }
#guard (ZeroCopy.giveBack fixed Loans.writer Loans.key).isNone

/-! ## Neutral Transport Regression Proofs -/

namespace TransportChecks

open UPProtocol.Transport
open UPProtocol.Transport.Classic
open UPProtocol.Transport.SomeIp

/--  (positive): MQTT 5 preserves explicit empty `token:= some ""` and restores it. -/
theorem pos_empty_token_preserved :
    let m := { SomeIp.request with token := some "" }
    ((mqtt "local" false m).toOption.bind (·.properties.lookup "10")) = some "" ∧
    restoreOptionalString [("10", "")] "10" = some (some "") := by decide +kernel

/-- MQTT 5 distinguishes absent `token := none` from empty `some ""`
and non-empty `some "t"`, and rejects duplicate property entries. -/
theorem neg_empty_vs_absent_distinct :
    (mqtt "local" false SomeIp.request).toOption ≠
      (mqtt "local" false { SomeIp.request with token := some "" }).toOption ∧
    restoreOptionalString [] "10" = some none ∧
    ((mqtt "local" false { SomeIp.request with token := some "t" }).toOption.bind
      (·.properties.lookup "10")) = some "t" ∧
    restoreOptionalString [("10", "t")] "10" = some (some "t") ∧
    restoreOptionalString [("10", "a"), ("10", "b")] "10" = none := by decide +kernel

/--  (positive): MQTT 5 distinguishes absent `trace:= none` from empty `some ""`
and non-empty W3C traceparent. -/
theorem three_way_trace :
    restoreOptionalString [] "11" = some none ∧
    restoreOptionalString [("11", "")] "11" = some (some "") ∧
    restoreOptionalString [("11", "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01")]
      "11" = some (some "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01") ∧
    ((mqtt "local" false publication).toOption.bind (·.properties.lookup "11")) = none := by
  decide +kernel

#guard ((mqtt "local" false { publication with trace := some "" }).toOption.bind
  (·.properties.lookup "11")) == some ""
#guard ((mqtt "local" false
  { publication with trace := some "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" })
  |>.toOption.bind (·.properties.lookup "11")) ==
  some "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"

/--  (negative): Remote D2D MQTT publication without sink fails with `OutOfRange`,
never `InvalidArgument` by default. -/
theorem neg_remote_sinkless_out_of_range :
    (match mqtt "local" true publication with | .error .outOfRange => true | _ => false) = true ∧
    gate { config with mapping := .mqttRemote } publication = some .domain := by
  decide +kernel

/--  (negative): Remote D2D MQTT request with empty-authority sink fails with
`OutOfRange` without substituting local authority. -/
theorem neg_remote_local_sink_out_of_range :
    let m := { SomeIp.request with sink := some ⟨"", 3, 1, 1, 7⟩ }
    m.valid = true ∧
    (match mqtt "local" true m with | .error .outOfRange => true | _ => false) = true := by
  decide +kernel

/--  (positive): Remote D2D MQTT message with named non-empty sink succeeds. -/
theorem pos_remote_named_sink_ok :
    (mqtt "local" true localTopic).toOption.map Packet.target = some "device1/local" := by
  decide +kernel

/--  (positive): Negative raw `Int32` `commstatus` is preserved across MQTT and
CloudEvents without clobbering to `UCode.unknown`. -/
theorem pos_negative_raw_status_preserved :
    let resp : Message :=
      { reply SomeIp.request ⟨0x44C7000, 0x8000000000000012⟩ .ok with status := some (-5 : Int32) }
    ((mqtt "local" false resp).toOption.bind (·.properties.lookup "8")) = some "-5" ∧
    ((cloud resp).toOption.bind (·.integers.lookup "commstatus")) = some (-5) := by
  decide +kernel

/--  (positive): Non-canonical positive `Int32` `commstatus` (e.g. `42`) is
preserved verbatim on wire bindings. -/
theorem pos_unknown_raw_status_preserved :
    let resp : Message :=
      { reply SomeIp.request ⟨0x44C7000, 0x8000000000000012⟩ .ok with status := some (42 : Int32) }
    ((mqtt "local" false resp).toOption.bind (·.properties.lookup "8")) = some "42" ∧
    ((cloud resp).toOption.bind (·.integers.lookup "commstatus")) = some 42 := by
  decide +kernel

/--  (negative): Non-canonical raw status is valid for transport forwarding yet
has `effectiveStatus = none`, `canonicalStatus = false`, and fails `providerReply`. -/
theorem neg_raw_status_noncanonical :
    let resp : Message :=
      { reply SomeIp.request ⟨0x44C7000, 0x8000000000000012⟩ .ok with status := some (42 : Int32) }
    resp.valid = true ∧ resp.effectiveStatus = none ∧
    resp.canonicalStatus = false ∧ providerReply SomeIp.request resp = false := by
  decide +kernel

/--  (positive): Translator push unregistration preserves committed `owed`
invocations until dispatched or expired, refusing early completion. -/
theorem pos_push_unregister_preserves_owed :
    let pushS : SomeIp.Service := { classic := service, mechanism := .push, bound := 1 }
    let evW : SomeIp.Wire :=
      { service := 0x3BA, resource := 0x9876, client := 0, session := 0, major := 3, kind := 2 }
    let s1 := ingest { method with kind := .publish, address := publication.source } pushS
      (runtime 1000) evW.bytes
    let (res, s2) := unregisterPush s1 registration none
    res = none ∧ s2.classic.owed.length = 1 := by decide +kernel

/--  (negative): Translator push unregistration waits for another running
invocation (`caller = none`) while allowing reentrant self-unregistration (`caller = some 0`). -/
theorem neg_push_unregister_waits_for_running :
    let pushS : SomeIp.Service := { classic := service, mechanism := .push, bound := 1 }
    let evW : SomeIp.Wire :=
      { service := 0x3BA, resource := 0x9876, client := 0, session := 0, major := 3, kind := 2 }
    let s1 := ingest { method with kind := .publish, address := publication.source } pushS
      (runtime 1000) evW.bytes
    let (_, s2) := dispatchPush s1 1000
    let (waitRes, _) := unregisterPush s2 registration none
    let (selfRes, s3) := unregisterPush s2 registration (some 0)
    let (doneRes, _) := unregisterPush (returnedPush s2 0) registration none
    waitRes = none ∧ selfRes = some .ok ∧ s3.classic.listeners.isEmpty ∧
      doneRes = some .ok := by decide +kernel

/--  (negative): Reverse response claim under an alternate contract is refused
with `.responseRefused`, never reusing a tenure created under a different contract. -/
theorem neg_reverse_alternate_contract_refused :
    let stock : SomeIp.Wire :=
      { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
    let act := activate (reserve method {} (runtime 1000) stock .accepted) 0
    let req := ((byTenure act 0).map (·.draft.request)).getD request
    let resp := reply req ⟨0x44C7000, 0x8000000000000012⟩ .ok
    let alt := { method with success := { encoding := some 13, limit := 1 } }
    let (out, c') := reverseClaim alt act (runtime 1100) resp
    out.toOption = none ∧ c'.counts = [.responseRefused] := by decide +kernel

/--  (positive): Incoming timeout uses the stored tenure's contract `expiry`, not
the caller-supplied contract argument. -/
theorem pos_timeout_uses_stored_contract :
    let stock : SomeIp.Wire :=
      { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
    let expM := { method with expiry := some 1 }
    let act := activate (reserve expM {} (runtime 1000) stock .accepted) 0
    let settled := (settle method act 0 1501 .accepted .refused).2
    settled.counts = [.generatedFailed, .expired] ∧
      settled.generatedOffers = [generated stock 1] := by decide +kernel

/--  (negative): On a lost affinity association, an answer wire under an alternate
contract is counted as `.unmatched` (matchability before contract mismatch). -/
theorem neg_unmatchable_lost_assoc_counts_unmatched :
    let stock : SomeIp.Wire :=
      { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
    let aff := { method with affinity := true, connections := true, boundary := .association }
    let altAff := { aff with success := { encoding := some 13, limit := 1 } }
    let conn (n t : Nat) : Runtime :=
      { runtime t with ctx := { (runtime t).ctx with association := some n } }
    let pullS : SomeIp.Service := { classic := service, mechanism := .pull, bound := 1 }
    let dep : Deployment := ⟨aff, pullS, declaredFor aff, by decide, by decide⟩
    let st := (sendRequest dep (conn 5 1000) request .accepted 1000).2.cache
    (forward altAff (lose st 5) (conn 6 1499) (generated stock 0)).counts = [.unmatched] ∧
    (forward altAff (lose st 5) (conn 5 1499) (generated stock 0)).counts = [.unmatched] := by
  decide +kernel

/--  (positive): When a wire IS matchable, an alternate contract still counts
`.mismatched`. -/
theorem pos_matchable_alt_contract_counts_mismatched :
    let stock : SomeIp.Wire :=
      { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
    let out := issue {} request 1000 .accepted
    let alt := { method with success := { encoding := some 13, limit := 1 } }
    let w := (parse (answerBytes 1)).getD stock
    (forward alt out (runtime 1050) w).counts = [.mismatched] := by decide +kernel

/-- With a free slot, an unsettled assignment alone lets the peer check decide. -/
theorem neg_assigned_only_peer_returns_unavailable :
    let k : SomeIp.Key := .outgoing ⟨17, method.server, none⟩ 1
    let stock : SomeIp.Wire :=
      { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
    let dr : Draft := ⟨k, 0, request, stock, none, method⟩
    let c : Cache := { capacity := 4, assignments := [dr] }
    (match method.clients.head?, image method with
     | some cli, some img =>
       match assign method c { runtime 1000 with offered := false } request cli img with
       | .error .unavailable => true | _ => false
     | _, _ => false) = true := by decide +kernel

-- The same precedence holds for a real draft before activation.
#guard Id.run do
  let .ok (q,p) := SomeIp.prepare (rpc 4) (runtime 1000) request | return false
  let absent := { runtime 1100 with offered := false }
  let .error .unavailable := SomeIp.prepare (rpc 4 p) absent renewed | return false
  let .error .resourceExhausted := SomeIp.prepare (rpc 4 p) (runtime 1100) renewed
    | return false
  let .error .resourceExhausted := SomeIp.prepare (rpc 4 { p with capacity := 1 }) absent renewed
    | return false
  return p.pending == [q] && p.assignments == [q] && !full p && !row6Blocked method p q.key 1100

/--  (negative): A row-6 `wider` hold still takes precedence over peer
unavailability and returns `.resourceExhausted`. -/
theorem neg_blocked_returns_resource_exhausted :
    let k : SomeIp.Key := .outgoing ⟨17, method.server, none⟩ 1
    let c : Cache := { capacity := 4, wider := [k] }
    (match method.clients.head?, image method with
     | some cli, some img =>
       match assign method c { runtime 1000 with offered := false } request cli img with
       | .error .resourceExhausted => true | _ => false
     | _, _ => false) = true := by decide +kernel

/--  (neutral): `Owned.revoke` revokes read authority while deferring cleanup
until `Owned.completeDeferred`. -/
theorem neutral_revoke_separates_cleanup :
    (Owned.revoke own afterClose 2).any fun (t, a) =>
      Owned.read a 2 == none && a.port.pending == [t] &&
        (Owned.completeDeferred own a t).any fun b => b.port.pending.isEmpty := by
  decide +kernel

/--  (negative & positive): Owned native route uses `size` (not `maxBytes`) as
producible extent, refusing `requiredExtent` index `≥ size` while admitting `< size`. -/
theorem owned_native_producible_extent :
    let nr := { nativeRoute with maxBytes := 64, wire := .native 7 8 8 }
    let c := { cap with layouts := [7] }
    let bad := { nr with paths := [⟨.send, [], none⟩, ⟨.inspect, [], some [8]⟩] }
    let okR := { nr with paths := [⟨.send, [], none⟩, ⟨.inspect, [], some [7]⟩] }
    nr.producibleExtent = 8 ∧
    (setup bad c).map Diagnosis.setting = some (.requiredExtent .inspect) ∧
    setup okR c = none := by decide +kernel

/--  (neutral): Zero-size native route requires `zeroLength = true` at setup. -/
theorem zero_size_native_setup :
    let z := { route with wire := .native 7 0 8, zeroLength := false }
    let c := { cap with layouts := [7] }
    (setup z c).map Diagnosis.setting = some (.layout 7) ∧
    setup { z with zeroLength := true } c = none := by decide +kernel

/--  (neutral): Neutral `Iceoryx2.Limits` accepts long metadata-to-payload gaps
while optional `enclosingMax` and `metadataRequired` enforce profile caps. -/
theorem neutral_vs_capped_limits :
    let lim : Iceoryx2.Limits := { metadata := 32, payload := 64, alignment := 4 }
    let f : Iceoryx2.Frame :=
      { headerBase := 8, headerBytes := Iceoryx2.header .littleEndian ⟨21, 24, 1, 8⟩
        base := 8, region := List.replicate 100 0 }
    let zeroMeta : Iceoryx2.Frame :=
      { headerBase := 8, headerBytes := Iceoryx2.header .littleEndian ⟨0, 0, 1, 4⟩
        base := 8, region := [0] }
    Iceoryx2.check lim f = none ∧
    Iceoryx2.check { lim with enclosingMax := some 99 } f = some .extent ∧
    Iceoryx2.check { lim with metadataRequired := true } zeroMeta = some .extent := by
  decide +kernel

-- Row 7 tests the stored remote endpoint on connected and connectionless entries.
-- A known closed stored association also suffices. An unrelated endpoint does not.
-- Refusal counts once and preserves the selected reverse entry.
private def udpStock : SomeIp.Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0
private def udpReq : Message :=
  ((byTenure udpActive 0).map (·.draft.request)).getD request
private def udpResp : Message := reply udpReq ⟨0x44C7000, 0x8000000000000012⟩ .ok
private def udpClientEp : Endpoint := ⟨"client", 30501⟩
private def udpOtherEp : Endpoint := ⟨"client", 30599⟩
private def udpRefused := reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]
#guard ((byTenure udpActive 0).bind (·.draft.connection)) == none
#guard (match udpRefused.1 with | .error e => e == .unavailable | .ok _ => false) &&
  udpRefused.2.journal == udpActive.journal && udpRefused.2.counts == [.responseRefused]
#guard ((byTenure udpRefused.2 0).map (·.draft.request)) == some udpReq
#guard (reverseClaim method udpActive (runtime 1100) udpResp [udpOtherEp]).1.toOption.isSome
#guard (reverseClaim method udpActive (runtime 1100) udpResp []).1.toOption.isSome

end TransportChecks

section LateAckChecks
-- Example C1/C2 policy with a unique expired attempt on the complete SD target.
private def sdTarget : SomeIp.SdTarget := ⟨SomeIp.method.server,3,1,1,1⟩
private def sdEcho : SomeIp.SdKey := ⟨sdTarget,1⟩
private def sdOld : SomeIp.SdAttempt := ⟨1,10,sdEcho,true⟩
#guard SomeIp.sdLateAckDecision sdEcho ⟨[sdOld],[(2,sdTarget)]⟩ == some ⟨sdOld,0⟩
#guard SomeIp.sdLateAckDecision sdEcho ⟨[sdOld],[]⟩ == some ⟨sdOld,1⟩
#guard SomeIp.sdLateAckDecision sdEcho ⟨[sdOld],[(2,{ sdTarget with instanceId := 2 })]⟩ ==
  some ⟨sdOld,1⟩
#guard SomeIp.sdLateAckDecision sdEcho ⟨[sdOld,{ sdOld with attemptId := 11 }],[]⟩ == none
#guard SomeIp.sdLateAckDecision
  { sdEcho with target := { sdTarget with peer := ⟨"other",30501⟩ } } ⟨[sdOld],[]⟩ == none
end LateAckChecks

end UPProtocol.Transport.Examples

/-! ## Traceparent and raw-priority regressions relocated from `Spec/Transport/Message.lean`

Check traceparent syntax, invalid priorities and an invalid kind with a valid priority.
The final control decodes a valid request and priority together. -/

namespace UPProtocol.Transport

#guard traceValid "" = true
#guard traceValid "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true
#guard traceValid "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" = false
#guard traceValid "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\x00b" = false
#guard traceValid "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb" = false
#guard traceValid "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a b" = false
#guard traceValid "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" = true
#guard traceValidWith (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = false
#guard decodeRawKindPriority? 1 8 = none
#guard decodeRawKindPriority? 1 (-1) = none
#guard UPProtocol.Basics.priorityInDomain 2 && decodeRawKindPriority? 5 2 == none
#guard decodeRawKindPriority? 2 5 = some (.request, .cs4)

/-! ## Shared cross-layer authority regression table -/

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
  host s == ok && (Uri.mk s 1 1 1 1).valid == ok &&
    host s == (UPProtocol.Basics.UUri.mk s 1 1 1 1).wellFormed

#guard (makeId 0 (2^62)).isNone
#guard !Classic.allPathWildcard ⟨"a", 65535, 65535, 1, 65535⟩

end UPProtocol.Transport
