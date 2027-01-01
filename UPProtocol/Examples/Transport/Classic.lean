-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Transport.Classic

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Transport.Classic`

Relocated from `UPProtocol.Thm.Transport.Classic` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Transport

namespace Classic

#guard (Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x8001⟩ (some (authorityOnly "b"))).valid

#guard (Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x8001⟩ (some (authorityOnly "*"))).valid

#guard !(Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x0001⟩ (some (authorityOnly "b"))).valid

#guard !(Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x8001⟩ (some ⟨"b", 0x10AB, 1, 1, 0xFFFF⟩)).valid

#guard !(Pattern.mk ⟨"a", 0x10AB, 1, 1, 0x8001⟩ (some (authorityOnly ""))).valid

/-- `dsn~utransport-unregisterlistener-error-notfound~2` scopes NotFound to valid filter pairs:
an invalid pair that was never registered yields InvalidArgument, never NotFound. -/
theorem invalid_unknown_overlap :
    let k : Registration := ⟨⟨resourceAt publication.source,none⟩,1⟩
    let s : Service := { config := { mapping := .zenoh } }
    k.pattern.valid = false ∧ k ∉ s.listeners ∧
      (unregister s k none).1 = some .invalidArgument ∧
      (unregister s k none).1 ≠ some .notFound := by decide

/-- Two running callbacks of one registration that each unregister it never wait for each
other (`dsn~utransport-unregisterlistener-no-self-wait~2`): the first call waits for the second
callback, records itself, and the second callback's call then completes with Ok. See
`mutual_self_unregister_resume_preserves_replacement` for resuming the first waiting call with and
without intervening re-registration. -/
theorem mutual_self_unregister_completes :
    let a : Invocation := ⟨registration, 0, publication, 0⟩
    let b : Invocation := ⟨registration, 0, publication, 1⟩
    let s : Service := { (register { config := { mapping := .zenoh } } registration).2 with
                         running := [a, b] }
    let first := unregister s registration (some 0)
    let second := unregister first.2 registration (some 1)
    first.1 = none ∧ 0 ∈ first.2.unregistering ∧ second.1 = some .ok ∧
      registration ∉ second.2.listeners := by
  decide

/-- Resuming a waiting self-unregistration after a peer removed generation 0 resolves as `NotFound`
both without re-registration and after re-registering the tuple as generation 1, preserving the
replacement generation untouched (`dsn~utransport-unregisterlistener-error-notfound~2`,
`dsn~utransport-unregisterlistener-no-self-wait~2`). -/
theorem mutual_self_unregister_resume_preserves_replacement :
    let cfg : Config := { mapping := .mqttLocal, hostName := some "device1" }
    let ready := (register { config := cfg } registration).2
    let one := (dispatch (arrive ready (some publication) 1000) 1000).2
    let two := (dispatch (arrive one (some publication) 1000) 1000).2
    let first := startUnregister two registration (some 0)
    let p : PendingUnregister := ⟨registration, 0, some 0⟩
    let second := startUnregister first.2 registration (some 1)
    let withoutReReg := resumeUnregister second.2 p
    let reReg := (register second.2 registration).2
    let withReReg := resumeUnregister reReg p
    first.1 = .waiting p ∧ second.1 = .done .ok ∧
      withoutReReg.1 = .done .notFound ∧
      generation reReg registration = some 1 ∧
      withReReg = (.done .notFound, reReg) ∧
      generation withReReg.2 registration = some 1 := by
  decide +kernel

/-- An outside waiter on generation 0 continues waiting while callback 0 runs even after callback 0
self-unregisters and the tuple is re-registered as generation 1; once callback 0 returns, resuming
the outside waiter resolves as `NotFound` (both with and without re-registration) and preserves
generation 1 (`dsn~utransport-unregisterlistener-completes-after-inflight~2`,
`dsn~utransport-unregisterlistener-error-notfound~2`). -/
theorem outside_pending_resume_preserves_replacement :
    let cfg : Config := { mapping := .mqttLocal, hostName := some "device1" }
    let ready := (register { config := cfg } registration).2
    let one := (dispatch (arrive ready (some publication) 1000) 1000).2
    let outStart := startUnregister one registration none
    let p : PendingUnregister := ⟨registration, 0, none⟩
    let selfDone := startUnregister outStart.2 registration (some 0)
    let reReg := (register selfDone.2 registration).2
    let stillWait := resumeUnregister reReg p
    let afterRetReReg := resumeUnregister (returned reReg 0) p
    let afterRetNoReReg := resumeUnregister (returned selfDone.2 0) p
    let normalDone := resumeUnregister (returned outStart.2 0) p
    outStart.1 = .waiting p ∧ selfDone.1 = .done .ok ∧
      stillWait.1 = .waiting p ∧
      afterRetReReg = (.done .notFound, returned reReg 0) ∧
      generation afterRetReReg.2 registration = some 1 ∧
      afterRetNoReReg = (.done .notFound, returned selfDone.2 0) ∧
      normalDone.1 = .done .ok ∧ registration ∉ normalDone.2.listeners := by
  decide +kernel

/-- Outside drain regression (T01): callback 0 unregisters while 1 runs (marked and waiting);
1 returns; an outside caller still waits while marked 0 is running; 0 returns (clearing the mark);
then the outside caller completes with `Ok`. An earlier-generation running call does not block. -/
theorem outside_drains_marked_and_old_gen_free :
    let a : Invocation := ⟨registration, 0, publication, 0⟩
    let b : Invocation := ⟨registration, 0, publication, 1⟩
    let s0 : Service := { (register { config := { mapping := .zenoh } } registration).2 with
                          running := [a, b] }
    let u0 := unregister s0 registration (some 0)
    let afterB := returned u0.2 1
    let outStillWait := unregister afterB registration none
    let afterA := returned outStillWait.2 0
    let outDone := unregister afterA registration none
    let reReg := (register outDone.2 registration).2
    let oldRunning : Service := { reReg with running := [a] }
    u0.1 = none ∧ 0 ∈ u0.2.unregistering ∧
      outStillWait.1 = none ∧ 0 ∉ afterA.unregistering ∧
      outDone.1 = some .ok ∧ registration ∉ outDone.2.listeners ∧
      (unregister oldRunning registration none).1 = some .ok := by
  decide

/-- Present empty `trace` metadata is preserved distinctly from absent `trace` on
a valid Publish packet. -/
theorem empty_string_preserved :
    publication.valid = true ∧ { publication with trace := some "" }.valid = true ∧
    publication ≠ { publication with trace := some "" } ∧
    (mqtt "local" false publication).toOption.isSome ∧
    (mqtt "local" false { publication with trace := some "" }).toOption.isSome ∧
    (mqtt "local" false publication).toOption ≠
      (mqtt "local" false { publication with trace := some "" }).toOption := by decide +kernel

/-- Signed raw `commstatus` values outside `0..16` (including `17` and `-1`) are
representable on valid `RpcResponse` messages and preserved verbatim through CloudEvents
and MQTT 5 projections, while `providerReply` rejects non-canonical codes. -/
theorem raw_status_representable :
    let req : Message :=
      { id := ⟨0x03E87000, 0x8000000000000011⟩
        source := ⟨"client", 1, 1, 1, 0⟩
        sink := some ⟨"service", 3, 1, 1, 7⟩
        kind := .request, priority := .cs4, ttl := some 500 }
    let r17 : Message :=
      { id := ⟨0x044C7000, 0x8000000000000012⟩
        source := ⟨"service", 3, 1, 1, 7⟩
        sink := some ⟨"client", 1, 1, 1, 0⟩
        kind := .response, priority := .cs4, ttl := some 500
        requestId := some req.id, status := some (17 : Int32) }
    let rNeg : Message := { r17 with status := some (-1 : Int32) }
    r17.valid = true ∧ rNeg.valid = true ∧
    r17.status = some (17 : Int32) ∧ rNeg.status = some (-1 : Int32) ∧
    r17.effectiveStatus = none ∧ rNeg.effectiveStatus = none ∧
    providerReply req r17 = false ∧ providerReply req rNeg = false ∧
    (cloud r17).toOption.bind (·.integers.lookup "commstatus") = some 17 ∧
    (cloud rNeg).toOption.bind (·.integers.lookup "commstatus") = some (-1) ∧
    (mqtt "local" false r17).toOption.bind (·.properties.lookup "8") = some "17" ∧
    (mqtt "local" false rNeg).toOption.bind (·.properties.lookup "8") = some "-1" := by
  decide +kernel

/-- An absent priority maps to the effective CS1 class, DATA_LOW. -/
theorem zenoh_default_class :
    zenohPriority .unspecified = zenohPriority .cs1 ∧ zenohPriority .cs1 = "DATA_LOW" := by
  decide

/-- Setup refuses a segmented mapping without an emission host, but optional omitted-sink matching
stays optional. -/
theorem missing_host_refused :
    configure { mapping := .mqttLocal } = none ∧ configure { mapping := .zenoh } = none ∧
      configure { mapping := .iceoryx } = none ∧
      (configure { mapping := .mqttLocal, hostName := some "device1" }).isSome ∧
      configure { mapping := .cloudEvents } = some { mapping := .cloudEvents } := by
  decide

/-- Exact MQTT 5 Topic Filter projection checks across in-vehicle Publish, directed, all-wildcard
`(FFFF, FFFF)`, empty local-host substitution, off-vehicle D2D `+/{local.authority}`, and retained
local `Pattern.accepts` filtering (`dsn~up-transport-mqtt5-e2e-topic-filter-publish~2`,
`dsn~up-transport-mqtt5-e2e-topic-filter-directed~2`,
`dsn~up-transport-mqtt5-d2d-topic-filter~1`,
`dsn~up-transport-mqtt5-segment-authority-wildcard~1`,
`dsn~up-transport-mqtt5-segment-resource-wildcard~1`). See `#guard` checks below for `[v1.a+b]`
IPvFuture rejection. -/
theorem mqtt_filter_projection_checks :
    let both : Pattern := ⟨authorityOnly "*", some (authorityOnly "*")⟩
    let methodPat : Pattern := ⟨⟨"*", 65535, 65535, 255, 0⟩, some ⟨"device1", 0xAB, 1, 1, 0x12CD⟩⟩
    let localPubPat : Pattern := ⟨⟨"", 0x3BA, 1, 3, 0x9876⟩, none⟩
    let dirReq : Message :=
      { id := ⟨0x03E87000, 0x8000000000000021⟩, source := ⟨"vehicle1", 0x3BA, 1, 3, 0⟩
        sink := some ⟨"backend", 0xAB, 1, 1, 2⟩, kind := .request, priority := .cs4
        ttl := some 500 }
    let authPub : Message := { publication with sink := some (authorityOnly "remote") }
    let remoteSvc :=
      (register { config := { mapping := .mqttRemote, hostName := some "vehicle1" } }
        registration).2
    mqttLocalFilters "device1" both = some ["+/+/+/+/+", "+/+/+/+/+/+/+/+/+/+"] ∧
      mqttLocalFilters "device1" methodPat = some ["+/+/+/+/0/device1/AB/1/1/12CD"] ∧
      mqttLocalFilters "device1" localPubPat = some ["device1/3BA/1/3/9876"] ∧
      mqttRemoteFilter "vehicle1" = some "+/vehicle1" ∧
      mqttServiceFilters remoteSvc = some ["+/vehicle1"] ∧
      both.accepts none authPub = true ∧
      both.accepts none dirReq = true ∧
      both.accepts none publication = false := by
  decide +kernel

private def mqttBase : Service :=
  { config := { mapping := .mqttLocal, hostName := some "device1" } }

private def mqttActive := (register mqttBase registration).2

private def mqttLive : Session := { cleanStart := false, sessionExpiry := 60, connected := true }

private def filterA := "device1/3BA/1/3/9876"

private def fire (s : Service) := (dispatch (arrive s (some publication) 1000) 1000).2

-- The caller that returned can win or lose. A third unmarked peer still blocks both.
private def returnedCallerOrigin : Bool := Id.run do
  let three := fire (fire (fire mqttActive))
  let (.waiting a, s) := startUnregister three registration (some 0) | return false
  let (.waiting b, t) := startUnregister s registration (some 1) | return false
  let u := returned t 0
  let v := returned u 2
  let winA := resumeUnregister v a
  let winB := resumeUnregister v b
  let newer := fire (register winB.2 registration).2
  return three.running.map (·.number) == [2,1,0] && a.caller == some 0 &&
    (resumeUnregister u a).1 == .waiting a && (resumeUnregister u b).1 == .waiting b &&
    v.running.map (·.number) == [1] && v.unregistering == [1] &&
    winA.1 == .done .ok && resumeUnregister winA.2 b == (.done .notFound, winA.2) &&
    winB.1 == .done .ok && resumeUnregister winB.2 a == (.done .notFound, winB.2) &&
    generation newer registration == some 1 && resumeUnregister newer a == (.done .notFound, newer)

#guard returnedCallerOrigin

-- Number 1 was not running at start. Later dispatch and marking cannot grant an exemption.
private def unmatchedCallerBarrier : Bool := Id.run do
  let (.waiting p, s) := startUnregister (fire mqttActive) registration (some 1) | return false
  let t := returned (fire s) 0
  let (.done .ok, gone) := startUnregister t registration (some 1) | return false
  let drained := returned gone 1
  return p.caller == none && s.running.map (·.number) == [0] && t.running.map (·.number) == [1] &&
    resumeUnregister t p == (.waiting p, t) && resumeUnregister gone p == (.waiting p, gone) &&
    resumeUnregister drained p == (.done .notFound, drained)

#guard unmatchedCallerBarrier

-- No exact source or directed-only sink encoding. Neither order can poison another listener.
private def mixedRegistrations : Bool := Id.run do
  let lit := "[v1.a+b]"
  let bad : Registration := ⟨⟨{ publication.source with authority := lit }, none⟩, 99⟩
  let directed : Registration := ⟨⟨⟨"*",1,1,1,0⟩, some ⟨lit,1,1,1,2⟩⟩, 98⟩
  let (.outOfRange, one) := register mqttBase bad | return false
  let (.ok, two) := register one registration | return false
  let some (off, actions) := mqttLive.disconnect.syncFromService two | return false
  return bad.pattern.valid && directed.pattern.valid && one == mqttBase && two == mqttActive &&
    register two bad == (.outOfRange, two) && register two directed == (.outOfRange, two) &&
    mqttServiceFilters two == some [filterA] && actions == {} &&
    (reconnect off true).2 == { subscribe := [filterA] } &&
    (register { mqttBase with config := { mapping := .zenoh } } bad).1 == .ok &&
    (register { mqttBase with config := { mapping := .mqttRemote } } registration).1 == .outOfRange

#guard mixedRegistrations

-- A Publish sink travels in property 4. Both delivery paths still test it locally.
private def publishOnlySink : Bool := Id.run do
  let plus := authorityOnly "[v1.a+b]"
  let msg := { publication with sink := some plus }
  let other := { publication with sink := some (authorityOnly "other") }
  let pat : Pattern := ⟨authorityOnly "*", some plus⟩
  let (.ok, ready) := register mqttBase ⟨pat,42⟩ | return false
  let some p := (mqtt "device1" false msg).toOption | return false
  let some (_, acts) := mqttLive.syncFromService ready | return false
  let q := arrive (arrive (arrive ready (some other) 1000) (some publication) 1000) (some msg) 1000
  return pat.valid && allPathWildcard plus && msg.valid && p.target == filterA &&
    p.properties.lookup "4" == some plus.render && mqttFilterUri "device1" plus == none &&
    mqttLocalFilters "device1" pat == some ["+/+/+/+/+"] &&
    mqttServiceFilters ready == some ["+/+/+/+/+"] && acts == { subscribe := ["+/+/+/+/+"] } &&
    q.owed.map (·.message) == [msg] && (scan pat none 1000 q.fifo).1 == some msg

#guard publishOnlySink

private def applyBatch (broker : List String) (a : SubscriptionActions) :=
  ((broker ++ a.subscribe).filter fun f => !a.unsubscribe.contains f).eraseDups

-- Apply requests at the broker but lose both types of reply before opposite offline edits.
private def lostAckReversals : Bool := Id.run do
  let some (sent, sub) := mqttLive.syncFromService mqttActive | return false
  let installed := applyBatch [] sub
  let (.done .ok, removed) := startUnregister mqttActive registration none | return false
  let some (off, _) := sent.disconnect.syncFromService removed | return false
  let (s, dropA) := reconnect off true
  let ack := sent.ackSubscribe filterA sent.lastIssue
  let some (dropping, unsub) := ack.syncFromService removed | return false
  let gone := applyBatch installed unsub
  let (.ok, added) := register removed registration | return false
  let some (off2, _) := dropping.disconnect.syncFromService added | return false
  let (t, addA) := reconnect off2 true
  let (reset, empty) := reconnect off false
  let (fresh, replay) := reconnect off2 false
  return installed == [filterA] && sent.pendingSubscribe == [filterA] &&
    off.pendingUnsubscribe == [filterA] && dropA == { unsubscribe := [filterA] } &&
    s.active == [] && applyBatch installed dropA == s.active && applyBatch [] dropA == [] &&
    (s.ackUnsubscribe filterA s.lastIssue).uncertain == [] &&
    unsub == { unsubscribe := [filterA] } && gone == [] && off2.pendingSubscribe == [filterA] &&
    t.active == [filterA] && addA == { subscribe := [filterA] } &&
    applyBatch gone addA == t.active &&
    applyBatch installed addA == t.active && (t.ackSubscribe filterA t.lastIssue).uncertain == [] &&
    empty == {} && reset.uncertain == [] && reset.acknowledged == [] &&
    replay == addA && fresh.issuedUnsubscribe == [] && fresh.acknowledged == [] &&
    fresh.ackSubscribe filterA sent.lastIssue == fresh &&
    (fresh.ackSubscribe filterA fresh.lastIssue).acknowledged == [filterA]

#guard lostAckReversals

-- No ACK credit for offline demand, a stale ticket, wrong direction, wrong filter or duplicate.
private def issuedAckOnly : Bool := Id.run do
  let some (off, act) := mqttLive.disconnect.syncFromService mqttActive | return false
  let (s, first) := reconnect off true
  let (t, replay) := reconnect s.disconnect true
  let settled := t.ackSubscribe filterA t.lastIssue
  let (u, dropA) := t.syncFilters []
  let (v, addA) := u.syncFilters [filterA]
  return act == {} && off.ackSubscribe filterA off.lastIssue == off && off.acknowledged == [] &&
    mqttLive.ackSubscribe filterA mqttLive.lastIssue == mqttLive &&
    first == { subscribe := [filterA] } && replay == first && t.lastIssue != s.lastIssue &&
    t.ackSubscribe filterA s.lastIssue == t && t.ackUnsubscribe filterA t.lastIssue == t &&
    t.ackSubscribe "other" t.lastIssue == t && settled.acknowledged == [filterA] &&
    settled.ackSubscribe filterA t.lastIssue == settled && settled.uncertain == [] &&
    dropA == { unsubscribe := [filterA] } && addA == first &&
    v.ackUnsubscribe filterA u.lastIssue == v && v.ackSubscribe filterA t.lastIssue == v &&
    (v.ackSubscribe filterA v.lastIssue).acknowledged == [filterA]

#guard issuedAckOnly

-- Two listeners share a still-unconfirmed filter. Removal of only one keeps it active.
#guard Id.run do
  let k := { registration with listener := 44 }
  let (.ok, both) := register mqttActive k | return false
  let some (sent, a) := mqttLive.syncFromService both | return false
  let (.done .ok, one) := startUnregister both registration none | return false
  let some (live, keep) := sent.syncFromService one | return false
  let some (off, _) := sent.disconnect.syncFromService one | return false
  return a == { subscribe := [filterA] } && keep == {} && live == sent &&
    (reconnect off true).2 == a && (reconnect off false).2 == a

/-- Sealed A-to-B reconnection trace driven from `Classic.Service.listeners` across both CONNACK
`Session Present` outcomes, plus shared-filter preservation and unacknowledged-subscription replay
(`req~up-transport-mqtt5-resubscribe~2`). -/
theorem reconnect_a_to_b_reconciliation :
    let cfg : Config := { mapping := .mqttLocal, hostName := some "device1" }
    let regA := registration
    let regA2 : Registration := { regA with listener := 8 }
    let regB : Registration := ⟨⟨{ publication.source with resource := 0x9877 }, none⟩, 7⟩
    let filterA := "device1/3BA/1/3/9876"
    let filterB := "device1/3BA/1/3/9877"
    let svcA := (register { config := cfg } regA).2
    let s0 : Session := { cleanStart := false, sessionExpiry := 60, connected := true }
    let s1 := ((s0.syncFromService svcA).map (·.1)).getD s0
    let sAck := s1.ackSubscribe filterA s1.lastIssue
    let svcB := (register (unregister svcA regA none).2 regB).2
    let sOff := ((sAck.disconnect.syncFromService svcB).map (·.1)).getD sAck
    let rec0 := reconnect sOff false
    let rec1 := reconnect sOff true
    let ticket := rec1.1.lastIssue
    let sConverged := (rec1.1.ackUnsubscribe filterA ticket).ackSubscribe filterB ticket
    -- Shared filter: two registrations share filterA; removing one keeps filterA active.
    let svcShared := (register svcA regA2).2
    let svcHalf := (unregister svcShared regA none).2
    let sShared := ((sAck.disconnect.syncFromService svcHalf).map (·.1)).getD sAck
    -- Unacknowledged filter before disconnect is still subscribed when Session Present = 1.
    let sUnack := s1.disconnect
    rec0.2 = { subscribe := [filterB], unsubscribe := [] } ∧
      rec1.2 = { subscribe := [filterB], unsubscribe := [filterA] } ∧
      sConverged.acknowledged = [filterB] ∧
      sConverged.pendingSubscribe = [] ∧ sConverged.pendingUnsubscribe = [] ∧
      (reconnect sShared true).2 = { subscribe := [], unsubscribe := [] } ∧
      (reconnect sShared false).2 = { subscribe := [filterA], unsubscribe := [] } ∧
      (reconnect sUnack true).2 = { subscribe := [filterA], unsubscribe := [] } := by
  decide +kernel

namespace HammerFixA1

private def secretCfg : Config :=
  { mapping := .cloudEvents, push := true, pull := true, limit := 4, perPattern := 4
    localName := some "ecusecret", hostName := some "ecusecret", denied := ["ecusecret"]
    senders := some ["ecusecret"] }

private def secretSvc : Service := { config := secretCfg }

private def directReg : Registration := ⟨⟨⟨"ecusecret", 1, 1, 1, 0x8000⟩, none⟩, 1⟩

private def wildcardReg : Registration := ⟨⟨⟨"*", 1, 1, 1, 0x8000⟩, none⟩, 1⟩

private def emptyLocalReg : Registration := ⟨⟨⟨"", 1, 1, 1, 0x8000⟩, none⟩, 2⟩

private def secretMsg : Message :=
  { id := ⟨0x0190000000007001, 0x8000000000000001⟩, kind := .publish
    source := ⟨"ecusecret", 1, 1, 1, 0x8000⟩, sink := none, ttl := none }

private def emptyLocalMsg : Message := { secretMsg with source := ⟨"", 1, 1, 1, 0x8000⟩ }

/-- An existing wildcard listener, installed directly (the wildcard is no longer registrable on
this configuration), together with its generation. -/
private def seededWildcard : Service :=
  { secretSvc with listeners := [wildcardReg], generations := [(wildcardReg, 0)]
                   nextGeneration := 1 }

private def otherMsg : Message := { secretMsg with source := ⟨"ecuother", 1, 1, 1, 0x8000⟩ }

/-- Regression on the fixture: the wildcard and empty-local registrations are
refused like the direct one, capacity precedes denial, the gate resolves the empty local
authority, and an existing wildcard listener (seeded directly, since `register` now refuses the
wildcard) never starts the denied callback, while the same listener does start one for an
allowed authority. -/
theorem h2_02_authority_regression :
    (registerChecked secretSvc directReg).1 = .permissionDenied ∧
    (registerChecked secretSvc wildcardReg).1 = .permissionDenied ∧
    (registerChecked secretSvc emptyLocalReg).1 = .permissionDenied ∧
    (registerChecked { config := { secretCfg with limit := 0 } } directReg).1 =
      .resourceExhausted ∧
    gate secretCfg emptyLocalMsg = none ∧
    seededWildcard.listeners = [wildcardReg] ∧
    (arriveChecked seededWildcard (some secretMsg) 10).owed = [] ∧
    (dispatch (arrive seededWildcard (some secretMsg) 10) 10).1 = none ∧
    (arriveChecked seededWildcard (some otherMsg) 10).owed.length = 1 ∧
    (dispatch (arrive seededWildcard (some otherMsg) 10) 10).1.isSome = true := by
  decide

/-- A barred arrival is inert. An unauthorized pull preserves the entire FIFO. -/
theorem denied_fifo_regression :
    arriveChecked secretSvc (some secretMsg) 10 = secretSvc ∧
    arrive secretSvc (some emptyLocalMsg) 10 = secretSvc ∧
    receive { secretSvc with fifo := [some secretMsg] } directReg.pattern 10 =
      (.error .permissionDenied, { secretSvc with fifo := [some secretMsg] }) := by
  exact ⟨rfl, rfl, rfl⟩

#guard let busy := (dispatch queued 1000).2
       let wait := unregister busy registration none
       let drain := startUnregisterDraining busy registration none
       (registerChecked wait.2 registration).1 == .failedPrecondition &&
         (registerChecked drain.2 registration).1 == .failedPrecondition &&
         (resumePending (returned wait.2 0) ⟨registration, 0, none⟩).1 == some .ok

/-- An outside call can resume the saved generation after its callback returns. -/
theorem unregister_resume_regression :
    let busy := (dispatch queued 1000).2
    let wait := unregister busy registration none
    let token : PendingUnregister := ⟨registration, 0, none⟩
    let done := resumePending (returned wait.2 0) token
    wait.1 = none ∧ wait.2.pendingUnregister = [token] ∧
      done.1 = some .ok ∧ done.2.pendingUnregister = [] ∧ done.2.listeners = [] := by decide

private def pushCfg : Config := { mapping := .cloudEvents, localName := some "local", limit := 2 }

private def msg (n : Nat) : Message :=
  { id := ⟨UInt64.ofNat (1000 * 65536 + 0x7000 + n), 0x8000000000000001⟩
    source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, kind := .publish, priority := .cs1, ttl := some 50 }

private def reg : Registration := ⟨⟨(msg 0).source, none⟩, 42⟩

/-- Classic regression on the fixture: after a draining start, the new arrival
commits nothing to the ending generation, no fresh callback starts, and once the in-flight
callback returns the unregistration completes and clears its mark. -/
theorem h3_04_classic_drain_regression :
    (let s0 := (register { config := pushCfg } reg).2
     let s1 := arriveChecked s0 (some (msg 0)) 1000
     let (inv0, s2) := dispatch s1 1000
     let (uRes, s3) := startUnregisterDraining s2 reg none
     let s4 := arriveChecked s3 (some (msg 1)) 1001
     let (inv1, s5) := dispatch s4 1001
     let s6 := returned s5 0
     match inv0, uRes, inv1 with
     | some i0, .waiting p, none =>
       i0.number == 0 && p.generation == 0 && s4.owed.isEmpty &&
       (resumeUnregisterDraining s6 p).1 == .done .ok &&
       (resumeUnregisterDraining s6 p).2.draining.isEmpty
     | _, _, _ => false) = true := by
  decide

/-- Overlap regression on the fixture. Outside callers A and B
both start draining generation 0 while callback 0 runs. After the return, A completes and the
registration comes back as generation 1, whose callback 1 runs while outside caller Q drains it.
B's stale generation-0 token then completes with `NotFound` and keeps Q's live mark
`(reg, 1)`, so the next checked arrival commits nothing; without that mark it would commit one
invocation. Once callback 1 returns, Q completes and clears its own mark. -/
theorem s1_1_classic_stale_token_regression :
    (let s0 := (register { config := pushCfg } reg).2
     let s1 := arriveChecked s0 (some (msg 0)) 1000
     let (inv0, s2) := dispatch s1 1000
     let (uA, s3) := startUnregisterDraining s2 reg none
     let (uB, s4) := startUnregisterDraining s3 reg none
     let s5 := returned s4 0
     match inv0, uA, uB with
     | some _, .waiting pA, .waiting pB =>
       let (rA, s6) := resumeUnregisterDraining s5 pA
       let (c1, s7) := register s6 reg
       let s8 := arriveChecked s7 (some (msg 1)) 1000
       let (inv1, s9) := dispatch s8 1000
       match inv1, startUnregisterDraining s9 reg none with
       | some i1, (.waiting pQ, s10) =>
         let (rB, s11) := resumeUnregisterDraining s10 pB
         let s12 := arriveChecked s11 (some (msg 2)) 1000
         let (rQ, s13) := resumeUnregisterDraining (returned s12 1) pQ
         rA == .done .ok && c1 == .ok && pA.generation == 0 && pB.generation == 0 &&
         i1.generation == 1 && pQ.generation == 1 && s10.draining == [(reg, 1)] &&
         rB == .done .notFound && s11.draining == [(reg, 1)] && s11.drainingKey reg &&
         s11.owed.isEmpty && s12.owed.isEmpty && (dispatch s12 1000).1.isNone &&
         (arriveChecked { s11 with draining := [] } (some (msg 2)) 1000).owed.length == 1 &&
         rQ == .done .ok && s13.draining.isEmpty
       | _, _ => false
     | _, _, _ => false) = true := by
  decide

end HammerFixA1

end Classic

-- Fixed MQTT 5 string ceiling: 65,535 encoded bytes pass, 65,536 lie outside the domain.
#guard (tokenRequest ("".pushn 'a' 65535)).valid

#guard Classic.gate remoteConfig (tokenRequest ("".pushn 'a' 65535)) = none

#guard Classic.gate remoteConfig (tokenRequest ("".pushn 'a' 65536)) = some .domain

#guard (Classic.mqtt "vehicle1" true (tokenRequest ("".pushn 'a' 65536))).toOption.isNone

-- Multibyte text is measured in encoded bytes: 21,845 three-byte characters (65,535 bytes) pass,
-- 21,846 (65,538 bytes) are refused.
#guard Classic.gate remoteConfig (tokenRequest ("".pushn '€' 21845)) = none

#guard Classic.gate remoteConfig (tokenRequest ("".pushn '€' 21846)) = some .domain

-- `U+0000` is excluded from MQTT 5 UTF-8 strings.
#guard Classic.gate remoteConfig (tokenRequest "ab\x00cd") = some .domain

-- Absent and present-empty strings stay in-domain and distinct.
#guard Classic.gate remoteConfig (tokenRequest "") = none

#guard (Classic.mqtt "vehicle1" true (tokenRequest "")).toOption.bind
  (·.properties.lookup "10") = some ""

-- Earlier validation keeps precedence over the wire-limit domain check.
#guard Classic.gate remoteConfig
  { tokenRequest ("".pushn 'a' 65536) with ttl := none } = some .validation

-- A smaller negotiated payload-only limit (`maxBytes`) stays in-domain and fails at step 4.
#guard Classic.gate { remoteConfig with maxBytes := 0 }
  { tokenRequest "" with payload := some [1], encoding := some 0 } = some .negotiated

-- Broker-negotiated MQTT 5 Maximum Packet Size (`maxPacketBytes`) applies to the complete
-- QoS 0 packet `1 + varIntSize(RL) + RL` at step 4, independent of payload `maxBytes`, while
-- fixed wire limits remain intrinsic at step 3 (`mqtt_5.adoc:795`).
private def token20k : Message := tokenRequest ("".pushn 'x' 20000)

private def token65k : Message := tokenRequest ("".pushn 'x' 65536)

private def token128 : Message := tokenRequest ("".pushn 'x' 128)

private def remote16k : Classic.Config := { remoteConfig with maxPacketBytes := some 16384 }

-- A prior sender refusal takes precedence even for an in-domain packet above the cap.
#guard token20k.valid && Classic.mqttDomain "vehicle1" true token20k &&
  Classic.exceedsMqttPacketLimit remote16k token20k &&
  Classic.gate { remote16k with senders := some [] } token20k == some .authority

private def exact20kSize : Nat := Classic.mqttPacketSize "vehicle1" true token20k

#guard Classic.mqttDomain "vehicle1" true token20k &&
  exact20kSize > 16384 && token20k.bytes.length == 0

#guard Classic.gate remote16k token20k == some .negotiated

#guard match Classic.complete (Classic.send remote16k token20k) .transferred with
  | .error .negotiated => true
  | _ => false

#guard Classic.gate { remoteConfig with maxPacketBytes := some exact20kSize } token20k == none

#guard Classic.gate { remoteConfig with maxPacketBytes := some (exact20kSize - 1) }
  token20k == some .negotiated

#guard Classic.gate remote16k token65k == some .domain

#guard Classic.gate { remoteConfig with maxBytes := 64, maxPacketBytes := some 64 }
  token128 == some .negotiated

-- Variable Byte Integer header boundary: `rem = 127` uses 1 byte (`size = 129`), `rem = 128`
-- uses 2 bytes (`size = 131`); `rem = 16383` uses 2 bytes (`size = 16386`), `rem = 16384` uses 3
-- bytes (`size = 16388`).
private def tinyPub (n : Nat) : Message :=
  { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"a", 1, 1, 1, 0x8000⟩, kind := .publish
    encoding := some 0, payload := some (List.replicate n 0) }

private def tinyBaseRem : Nat := Classic.mqttRemainingLength "a" false (tinyPub 0)

private def localTinyCfg : Classic.Config := { mapping := .mqttLocal, hostName := some "a" }

private def pub127 : Message := tinyPub (127 - tinyBaseRem)

private def pub128 : Message := tinyPub (128 - tinyBaseRem)

private def pub16383 : Message := tinyPub (16383 - tinyBaseRem)

private def pub16384 : Message := tinyPub (16384 - tinyBaseRem)

#guard Classic.mqttRemainingLength "a" false pub127 == 127 &&
  Classic.mqttPacketSize "a" false pub127 == 129 &&
  Classic.mqttRemainingLength "a" false pub128 == 128 &&
  Classic.mqttPacketSize "a" false pub128 == 131 &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 129 } pub127 == none &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 130 } pub128 == some .negotiated &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 131 } pub128 == none &&
  Classic.mqttRemainingLength "a" false pub16383 == 16383 &&
  Classic.mqttPacketSize "a" false pub16383 == 16386 &&
  Classic.mqttRemainingLength "a" false pub16384 == 16384 &&
  Classic.mqttPacketSize "a" false pub16384 == 16388 &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 16386 } pub16383 == none &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 16387 } pub16384 == some .negotiated &&
  Classic.gate { localTinyCfg with maxPacketBytes := some 16388 } pub16384 == none

-- The emission host, not the optional matching name, fills an empty authority.
#guard Classic.topic "device1" { Classic.publication with source := ⟨"", 0x3BA, 1, 3, 0x9876⟩ } =
  "device1/3BA/1/3/9876"

/-- Fixture: a valid RPC response with a raw signed status, a present-empty token-free trace and
an opaque present payload. -/
def responseFixture : Message :=
  { id := ⟨0x044C7000, 0x8000000000000012⟩, source := ⟨"service", 3, 1, 1, 7⟩
    sink := some ⟨"client", 1, 1, 1, 0⟩, kind := .response, priority := .cs4, ttl := some 500
    requestId := some ⟨0x03E87000, 0x8000000000000011⟩, status := some (-1 : Int32)
    trace := some "", encoding := some 7, payload := some [1, 2, 3] }

-- Concrete CloudEvent and MQTT round trips through the fixture parser (contract satisfiable).
#guard (Classic.cloud responseFixture).toOption.bind
  (fun e => (Classic.uncloud Classic.fixtureParser e).toOption) = some responseFixture

#guard (Classic.mqtt "service" false responseFixture).toOption.bind
  (fun p => (Classic.unmqtt Classic.fixtureParser p).toOption) = some responseFixture

#guard (Classic.cloud Classic.publication).toOption.bind
  (fun e => (Classic.uncloud Classic.fixtureParser e).toOption) = some Classic.publication

-- Present-empty `token` stays distinct from absence through MQTT.
#guard (Classic.mqtt "vehicle1" true (tokenRequest "")).toOption.bind
  (fun p => (Classic.unmqtt Classic.fixtureParser p).toOption) = some (tokenRequest "")

-- Implicit TTL normalization: a present zero TTL is received as absent.
#guard (Classic.mqtt "device1" false { Classic.publication with ttl := some 0 }).toOption.bind
  (fun p => (Classic.unmqtt Classic.fixtureParser p).toOption) = some Classic.publication

-- Malformed and duplicate fields are refused.
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := e.strings ++ [("id", "x")] }).toOption.isNone
  | .error _ => false

#guard match Classic.cloud responseFixture with
  | .ok e =>
    match Classic.uncloud Classic.fixtureParser
        { e with integers := ("ttl", -1) :: e.integers.filter (·.1 != "ttl") } with
    | .error .invalidArgument => true
    | _ => false
  | .error _ => false

-- T05: Binary CloudEvent round-trips under changed or absent datacontenttype and present empty
-- bytes, preserving signed commstatus and unrelated extensions.
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := e.strings.map fun kv =>
          if kv.1 == "datacontenttype" then (kv.1, "application/json") else kv }).toOption ==
      some responseFixture
  | .error _ => false

#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := e.strings.filter (·.1 != "datacontenttype") }).toOption ==
      some responseFixture
  | .error _ => false

#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := ("customext", "ok") :: e.strings,
               integers := ("customnum", 9) :: e.integers }).toOption ==
      some responseFixture
  | .error _ => false

private def emptyBytesPub : Message :=
  { Classic.publication with encoding := some 0, payload := some [] }

#guard match Classic.cloud emptyBytesPub with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := e.strings.filter (·.1 != "datacontenttype") }).toOption ==
      some emptyBytesPub
  | .error _ => false

-- T05: Typed CloudEvents input is rejected at the CloudInput/uncloudInput parser boundary.
#guard match Classic.cloud responseFixture with
  | .ok e =>
    match Classic.uncloudInput Classic.fixtureParser
        { strings := e.strings, integers := e.integers, data := .typed } with
    | .error .invalidArgument => true
    | _ => false
  | .error _ => false

#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloudInput Classic.fixtureParser
      { strings := e.strings, integers := e.integers, data := .binary [1, 2, 3] }).toOption ==
      some responseFixture
  | .error _ => false

-- T05: Wrong collection, cross-list duplicates, absent data with pformat, missing pformat, 65536.
#guard match Classic.cloud Classic.publication with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := ("pformat", "7") :: e.strings }).toOption.isNone
  | .error _ => false

#guard match Classic.cloud Classic.publication with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with integers := ("pformat", 7) :: e.integers }).toOption.isNone
  | .error _ => false

#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with strings := ("commstatus", "-1") :: e.strings }).toOption.isNone
  | .error _ => false

#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with integers := ("datacontenttype", 1) :: e.integers }).toOption.isNone
  | .error _ => false

#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with integers :=
        ("pformat", 65536) :: e.integers.filter (·.1 != "pformat") }).toOption.isNone
  | .error _ => false

-- Data without `pformat` is inconsistent and refused.
#guard match Classic.cloud responseFixture with
  | .ok e => (Classic.uncloud Classic.fixtureParser
      { e with integers := e.integers.filter (·.1 != "pformat") }).toOption.isNone
  | .error _ => false

#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := p.properties ++ [("8", "0")] }).toOption.isNone
  | .error _ => false

#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := p.properties.filter (·.1 != "uP") }).toOption.isNone
  | .error _ => false

-- T04: MQTT expiry reconstruction regression guards via unmqtt / restoreTtl.
#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := ("6", "0") :: p.properties.filter (·.1 != "6") }).toOption.isNone
  | .error _ => false

#guard match Classic.mqtt "device1" false Classic.publication with
  | .ok p => (Classic.unmqtt Classic.fixtureParser { p with expiry := some 0 }).toOption.isNone
  | .error _ => false

#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := ("6", "01") :: p.properties.filter (·.1 != "6") }).toOption.isNone
  | .error _ => false

#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties := ("6", "500") :: p.properties }).toOption.isNone
  | .error _ => false

#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with properties :=
        ("6", "4294967296") :: p.properties.filter (·.1 != "6") }).toOption.isNone
  | .error _ => false

#guard match Classic.mqtt "device1" false Classic.publication with
  | .ok p => (Classic.unmqtt Classic.fixtureParser
      { p with expiry := some 4294968 }).toOption.isNone
  | .error _ => false

#guard match Classic.mqtt "service" false responseFixture with
  | .ok p => (Classic.unmqtt Classic.fixtureParser { p with expiry := some 0 }).toOption ==
      some responseFixture
  | .error _ => false

#guard match Classic.mqtt "device1" false Classic.publication with
  | .ok p => (Classic.unmqtt Classic.fixtureParser { p with expiry := none }).toOption ==
      some Classic.publication
  | .error _ => false

-- T06: Checked authority substitution across gate, mqtt, zenoh and serviceName.
private def localPub : Message :=
  { Classic.publication with source := ⟨"", 0x3BA, 1, 3, 0x9876⟩ }

private def localMethodReq : Message :=
  { tokenRequest "" with source := ⟨"client", 1, 1, 1, 0⟩, sink := some ⟨"", 3, 1, 1, 7⟩ }

private def localSrcReq : Message :=
  { tokenRequest "" with source := ⟨"", 1, 1, 1, 0⟩, sink := some ⟨"service", 3, 1, 1, 7⟩ }

#guard Classic.gate { mapping := .mqttLocal } localPub == some .domain

#guard Classic.gate { mapping := .mqttLocal, hostName := some "*" } localPub == some .domain

#guard Classic.gate { mapping := .mqttLocal, hostName := some "a+b" } localPub == some .domain

#guard Classic.gate { mapping := .mqttLocal, hostName := some "a/b" } localPub == some .domain

#guard Classic.gate { mapping := .mqttLocal, hostName := some "vehicle1" } localPub == none

#guard (Classic.mqtt "" false localPub).toOption.isNone

#guard (Classic.mqtt "*" false localPub).toOption.isNone

#guard (Classic.mqtt "a#b" false localPub).toOption.isNone

#guard (Classic.mqtt "vehicle1" false localPub).toOption.isSome

#guard Classic.gate { mapping := .zenoh } localPub == some .domain

#guard Classic.gate { mapping := .zenoh, hostName := some "*" } localPub == some .domain

#guard Classic.gate { mapping := .zenoh, hostName := some "a/b" } localPub == some .domain

#guard Classic.gate { mapping := .zenoh, hostName := some "vehicle1" } localPub == none

#guard (Classic.zenoh (fun _ => [1]) "" localPub).isNone

#guard (Classic.zenoh (fun _ => [1]) "*" localPub).isNone

#guard (Classic.zenoh (fun _ => [1]) "a+b" localPub).isNone

#guard (Classic.zenoh (fun _ => [1]) "vehicle1" localPub).isSome

#guard Classic.gate { mapping := .iceoryx } localPub == some .domain

#guard Classic.gate { mapping := .iceoryx } localMethodReq == some .domain

#guard Classic.gate { mapping := .iceoryx } localSrcReq == none

#guard (Classic.serviceName "" localPub).isNone

#guard (Classic.serviceName "*" localPub).isNone

#guard (Classic.serviceName "a/b" localPub).isNone

#guard (Classic.serviceName "" localMethodReq).isNone

#guard Classic.serviceName "" localSrcReq == some "up/service/3/1/1/7"

#guard Classic.serviceName "vehicle1" localPub == some "up/vehicle1/3BA/1/3/9876"

#guard Classic.serviceName "vehicle1" localMethodReq == some "up/vehicle1/3/1/1/7"

-- Remote MQTT still refuses missing or wildcard original sink even with a valid local host.
#guard Classic.gate remoteConfig Classic.publication == some .domain

#guard (Classic.mqtt "vehicle1" true localMethodReq).toOption.isNone

-- Padded decimal Content Type, permission (7) and commstatus (8) accepted through unmqtt,
-- while malformed text, overflow, presence mismatch and padded TTL (6) are rejected.
private def unmqttWithCt (m : Message) (ct : Option String) (body : Bytes) : Option Message := do
  let p ← (Classic.mqtt "service" false m).toOption
  (Classic.unmqtt Classic.fixtureParser { p with contentType := ct, body }).toOption

private def unmqttWithProp (m : Message) (k v : String) : Option Message := do
  let p ← (Classic.mqtt "local" false m).toOption
  let xs := p.properties.map fun (key, t) => (key, if key == k then v else t)
  (Classic.unmqtt Classic.fixtureParser { p with properties := xs }).toOption

private def permReq : Message := { tokenRequest "t" with permission := some 7 }

#guard unmqttWithCt responseFixture (some "7") [1, 2, 3] == some responseFixture

#guard unmqttWithCt responseFixture (some "07") [1, 2, 3] == some responseFixture

#guard unmqttWithCt responseFixture none [1, 2, 3] == none

#guard unmqttWithCt responseFixture (some "65536") [1, 2, 3] == none

#guard unmqttWithCt responseFixture (some "-1") [1, 2, 3] == none

#guard unmqttWithCt responseFixture (some "+7") [1, 2, 3] == none

#guard unmqttWithCt responseFixture (some "0x7") [1, 2, 3] == none

#guard unmqttWithCt responseFixture (some "") [1, 2, 3] == none

#guard (unmqttWithCt Classic.publication (some "0") []).any
  (fun m => m.payload == some [] && m.encoding == some 0)

#guard (unmqttWithCt Classic.publication (some "00") []).any
  (fun m => m.payload == some [] && m.encoding == some 0)

#guard (unmqttWithCt Classic.publication (some "65535") []).any
  (fun m => m.payload == some [] && m.encoding == some 65535)

#guard unmqttWithCt Classic.publication (some "65536") [] == none

#guard unmqttWithProp permReq "7" "7" == some permReq

#guard unmqttWithProp permReq "7" "07" == some permReq

#guard unmqttWithProp permReq "7" "+7" == none

#guard unmqttWithProp permReq "7" "-1" == none

#guard unmqttWithProp permReq "7" "4294967296" == none

#guard unmqttWithProp responseFixture "8" "-1" == some responseFixture

#guard unmqttWithProp responseFixture "8" "-01" == some responseFixture

#guard unmqttWithProp responseFixture "8" "07" ==
  some { responseFixture with status := some (7 : Int32) }

#guard unmqttWithProp responseFixture "8" "00" ==
  some { responseFixture with status := some (0 : Int32) }

#guard unmqttWithProp responseFixture "8" "-0" ==
  some { responseFixture with status := some (0 : Int32) }

#guard unmqttWithProp responseFixture "8" "2147483648" == none

#guard unmqttWithProp responseFixture "8" "-2147483649" == none

#guard unmqttWithProp responseFixture "8" "+1" == none

#guard unmqttWithProp responseFixture "8" "0x1" == none

#guard unmqttWithProp responseFixture "6" "0500" == none

#guard Classic.restoreTtl ["07"] (some 1) == none

-- Check invalid kind with valid priority, non-empty token three-way control, and
-- emitted vs non-emitted `[v1.a+b]` under MQTT local and remote mappings.
#guard UPProtocol.Basics.priorityInDomain 2 && decodeRawKindPriority? 5 2 == none

#guard ((Classic.mqtt "local" false (tokenRequest "t")).toOption.bind
  (·.properties.lookup "10")) == some "t"

private def badAuthPublish : Message :=
  { Classic.publication with sink := some (authorityOnly "[v1.a+b]") }

private def badAuthInvalid : Message :=
  { Classic.publication with source := { Classic.publication.source with authority := "[v1.a+b]" }
                             encoding := some 0, payload := none }

#guard badAuthPublish.valid &&
  Classic.gate { mapping := .mqttLocal, hostName := some "device1" } badAuthPublish == none &&
  Classic.gate remoteConfig badAuthPublish == some .domain &&
  Classic.gate { mapping := .mqttLocal, hostName := some "device1" } badAuthInvalid ==
    some .validation

-- Check IPvFuture `[v1.a+b]` guards across Zenoh, iceoryx2, and MQTT 5 (both
-- direct and substituted authorities, and Topic Filter rejection without broadening).
private def ipvFutureLit : String := "[v1.a+b]"

private def ipvFutureDirect : Message :=
  { Classic.publication with
    source := { Classic.publication.source with authority := ipvFutureLit } }

#guard host ipvFutureLit && Classic.hostNameOk ipvFutureLit && !Classic.mqttHostOk ipvFutureLit

#guard [Classic.Mapping.zenoh, .iceoryx].all fun p =>
  let c : Classic.Config := { mapping := p, hostName := some ipvFutureLit }
  (Classic.configure c).isSome && Classic.gate c localPub == none &&
  Classic.gate c ipvFutureDirect == none

#guard [Classic.Mapping.mqttLocal, .mqttRemote].all fun p =>
  let c : Classic.Config := { mapping := p, hostName := some ipvFutureLit }
  (Classic.configure c).isNone && Classic.gate c localPub == some .domain &&
  Classic.gate c ipvFutureDirect == some .domain

#guard (Classic.zenoh (fun _ => [1]) ipvFutureLit localPub).map Classic.Resource.key ==
  some "up/[v1.a+b]/3BA/1/3/9876/{}/{}/{}/{}/{}"

#guard (Classic.zenoh (fun _ => [1]) "device1" ipvFutureDirect).map Classic.Resource.key ==
  some "up/[v1.a+b]/3BA/1/3/9876/{}/{}/{}/{}/{}"

#guard Classic.serviceName ipvFutureLit localPub == some "up/[v1.a+b]/3BA/1/3/9876"

#guard Classic.serviceName "device1" ipvFutureDirect == some "up/[v1.a+b]/3BA/1/3/9876"

#guard match Classic.mqtt ipvFutureLit false localPub with
  | .error .outOfRange => true | _ => false

#guard match Classic.mqtt "device1" false ipvFutureDirect with
  | .error .outOfRange => true | _ => false

#guard Classic.mqttLocalFilters ipvFutureLit ⟨⟨"", 0x3BA, 1, 3, 0x9876⟩, none⟩ == none

#guard Classic.mqttLocalFilters "device1" ⟨⟨ipvFutureLit, 0x3BA, 1, 3, 0x9876⟩, none⟩ == none

#guard Classic.mqttRemoteFilter ipvFutureLit == none

-- IPvFuture literals containing Zenoh operators (`$`, `*`) are rejected consistently across
-- `hostNameOkFor .zenoh`, `configure`, `gate`, `Classic.zenoh`, and `Broker.putKey`, while
-- `[v1.a+b]` remains admissible on Zenoh and iceoryx2 and excluded on MQTT 5.
private def ipvFutureDollar : String := "[v1.a$b]"
private def ipvFutureStar : String := "[v1.a*b]"

#guard [ipvFutureDollar, ipvFutureStar].all fun lit =>
  let direct : Message :=
    { Classic.publication with source := { Classic.publication.source with authority := lit } }
  let c : Classic.Config := { mapping := .zenoh, hostName := some lit }
  host lit && Classic.hostNameOk lit && !Classic.zenohHostOk lit &&
    !Classic.hostNameOkFor .zenoh lit && (Classic.configure c).isNone &&
    Classic.gate c localPub == some .domain &&
    Classic.gate { mapping := .zenoh, hostName := some "device1" } direct == some .domain &&
    (Classic.zenoh (fun _ => [1]) lit localPub).isNone &&
    (Classic.zenoh (fun _ => [1]) "device1" direct).isNone &&
    (Classic.Broker.putKey lit localPub).isNone &&
    (Classic.Broker.putKey "device1" direct).isNone

-- Isolate the authority failure with an eligible directed sink and two positive controls.
private def directedSource (a : String) : Message :=
  let req := tokenRequest "ok"
  { req with source := { req.source with authority := a } }

#guard [directedSource ipvFutureLit, directedSource ""].all fun m =>
  m.valid && Classic.mqttRemoteEligible m

#guard Classic.gate remoteConfig (directedSource ipvFutureLit) == some .domain &&
  Classic.gate { remoteConfig with hostName := some ipvFutureLit } (directedSource "") ==
    some .domain &&
  Classic.gate remoteConfig (directedSource "[v1.a-b]") == none &&
  Classic.gate remoteConfig (directedSource "") == none

#guard (Classic.mqtt "vehicle1" true (directedSource ipvFutureLit)).toOption.isNone &&
  (Classic.mqtt ipvFutureLit true (directedSource "")).toOption.isNone &&
  (Classic.mqtt "vehicle1" true (directedSource "")).toOption.any (·.target == "vehicle1/backend")

-- Substitution checks only the source here. Eligibility separately rejects the raw sink.
private def emptyRemoteSink : Message :=
  { tokenRequest "ok" with sink := some ⟨"",0xAB,1,1,2⟩ }

#guard emptyRemoteSink.valid && Classic.substitutionOk .mqttRemote "vehicle1" emptyRemoteSink &&
  Classic.substitutedAddresses .mqttRemote emptyRemoteSink == [emptyRemoteSink.source] &&
  Classic.mqttAuthorities "vehicle1" true emptyRemoteSink == ["vehicle1",""] &&
  Classic.mqttTarget "vehicle1" true emptyRemoteSink == "vehicle1/" &&
  !Classic.mqttRemoteEligible emptyRemoteSink &&
  Classic.gate remoteConfig emptyRemoteSink == some .domain

-- T07: Transport traceValid / traceValidWith / Message.validWith regression checks.
#guard traceValidWith (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true

#guard traceValidWith (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = false

#guard traceValid "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" = false

#guard traceValid "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb" = false

#guard traceValid "00-00000000000000000000000000000000-00f067aa0ba902b7-01" = false

#guard traceValid "00-4bf92f3577b34da6a3ce929d0e0e4736-0000000000000000-01" = false

#guard ({ Classic.publication with
  trace := some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" }).validWith
  (fun _ ext => ext.isNone) = true

#guard ({ Classic.publication with
  trace := some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" }).validWith
  (fun _ ext => ext.isNone) = false

namespace Classic

namespace Broker

private def key := "up/device1/3BA/1/3/9876/{}/{}/{}/{}/{}"

private def put : Resource := ⟨key,[1,8],"DATA_LOW",[]⟩

private def packet : Packet :=
  ⟨topic "" publication,properties publication,none,none,none,[]⟩

#guard putKey "" publication == some key

#guard admitPut "" true 1 1 1000 put (fun _ => some publication) == some publication

#guard admitPut "" false 1 1 1000 put (fun _ => some publication) == none

#guard admitPut "" true 1 1 1000 { put with key := "bad" } (fun _ => some publication) == none

#guard admitPut "" true 1 1 1000 { put with attachment := [1] } (fun _ => some publication) == none

#guard compiledMatch (key.splitOn "/") (key.splitOn "/") 0 1

#guard !compiledMatch ["up","**"] (key.splitOn "/") 0 1

#guard !zenohHostOk "a/*"

#guard congestion .cs6 0 1 false false == .queued 1

#guard congestion .unspecified 0 1 false false == .queued 6

#guard congestion .cs0 1 1 true false == .blocked && congestion .cs0 1 1 false false == .dropped

#guard ttlReceipt .strict ["1001"] (some 0) == some (1001,false)

#guard ttlReceipt .legacy [] (some 4294968) == none

#guard ttlReceipt .legacy [] (some 1) == some (1000,true)

#guard ttlReceipt .strict ["1000","1000"] (some 1) == none

#guard packetExtent packet 1 none none 1024 1024 == none

#guard packetExtent packet 0 none none 1024 1024 == some (mqttPacketSize "" false publication)

#guard acknowledgedStep ⟨1,1,.puback⟩ 1 1 4 0x95 == none

#guard acknowledgedStep ⟨1,1,.puback⟩ 1 1 4 0x96 == none

#guard acknowledgedStep ⟨1,1,.puback⟩ 1 1 4 0x87 == some ⟨1,1,.refused 0x87⟩

#guard acknowledgedStep ⟨1,1,.pubrec⟩ 1 1 5 0 == some ⟨1,1,.pubcomp false⟩

#guard retryAt 0 10 10 1 0x87 false false == none && retryAt 0 10 10 1 0x8E false true == none

private def receiveTest (p : Packet) (now : Nat) :=
  receivePacket fixtureParser .strict "" "" false p 0 none none 1024 1024 now

#guard match receivePacket fixtureParser .strict "" "" false { packet with target := "foreign" }
    0 none none 1024 1024 1000 with
  | .error .invalidArgument => true
  | _ => false

#guard match receivePacket fixtureParser .strict "" "" false
    { packet with properties := packet.properties ++ [("6","1")], expiry := some 1 }
    0 none none 1024 1024 1002 with
  | .error .deadlineExceeded => true
  | _ => false

#guard match receiveTest packet 1000 with
  | .ok x => x == publication
  | .error .invalidArgument => false
  | _ => false

private def connection : Connection :=
  ⟨{ cleanStart := false, sessionExpiry := 20, connected := true },1,[],[],[],some 10,false,0⟩

private def q1 := { connection with pending := [⟨1,1,.puback⟩,⟨1,2,.pubrec⟩] }

#guard (pingTick q1 11).pending == q1.pending && !(pingTick q1 11).session.connected

#guard (recoverSession (pingTick q1 11) true true true 11 12).map
  (fun x => x.2.1.map Attempt.packet) ==
  some [1,2]

#guard (recoverSession (pingTick q1 11) false true true 11 12).map
  (fun x => x.2.2.1) == some q1.pending

#guard (settlePublish q1 1 1 4 0 2 3).bind (fun x => startPublish x.2 1 1 5 4) == none

#guard (startPublish connection 0 0 0 0) == some connection

#guard !(closeLink { q1 with callbacks := 1 }).2

#guard !(incomingOnce (incomingOnce connection 1 4 false).2 1 4 true).1

private def completeReplay (recCode compCode : Nat) : Option Phase := do
  let (_,sent) ← settlePublish q1 1 2 5 recCode 2 0
  let (link,_,_,_) ← recoverSession (pingTick sent 11) true true true 11 12
  let (outcome,_) ← settlePublish link 2 2 7 compCode 13 0
  return outcome

#guard completeReplay 0 0 == some (.done false)

#guard completeReplay 0x10 0 == some (.done true)

#guard completeReplay 0x10 0x92 == some (.refused 0x92)

#guard (recoverSession q1 true true true 0 1).isNone

private def timedReplay (expiry : UInt32) (now : Nat) :=
  recoverSession {pingTick q1 11 with session.sessionExpiry := expiry} true true true 11 now

#guard (timedReplay 0 11).isNone

#guard (timedReplay 0xFFFFFFFE (10+1000*0xFFFFFFFE)).isSome &&
  (timedReplay 0xFFFFFFFE (11+1000*0xFFFFFFFE)).isNone

#guard (timedReplay 0xFFFFFFFF (12+1000*0xFFFFFFFF)).isSome

private def jobs : Scheduler := ⟨1,false,[(6,publication)],0,[publication]⟩

#guard (enqueuePut jobs "" 1 1 true false publication).1 == .blocked

#guard (enqueuePut jobs "" 1 1 false false publication).2.dropped == 1

#guard (dispatchInbound (enqueuePut jobs "" 1 1 true false publication).2 1).map Prod.fst ==
  some publication

#guard (flushOne jobs).map (·.2.jobs) == some []

#guard (enqueuePut jobs "" 1 1 true true publication).2 == jobs

#guard ([.cs0,.cs1,.cs2,.cs3,.cs4,.cs5,.cs6] : List UPriority).map
  (fun p => congestion p 0 1 false false) ==
    [7,6,5,4,3,2,1].map Offer.queued

#guard packetExtent {packet with body := [0xC0,0x80]} 0 none (some 1) 200 200 == none

#guard packetExtent packet 2 (some 1) (some 0) 1024 1024 ==
  some (mqttPacketSize "" false publication 2 true)

#guard packetExtent packet 2 (some 1) (some 0) 1024 1024 ==
  some (mqttPacketSize "" false publication + 4)

-- Classic.gate with mqttQos=2, mqttHasPfi=true agrees with Broker.packetExtent at the exact
-- boundary: QoS 0 size alone would have undercounted by 4 bytes and admitted a packet that
-- Broker.prepareWrite rejects.
private def qos2PfiCfg (lim : Nat) : Classic.Config :=
  { mapping := .mqttLocal, hostName := some "device1",
    maxPacketBytes := some lim, mqttQos := 2, mqttHasPfi := true }

private def pubQos0Size : Nat := mqttPacketSize "device1" false publication 0 false
private def pubQos2PfiSize : Nat := mqttPacketSize "device1" false publication 2 true

#guard pubQos2PfiSize == pubQos0Size + 4 &&
  Classic.gate (qos2PfiCfg pubQos0Size) publication == some .negotiated &&
  Classic.gate (qos2PfiCfg pubQos2PfiSize) publication == none &&
  (match prepareWrite connection .strict "device1" false publication 2 2 1 1000 2
      pubQos0Size 1024 (some 0) with
    | .error .outOfRange => true | _ => false) &&
  (match prepareWrite connection .strict "device1" false publication 2 2 1 1000 2
      pubQos2PfiSize 1024 (some 0) with
    | .ok (_, sz, _) => sz == pubQos2PfiSize | _ => false)

#guard match prepareWrite connection .strict "" false publication 1 1 1 1000 2 1024 1 none with
  | .error .outOfRange => true
  | _ => false

#guard match prepareWrite connection .strict "" false publication 1 1 1 1000 0 1024 1024 none with
  | .error .resourceExhausted => true
  | _ => false

#guard match prepareWrite connection .strict "" false {publication with ttl := some 1}
    1 1 1 1002 2 1024 1024 none with
  | .error .deadlineExceeded => true
  | _ => false

#guard (recoverSession (pingTick q1 11) true true true 11 20010).isSome

#guard (recoverSession (pingTick q1 11) true true true 11 20011).isNone

#guard (recoverSession (pingTick q1 11) false true true 11 20011).map
  (fun x => x.2.2.1) == some q1.pending

#guard replaceSlab [7] [2,3] 2 8 2 true true true == (true,[2,3])

#guard replaceSlab [7] [2,3] 2 8 2 true false true == (false,[7])

#guard replaceSlab [7] [2,3] 2 8 2 true true false == (false,[7])

#guard replaceSlab [7] [2,3] 2 8 2 false true true == (false,[7])

#guard replaceSlab [7] [2,3] 3 8 2 true true true == (false,[7])

-- Regression guards for positive-downgraded vs negative SUBACK settlement, invalid SUBACK
-- reason codes, absent-session quarantine symmetry, and recoverSession wildcard/shared
-- unsubscribe capability enforcement (for both acknowledged and downgraded filters).
#guard Id.run do
  let base : Service := { config := { mapping := .mqttLocal, hostName := some "device1" } }
  let live : Session := { cleanStart := false, sessionExpiry := 60, connected := true }
  let (.ok, svc) := register base registration | return false
  let some (s, add) := live.syncFromService svc | return false
  let [f] := add.subscribe | return false
  let (.done .ok, gone) := startUnregister svc registration none | return false
  let checkDowngrade (minQos grant : Nat) : Bool := Id.run do
    let some (false, low) :=
        settleSubscribe s f s.lastIssue minQos grant false false true true false false
      | return false
    let (retryS, retryA) := low.syncFilters [f]
    let some (true, healed) :=
        settleSubscribe retryS f retryS.lastIssue minQos minQos false false true true false false
      | return false
    let some (offOnline, dropOnline) := low.syncFromService gone | return false
    let unsubDone := offOnline.ackUnsubscribe f offOnline.lastIssue
    let some (offOnly, offActs) := low.disconnect.syncFromService gone | return false
    let (resumed, dropResume) := reconnect offOnly true
    return low.acknowledged.isEmpty && low.issuedSubscribe.isEmpty &&
      low.downgraded == [f] && low.uncertain == [f] &&
      retryA == { subscribe := [f], unsubscribe := [] } &&
      healed.acknowledged == [f] && healed.downgraded.isEmpty && healed.uncertain.isEmpty &&
      offOnline.active.isEmpty && dropOnline == { subscribe := [], unsubscribe := [f] } &&
      unsubDone.acknowledged.isEmpty && unsubDone.downgraded.isEmpty &&
      unsubDone.uncertain.isEmpty && offActs == {} &&
      resumed.active.isEmpty && dropResume == { subscribe := [], unsubscribe := [f] }
  let some (_, dropPending) := s.syncFromService gone | return false
  let some (offPending, _) := s.disconnect.syncFromService gone | return false
  return f == "device1/3BA/1/3/9876" && checkDowngrade 1 0 && checkDowngrade 2 1 &&
    dropPending.unsubscribe == [f] && (reconnect offPending true).2.unsubscribe == [f]

#guard Id.run do
  let s0 : Session := (reconnect { cleanStart := false, sessionExpiry := 20 } false).1
  let (s1, _) := s0.syncFilters ["up/a"]
  let expected : List Nat :=
    [0, 1, 2, 0x80, 0x83, 0x87, 0x8F, 0x91, 0x97, 0x9E, 0xA1, 0xA2]
  let accepted := (List.range 256).filter fun code =>
    (settleSubscribe s1 "up/a" 1 1 code false false true true false false).isSome
  let rejected := (List.range 256).filter fun code =>
    (settleSubscribe s1 "up/a" 1 1 code false false true true false false).isNone
  return accepted == expected && accepted.length == 12 && rejected.length == 244

#guard Id.run do
  let s0 : Session := (reconnect { cleanStart := false, sessionExpiry := 20 } false).1
  let (s1, sub1) := s0.syncFilters ["up/a"]
  -- Fresh negative SUBACK (0x80): retries while wanted, zero spurious UNSUBSCRIBE on removal.
  let some (false, sNeg) := settleSubscribe s1 "up/a" 1 1 0x80 false false true true false false
    | return false
  -- Invalid MQTT 5.0 SUBACK reason codes outside 0x00..0x02 and subackRefusals return none
  -- (0x00..0xFF is swept exhaustively above; check out-of-byte boundary 0x100 here too).
  let invalidRejected :=
    (settleSubscribe s1 "up/a" 1 1 3 false false true true false false).isNone &&
    (settleSubscribe s1 "up/a" 1 1 0x7F false false true true false false).isNone &&
    (settleSubscribe s1 "up/a" 1 1 0x100 false false true true false false).isNone
  -- Downgraded filter + failed 0x87 retry (online and after Session Present = true reconnect).
  let some (false, sLow) := settleSubscribe s1 "up/a" 1 1 0 false false true true false false
    | return false
  let (sLowRetry, _) := sLow.syncFilters ["up/a"]
  let some (false, sLowNeg) :=
      settleSubscribe sLowRetry "up/a" sLowRetry.lastIssue 1 0x87 false false true true false false
    | return false
  let (sLowRec, _) := reconnect sLow.disconnect true
  let some (false, sLowRecNeg) :=
      settleSubscribe sLowRec "up/a" sLowRec.lastIssue 1 0x87 false false true true false false
    | return false
  -- Previously acknowledged filter + lost UNSUBSCRIBE + Session Present = true + 0x87 refusal.
  let sAck := s1.ackSubscribe "up/a" 1
  let (sUn, _) := sAck.syncFilters []
  let (sOff, _) := sUn.disconnect.syncFilters ["up/a"]
  let (sRec, recActs) := reconnect sOff true
  let some (false, sRej) :=
      settleSubscribe sRec "up/a" sRec.lastIssue 1 0x87 false false true true false false
    | return false
  -- Online reversal (acknowledged -> UNSUBSCRIBE -> superseded SUBSCRIBE -> 0x87 refusal).
  let (sRev, _) := sUn.syncFilters ["up/a"]
  let some (false, sRevNeg) :=
      settleSubscribe sRev "up/a" sRev.lastIssue 1 0x87 false false true true false false
    | return false
  -- Lost SUBACK + Session Present = true reconnect + 0x87 refusal preserves cleanup obligation.
  let (sLostRec, _) := reconnect s1.disconnect true
  let some (false, sLostNeg) :=
      settleSubscribe sLostRec "up/a" sLostRec.lastIssue 1 0x87 false false true true false false
    | return false
  return sub1.subscribe == ["up/a"] && invalidRejected &&
    sNeg.issuedSubscribe.isEmpty && sNeg.acknowledged.isEmpty &&
    sNeg.downgraded.isEmpty && sNeg.uncertain.isEmpty &&
    (sNeg.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sNeg.syncFilters []).2 == { subscribe := [], unsubscribe := [] } &&
    (settleSubscribe sNeg "up/a" 1 1 1 false false true true false false).isNone &&
    sLowNeg.downgraded == ["up/a"] && sLowNeg.acknowledged.isEmpty &&
    (sLowNeg.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sLowNeg.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] } &&
    sLowRecNeg.downgraded == ["up/a"] &&
    (sLowRecNeg.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] } &&
    recActs == { subscribe := ["up/a"], unsubscribe := [] } &&
    sRej.acknowledged == ["up/a"] && sRej.downgraded == ["up/a"] &&
    sRej.issuedSubscribe.isEmpty &&
    (sRej.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sRej.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] } &&
    (reconnect (sRej.disconnect.syncFilters []).1 true).2 ==
      { subscribe := [], unsubscribe := ["up/a"] } &&
    sRevNeg.downgraded == ["up/a"] &&
    (sRevNeg.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sRevNeg.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] } &&
    sLostNeg.downgraded == ["up/a"] &&
    (sLostNeg.syncFilters ["up/a"]).2 == { subscribe := ["up/a"], unsubscribe := [] } &&
    (sLostNeg.syncFilters []).2 == { subscribe := [], unsubscribe := ["up/a"] }

#guard
  let c0 : Connection :=
    { session := { cleanStart := false, sessionExpiry := 20, connected := true },
      epoch := 1, pending := [], quarantine := [], received := [],
      pingDue := some 5, closing := false, callbacks := 0 }
  match startPublish c0 1 1 0 2 with
  | some c1 =>
    match startPublish c1 1 2 0 2 with
    | some c2 =>
      match settlePublish c2 1 1 4 0 0 10 with
      | some (_, c3) =>
        let cOff := { c3 with session := c3.session.disconnect }
        match recoverSession cOff false true true 0 0 10 with
        | some (cRec, replay, uncertain, _) =>
          replay == [] && uncertain == [⟨1, 2, .puback⟩] &&
          (startPublish cRec 1 1 0 2).isNone &&
          (startPublish cRec 1 2 0 2).isNone &&
          (startPublish cRec 1 2 10 2).isNone &&
          (startPublish cRec 1 2 11 2).isSome
        | none => false
      | none => false
    | none => false
  | none => false

#guard Id.run do
  let s0 : Session := { cleanStart := false, sessionExpiry := 20, connected := true }
  let (sw1, _) := s0.syncFilters ["up/+"]
  let sw2 := (sw1.ackSubscribe "up/+" 1).disconnect
  let (sw3, _) := sw2.syncFilters []
  let (ss1, _) := s0.syncFilters ["$share/g/up/a"]
  let ss2 := (ss1.ackSubscribe "$share/g/up/a" 1).disconnect
  let (ss3, _) := ss2.syncFilters []
  let some (false, swLow) :=
      settleSubscribe sw1 "up/+" 1 1 0 false false true true false false
    | return false
  let some (false, ssLow) :=
      settleSubscribe ss1 "$share/g/up/a" 1 1 0 true false true true false false
    | return false
  let (swLowOff, _) := swLow.disconnect.syncFilters []
  let (ssLowOff, _) := ssLow.disconnect.syncFilters []
  let cW : Connection := { connection with session := sw3 }
  let cS : Connection := { connection with session := ss3 }
  let cWLow : Connection := { connection with session := swLowOff }
  let cSLow : Connection := { connection with session := ssLowOff }
  return (recoverSession cW true false true 0 0).isNone &&
    (recoverSession cS true true false 0 0).isNone &&
    (recoverSession cW true true true 0 0).isSome &&
    (recoverSession cS true true true 0 0).isSome &&
    (recoverSession cWLow true false true 0 0).isNone &&
    (recoverSession cSLow true true false 0 0).isNone &&
    ((recoverSession cWLow true true true 0 0).map (·.2.2.2.unsubscribe) == some ["up/+"]) &&
    ((recoverSession cSLow true true true 0 0).map (·.2.2.2.unsubscribe) == some ["$share/g/up/a"])

end Broker

end Classic

end Transport

end UPProtocol
