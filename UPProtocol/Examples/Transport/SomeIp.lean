-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Transport.SomeIp

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Transport.SomeIp`

Relocated from `UPProtocol.Thm.Transport.SomeIp` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Transport

namespace SomeIp

-- Concrete inclusive-boundary guard for T10 (`eligibleAt D D = true`).
#guard eligibleAt 1500 1500 = true

#guard eligibleAt 1501 1500 = false

/-- The reconstructed answer held by an actual forward claim. -/
def correlation (s : Cache) (n : Nat) : Option Id := do
  let e ← byTenure s n
  let .forwardOffer m := e.phase | none
  return ← m.requestId

/-- FW4 retries the very same message under a second key. -/
def retried : Cache :=
  issue (issue {} request 1000 .indeterminate) request 1001 .accepted

/-- Both retry attempts recover the same UUID and can independently claim an answer. -/
theorem retry_claims :
    (attemptsFor retried request.id).length = 2 ∧
    let a := answer (answer retried 1050 (answerBytes 1)) 1051 (answerBytes 2)
    correlation a 0 = some request.id ∧ correlation a 1 = some request.id := by
  decide +kernel

/-- Cycle restart with lost sequence state admits session one for a different UUID. -/
def renewed : Message := { request with id := ⟨0x44C7000,0x8000000000000012⟩ }

/-- Identical wire bytes can legally claim two different generations after sequence loss. -/
theorem cycle_counterexample :
    let first := issue {} request 1000 .accepted
    let bs := answerBytes 1
    let claimed := answer first 1050 bs
    let released := (endOffer method claimed 0 1051 .accepted .accepted).2
    let after := restart method released 1099 false
    let later := issue after renewed 1100 .accepted
    request.id ≠ renewed.id ∧ correlation claimed 0 = some request.id ∧
      (live released.journal).isEmpty = true ∧
      correlation (answer later 1101 bs) later.next.pred = some renewed.id := by
  decide +kernel

/-- Settlement past the deadline makes one real offer, also when the FIFO is full. -/
theorem late_settlement :
    let a := (sendRequest (rpc 1) (runtime 1000) request .accepted 1501).2
    let b := (sendRequest (rpc 0) (runtime 1000) request .accepted 1501).2
    a.classic.fifo.length = 1 ∧ a.cache.outcomes = [(0,.accepted)] ∧
    b.cache.counts = [.timeoutFailed] ∧ b.cache.outcomes = [(0,.refused)] ∧
    tick method a 0 1502 = a ∧ tick method b 0 1502 = b := by decide +kernel

/-- The original deadline remains eligible across a connection change. -/
theorem reconnect_claim_tie :
    let tcp := { method with connections := true }
    let r5 := { runtime 1000 with ctx := { (runtime 1000).ctx with association := some 5 } }
    let d : Deployment := ⟨tcp,(rpc 1).service,declaredFor tcp,by decide,by decide⟩
    let a := (sendRequest d r5 request .accepted 1000).2.cache
    let s := lose a 5
    let w : Wire := { service := 3, resource := 7, client := 17, session := 1
                      major := 1, kind := 128 }
    let r := { runtime 1500 with ctx := { (runtime 1500).ctx with association := some 6 } }
    correlation (forward tcp s r w) 0 = some request.id ∧
      correlation (forward tcp s { r with now := 1501 } w) 0 = none := by decide +kernel

/-- Express affinity with an explicit conflicting bound is rejected by name. -/
theorem affinity_conflict :
    checkContract { method with affinity := true, connections := true, boundary := .bound 100 } =
      some (.boundaryConflict method.address) := by decide

/-- Invalid expiry codes name their own method scope. -/
theorem status_names_scope :
    checkContract { method with expiry := some 6 } = some (.status method.address) ∧
    checkContract { method with address := ⟨"service",3,1,1,5⟩, expiry := some 6 } =
      some (.status ⟨"service",3,1,1,5⟩) := by decide

section CommstatusStage5Guards

private def aliasContract : Contract :=
  { method with
    codes := [(0x22, .failedPrecondition), (0x21, .failedPrecondition)]
    outboundCodes := [(.failedPrecondition, 0x21)] }

-- Inbound-only alias 0x22 listed first does NOT hijack outbound encoding (picks designated 0x21).
#guard checkContract aliasContract == none

#guard encodeCode aliasContract .failedPrecondition == 0x21

#guard decodeCode aliasContract 0x21 == .failedPrecondition

#guard decodeCode aliasContract 0x22 == .failedPrecondition

-- Inbound-only alias with no designated outbound code falls back to default E_NOT_OK (0x01).
#guard encodeCode { method with codes := [(0x22, .failedPrecondition)] } .failedPrecondition == 1

-- Duplicate outbound designations for one UCode are rejected at setup.
#guard checkContract { method with
    outboundCodes := [(.failedPrecondition, 0x21), (.failedPrecondition, 0x22)] } ==
  some (.status method.address)

-- Outbound override for Ok or out-of-range wire code is rejected at setup.
#guard checkContract { method with outboundCodes := [(.ok, 0x21)] } ==
  some (.status method.address)

#guard checkContract { method with outboundCodes := [(.internal, 0x01)] } ==
  some (.status method.address)

#guard checkContract { method with outboundCodes := [(.internal, 0x40)] } ==
  some (.status method.address)

-- Many-to-one outbound projection is permitted.
#guard checkContract { method with
    outboundCodes := [(.failedPrecondition, 0x21), (.internal, 0x21)] } == none

-- Designated outbound code for Unavailable takes precedence over legacyReady (E_NOT_READY 0x04).
#guard encodeCode { method with legacyReady := true, outboundCodes := [(.unavailable, 0x25)] }
    .unavailable == 0x25

#guard encodeCode { method with legacyReady := true } .unavailable == 4

end CommstatusStage5Guards

section FramingStage5Guards

-- 8-byte and 12-byte partial headers with Length < 8 are discarded even when `more = true`.
#guard inbound method (runtime 1000).ctx [0,3,0,7,0,0,0,7] true == .discarded

#guard inbound method (runtime 1000).ctx [0,3,0,7,0,0,0,0,0,17,0,1] true == .discarded

-- 8-byte partial header with Length = 8 is still withheld when `more = true`, discarded if false.
#guard inbound method (runtime 1000).ctx [0,3,0,7,0,0,0,8] true == .withheld

#guard inbound method (runtime 1000).ctx [0,3,0,7,0,0,0,8] false == .discarded

-- 17-byte overlong frame (Length = 8 expects 16 bytes) is discarded even when `more = true`.
#guard inbound method (runtime 1000).ctx ((answerBytes 1) ++ [99]) true == .discarded

-- 16-byte truncated frame (Length = 12 expects 20 bytes) is withheld when `more = true`.
#guard inbound method (runtime 1000).ctx ((answerBytes 1).set 7 12) true == .withheld

#guard inbound method (runtime 1000).ctx ((answerBytes 1).set 7 12) false == .discarded

end FramingStage5Guards

section ReverseRow7AndRow4Guards

private def udpStock : Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }

private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0

#guard let c := { method with boundary := Boundary.bound 100 }
       let opened := activate (reserve c {} (runtime 1000) udpStock .accepted) 0
       let done := release opened 0 1001
       let delayed := reserve method done (runtime 1101) udpStock .accepted
       let later := reserve method delayed (runtime 1102) udpStock .accepted
       delayed.pending.isEmpty && delayed.counts.head? == some .repeated &&
         later.pending.length == 1

private def udpReq : Message :=
  ((byTenure udpActive 0).map (·.draft.request)).getD request

private def udpResp : Message :=
  reply udpReq ⟨0x44C7000, 0x8000000000000012⟩ .ok

private def udpRespExpired : Message :=
  { udpResp with id := ⟨0x3847000, 0x8000000000000013⟩, ttl := some 500 }

private def udpClientEp : Endpoint := ⟨"client", 30501⟩

private def otherEp : Endpoint := ⟨"client", 30599⟩

private def errOf {α : Type} : Except UCode α → Option UCode
  | .error e => some e
  | .ok _ => none

-- Connectionless reverse entry (`connection = none`) refused at row 7 on unreachable endpoint.
#guard ((byTenure udpActive 0).bind (·.draft.connection)) == none

#guard errOf (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).1 ==
  some .unavailable

#guard (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).2.journal ==
  udpActive.journal

#guard (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).2.counts ==
  [.responseRefused]

-- Reachable endpoint (or unrelated unreachable endpoint) proceeds to transfer.
#guard (reverseClaim method udpActive (runtime 1100) udpResp []).1.toOption.isSome

#guard (reverseClaim method udpActive (runtime 1100) udpResp [otherEp]).1.toOption.isSome

-- Row 5 (DeadlineExceeded) precedes row 7 (Unavailable) on an expired matchable response.
#guard errOf (reverseClaim method udpActive (runtime 1450) udpRespExpired [udpClientEp]).1 ==
  some .deadlineExceeded

-- Stage 5 dsn~up-transport-someip-results~4 row 4: noncanonical commstatus (17, -1) -> OutOfRange,
-- beating row 5/7, while row 3 (NotFound) still precedes row 4 (even if entry expired).
#guard errOf (reverseClaim method udpActive (runtime 1450)
    { udpRespExpired with status := some (17 : Int32) } [udpClientEp]).1 == some .outOfRange

#guard errOf (reverseClaim method udpActive (runtime 1100)
    { udpResp with status := some (-1 : Int32) } []).1 == some .outOfRange

#guard errOf (reverseClaim method {} (runtime 1100)
    { udpResp with status := some (17 : Int32) } []).1 == some .notFound

#guard errOf (reverseClaim method udpActive (runtime 1600)
    { udpResp with status := some (17 : Int32) } [udpClientEp]).1 == some .notFound

end ReverseRow7AndRow4Guards

section PublishSelectionGuards

private def epA1 : Endpoint := ⟨"10.0.0.1", 30501⟩

private def epA2 : Endpoint := ⟨"10.0.0.2", 30502⟩

private def epB1 : Endpoint := ⟨"10.0.1.1", 30503⟩

private def pubAddr : Uri := ⟨"service", 3, 1, 1, 0x8001⟩

private def pubMsg (sink : Option Uri) : Message :=
  { source := pubAddr, sink, kind := .publish, priority := .cs1, ttl := some 500
    id := ⟨0x3E87000, 0x8000000000000021⟩ }

private def pubCfg : Contract :=
  { method with
    kind := .publish, address := pubAddr
    publishEndpoints := [("zonea", [epA1, epA2]), ("emptyzone", [])] }

-- Mapped Publish sink preserves endpoint selection even when no subscriber is present (no row 7).
#guard ((sendEventCtx pubCfg {} { runtime 1000 with offered := false }
    (pubMsg (some (authorityOnly "zonea"))) []).toOption.map (·.2.1)) ==
  some (.selected "zonea" [epA1, epA2])

#guard (DeliveryContext.selected "zonea" [epA1, epA2]).selectedSubscribers [epA1, epB1] == [epA1]

#guard (DeliveryContext.selected "zonea" [epA1, epA2]).selectedSubscribers [] == []

-- Unmapped authority or empty endpoint list fails at row 4 with OutOfRange.
#guard errOf (sendEventCtx pubCfg {} (runtime 1000) (pubMsg (some (authorityOnly "zoneb"))) []) ==
  some .outOfRange

#guard errOf (sendEventCtx pubCfg {} (runtime 1000)
    (pubMsg (some (authorityOnly "emptyzone"))) []) ==
  some .outOfRange

-- Duplicate authority mappings in publishEndpoints are rejected at setup.
#guard checkContract { pubCfg with
    publishEndpoints := [("zonea", [epA1]), ("zonea", [epA2])] } == some (.address pubAddr)

-- Sinkless Publish continues to return unrestricted `.fanout`.
#guard ((sendEventCtx pubCfg {} (runtime 1000) (pubMsg none) []).toOption.map (·.2.1)) ==
  some .fanout

end PublishSelectionGuards

/-- `dsn~up-transport-someip-fw5-response-offered~1`: when a valid answer arrives via `ingest`
for an open forward entry and uProtocol pull delivery has free capacity, the mandatory FW5 first
offer delivers the reconstructed response and releases the entry under FW7 in one step. -/
theorem fw5_ingest_first_offer_delivers :
    let openCache := issue {} request 1000 .accepted
    let s := (rpc 1 openCache).service
    let out := ingest method s (runtime 1050) (answerBytes 1)
    out.classic.fifo.length = 1 ∧
      byTenure out.cache 0 = none ∧
      out.cache.counts = [] := by
  decide +kernel

/-- T03 (`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`): retained forward answers are
driven on the active `ingest` + `tick` clock path without manual `offer` calls. Exercises issue at
1000 (deadline 1500), interval 10, full queue at 1460, no early/duplicate/backdated offers,
drain at 1489 delivering at 1490, last due attempt at equality 1500, and single
`.answerNotDelivered` loss past `D` (1501), plus clearing `reoffers` on FW7, FW9, FW10, and
`restart`. -/
theorem ingest_tick_reoffers :
    let openC := issue {} request 1000 .accepted
    let s0 : Service := { (rpc 0 openC).service with offerSchedule := { interval := 10 } }
    let s1460 := ingest method s0 (runtime 1460) (answerBytes 1)
    let sEarly := tick method { s1460 with bound := 1 } 0 1469
    let s1470 := tick method s1460 0 1470
    let s1470Dup := tick method { s1470 with bound := 1 } 0 1470
    let sSkip := tick method s1460 0 1485
    let s1480 := tick method s1470 0 1480
    let sFreed1489 := tick method { s1480 with bound := 1 } 0 1489
    let s1490Ok := tick method sFreed1489 0 1490
    let s1490Full := tick method s1480 0 1490
    let s1500Ok := tick method { s1490Full with bound := 1 } 0 1500
    let s1500Full := tick method s1490Full 0 1500
    let s1501 := tick method s1500Full 0 1501
    let sIndet := ingest method { s0 with mechanism := .leg .indeterminate }
      (runtime 1460) (answerBytes 1)
    let afterRestart := restart method s1460.cache 1465 false
    -- Refusal at 1460 retains answer and schedules 1470 with zero counts.
    s1460.classic.fifo.length = 0 ∧ s1460.cache.reoffers.lookup 0 = some 1470 ∧
      s1460.cache.counts = [] ∧
    -- No early offer at 1469 even if capacity is freed.
    sEarly.classic.fifo.length = 0 ∧ sEarly.cache.reoffers.lookup 0 = some 1470 ∧
    -- Refusal at 1470 advances due to 1480; duplicate tick at 1470 does not re-offer.
    s1470.cache.reoffers.lookup 0 = some 1480 ∧ s1470Dup.classic.fifo.length = 0 ∧
    -- Never backdates: jumping from 1460 to 1485 schedules 1495, not 1480.
    sSkip.cache.reoffers.lookup 0 = some 1495 ∧
    -- Drain at 1489 waits until due at 1490, then delivers, releases, and clears reoffers.
    sFreed1489.classic.fifo.length = 0 ∧
      s1490Ok.classic.fifo.length = 1 ∧ byTenure s1490Ok.cache 0 = none ∧
      s1490Ok.cache.reoffers.lookup 0 = none ∧ s1490Ok.cache.counts = [] ∧
      tick method s1490Ok 0 1500 = s1490Ok ∧ tick method s1490Ok 0 1501 = s1490Ok ∧
    -- Last due attempt at deadline equality (1500) succeeds when capacity frees at 1500.
    s1500Ok.classic.fifo.length = 1 ∧ byTenure s1500Ok.cache 0 = none ∧
      s1500Ok.cache.reoffers.lookup 0 = none ∧ s1500Ok.cache.counts = [] ∧
    -- Permanent refusal past D (1501) counts exactly one loss and clears reoffers.
    s1500Full.cache.counts = [] ∧ byTenure s1501.cache 0 = none ∧
      s1501.cache.reoffers.lookup 0 = none ∧ s1501.cache.counts = [.answerNotDelivered] ∧
      tick method s1501 0 1502 = s1501 ∧
    -- FW9 indeterminate and restart both clear reoffers.
    sIndet.cache.reoffers = [] ∧ sIndet.cache.counts = [.uncertain] ∧
      afterRestart.reoffers = [] := by
  decide +kernel

section ForwardScheduleAndLifecycleGuards

private def openFwd : Cache := issue {} request 1000 .accepted

private def ansWire : Wire := (parse (answerBytes 1)).getD
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0x80 }

-- The driver takes its re-offer times from the service's documented schedule. The four
-- timelines below leave `offerSchedule` unset, so they run on the documented 10 ms default.
#guard (rpc 0 openFwd).service.offerSchedule.interval == 10

-- FW5 first offer with free pull capacity delivers and releases immediately at [1050].
private def drvImmediate := driveForwardAnswer method (rpc 1 openFwd).service
  (runtime 1050) ansWire

#guard drvImmediate.2 == [1050]

#guard drvImmediate.1.classic.fifo.length == 1

#guard byTenure drvImmediate.1.cache 0 == none

#guard drvImmediate.1.cache.counts == []

-- FW8 re-offer recovers when pull frees at 1490 (retries 1470, 1480, 1490; stops before 1500).
private def drvRecover := driveForwardAnswer method (rpc 0 openFwd).service
  (runtime 1470) ansWire (fun t sv => if t == 1490 then { sv with bound := 1 } else sv)

#guard drvRecover.2 == [1470, 1480, 1490]

#guard drvRecover.1.classic.fifo.length == 1

#guard byTenure drvRecover.1.cache 0 == none

#guard drvRecover.1.cache.counts == []

-- FW8 retries through deadline 1500 with zero FW8 counts, then FW10 expires once at 1501.
private def drvExpire := driveForwardAnswer method (rpc 0 openFwd).service
  (runtime 1470) ansWire

#guard drvExpire.2 == [1470, 1480, 1490, 1500, 1501]

#guard byTenure drvExpire.1.cache 0 == none

#guard drvExpire.1.cache.counts == [.answerNotDelivered]

-- FW9 indeterminate leg terminates on first offer with [.uncertain] and zero retries.
private def drvIndet := driveForwardAnswer method
  { (rpc 1 openFwd).service with mechanism := .leg .indeterminate } (runtime 1050) ansWire

#guard drvIndet.2 == [1050]

#guard byTenure drvIndet.1.cache 0 == none

#guard drvIndet.1.cache.counts == [.uncertain]

-- A replay follows the service's own documented schedule. The answer is
-- refused at 1470 (deadline 1500). `freeAt` frees pull capacity for one attempt only and
-- `freeFrom` keeps it free from a given time on.
private def svcEvery (ms : Nat) : Service :=
  { (rpc 0 openFwd).service with offerSchedule := { interval := ms } }

private def freeAt (open_ : Nat) : Nat → Service → Service :=
  fun t sv => if t = open_ then { sv with bound := 1 } else sv

private def freeFrom (open_ : Nat) : Nat → Service → Service :=
  fun t sv => if open_ ≤ t then { sv with bound := 1 } else sv

-- Documented 10 ms default: next due at 1480, so 1475 is never attempted and FW10 expires the
-- claim once at 1501.
private def drvDefaultMiss := driveForwardAnswer method (rpc 0 openFwd).service
  (runtime 1470) ansWire (freeAt 1475)

#guard drvDefaultMiss.2 == [1470, 1480, 1490, 1500, 1501]

#guard drvDefaultMiss.1.classic.fifo.length == 0

#guard byTenure drvDefaultMiss.1.cache 0 == none

#guard drvDefaultMiss.1.cache.counts == [.answerNotDelivered]

-- Capacity that stays free from 1475 is used at the first documented due time, 1480.
private def drvDefaultWait := driveForwardAnswer method (rpc 0 openFwd).service
  (runtime 1470) ansWire (freeFrom 1475)

#guard drvDefaultWait.2 == [1470, 1480]

#guard drvDefaultWait.1.classic.fifo.length == 1

#guard drvDefaultWait.1.cache.counts == []

-- A service that documents 5 ms is due at 1475 and delivers there.
private def drvFive := driveForwardAnswer method (svcEvery 5) (runtime 1470) ansWire (freeAt 1475)

#guard drvFive.2 == [1470, 1475]

#guard drvFive.1.classic.fifo.length == 1

#guard byTenure drvFive.1.cache 0 == none

#guard drvFive.1.cache.counts == []

-- Other documented intervals: 5 ms and 7 ms run to FW10 on their own due times, an interval of
-- zero is normalized to 1 ms, and an explicit 10 ms equals the default.
#guard (driveForwardAnswer method (svcEvery 5) (runtime 1470) ansWire).2 ==
  [1470, 1475, 1480, 1485, 1490, 1495, 1500, 1501]

#guard (driveForwardAnswer method (svcEvery 7) (runtime 1470) ansWire).2 ==
  [1470, 1477, 1484, 1491, 1498, 1501]

#guard (driveForwardAnswer method (svcEvery 0) (runtime 1497) ansWire).2 ==
  [1497, 1498, 1499, 1500, 1501]

#guard driveForwardAnswer method (svcEvery 10) (runtime 1470) ansWire == drvExpire

/-- (`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`,
`dsn~up-transport-someip-fw8-answer-retained~1`): `driveForwardAnswer` replays a retained answer on
the service's own documented schedule, in step with the due time that `tick` stores. The answer
is refused at 1470 with deadline 1500 and pull capacity is free for the 1475 attempt only. The
documented 10 ms default is next due at 1480, never attempts 1475 and counts one loss at 1501. A
service that documents 5 ms is due at 1475 and delivers the retained answer there. A refused
re-offer changes neither the retained answer nor the original deadline. -/
theorem drive_forward_answer_service_schedule :
    let s10 := (rpc 0 openFwd).service
    let s5 : Service := { s10 with offerSchedule := { interval := 5 } }
    let free : Nat → Service → Service :=
      fun t sv => if t = 1475 then { sv with bound := 1 } else sv
    let held10 := receiveAnswer method s10 (runtime 1470) ansWire
    let held5 := receiveAnswer method s5 (runtime 1470) ansWire
    let d10 := driveForwardAnswer method s10 (runtime 1470) ansWire free
    let d5 := driveForwardAnswer method s5 (runtime 1470) ansWire free
    -- Default 10 ms: the stored due time is 1480 and `tick` makes no offer at 1475.
    s10.offerSchedule.interval = 10 ∧ held10.cache.reoffers.lookup 0 = some 1480 ∧
      (tick method { held10 with bound := 1 } 0 1475).classic.fifo.length = 0 ∧
    -- The replay agrees: 1475 is skipped, FW8 retries run to 1500 and FW10 counts once at 1501.
    d10.2 = [1470, 1480, 1490, 1500, 1501] ∧ d10.1.classic.fifo.length = 0 ∧
      byTenure d10.1.cache 0 = none ∧ d10.1.cache.counts = [.answerNotDelivered] ∧
    -- Documented 5 ms: the stored due time is 1475 and `tick` delivers there.
    held5.cache.reoffers.lookup 0 = some 1475 ∧
      (tick method { held5 with bound := 1 } 0 1475).classic.fifo.length = 1 ∧
    -- The replay agrees and delivers exactly the retained answer at 1475 without a count.
    d5.2 = [1470, 1475] ∧ byTenure d5.1.cache 0 = none ∧ d5.1.cache.counts = [] ∧
      correlation held5.cache 0 = some request.id ∧
      d5.1.classic.fifo.map (·.map Phase.forwardOffer) =
        [(byTenure held5.cache 0).map (·.phase)] ∧
    -- A refused re-offer keeps the whole entry: same answer, same original deadline.
    byTenure (offer method held10 0 1480).cache 0 = byTenure held10.cache 0 ∧
      (byTenure held10.cache 0).map (·.deadline) = some 1500 := by
  decide +kernel

-- Stage 5 dsn~up-transport-someip-entry-lifecycles~3: release restores cache capacity even while
-- retaining an exclusion record in `releases`.
private def cap1Open : Cache := { openFwd with capacity := 1 }

private def cap1Released : Cache := release cap1Open 0 1100

#guard full cap1Open == true

#guard full cap1Released == false

#guard cap1Released.releases.length == 1

end ForwardScheduleAndLifecycleGuards

section DeliveryAcceptanceStage5Guards

private def pushPat : Classic.Pattern := { source := pubAddr }

private def pushReg : Classic.Registration := ⟨pushPat, 1⟩

private def pushBase : Service :=
  let c0 : Classic.Service := { config := { mapping := .zenoh, push := true } }
  { classic := (Classic.register c0 pushReg).2, mechanism := .push, bound := 4 }

private def invMsg (ttl : Option Nat) (nonce : UInt64) : Message :=
  { source := pubAddr, kind := .publish, priority := .cs1, ttl, id := ⟨0x3E87000, nonce⟩ }

-- Two concurrent in-callback callers [0, 1] wait for non-caller 2, then complete when 2 returns.
private def multiRunning : Service :=
  let (_, s1) := deliver pushBase (invMsg (some 100) 0x8000000000000001) 1000
  let (_, s2) := deliver s1 (invMsg (some 100) 0x8000000000000002) 1000
  let (_, s3) := deliver s2 (invMsg (some 100) 0x8000000000000003) 1000
  let (_, r1) := dispatchPush s3 1000
  let (_, r2) := dispatchPush r1 1000
  (dispatchPush r2 1000).2

#guard (unregisterPushMany multiRunning pushReg [0, 1]).1 == none

#guard (unregisterPushMany (returnedPush multiRunning 2) pushReg [0, 1]).1 == some .ok

-- Owed invocation (ttl = 10) runs at t = 1010 and discharges at t = 1011, unblocking unregister.
private def owedTtl10 : Service := (deliver pushBase (invMsg (some 10) 0x8000000000000004) 1000).2

#guard (dispatchPush owedTtl10 1010).1.isSome

#guard (dispatchPush owedTtl10 1011).1 == none

#guard (unregisterPush (dispatchPush owedTtl10 1011).2 pushReg none).1 == some .ok

-- Owed invocation with ttl = 0 never expires and is never discharged at dispatch.
private def owedTtl0 : Service := (deliver pushBase (invMsg (some 0) 0x8000000000000005) 1000).2

#guard (dispatchPush owedTtl0 999999).1.isSome

private def twoRun : Service := returnedPush multiRunning 2

/-- First history. Caller 0 waits, caller 1 removes the registration, then returns.
A new outside call sees no registration, even though caller 0 is still running. -/
theorem sequential_unregister_push :
    let u0 := unregisterPush twoRun pushReg (some 0)
    let u1 := unregisterPush u0.2 pushReg (some 1)
    let after1 := returnedPush u1.2 1
    u0.1 = none ∧ 0 ∈ u0.2.classic.unregistering ∧
      u1.1 = some .ok ∧ pushReg ∉ u1.2.classic.listeners ∧
      (unregisterPush u1.2 pushReg (some 0)).1 = some .notFound ∧
      1 ∉ after1.classic.unregistering ∧ 0 ∈ after1.classic.unregistering ∧
      unregisterPush after1 pushReg none = (some .notFound,after1) := by decide +kernel

/-- Second history. Caller 1 returns without requesting removal. The outside caller
starts while marked caller 0 is running, then resumes its original token after 0 returns. -/
theorem outside_unregister_push :
    let u0 := unregisterPush twoRun pushReg (some 0)
    let after1 := returnedPush u0.2 1
    let out := startUnregisterPush after1 pushReg none
    let after0 := returnedPush out.2 0
    u0.1 = none ∧ 0 ∈ after1.classic.unregistering ∧
      (unregisterPush after1 pushReg none).1 = none ∧
      0 ∉ after0.classic.unregistering ∧
      let p : Classic.PendingUnregister := ⟨pushReg,0,none⟩
      out.1 = .waiting p ∧ (resumeUnregisterPush after0 p).1 = .done .ok := by decide +kernel

/-- Third history. Both inside callers wait with their marks and the same push obligation.
It runs at equality and blocks completion until return, or is discharged after expiry. -/
theorem owed_unregister_push :
    let queued := (deliver twoRun (invMsg (some 100) 0x8000000000000013) 1000).2
    let ow0 := startUnregisterPush queued pushReg (some 0)
    let ow1 := startUnregisterPush ow0.2 pushReg (some 1)
    let started := dispatchPush ow1.2 1100
    let expired := dispatchPush ow1.2 1101
    ow0.2.classic.owed.length = 1 ∧ ow1.2.classic.owed = ow0.2.classic.owed ∧
      0 ∈ ow1.2.classic.unregistering ∧ 1 ∈ ow1.2.classic.unregistering ∧
      let p : Classic.PendingUnregister := ⟨pushReg,0,some 0⟩
      let q : Classic.PendingUnregister := ⟨pushReg,0,some 1⟩
      ow0.1 = .waiting p ∧ ow1.1 = .waiting q ∧
      resumeUnregisterPush ow1.2 p = (.waiting p,ow1.2) ∧
      (started.1.map (·.number)) = some 3 ∧
      (resumeUnregisterPush started.2 p).1 = .waiting p ∧
      (resumeUnregisterPush (returnedPush started.2 3) p).1 = .done .ok ∧
      expired.1 = none ∧ (resumeUnregisterPush expired.2 q).1 = .done .ok := by decide +kernel

private def resumeAfterRemoval (origin : Option Nat) (replaceListener : Bool) : Bool := Id.run do
  let (.waiting p,a) := startUnregisterPush twoRun pushReg origin | return false
  let (.waiting _,b) := startUnregisterPush a pushReg (some 0) | return false
  let (.done .ok,c) := startUnregisterPush b pushReg (some 1) | return false
  let d := if replaceListener then
      let reg := (Classic.register c.classic pushReg).2
      (deliver { c with classic := reg } (invMsg (some 100) 0x8000000000000023) 1000).2
    else c
  let drained := returnedPush (returnedPush d 1) 0
  let expected := if origin.isNone then Classic.UnregisterResult.waiting p else .done .notFound
  return p.caller == origin && resumeUnregisterPush d p == (expected,d) &&
    resumeUnregisterPush drained p == (.done .notFound,drained) &&
    (drained.classic.listeners.contains pushReg == replaceListener) &&
    (dispatchPush drained 1000).1.isSome == replaceListener

#guard [none,some 0].all fun caller => [false,true].all (resumeAfterRemoval caller)

#guard (startUnregisterPushMany multiRunning pushReg [0,1,1,77]).2.classic.unregistering.length == 2

#guard Id.run do
  let (.waiting p,s) := startUnregisterPush owedTtl0 pushReg (some 0) | return false
  let (_,t) := dispatchPush s 999999
  return p.caller.isNone && resumeUnregisterPush t p == (.waiting p,t) &&
    (resumeUnregisterPush (returnedPush t 0) p).1 == .done .ok

/-- Both inside and outside continuations survive removal with or without a replacement. -/
theorem push_replacement_survives :
    resumeAfterRemoval (some 0) true = true ∧ resumeAfterRemoval none true = true ∧
    resumeAfterRemoval (some 0) false = true ∧ resumeAfterRemoval none false = true := by
  decide +kernel

end DeliveryAcceptanceStage5Guards

section ScopeTraces

private def connected (c : Contract) (n t : Nat) : Runtime :=
  { runtime t with ctx := { (runtime t).ctx with server := c.server, association := some n } }

private def tcp : Contract := { method with connections := true }

private def timed : Contract := { tcp with boundary := .bound 100 }

private def boundPeer : Contract :=
  { timed with server := ⟨"peer",30500⟩, boundary := .bound 40 }

private def cyclePeer : Contract := { tcp with server := ⟨"other",30500⟩ }

private def aff : Contract := { tcp with affinity := true, boundary := .association }

private def sendOn (c : Contract) (s : Cache) (n t : Nat) : Option (UCode × Service) := do
  let d ← (deploy c (rpc 4 s).service (declaredFor c)).toOption
  return sendRequest d (connected c n t) request .accepted t

private def sent (c : Contract) (s : Cache) (n t : Nat) : Option Cache := do
  let (.ok,a) ← sendOn c s n t | none
  return a.cache

private def afterLoss (c : Contract) (n t : Nat) : Option Service := do
  let cache ← sent c {} 5 1000
  return ingest c (rpc 1 (lose cache 5)).service (connected c n t) (answerBytes 1)

private def deliveredOnce (c : Contract) (n : Nat) : Bool :=
  (afterLoss c n 1500).any fun s =>
    s.classic.fifo.length == 1 && s.cache.counts.isEmpty && (byTenure s.cache 0).isNone &&
    (ingest c s (connected c n 1500) (answerBytes 1)).cache.counts == [.unmatched]

private def noClaim (c : Contract) (n t : Nat) : Bool :=
  (afterLoss c n t).any fun s => s.cache.counts == [.unmatched] && s.classic.fifo.isEmpty &&
    (byTenure s.cache 0).any (·.phase == .openCall)

#guard [tcp,timed].all fun c => [5,6].all fun n => deliveredOnce c n && noClaim c n 1501

#guard [5,6].all fun n => noClaim aff n 1500 && noClaim aff n 1501

#guard (sent timed {} 5 1000).any fun s =>
  let lost := lose s 5
  let bad := (answerBytes 1).set 3 8
  let out := ingest timed (rpc 1 lost).service (connected timed 5 1500) bad
  out.cache.counts == [.mismatched] && out.cache.journal == lost.journal

/-- A queued answer on the lost connection reaches FW7 at equality under both continuing
policies. Even a new connection cannot recover an ended affinity association. -/
theorem loss_deadline_paths :
    deliveredOnce tcp 5 = true ∧ deliveredOnce timed 5 = true ∧
    noClaim aff 5 1500 = true ∧ noClaim aff 6 1500 = true := by decide +kernel

private def restartTrace (first second via : Contract) (keep : Bool) : Bool :=
  ((sent first {} 5 1000).bind (sent second · 6 1000)).any fun s =>
    let a := restart via s 1010 keep
    let b := restart method a 1020 keep
    let result := fun cache t => (sendOn timed cache 7 t).map Prod.fst
    (live s.journal).length == 2 && (live a.journal).isEmpty &&
      result a 1011 == some .resourceExhausted && result a 1110 == some .resourceExhausted &&
      result b 1110 == some .resourceExhausted && result b 1111 == some .ok &&
      (sent cyclePeer a 8 1011).isSome

#guard [true,false].all fun keep => [timed,cyclePeer].all fun via =>
  restartTrace timed cyclePeer via keep && restartTrace cyclePeer timed via keep

#guard ((sent timed {} 5 1000).bind (sent boundPeer · 6 1000)).any fun s =>
  let a := restart method s 1010 false
  (sendOn boundPeer a 8 1050).map Prod.fst == some .resourceExhausted &&
    (sent boundPeer a 8 1051).isSome &&
    (sendOn timed a 7 1110).map Prod.fst == some .resourceExhausted &&
    (sent timed a 7 1111).isSome

#guard (sent timed {} 5 1000).any fun s =>
  let a := restart method (release s 0 1005) 1010 false
  let k := Key.outgoing (scope timed (runtime 1000).ctx 17) 1
  a.releases == [(k,1005,.bound 100)] &&
    (sendOn tcp a 7 1105).map Prod.fst == some .resourceExhausted &&
    (sent timed a 7 1106).isSome

/-- Exercise actual deployments in both orders and restart through the other contract. -/
theorem mixed_restart :
    restartTrace timed cyclePeer cyclePeer false = true ∧
    restartTrace cyclePeer timed timed true = true := by decide +kernel

private def bounded : Contract := { method with boundary := .bound 100 }

private def lateTrace (c : Contract) (keep : Bool) (result : Transfer) : Bool := Id.run do
  let .ok d := deploy c (rpc 4).service (declaredFor c) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let reply := ingest c { d.service with cache := activate p q.tenure true }
    (runtime 1003) (answerBytes 1)
  let s := reply.cache
  let a := restart c s 1010 keep
  let .ok retry := deploy c (rpc 4 a).service (declaredFor c) | return false
  let .error .resourceExhausted := prepare retry (runtime 1104) renewed | return false
  let .error .unavailable := prepare retry { runtime 1104 with offered := false } renewed
    | return false
  let (code,b) := settle c a q.tenure 1105 result .accepted
  let .ok after := deploy c (rpc 4 b).service (declaredFor c) | return false
  let .ok (next,u) := prepare after (runtime 1106) renewed | return false
  let sc := scope c (runtime 1000).ctx 17
  return q.key == .outgoing sc 1 && reply.classic.fifo.length == 1 &&
    (byTenure s q.tenure).isNone && s.releases == [(q.key,1003,c.reuse)] &&
    a.releases == s.releases && a.quarantine.isEmpty && assignedUnsettled a q.key &&
    row6Blocked c a q.key 1103 == (c.reuse == .bound 100) && !row6Blocked c a q.key 1104 &&
    code == result.code && b.assignments.isEmpty && b.cursor == [(sc,1)] &&
    b.releases == s.releases && b.journal.isEmpty && b.due.isEmpty &&
    next.key == .outgoing sc 2 && next.tenure != q.tenure &&
    (settle c u q.tenure 1107 .accepted .accepted).2 == u

/-- FW7 release before settlement survives both sequence choices. After the actual release
window passes, assignment alone bars reuse. Each consuming result advances exactly once. -/
theorem restart_after_early_release :
    ([method,bounded].all fun c => [true,false].all fun keep =>
      lateTrace c keep .accepted && lateTrace c keep .indeterminate) = true := by
  decide +kernel

#guard [method,bounded].all fun c => [true,false].all fun keep =>
  lateTrace c keep .accepted && lateTrace c keep .indeterminate

private def privateTrace (keep : Bool) : Bool := Id.run do
  let .ok d := deploy bounded (rpc 4).service (declaredFor bounded) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let a := restart bounded p 1010 keep
  let .ok retry := deploy bounded (rpc 4 a).service (declaredFor bounded) | return false
  let .error .resourceExhausted := prepare retry (runtime 1011) request | return false
  let (_,b) := settle bounded a q.tenure 1011 .refused .accepted
  let .ok after := deploy bounded (rpc 4 b).service (declaredFor bounded) | return false
  let .ok (x,_) := prepare after (runtime 1011) request | return false
  let .ok (y,_) := prepare after (runtime 1110) renewed | return false
  return a.assignments == [q] && a.pending == [q] && !row6Blocked bounded a q.key 1011 &&
    a.quarantine.isEmpty && b.quarantine.isEmpty && b.releases.isEmpty &&
    b.assignments.isEmpty && b.pending.isEmpty && b.cursor.isEmpty && b.journal.isEmpty &&
    b.due.isEmpty && (settle bounded b q.tenure 1501 .accepted .accepted).2 == b &&
    x.key == q.key && x.tenure != q.tenure && y.key == q.key && y.tenure != q.tenure

/-- A private preparation serializes assignment until refusal without starting any timer. -/
theorem restart_private_refusal : privateTrace true = true ∧ privateTrace false = true := by
  decide +kernel

#guard privateTrace true && privateTrace false

private def privateCompletion (keep : Bool) (result : Transfer) : Bool := Id.run do
  let .ok d := deploy bounded (rpc 4).service (declaredFor bounded) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let sc := scope bounded (runtime 1000).ctx 17
  let a := restart bounded p 1010 keep
  let service := { d.service with cache := a }
  let (code,b) := settleRequest bounded service q.tenure 1011 result .accepted
  let delivered := ingest bounded b (runtime 1012) (answerBytes 1)
  -- Independent branch from the same settlement, with no reply until after state loss.
  let c := restart bounded b.cache 1099 false
  let .ok retry := deploy bounded { b with cache := c } (declaredFor bounded) | return false
  let .error .resourceExhausted := prepare retry (runtime 1100) renewed | return false
  let (.resourceExhausted,refused) := sendRequest retry (runtime 1100) renewed .accepted 1100
    | return false
  let stale := ingest bounded refused (runtime 1101) (answerBytes 1)
  let .ok after := deploy bounded stale (declaredFor bounded) | return false
  let .error .resourceExhausted := prepare after (runtime 1199) renewed | return false
  let .ok (z,_) := prepare after (runtime 1200) renewed | return false
  return q.key == .outgoing sc 1 && q.wire.client == 17 && q.wire.session == 1 &&
    a.pending == [q] && a.assignments == [q] && a.journal.isEmpty && a.quarantine.isEmpty &&
    (ingest bounded service (runtime 1010) (answerBytes 1)).cache.counts == [.unmatched] &&
    code == result.code && b.cache.assignments.isEmpty && b.cache.pending.isEmpty &&
    b.cache.cursor == [(sc,1)] && b.cache.releases.isEmpty && b.cache.quarantine.isEmpty &&
    byTenure b.cache q.tenure == some ⟨q,1500,.openCall⟩ &&
    (settleRequest bounded b q.tenure 1012 .indeterminate .accepted).2 == b &&
    delivered.classic.fifo.map (fun i => i.bind Message.requestId) == [some request.id] &&
    delivered.cache.releases == [(q.key,1012,.bound 100)] && delivered.cache.counts.isEmpty &&
    (settleRequest bounded delivered q.tenure 1013 .accepted .accepted).2 == delivered &&
    candidate c sc == 1 && c.quarantine == [(sc,1199)] && refused.cache == c &&
    stale.classic.fifo.isEmpty && stale.cache.counts == [.unmatched] &&
    request.id != renewed.id && z.key == q.key && z.wire == q.wire && z.tenure != q.tenure

/-- A private handover can still succeed after restart. Its answer either reaches the original
UUID or, after another restart, is unmatched. Reuse is refused through 1199 and works at 1200. -/
theorem restart_private_no_alias :
    ([true,false].all fun keep =>
      privateCompletion keep .accepted && privateCompletion keep .indeterminate) = true := by
  decide +kernel

private def overduePrivate (keep : Bool) (result : Transfer) : Bool := Id.run do
  let .ok d := deploy bounded (rpc 4).service (declaredFor bounded) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let a := restart bounded p 1010 keep
  let active := activate a q.tenure true
  let finish := fun s => settleRequest bounded { d.service with cache := s }
    q.tenure 1501 result .accepted
  let expiresOnce := fun start =>
    let (code,b) := finish start
    code == result.code && b.cache.releases == [(q.key,1501,.bound 100)] &&
    (byTenure b.cache q.tenure).isNone && b.cache.pending.isEmpty &&
    b.cache.assignments.isEmpty && b.cache.due.isEmpty &&
    b.cache.timeouts.map (·.requestId) == [some request.id] &&
    b.cache.outcomes == [(q.tenure,.accepted)] && b.classic.fifo == b.cache.timeouts.map some &&
    (settleRequest bounded b q.tenure 1502 .accepted .accepted).2 == b &&
    tick bounded b q.tenure 1503 == b
  return byTenure active q.tenure == some ⟨q,1500,.transferring true⟩ &&
    tick bounded { d.service with cache := a } q.tenure 1501 == { d.service with cache := a } &&
    finish a == finish p && expiresOnce a && expiresOnce active

/-- With explicit or automatic activation after restart, a late consuming outcome immediately
expires the original entry. FW11 offers its timeout just once. -/
theorem restart_private_overdue :
    ([true,false].all fun keep =>
      overduePrivate keep .accepted && overduePrivate keep .indeterminate) = true := by
  decide +kernel

private def privatePeer (c : Contract) : Bool := Id.run do
  let .ok d := deploy c (rpc 4).service (declaredFor c) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let a := restart c p 1099 false
  let absent := { runtime 1100 with offered := false }
  let refuses := fun s r expected => Id.run do
    let .ok target := deploy c (rpc 4 s).service (declaredFor c) | return false
    let .error code := prepare target r renewed | return false
    return code == expected
  return p.capacity == 4 && p.pending == [q] && p.assignments == [q] && !full p &&
    p.journal.isEmpty && p.wider.isEmpty && p.quarantine.isEmpty && p.releases.isEmpty &&
    refuses {} absent .unavailable && [p,a].all fun s =>
      !row6Blocked c s q.key 1100 && blocked c s q.key 1100 &&
      refuses s absent .unavailable && refuses s (runtime 1100) .resourceExhausted &&
      refuses (activate s q.tenure) absent .resourceExhausted &&
      refuses { s with capacity := 1 } absent .resourceExhausted &&
      refuses { s with wider := [q.key] } absent .resourceExhausted &&
      refuses { s with releases := [(q.key,1000,.bound 100)] } absent .resourceExhausted

/-- A real private reservation cannot mask a known absent peer, before or after restart.
A full cache, live key, wider hold or inclusive release exclusion still wins at row 6. -/
theorem private_peer_precedence :
    privatePeer method = true ∧ privatePeer bounded = true := by decide +kernel

-- A lost claim excludes the scope through equality. A late result cannot reopen it.
#guard Id.run do
  let .ok d := deploy timed (rpc 0).service (declaredFor timed) | return false
  let .ok (q,s) := prepare d (connected timed 5 1000) request | return false
  let claimed := forward timed (activate s q.tenure) (connected timed 5 1002) ansWire
  let a := restart method claimed 1010 false
  let b := (settle timed a q.tenure 1112 .indeterminate .accepted).2
  return correlation claimed q.tenure == some request.id &&
    quarantined a q.key 1110 && !quarantined a q.key 1111 &&
    (sendOn timed a 5 1110).map Prod.fst == some .resourceExhausted &&
    (sendOn timed a 5 1111).map Prod.fst == some .unavailable &&
    (sendOn timed a 7 1111).map Prod.fst == some .resourceExhausted &&
    b.journal.isEmpty && (sent timed b 7 1112).isSome

-- Losing unrelated sequence state cannot reset a continuing assignment from 2 to 1.
#guard Id.run do
  let first := issue {} request 1000 .accepted
  let .ok (q,p) := prepare (rpc 4 first) (runtime 1100) renewed | return false
  let sc := scope method (runtime 1100).ctx 17
  let a := restart method (restart method p 1101 false) 1102 false
  let .error .resourceExhausted := prepare (rpc 4 a) (runtime 1103) request | return false
  let refused := (settle method a q.tenure 1104 .refused .accepted).2
  let accepted := (settle method a q.tenure 1104 .accepted .accepted).2
  return q.key == .outgoing sc 2 && candidate a sc == 2 && candidate refused sc == 2 &&
    candidate accepted sc == 3 && accepted.pending.isEmpty && accepted.assignments.isEmpty &&
    byTenure accepted q.tenure == some ⟨q,1600,.openCall⟩

private def fencedCode (capacity : Nat) : Option UCode :=
  (sendOn tcp {capacity, lost := [42]} 42 1000).map Prod.fst

#guard fencedCode 0 == some .resourceExhausted

#guard fencedCode 1 == some .unavailable

end ScopeTraces

section SetupTraces

private def diagnosis (c : Contract) (d : Declared) : Option SetupError :=
  match deploy c (rpc 1).service d with
  | .error e => some e
  | .ok _ => none

private def method8 : Contract := { method with address.resource := 8 }

private def encoded : Contract := { method with input := ⟨some 13,2⟩ }

private def leg (c : Contract) (i : Nat) (ids : List Nat := []) : ForwardRoute :=
  ⟨⟨c.address,i⟩,false,false,ids⟩

private def diagnoses (c : Contract) : Bool :=
  let a := leg c 0
  let b := leg c 1
  diagnosis c ⟨[a,b],[]⟩ == none &&
    diagnosis c ⟨[a,{ b with opaqueForward := true }],[]⟩ == some (.opaque b.id) &&
    diagnosis c ⟨[{ a with endToEnd := true },b],[]⟩ == some (.promise a.id) &&
    diagnosis c ⟨[a,a],[]⟩ == some (.invalidRoute a.id) &&
    diagnosis { c with boundary := .association } (declaredFor c) ==
      some (.affinity c.associationScope) &&
    diagnosis { c with affinity := true, boundary := .association } (declaredFor c) ==
      some (.connectionless c.associationScope) &&
    diagnosis { c with boundary := .missing } (declaredFor c) == some (.boundary c.address)

/-- Both the method and the forwarding leg survive setup refusal. -/
theorem route_diagnostics :
    method.address ≠ method8.address ∧ diagnoses method = true ∧ diagnoses method8 = true := by
  decide +kernel

private def associationErrors (affinity : Bool) : Bool :=
  let a := { method with boundary := .association, connections := !affinity, affinity }
  let b := { a with server := ⟨"second",30500⟩ }
  let c := { a with clients := a.clients.map (fun v => { v with id := 27 }) }
  let reason := if affinity then SetupError.connectionless else SetupError.affinity
  let error := fun x => diagnosis x (declaredFor x)
  error a == some (reason ⟨method.address,method.server,[17]⟩) &&
    error b == some (reason ⟨method.address,b.server,[17]⟩) &&
    error c == some (reason ⟨method.address,method.server,[27]⟩) &&
    error a != error b && error a != error c

/-- Changing only server or Client ID distinguishes both failures on the same method. -/
theorem association_diagnostics :
    associationErrors false = true ∧ associationErrors true = true := by decide +kernel

#guard associationErrors false && associationErrors true

#guard let client : Client := ⟨⟨"other",1,1,1,0⟩,⟨"other",30501⟩,27⟩
  let c := { method with boundary := .association, clients := client :: method.clients }
  diagnosis c (declaredFor c) == some (.affinity ⟨method.address,method.server,[27,17]⟩)

#guard [method,method8].all diagnoses

#guard diagnosis method ⟨[],[]⟩ == some (.route method.address)

#guard diagnosis method (declaredFor method8) == some (.invalidRoute ⟨method8.address,0⟩)

#guard diagnosis encoded ⟨[leg encoded 1 [13]],[]⟩ == some (.slotEncoding encoded.address 13)

#guard diagnosis encoded ⟨[leg encoded 1 []],[13]⟩ == none

#guard diagnosis encoded ⟨[leg encoded 1 [13]],[13]⟩ == none

#guard diagnosis encoded ⟨[leg encoded 1 [13],leg encoded 2 [13,99]],[13,99]⟩ ==
  some (.encoding ⟨encoded.address,2⟩ 99)

#guard diagnosis encoded ⟨[leg encoded 1 [99]],[13]⟩ == some (.encoding ⟨encoded.address,1⟩ 99)

#guard diagnosis method ⟨[leg method 0 [99]],[99]⟩ == some (.encoding ⟨method.address,0⟩ 99)

#guard let ev := { pubCfg with success := ⟨some 13,1⟩ }
  diagnosis ev ⟨[leg ev 0 [13]],[13]⟩ == some (.encoding ⟨ev.address,0⟩ 13)

private def tableFailure (ts : List Table) :=
  diagnosis { method with tables := ts } (declaredFor method)

private def paired : Table := ⟨.method,[],[(1,9),(2,9),(3,4)]⟩

/-- Setup retains the precise pair or range witness, excluding uninvolved direct uses. -/
theorem table_diagnostics :
    tableFailure [paired] = some (.table .method (1,9) (some (2,9))) ∧
    tableFailure [⟨.method,[5],[(3,4),(2,32767)]⟩] = some (.table .method (2,32767) none) ∧
    tableFailure [⟨.method,[] ,[]⟩,⟨.method,[8],[]⟩] = some (.duplicateField .method) := by
  decide +kernel

#guard tableFailure [paired] == some (.table .method (1,9) (some (2,9)))

#guard tableFailure [⟨.method,[5],[(3,4),(2,7)]⟩] == some (.table .method (2,7) (some (7,7)))

#guard tableFailure [⟨.method,[5],[(3,4),(3,6)]⟩] == some (.table .method (3,4) (some (3,6)))

#guard tableFailure [⟨.method,[5],[(3,4),(2,32767)]⟩] == some (.table .method (2,32767) none)

#guard tableFailure [⟨.method,[],[]⟩,⟨.method,[8],[]⟩] == some (.duplicateField .method)

private def mixedTable (rows : List (Nat × Nat)) (faults : List TableFault) : Bool :=
  let c := { method with tables := [⟨.method,[],rows⟩] }
  let expected := some (SetupError.tableFaults .method faults)
  checkContract c == expected && setupError c (rpc 1).service == expected &&
    declarationError c (declaredFor c) == expected && diagnosis c (declaredFor c) == expected

private def sharedRow : Bool :=
  mixedTable [(1,32767),(1,9),(3,4)] [((1,32767),none),((1,32767),some (1,9))] &&
  mixedTable [(1,9),(1,32767),(3,4)] [((1,9),some (1,32767)),((1,32767),none)]

private def disjointRows : Bool :=
  mixedTable [(1,9),(2,9),(3,32767)] [((1,9),some (2,9)),((3,32767),none)] &&
  mixedTable [(3,32767),(1,9),(2,9)] [((3,32767),none),((1,9),some (2,9))]

/-- Range and duplicate evidence coexist in both orders, even with a common row. -/
theorem mixed_table_diagnostics : sharedRow = true ∧ disjointRows = true := by decide +kernel

#guard sharedRow && disjointRows

-- Direct 7 participates alongside three equal images and two distinct range errors.
#guard mixedTable [(1,7),(2,7),(3,32767),(4,0)]
  [((1,7),some (2,7)),((1,7),some (7,7)),((2,7),some (7,7)),((3,32767),none),((4,0),none)]

end SetupTraces

section DiscoveryTraces

private def targetA : SdTarget := ⟨⟨"ecu",30490⟩,3,1,1,1⟩

private def keyA : SdKey := ⟨targetA,1⟩

private def keyB : SdKey := ⟨{ targetA with instanceId := 2 },1⟩

private def oldAttempt : SdAttempt := ⟨1,10,keyA,true⟩

private def pending : SdAttempt := ⟨2,20,⟨targetA,2⟩,false⟩

private def policy : SdSelector := ⟨[oldAttempt,pending],[]⟩

private def withUser (target : SdTarget) : SdSelector :=
  { policy with active := [(2,target)] }

-- A complete SD unit with two 16-byte Eventgroup entries, at instances 1 and 2.
private def sdUnit (ttl : UInt8) : Wire :=
  let entry := fun (inst : UInt8) => [7,0,0,0,0,3,0,inst,1,0,0,ttl,0,1,0,1]
  { service := 65535, resource := 0x8100, length := 52, client := 0, session := 1,
    major := 1, kind := 2, body := [0,0,0,0,0,0,0,32] ++ entry 1 ++ entry 2 ++ [0,0,0,0] }

private def twoNacks : SdStack :=
  ⟨fun w => w.kind == 2 && w.code == 0,fun w =>
    if w == sdUnit 0 then some [.nack keyA,.nack keyB] else none⟩

private def observe (p : SdSelector) (entries : List SdObservation) : Service :=
  let s := { (rpc 1).service with selector := some p }
  let st : SdStack := { twoNacks with body := fun _ => some entries }
  ingest method s (runtime 1000) (sdUnit 1).bytes (sd := some st)

#guard (sdUnit 0).bytes.length == 60

#guard sdResult twoNacks (sdUnit 0).bytes == some [.nack keyA,.nack keyB]

#guard (ingest method (rpc 1).service (runtime 1000) (sdUnit 0).bytes
  (sd := some twoNacks)).cache.counts == [.declined,.declined]

#guard (observe policy []).cache.counts.isEmpty

#guard (observe policy [.other,.ack keyA]).cache.counts.isEmpty

#guard (observe policy [.nack keyA,.other]).cache.counts == [.declined]

#guard (observe policy [.nack keyA,.nack keyA]).cache.counts == [.declined,.declined]

#guard [{ twoNacks with header := fun _ => false },{ twoNacks with body := fun _ => none }].all
  fun st => ingest method (rpc 1).service (runtime 1000) (sdUnit 0).bytes (sd := some st) ==
    (rpc 1).service

private def ambiguousPolicy : SdSelector :=
  { policy with attempts := [oldAttempt,{ pending with key := keyA }] }

private def ambiguousRetry : SdSelector :=
  { policy with attempts := [oldAttempt,{ oldAttempt with attemptId := 11 }] }

private def otherTargets : List SdTarget :=
  [{ targetA with peer.port := 30491 },{ targetA with service := 4 },keyB.target,
   { targetA with major := 2 },{ targetA with groupId := 2 }]

#guard [ambiguousPolicy,ambiguousRetry].all fun p =>
  (observe p [.ack keyA,.nack keyA]).sdApplied.isEmpty &&
    (observe p [.ack keyA,.nack keyA]).lateAcks.isEmpty &&
    (observe p [.ack keyA,.nack keyA]).cache.counts == [.declined]

#guard otherTargets.all fun t =>
  (observe policy [.ack ⟨t,1⟩]).sdApplied.isEmpty &&
  (observe (withUser t) [.ack keyA]).lateAcks == [⟨oldAttempt,1⟩]

#guard (observe policy [.ack ⟨targetA,3⟩]).sdApplied.isEmpty

#guard (observe policy [.ack pending.key]).sdApplied == [(pending,true)]

#guard (observe policy [.ack pending.key]).lateAcks.isEmpty

#guard (observe policy [.nack keyA]).sdApplied == [(oldAttempt,false)]

#guard (observe policy [.nack keyA]).lateAcks.isEmpty

#guard (observe policy [.ack keyA,.ack keyA]).lateAcks == [⟨oldAttempt,1⟩]

#guard (observe (withUser targetA) [.ack keyA]).lateAcks == [⟨oldAttempt,0⟩]

/-- Ingestion distinguishes the C1 and C2 examples and refuses ambiguous or wrong-peer
attribution. An active subscription on another service cannot suppress a C1 stop. -/
theorem sd_ingest_attribution :
    (observe policy [.ack keyA]).lateAcks = [⟨oldAttempt,1⟩] ∧
    (observe (withUser targetA) [.ack keyA]).lateAcks = [⟨oldAttempt,0⟩] ∧
    (observe (withUser { targetA with service := 4 }) [.ack keyA]).lateAcks =
      [⟨oldAttempt,1⟩] ∧
    (observe ambiguousPolicy [.ack keyA]).sdApplied = [] ∧
    (observe policy [.ack ⟨{ targetA with peer.host := "other" },1⟩]).sdApplied = [] := by
  decide +kernel

-- NACK followed by late ACK emits cleanup stop (both pre-expired and initially pending),
-- while a second ACK does not emit a duplicate stop.
#guard (observe policy [.nack keyA, .ack keyA]).lateAcks == [⟨oldAttempt, 1⟩]

#guard (observe policy [.nack keyA, .ack keyA, .ack keyA]).lateAcks == [⟨oldAttempt, 1⟩]

#guard (observe policy [.nack pending.key, .ack pending.key]).lateAcks ==
  [⟨{ pending with expired := true }, 1⟩]

#guard (observe (withUser targetA) [.nack keyA, .ack keyA]).lateAcks == [⟨oldAttempt, 0⟩]

end DiscoveryTraces

section EventTraces

private def streamA : Contract := { pubCfg with eventSessions := true, eventDomain := 10 }

private def streamB (domain : Nat) : Contract :=
  { streamA with eventDomain := domain, address.resource := 0x8002 }

private def streamTrace (domain : Nat) : Option (List UInt16) := do
  let b := streamB domain
  let (x,s) ← (sendEvent streamA {} (runtime 1000) (pubMsg none) []).toOption
  let (y,t) ← (sendEvent b s (runtime 1001) { pubMsg none with source := b.address } []).toOption
  let (z,_) ← (sendEvent streamA t (runtime 1002) (pubMsg none) []).toOption
  return [x.session,y.session,z.session]

/-- Shared and independent domains give the two specified A,B,A sequences. -/
theorem event_domain_traces :
    streamTrace 10 = some [1,2,3] ∧ streamTrace 11 = some [1,1,2] := by decide +kernel

#guard streamTrace 10 == some [1,2,3]

#guard streamTrace 11 == some [1,1,2]

#guard let c := { openFwd with eventCursors := [(10,65535),(11,7)] }
  (sendEvent streamA c (runtime 1000) (pubMsg none) []).toOption.any fun (w,t) =>
    w.client == 0 && w.session == 1 && t == { c with eventCursors := [(10,1),(11,7)] }

#guard let c := { openFwd with eventCursors := [(0,77)] }
  (sendEvent pubCfg c (runtime 1000) (pubMsg none) []).toOption.any fun (w,t) =>
    w.session == 0 && t == c

-- The stack receives one logical wire for both endpoints and all TP segments.
private def segmentedFanout : Bool := Id.run do
  let c := { pubCfg with input := ⟨some 13,4⟩, segment := true, maxBody := 2, eventDomain := 5 }
  let m := { pubMsg (some (authorityOnly "zonea")) with
    payload := some [1,2,3,4], encoding := some 13 }
  let .ok (w,ctx,t) := sendEventCtx c openFwd (runtime 1000) m [] | return false
  let endpoints := ctx.selectedSubscribers [epA1,epA2,epB1]
  let pieces := [w.body.take c.maxBody,w.body.drop c.maxBody]
  let transmissions := endpoints.flatMap fun ep => pieces.map fun bs => (ep,w.session,bs)
  return transmissions == [(epA1,1,[1,2]),(epA1,1,[3,4]),(epA2,1,[1,2]),(epA2,1,[3,4])] &&
    t == { openFwd with eventCursors := [(5,1)] }

#guard segmentedFanout

private def notify : Contract :=
  { streamA with kind := .notification, recipients := [request.source] }

private def notice : Message :=
  { pubMsg none with kind := .notification, sink := some request.source }

private def delayedNotice :=
  (sendEventCtx notify {} (runtime 1000) notice [] true).toOption

#guard delayedNotice.any fun (w,ctx,t) =>
  w.session == 1 && t.eventCursors == [(10,1)] && ctx == .single request.source

#guard errOf (sendEventCtx notify {} (runtime 1000) notice []) == some .unavailable

#guard (sendEvent notify {} (runtime 1000) notice [request.source]).toOption.isSome

private def connectedReverse : Cache :=
  activate (reserve tcp {} (connected tcp 7 1000) udpStock .accepted) 0

private def reverseOn (closed : List Nat) (absent : List Endpoint) :=
  reverseClaim tcp connectedReverse { connected tcp 8 1100 with closedClients := closed }
    udpResp absent

#guard ((byTenure connectedReverse 0).bind (·.draft.connection)) == some 7

#guard (reverseOn [8] [otherEp]).1.toOption.isSome

#guard errOf (reverseOn [7] []).1 == some .unavailable

#guard errOf (reverseOn [] [udpClientEp]).1 == some .unavailable

#guard (reverseOn [] [udpClientEp]).2 == count connectedReverse .responseRefused

/-- A connected client can be known absent by either stored identity. A delayed subscriber
list alone leaves the Notification in its single-recipient context. -/
theorem row_seven_peer_evidence :
    reverseOn [] [udpClientEp] = (.error .unavailable,count connectedReverse .responseRefused) ∧
    reverseOn [7] [] = (.error .unavailable,count connectedReverse .responseRefused) ∧
    (reverseOn [] []).1.toOption.isSome = true ∧
    delayedNotice.map (·.2.1) = some (.single request.source) ∧
    sendEventCtx notify {} (runtime 1000) notice [] = .error .unavailable := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end EventTraces

-- Dispatch a real event to two listeners. Neither waiting nor removing one registration
-- can discard the other listener's committed delivery.
#guard Id.run do
  let other := { pushReg with listener := 2 }
  let (.ok,a) := Classic.register pushBase.classic other | return false
  let w : Wire := { service := 3, resource := 0x8001, client := 0, session := 0,
                    major := 1, kind := 2 }
  let queued := ingest pubCfg { pushBase with classic := a } (runtime 1000) w.bytes
  let (.waiting p,b) := startUnregisterPush queued other none | return false
  let (some i,c) := dispatchPush b 1000 | return false
  let (.done .ok,d) := resumeUnregisterPush (returnedPush c i.number) p | return false
  return queued.classic.owed.length == 2 && b.classic.owed == queued.classic.owed &&
    i.key == other && (dispatchPush d 1000).1.any (·.key == pushReg)

-- Starting outside captures that origin even if the caller number later becomes valid.
-- Conversely a returned inside origin still skips its live marked peers on resume.
#guard Id.run do
  let (.waiting p,a) := startUnregisterPush multiRunning pushReg (some 0) | return false
  let (.waiting _,b) := startUnregisterPush a pushReg (some 1) | return false
  let c := returnedPush b 0
  let (.waiting _,d) := resumeUnregisterPush c p | return false
  let (.done .ok,_) := resumeUnregisterPush (returnedPush d 2) p | return false
  return p.caller == some 0 && !c.classic.unregistering.contains 0 &&
    c.classic.unregistering.contains 1

-- Exercise the same queued answer through the scheduler as well as the ingest path.
#guard [tcp,timed].all fun c => (sent c {} 5 1000).any fun cache =>
  let s := (rpc 1 (lose cache 5)).service
  let (out,times) := driveForwardAnswer c s (connected c 5 1500) ansWire
  times == [1500] && out.classic.fifo.length == 1 && out.cache.counts.isEmpty

namespace HammerFixA1

private def pushCfg : Classic.Config :=
  { mapping := .cloudEvents, localName := some "local", limit := 2 }

private def msg (n : Nat) : Message :=
  { id := ⟨UInt64.ofNat (1000 * 65536 + 0x7000 + n), 0x8000000000000001⟩
    source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, kind := .publish, priority := .cs1, ttl := some 50 }

private def reg : Classic.Registration := ⟨⟨(msg 0).source, none⟩, 42⟩

/-- A matching drain cannot produce a partial commitment, even with ample space.
After the drain, capacity for just one still refuses the entire two-listener batch. -/
theorem checked_push_atomic_regression :
    let other := { reg with listener := 43 }
    let a := (Classic.register (Classic.register { config := pushCfg } reg).2 other).2
    let s : Service := { classic := a, mechanism := .push, bound := 2 }
    let d := { s with classic := { a with draining := [(reg, 0)] } }
    let small := { s with bound := 1 }
    deliverChecked d (msg 0) 1000 = (.refused, d) ∧
      deliverChecked small (msg 0) 1000 = (.refused, small) ∧
      (deliverChecked s (msg 0) 1000).2.classic.owed.map (·.key) = [other, reg] := by
  decide +kernel

/-- Requests, events, forward answers and timeouts cannot enter a barred pull FIFO.
The corresponding permitted deliveries each append one message. -/
theorem checked_ingress_regression :
    let s := (rpc 4).service
    let barred := { s with classic.config.denied := ["client", "service", "device1"] }
    let sizes := fun (x : Service) =>
      [(receiveRequest method x (runtime 1000) { ansWire with kind := 0 } .accepted),
       (receiveEvent pubCfg x (runtime 1000) { ansWire with kind := 2, resource := 0x8001 } none),
       (receiveAnswer method { x with cache := openFwd } (runtime 1050) ansWire),
       (offerTimeout { x with cache.due := [(0, msg 0)] } 0 1000)].map (·.classic.fifo.length)
    sizes s = [1,1,1,1] ∧ sizes barred = [0,0,0,0] := by decide +kernel

/-- Translator regression on the fixture: the post-start delivery is refused, no
fresh callback starts, and the push unregistration completes after the in-flight return. -/
theorem h3_04_translator_drain_regression :
    (let base : Service :=
       { classic := (Classic.register { config := pushCfg } reg).2, mechanism := .push
         bound := 4 }
     let (t0, s1) := deliverChecked base (msg 0) 1000
     let (inv0, s2) := dispatchPush s1 1000
     let (uRes, s3) := startUnregisterPushDraining s2 reg none
     let (t1, s4) := deliverChecked s3 (msg 1) 1001
     let (inv1, s5) := dispatchPush s4 1001
     let s6 := returnedPush s5 0
     match inv0, uRes, inv1 with
     | some i0, .waiting p, none =>
       t0 == .accepted && t1 == .refused && i0.number == 0 &&
       (resumeUnregisterPushDraining s6 p).1 == .done .ok
     | _, _, _ => false) = true := by
  decide

/-- Translator overlap regression on the fixture. Outside callers
A and B both start draining generation 0 while callback 0 runs. After the return, A completes
and the registration comes back as generation 1, whose callback 1 runs while outside caller Q
drains it. B's stale generation-0 token then completes with `NotFound` and keeps Q's live mark
`(reg, 1)`, so the next checked push delivery is refused and owes nothing; without that mark it
would be accepted. Once callback 1 returns, Q completes and clears its own mark. -/
theorem s1_1_translator_stale_token_regression :
    (let base : Service :=
       { classic := (Classic.register { config := pushCfg } reg).2, mechanism := .push
         bound := 4 }
     let (_, s1) := deliverChecked base (msg 0) 1000
     let (inv0, s2) := dispatchPush s1 1000
     let (uA, s3) := startUnregisterPushDraining s2 reg none
     let (uB, s4) := startUnregisterPushDraining s3 reg none
     let s5 := returnedPush s4 0
     match inv0, uA, uB with
     | some _, .waiting pA, .waiting pB =>
       let (rA, s6) := resumeUnregisterPushDraining s5 pA
       let (c1, a7) := Classic.register s6.classic reg
       let s7 : Service := { s6 with classic := a7 }
       let (t1, s8) := deliverChecked s7 (msg 1) 1000
       let (inv1, s9) := dispatchPush s8 1000
       match inv1, startUnregisterPushDraining s9 reg none with
       | some i1, (.waiting pQ, s10) =>
         let (rB, s11) := resumeUnregisterPushDraining s10 pB
         let (t2, s12) := deliverChecked s11 (msg 2) 1000
         let (rQ, s13) := resumeUnregisterPushDraining (returnedPush s12 1) pQ
         rA == .done .ok && c1 == .ok && t1 == .accepted && pA.generation == 0 &&
         pB.generation == 0 && i1.generation == 1 && pQ.generation == 1 &&
         s10.classic.draining == [(reg, 1)] && rB == .done .notFound &&
         s11.classic.draining == [(reg, 1)] && s11.classic.drainingKey reg &&
         t2 == .refused && s12.classic.owed.isEmpty && (dispatchPush s12 1000).1.isNone &&
         (deliverChecked { s11 with classic := { s11.classic with draining := [] } }
           (msg 2) 1000).1 == .accepted &&
         rQ == .done .ok && s13.classic.draining.isEmpty
       | _, _ => false
     | _, _, _ => false) = true := by
  decide

private def boundContract : Contract :=
  { server := ⟨"server", 30500⟩, address := ⟨"service", 3, 1, 1, 7⟩, boundary := .bound 100,
    clients := [⟨⟨"client", 1, 1, 1, 0⟩, ⟨"client", 30501⟩, 17⟩] }

private def decl : Declared :=
  ⟨[⟨⟨boundContract.address, 0⟩, false, false, slotEncodings boundContract⟩],
    slotEncodings boundContract⟩

private def rt (now : Nat) : Runtime :=
  { now, ctx := { server := boundContract.server, remote := ⟨"client", 30501⟩ } }

private def pullSvc : Service :=
  { classic := { config := { mapping := .zenoh } }, mechanism := .pull, bound := 4 }

private def dep0 : Deployment := ⟨boundContract, pullSvc, decl, by decide, by decide⟩

private def req0 : Message :=
  { source := ⟨"client", 1, 1, 1, 0⟩, sink := some boundContract.address, kind := .request,
    priority := .cs4, ttl := some 500, id := ⟨0x3E87000, 0x8000000000000011⟩ }

private def req1 : Message := { req0 with id := ⟨req0.id.high + 1, req0.id.low⟩ }

/-- Settling the pre-restart private draft
inside the quarantine reports `Unavailable`, creates no entry, and the wire answer finds nothing
to claim. -/
theorem h3_06a_quarantine_regression :
    (let (_, svc1) := sendRequest dep0 (rt 1000) req0 .accepted 1000
     (deploy boundContract svc1 decl).toOption.any fun dep1 =>
       (prepare dep1 (rt 1000) req1).toOption.any fun (d1, cPre) =>
         let cRestart := restart boundContract cPre 1010 false
         let (settleCode, cFenced) :=
           settle boundContract cRestart d1.tenure 1011 .accepted .accepted
         let ansWire : Wire :=
           { service := d1.wire.service, resource := d1.wire.resource,
             client := d1.wire.client, session := d1.wire.session,
             major := d1.wire.major, kind := 128, code := 0 }
         let cAfter := forward boundContract cFenced (rt 1015) ansWire
         quarantined cRestart d1.key 1011 && settleCode == .unavailable &&
         (byTenure cFenced d1.tenure).isNone && cFenced.pending.isEmpty &&
         cFenced.assignments.isEmpty && (byTenure cAfter d1.tenure).isNone &&
         cAfter.counts == [.unmatched]) = true := by
  decide

/-- The forward offer ending at `1501`, past
its deadline `1500`, reports `DeadlineExceeded` while FW10 counts the undelivered answer; at the
deadline itself the code is the accepted outcome's `Ok`. -/
theorem h3_06b_late_offer_regression :
    let (_, svc1) := sendRequest dep0 (rt 1000) req0 .accepted 1000
    let ansWire : Wire :=
      { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 128
        code := 0 }
    let claimed := forward boundContract svc1.cache (rt 1100) ansWire
    let (retCode, afterEnd) := endOffer boundContract claimed 0 1501 .accepted .accepted
    retCode = .deadlineExceeded ∧ afterEnd.counts = [.answerNotDelivered] ∧
      (endOffer boundContract claimed 0 1500 .accepted .accepted).1 = .ok := by
  decide

end HammerFixA1

/-- Exact service-field boundaries: `0` and `65534` are accepted; `65535` is rejected. -/
theorem sourceDomain_service_boundaries :
    sourceDomain .service 0 = true ∧ sourceDomain .service 65534 = true ∧
      sourceDomain .service 65535 = false := by
  simp [sourceDomain]

/-- Zero is outside `sourceDomain .instanceId`. -/
theorem sourceDomain_instanceId_zero_false :
    sourceDomain .instanceId 0 = false := by
  simp [sourceDomain]

/-- An empty table list has no setup error. -/
theorem tableError_nil : tableError [] = none := rfl

/-- An empty client list has no client setup error. -/
theorem clientError_nil : clientError [] = none := rfl

namespace Direct

private def req : Wire := ⟨1, 2, 8, 3, 4, 1, 1, 0, 0, []⟩

private def ep : Endpoint := ⟨"server", 10⟩

private def context : Context := ⟨ep, ep, none, false⟩

private def caps : Limits := ⟨2, 3, 36, 5⟩

private def first := { req with kind := 32, length := 28, body := [0,0,0,1] ++ List.replicate 16 7 }

private def last (off : UInt8) :=
  { req with kind := 32, length := 16, body := [0,0,0,off,1,2,3,4] }

private def part (w : Wire) := reassemble true caps 0 0 context w none

#guard (reassemble true caps 0 1 context (last 32) (part first).2).1 == .withheld

#guard reassemble true caps 0 1 context first (part first).2 == (.reassemblyFailed, none)

#guard reassemble true caps 0 5 context first (part (last 16)).2 == (.reassemblyFailed, none)

#guard reassemble true caps 0 1 context first (part (last 16)).2 ==
  (.dispatch { req with length := 28, body := List.replicate 16 7 ++ [1,2,3,4] }, none)

#guard (part (last 18)).1 == .reassemblyFailed && (part (last 48)).1 == .reassemblyFailed

#guard (reassemble true caps 0 1 context (last 16) (part (last 32)).2).1 == .reassemblyFailed

#guard (reassemble true caps 0 1 context { first with session := 5 } (part first).2).1 ==
  .reassemblyFailed

#guard (generated req 8).bytes.length == 16 && (generated req 8).length == 8

private def sd : SdTarget := ⟨method.server, 3, 1, 1, 42⟩

private def key : SdKey := ⟨sd, 15⟩

private def online : Ready := ⟨true, [(method.server,3,1,1)], []⟩

private def table : InstanceTable := ⟨method.server,3,[(1,1)]⟩

private def scope1 : Scope := ⟨17,method.server,none⟩

private def quarantine : Cache := { releases := [(.outgoing scope1 1, 995, .bound 5)] }

#guard match beginRpc .direct (rpc 4 quarantine) (runtime 1000) request table online 4 with
  | .error .resourceExhausted => true
  | _ => false

private def fastReply : Sum UCode (UInt16 × UInt16 × Bool) :=
  match beginRpc .direct (rpc 4 quarantine) (runtime 1001) request table online 4 with
  | .ok (w,s) => .inr (w.session, w.client, (find s (.outgoing scope1 1)).any
      (fun e => matchable e 1001 && e.draft.wire == w))
  | .error why => .inl why

#guard fastReply == .inr (1,17,true)

private def testSD : SdStack := ⟨fun _ => false, fun _ => none⟩

private def input (bs : Bytes) := ingestOne .tcp 32 bs context testSD false caps 0 0 none

#guard (input []).1 == .need

#guard (input (answerBytes 1 ++ req.bytes)).2 == req.bytes

#guard (input [255,255,129,0]).1 == .need

#guard (input { req with service := 65535, resource := 0x8100 }.bytes).1 == .bad

#guard (input { req with protocol := 2 }.bytes).1 == .bad

private def incoming : Wire := ⟨3,7,8,17,1,1,1,0,0,[]⟩

private def seen : Cache := { releases := [(.incoming
  ⟨(runtime 0).ctx.remote,method.server,17,1,none⟩,995,.bound 5)] }

#guard (serverStep method seen (runtime 1000) incoming .accepted).next == seen.next

#guard (serverStep method seen (runtime 1001) incoming .accepted).next == seen.next + 1

#guard judge method {} (runtime 0).ctx { incoming with major := 2, resource := 8 } == .reply 8

#guard judge method {} (runtime 0).ctx { incoming with resource := 8 } == .reply 3

#guard judge method {} (runtime 0).ctx { incoming with kind := 1 } == .silent .unknownType

#guard (dispatchUnit (rpc 1) table (runtime 1000) online .canonical 0 none incoming
  false .accepted).map (·.cache.next) == some 1

#guard callbackStep ⟨3,false,[]⟩ 3 1 4 2 (some ([1],2)) == none

#guard recycle ⟨3,true,[(1,[1])]⟩ == none && recycle ⟨3,true,[]⟩ == some ⟨4,false,[]⟩

private def sibling : SdKey := ⟨{sd with groupId := 43},0⟩

private def staggered : History :=
  ⟨[(⟨1,0,sibling,false⟩,5),(⟨1,1,key,false⟩,10),(⟨2,2,⟨sd,1⟩,true⟩,10)],[],3,[]⟩

#guard
  let done := (handleAcks staggered 5 [] [.ack sibling,.ack key]).1
  let cut := compactSelectors done 6
  timeoutAttempt cut 0 == cut && timeoutAttempt cut 1 == cut

#guard
  let c := {method with input := ⟨some 4,8⟩, maxBody := 3, segment := false}
  let w := {incoming with body := [1,2,3,4], length := 12}
  [false,true].all fun tp => (serverStep c {} (runtime 1000) w .accepted tp).pending.isEmpty

private def mixedAcks (es : List SdObservation) (compact : Bool) := do
  let s := (handleAcks staggered 5 [] es).1
  let z ← if compact then subscribeAt s 6 12 3 3 sibling else some s
  return (handleAcks z 6 [] [.ack key,.ack ⟨sd,1⟩]).2

#guard [true,false].all fun b => mixedAcks [] b == some [(some sd,none),(none,some sd)]

#guard [true,false].all fun b =>
  mixedAcks [.nack sibling] b == some [(some sd,none),(none,some sd)]

#guard [true,false].all fun b =>
  mixedAcks [.ack sibling] b == some [(some sd,none),(none,none)]

#guard (handleAcks (timeoutAttempt staggered 0) 6 [] [.ack key,.ack ⟨sd,1⟩]).2 ==
  [(some sd,none),(none,some sd)]

private def allSelectors : History :=
  ⟨(List.finRange 16).map (fun x => (⟨1,x.val,⟨sd,x⟩,false⟩,20)),[],16,[]⟩

#guard (List.finRange 16).all fun x => (subscribeAt allSelectors 20 25 17 2 ⟨sd,x⟩).isNone

#guard (subscribeAt allSelectors 21 25 16 2 key).isSome

#guard (handleAcks allSelectors 20 [] [.nack key,.ack key,.ack key]).2 ==
  [(none,some sd),(none,none)]

#guard (handleAcks allSelectors 20 [] [.ack key,.ack key]).2 == [(some sd,none),(none,none)]

private def actualReply (session : UInt16) (now : Nat) : Option (List (Option Message)) := do
  let (.ok (_,cache)) := beginRpc .direct (rpc 4) (runtime 1000) request table online 4 | none
  let w := { incoming with kind := 128, session }
  let service ←
    dispatchUnit (rpc 4 cache) table (runtime now) online .canonical 0 none w false .accepted
  return service.classic.fifo

#guard (actualReply 1 1000).any fun xs => xs.length == 1 &&
  xs.head?.join.any (fun m => m.requestId == some request.id)

#guard actualReply 2 1000 == some [] && actualReply 1 1501 == some []

private def frameTest (reply tp allowed : Bool) (limit : Nat) : Option Nat := do
  let c := {method with
    input := ⟨some 4,2⟩,success := ⟨some 4,2⟩,segment := allowed,maxBody := limit}
  let d ← (deploy c (rpc 4).service (declaredFor c)).toOption
  let (.ok (_,cache)) := beginRpc .direct d (runtime 1000)
    {request with encoding := some 4,payload := some [1]} table online 4 | none
  let target ← (deploy c (rpc 4 (if reply then cache else {})).service (declaredFor c)).toOption
  let w := {incoming with kind := if reply then 128 else 0, body := [1,2], length := 10}
  let z ← dispatchUnit target table (runtime 1000) online .canonical 0 none w tp .accepted
  return z.classic.fifo.length

#guard [true,false].all fun reply => frameTest reply false false 2 == some 1

#guard [true,false].all fun reply => frameTest reply true true 1 == some 1

#guard [true,false].all fun reply => frameTest reply true false 2 == none

#guard [true,false].all fun reply => frameTest reply false true 1 == none

private def eventReady := {online with groups := [sd]}

private def observeEvent (c : Contract) (m : Message) (s : Ready) :
    Sum UCode (UInt8 × UInt16 × UInt16 × DeliveryContext) :=
  match issueEvent c {} (runtime 1000) m [request.source] table (.legacy true) s 42 with
  | .ok (w,route,_) => .inr (w.kind,w.session,w.resource,route)
  | .error why => .inl why

#guard observeEvent pubCfg (pubMsg none) eventReady == .inr (2,0,0x8001,.fanout)

#guard observeEvent notify notice eventReady == .inr (2,1,0x8001,.single request.source)

#guard match issueEvent pubCfg {} (runtime 1000) (pubMsg none) [] table .canonical
    eventReady 42 with
  | .error .outOfRange => true
  | _ => false

#guard match issueEvent notify {} (runtime 1000) notice [request.source] table (.legacy true)
    online 42 with
  | .error .unavailable => true
  | _ => false

#guard match issueFailure method udpActive (runtime 1100) udpResp with
  | .error .outOfRange => true
  | _ => false

private def failReq := reply udpReq udpResp.id .notFound

private def failOutput : Sum UCode Wire :=
  match issueFailure method udpActive (runtime 1100) failReq with
  | .ok (w,_) => .inr w
  | .error why => .inl why

#guard failOutput == .inr {udpStock with kind := 129,code := 2}

-- v0.11.5 SOME/IP erratum regression guards:
-- 1. Client-server TCP `.association` reconnect (conn 1 -> conn 2, fresh session = 1),
--    historyCap reclamation after server release/lose/restart, and serverStep compaction.
#guard
  let aff : Contract :=
    { method with
      connections := true, affinity := true, boundary := .association,
      input := ⟨some 4, 4⟩, success := ⟨some 4, 4⟩, failure := some ⟨some 4, 4⟩ }
  let runAt (n now : Nat) (closed : List Nat := []) : Runtime :=
    { runtime now with ctx := { (runtime now).ctx with association := some n },
                       closedClients := closed }
  let setup := fun s => (deploy aff (rpc 1 s).service (declaredFor aff)).toOption
  let reqAt := fun (t : Nat) (seq : Nat) =>
    { request with id := ⟨UInt64.ofNat (t * 65536 + 0x7000), UInt64.ofNat (0x8000000000000000 + seq)⟩,
                   encoding := some 4, payload := some [1] }
  let check : Option Bool := do
    let dCli0 ← setup (connect { capacity := 2 } 1)
    let dSrv0 ← setup (connect { capacity := 2 } 1)
    let (.ok (w1, c1)) := beginRpc .direct dCli0 (runAt 1 1000) (reqAt 1000 1) table online 2 | none
    let srv1 ← dispatchUnit dSrv0 table (runAt 1 1000) online .canonical 0 none w1 false .accepted
    let e ← byTenure srv1.cache 0
    -- Row-4 precedes Row-7 (closed client) and Row-5 (stale response), plus bodyless error on
    -- a contract declaring an optional failure slot emits 0x80 matching reverseWire.
    let okResp : Message :=
      { reply e.draft.request ⟨UInt64.ofNat (1000 * 65536 + 0x7000), 0x8000000000000010⟩ .ok with
          encoding := some 4, payload := some [0x77] }
    let staleOk : Message :=
      { reply e.draft.request ⟨UInt64.ofNat (900 * 65536 + 0x7000), 0x8000000000000011⟩ .ok with
          ttl := some 50, encoding := some 4, payload := some [0x77] }
    let bodylessErr : Message :=
      { reply e.draft.request ⟨UInt64.ofNat (1000 * 65536 + 0x7000), 0x8000000000000012⟩ .internal with
          encoding := none, payload := none }
    let tracedOk : Message :=
      { okResp with trace := some "00-0123456789abcdef0123456789abcdef-0123456789abcdef-01" }
    let row4Before7 := match issueFailure aff srv1.cache (runAt 1 1000 [1]) okResp with
      | .error .outOfRange => true | _ => false
    let row4Before5 := match issueFailure aff srv1.cache (runAt 1 1006) staleOk with
      | .error .outOfRange => true | _ => false
    let bodylessOk := match issueFailure aff srv1.cache (runAt 1 1000) bodylessErr with
      | .ok (w, _) => w.kind == 0x80 && w.body.isEmpty | _ => false
    let traceSym := match reversePreflight aff srv1.cache (runAt 1 1000) tracedOk with
      | .error .outOfRange => true | _ => false
    -- Complete RPC on conn 1, lose conn 1, reconnect on conn 2 (fresh session = 1).
    let (_, sc2) := reverseClaim aff srv1.cache (runAt 1 1000) okResp
    let sc3 := (endOffer aff sc2 0 1000 .accepted .accepted).2
    let scLost := connect (compactReleases (restart aff (lose sc3 1) 1000 true) 2000) 2
    let dCli2 ← setup (connect (lose (release c1 0 1000) 1) 2)
    let dSrv2 ← setup scLost
    let (.ok (w2, _)) := beginRpc .direct dCli2 (runAt 2 2000) (reqAt 2000 2) table online 2 | none
    let srv2 ← dispatchUnit dSrv2 table (runAt 2 2000) online .canonical 0 none w2 false .accepted
    -- Elapsed `.bound` release is compacted by `serverStep`.
    let compacted := serverStep method seen (runtime 1001) incoming .accepted
    -- Unmodelled ERROR 0x81 with non-empty body accepted by replyBody, matching answerSlot.
    let wErr : Wire := { incoming with kind := 0x81, code := 1, length := 9, body := [1] }
    let errParity := answerSlot method wErr == some (none, none) &&
      replyBody (failurePolicy method) method.success wErr == some (1, none)
    -- 0-byte TP segments rejected (standalone and trailing).
    let wZero : Wire := { req with kind := 32, length := 12, body := [0, 0, 0, 0] }
    let wTail : Wire := { req with kind := 32, length := 12, body := [0, 0, 0, 16] }
    let tpZeroRefused := (reassemble true caps 0 0 context wZero none).1 == .reassemblyFailed &&
      (reassemble true caps 0 1 context wTail (part first).2).1 == .reassemblyFailed
    -- Custom `allowedEncodings` admits Protobuf EncodingId(1).
    let pbC := { method with input := ⟨some 1, 4⟩, success := ⟨some 1, 4⟩ }
    let dPb ← (deploy pbC (rpc 1).service (declaredFor pbC)).toOption
    let pbReq := { request with encoding := some 1, payload := some [7] }
    let pbAllowed :=
      (prepareDirect dPb (runtime 1000) pbReq table online 4).isOk == false &&
      (prepareDirect dPb (runtime 1000) pbReq table online 4 [1, 4, 5]).isOk == true
    -- A3: lost affinity-bound conn 1 + reconnect conn 2 (same Client/Session ID): timely bodyless
    -- failure and reversePreflight for req 1 refuse `.unavailable`, stale reports timeout, conn 2 ok.
    let dSrvReconn ← setup (connect (lose srv1.cache 1) 2)
    let srvReconn ← dispatchUnit dSrvReconn table (runAt 2 1000) online .canonical 0 none w1 false .accepted
    let e2 ← byTenure srvReconn.cache 1
    let staleBodyless := { bodylessErr with id := staleOk.id, ttl := some 50 }
    let bodylessErr2 := { bodylessErr with requestId := some e2.draft.request.id }
    let lostRow7 :=
      (match issueFailure aff srvReconn.cache (runAt 2 1000) bodylessErr with
        | .error .unavailable => true | _ => false) &&
      (match reversePreflight aff srvReconn.cache (runAt 2 1000) okResp with
        | .error .unavailable => true | _ => false) &&
      (match issueFailure aff srvReconn.cache (runAt 2 1006) staleBodyless with
        | .error .deadlineExceeded => true | _ => false) &&
      (match issueFailure aff srvReconn.cache (runAt 2 1000) bodylessErr2 with
        | .ok (w, _) => w.kind == 0x80 && w.body.isEmpty | _ => false)
    -- A4: missing `ctx.association` under `.association` reuse refused; endpoint-only still admitted.
    let noAssoc := runtime 1000
    let missingAssocRefused :=
      judge aff srv1.cache noAssoc.ctx w1 == .silent .identity &&
      (serverStep aff srv1.cache noAssoc w1 .accepted).next == srv1.cache.next &&
      (serverStep aff {} noAssoc w1 .accepted).pending.isEmpty &&
      (serverStep method {} noAssoc incoming .accepted).next == 1
    return row4Before7 && row4Before5 && bodylessOk && traceSym && lostRow7 && missingAssocRefused &&
      scLost.releases.isEmpty && w1.session == 1 && w2.session == 1 &&
      srv2.cache.counts.isEmpty && compacted.releases.isEmpty &&
      errParity && tpZeroRefused && pbAllowed
  check == some true

-- Closed association releases are reclaimed on reconnect and restart while active ones stay held.
#guard
  let aff : Contract :=
    { method with connections := true, affinity := true, boundary := .association }
  let runAt := fun (n now : Nat) => { runtime now with ctx.association := some n }
  let setup := fun s => (deploy aff (rpc 1 s).service (declaredFor aff)).toOption
  let check : Option Bool := do
    let d ← setup { capacity := 1 }
    let (.ok (w, b)) := beginRpc .direct d (runAt 5 1000) request table online 1 | none
    let (.ok, opened) := settle aff b 0 1000 .accepted .accepted | none
    let replyWire ← parse (answerBytes 1)
    let a ← setup opened
    let z ← dispatchUnit a table (runAt 5 1001) online .canonical 0 none replyWire false .accepted
    let lost := lose z.cache 5
    let next ← setup (connect lost 6)
    let m := { request with id := ⟨0x3EA7000, 0x8000000000000012⟩ }
    let (.ok (w6, _)) := beginRpc .direct next (runAt 6 1002) m table online 1 | none
    let afterRestart ← setup (connect (restart aff lost 1002 true) 7)
    let (.ok (w7, _)) := beginRpc .direct afterRestart (runAt 7 1003) m table online 1 | none
    let (.error .unavailable) := beginRpc .direct next (runAt 5 1002) m table online 1 | none
    return (compactReleases z.cache 1002).releases.length == 1 &&
      (compactReleases lost 1002).releases.isEmpty &&
      w.session == 1 && w6.session == 1 && w7.session == 1
  check == some true

-- Lost TCP reverse connections refuse `reverseClaim` (`.responseRefused` once, journal intact)
-- and `Direct.issueFailure` with `.unavailable` across `.cycle`, `.bound 100`, and `.association`.
#guard [tcp, timed, aff].all fun c =>
  let active := activate (reserve c {} (connected c 7 1000) udpStock .accepted) 0
  let lost := lose active 7
  let r := connected c 8 1100
  let rc := reverseClaim c lost r udpResp
  ((byTenure active 0).bind (·.draft.connection)) == some 7 &&
    errOf rc.1 == some .unavailable && rc.2.counts == [.responseRefused] &&
    rc.2.journal == lost.journal && errOf (issueFailure c lost r failReq) == some .unavailable &&
    errOf (reverseClaim c lost (connected c 8 1450) udpRespExpired).1 == some .deadlineExceeded &&
    (reverseClaim c (lose active 8) r udpResp).1.isOk &&
    (issueFailure c (lose active 8) r failReq).isOk

end Direct

end SomeIp

end Transport

end UPProtocol
