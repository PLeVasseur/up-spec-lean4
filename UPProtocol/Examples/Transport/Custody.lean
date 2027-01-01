-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Transport.Custody

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Transport.Custody`

Relocated from `UPProtocol.Thm.Transport.Custody` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Transport

/-- Regression: crossing from Classic to Owned route 23 binds route 23 to live
frame id 1; supplying a handle for route 24 (even when route 24 is offered) refuses by name
with `.routeMismatch (some 23) 24` and leaves the ledger unchanged, while a valid route 23
return crossing succeeds. -/
theorem adapter_route_relabel_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m : Message :=
      { id := id, kind := .publish, source := src, encoding := some 9, payload := some [] }
    let r23 : Route := { number := 23, source := src, storage := .owned, encoding := 9 }
    let r24 : Route := { number := 24, source := src, storage := .owned, encoding := 9 }
    let cap : Capability := { storage := .owned }
    let h23 : Handle := ⟨r23, cap, by decide⟩
    let h24 : Handle := ⟨r24, cap, by decide⟩
    let toFrame23 : Adapter.Offer :=
      { route := r23, direction := .toFrame, kind := .publish, encoding := some 9,
        maxBytes := 8, copies := 1, allocations := 1 }
    let toClassic24 : Adapter.Offer :=
      { route := r24, direction := .toClassic, kind := .publish, encoding := some 9,
        maxBytes := 8, copies := 1, allocations := 1 }
    let toClassic23 : Adapter.Offer := { toClassic24 with route := r23 }
    let a0 := Adapter.deposit {} .classic m
    let (res1, a1) := Adapter.cross h23 a0 0 (some [toFrame23]) .delivered
    let r23Refused := Adapter.cross h23 a1 1 (some [toClassic24]) .delivered
    let r24Mismatch := Adapter.cross h24 a1 1 (some [toClassic24]) .delivered
    let r23Valid := Adapter.cross h23 a1 1 (some [toClassic23]) .delivered
    res1 = .downstream .delivered (some 1) ∧
    r23Refused = (.refused [.unsupported 23 .publish (some 9)], a1) ∧
    r24Mismatch = (.refused [.routeMismatch (some 23) 24], a1) ∧
    r23Valid.1 = .downstream .delivered (some 2) ∧
    r23Valid.2.live.lookup 1 = none ∧
    r23Valid.2.live.lookup 2 = some ⟨.toFrame, none, m⟩ := by
  decide +kernel

/-- Regression (`def~sdk-owned-frame-adapter-refusal-reason-rule~1`): under
simultaneous copy=0 and allocation=0 budget failures, `Adapter.reasons` names `.undeclaredCopy`
(at least one actual trigger without imposing exhaustive enumeration); when a copy-capable offer
still has zero allocations it names `.undeclaredAllocation`. -/
theorem adapter_reasons_simultaneous_triggers :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m : Message :=
      { id := id, kind := .publish, source := src, encoding := some 9, payload := some [1] }
    let r23 : Route := { number := 23, source := src, storage := .owned, encoding := 9 }
    let cap : Capability := { storage := .owned }
    let h23 : Handle := ⟨r23, cap, by decide⟩
    let zeroBoth : Adapter.Offer :=
      { route := r23, direction := .toClassic, kind := .publish, encoding := some 9,
        maxBytes := 8, copies := 0, allocations := 0 }
    let zeroAlloc : Adapter.Offer := { zeroBoth with copies := 1, allocations := 0 }
    Adapter.reasons h23 .toClassic m [zeroBoth] = [.undeclaredCopy] ∧
    Adapter.reasons h23 .toClassic m [zeroAlloc] = [.undeclaredAllocation] ∧
    !(Adapter.reasons h23 .toClassic m [zeroBoth]).isEmpty := by
  decide +kernel

/-- Missing direct controls on a pull-only binding use the optional convention. -/
theorem unsupported_controls :
    unknown .binding false .activate = .unimplemented ∧
    unknown .binding false .detach = .unimplemented := by decide

namespace Owned

/-- Regression: on `.linkDown` and `.ackLost`, `typedSend` retains sender id 0
with unchanged attributes and payload `[77]` for retry or `releaseSender`, while `.normal`
consumes id 0 and a pre-send codec failure allocates nothing. -/
theorem typed_send_error_retention_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let attrs : Message := { id := mid, kind := .publish, source := src }
    let rt : Route := { number := 23, source := src, storage := .owned, encoding := 9 }
    let cap : Capability := { storage := .owned }
    let h : Handle := ⟨rt, cap, by decide⟩
    let expectedMsg : Message := { attrs with encoding := some 9, payload := some [77] }
    let rDown := typedSend h {} attrs 1 (fun _ => .ok [77]) .linkDown
    let rAck := typedSend h {} attrs 1 (fun _ => .ok [77]) .ackLost
    let rOk := typedSend h {} attrs 1 (fun _ => .ok [77]) .normal
    let rPre := typedSend h {} attrs 1 (fun _ => .error .invalidInput) .normal
    let retryDown := send h rDown.arena 0 .normal
    rDown.code = .unavailable ∧ rDown.retained = some 0 ∧
    (match rDown.arena.live.lookup 0 with
      | some (.sender s) => s.message == expectedMsg
      | _ => false) = true ∧
    retryDown.1 = .ok ∧ retryDown.2.live.lookup 0 = none ∧
    (releaseSender h rDown.arena 0).any (fun a => a.live.lookup 0 == none) = true ∧
    rAck.code = .unknown ∧ rAck.retained = some 0 ∧ rAck.arena.port.queued.length = 1 ∧
    (match rAck.arena.live.lookup 0 with
      | some (.sender s) => s.message == expectedMsg
      | _ => false) = true ∧
    (releaseSender h rAck.arena 0).any (fun a => a.live.lookup 0 == none) = true ∧
    rOk.code = .ok ∧ rOk.retained = none ∧ rOk.arena.live.lookup 0 = none ∧
    rPre = ⟨.invalidArgument, {}, none⟩ := by
  decide +kernel

/-- Regression: a foreign Zero-Copy handle fails `receive` and push sink controls
with `NotFound`, its `close` is a no-op leaving the empty arena open for a valid Owned
allocation, while the real Owned push route keeps its repeat-close callback barrier. -/
theorem foreign_handle_isolation_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [1] }
    let ownRt : Route :=
      { number := 23, source := src, storage := .owned, delivery := .borrowed, encoding := 9 }
    let zcRt : Route :=
      { number := 24, source := src, storage := .zeroCopy, delivery := .borrowed, encoding := 9 }
    let hOwn : Handle := ⟨ownRt, { storage := .owned }, by decide⟩
    let hZc : Handle := ⟨zcRt, { storage := .zeroCopy }, by decide⟩
    let zcClose := manage hZc {} .close
    let aAlloc := (allocate hOwn zcClose.2 m).map Prod.snd |>.getD {}
    let aAtt := (manage hOwn aAlloc (.attach 5)).2
    let aAct := (manage hOwn aAtt .activate).2
    let aSent := (send hOwn aAct 0 .normal).2
    let aRun := ((receive hOwn aSent 0 true).toOption.map Prod.snd).getD {}
    let aSelfClosed := (manage hOwn aRun .close aRun.port.running).2
    (match receive hZc {} 0 false with | .error .notFound => true | _ => false) = true ∧
    manage hZc {} (.attach 5) = (some .notFound, {}) ∧
    manage hZc {} .activate = (some .notFound, {}) ∧
    zcClose = (some .ok, {}) ∧
    (allocate hOwn zcClose.2 m).isSome = true ∧
    aSelfClosed.port.closed = true ∧
    manage hOwn aSelfClosed .close none = (none, aSelfClosed) := by
  decide +kernel

/-- Regression: a revoked retained frame's pending ticket survives an unrelated
second retained callback return and remains completable exactly once; idle `returned` leaves
pending untouched; and a borrowed callback cleans up only its own ticket. -/
theorem returned_preserves_deferred_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m1 : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [1] }
    let m2 : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [2] }
    let rRet : Route :=
      { number := 25, source := src, storage := .owned, delivery := .retained, depth := 2,
        encoding := 9 }
    let hRet : Handle := ⟨rRet, { storage := .owned, depth := 2 }, by decide⟩
    let a0 := (manage hRet ((manage hRet {} (.attach 7)).2) .activate).2
    let a1 := (allocate hRet a0 m1).map (fun (id, a) => (send hRet a id .normal).2) |>.getD {}
    let a2 := (allocate hRet a1 m2).map (fun (id, a) => (send hRet a id .normal).2) |>.getD {}
    let (id1, a3) := match receive hRet a2 0 true with
      | .ok (some id, a) => (id, a)
      | _ => (99, {})
    let a4 := returned hRet a3
    let (t1, a5) := (revoke hRet a4 id1).getD (⟨⟨0, 0, 0⟩, 0⟩, {})
    let aIdle := returned hRet a5
    let (id2, a6) := match receive hRet a5 0 true with
      | .ok (some id, a) => (id, a)
      | _ => (99, {})
    let a7 := returned hRet a6
    let aDone := (completeDeferred hRet a7 t1).getD {}
    -- Borrowed control with preexisting unrelated pending ticket
    let rBor : Route := { rRet with number := 26, delivery := .borrowed }
    let hBor : Handle := ⟨rBor, { storage := .owned, depth := 2 }, by decide⟩
    let tOther : Ticket := ⟨⟨26, 99, 1⟩, 0⟩
    let b0 := (manage hBor ((manage hBor {} (.attach 8)).2) .activate).2
    let b1 := (allocate hBor b0 m1).map (fun (id, a) => (send hBor a id .normal).2) |>.getD {}
    let b2 := match receive hBor b1 0 true with | .ok (_, a) => a | _ => {}
    let bWithPend := { b2 with port := { b2.port with pending := [tOther] } }
    let bAfter := returned hBor bWithPend
    aIdle = a5 ∧
    a7.port.pending = [t1] ∧
    (completeDeferred hRet a7 t1).isSome = true ∧
    (completeDeferred hRet aDone t1).isNone = true ∧
    read a7 id2 = some m2 ∧
    bAfter.port.pending = [tOther] ∧
    bAfter.port.running = none := by
  decide +kernel

end Owned

/-- Regression: an Owned serialized route (`maxBytes = 4`) refuses a fixed send
requirement on Library index 3 at `prepare`/`setup`, while admitting sample-relative `none`
where absent, empty, short (`[11]`), and full (`[1,2,3,4]`) samples all allocate and send
with `.ok`; a Zero-Copy 4-byte route admits fixed index 3 (`producibleExtent = 4`) and refuses
index 4. -/
theorem owned_serialized_extent_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let rtBad : Route :=
      { number := 40, source := src, storage := .owned, maxBytes := 4, encoding := 9,
        paths := [⟨.send, [], some [3]⟩] }
    let rtOk : Route := { rtBad with paths := [⟨.send, [], none⟩] }
    let cap : Capability := { storage := .owned, maxBytes := 4 }
    let h : Handle := ⟨rtOk, cap, by decide⟩
    let mAbs : Message := { id := mid, kind := .publish, source := src }
    let mEmp : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [] }
    let mShort : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [11] }
    let mFull : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9,
        payload := some [1, 2, 3, 4] }
    let zcOk : Route := { rtBad with storage := .zeroCopy }
    let zcBad : Route := { zcOk with paths := [⟨.send, [], some [4]⟩] }
    let zcCap : Capability := { storage := .zeroCopy, maxBytes := 4 }
    let sendsOk := fun m => (Owned.allocate h {} m).any fun (id, a) =>
      (Owned.send h a id .normal).1 == .ok
    Extents.bounded.shortest = 0 ∧
    rtBad.producibleExtent = 0 ∧
    setup rtBad cap = some ⟨40, .failedPrecondition, .requiredExtent .send⟩ ∧
    sendsOk mAbs = true ∧ sendsOk mEmp = true ∧
    sendsOk mShort = true ∧ sendsOk mFull = true ∧
    zcOk.producibleExtent = 4 ∧
    setup zcOk zcCap = none ∧
    setup zcBad zcCap = some ⟨40, .failedPrecondition, .requiredExtent .send⟩ := by
  decide +kernel

/-- Regression (`req~wire-native-alignment-declared~1`): for native layout 3
(size 4, type alignment 4) on over-aligned 8-byte backing, declaring alignment 4 passes setup,
while falsely declaring alignment 8 is refused with `.layout 3`. -/
theorem native_alignment_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let base : Route :=
      { number := 41, source := src, storage := .owned, wire := .native 3 4 4,
        maxBytes := 4, alignment := 4 }
    let badDecl : Route := { base with alignment := 8 }
    let overCap : Capability := { storage := .owned, maxBytes := 4, alignment := 8, layouts := [3] }
    setup base overCap = none ∧
    (admitRoute base overCap).isSome = true ∧
    setup badDecl overCap = some ⟨41, .failedPrecondition, .layout 3⟩ ∧
    admitRoute badDecl overCap = none := by
  decide +kernel

/-- Dual-extent Owned native allocation witness: on an admitted dual-extent `(48, 64)` Owned
native route inspecting exact Library indices `[0, 47]`, BOTH length-48 and length-64 accepted
messages allocate and satisfy `ready` and `consume` for `.send` and `.inspect`, while a path
requirement at index `48` (outside the shortest extent `48`) is refused at `prepare` with
`.requiredExtent`. -/
theorem dual_extent_owned_allocate_both_lengths :
    let src : Uri := ⟨"ecu2", 0x200, 1, 1, 1⟩
    let reply : Uri := ⟨"ecu1", 0x100, 1, 1, 0⟩
    let rt : Route :=
      { number := 42, source := src, sink := some reply, storage := .owned,
        wire := .native 9 16 8, maxBytes := 64, alignment := 8, zeroLength := false,
        extents := some (.dual 48 64),
        paths := [⟨.send, [], none⟩, ⟨.inspect, [], some [0, 47]⟩] }
    let badRt : Route := { rt with paths := [⟨.send, [], none⟩, ⟨.inspect, [], some [48]⟩] }
    let cap : Capability :=
      { storage := .owned, maxBytes := 64, alignment := 8, zeroLength := false,
        backingBytes := 1024, layouts := [9] }
    let h : Handle := ⟨rt, cap, by decide⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let mShort : Message :=
      { id := id, kind := .response, source := src, sink := some reply, requestId := some id,
        encoding := some 0, payload := some (List.replicate 48 0) }
    let mLong : Message :=
      { id := id, kind := .response, source := src, sink := some reply, requestId := some id,
        encoding := some 0, payload := some (List.replicate 64 0) }
    let allocReady := fun m => (Owned.allocate h {} m).any fun (bid, a) =>
      match a.live.lookup bid with
      | some (.sender s) =>
        ready rt s .send && ready rt s .inspect &&
          (consume h s .send).isSome && (consume h s .inspect).isSome
      | _ => false
    prepare badRt cap = some ⟨42, .failedPrecondition, .requiredExtent .inspect⟩ ∧
    rt.producibleExtent = 48 ∧
    (Owned.allocate h {} mShort).isSome = true ∧
    (Owned.allocate h {} mLong).isSome = true ∧
    allocReady mShort = true ∧
    allocReady mLong = true := by
  decide +kernel

/-- Regression: queueing `[11]` then `[12]` and running `pullScan` with fuel 1
accepting only `[12]` releases `[11]` and returns `(.error .resourceExhausted, aAfter)` with
the first ticket completely gone; the second scan from `aAfter` starts at `[12]` and delivers
it; a binding fault after a rejection also returns the post-release arena. -/
theorem pullScan_retry_suffix_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m11 : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [11] }
    let m12 : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [12] }
    let rt : Route :=
      { number := 23, source := src, storage := .owned, depth := 2, encoding := 9 }
    let h : Handle := ⟨rt, { storage := .owned, depth := 2 }, by decide⟩
    let a1 := (Owned.allocate h {} m11).map (fun (id, a) => (Owned.send h a id .normal).2)
      |>.getD {}
    let a2 := (Owned.allocate h a1 m12).map (fun (id, a) => (Owned.send h a id .normal).2)
      |>.getD {}
    let firstTicket : Ticket := ⟨⟨23, 1, 1⟩, 0⟩
    let accepts := fun (m : Message) => m.bytes == [12]
    let (res1, aAfter) := Owned.pullScan h a2 0 accepts .normal 1
    let (res2, aFinal) := Owned.pullScan h aAfter 0 accepts .normal 1
    let (resErr, aErr) := Owned.pullScan h aAfter 0 accepts .overrun 1
    (match res1 with | .error .resourceExhausted => true | _ => false) = true ∧
    !(aAfter.port.tickets.contains firstTicket) ∧
    aAfter.port.queued.length = 1 ∧
    (match res2 with
      | .ok (some id2) => Owned.read aFinal id2 == some m12
      | _ => false) = true ∧
    (match resErr with | .error .dataLoss => true | _ => false) = true ∧
    aErr = aAfter := by
  decide +kernel

/-- Reachable witness: constructs both an Owned closed-with-running-callback
arena and a consistent Zero-Copy closed-with-running-callback pool via real transitions and
verifies actual no-change on outside repeat close in both entry points. -/
theorem entry_points_share_barrier_reachable_witness :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let mid : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let m : Message :=
      { id := mid, kind := .publish, source := src, encoding := some 9, payload := some [1, 2] }
    let ownRt : Route :=
      { number := 50, source := src, storage := .owned, delivery := .borrowed, encoding := 9 }
    let zcRt : Route :=
      { number := 51, source := src, storage := .zeroCopy, delivery := .borrowed, encoding := 9,
        maxBytes := 4, slots := 1 }
    let hOwn : Handle := ⟨ownRt, { storage := .owned }, by decide⟩
    let hZc : Handle := ⟨zcRt, { storage := .zeroCopy, maxBytes := 4, slots := 1 }, by decide⟩
    let a0 := (Owned.manage hOwn ((Owned.manage hOwn {} (.attach 1)).2) .activate).2
    let a1 := (Owned.allocate hOwn a0 m).map (fun (id, a) => (Owned.send hOwn a id .normal).2)
      |>.getD {}
    let aRun := match Owned.receive hOwn a1 0 true with | .ok (_, a) => a | _ => {}
    let aClosed := (Owned.manage hOwn aRun .close aRun.port.running).2
    let p0 := (ZeroCopy.initial hZc).getD { bound := (zcRt, hZc.capability), cells := [] }
    let k : Key := ⟨51, 0, 1⟩
    let pRun := ([.control (.attach 2) none, .control .activate none,
      .grant 2 { m with payload := none }, .edit k (.write [1, 2]),
      .edit k .initializeTail, .edit k (.length (some 2)),
      .send k 51 .normal, .receive 0 true .normal] : List ZeroCopy.Event).foldl
      (ZeroCopy.advance hZc) p0
    let pClosed := ZeroCopy.advance hZc pRun (.control .close pRun.port.running)
    aClosed.port.closed = true ∧ aClosed.port.running.isSome = true ∧
    ZeroCopy.consistent hZc pClosed = true ∧ pClosed.port.closed = true ∧
    pClosed.port.running.isSome = true ∧
    Owned.manage hOwn aClosed .close none = (none, aClosed) ∧
    ZeroCopy.step hZc pClosed (.control .close none) = pClosed ∧
    ZeroCopy.close pClosed none = none := by
  decide +kernel

/-- Fixture: an admitted Owned topic route (source resource `0x9876`, no sink). -/
private def topicRoute : Route :=
  { number := 23, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .owned, encoding := 9 }

/-- Realizable class witness: a topic route with no sink accepts a valid Publish, allocates a
sender block, and completes a successful `Owned.send` transition with one 3-byte copy event
and one queued ticket. -/
theorem topic_route_realizable :
    let h : Handle := ⟨topicRoute, { storage := .owned }, by decide⟩
    let m : Message :=
      { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
        kind := .publish, encoding := some 9, payload := some [2, 4, 6] }
    topicRoute.accepts m = true ∧
    (Owned.allocate h {} m).isSome = true ∧
    (Owned.allocate h {} m).any (fun (id, a) =>
      let (code, b) := Owned.send h a id .normal
      code == .ok && b.live.lookup id == none &&
        b.copies == [⟨0, 1, 3⟩] && b.port.queued.length == 1) = true := by
  decide +kernel

/-- Regression: filling a depth-1 queue shows `.evict` evicts the oldest ticket
and delivers the new one, `.atomic` refuses with `.resourceExhausted` keeping the original
ticket untouched, and multi-receiver `.atomic`/`.wait` without `atomicFanout` fails setup with
`.overflow`. -/
theorem overflow_fanout_enqueue_regression :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x9000⟩
    let rEv : Route :=
      { number := 60, source := src, storage := .owned, depth := 1, receivers := [0],
        policy := .evict }
    let rAt : Route := { rEv with number := 61, policy := .atomic }
    let rMultiAt : Route := { rAt with receivers := [0, 1] }
    let capNoAtomic : Capability :=
      { storage := .owned, policies := [.refuse, .evict, .wait, .atomic], atomicFanout := false }
    let k1 : Key := ⟨60, 1, 1⟩
    let k2 : Key := ⟨60, 2, 1⟩
    let pEv1 := publish rEv {} k1 .normal
    let pEv2 := publish rEv pEv1.port k2 .normal
    let ka1 : Key := ⟨61, 1, 1⟩
    let ka2 : Key := ⟨61, 2, 1⟩
    let pAt1 := publish rAt {} ka1 .normal
    let pAt2 := publish rAt pAt1.port ka2 .normal
    Overflow.evict.evictsOnFull = true ∧
    Overflow.atomic.evictsOnFull = false ∧
    overflowAdmissible rMultiAt capNoAtomic = false ∧
    setup rMultiAt capNoAtomic = some ⟨61, .invalidArgument, .overflow⟩ ∧
    pEv2.code = .ok ∧ pEv2.exposed = [0] ∧ pEv2.port.queued = [⟨k2, 0⟩] ∧
    droppedOnEnqueue rEv pEv1.port [0] = [⟨k1, 0⟩] ∧
    pAt2.code = .resourceExhausted ∧ pAt2.exposed = [] ∧
    pAt2.port.queued = [⟨ka1, 0⟩] := by
  decide +kernel

namespace HammerFixA1

private def pullOnlyCap : Capability :=
  { storage := .owned, methods := [.pull], depth := 4, slots := 4, maxBytes := 256, alignment := 8
    policies := [.refuse], backingBytes := 4096, writable := 256 }

private def pullRoute : Route :=
  { number := 1, source := ⟨"ecua", 1, 1, 1, 0x8000⟩, storage := .owned, delivery := .pull
    depth := 2, slots := 2, maxBytes := 64, alignment := 8, receivers := [0], policy := .refuse
    paths := [{ path := .send, complement := [] }] }

private def pullHandle : Handle := ⟨pullRoute, pullOnlyCap, by decide⟩

/-- Regression on the fixture: a push take on the pull-only binding answers
`Unimplemented` open or closed, the pull take is unchanged, and a pull route's detach keeps
`FailedPrecondition`. -/
theorem h2_01_checked_take_regression :
    takeNextChecked pullHandle {} 0 true .normal .binding = .error .unimplemented ∧
    takeNextChecked pullHandle { closed := true } 0 true .normal .binding =
      .error .unimplemented ∧
    takeNextChecked pullHandle {} 0 false .normal .binding = .ok (none, {}) ∧
    (controlChecked pullHandle { sink := some 7, startup := false } .binding .detach).1 =
      some .failedPrecondition :=
  ⟨rfl, rfl, rfl, rfl⟩

end HammerFixA1

end Transport

end UPProtocol
