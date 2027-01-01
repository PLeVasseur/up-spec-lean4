import UPProtocol.Spec.Profile
import UPProtocol.Thm.Profile
import UPProtocol.Examples.Profile.Execution.Protobuf
import UPProtocol.Examples.Profile.Execution.Rpc
import UPProtocol.Examples.Profile.Transport.Iceoryx2
import UPProtocol.Examples.Profile.Transport.LoLa
import UPProtocol.Examples.Profile.Transport.Owned
import UPProtocol.Examples.Profile.Transport.ReturnBank
import UPProtocol.Examples.Profile.Transport.Routes
import UPProtocol.Examples.Profile.Wires.Identity
import UPProtocol.Examples.Profile.Wires.Native
import UPProtocol.Examples.Profile.Wires.Rpc
import UPProtocol.Examples.Profile.Wires.Sender
import UPProtocol.Examples.Profile.Wires.Serialized

/-!
# Executable Profile Layer walkthrough (L1 Step 2)

Follow frames from route admission through metadata and wire checks to RPC completion.
Paired controls expose which check refused a frame.

## Main definitions
Named fixtures exercise profile route admission, budgeted owned/LoLa pools, tracked
zero-copy completions, iceoryx2 wipe-before-return, return-bank provisioning/occupancy/
coherence, role-bound E2E senders, receiving-plan diagnostics, bounded XCDR2 evolution,
ordered native checks and Value evidence, and profile RPC deadlines, ingress counters,
and independent lease drops.

## Main theorems
See `UPProtocol.Thm.Profile` for the corresponding general proofs.

## up-spec References
* `safety/requirements/up-rust/up-l1/payload-paths/route-admission-and-refusals.adoc`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/receiving-declarations.adoc`
* `safety/requirements/up-rust/up-l1/integrity/native-protection-composition.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-response-admission-and-outcomes.adoc`
-/

namespace UPProtocol.Profile.Examples

open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes
open UPProtocol.Profile.Transport.Owned
open UPProtocol.Profile.Transport.ZeroCopy
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Profile.Transport.Iceoryx2
open UPProtocol.Profile.Transport.ReturnBank

/-! ## 1. Profile transport admission, custody and return -/

private def srcUri : UPProtocol.Transport.Uri := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩
private def baseId : UPProtocol.Transport.Id := ⟨0x01930000000071E6, 0x9342EF17E6C3D410⟩

private def serRoute : Route :=
  { number := 10, source := srcUri, sink := none, storage := .owned,
    wire := .serialized, encoding := 1, maxBytes := 32, alignment := 8,
    fixed := true, zeroLength := false }

private def noZeroCap : Capability :=
  { storage := .owned, maxBytes := 64, alignment := 16, zeroLength := false,
    backingBytes := 1024 }

private def ownedCap : Capability :=
  { storage := .owned, maxBytes := 64, alignment := 16, zeroLength := true,
    backingBytes := 1024 }

private def zcRoute : Route :=
  { number := 11, source := srcUri, sink := none, storage := .zeroCopy,
    wire := .serialized, encoding := 1, maxBytes := 32, alignment := 8,
    receivers := [1, 2], fixed := true, zeroLength := true }

private def zcCap : Capability :=
  { storage := .zeroCopy, maxBytes := 64, alignment := 16, zeroLength := true,
    backingBytes := 1024 }

-- PA4 requires receive support for empty payloads. Only a positive sender floor
-- permits a send-only route to use noZeroCap.
#guard wireMinimum .serialized .receive = 0
#guard wireMinimum .serialized .sendOnly = 0
#guard wireMinimum .serialized .sendOnly (some 8) = 8
#guard prepareProfile .receive serRoute noZeroCap =
  some ⟨10, .invalidArgument, .receiveMinimum 0⟩
#guard setupProfile .receive serRoute noZeroCap =
  some ⟨10, .invalidArgument, .receiveMinimum 0⟩
#guard setupProfile .receive serRoute ownedCap = none
#guard setupProfile .sendOnly serRoute noZeroCap =
  some ⟨10, .invalidArgument, .receiveMinimum 0⟩
#guard setupProfile .sendOnly serRoute noZeroCap (some 8) = none
#guard (admitProfileRoute .receive serRoute ownedCap).isSome
#guard (admitProfileRoute .receive serRoute noZeroCap).isNone

-- Bind typed reads to the message and its admitted route.
private def emptyMsg : UPProtocol.Transport.Message :=
  { id := baseId, source := srcUri, kind := .publish, encoding := none, payload := none }
private def wrongEncMsg : UPProtocol.Transport.Message :=
  { emptyMsg with encoding := some 99, payload := some [1, 2] }
private def goodMsg : UPProtocol.Transport.Message :=
  { emptyMsg with encoding := some 1, payload := some [7] }

private def readEvidence (r : Route) (m : Message) : ReadEvidence :=
  { decoded := some { attributes := { m with payload := none }, present := some m.payload.isSome,
                      format := r.metadataFormat, wire := some r.wire, family := some r.family,
                      layout := some r.metadataLayout } }

#guard (admitProfileRoute .receive serRoute ownedCap).any fun h =>
  let read := fun m => readFrameObserved h m true Except.ok (readEvidence h.core.route m)
  (read emptyMsg).event == .payloadAbsent &&
    (read wrongEncMsg).event == .encodingMismatch 1 (some 99) &&
    (read goodMsg).event == .accepted

-- Forgotten owners stay charged against the receiver budget.
private def ownedBudget : OwnedBudget :=
  { senderLimit := 1, receiverLimit := 1, returnLimit := 1, workLimit := 4,
    separateSenderArena := false, senderBackingBytes := 64 }
private def badOwnedBudget : OwnedBudget :=
  { ownedBudget with senderBackingBytes := 16 }

#guard (admitProfileRoute .bidirectional serRoute ownedCap).any fun h =>
  (initBudgeted h badOwnedBudget).toOption.isNone &&
  match initBudgeted h ownedBudget with
  | .error _ => false
  | .ok ba0 =>
    match allocateBudgeted ba0 goodMsg with
    | .error _ => false
    | .ok (sid, ba1) =>
      let overSend := (allocateBudgeted ba1 goodMsg).toOption.isNone
      let (_, ba2) := sendBudgeted ba1 sid .normal
      match receiveBudgeted ba2 0 false with
      | .error _ => false
      | .ok (some rid, ba3) =>
        match forgetOwner ba3 rid with
        | .error _ => false
        | .ok ba4 =>
          overSend && chargedReceivers ba4 == 1 &&
            match receiveBudgeted ba4 0 false with
            | .error .receiverBudgetExhausted => true
            | _ => false
      | _ => false

-- Completion is per ticket. The last ticket also releases the shared physical slot.
#guard (admitRoute zcRoute zcCap).any fun h =>
  match initTracked h with
  | none => false
  | some tp0 =>
    let (code, p1) := UPProtocol.Transport.ZeroCopy.encode h tp0.pool goodMsg 2
      (fun _ => .ok [1, 2])
    let p2 := UPProtocol.Transport.ZeroCopy.advance h p1 (.receive 1 false .normal)
    let p3 := UPProtocol.Transport.ZeroCopy.advance h p2 (.receive 2 false .normal)
    match p3.port.held with
    | [t2, t1] =>
      let p4 := UPProtocol.Transport.ZeroCopy.advance h p3 (.drop t1)
      let p5 := UPProtocol.Transport.ZeroCopy.advance h p4 (.drop t2)
      let tp5 := { tp0 with pool := p5 }
      match completeTracked h tp5 t1 with
      | none => false
      | some tp6 =>
        let dupRefused := (completeTracked h tp6 t1).isNone
        match completeTracked h tp6 t2 with
        | none => false
        | some tp7 =>
          code == .ok && dupRefused && tp5.counts == {} &&
            tp6.completions == [⟨t1, t1.receiver, false⟩] &&
            tp6.counts == ⟨1, 1⟩ && tp7.counts == ⟨2, 2⟩ && tp7.completions.length == 2 &&
            tp7.completions.head? == some ⟨t2, t2.receiver, true⟩
    | _ => false

-- LoLa fixes owner and work limits at setup and records each completion once.
private def lolaLimits : UPProtocol.Transport.LoLa.Limits :=
  { metadata := 8, payload := 32, alignment := 8, metadataRequired := true }
private def lolaBudget : LoLaBudget := { ownerLimit := 1, workLimit := 2, returnLimit := 1 }
private def unfixedRoute : Route := { zcRoute with fixed := false }
private def badLolaSample : Bytes := [0, 0, 0]

#guard (admitProfileRoute .receive unfixedRoute zcCap).any fun h =>
  (rustSetup h lolaLimits 64 [] lolaBudget).isNone
#guard (admitProfileRoute .receive zcRoute zcCap).any fun h =>
  (rustSetup h { lolaLimits with metadataRequired := false } 64 [] lolaBudget).isNone &&
  (rustSetup h lolaLimits 64 [] { lolaBudget with workLimit := 0 }).isNone &&
  match rustSetup h lolaLimits 64 [] lolaBudget with
  | none => false
  | some cfg =>
    let r0 : Receiver cfg := { queue := [badLolaSample, badLolaSample] }
    let (res1, r1) := pull cfg (fun _ => none) false r0
    res1 == .ownerLimit && r1.pending == [(0, badLolaSample)] &&
      r1.counts == [(11, .envelope)] && r1.queue == [badLolaSample] && r1.releases == {} &&
      match complete r1 0 with
      | none => false
      | some afterComp =>
        afterComp.completions == [⟨0, 11⟩] && afterComp.releases == ⟨1, 1⟩ &&
          (complete afterComp 0).isNone

-- A mismatched routing hint retains the complete sample until the next receive.
-- Revisit validates the actual metadata, using the remainder of the same work budget.
private def lolaRevisit (work : Nat) (tag : UInt8) : Bool :=
  (admitProfileRoute .receive zcRoute zcCap).any fun ph =>
    (rustSetup ph lolaLimits 64 [] ⟨2, work, 2⟩).any fun cfg =>
      let sample := fun hint byte =>
        let p := UPProtocol.Transport.LoLa.partsOf { goodMsg with source := hint } [byte]
        UPProtocol.Transport.LoLa.assemble p (UPProtocol.Transport.LoLa.header p 64 8)
      let held := sample { srcUri with authority := "device2" } tag
      let next := sample srcUri 1
      let parse : Bytes → Option Decoded := fun bs =>
        if bs == [1] then
          some { attributes := { goodMsg with payload := none }, present := some true }
        else none
      let (_, kept) := pull cfg parse true { queue := [held] }
      kept.retained == [(0, 11, held)] && chargedOwners kept == 1 && kept.counts.isEmpty &&
        (revisit cfg parse { kept with queue := [next] } 0).any fun (result, after) =>
          after.retained.isEmpty && after.releases == {} &&
            if tag == 1 then
              result == .frame 0 goodMsg && after.held == [(0, held)] && after.queue == [next]
            else
              after.pending == [(0, held)] && after.counts == [(11, .element .decode)] &&
                if work == 1 then result == .workLimit && after.queue == [next] && after.next == 1
                else result == .frame 1 goodMsg && after.held == [(1, next)] &&
                  after.next == 2 && chargedOwners after == 2

#guard lolaRevisit 1 1
#guard lolaRevisit 1 0 && lolaRevisit 2 0

-- The iceoryx2 grant covers the entire metadata, alignment gap and payload region.
private def ioxLimits : UPProtocol.Transport.Iceoryx2.Limits :=
  { order := .littleEndian, alignment := 8, metadata := 16, payload := 32,
    addressMax := 2^64 - 1, objectMax := 2^63 - 1, alignmentMax := 2^63 }
private def decMeta : Decoded :=
  { format := 0, attributes := { goodMsg with payload := none },
    present := some true }

-- req~ssr-binding-iceoryx2-metadata-record-token-inside~1
-- req~ssr-binding-iceoryx2-frame-wipe~1
-- SL11 and SL29. E03 carries the request token "abc" after one format byte.
-- Moving its span left by one byte keeps it in bounds but changes its contents.
private def requestTokenWipe : Bool :=
  (UPProtocol.Transport.ZeroCopy.initial e03SendHandle.core).any fun p =>
    let ch := e03CheckedChannel
    (ch.grantTransmit p 64 128 4 2 e03RequestMsg).toOption.any fun grant =>
      let bs := [0, 97, 98, 99]
      let write := fun span => ch.writeTransmit grant e03Decoded bs [9, 8] span
      (match ch.publishTransmit grant with | .error .notInitialized => true | _ => false) &&
        (write none).isNone && (write (some (0, 3))).isNone &&
        (write (some (2, 3))).isNone &&
        (write (some (1, 3))).any fun st =>
          st.grantAttrs.token == some "abc" && st.tokenSpan == some (1, 3) &&
          st.region.take 4 == bs &&
          (match ch.publishTransmit { st with tokenSpan := some (0, 3) } with
           | .error .frameInvalid => true | _ => false) &&
          ((ch.publishTransmit st).toOption.any fun out =>
            out.code == .ok && (ch.returnUnsent out.state).isNone &&
              (selfAdmission ch.limits ch.handle ch.decode out.frame).toOption ==
                some e03RequestMsg) &&
          (wipeUnsent st).any fun wiped =>
            wiped.phase == .wiped && wiped.region == List.replicate 55 0 &&
            (ch.returnUnsent st).any fun ret =>
              ret.phase == .returnedWiped && ret.grantAttrs.token.isNone &&
              ret.tokenSpan.isNone && ret.metadata.isNone && ret.frame.isNone &&
              ret.region == wiped.region && ret.pool.live.isEmpty

#guard requestTokenWipe

-- Even another admissible channel cannot publish a grant with different limits.
#guard
  let other : BoundChannel :=
    { e03CheckedChannel with limits := { e03Limits with metadata := 17 }, limitsMatched := rfl }
  (UPProtocol.Transport.ZeroCopy.initial e03SendHandle.core).any fun p =>
      (e03CheckedChannel.grantTransmit p 64 128 4 2 e03RequestMsg).toOption.any fun g =>
        (e03CheckedChannel.writeTransmit g e03Decoded [0, 97, 98, 99] [9, 8] (some (1, 3))).any
          fun st =>
            match other.publishTransmit st with
            | .error .routeMismatch => (e03CheckedChannel.publishTransmit st).isOk
            | _ => false

-- Wiping also removes the distinction between two different in-record token values.
private def tokenRegion (token : String) : Option Bytes := do
  let attrs := { e03RequestMsg with token := some token }
  let md := { e03Decoded with attributes := { attrs with payload := none } }
  let bs := 0 :: tokenUtf8 token
  let codec : MetadataDecoder := fun raw => if raw == bs then some md else none
  let pool ← UPProtocol.Transport.ZeroCopy.initial e03SendHandle.core
  let g ← (grantTransmit e03SendHandle codec pool e03Limits 64 128 4 2 attrs).toOption
  let st ← writeTransmit g md bs [9, 8] (some (1, 3))
  guard (st.region.take 4 == bs)
  return (← returnUnsent st).region

#guard (tokenRegion "abc").any fun a =>
  a == List.replicate 55 0 && tokenRegion "xyz" == some a

-- Protected native response routes permit two sizes. The 48-byte header-only
-- answer and the 64-byte Value are valid. Sizes 16 and 56 are refused,
-- and the branch is selected by extent (or, when `H = E`, only by an explicit header selector).
private def pa5Resp (n : Nat) : Message :=
  { id := ⟨0x03E87000, 0x8000000000000001⟩, kind := .response,
    source := ⟨"ecu2", 0x200, 1, 1, 1⟩, sink := some ⟨"ecu1", 0x100, 1, 1, 0⟩,
    requestId := some ⟨0x03E87000, 0x8000000000000001⟩, encoding := some 0,
    payload := some (List.replicate n 0) }
#guard pa5AdmittedHandle.any fun ph =>
  ph.core.route.extents == some (.dual 48 64) &&
  ph.acceptsSend (pa5Resp 48) && ph.acceptsSend (pa5Resp 64) &&
  !ph.acceptsSend (pa5Resp 16) && !ph.acceptsSend (pa5Resp 56)
#guard classifyProtectedResponse 48 64 48 == .headerOnlyAnswer &&
  classifyProtectedResponse 48 64 64 == .value &&
  classifyProtectedResponse 48 64 56 == .invalidExtent &&
  classifyProtectedResponse 48 48 48 == .needsHeaderSelector &&
  classifyProtectedResponse 48 48 48 (some true) == .value

-- R03. On the checked E03 route a declared sender minimum of 8 bytes makes a
-- two-byte payload unwritable, while the same write succeeds without that floor.
private def e03Write (ph : ProfileHandle) : Bool :=
  match UPProtocol.Transport.ZeroCopy.initial ph.core with
  | none => false
  | some p0 =>
    match grantTransmit ph e03PrefixedDecoder p0 e03Limits 64 128 4 2 e03RequestMsg with
    | .error _ => false
    | .ok st0 => (writeTransmit st0 e03Decoded [0, 0x61, 0x62, 0x63] [9, 8] (some (1, 3))).isSome
#guard (e03CheckedHandle .sendOnly (some 8)).any fun ph => ph.sendFloor == 8 && !e03Write ph
#guard e03Write e03SendHandle

-- Reconcile the two floor declarations before the checked write.
#guard [(some 8, none), (none, some 8), (some 8, some 8)].all fun (inner, outer) =>
  (admitProfileSpec .rpcRequest .sendOnly e03Route e03Cap (.wire .serialized inner) outer).any
    fun ph => ph.sendFloor == 8 && !e03Write ph
#guard (admitProfileSpec .rpcRequest .sendOnly e03Route e03Cap
  (.wire .serialized (some 4)) (some 8)).isNone

-- Decoder failure is distinct from skipped decoding and raw forwarding.
#guard (admitProfileRoute .bidirectional serRoute ownedCap).any fun ph =>
  let ev := readEvidence ph.core.route goodMsg
  let failed := readFrameObserved ph goodMsg true (fun _ => .error .invalidInput) ev
  let mismatch := readFrameObserved ph wrongEncMsg true Except.ok ev
  let raw := readFrameObserved ph wrongEncMsg false Except.ok { decoded := none }
  failed.event == .codecFailed .invalidInput && failed.read.calls == 1 &&
    mismatch.event == .routeRejected && mismatch.read.calls == 0 &&
    !ph.acceptsSend wrongEncMsg && ph.acceptsForward wrongEncMsg &&
    raw.event == .accepted && raw.read.calls == 0 && raw.read.value == some wrongEncMsg

-- Protected receivers need a detector deadline. Local endpoint timing can differ,
-- while the route identity must keep a single wire form and metadata layout.
private def profileEnvelope : SetupEnvelope :=
  { aggregateH := 2, activeEndpoints := 2, extraEndpoints := 4, endpointsS := 6,
    managerBound := 6, ownerRowsReserved := 2, endpointRecordsReserved := 6,
    requestFlagsReserved := 12, returnContextsReserved := 2, managerContextsReserved := 6,
    queueBounds := some (4, 8, 8), subStorage := 24, retStorage := 48,
    contextStacksBounded := true, controlRecordsBounded := true }

#guard
  let check := fun ds => setupTransportProfile ds zcCap {} profileEnvelope ⟨true, true⟩
  let rx : RouteDeclaration := { direction := .receive, route := zcRoute, endpoint := 3 }
  let detector := { rx with serializedE2E := true }
  let timed := { detector with qos.deadlineNs := some 1024 }
  let localOnly := { timed with endpoint := 4, qos.deadlineNs := some 2000 }
  let other := { localOnly with route.metadataLayout := 1 }
  check [detector] == some ⟨11, .invalidArgument, .detectorDeadline [] [3]⟩ &&
    check [{ detector with qos.eventOnly := true }] ==
      some ⟨11, .invalidArgument, .detectorDeadline [3] [3]⟩ &&
    check [{ detector with direction := .sendOnly }] == none &&
    check [{ timed with qos.deadlineNs := some 1023 }] ==
      some ⟨11, .invalidArgument, .shortDeadline 1023⟩ &&
    check [timed, localOnly] == none && check [other] == none &&
    check [timed, other] == some ⟨11, .invalidArgument, .payloadConflict "route_form"⟩

-- Exercise the admitted drop-oldest policy on a full queue.
#guard
  let d : RouteDeclaration :=
    { direction := .bidirectional, route := serRoute, qos.overflow := some .dropOldest }
  let cap := { ownedCap with policies := [Overflow.refuse, .evict] }
  (admitIntegratedSetup [d] cap {} profileEnvelope ⟨true, true⟩).toOption.any fun ih =>
    ih.plan.any fun p => p.payload.toOption.any fun n =>
      let old : Key := ⟨10, 0, 1⟩
      let fresh : Key := ⟨10, 1, 1⟩
      let full : Port := { queued := [⟨old, 0⟩] }
      let out := publish n.route full fresh .normal
      droppedOnEnqueue n.route full [0] == [⟨old, 0⟩] && out.code == .ok &&
        out.port.queued == [⟨fresh, 0⟩]

-- Return bank provisioning requires at least two extra endpoints per aggregate credit.
private def okProv : EndpointProvision :=
  { activeEndpoints := 1, extraEndpoints := 4, routeBudgets := [(1, 1), (2, 1)],
    aggregateH := 2, bounds := ⟨2, 3, 3⟩, subStorage := 10, retStorage := 15 }
private def badExtraProv : EndpointProvision := { okProv with extraEndpoints := 3 }
private def overRouteProv : EndpointProvision :=
  { okProv with routeBudgets := [(1, 2), (2, 1)] }

#guard (provisionEndpoints okProv).isOk
#guard match provisionEndpoints badExtraProv with
  | .error (.insufficientExtraEndpoints 3 4) => true
  | _ => false
#guard match provisionEndpoints overRouteProv with
  | .error (.routeBudgetsExceedH 3 2) => true
  | _ => false

-- once faulted, contradictory or duplicate fault evidence is rejected.
private def faultedBank : Bank :=
  let b0 := initial 1 1
  let b1 := step b0 { actor := .transport, action := .arrive, cell := 0, endpoint := ⟨0, 0⟩ }
  let b2 := step b1 { actor := .transport, action := .debit, cell := 0, endpoint := ⟨0, 0⟩ }
  let b3 := step b2 { actor := .transport, action := .reserve, cell := 0, endpoint := ⟨0, 0⟩ }
  let b4 := step b3 { actor := .transport, action := .pin, cell := 0, endpoint := ⟨0, 0⟩ }
  let b5 := step b4 { actor := .transport, action := .pop, cell := 0, endpoint := ⟨0, 0⟩ }
  let b6 := step b5 { actor := .holder 0, action := .drop, cell := 0, endpoint := ⟨0, 0⟩ }
  let b7 := step b6 { actor := .worker 0 1, action := .claim, cell := 0, endpoint := ⟨0, 0⟩ }
  let b8 := step b7 { actor := .worker 0 1, action := .request, cell := 0, endpoint := ⟨0, 0⟩ }
  let b9 := step b8 { actor := .worker 0 1, action := .arbitrate, cell := 0, endpoint := ⟨0, 0⟩ }
  let b10 := step b9 { actor := .worker 0 1, action := .grant, cell := 0, endpoint := ⟨0, 0⟩ }
  let b11 := step b10 { actor := .worker 0 1, action := .acquire, cell := 0, endpoint := ⟨0, 0⟩ }
  step b11 (Event.mk (.worker 0 1) (.fault .uncertain) 0 ⟨0, 0⟩ none)

#guard (faultedBank.cells[0]?.map Owner.phase) = some .fault
#guard (faultedBank.cells[0]?.map Owner.faults) = some [.uncertain]
#guard outcome faultedBank (Event.mk (.worker 0 1) (.fault .uncommittedQuiescent) 0 ⟨0, 0⟩ none) =
  .disabled
#guard outcome faultedBank (Event.mk (.worker 0 1) (.fault .uncertain) 0 ⟨0, 0⟩ none) = .disabled

/-! ## 2. Wire identity, sender binding, arbitration and native access -/

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Identity
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Serialized
open UPProtocol.Profile.Wires.Native

private def pubRouteKey : RouteKey := ⟨.publish, 0x8001, none, .explicitNone⟩
private def pubRawSrc : RawSource := ⟨"pub.example", 1, 1, 1, 0x8001⟩
private def pubRel : Relation := ⟨"publisher", pubRawSrc, pubRouteKey, .unconfigured⟩
private def validPubPlan : Plan := ⟨pubRouteKey, [pubRel], .unconfigured⟩

-- Receiver faults name all affected sources. Relation faults keep the sending role.
private def invalidEmptyPlan : Plan :=
  ⟨⟨.publish, 0x0001, none, .explicitNone⟩, [], .unconfigured⟩
private def missingLocPlan : Plan :=
  ⟨⟨.publish, 0x8001, none, .missing⟩, [pubRel], .unconfigured⟩
private def badPeerPlan : Plan :=
  ⟨⟨.publish, 0x8001, none, .named "a.example"⟩,
   [⟨"publisher", ⟨"", 1, 1, 1, 0x8001⟩, ⟨.publish, 0x8001, none, .explicitNone⟩,
     .unconfigured⟩],
   .name "a.example"⟩

#guard (validate invalidEmptyPlan).toOption.isNone
#guard match validateReceiving ⟨"sub-role", validPubPlan⟩ with
  | .ok vp => vp.ids.length == 1
  | .error _ => false
#guard match validateReceiving ⟨"sub-role", missingLocPlan⟩ with
  | .error iss => iss.receivingRole == "sub-role" && iss.sendingRole.isNone &&
      iss.origin == .receiver && iss.affectedSenders == [pubRawSrc] &&
      iss.problem == .missingLocality
  | .ok _ => false
#guard match validateReceiving ⟨"sub-role", badPeerPlan⟩ with
  | .error iss => iss.receivingRole == "sub-role" && iss.sendingRole == some "publisher" &&
      iss.origin == .senderRelation "publisher" &&
      iss.affectedSenders == badPeerPlan.senders.map Relation.sender &&
      iss.problem == .localityConflict
  | .ok _ => false

private def twin (n : Nat) : Relation :=
  ⟨"publisher",⟨"",n,1,1,0x8001⟩,pubRouteKey,.unconfigured⟩
#guard [[twin 1,twin 2],[twin 2,twin 1]].all fun rs =>
  let bad := {missingLocPlan with senders := rs}
  match validateReceiving ⟨"subscriber",bad⟩ with
  | .error e => e.origin == .receiver && e.affectedSenders == rs.map Relation.sender &&
      e.sendingRole.isNone && e.receivingRole == "subscriber" && e.problem == .missingLocality
  | _ => false
#guard
  let rs := [pubRel,twin 1,twin 2]
  let bad : Plan := ⟨pubRouteKey,rs,.name "local"⟩
  match validateReceiving ⟨"subscriber",bad⟩ with
  | .error e => e.origin == .receiver && e.affectedSenders == [(twin 1).sender,(twin 2).sender]
  | _ => false

-- The fixed sink is a receiver obligation even with no declared sender.
private def emptySinkRefused (kind : UMessageType) (resource dest : Nat) : Bool :=
  let k : RouteKey := ⟨kind, resource, some ⟨"", 1, 1, 1, dest⟩, .explicitNone⟩
  match validateReceiving ⟨"receiver", ⟨k, [], .name "local"⟩⟩ with
  | .error e => e.origin == .receiver && e.route == k && e.receivingRole == "receiver" &&
      e.affectedSenders.isEmpty && e.problem == .authorityMismatch
  | _ => false
#guard emptySinkRefused .request 1 1 && emptySinkRefused .notification 0x8001 0

-- The role-bound sender derives ID, refuses mismatched supplied ID, preserves binding.
private def sendRole : SendingRole := ⟨"publisher", pubRouteKey, pubRawSrc, .unconfigured⟩
private def expectedPubId : Nat := (deriveID pubRouteKey pubRawSrc).getD 0

#guard match openBoundSender sendRole (some expectedPubId) (some 100) (some 1) with
  | .ok bs => bs.derivedID == expectedPubId && bs.sender.dataID.toNat == expectedPubId
  | .error _ => false
#guard match openBoundSender sendRole (some (expectedPubId + 1)) (some 100) (some 1) with
  | .error (.idMismatch "publisher" exp sup) => exp == expectedPubId && sup == expectedPubId + 1
  | _ => false
#guard match openBoundSender sendRole none (some 100) (some 1) with
  | .ok bs => bs.sender.dataID.toNat == expectedPubId
  | .error _ => false

-- The evolved XCDR2 writer adds a u32 to a u8 reader schema and needs 48 bytes.
-- The smaller 44-byte envelope only covers the reader output.
private def xcdrF1 : UPProtocol.Wires.XCDR2.Field := ⟨"a", .u8, [], true, none⟩
private def xcdrF2 : UPProtocol.Wires.XCDR2.Field := ⟨"b", .u32, [], false, none⟩
private def xcdrEp : UPProtocol.Wires.XCDR2.Endpoint :=
  { reader := [xcdrF1], alternatives := [[xcdrF1, xcdrF2]], maxSize := 64 }
private def evolvedContract : UPProtocol.Wires.Serialized.Contract UPProtocol.Wires.XCDR2.Value :=
  UPProtocol.Wires.Serialized.xcdrContract xcdrEp 0xf001 false false
private def evolvedDep : UPProtocol.Wires.Rpc.Deployment :=
  ⟨none, [(0xf002, ⟨0xf001, 3, 2, none, none⟩)]⟩
private def comp44 : UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.XCDR2.Value :=
  { inner := evolvedContract, deployment := evolvedDep,
    outer := 0xf002,
    kind := .topic, maxExtent := 44, routeBound := 64, policy := ⟨evolvedDep, [(0xf002, 44)], []⟩ }
private def comp48 : UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.XCDR2.Value :=
  { comp44 with maxExtent := 48, policy := ⟨evolvedDep, [(0xf002, 48)], []⟩ }

#guard !UPProtocol.Wires.Serialized.setup comp44
#guard UPProtocol.Wires.Serialized.setup comp48

-- An advisory or membership refusal at D leaves the call pending. The
-- first decision strictly after D closes it. An equal-time terminal success at D wins.
private def rpcKey : RouteKey := ⟨.response, 0x0001, none, .explicitNone⟩
private def rpcSrc : RawSource := ⟨"srv.example", 2, 1, 1, 0x0001⟩
private def rpcRel : Relation := ⟨"server", rpcSrc, rpcKey, .unconfigured⟩
private def rpcPlan : Plan := ⟨rpcKey, [rpcRel], .unconfigured⟩
private def rpcTie : UPProtocol.Wires.Rpc.Tenure := ⟨1, 7, 0⟩
private def rpcClient : UPProtocol.Wires.Rpc.Client :=
  { tenure := rpcTie, plan := rpcPlan, clientID := 1,
    sent := ⟨0, 0⟩, deadline := 100 }

#guard match UPProtocol.Wires.Rpc.correlate rpcClient rpcTie with
  | none => false
  | some tok =>
    let advAtD := arbitrateStep (α := Nat) rpcClient (some 100)
      (.arrival tok (.ok (.advisory 3)))
    let advLater := arbitrateStep (α := Unit) advAtD.call (some 101) .timer
    let memAtD := arbitrateStep (α := Nat) rpcClient (some 100)
      (.arrival tok (.error .membership))
    let memLater := arbitrateStep (α := Nat) rpcClient (some 101)
      (.arrival tok (.error .membership))
    let okAtD := arbitrateStep (α := Nat) rpcClient (some 100)
      (.arrival tok (.ok (.value 42)))
    advAtD.call.openCall && advAtD.timeout.isNone &&
      !advLater.call.openCall && advLater.timeout == some (.advisory 3) &&
      memAtD.call.openCall && memAtD.timeout.isNone &&
      !memLater.call.openCall && memLater.timeout == some .deadline &&
      memLater.call.last.isNone &&
      !okAtD.call.openCall && okAtD.timeout.isNone

-- native profile setup, check order (writer BEFORE alignment),
-- and NC2 ValueEvidence gate keeping RPC call open.
private def directTrustOK : UPProtocol.Wires.Native.Trust :=
  { readerLevel := 2, writerLevel := some 2, serviceLevel := 2, bilateral := true }
private def directTrustLow : UPProtocol.Wires.Native.Trust :=
  { readerLevel := 2, writerLevel := some 1, serviceLevel := 2, bilateral := false }
private def directTrustMismatch : UPProtocol.Wires.Native.Trust :=
  { readerLevel := 2, writerLevel := some 3, serviceLevel := 2, bilateral := true }

private def nativeIdent : UPProtocol.Wires.Native.Identity :=
  { typeID := "DemoVal", size := 16, alignment := 8,
    layout := .scalar .u64 2 16, abi := "abi-v1", littleEndian := true }
private def nativeAgr : UPProtocol.Wires.Native.Agreement :=
  { route := "demo-native", expected := nativeIdent, built := nativeIdent,
    encoding := 0xf010, release := none, peerGeneration := 1,
    deployment := ⟨some 0xf010, [(0xf011, ⟨0xf001, 1, 1, none, none⟩)]⟩,
    path := .direct directTrustOK, copyService := none }

-- Check the Rust record, domain, one-way policy at equal levels and 64-bit address space.
private def ctx : ProfileContext :=
  { record := ⟨profileName, 0xf010, some 0xf010⟩, domain := .rustOnly,
    ports := ⟨2, some 2, 2, some .oneWay, false⟩, addressLimit := 2^64,
    peerWriter := some ⟨nativeIdent, 1, none⟩ }

#guard setupNativeProfile ctx nativeAgr 0 = none
#guard setupNativeProfile ctx { nativeAgr with path := .direct directTrustLow } 0 =
  some ⟨"demo-native", "DemoVal", .insufficientDirectWriter 2 1⟩
#guard setupNativeProfile ctx { nativeAgr with path := .direct directTrustMismatch } 0 =
  some ⟨"demo-native", "DemoVal", .bilateralLevelMismatch 2 3 2⟩
#guard setupNativeProfile ctx { nativeAgr with path := .copy 64 128 false true } 0 =
  some ⟨"demo-native", "DemoVal", .copyUnreserved⟩
#guard setupNativeProfile ctx { nativeAgr with path := .copy 64 128 true false } 0 =
  some ⟨"demo-native", "DemoVal", .copyMechanismUnstable⟩
#guard setupNativeProfile ctx { nativeAgr with path := .copy 66 128 true true } 0 =
  some ⟨"demo-native", "DemoVal", .copyMisaligned 66 8⟩
#guard setupNativeProfile ctx { nativeAgr with path := .copy 64 8 true true } 0 =
  some ⟨"demo-native", "DemoVal", .copyCapacityInsufficient 8 16⟩

-- Writer disagreement takes precedence over an unaligned Value.
private def unalignedWrongWriter : UPProtocol.Wires.Native.Frame :=
  { packet := { sender := pubRawSrc, status := some 0, present := true, encoding := 0xf010,
                bytes := List.replicate 16 0 },
    base := 3, capacity := 16, initialized := 16, exclusive := true, generation := 1,
    records := .owned, writer := some ⟨{ nativeIdent with abi := "wrong-abi" }, 1, none⟩ }
private def unalignedRightWriter : UPProtocol.Wires.Native.Frame :=
  { unalignedWrongWriter with writer := some ⟨nativeIdent, 1, none⟩ }
private def alignedGoodFrame : UPProtocol.Wires.Native.Frame :=
  { unalignedRightWriter with base := 64 }

#guard match (inspectProfile ctx .plain nativeAgr unalignedWrongWriter).outcome with
  | .error .writer => true
  | _ => false
#guard (let r := UPProtocol.Wires.Native.assess .plain nativeAgr unalignedWrongWriter
              none (fun _ => true)
        r.charge.isNone && r.plainWriter.any fun d =>
          d.route == nativeAgr.route && d.post (fun _ => 6) nativeAgr.route == 7)
#guard ((inspectProfile ctx .plain nativeAgr unalignedWrongWriter).charge.map
    ChargeDetail.counter) == some .nativeAgreement
#guard match (inspectProfile ctx .plain nativeAgr unalignedRightWriter).outcome with
  | .error .storage => true
  | _ => false
#guard ((inspectProfile ctx .plain nativeAgr unalignedRightWriter).charge.map
    ChargeDetail.counter) == some .nativeShape
#guard match (inspectProfile ctx .plain nativeAgr alignedGoodFrame).outcome with
  | .ok .plainValue => true
  | _ => false
#guard (inspectProfile ctx .plain nativeAgr alignedGoodFrame).evidence.complete == true

-- Transport projects the wire result without creating another debit.
#guard
  let project := fun f => NativePreflight.ofPrecheck (precheck ctx .plain nativeAgr f)
  project unalignedWrongWriter == .agreement && project alignedGoodFrame == .ready &&
    project { alignedGoodFrame with base := 0 } == .shape

-- The copy uses private destination 8192 for either source alignment.
-- Racing reads require a valid copy mechanism.
private def copyAgr := { nativeAgr with path := .copy 8192 64 true true }
private def copySource (base : Nat) := { alignedGoodFrame with base := base, capacity := 16 }
#guard (acquireCopy ctx .plain copyAgr (copySource 4096)).isSome
#guard (acquireCopy ctx .plain copyAgr (copySource 4097)).isSome
#guard match (assessCopy ctx .plain copyAgr (copySource 4097)).1.outcome with
  | .ok .plainValue => true
  | _ => false
-- The profile entry also accepts source base 4097.
#guard (assessProfile ctx .plain copyAgr (copySource 4097) none (fun _ => true)).outcome.isOk
#guard (assessCopy ctx .plain copyAgr (copySource 4097)).2 == [16]
#guard (assessCopy ctx .plain copyAgr { copySource 4096 with exclusive := false }).2 == [16]
-- An exclusive direct view cannot use the same racing source. A private image
-- still requires the exact active lease on every typed read.
#guard !(inspectProfile ctx .plain nativeAgr
  { alignedGoodFrame with exclusive := false }).outcome.isOk
private def imageStore : Native.LeaseStore :=
  ((Native.borrow .plain copyAgr (copySource 4096) .idle).loan.map Prod.snd).elim
    (fun _ => none) (Native.installLease (fun _ => none))
#guard (acquireCopy ctx .plain copyAgr (copySource 4096)).any fun x =>
  (match (inspectImage ctx .plain copyAgr x (copySource 4096).writer).outcome with
    | .ok .plainValue => true
    | _ => false) &&
  (match (inspectImage ctx .plain copyAgr x none).outcome with
    | .error .writer => true
    | _ => false) &&
  ((validateImage imageStore ctx .plain copyAgr x (copySource 4096).writer).any fun v =>
    (readImageIn imageStore v [] 0).isSome &&
      (readImageIn (Native.releaseInStore imageStore v.acquired.key true) v [] 0).isNone &&
      (readImageIn (Native.releaseInStore imageStore v.acquired.key false) v [] 0).isNone)

-- Incomplete alignment evidence leaves the client open with no published view.
private def incompleteValueRep : ProfileReport :=
  { outcome := .ok .responseValue,
    evidence := { accessChecked := true, extentChecked := true, writerChecked := true,
                  alignmentChecked := false, pathChecked := true } }
private def nc2Result := publishProfileValue "demo-native" (some rpcClient) incompleteValueRep

#guard match nc2Result with
  | (.error ch, some c) => ch.counter == .nativeShape && c.openCall && !c.claimed &&
      c.last == some .storage
  | _ => false

-- ChargeHistory deduplicates debits per frame identity.
private def ch0 : UPProtocol.Wires.Rpc.ChargeHistory := {}
private def ch1 := UPProtocol.Wires.Rpc.postOnce ch0 77 rpcPlan
  (UPProtocol.Wires.Rpc.debit rpcKey .ttl)
private def ch2 := UPProtocol.Wires.Rpc.postOnce ch1 77 rpcPlan
  (UPProtocol.Wires.Rpc.debit rpcKey .ttl)

#guard ch1.chargedFrames == [77]
#guard ch2.chargedFrames == [77]
#guard ch1.ledger rpcPlan rpcKey (.element .ttl) == 1
#guard ch2.ledger rpcPlan rpcKey (.element .ttl) == 1

/-! ## 3. Protected RPC ingress, deadlines and lease ownership -/

open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc

private def rpcMethodUri : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }
private def rpcCallerUri : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }
private def protInv : Invocation :=
  { method := rpcMethodUri, source := rpcCallerUri, micros := 10000, protectedRoute := true }

private def corrResp (reqId : Nat) (ttl : Nat := 10) (code : Option RawCode := some 0) :
    UPProtocol.Execution.Rpc.Response :=
  { id := 50, reqid := reqId, source := rpcMethodUri, sink := rpcCallerUri,
    ttl := ttl, priority := .cs4, code := code, body := if code == some 0 then some [42] else none }

private def rpcCodec (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }

private def responsePlan : Plan :=
  let k : RouteKey := ⟨.response, 1, none, .explicitNone⟩
  ⟨k, [⟨"srv", rawFields rpcMethodUri, k, .unconfigured⟩], .unconfigured⟩

private def responseIDs : Numbers :=
  match bindSource responsePlan (rawFields rpcMethodUri) with
  | .bound ns => ns
  | _ => ⟨0, []⟩

private def requestKey : RouteKey := ⟨.request, 1, some (rawFields rpcMethodUri), .explicitNone⟩
private def callerID := (deriveID requestKey (rawFields rpcCallerUri)).getD 0
private def requestBytes : UPProtocol.Wires.Bytes :=
  let sender : E2E.Sender := ⟨.ofNat 32 callerID, 10, 11, 1, false⟩
  (Serialized.sendProtected (rpcCodec .request) sender [1] true).2.toOption.getD []
private def requestTag : RequestTag := ⟨callerID, stamp requestBytes⟩
private def rpcBinding : Binding :=
  { protection := some ⟨rpcMethodUri, "client", responsePlan, responseIDs, requestTag,
      .serialized (rpcCodec .response)⟩ }

-- Emit the actual wire bytes, including the responder ID, all request echoes and the CRC.
private def replyPayload (row : Nat) (status : UPProtocol.UCode) (refusal : Nat)
    (body : Serialized.Body UPProtocol.Wires.Bytes) : Option Payload := do
  let r : Reply :=
    ⟨responseIDs.expected, requestTag.client, requestTag.sent, row, status, refusal⟩
  let d := rpcCodec .response
  let bytes ← (Serialized.emitReply d r body true).toOption
  return .serialized d.outer bytes true

private def successPayload := replyPayload 0 .ok 0 (.value [42])

-- An unprotected arrival counts once. A checked advisory keeps the call open for success.
private def unprotEv : ArrivalEvidence :=
  { response := corrResp 0 20 (some (RawCode.ofUCode .unauthenticated))
    responseCreatedAt := 101
    outer := none }
private def advEv : ArrivalEvidence :=
  { response := corrResp 0 20 (some (RawCode.ofUCode .aborted))
    responseCreatedAt := 102
    outer := replyPayload 3 .aborted 3 (.detail none) }
private def succEv : ArrivalEvidence :=
  { response := corrResp 0 20 (some 0)
    responseCreatedAt := 105
    outer := successPayload }

private def sysA14_1 := runProfile [
  (ClockSample.both 100, .invoke 0 protInv none rpcBinding),
  (ClockSample.both 100, .act 0 0 (.submit .ok))
]
private def sysA14_2 := stepProfile sysA14_1 (ClockSample.both 101) (.deliver 0 0 unprotEv)
private def sysA14_3 := stepProfile sysA14_2 (ClockSample.both 102) (.deliver 0 0 advEv)
private def sysA14_4 := stepProfile sysA14_3 (ClockSample.both 105) (.deliver 0 0 succEv)

#guard (sysA14_2.slots 0).map ProfileSlot.unprotectedCount = some 1
#guard sysA14_2.ingress.unprotectedResponses = 1
#guard (sysA14_2.slots 0).bind ProfileSlot.lastAdvisory = none
#guard (sysA14_2.slots 0).bind ProfileSlot.outcome = none
#guard (sysA14_3.slots 0).bind ProfileSlot.lastAdvisory = some 3
#guard (sysA14_3.slots 0).bind ProfileSlot.outcome = none
#guard (sysA14_4.slots 0).bind ProfileSlot.outcome =
  some (.delivered ⟨0, some [42], none, none, none⟩)

-- Control rows compare the retained copy's body and diagnostic too. A header-only final
-- (row 2) and advisory (row 3) with `Aborted` and kind 3 are accepted only with no projected
-- body. A projected `[17]` is one `wireCorrupt` debit on either row, and the call stays open.
private def controlEv (row : Nat) (body : Option UPProtocol.Execution.Bytes) : ArrivalEvidence :=
  { advEv with outer := replyPayload row .aborted 3 (.detail none), response.body := body }
private def controlRun (row : Nat) (body : Option UPProtocol.Execution.Bytes) :=
  stepProfile sysA14_1 (.both 102) (.deliver 0 0 (controlEv row body))

#guard RefusalKind.ofNat? 999 == none && RefusalKind.ofNat? 3 == some .outOfWindow
#guard (controlRun 2 none |>.slots 0).bind ProfileSlot.outcome ==
  some (.delivered { code := 10, finalRefusalKind := some 3 })
#guard (controlRun 3 none |>.slots 0).bind ProfileSlot.lastAdvisory == some 3 &&
  (controlRun 3 none |>.slots 0).bind ProfileSlot.outcome == none
#guard [2, 3].all fun row =>
  let t := controlRun row (some [17])
  t.ingress.wireCorrupt == 1 && t.ingress.totalClientRefusals == 1 &&
    (t.slots 0).bind ProfileSlot.outcome == none &&
    (t.slots 0).bind ProfileSlot.lastAdvisory == none

-- A success at D wins. Abandonment at D + 1 observes the earlier deadline close.
private def sTimeoutAfterAbandon :=
  stepProfile sysA14_1 (ClockSample.both 111) (.act 0 0 (.abandon { ready := [.request] }))
private def sEqualTimeSuccess :=
  stepInstant sysA14_1 (ClockSample.both 110) [.deliver 0 0 succEv]

#guard (sTimeoutAfterAbandon.slots 0).bind ProfileSlot.outcome =
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
#guard (sTimeoutAfterAbandon.slots 0).bind ProfileSlot.logicalClosedAt = some 110
#guard (sEqualTimeSuccess.slots 0).bind ProfileSlot.outcome =
  some (.delivered ⟨0, some [42], none, none, none⟩)
#guard (sEqualTimeSuccess.slots 0).bind ProfileSlot.logicalClosedAt = some 110

-- These traces use one slot without a peer tie. An exact zero-receiver report
-- is decisive only when supported and received before terminal success.
private def reportZero (m : ProfileSystem) :=
  stepProfile m (.both 106) (.act 0 0 (.report (.exact 0 0)))
#guard
  let exactCall := runProfile [
    (.both 100, .invoke 0 protInv none { rpcBinding with exactReceivers := true }),
    (.both 100, .act 0 0 (.submit .ok))]
  let absent := reportZero exactCall
  let late := stepProfile absent (.both 107) (.deliver 0 0 succEv)
  let won := stepProfile exactCall (.both 105) (.deliver 0 0 succEv)
  (absent.slots 0).bind ProfileSlot.localFailure == some .noServer &&
    late.ingress.lateResponses == 1 && (sysA14_4.slots 0).bind ProfileSlot.outcome ==
      ((reportZero won).slots 0).bind ProfileSlot.outcome &&
    ((reportZero sysA14_1).slots 0).bind ProfileSlot.outcome == none
#guard
  let seen := stepProfile sysA14_3 (.both 111) (.act 0 0 .observe)
  (seen.slots 0).bind ProfileSlot.observedReason ==
    some (.expiry .deadlinePassed (.verifiedAdvisory 3))

-- Zero response TTL skips the age read. A later missing outer still fails separately.
#guard
  let zero := { succEv with response.ttl := 0, responseCreatedAt := 1, ageRead := .separate none }
  let accepted := stepProfile sysA14_1 (.both 105) (.deliver 0 0 zero)
  let refused := stepProfile sysA14_1 (.both 105) (.deliver 0 0 { zero with outer := none })
  accepted.ingress.wireExpired == 0 && refused.ingress.wireExpired == 0 &&
    (accepted.slots 0).bind ProfileSlot.outcome ==
      some (.delivered ⟨0, some [42], none, none, none⟩) &&
    refused.ingress.unprotectedResponses == 1 && refused.returns.charged ==
      [(0, .client rpcMethodUri 50)]

-- The installed receiver checks the same protected request before and after expiry.
private def serverReceiver : Option UPProtocol.Profile.Execution.Rpc.Receiver := do
  let role : SendingRole := ⟨"srv", responsePlan.key, rawFields rpcMethodUri, .unconfigured⟩
  let responder ← (openBoundResponder role none).toOption
  let caller : Relation := ⟨"cli", rawFields rpcCallerUri, requestKey, .unconfigured⟩
  let table ← (rustTable ⟨requestKey, [caller], .unconfigured⟩ (fun _ => .counter)
    ⟨.asil, .e2e, .locked⟩ (fun _ => ⟨2, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized (rpcCodec .request)⟩

private def expSrvReq : ServerRequest :=
  { id := 0, method := rpcMethodUri, source := rpcCallerUri, createdAt := 100, ttl := 10,
    protection := serverReceiver.map (·.snapshot ⟨callerID, [callerID]⟩),
    payload := some (.serialized (rpcCodec .request).outer requestBytes true) }
private def serverAt (wall : Nat) :=
  let m := stepProfile { receiver := serverReceiver } (.both 100) (.register rpcMethodUri .record)
  stepProfile m (.both wall) (.serverAdmit expSrvReq true)
private def srvTrace := serverAt 120

-- A three-millisecond reply expires at wall 105, before the call deadline at 110.
private def agedRespEv : ArrivalEvidence :=
  { response := corrResp 0 3 (some 0), responseCreatedAt := 100,
    outer := successPayload }
private def sysAged := stepProfile sysA14_1 (ClockSample.both 105) (.deliver 0 0 agedRespEv)

#guard (serverAt 105).dispatched == [0] && (serverAt 105).handlerTag == some requestTag
#guard srvTrace.dispatched = []
#guard srvTrace.ingress.serverExpired = 1
#guard (sysAged.slots 0).bind ProfileSlot.outcome = none
#guard (sysAged.slots 0).bind ProfileSlot.lastOrdinary = some (.preWire .wireExpired)
#guard sysAged.ingress.wireExpired = 1

-- A distinct second copy must still pass TTL admission while the handler is occupied.
#guard
  let busy := serverAt 105
  let expired := stepProfile busy (.both 120) (.serverAdmit { expSrvReq with id := 1 } true)
  let zero := stepProfile busy (.both 106) (.serverAdmit { expSrvReq with id := 1, ttl := 0 } true)
  expired.dispatched == [0] && expired.ingress.serverExpired == 1 &&
    expired.returns.charged == [(0, .server rpcMethodUri 1)] &&
    zero.dispatched == [0] && zero.ingress.serverExpired == 0 &&
    zero.ingress.serverZeroTtl == 1 &&
    zero.returns.charged == [(0, .server rpcMethodUri 1)]

#guard
  let returned := stepProfile srvTrace (.both 121) (.returnFrame 0)
  srvTrace.returns.charged == [(0, .server rpcMethodUri 0)] &&
    returned.returns.charged.isEmpty && returned.returns.released == [(0, .server rpcMethodUri 0)]

-- Every server answer takes the issuer's next fresh response ID. A completion followed by
-- the repeated copy's advisory, and two independent plain refusals, never share an ID.
private def answered :=
  stepProfile (serverAt 105) (.both 105) (.serverComplete (.success [42]) true)
private def twice := stepProfile answered (.both 106) (.serverAdmit expSrvReq true)
private def plainServerSys := stepProfile {} (.both 100) (.register rpcMethodUri .record)
private def plainSrvReq : ServerRequest :=
  { expSrvReq with protection := none, payload := some (.serialized 0 [1] true) }
private def twoRefusals := stepInstant plainServerSys (.both 105)
  [.serverAdmit { plainSrvReq with ttl := 0 }, .serverAdmit { plainSrvReq with id := 1, ttl := 0 }]

#guard twice.serverAnswers.map (fun a => (a.response.id, a.response.reqid, a.response.code)) ==
    [(1, 0, some 0), (3, 0, some 10)] &&
  twice.serverAnswers.map (·.wireRefusal) == [none, some (.advisory, .repeated)] &&
  twice.answerNext == 2
#guard twoRefusals.serverAnswers.map (fun a => (a.response.id, a.response.reqid, a.response.code))
  == [(1, 0, some 3), (3, 1, some 3)] && twoRefusals.ingress.serverZeroTtl == 2

/-- Both traces satisfy the general freshness invariant, so their IDs are distinct. -/
theorem fresh_answer_ids :
    (twice.serverAnswers.map (·.response.id)).Nodup ∧
      (twoRefusals.serverAnswers.map (·.response.id)).Nodup := by
  have base : AnswerIdsFresh ({ receiver := serverReceiver } : ProfileSystem) :=
    ⟨List.nodup_nil, by simp⟩
  have h1 : AnswerIdsFresh twice := by
    unfold twice answered serverAt
    repeat apply stepProfile_fresh
    exact base
  have h2 : AnswerIdsFresh twoRefusals := by
    unfold twoRefusals plainServerSys
    apply stepInstant_fresh
    apply stepProfile_fresh
    exact empty_fresh
  exact ⟨h1.1, h2.1⟩

-- An undeclared empty-authority caller is refused by raw membership before any TTL check:
-- fresh, expired and unreadable-clock variants all count once as undeclared source, silently.
private def protectedServerSys :=
  stepProfile { receiver := serverReceiver } (.both 100) (.register rpcMethodUri .record)
private def anonReq : ServerRequest := { expSrvReq with source := { rpcCallerUri with host := "" } }

#guard [ClockSample.both 105, .both 111, .wallFailed 106].all fun c =>
  let t := stepProfile protectedServerSys c (.serverAdmit anonReq true)
  t.ingress.serverUndeclaredSource == 1 && t.ingress.serverExpired == 0 &&
    t.ingress.serverClockInvalid == 0 && t.ingress.serverZeroTtl == 0 &&
    t.ingress.serverEncoding == 0 && t.ingress.totalServerRefusals == 1 &&
    t.serverAnswers.isEmpty && t.dispatched.isEmpty && t.refusals == [.permissionDenied] &&
    t.returns.charged == [(0, .server rpcMethodUri 0)] &&
    t.routeFaults rpcMethodUri (.server .undeclaredSource) == 1
#guard (stepProfile protectedServerSys (.both 105) (.serverAdmit expSrvReq true)).dispatched == [0]

-- Composed receive path. Shared transport admission runs metadata, the filter and applicable
-- membership on one received frame, and the server checks the projection of that same frame.
-- A zero-TTL request then stops before any decode, and the server refuses it once under its
-- TTL cause: `InvalidArgument` on the plain route, silence on the protected route.
private def cliUri : UPProtocol.Transport.Uri := ⟨"cli", 2, 1, 1, 0⟩
private def srvUri : UPProtocol.Transport.Uri := ⟨"srv", 1, 1, 1, 1⟩
/-- Request UUID created at logical time 100, the servers' wall clock. -/
private def reqId : UPProtocol.Transport.Id := ⟨UInt64.ofNat (100 * 65536 + 0x7000), baseId.low⟩
/-- The actual request frame: the 49-byte protected packet at the protected outer encoding, or
a one-byte plain value at the plain encoding. -/
private def reqFrame (e2e : Bool) (ttl : Option Nat) : Message :=
  { id := reqId, kind := .request, source := cliUri, sink := some srvUri, priority := .cs4,
    ttl := ttl, encoding := some (if e2e then (rpcCodec .request).outer else 1),
    payload := some (if e2e then requestBytes.map UInt8.ofBitVec else [1]) }
/-- The route is large enough for the actual protected packet. -/
private def reqRoute (e2e : Bool) (src : UPProtocol.Transport.Uri) : Route :=
  { number := 12, source := src, sink := some srvUri, storage := .owned,
    wire := .serialized, encoding := if e2e then (rpcCodec .request).outer else 1,
    maxBytes := 64, alignment := 8, zeroLength := true }
private def reqCap : Capability :=
  { storage := .owned, maxBytes := 64, alignment := 16, zeroLength := true,
    backingBytes := 1024 }
/-- The plain server's registered decoder matches the plain route's encoding. -/
private def plainRecvSys : ProfileSystem := { plainServerSys with plain := .serialized 1 }

private def execUri (u : UPProtocol.Transport.Uri) : UPProtocol.Execution.Uri :=
  ⟨u.authority, .ofNat u.service, .ofNat u.instanceId, .ofNat u.major, .ofNat u.resource⟩

/-- The server's view of one received frame. Request identity, endpoints, creation time, TTL
(an elided TTL is zero), priority, payload presence, encoding and bytes all come from `frame`.
The protected route adds the installed receiver's snapshot for the caller. -/
private def serverProjection (e2e : Bool) (frame : Message) : Option ServerRequest :=
  match frame.sink, frame.encoding with
  | some sink, some encoding =>
    some
      { id := frame.id.high.toNat * 2^64 + frame.id.low.toNat
        method := execUri sink
        source := execUri frame.source
        createdAt := frame.id.unix
        ttl := frame.ttl.getD 0
        priority := frame.priority
        protection :=
          if e2e then serverReceiver.map (·.snapshot ⟨callerID, [callerID]⟩) else none
        plain := .serialized 1
        payload := frame.payload.map fun bs => .serialized encoding (bs.map UInt8.toBitVec) true }
  | _, _ => none

/-- Transport event, metadata result, decoder calls and the server state after the hand-off of
the projection of the same frame. A prerequisite refusal never reaches the server. -/
private def receiveRequest (e2e : Bool) (routeSrc : UPProtocol.Transport.Uri)
    (frame : Message) (admitted : Bool) (m : ProfileSystem) :
    (ReadEvent × Bool × Nat) × ProfileSystem :=
  match admitProfileSpec .rpcRequest .receive (reqRoute e2e routeSrc) reqCap (.wire .serialized)
    none none e2e with
  | none => ((.routeRejected, false, 0), m)
  | some ph =>
    let ev := { readEvidence ph.core.route frame with
      admittedSender := if admitted then some frame.source else none
      wallNow := m.wallNow }
    let metaOk := ev.decoded.any fun d =>
      (checkTypedMetadata ph.core.route d frame.bytes.length).isOk
    let (obs, calls) := (readFrameObservedM (μ := StateM Nat) ph frame true
      (fun bs => do modify (· + 1); pure (.ok bs)) ev).run 0
    match obs.event, serverProjection e2e frame with
    | .zeroTtl, some req | .accepted, some req =>
      ((obs.event, metaOk, calls), (serverAdmit m req).2)
    | e, _ => ((e, metaOk, calls), m)

/-- Checked replay state of the caller's slot in the installed receiver. -/
private def stateOf (m : ProfileSystem) : Option Replay.State :=
  m.receiver.map fun (rx : UPProtocol.Profile.Execution.Rpc.Receiver) =>
    (rx.snapshot ⟨callerID, [callerID]⟩).state

private def receiveCase (e2e : Bool) (src : UPProtocol.Transport.Uri) (frame : Message)
    (admitted : Bool) :=
  let base := if e2e then protectedServerSys else plainRecvSys
  let ((e, metaOk, calls), t) := receiveRequest e2e src frame admitted base
  (e, metaOk, calls, t.ingress.serverZeroTtl, t.ingress.totalServerRefusals,
    t.serverAnswers.map (fun (a : ServerAnswer) => a.response.code), t.dispatched,
    t.returns.charged.length,
    stateOf t == stateOf base)

-- The protected projection is the server's protected request: the 49-byte packet at the
-- protected outer encoding, created at 100 with TTL 10, between the frame's endpoints.
#guard (reqFrame true (some 10)).bytes.length == 49 &&
  (serverProjection true (reqFrame true (some 10))).map (fun q =>
    (q.method, q.source, q.createdAt, q.ttl, q.payload)) ==
    some (rpcMethodUri, rpcCallerUri, 100, 10,
      some (.serialized (rpcCodec .request).outer requestBytes true))

-- (a) plain and (b) protected zero TTL, present and elided, on the actual payload.
#guard [some 0, none].all fun ttl =>
  receiveCase false cliUri (reqFrame false ttl) true ==
      (.zeroTtl, true, 0, 1, 1, [some 3], [], 1, true) &&
    receiveCase true cliUri (reqFrame true ttl) true ==
      (.zeroTtl, true, 0, 1, 1, [], [], 1, true)
-- A zero-TTL frame never dispatches and never changes replay state on either route.
#guard [false, true].all fun e2e => [some 0, none].all fun ttl =>
  match receiveCase e2e cliUri (reqFrame e2e ttl) true with
  | (e, _, _, _, _, _, dispatched, _, sameState) => e == .zeroTtl && dispatched.isEmpty && sameState
-- (c) positive-TTL control decodes once and dispatches the same frame's request.
#guard [false, true].all fun e2e =>
  receiveCase e2e cliUri (reqFrame e2e (some 10)) true ==
    (.accepted, true, 1, 0, 0, [], ((serverProjection e2e (reqFrame e2e (some 10))).map
      (·.id)).toList, 0, !e2e)
-- (d) an earlier filter or membership refusal keeps its own cause and reaches no server check.
#guard [false, true].all fun e2e =>
  receiveCase e2e { cliUri with authority := "x" } (reqFrame e2e (some 0)) true ==
    (.metadata .filter, false, 0, 0, 0, [], [], 0, true)
#guard receiveCase true { cliUri with authority := "" }
    { reqFrame true (some 0) with source.authority := "" } false ==
  (.undeclaredSender, true, 0, 0, 0, [], [], 0, true)

-- Late arrivals debit ingress. Observation and cleanup leave the lease held until drop.
private def allPass : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def reuseTrace := runProfile [
  (ClockSample.both 100, .invoke 0 protInv none rpcBinding),
  (ClockSample.both 100, .act 0 0 (.submit .ok)),
  (ClockSample.both 105, .deliver 0 0 succEv),
  (ClockSample.both 106, .deliver 0 0 succEv),
  (ClockSample.both 107, .act 0 0 .observe),
  (ClockSample.both 108, .act 0 0 (.cleanup allPass)),
  (ClockSample.both 109, .invoke 0 protInv none rpcBinding)
]
private def afterDrop :=
  stepProfile (stepProfile reuseTrace (ClockSample.both 110) (.act 0 0 .dropLease))
    (ClockSample.both 111) (.invoke 0 protInv none rpcBinding)

#guard reuseTrace.ingress.lateResponses = 1
#guard (reuseTrace.slots 0).any fun s => s.leaseHeld && !slotAvailable s
#guard reuseTrace.refusals.contains .resourceExhausted
#guard (afterDrop.slots 0).any fun s => s.tenure == 1

-- Three concurrent caller slots (0, 1, 2) operate independently and all expire on failed wall read.
#guard
  let s3 := runProfile [
    (ClockSample.both 100, .invoke 0 protInv none rpcBinding),
    (ClockSample.both 100, .invoke 1 protInv none rpcBinding),
    (ClockSample.both 100, .invoke 2 protInv none rpcBinding)]
  let failed := stepProfile s3 (ClockSample.wallFailed 105) .closeDue
  (s3.slots 0).map ProfileSlot.tenure == some 0 &&
    (s3.slots 1).map ProfileSlot.tenure == some 1 &&
    (s3.slots 2).map ProfileSlot.tenure == some 2 &&
    failed.ingress.deadlineClockFailures == 3 &&
    [0, 1, 2].all fun i => (failed.slots i).bind ProfileSlot.expiryCause == some .clockReadFailed

/-! ## 4. Transport boundary proofs -/

namespace ProfileChecks

private def zcVarRoute : Route := { zcRoute with fixed := false }
private def zcVarHandle : Handle := ⟨zcVarRoute, zcCap, by decide⟩
private def zcFixHandle : Handle := ⟨zcRoute, zcCap, by decide⟩
/-- Admitted send-only profile handles over the fixed and variable routes. -/
private def zcFixProfile : ProfileHandle :=
  { direction := .sendOnly, declared := zcRoute, core := zcFixHandle, routeEq := rfl,
    admitted := by decide }
private def zcVarProfile : ProfileHandle :=
  { direction := .sendOnly, declared := zcVarRoute, core := zcVarHandle, routeEq := rfl,
    admitted := by decide }
/-- Selected codecs: `[1, 2, 3, 4]` round-trips to present or to absent metadata. -/
private def presentCodec : MetadataDecoder :=
  fun bs => if bs == [1, 2, 3, 4] then some decMeta else none
private def absentMeta : Decoded :=
  { format := 0, attributes := emptyMsg, present := some false }
private def absentCodec : MetadataDecoder :=
  fun bs => if bs == [1, 2, 3, 4] then some absentMeta else none

/-- A complete grant publishes exactly one full region, consuming the writer. -/
theorem pos_full_grant_write_publish_consumes_writer :
    (match UPProtocol.Transport.ZeroCopy.initial zcFixHandle with
     | none => false
     | some p0 =>
       match grantTransmit zcFixProfile presentCodec p0 ioxLimits 64 128 4 2 goodMsg with
       | .error _ => false
       | .ok st0 =>
         match writeTransmit st0 decMeta [1, 2, 3, 4] [9, 8] none with
         | none => false
         | some st1 =>
           match publishTransmit st1 with
           | .error _ => false
           | .ok out =>
             let frm := out.frame
             let st2 := out.state
             out.code == .ok &&
               st0.metaLen == 4 && st0.payloadOffset == 8 && st0.regionLen == 55 &&
               frm.region.length == st0.regionLen &&
               frm.region.take 10 == [1, 2, 3, 4, 0, 0, 0, 0, 9, 8] &&
               (frm.region.drop 10).all (· == 0) &&
               (selfAdmission ioxLimits zcFixHandle presentCodec frm).toOption ==
                 some { goodMsg with payload := some [9, 8] } &&
               st2.phase == .published &&
               (match publishTransmit st2 with
                | .error .notInitialized => true | _ => false) &&
               st2.pool.port.queued.length == 2) = true := by decide +kernel

-- The slot retains its original geometry even when the writer shortens the payload.
#guard (UPProtocol.Transport.ZeroCopy.initial zcVarHandle).any fun pool =>
  (grantTransmit zcVarProfile presentCodec pool ioxLimits 64 128 4 2 goodMsg).toOption.any fun g =>
    (shortenTransmit g 3).any fun short =>
      short.requested == 2 && short.initialPayloadLen == 32 && short.currentPayloadLen == 3 &&
      (writeTransmit short decMeta [1, 2, 3, 4] [7, 8, 9] none).isSome &&
      (writeTransmit short decMeta [1, 2, 3, 4] [7, 8, 9, 10] none).isNone

-- The two controls distinguish req~ssr-metadata-check-no-payload-no-encoding~1
-- from req~ssr-metadata-check-presence-extent~1.
-- BS70 rejects the encoding contradiction at check 2 even with zero bytes.
-- With consistent absence, only the nonzero verified extent fails check 3.
private def contradictoryMeta : Decoded := { decMeta with present := some false }
private def contradictoryCodec : MetadataDecoder :=
  fun bs => if bs == [1, 2, 3, 4] then some contradictoryMeta else none

/-- Hold the metadata record, grant and decoding constant while varying physical length. -/
theorem absent_payload_checks :
    (UPProtocol.Transport.ZeroCopy.initial zcVarHandle).any fun p =>
      (grantTransmit zcVarProfile absentCodec p ioxLimits 64 128 4 2 emptyMsg).toOption.any fun a =>
      (grantTransmit zcVarProfile contradictoryCodec p ioxLimits 64 128 4 2 goodMsg).toOption.any
        fun b =>
          let check := fun d n => checkDecodedFor .sendOnly zcVarRoute d n
          let wrongFields := fun n => match check contradictoryMeta n with
            | .error .required => true | _ => false
          fields absentMeta && !fields contradictoryMeta && wrongFields 0 && wrongFields 1 &&
          (check absentMeta 0).isOk &&
          (match check absentMeta 1 with | .error .presence => true | _ => false) &&
          (writeTransmit a absentMeta [1, 2, 3, 4] [] none).isSome &&
          (writeTransmit a absentMeta [1, 2, 3, 4] [7] none).isNone &&
          (writeTransmit b contradictoryMeta [1, 2, 3, 4] [] none).isNone &&
          (writeTransmit b contradictoryMeta [1, 2, 3, 4] [7] none).isNone := by
  decide +kernel

/-- Reject invalid records and uninitialized publication. The variable grant can grow
beyond its request up to the physical allocation, but cannot exceed that allocation. -/
theorem neg_invalid_writes_and_uninit_publish_rejected :
    (match UPProtocol.Transport.ZeroCopy.initial zcVarHandle with
     | none => false
     | some p0 =>
       let zeroMetaBad :=
         (grantTransmit zcVarProfile presentCodec p0 ioxLimits 64 128 0 2 goodMsg).isOk == false
       let forged := { decMeta with attributes := { decMeta.attributes with ttl := some 99 } }
       let codec : MetadataDecoder := fun bs =>
         if bs == [4, 3, 2, 1] then some forged
         else if bs == [1, 2, 3] then some decMeta else presentCodec bs
       match grantTransmit zcVarProfile codec p0 ioxLimits 64 128 4 2 goodMsg with
       | .ok st0 =>
         let uninitBad :=
           match publishTransmit st0 with | .error .notInitialized => true | _ => false
         let write := fun bs => writeTransmit st0 decMeta [1, 2, 3, 4] bs none
         zeroMetaBad && uninitBad && st0.requested == 2 && st0.initialPayloadLen == 32 &&
           ((write [1, 2, 3]).any (·.recorded == some 3)) &&
           (write (List.replicate 32 7)).isSome && (write (List.replicate 33 7)).isNone &&
           (grantTransmit zcVarProfile absentCodec p0 ioxLimits 64 128 4 2 emptyMsg).toOption.any
             (fun a => (writeTransmit a absentMeta [1, 2, 3, 4] [7] none).isNone) &&
           (writeTransmit st0 decMeta [1, 2, 3] [9, 8] none).isNone &&
           (writeTransmit st0 forged [4, 3, 2, 1] [9, 8] none).isNone &&
           (writeTransmit st0 decMeta [4, 3, 2, 1] [9, 8] none).isNone
       | .error _ => false) = true := by decide +kernel

/-- LoLa profile setup refuses
`returnLimit < ownerLimit` and admits `returnLimit ≥ ownerLimit`. -/
theorem lola_return_limit_covers_owner_limit :
    let ph := (admitProfileRoute .receive zcRoute zcCap).get (by decide)
    (rustSetup ph lolaLimits 64 []
      { ownerLimit := 2, workLimit := 2, returnLimit := 1 }).isNone ∧
    (rustSetup ph lolaLimits 64 []
      { ownerLimit := 2, workLimit := 2, returnLimit := 2 }).isSome := by decide +kernel

/-- Owned profile refuses
`returnLimit < receiverLimit`. `releaseBudgeted` revokes read access while deferring
physical cleanup and retaining receiver charge until `completeReturn`. -/
theorem owned_budget_and_deferred_return :
    let h := (admitProfileRoute .bidirectional serRoute ownedCap).get (by decide)
    let badB := { ownedBudget with receiverLimit := 2, returnLimit := 1 }
    (match initBudgeted h badB with | .error .invalidBudget => true | _ => false) = true ∧
    (match initBudgeted h ownedBudget with
     | .error _ => false
     | .ok ba0 =>
       match allocateBudgeted ba0 goodMsg with
       | .error _ => false
       | .ok (sid, ba1) =>
         let (_, ba2) := sendBudgeted ba1 sid .normal
         match receiveBudgeted ba2 0 false with
         | .error _ => false
         | .ok (some rid, ba3) =>
           match releaseBudgeted ba3 rid with
           | .error _ => false
           | .ok ba4 =>
             let revoked := (UPProtocol.Transport.Owned.read ba4.arena rid).isNone
             let stillCharged := chargedReceivers ba4 == 1
             let pendingTracked := ba4.pendingReturns.length == 1
             match completeReturn ba4 rid with
             | .error _ => false
             | .ok ba5 =>
               revoked && stillCharged && pendingTracked &&
                 chargedReceivers ba5 == 0 && ba5.completedReturns == [rid] &&
                 ba4.releases == {} && ba5.releases == ⟨1, 1⟩ &&
                 (completeReturn ba5 rid).isOk == false
         | _ => false) = true := by decide +kernel

/-- `provisionEndpoints` partitions `S = A + E`
into `A` active and `E` vacant reserve endpoints. Vacant slots reject `.arrive`.
`.activate` is blocked at ceiling `A` and succeeds after retiring an active slot. -/
theorem active_ceiling_and_vacant_reserve :
    (match provisionEndpoints okProv with
     | .error _ => false
     | .ok b0 =>
       let startOk := b0.activeLimit == 1 && b0.extraLimit == 4 && activeCount b0 == 1
       let vacArriveBlocked :=
         (propose b0 { actor := .transport, action := .arrive, endpoint := ⟨1, 0⟩ }).isNone
       let ceilActivateBlocked :=
         (propose b0 { actor := .transport, action := .activate, endpoint := ⟨1, 0⟩ }).isNone
       let b1 := step b0 { actor := .transport, action := .retire, endpoint := ⟨0, 0⟩ }
       let b2 := step b1 { actor := .transport, action := .activate, endpoint := ⟨1, 0⟩ }
       startOk && vacArriveBlocked && ceilActivateBlocked &&
         activeCount b1 == 0 && activeCount b2 == 1) = true := by decide +kernel

/-- Retained per-route owner budgets block
route 1 at its individual limit (`1`) while allowing route 2 within shared `H = 2`. -/
theorem per_route_owner_budget_enforced :
    (match provisionEndpoints okProv with
     | .error _ => false
     | .ok b0 =>
       let e1 : UPProtocol.Profile.Transport.ReturnBank.Event :=
         { actor := .transport, action := .debit, cell := 0, route := some 1 }
       let e1Dup : UPProtocol.Profile.Transport.ReturnBank.Event :=
         { actor := .transport, action := .debit, cell := 1, route := some 1 }
       let e2 : UPProtocol.Profile.Transport.ReturnBank.Event :=
         { actor := .transport, action := .debit, cell := 1, route := some 2 }
       let b1 := step b0 e1
       let r1Blocked := outcome b1 e1Dup == .disabled
       let r2Allowed := outcome b1 e2 == .applied
       routeUsed b1 1 == 1 && r1Blocked && r2Allowed) = true := by decide +kernel

/-- Duplicate route provisioning reports the actual
repeated route (`8`, never head `7`), and queue envelope failure preserves the exact
failed resource/guarantee. -/
theorem exact_duplicate_and_envelope_diagnostics :
    (match provisionEndpoints { okProv with routeBudgets := [(7, 1), (8, 1), (8, 1)] } with
     | .error (.duplicateRoute 8) => true | _ => false) = true ∧
    (match provisionEndpoints { okProv with bounds := ⟨2, 4, 3⟩, retStorage := 20 } with
     | .error (.queueEnvelopeInvalid (.completionBelowPublisher 3 4)) => true
     | _ => false) = true ∧
    (match provisionEndpoints { okProv with retStorage := 1 } with
     | .error (.queueEnvelopeInvalid (.insufficientCompletionStorage 1 15)) => true
     | _ => false) = true := by decide +kernel

/-- Zero-size native routes require `zeroLength` capability
and numeric `senderMin` exceeding route/capability `maxBytes` is refused. -/
theorem zero_size_native_and_sender_min :
    let zn : Route :=
      { serRoute with wire := .native 7 0 8, zeroLength := false }
    let znCapOk : Capability := { ownedCap with layouts := [7] }
    let znCapNoZ : Capability := { noZeroCap with layouts := [7] }
    setupProfile .receive zn znCapNoZ = some ⟨10, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile .receive zn znCapOk = none ∧
    (admitProfileRoute .receive { zn with alignment := 16 } znCapOk).isNone ∧
    setupProfile .sendOnly serRoute ownedCap (some 33) =
      some ⟨10, .invalidArgument, .receiveMinimum 33⟩ ∧
    setupProfile .sendOnly serRoute ownedCap (some 16) = none := by decide +kernel

/-- `admitProfileRoute` produces a `ProfileHandle` whose `core.route`
is provably equal to `effectiveRoute` and used by `readFrameProfile`. -/
theorem profile_handle_binds_effective_route :
    (admitProfileRoute .receive serRoute ownedCap).any fun ph =>
      ph.core.route.zeroLength &&
        (readFrameProfile ph emptyMsg true Except.ok
          (readEvidence ph.core.route emptyMsg)).event == .payloadAbsent := by
  decide +kernel

/-- Profile `iceoryx2` limits cap the enclosing region at
`M + P + A - 1` and require `metadata > 0`. -/
theorem profile_iceoryx2_caps :
    let pl := profileLimits ioxLimits
    let oversized : UPProtocol.Transport.Iceoryx2.Frame :=
      { headerBase := 8
        headerBytes := UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨4, 8, 2, 8⟩
        base := 8, region := List.replicate 56 0 }
    let zeroMeta : UPProtocol.Transport.Iceoryx2.Frame :=
      { headerBase := 8
        headerBytes := UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨0, 0, 2, 8⟩
        base := 8, region := [0, 0] }
    pl.enclosingMax = some 55 ∧ pl.metadataRequired = true ∧
    checkLimitsForHandle { pl with objectMax := 55, alignmentMax := 8 } zcFixHandle = none ∧
    checkLimitsForHandle { pl with objectMax := 54 } zcFixHandle = some .width ∧
    checkLimitsForHandle { pl with alignmentMax := 7 } zcFixHandle = some .width ∧
    UPProtocol.Transport.Iceoryx2.check pl oversized = some .extent ∧
    UPProtocol.Transport.Iceoryx2.check pl zeroMeta = some .extent := by decide +kernel

end ProfileChecks

/-! ## 5. Replay, native access and protected reply regressions -/

namespace WireChecks

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Native
open UPProtocol.Profile.Wires.Sender
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Native

private def server : RawSource := ⟨"s",1,1,1,1⟩
private def key : RouteKey := ⟨.response,1,none,.explicitNone⟩
private def plan : Plan := ⟨key, [⟨"s",server,key,.unconfigured⟩],.unconfigured⟩
private def client : UPProtocol.Wires.Rpc.Client :=
  {tenure := ⟨1,1,1⟩, plan := plan, clientID := 1, sent := ⟨1,1⟩, deadline := 100}
private def pol (inc : Bool) : Replay.Policy := ⟨.topic,inc,false,⟨2,by decide,by decide⟩⟩
private def src : RawSource := ⟨"a",1,1,1,32768⟩
private def topic : RouteKey := ⟨.publish,32768,none,.explicitNone⟩
private def idVal := (deriveID topic src).getD 0
private def setupTab :=
  rustTable ⟨topic,[⟨"pub",src,topic,.unconfigured⟩],.unconfigured⟩
    (fun _ => .nonIncreasing) ⟨.qm,.e2e,.off⟩ (fun _ => (pol false).limit)
private def tab : RustTable := setupTab.toOption.get (by decide +kernel)
/-- Evaluated checks over `tab` first test that the fixture table is admitted. `&&` short-circuits,
so a Spec change that refuses `setupTab` fails these checks cleanly instead of evaluating
`Option.get` on `none`. -/
private def tabReady : Bool := setupTab.toOption.isSome
private def one : Identity := ⟨"byte",1,1,.scalar .u8 1 1,"abi",true⟩
private def zero : Identity := ⟨"empty",0,1,.empty,"abi",true⟩
private def direct : UPProtocol.Wires.Native.Path := .direct ⟨some 1,1,false,1⟩
private def cp : UPProtocol.Wires.Native.Path := .copy 4096 128 true true
private def ag (p : UPProtocol.Wires.Native.Path) : Agreement :=
  ⟨"r",one,one,0xf020,some ⟨one,0xf020,[⟨0,1⟩],"e2e-native-v1"⟩,0,⟨some 0xf020,[]⟩,p,none,none⟩
private def c3 : ProfileContext :=
  { record := ⟨profileName, 0xf020, some 0xf020⟩, domain := .rustOnly,
    ports := ⟨1, some 1, 1, some .oneWay, false⟩, addressLimit := 2^64,
    peerWriter := some ⟨one,0,none⟩ }
private def frame (bs : UPProtocol.Wires.Bytes) (s : RawSource := src) : Frame :=
  ⟨⟨bs,s,some 0,0xf020,true⟩,256,128,some ⟨one,0,none⟩,1,bs.length,true,.owned⟩
private def topicFrame (start n : Nat) : Frame :=
  let s : E2E.Sender := ⟨.ofNat 32 idVal,.ofNat 48 start,1,n+1,true⟩
  frame ((Native.emitValue (ag direct) s false [42]).2.toOption.getD [])
private def prof (t : RustTable) (f : Frame) :=
  assessProfile c3 (.ingress t) (ag direct) f none (fun _ => true)
private def nextTable (t : RustTable) (f : Frame) (p : Native.Path := direct) : RustTable :=
  match h : (transition c3 (.ingress t) (ag p) f none (fun _ => true)).report.update with
  | none => t
  | some r => RustTable.resume r.table (native_history c3 t (ag p) f none
      (fun _ => true) none none .stable r h)
private def why (r : ProfileReport) := r.charge.map (·.cause)
private def errOf {ε α : Type} (x : Except ε α) : Option ε :=
  match x with
  | .error e => some e
  | .ok _ => none
private def coreTable (r : Report) (t : Replay.Table) := (r.update.map (·.table)).getD t
private def t4 := nextTable tab (topicFrame 0 4)
private def t6 := nextTable t4 (topicFrame 0 6)

-- the join at 4 records coordinates and contributes to neither adoption figure.
#guard tabReady && ((t4.table.cells idVal).figures.join == some ⟨4,1⟩)
#guard tabReady && ((t4.table.cells idVal).figures.notDelivered == .exact 0)
#guard tabReady && ((t4.table.cells idVal).figures.neverArrived.isNone)
#guard tabReady && ((t6.table.cells idVal).figures.pending == 1)

-- refusals keep the committed receipt on both paths, matching the core.
private def late := prof t6 (topicFrame 0 5)
private def lateC := (assessCopy c3 (.ingress t6) (ag cp) (topicFrame 0 5)).1
private def core5 :=
  Native.assess (.ingress t6.table) (ag direct) (topicFrame 0 5) none (fun _ => true)
#guard tabReady && (why late == some (.replay .lateTopic) && late.update.isSome)
#guard tabReady && (why lateC == some (.replay .lateTopic) && lateC.update.isSome)
#guard tabReady && (((nextTable t6 (topicFrame 0 5)).table.cells idVal).figures.pending == 0)
#guard tabReady && (((nextTable t6 (topicFrame 0 5)).table.cells idVal).figures.late == 1)
#guard tabReady && (
  ((nextTable t6 (topicFrame 0 5)).table.cells idVal).state ==
  ((coreTable core5 t6.table).cells idVal).state)
#guard tabReady && (
  why (prof (nextTable t6 (topicFrame 0 5)) (topicFrame 0 5)) == some (.replay .duplicate))
private def held := RustTable.resume (Replay.acquire t4.table idVal ⟨6,1⟩).table
  (.lock idVal ⟨6,1⟩ t4.checked)
private def lost := prof held (topicFrame 0 5)
#guard tabReady && (why lost == some (.replay .contended) && lost.update.isSome)
#guard tabReady && (
  ((nextTable held (topicFrame 0 5)).table.cells idVal).figures.refused .contended == 1)
private def pfNext (t : RustTable) (n : Nat) := nextTable t (topicFrame 7 n)
private def cfNext (t : Replay.Table) (n : Nat) :=
  coreTable (Native.assess (.ingress t) (ag direct) (topicFrame 7 n) none (fun _ => true)) t
#guard tabReady && (
  [0,1,2].all fun n => why (prof t4 (topicFrame 7 n)) == some (.replay .stale) &&
  (prof t4 (topicFrame 7 n)).update.isSome)
#guard tabReady && ((([0,1,2].foldl pfNext t4).table.cells idVal).figures.resyncs == 1)
#guard tabReady && (
  (([0,1,2].foldl pfNext t4).table.cells idVal).state ==
  (([0,1,2].foldl cfNext t4.table).cells idVal).state)
#guard tabReady && (
  (([0,1,2].foldl (fun t n => nextTable t (topicFrame 7 n) cp)
  t4).table.cells idVal).figures.resyncs == 1)
#guard tabReady && (
  ((nextTable (nextTable tab (topicFrame 0 0)) (topicFrame 0 (2^32 + 64)) cp).table.cells
  idVal).figures.lost == 2^32 - 1)

-- The tenure tie precedes admission and copying.
private def val : Reply := ⟨(deriveID key server).getD 0,1,⟨1,1⟩,0,.ok,0⟩
private def resp := frame ((Native.emitReply (ag direct) val (some [7])).toOption.getD []) server
private def rm := ProfileMode.reply client ⟨client.tenure,true,true⟩
private def wrong := ProfileMode.reply client ⟨{client.tenure with generation := 2},true,true⟩
#guard tabReady && ((assessCopy c3 (.ingress tab) (ag cp) (frame [1,2])).2 == [])
#guard tabReady && (why (assessCopy c3 (.ingress tab) (ag cp) (frame [1,2])).1 == some .length)
private def badEnc := {topicFrame 0 4 with packet := {(topicFrame 0 4).packet with encoding := 1}}
#guard tabReady && ((assessCopy c3 (.ingress tab) (ag cp) badEnc).2 == [])
-- On a protected route another identifier is unprotected traffic, refused before any copy.
#guard tabReady && (why (assessCopy c3 (.ingress tab) (ag cp) badEnc).1 == some .unprotected)
#guard (assessCopy c3 wrong (ag cp) resp (some 90)).2 == []
#guard
  let r := (assessCopy c3 wrong (ag cp) resp (some 90)).1
  r.tieDebit == some .late && r.charge.isNone && r.gates.isEmpty
#guard (assessCopy c3 rm (ag cp) resp (some 90) (ttl := some 0)).2 == [49]
#guard (assessCopy c3 rm (ag cp) resp (some 90) (ttl := some 0)).1.completion ==
  some (.value .responseValue)

-- A refused frame cannot debit another plan, or debit the correct plan twice.
#guard tabReady && (
  let mode := ProfileMode.ingress tab
  let t := transition c3 mode (ag cp) badEnc none (fun _ => true)
  (transitionCharge c3 mode (ag cp) badEnc none (fun _ => true) none none .stable t rfl).any
    fun charge =>
      let empty : ProfileCustodyHistory := {}
      let wrongPlan := empty.post charge.frame (some plan) "r" charge
      let once := wrongPlan.post charge.frame mode.plan "r" charge
      let twice := once.post charge.frame mode.plan "r" charge
      wrongPlan.posted.isEmpty && once.posted.length == 1 &&
        twice.count mode.plan "r" .unprotected == 1)

-- A corrupted image yields no view, so no typed read of the altered byte exists.
private def badCRC := frame ((topicFrame 0 4).packet.bytes.set 32 43)
#guard tabReady && (why (assessCopy c3 (.ingress tab) (ag cp) badCRC).1 == some (.wire .corrupt))
private def topicStore (f : Frame) : LeaseStore :=
  ((borrow (.ingress tab.table) (ag cp) f .idle).loan.map Prod.snd).elim
    (fun _ => none) (installLease (fun _ => none))
#guard tabReady && (
  (acquireCopy c3 (.ingress tab) (ag cp) badCRC).any fun x =>
  (validateImage (topicStore badCRC) c3 (.ingress tab) (ag cp) x badCRC.writer).isNone)
#guard tabReady && (
  (acquireCopy c3 (.ingress tab) (ag cp) (topicFrame 0 4)).any fun x =>
  let store := topicStore (topicFrame 0 4)
  (validateImage store c3 (.ingress tab) (ag cp) x (topicFrame 0 4).writer).any fun v =>
    readImageIn store v [] 0 == some ⟨.u8,42⟩)

-- Age refusals keep the call pending. A failed clock read is uncharged.
private def opFail := assessProfile c3 rm (ag direct) resp (some 90) (fun _ => false) none (some 0)
#guard opFail.client.any fun u => u.call.openCall && u.call.last == some .operation
private def agedP :=
  assessProfile c3 rm (ag direct) resp (some 90) (fun _ => true) (some 1) (some 80)
#guard agedP.client.any fun u => u.call.openCall && u.call.last == some .responseAge
private def noClock := assessProfile c3 rm (ag direct) resp none (fun _ => true)
#guard noClock.charge.isNone && noClock.client.any (!·.call.openCall)
#guard (Native.assess rm.core (ag direct) resp none (fun _ => true)).charge.isNone
#guard (assessProfile c3 rm (ag direct) resp (some 90) (fun _ => true) none (some 0)).completion ==
  some (.value .responseValue)

-- With valid membership and a positive TTL, missing creation or TTL evidence
-- cannot prove the Value is fresh.
#guard [(some 1, none), (none, some 100)].all fun (created, ttl) =>
  let report := assessProfile c3 rm (ag direct) resp (some 99) (fun _ => true) created ttl
  report.completion.isNone && report.client.any fun u =>
    u.call.openCall && u.call.last == some .responseAge

-- An advisory at D leaves the call pending on both paths.
private def advisory : Reply := {val with result := 3, status := .aborted, refusal := 2}
private def ctrl : Frame :=
  let f := frame ((Native.emitReply (ag direct) advisory none).toOption.getD []) server
  {f with packet := {f.packet with status := some 10}, writer := none}
#guard (assessProfile c3 rm (ag direct) ctrl (some 100) (fun _ => true) none (some 0)).client.any
  (fun u => u.call.openCall && u.call.advisory == some 2 && u.timeout.isNone)
#guard (Native.assess rm.core (ag direct) ctrl (some 100) (fun _ => true)).client.any
  (·.call.openCall)
#guard (UPProtocol.Wires.Rpc.expire client 100).timeout.isNone
#guard (UPProtocol.Wires.Rpc.expire client 101).timeout == some .deadline
#guard (assessProfile c3 rm (ag direct) resp (some 100) (fun _ => true) none (some 0)).completion ==
  some (.value .responseValue)

-- null and unrepresentable storage is refused on every path.
private def az := {ag direct with expected := zero, built := zero, release := none}
private def fz := {frame [] with base := 0, writer := some ⟨zero,0,none⟩}
#guard !(assessProfile {c3 with peerWriter := fz.writer} .plain az
  fz none (fun _ => true)).outcome.isOk
#guard (assessProfile {c3 with peerWriter := fz.writer} .plain az
  {fz with base := 256} none (fun _ => true)).outcome.isOk
#guard (borrow .plain {az with path := .copy 0 1 true true} {fz with base := 256} .idle).loan.isNone
private def reroute := {ag cp with path := .copy 0 128 true true}
#guard (setupNativeProfile c3 reroute 32).map (·.cause) == some .copyNullDestination
private def addrMax := {resp with base := 2^64 - 48}
#guard (assessProfile c3 rm (ag direct) addrMax (some 90)
  (fun _ => true) none (some 0)).completion.isNone
#guard why (assessProfile c3 rm (ag direct) addrMax (some 90)
  (fun _ => true) none (some 0)) == some .storage

-- an incomplete Value is refused and recorded on the open call.
private def missed : ProfileReport := {outcome := .ok .responseValue}
#guard (publishProfileValue "r" (some client) missed).2.any
  (fun c => c.openCall && c.last == some .storage)

-- a stale handle cannot be reinstalled at a released key.
private def touch : Bool := Id.run do
  let some (v,l) := (borrow .plain (ag direct) (frame [7]) .idle).loan | return false
  let st := installLease (fun _ => none) l
  let freed := releaseInStore st l.identity true
  return (readInStore freed v l.identity [] 0).isNone &&
    (readInStore (installLease freed l) v l.identity [] 0).isNone &&
    (readInStore st v l.identity [] 0).isSome
#guard touch

-- Setup preserves exact refusal causes for the Rust record and domain.
private def initDrop := {ag cp with path := .copy 4096 1 true true}
#guard (setupNativeProfile c3 initDrop 48).map (·.cause) ==
  some (.copyCapacityInsufficient 1 49)
#guard (assessProfile c3 rm initDrop resp (some 90)
  (fun _ => true) none (some 0)).setupIssue.map (·.cause) ==
  some (.copyCapacityInsufficient 1 49)
#guard why (assessProfile c3 rm initDrop resp (some 90) (fun _ => true) none (some 0)) ==
  some (.setup ⟨"r","byte",.path⟩)
#guard (setupNativeProfile {c3 with record := ⟨"e2e-native-v1",0xf020,some 0xf020⟩}
  (ag direct) 48).map (·.cause) == some (.profileName "e2e-native-v1")
#guard (setupNativeProfile {c3 with record := ⟨profileName,0xf020,none⟩} (ag direct) 48) == none
#guard (setupNativeProfile {c3 with record := ⟨profileName,0xf021,none⟩} (ag direct) 48).map
  (·.cause) == some (.identifierUnagreed 0xf021)
#guard (setupNativeProfile {c3 with record := ⟨profileName,0xf020,some 0xf021⟩} (ag direct)
  48).map (·.cause) == some (.agreedConflict 0xf020 (some 0xf021))
#guard (setupNativeProfile {c3 with domain := .outside} az 0).map (·.cause) ==
  some (.domainExcluded true false)
#guard (setupNativeProfile {c3 with ports := ⟨1, none, 1, some .oneWay, true⟩}
  (ag cp) 48).map (·.cause) == some (.zeroCopyDemandRefused 1 none)
#guard (setupNativeProfile {c3 with ports := ⟨1, some 2, 1, none, false⟩} (ag cp) 48).map
  (·.cause) == some (.twoWayPortLevel 1 (some 2) 1)

-- The profile supplies finality. The neutral advisory policy never finalizes.
private def q : Replay.Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩
private def go (x : Replay.Slot) (s : Stamp) := Replay.account x s (Replay.dispatch q x.state s)
private def joined := go {} ⟨0,1⟩
#guard profileAnswer q joined ⟨0,2⟩ .stale == .control true 1
#guard UPProtocol.Wires.Rpc.answer UPProtocol.Wires.Rpc.advisoryOnly q joined ⟨0,2⟩ .stale ==
  .control false 1
#guard (rustPolicy .topic .counter ⟨.asil, .e2e, .enforce⟩ q.limit).toOption.map (·.strict) ==
  some false
#guard (rustPolicy .request .counter ⟨.asil, .e2e, .enforce⟩ q.limit).toOption.map (·.strict) ==
  some true

#guard [ClientStart.missing, .nonIncreasing, .increasing].all fun start =>
  errOf (rustPolicy .request start ⟨.asil, .e2e, .locked⟩ q.limit) == some .forbidden

-- Incoherent roles are refused. Emissions follow the role family.
private def pub (res : Nat) : SendingRole :=
  ⟨"publisher", ⟨.publish, res, none, .explicitNone⟩, src, .unconfigured⟩
private def bound (res : Nat) := (openBoundSender (pub res) none (some 0) (some 0)).toOption
#guard (bound 32769).isNone && (bound 32768).isSome
#guard errOf (openBoundSender (pub 32769) none (some 0) (some 0)) ==
  some (.invalidRole "publisher" (pub 32769).key .incoherentResource)
#guard (openBoundSender (pub 32768) none none (some 0)).toOption.isNone
private def missingLoc (r : Nat) : SendingRole :=
  ⟨"same",⟨.publish,r,none,.missing⟩,src,.unconfigured⟩
private def err (r : Nat) : Option SenderSetupError :=
  match openBoundSender (missingLoc r) none (some 0) (some 0) with
  | .ok _ => none
  | .error e => some e
#guard err 32768 != err 32769
private def serv : SendingRole := ⟨"server",key,server,.unconfigured⟩
#guard errOf (openBoundSender serv none (some 0) (some 0)) == some (.echoRole "server" key)
#guard (openBoundResponder serv none).toOption.any (·.derivedID == (deriveID key server).getD 0)
private def raw : Serialized.Format := ⟨.raw,0xf002,1,false,false⟩
private def counted : Serialized.Format := ⟨.counted,0xf001,1,false,false⟩
private def rawG : UPProtocol.Wires.Rpc.Grammar := ⟨0xf002,2,1⟩
private def reg : UPProtocol.Wires.Rpc.Deployment :=
  ⟨none, [(0xf010, ⟨0xf002,2,1,none,none⟩), (0xf011, ⟨0xf002,2,1,none,some rawG⟩)]⟩
private def comp (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  {inner := Serialized.bytesContract raw, deployment := reg, kind := k,
   outer := 0xf010, maxExtent := 100, routeBound := 100,
   policy := ⟨reg, [(0xf010, 100), (0xf011, 100)], []⟩}
-- A screened native request supplies both reply encodings on its own service only.
#guard (openBoundResponder serv none).toOption.any fun r =>
  let caller := {src with resource := 0}
  let req : RouteKey := ⟨.request, 1, some server, .explicitNone⟩
  let p : Plan := ⟨req, [⟨"caller", caller, req, .unconfigured⟩], .unconfigured⟩
  (rustTable p (fun _ => .counter) ⟨.asil,.e2e,.locked⟩ (fun _ => q.limit)).toOption.any fun t =>
  let id := (deriveID req caller).getD 0
  let s : E2E.Sender := ⟨.ofNat 32 id, 10, 11, 1, true⟩
  let bs := (Native.emitValue (ag direct) s true [42]).2.toOption.getD []
  let f := frame bs caller
  let input := fun x => RequestInput.native c3 (ag cp) x (fun _ => true) .stable []
  let atSize := fun n => acquireShared n ⟨0,4⟩ ⟨4,12⟩ true true
    (fun src => ⟨{f with records := src, exclusive := false}, rfl⟩)
  let echo := fun b => field b 0 4 == r.derivedID && field b 24 4 == id && stamp b == stamp bs
  (atSize 64).any (fun short => (checkRequest r t (input short)).isNone) &&
    (atSize 65).any fun good =>
      let other := {serv with sender.authority := "other"}
      (openBoundResponder other none).toOption.any fun wrong =>
        (checkRequest wrong t (input good)).isNone &&
        (checkRequest r t (input {good with packet.encoding := 0xf021})).isNone &&
        (checkRequest r t (input good)).any fun tag =>
          (replySerializedBound (comp .response) r tag ⟨0,.ok,0⟩ (.value [7]) true).toOption.any
            echo &&
          (replyNativeBound (ag direct) r tag ⟨0,.ok,0⟩ (some [7])).toOption.any echo
#guard (bound 32768).any fun b =>
  errOf (sendSerializedBound (comp .request) b [] true).2 == some .encoding
#guard (bound 32768).any fun b => (sendSerializedBound (comp .topic) b [] true).2.isOk
#guard (bound 32768).any fun b =>
  ((emitNativeBound (ag direct) b [42]).2.toOption.map List.length) == some 33

-- one identifier cannot carry two response formats in one deployment.
private def d1 := {comp .response with outer := 0xf011, controlDetail := some raw}
private def d2 := {comp .response with outer := 0xf011, controlDetail := some counted}
#guard Serialized.setup d1 && !Serialized.setup d2

-- a raw outer status 17 keeps its number and fails status agreement.
private def ordinary : Reply := {advisory with result := 1, status := .unknown, refusal := 0}
private def raw17 : UPProtocol.Wires.Rpc.Packet :=
  ⟨(Serialized.emitReply d1 ordinary (.detail none) true).toOption.getD [],server,
    some 17,0xf011,true⟩
#guard ((Serialized.receiveReply client client.tenure d1 raw17 90 true).result.bind errOf) ==
  some .outerStatus
#guard (Serialized.receiveReply client client.tenure d1 {raw17 with status := some 2} 90
  true).result.bind Except.toOption == some (.ordinary .unknown none)

-- An aged serialized advisory records an age failure and no advice.
private def adPkt : UPProtocol.Wires.Rpc.Packet :=
  ⟨(Serialized.emitReply d1 advisory (.detail (some [1])) true).toOption.getD [],server,
    some 10,0xf011,true⟩
private def aged : UPProtocol.Wires.Rpc.Clocks := ⟨some 90, some 1, some 80, true⟩
#guard (UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated client
  ⟨client.tenure,true,true⟩ d1 adPkt
  aged true).update.call.advisory.isNone
#guard (UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated client
  ⟨client.tenure,true,true⟩ d1 adPkt
  aged true).update.call.last == some .responseAge
#guard (UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated client
  ⟨client.tenure,true,true⟩ d1 adPkt
  ⟨some 90, none, some 0, true⟩ true).update.call.advisory == some 2

#guard [⟨some 99, some 1, none, true⟩, ⟨some 99, none, some 100, true⟩].all
    fun (clock : UPProtocol.Wires.Rpc.Clocks) =>
  let v := UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated client
    ⟨client.tenure, true, true⟩ d1 adPkt clock true
  v.update.call.openCall && v.update.call.advisory.isNone &&
    v.update.call.last == some .responseAge

-- A frame from an undeclared empty-authority sender that arrives strictly
-- after D, or with a failed wall read, never reaches membership. The due call expires first
-- under the refusal it already had, the frame is the one execution debit `late`, and no frame
-- debit is posted. At exactly D the same frame is still the membership refusal.
private def stray : RawSource := ⟨"",1,1,1,1⟩
private def priorCall : UPProtocol.Wires.Rpc.Client := {client with last := some .encoding}
private def strayTie : UPProtocol.Profile.Wires.Rpc.ResponseTie := ⟨priorCall.tenure,true,true⟩
private def straySerialized (wall : Option Nat) :=
  UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated priorCall strayTie d1
    ⟨[],stray,some 0,0xf011,true⟩ ⟨wall,none,some 0,true⟩ true
private def strayNative (wall : Option Nat) :=
  assessProfile c3 (.reply priorCall strayTie) (ag direct) (frame [] stray) wall
    (fun _ => true) none (some 0)
#guard !member plan stray
#guard [some 101, none].all fun wall =>
  let r := straySerialized wall
  r.tieDebit == some .late && r.charge.isNone && r.gates.isEmpty && r.result.isNone &&
    !r.update.call.openCall && r.update.call.last == some .encoding &&
    r.update.timeout == some (.refusal .encoding)
#guard let r := straySerialized (some 100)
  r.tieDebit.isNone && r.charge == some (UPProtocol.Wires.Rpc.debit key .membership) &&
    r.gates == [.membership] && r.update.call.openCall &&
    r.update.call.last == some .membership && r.update.timeout.isNone
#guard [some 101, none].all fun wall =>
  let r := strayNative wall
  r.tieDebit == some .late && r.charge.isNone && r.gates.isEmpty && r.completion.isNone &&
    r.client.any fun u => !u.call.openCall && u.call.last == some .encoding &&
      u.timeout == some (.refusal .encoding)
#guard let r := strayNative (some 100)
  r.tieDebit.isNone && why r == some .membership && r.gates == [.membership] &&
    r.client.any fun u => u.call.openCall && u.call.last == some .membership &&
      u.timeout.isNone

-- Effective writer integrity is the minimum across the
-- service's level and every capable writer, and becomes unknown if any writer is unknown.
#guard effectiveWriter { c3 with
    ports := { c3.ports with serviceLevel := 3, writerLevel := some 2 },
    otherWriters := [some 1] } == some 1 &&
  effectiveWriter { c3 with
    ports := { c3.ports with serviceLevel := 3, writerLevel := some 2 },
    otherWriters := [none] } == none

-- Only `deployment.native` establishes a native agreement.
-- Built-in `0xF0E2` is never exempt when unagreed, and conflicting record agreements fail setup.
#guard (setupNativeProfile { c3 with record := ⟨profileName, 0xf0e2, none⟩ }
    (ag direct) 48).map (·.cause) == some (.identifierUnagreed 0xf0e2)

end WireChecks

/-! ## 6. Callback teardown and bounded route pulls -/

section CallbackTeardownAndPulls
-- Teardown checks the outside callback barrier before the closed-route
-- no-op. An outside repeat close on an already-closed route still waits while a callback runs,
-- whereas a self-close completes immediately without waiting for itself.
private def t1bCb : Callback := ⟨1, ⟨⟨0, 0, 0⟩, 1⟩⟩
private def t1bClosedRunning : Port := { closed := true, running := some t1bCb }
#guard (admitRoute { serRoute with zeroLength := true } ownedCap).any fun h =>
  (control h t1bClosedRunning .library .close none).1 == none &&
  (control h t1bClosedRunning .library .close (some t1bCb)).1 == some .ok

-- `pullCall` keeps a refused head's charge while advancing to deliver
-- the next admitted sample, and distinguishes genuine `H` exhaustion from `.empty`/`.workLimit`.
private def t1bPullRoute : Route :=
  { number := 7, source := srcUri, storage := .zeroCopy,
    maxBytes := 2, depth := 2, slots := 3, alignment := 1 }
private def t1bPullLimits : UPProtocol.Transport.Iceoryx2.Limits :=
  { metadata := 1, payload := 2, alignment := 1,
    addressMax := 2^64 - 1, objectMax := 2^63 - 1, alignmentMax := 2^63 }
private def t1bRefusedFrm : UPProtocol.Transport.Iceoryx2.Frame :=
  ⟨8, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def t1bAdmittedFrm : UPProtocol.Transport.Iceoryx2.Frame :=
  ⟨8, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def t1bPullDecode : UPProtocol.Transport.Bytes → Option Decoded := fun bs =>
  if bs == [1] then
    some { attributes := { emptyMsg with encoding := some 0 }, present := some true }
  else none

private def t1bReceiver (h active work : Nat) (budgets : List (Nat × Nat)) :
    Option PullReceiver := do
  let entries ← budgets.mapM fun (route, _) => do
    let ph ← admitProfileRoute .receive { t1bPullRoute with number := route }
      { storage := .zeroCopy }
    let ch ← (BoundChannel.bind ph t1bPullLimits t1bPullDecode).toOption
    return (⟨ch, work⟩ : PullBinding)
  let ep : EndpointProvision :=
    { activeEndpoints := active, extraEndpoints := 2 * h, routeBudgets := budgets,
      aggregateH := h, bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
  (provisionPull ep entries).toOption

private def arrive (endpoint : Nat) : UPProtocol.Profile.Transport.ReturnBank.Event :=
  { actor := .transport, action := .arrive, route := some 7, endpoint := ⟨endpoint, 0⟩ }

private def t1bPullBank (h work : Nat) : Option PullReceiver := do
  let rx ← t1bReceiver h 1 work [(7, h)]
  return (rx.step (arrive 0)).step (arrive 0)

private def t1bFetch (id : Nat) := if id < 1 then t1bRefusedFrm else t1bAdmittedFrm

-- req~ssr-binding-iceoryx2-sample-charged~1
-- SL23. The physical refusal and delivered successor both retain their route credit,
-- charge, pin and lease. The public result and the returned receiver describe one call.
private def twoCreditPull : Bool :=
  (t1bPullBank 2 2).any fun rx =>
    let (out, after) := pullCall rx 7 t1bFetch
    let b := after.bank
    match out with
    | .ok (some m) =>
      m.id == baseId && m.payload == some [8] && valid b &&
      b.refusals == [(0, 7, .binding .extent)] &&
      b.cells.map Owner.phase == [.ready, .live] &&
      b.cells.map Owner.sample == [some 0, some 1] &&
      b.cells.map Owner.route == [some 7, some 7] &&
      pins b ⟨0, 0⟩ == 2 && leaseValid b 0 ⟨0, 0⟩ && leaseValid b 1 ⟨0, 0⟩ &&
      routeUsed b 7 == 2 && b.debits == 2 && used b == 2
    | _ => false

#guard twoCreditPull

-- A refused head with work remaining can exhaust H. At the work bound it projects
-- to public empty instead, with the very same successor still queued for the next call.
#guard (t1bPullBank 1 3).any fun rx =>
  let (out, after) := pullCall rx 7 t1bFetch
  let t := pullTrace rx 7 t1bFetch
  match out with
  | .error .resourceExhausted =>
    t.stop == .hExhausted && t.examined == 1 && valid after.bank &&
      used after.bank == 1 && after.bank.refusals == [(0, 7, .binding .extent)] &&
      (after.bank.endpoints[0]?.map Endpoint.incoming) == some [(1, some 7)]
  | _ => false
#guard (t1bPullBank 2 1).any fun rx =>
  let (out, after) := pullCall rx 7 t1bFetch
  let t := pullTrace rx 7 t1bFetch
  match out with
  | .ok none =>
    t.stop == .workLimit && t.examined == 1 && used after.bank == 1 &&
      match pullCall after 7 t1bFetch with
      | (.ok (some msg), last) =>
        msg.payload == some [8] && last.bank.cells.map Owner.sample == [some 0, some 1]
      | _ => false
  | _ => false

-- SC8 with the last credit consumed on the final allowed examination.
#guard (t1bPullBank 1 1).any fun rx =>
  let (out, after) := pullCall rx 7 t1bFetch
  let t := pullTrace rx 7 t1bFetch
  match out with
  | .ok none => t.stop == .workLimit && t.examined == 1 && !hCredit after.bank &&
      (after.bank.endpoints[0]?.map Endpoint.incoming) == some [(1, some 7)]
  | _ => false

-- A route-wide pull may cross from a draining endpoint to another active one.
private def pullAcross (retire : Bool) : Bool :=
  (t1bReceiver 2 2 2 [(7, 2)]).any fun first =>
    let a := first.step (arrive 0)
    let b := if retire then a.step { actor := .transport, action := .retire } else a
    let rx := b.step (arrive 1)
    let fetch := fun id => if id == 0 then { t1bAdmittedFrm with region := [0, 8] }
      else t1bAdmittedFrm
    match pullCall rx 7 fetch with
    | (.ok (some msg), after) =>
      let q := after.bank
      valid q && msg.payload == some [8] && q.refusals == [(0, 7, .element .decode)] &&
        q.cells.map Owner.sample == [some 0, some 1] && routeUsed q 7 == 2 &&
        retiredCount q == (if retire then 1 else 0) && leaseValid q 0 ⟨0, 0⟩ &&
        leaseValid q 1 ⟨1, 0⟩ && (pullTrace rx 7 fetch).examined == 2
    | _ => false

#guard pullAcross false && pullAcross true

-- An unknown route spends nothing. A full route cannot borrow the free credit of route 8.
#guard (t1bReceiver 2 1 2 [(7, 1), (8, 1)]).any fun start =>
  let rx := (start.step (arrive 0)).step (arrive 0)
  let (bad, untouched) := pullCall rx 9 t1bFetch
  let (full, charged) := pullCall untouched 7 t1bFetch
  let (empty, last) := pullCall charged 8 t1bFetch
  match bad, full, empty with
  | .error .notFound, .error .resourceExhausted, .ok none =>
    valid untouched.bank && used untouched.bank == 0 && pins untouched.bank ⟨0, 0⟩ == 0 &&
      untouched.bank.refusals.isEmpty && untouched.bank.endpoints == rx.bank.endpoints &&
      (pullTrace untouched 7 t1bFetch).stop == .routeExhausted &&
      hCredit last.bank && routeUsed last.bank 7 == 1 && routeUsed last.bank 8 == 0 &&
      (last.bank.endpoints[0]?.map Endpoint.incoming) == some [(1, some 7)]
  | _, _, _ => false

end CallbackTeardownAndPulls

section LifetimeAndCapacityChecks

/-! ## Profile regressions -/

-- A callable with no documented no-use point is never freeable, even after the receiver has
-- drained its queue and completed every return. A documented point frees it once passed.
#guard (admitProfileRoute .receive zcRoute zcCap).any fun h =>
  (rustSetup h lolaLimits 64 [] lolaBudget).any fun cfg =>
    let r0 : Receiver cfg := { queue := [badLolaSample] }
    let r1 := (pull cfg (fun _ => none) false r0).2
    let drained : Receiver cfg := (complete r1 0).getD r1
    let noPoint : RegisteredCallable := { id := 1 }
    let documented : RegisteredCallable := { id := 2, noUsePoint := some 5 }
    let minimum : RegisteredCallable := { id := 3, noUsePoint := some 5, minValidity := some 10 }
    drained.queue.isEmpty && drained.pending.isEmpty && drained.completions.length == 1 &&
      !mayFree [5] 5 noPoint && !mayFree [5] 100 { id := 2, noUsePoint := none, minValidity := some 10 } &&
      !mayFree [] 5 documented && mayFree [5] 5 documented &&
      -- RTFIX-A `RT-06`: a published 10 ms minimum outlasts the passed point at 5 ms.
      !mayFree [5] 5 minimum && !mayFree [5] 9 minimum &&
      mayFree [5] 10 minimum && !mayFree [] 10 minimum

-- The E03 pairing check also passes at a 32-bit address ceiling rebuilt with
-- `withAddressMax`, but that pass is arithmetic only. A 32-bit target or a bare release label
-- never carries the profile claim. A 32-bit width set by structure update keeps the 64-bit
-- object ceiling, is incoherent and is refused with `.width`.
private def recordedBuild (bits : Nat) : ReleaseEvidence :=
  { abiBits := bits, label := "0.11.0", lockfile := some "Cargo.lock", patchOrder := some [] }

#guard (checkLimitsForHandle (e03Limits.withAddressMax (2^32 - 1)) e03SendHandle.core).isNone
#guard checkLimitsForHandle { e03Limits with addressMax := 2^32 - 1 } e03SendHandle.core ==
  some .width
#guard !profileClaim (recordedBuild 64) (e03Limits.withAddressMax (2^32 - 1))
  e03SendHandle.core
#guard !profileClaim (recordedBuild 64) { e03Limits with addressMax := 2^32 - 1 }
  e03SendHandle.core
#guard !profileClaim (recordedBuild 32) e03Limits e03SendHandle.core
#guard !profileClaim { abiBits := 64, label := "0.11.0" } e03Limits e03SendHandle.core
#guard profileClaim (recordedBuild 64) e03Limits e03SendHandle.core

-- A torn-down route answers `NOT_FOUND` (5) before any size check: the closed E03 pool refuses
-- 33 bytes, one more than its former slot maximum, as unknown, not as `INVALID_ARGUMENT` (3).
private def grantCodeOf {α : Type} : Except UCode α → UCode
  | .ok _ => .ok
  | .error c => c

private def e03PoolGrant (closed : Bool) (size : Nat) : Option UCode := do
  let p ← UPProtocol.Transport.ZeroCopy.initial e03SendHandle.core
  let q ← if closed then UPProtocol.Transport.ZeroCopy.close p else some p
  return grantCodeOf (e03CheckedChannel.grantTransmit q 64 128 4 size e03RequestMsg)

#guard e03PoolGrant true 33 == some .notFound && UCode.notFound.toNat == 5
#guard e03PoolGrant true 2 == some .notFound
#guard e03PoolGrant false 33 == some .invalidArgument && UCode.invalidArgument.toNat == 3
#guard e03PoolGrant false 2 == some .ok

-- With both slots granted, an in-range request is `RESOURCE_EXHAUSTED` and an oversize one is
-- still `INVALID_ARGUMENT`. Closing that full pool turns both into `NOT_FOUND`.
private def e03FullGrant (closed : Bool) (size : Nat) : Option UCode := do
  let p ← UPProtocol.Transport.ZeroCopy.initial e03SendHandle.core
  let g1 ← (e03CheckedChannel.grantTransmit p 64 128 4 2 e03RequestMsg).toOption
  let g2 ← (e03CheckedChannel.grantTransmit g1.pool 192 256 4 2 e03RequestMsg).toOption
  let q : MappedPool ← if closed then
      (UPProtocol.Transport.ZeroCopy.close g2.pool.toPool).map fun z => (z : MappedPool)
    else some g2.pool
  return grantCodeOf (e03CheckedChannel.grantTransmit q 320 384 4 size e03RequestMsg)

#guard e03FullGrant false 2 == some .resourceExhausted
#guard e03FullGrant false 33 == some .invalidArgument
#guard e03FullGrant true 2 == some .notFound && e03FullGrant true 33 == some .notFound

-- `withinBudget` alone admits a supplied arena that tracks one receiver identity twice. One
-- release then discharges both live charges. `idsDistinct` excludes that arena, and on the
-- reachable arena the same release keeps the receiver charge total.
#guard (admitProfileRoute .bidirectional serRoute ownedCap).any fun h =>
  (initBudgeted h { ownedBudget with receiverLimit := 2, returnLimit := 2 }).toOption.any
    fun ba0 =>
    (allocateBudgeted ba0 goodMsg).toOption.any fun (sid, ba1) =>
      (receiveBudgeted (sendBudgeted ba1 sid .normal).2 0 false).toOption.any fun received =>
      match received with
      | (some rid, ba3) =>
        match ba3.arena.live.lookup rid with
        | some blk =>
          let dup := { ba3 with arena := { ba3.arena with live := (rid, blk) :: ba3.arena.live } }
          decide (ownerIds ba3).Nodup && !decide (ownerIds dup).Nodup &&
            decide (withinBudget dup) &&
            match releaseBudgeted ba3 rid, releaseBudgeted dup rid with
            | .ok r3, .ok rd =>
              chargedReceivers r3 == chargedReceivers ba3 &&
                chargedReceivers rd + 1 == chargedReceivers dup
            | _, _ => false
        | none => false
      | (none, _) => false

end LifetimeAndCapacityChecks

section ReceiveOnlyArena

/-! ## Profile boundary cases -/

/-- Owned pull route of the receive-only scenario. -/
private def rtOwnedRoute : Route :=
  { number := 21, source := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩, storage := .owned,
    delivery := .pull, wire := .serialized, encoding := 1, maxBytes := 32, alignment := 8,
    slots := 2, receivers := [0] }

/-- Owned pull capability matching `rtOwnedRoute`. -/
private def rtOwnedCap : Capability :=
  { storage := .owned, methods := [.pull], maxBytes := 64, alignment := 16,
    backingBytes := 1024 }

/-- Receive-only budget: no sender, one receiver charge, one return position. -/
private def rtRecvBudget : OwnedBudget :=
  { senderLimit := 0, receiverLimit := 1, returnLimit := 1, workLimit := 1,
    senderBackingBytes := 0 }

/-- Frame waiting for receiver `0` of `rtOwnedRoute`. -/
private def rtOwnedMsg : UPProtocol.Transport.Message :=
  { id := ⟨0x03E87000, 0x8000000000000002⟩, source := rtOwnedRoute.source, kind := .publish,
    priority := .cs1, encoding := some 1, payload := some [1, 2, 3] }

/-- The receive-only arena after setup, with one frame queued under `bound`. -/
private def rtQueued (bound : Option Route) : Option BudgetedArena :=
  (admitProfileRoute .receive rtOwnedRoute rtOwnedCap).bind fun h =>
    (initBudgeted h rtRecvBudget).toOption.map fun s0 =>
      { s0 with arena := { s0.arena with
          bound, next := 1, live := [(0, .middleware rtOwnedMsg)],
          port := { queued := [⟨⟨rtOwnedRoute.number, 0, 1⟩, 0⟩] } } }

-- Setup binds even a receive-only arena, so the charged frame is readable,
-- releasable and forgettable, and its return restores the credit for the next receive.
#guard (rtQueued none).any fun s => (rtQueued (some s.handle.core.route)).any fun b =>
  (admitProfileRoute .receive rtOwnedRoute rtOwnedCap).any fun h =>
    ((initBudgeted h rtRecvBudget).toOption.any fun s0 =>
      s0.arena.bound == some h.core.route) &&
    (receiveBudgeted b 0 false).toOption.any fun received =>
    match received with
    | (some id, b1) =>
      chargedReceivers b1 == 1 &&
        (Owned.readHeld b1.handle.core b1.arena id false (fun _ => .ok [])).code == .ok &&
        (forgetOwner b1 id).toOption.any (fun b2 =>
          b2.forgottenOwners.head? == some id && chargedReceivers b2 == 1) &&
        ((releaseBudgeted b1 id).toOption.any fun b2 =>
          (completeReturn b2 id).toOption.any fun b3 => chargedReceivers b3 == 0)
    | (none, _) => false

-- A supplied arena left unbound is `NOT_FOUND` before any credit is taken,
-- so no charge can be trapped unreadable and unreleasable.
#guard (rtQueued none).any fun s =>
  chargedReceivers s == 0 && match receiveBudgeted s 0 false with
    | .error (.transportError .notFound) => true
    | _ => false

end ReceiveOnlyArena

section ProtectedResponsePrecedence

/-! ## Protected response precedence -/

open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Profile.Execution.Rpc
open UPProtocol.Wires

/-- Method URI of the explicit-only protected response route. -/
private def rt3Method : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }

/-- Caller URI of the protected response route. -/
private def rt3Caller : UPProtocol.Execution.Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }

/-- Explicit non-empty sender that `E2E.bindSource` cannot bind (uppercase host). -/
private def rt3Bad : UPProtocol.Execution.Uri :=
  { host := "BAD.SRV", service := 1, instanceId := 1, major := 1, resource := 1 }

/-- Explicit sender with `instanceId = 0`, outside the derivation domain. -/
private def rt3Inst0 : UPProtocol.Execution.Uri :=
  { host := "srv", service := 1, instanceId := 0, major := 1, resource := 1 }

/-- Serialized protected response composition with `outerCeiling = 80`. -/
private def rt3Codec : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩
    deployment := dep
    outer := 0xf001
    kind := .response
    maxExtent := 80
    routeBound := 80
    policy := ⟨dep, [(0xf001, 80)], []⟩ }

/-- Explicit-only response receiving plan naming only `rt3Method`. -/
private def rt3Plan : E2E.Plan :=
  let k : E2E.RouteKey := ⟨.response, 1, none, .explicitNone⟩
  ⟨k, [⟨"srv", rawFields rt3Method, k, .unconfigured⟩], .unconfigured⟩

/-- Numbers derived for `rt3Method`. -/
private def rt3IDs : E2E.Numbers :=
  match E2E.bindSource rt3Plan (rawFields rt3Method) with
  | .bound ns => ns
  | _ => ⟨0, []⟩

/-- Request tag echoed into protected responses. -/
private def rt3Tag : RequestTag := ⟨0x12345678, ⟨0x1111, 0x2222⟩⟩

/-- Protected serialized configuration. -/
private def rt3Ser : Protection :=
  ⟨rt3Method, "client", rt3Plan, rt3IDs, rt3Tag, .serialized rt3Codec⟩

/-- Arrival evidence naming `src` as the raw sender. -/
private def rt3Ev (src : UPProtocol.Execution.Uri) : ArrivalEvidence :=
  { response := { id := 50, reqid := 0, source := src, sink := rt3Caller, ttl := 10,
                  priority := .cs4, code := some 0, body := some [42] }
    responseCreatedAt := 101
    outer := none
    rawSource := src }

/-- One-byte native identity. -/
private def rt3Ident : Native.Identity := ⟨"byte", 1, 1, .scalar .u8 1 1, "abi", true⟩

/-- Protected native agreement on the same route (header `48`, extent `49`). -/
private def rt3Agr : Native.Agreement :=
  ⟨"r", rt3Ident, rt3Ident, 0xf020, some ⟨rt3Ident, 0xf020, [⟨0, 1⟩], "e2e-native-v1"⟩,
    0, ⟨some 0xf020, []⟩, .direct ⟨some 1, 1, false, 1⟩, none, none⟩

/-- Profile native context matching `rt3Agr`. -/
private def rt3Ctx : UPProtocol.Profile.Wires.Native.ProfileContext :=
  { record := ⟨UPProtocol.Profile.Wires.Native.profileName, 0xf020, some 0xf020⟩
    domain := .rustOnly
    ports := ⟨1, some 1, 1, some .oneWay, false⟩
    addressLimit := 2^64
    peerWriter := some ⟨rt3Ident, 0, none⟩ }

private theorem rt3SetupOk : Native.setup rt3Agr 48 = none := by
  simp [Native.setup, Native.setupFor, rt3Agr, rt3Ident, Native.supportedHeader,
    Native.eligiblePath, Native.extent, Native.offset, Native.flatten, Native.completeFor,
    Native.NativeProfile.v1, Native.NativeProfile.ceiling, Native.wireU32Max, Native.Trust.eligible,
    UPProtocol.Wires.Rpc.Deployment.valid, UPProtocol.Wires.Rpc.privateGrammarsConsistent,
    UPProtocol.Wires.Rpc.deploymentGrammars, Native.width, Native.ordered, Native.positions,
    Native.readable, guard, Option.bind, List.range']
  rfl

/-- Protected native configuration on the same plan. -/
private def rt3Nat : Protection :=
  ⟨rt3Method, "client", rt3Plan, rt3IDs, rt3Tag, .native rt3Agr rt3Ctx rt3SetupOk⟩

/-- Complete check-4 evidence. -/
private def rt3Full : UPProtocol.Profile.Wires.Native.ValueEvidence :=
  ⟨true, true, true, true, true, true⟩

/-- Name the adapter refusal, or `none` on acceptance. -/
private def rt3Code (r : Except PayloadFailure ResponseWire) : Option PayloadFailure :=
  match r with
  | .ok _ => none
  | .error e => some e

/-- Serialized reply with Data-ID `id` and a valid recomputed CRC. -/
private def rt3SerReply (id : Nat) : UPProtocol.Wires.Bytes :=
  (Serialized.emitReply rt3Codec ⟨id, rt3Tag.client, rt3Tag.sent, 0, .ok, 0⟩ (.value [42])
    true).toOption.getD []

/-- Native frame carrying `bs` from `src`. -/
private def rt3NatFrame (bs : UPProtocol.Wires.Bytes) (src : UPProtocol.Execution.Uri) :
    Native.Frame :=
  ⟨⟨bs, rawFields src, some 0, 0xf020, true⟩, 256, 128, some ⟨rt3Ident, 0, none⟩, 1, 49,
    true, .owned⟩

/-- Native reply with Data-ID `id` and a valid recomputed CRC. -/
private def rt3NatReply (id : Nat) : UPProtocol.Wires.Bytes :=
  (Native.emitReply rt3Agr ⟨id, rt3Tag.client, rt3Tag.sent, 0, .ok, 0⟩ (some [7])).toOption.getD []

-- Both senders bind no numbers while keeping `membershipApplies` off (explicit host).
#guard E2E.bindSource rt3Plan (rawFields rt3Bad) == .invalidMetadata
#guard E2E.bindSource rt3Plan (rawFields rt3Inst0) == .invalidMetadata
#guard (rt3SerReply 0xDEADBEEF).length == 49 && 0xDEADBEEF ∉ rt3IDs.declared

-- Under `req~wire-e2e-corrupt-first~1`, both formats report corruption before sender
-- checks. A serialized frame over the size limit fails earlier with `.encoding`.
#guard [rt3Bad, rt3Inst0, rt3Method].all fun src =>
  rt3Code (verifyResponse rt3Ser (rt3Ev src) (.serialized 0xf001 [0, 1, 2, 3] true)) ==
      some .wireCorrupt &&
    rt3Code (verifyResponse rt3Ser (rt3Ev src)
      (.serialized 0xf001 (List.replicate 81 0) true)) == some .encoding &&
    rt3Code (verifyResponse rt3Nat (rt3Ev src)
      (.native (rt3NatFrame (List.replicate 49 0) src) rt3Full)) == some .wireCorrupt

-- Ceiling boundary: exactly `outerCeiling = 80` octets reach integrity (corrupt), `81` stop at
-- the ceiling.
#guard rt3Code (verifyResponse rt3Ser (rt3Ev rt3Bad)
    (.serialized 0xf001 (List.replicate 80 0) true)) == some .wireCorrupt
#guard rt3Code (verifyResponse rt3Ser (rt3Ev rt3Bad)
    (.serialized 0xf001 (List.replicate 81 0) true)) == some .encoding

-- Under `req~wire-e2e-undeclared-before-mismatch~1`, both formats reject an intact frame
-- with an undeclared Data-ID as `.undeclaredId` even when the sender cannot be bound.
#guard [rt3Bad, rt3Inst0].all fun src =>
  rt3Code (verifyResponse rt3Ser (rt3Ev src)
      (.serialized 0xf001 (rt3SerReply 0xDEADBEEF) true)) == some .undeclaredId &&
    rt3Code (verifyResponse rt3Nat (rt3Ev src)
      (.native (rt3NatFrame (rt3NatReply 0xDEADBEEF) src) rt3Full)) == some .undeclaredId

-- Controls: the same unbindable sender naming the declared Data-ID stays an identity mismatch,
-- and the bound declared sender is accepted.
#guard [rt3Bad, rt3Inst0].all fun src =>
  rt3Code (verifyResponse rt3Ser (rt3Ev src)
      (.serialized 0xf001 (rt3SerReply rt3IDs.expected) true)) == some .identityMismatch &&
    rt3Code (verifyResponse rt3Nat (rt3Ev src)
      (.native (rt3NatFrame (rt3NatReply rt3IDs.expected) src) rt3Full)) ==
      some .identityMismatch
#guard rt3Code (verifyResponse rt3Ser (rt3Ev rt3Method)
    (.serialized 0xf001 (rt3SerReply rt3IDs.expected) true)) == none
#guard rt3Code (verifyResponse rt3Ser (rt3Ev rt3Method)
    (.serialized 0xf001 (rt3SerReply 0xDEADBEEF) true)) == some .undeclaredId

end ProtectedResponsePrecedence

section ClosedPoolWipe

/-! ## Wipe before a closed-pool slot return -/

/-- Fresh E03 pool for the checked channel. -/
private def rt2cPool : MappedPool :=
  ({ bound := (e03Route, e03Cap), cells := List.replicate e03Route.slots {} } : ZeroCopy.Pool)

/-- Granted and written E03 state carrying token `"abc"`, with the pool optionally closed
through the public receiver step before publication. -/
private def rt2cWritten (close : Bool) :
    Option (TransmitState e03CheckedChannel.profile e03CheckedChannel.decode) := do
  let st0 ← (e03CheckedChannel.grantTransmit rt2cPool 64 128 4 2 e03RequestMsg).toOption
  (e03CheckedChannel.writeTransmitWithWitness st0 e03PrefixedWitness [9, 8]).map fun st1 =>
      if close then
        { st1 with pool := MappedPool.step e03SendHandle.core st1.pool (.control .close none) }
      else st1

-- Under `req~ssr-binding-iceoryx2-frame-wipe~1`, a local close makes publication fail
-- with `.frameInvalid` before submission. The writer retains control of the token until
-- returning the unsent slot, which wipes the entire region before releasing it.
#guard (rt2cWritten true).any fun st =>
  st.pool.toPool.port.closed && st.region.take 4 == [0, 0x61, 0x62, 0x63] &&
    (match e03CheckedChannel.publishTransmit st with
     | .error .frameInvalid => true
     | _ => false) &&
    st.pool.toPool.cells[0]?.any (fun c => c.owner != .free) &&
    (e03CheckedChannel.returnUnsent st).any fun back =>
      back.region.all (· == 0) && back.region.length == st.region.length &&
        back.phase == .returnedWiped && back.tokenSpan.isNone &&
        back.pool.toPool.cells[0]?.any (fun c => c.owner == .free) &&
        back.pool.toPool.returns == st.pool.toPool.returns + 1

-- Control: on the open pool the same state publishes with `.ok` and keeps the sent bytes.
#guard (rt2cWritten false).any fun st =>
  match e03CheckedChannel.publishTransmit st with
  | .ok out => out.code == .ok && out.frame.region.take 4 == [0, 0x61, 0x62, 0x63]
  | .error _ => false

end ClosedPoolWipe

section EvidenceAndRepresentationBounds

/-! ## Evidence and representation bounds -/

/-- 8-bit variable-size E03 route (`maxBytes = 144`) and its capability. -/
private def rt2aRoute8 : Route := { e03Route with maxBytes := 144, fixed := false, slots := 1 }

/-- Send-only handle on `rt2aRoute8`. -/
private def rt2aHandle8 : Option ProfileHandle :=
  admitProfileRoute .sendOnly rt2aRoute8
    { e03Cap with maxBytes := 256, writable := 256, backingBytes := 1024 }

/-- Fresh 64-bit signed limits for the 144-byte route. -/
private def rt2aBase64 : UPProtocol.Transport.Iceoryx2.Limits :=
  { order := .littleEndian, alignment := 8, metadata := 16, payload := 144 }

-- Struct-updated 32-bit and 8-bit widths are incoherent and refused at the
-- pairing check, so `BoundChannel.bind` refuses them; the rebuilt widths are coherent.
#guard !({ e03Limits with addressMax := 2^32 - 1 } :
  UPProtocol.Transport.Iceoryx2.Limits).coherent
#guard match BoundChannel.bind e03SendHandle { e03Limits with addressMax := 2^32 - 1 }
    e03PrefixedDecoder with
  | .error .width => true
  | _ => false
#guard (BoundChannel.bind e03SendHandle (e03Limits.withAddressMax (2^32 - 1))
  e03PrefixedDecoder).toOption.any fun bc =>
    bc.limits.addressMax == 2^32 - 1 && bc.limits.coherent
#guard rt2aHandle8.any fun h =>
  checkLimitsForHandle { rt2aBase64 with addressMax := 255 } h.core == some .width &&
    (match BoundChannel.bind h { rt2aBase64 with addressMax := 255 } e03PrefixedDecoder with
     | .error .width => true
     | _ => false) &&
    (rt2aBase64.withAddressMax 255).objectMax == 127 &&
    -- The rebuilt 8-bit envelope cannot hold the 167-byte region under the signed cap.
    checkLimitsForHandle (rt2aBase64.withAddressMax 255) h.core == some .width

-- Incoherent or unsigned 64-bit limits and blank evidence never
-- claim; the recorded unpatched build and a named patch order still do.
#guard !profileClaim (recordedBuild 64) { e03Limits with objectMax := 2^64 - 1 }
  e03SendHandle.core
#guard !profileClaim (recordedBuild 64)
  { e03Limits with signedDisplacements := false, objectMax := 2^64 - 1 } e03SendHandle.core
#guard !profileClaim { abiBits := 64, label := "", lockfile := some "   ", patchOrder := some [""] }
  e03Limits e03SendHandle.core
#guard !profileClaim { recordedBuild 64 with lockfile := some "" } e03Limits e03SendHandle.core
#guard !profileClaim { recordedBuild 64 with label := "  " } e03Limits e03SendHandle.core
#guard !profileClaim { recordedBuild 64 with patchOrder := some ["fix-1", ""] } e03Limits
  e03SendHandle.core
#guard profileClaim { recordedBuild 64 with patchOrder := some ["fix-1", "fix-2"] } e03Limits
  e03SendHandle.core
#guard profileClaim (recordedBuild 64) e03Limits e03SendHandle.core

end EvidenceAndRepresentationBounds

open UPProtocol.Profile.Wires.Native in
/-- A checked refusal on an empty route ledger installs exactly one attributable debit. -/
theorem first_debit (x : UPProtocol.Profile.Wires.Native.Arrival) (d : CheckedCharge x) :
    postChecked ([] : DebitHistory) x d = [⟨x,d⟩] := rfl

end UPProtocol.Profile.Examples
