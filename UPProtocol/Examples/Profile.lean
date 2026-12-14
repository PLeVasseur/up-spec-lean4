import UPProtocol.Spec.Profile
import UPProtocol.Thm.Profile

/-!
# Executable Profile Layer walkthrough (L1 Step 2)

Executable passing and failing `#guard` witnesses covering all Profile-layer modules
above Neutral `Transport`, `Wires`, and `Execution` (
and ), plus the
moved profile-layer `Metadata`, `LoLa`, `Iceoryx2`, and `ReturnBank` checks.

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

/-! ## 1. Profile Transport: -, -, -, -/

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

-- serialized receive requires minimum 0 even when local encoder sets zeroLength=false;
-- PA4 send-only route with unstated senderMin defaults to 0 (refused on noZeroCap) and passes
-- with an explicit positive senderMin (e.g. some 8).
#guard wireMinimum .serialized .receive false = 0
#guard wireMinimum .serialized .sendOnly false = 0
#guard wireMinimum .serialized .sendOnly false (some 8) = 8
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

--  (Routes): readFrameObserved separates encodingMismatch from payloadAbsent.
private def emptyMsg : UPProtocol.Transport.Message :=
  { id := baseId, source := srcUri, kind := .publish, encoding := none, payload := none }
private def wrongEncMsg : UPProtocol.Transport.Message :=
  { id := baseId, source := srcUri, kind := .publish, encoding := some 99,
    payload := some [1, 2] }
private def goodMsg : UPProtocol.Transport.Message :=
  { id := baseId, source := srcUri, kind := .publish, encoding := some 1, payload := some [7] }

#guard (admitRoute { serRoute with zeroLength := true } ownedCap).any fun h =>
  (readFrameObserved h emptyMsg true (fun bs => .ok bs)).event == .payloadAbsent &&
  (readFrameObserved h wrongEncMsg true (fun bs => .ok bs)).event ==
    .encodingMismatch 1 (some 99) &&
  (readFrameObserved h goodMsg true (fun bs => .ok bs)).event == .accepted

--  (Owned): fixed setup budgets; forgotten owners stay permanently charged.
private def ownedBudget : OwnedBudget :=
  { senderLimit := 1, receiverLimit := 1, returnLimit := 1, workLimit := 4,
    separateSenderArena := false, senderBackingBytes := 64 }
private def badOwnedBudget : OwnedBudget :=
  { ownedBudget with senderBackingBytes := 16 }

#guard (admitRoute { serRoute with zeroLength := true } ownedCap).any fun h =>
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

--  (ZeroCopy): actor-specific completion events keyed by ticket, unique, independent
-- of physical reclamation on a shared slot.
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
      let tp5 : TrackedPool := ⟨p5, []⟩
      match completeTracked h tp5 t1 with
      | none => false
      | some tp6 =>
        let dupRefused := (completeTracked h tp6 t1).isNone
        match completeTracked h tp6 t2 with
        | none => false
        | some tp7 =>
          code == .ok && dupRefused &&
            tp6.completions == [⟨t1, t1.receiver, false⟩] &&
            tp7.completions.length == 2 &&
            tp7.completions.head? == some ⟨t2, t2.receiver, true⟩
    | _ => false

--  + (LoLa): setup-fixed budgets & completion records.
private def lolaLimits : UPProtocol.Transport.LoLa.Limits :=
  { metadata := 8, payload := 32, alignment := 8 }
private def lolaBudget : LoLaBudget := { ownerLimit := 1, workLimit := 2, returnLimit := 1 }
private def unfixedRoute : Route := { zcRoute with fixed := false }
private def badLolaSample : Bytes := [0, 0, 0]

#guard (admitRoute unfixedRoute zcCap).any fun h =>
  (rustSetup h lolaLimits 64 [] lolaBudget).isNone
#guard (admitRoute zcRoute zcCap).any fun h =>
  (rustSetup h lolaLimits 64 [] { lolaBudget with workLimit := 0 }).isNone &&
  match rustSetup h lolaLimits 64 [] lolaBudget with
  | none => false
  | some cfg =>
    let r0 : Receiver cfg := { queue := [badLolaSample, badLolaSample] }
    let (res1, r1) := pull cfg (fun _ => none) false r0
    res1 == .ownerLimit && r1.pending.length == 1 &&
      match complete r1 0 with
      | none => false
      | some afterComp =>
        afterComp.completions == [⟨0, 11⟩] && (complete afterComp 0).isNone

--  + + (Iceoryx2): fixed grant layout, full L-byte region,
-- full-initialization publication guard + atomic ZeroCopy.submit + wipe-before-return.
private def ioxLimits : UPProtocol.Transport.Iceoryx2.Limits :=
  { order := .littleEndian, alignment := 8, metadata := 16, payload := 32 }
private def decMeta : Decoded :=
  { format := 0, attributes := { goodMsg with payload := none },
    present := some true }

private def tokA : Bytes := [0xAA, 0xBB, 0xCC, 0xDD]
private def tokB : Bytes := [0x11, 0x22, 0x33, 0x44]
/-- A concrete selected metadata codec that round-trips exactly the two walkthrough tokens. -/
private def tokCodec : MetadataDecoder :=
  fun bs => if bs == tokA || bs == tokB then some decMeta else none

#guard (admitProfileRoute .sendOnly zcRoute zcCap).any fun ph =>
  match UPProtocol.Transport.ZeroCopy.initial ph.core with
  | none => false
  | some p0 =>
    match grantTransmit ph tokCodec p0 ioxLimits 64 128 4 2 goodMsg with
    | .error _ => false
    | .ok st0 =>
      let uninitBlocked :=
        match publishTransmit st0 with | .error .notInitialized => true | _ => false
      match writeTransmit st0 decMeta tokA [9, 8] (some (0, 4)),
            writeTransmit st0 decMeta tokB [9, 8] (some (0, 4)) with
      | some stA, some stB =>
        let canPub := match publishTransmit stA with | .ok out => out.code == .ok | _ => false
        match returnUnsent stA, returnUnsent stB with
        | some retA, some retB =>
          uninitBlocked && canPub && retA.phase == .returnedWiped &&
            retA.region.all (· == 0) && retA.region == retB.region
        | _, _ => false
      | _, _ => false

-- R02 / PA5 protected native response (`H = 48`, `E = 64`): exactly the 48-byte header-only
-- answer and the 64-byte Value are admitted on the checked handle; 16 and 56 bytes are refused,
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

-- R03 underfloor sender: on the checked E03 route a declared sender minimum of 8 bytes makes a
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

-- (ReturnBank): E >= 2H provisioning, derived room, fault coherence.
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

/-! ## 2. Profile & Neutral Wires: -/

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

--  (neutral + profile): invalid empty route rejected; receivingRole preserved on refusal.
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
      iss.problem == .missingLocality
  | .ok _ => false
#guard match validateReceiving ⟨"sub-role", badPeerPlan⟩ with
  | .error iss => iss.receivingRole == "sub-role" && iss.sendingRole == some "publisher" &&
      iss.problem == .localityConflict
  | .ok _ => false

-- role-bound sender derives ID, refuses mismatched supplied ID, preserves binding.
private def sendRole : SendingRole := ⟨"publisher", pubRouteKey, pubRawSrc, .explicitNone⟩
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

--  (neutral + profile): evolved XCDR2 [u8] reader / [u8, u32] writer fits maxExtent=48,
-- fails maxExtent=44 (which only fit the reader's 12-byte output).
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

-- an advisory or membership refusal at D leaves the call pending at D; the
-- first decision strictly after D closes it; an equal-time terminal success at D wins.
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
      !memLater.call.openCall && memLater.timeout == some (.refusal .membership) &&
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
    path := .direct directTrustOK }

-- Profile evidence beyond the neutral agreement: the stated Rust record, the Rust-only
-- domain, a one-way port policy at equal levels and a 64-bit address space.
private def ctx : ProfileContext :=
  { record := ⟨profileName, 0xf010, some 0xf010⟩, domain := .rustOnly,
    ports := ⟨2, some 2, 2, some .oneWay, false⟩, addressLimit := 2^64 }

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

-- direct unaligned Value with wrong writer yields.writer ->.nativeAgreement FIRST!
private def unalignedWrongWriter : UPProtocol.Wires.Native.Frame :=
  { packet := { sender := pubRawSrc, status := some 0, present := true, encoding := 0xf010,
                bytes := List.replicate 16 0 },
    base := 3, capacity := 16, initialized := 16, exclusive := true, generation := 1,
    writer := some ⟨{ nativeIdent with abi := "wrong-abi" }, 1, none⟩ }
private def unalignedRightWriter : UPProtocol.Wires.Native.Frame :=
  { unalignedWrongWriter with writer := some ⟨nativeIdent, 1, none⟩ }
private def alignedGoodFrame : UPProtocol.Wires.Native.Frame :=
  { unalignedRightWriter with base := 64 }

#guard match (inspectProfile ctx .plain nativeAgr unalignedWrongWriter).outcome with
  | .error .writer => true
  | _ => false
#guard ((inspectProfile ctx .plain nativeAgr unalignedWrongWriter).charge.map
    ProfileCharge.counter) == some .nativeAgreement
#guard match (inspectProfile ctx .plain nativeAgr unalignedRightWriter).outcome with
  | .error .storage => true
  | _ => false
#guard ((inspectProfile ctx .plain nativeAgr unalignedRightWriter).charge.map
    ProfileCharge.counter) == some .nativeShape
#guard match (inspectProfile ctx .plain nativeAgr alignedGoodFrame).outcome with
  | .ok .plainValue => true
  | _ => false
#guard (inspectProfile ctx .plain nativeAgr alignedGoodFrame).evidence.complete == true

-- Copy route: source base 4096 or 4097 makes no difference (only the private
-- destination 8192 is aligned and checked); clearing exclusivity refuses before any copy.
private def copyAgr := { nativeAgr with path := .copy 8192 64 true true }
private def copySource (base : Nat) := { alignedGoodFrame with base := base, capacity := 16 }
#guard (acquireCopy ctx .plain copyAgr (copySource 4096)).isSome
#guard (acquireCopy ctx .plain copyAgr (copySource 4097)).isSome
#guard match (assessCopy ctx .plain copyAgr (copySource 4097)).1.outcome with
  | .ok .plainValue => true
  | _ => false
-- The unified entry agrees: the profile path also accepts source base 4097.
#guard (assessProfile ctx .plain copyAgr (copySource 4097) none (fun _ => true)).outcome.isOk
#guard (assessCopy ctx .plain copyAgr (copySource 4097)).2 == [16]
#guard (assessCopy ctx .plain copyAgr { copySource 4096 with exclusive := false }).2 == []
-- A racing change of the shared source after acquisition leaves the image result unchanged;
-- typed reads need a validated image view held by its owner.
#guard (acquireCopy ctx .plain copyAgr (copySource 4096)).any fun x =>
  (match (inspectImage ctx .plain copyAgr x (copySource 4096).writer).outcome with
    | .ok .plainValue => true
    | _ => false) &&
  ((validateImage ctx .plain copyAgr x (copySource 4096).writer).any fun v =>
    (readImage v .held [] 0).isSome && (readImage v .returned [] 0).isNone)

--  (NC2): equal-extent Value with missing alignment check yields.nativeShape,
-- NO view, and leaves the RPC client call OPEN!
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

/-! ## 3. Profile Execution RPC: -.., -/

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
    ttl := ttl, priority := .cs4, code := code, body := some [42] }

-- Single external arrival path (`deliver` -> `deliverIngress`);
-- unprotected counted once in slot AND route ledger, NEVER populates lastAdvisory; verified
-- result-3 advisory leaves call OPEN so a subsequent verified result-0 success still wins!
private def unprotEv : ArrivalEvidence :=
  { response := corrResp 0 20 (some (RawCode.ofUCode .unauthenticated))
    responseCreatedAt := 101
    verdict := .unprotected (RawCode.ofUCode .unauthenticated) }
private def advEv : ArrivalEvidence :=
  { response := corrResp 0 20 (some (RawCode.ofUCode .aborted))
    responseCreatedAt := 102
    verdict := .verifiedAdvisory 3 }
private def succEv : ArrivalEvidence :=
  { response := corrResp 0 20 (some 0)
    responseCreatedAt := 105
    verdict := .verifiedSuccess (some [42]) }

private def sysA14_1 := runProfile [
  (ClockSample.both 100, .invoke false protInv),
  (ClockSample.both 100, .act false 0 (.submit .ok))
]
private def sysA14_2 := stepProfile sysA14_1 (ClockSample.both 101) (.deliver false 0 unprotEv)
private def sysA14_3 := stepProfile sysA14_2 (ClockSample.both 102) (.deliver false 0 advEv)
private def sysA14_4 := stepProfile sysA14_3 (ClockSample.both 105) (.deliver false 0 succEv)

#guard (sysA14_2.slots false).map ProfileSlot.unprotectedCount = some 1
#guard sysA14_2.ingress.unprotectedResponses = 1
#guard (sysA14_2.slots false).bind ProfileSlot.lastAdvisory = none
#guard (sysA14_2.slots false).bind ProfileSlot.outcome = none
#guard (sysA14_3.slots false).bind ProfileSlot.lastAdvisory = some 3
#guard (sysA14_3.slots false).bind ProfileSlot.outcome = none
#guard (sysA14_4.slots false).bind ProfileSlot.outcome =
  some (.delivered ⟨0, some [42], none, none, none⟩)

-- abandon at D+1 loses to logical deadline close at D (110); equal-time
-- D=110 wins under `stepInstant` before closing phase!
private def sTimeoutAfterAbandon :=
  stepProfile sysA14_1 (ClockSample.both 111) (.act false 0 (.abandon { ready := [.request] }))
private def sEqualTimeSuccess :=
  stepInstant sysA14_1 (ClockSample.both 110) [.deliver false 0 succEv]

#guard (sTimeoutAfterAbandon.slots false).bind ProfileSlot.outcome =
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
#guard (sTimeoutAfterAbandon.slots false).bind ProfileSlot.logicalClosedAt = some 110
#guard (sEqualTimeSuccess.slots false).bind ProfileSlot.outcome =
  some (.delivered ⟨0, some [42], none, none, none⟩)
#guard (sEqualTimeSuccess.slots false).bind ProfileSlot.logicalClosedAt = some 110

-- server refuses expired request (created 100, TTL 10,
-- arriving at 120) BEFORE dispatch; client DC1(e) rejects response whose single header TTL
-- expired (created 100, response.ttl 3, wall 105 < D=110) and counts `wireExpired = 1`!
private def expSrvReq : ServerRequest :=
  { id := 0, method := rpcMethodUri, source := rpcCallerUri, createdAt := 100, ttl := 10,
    protectedRoute := true, payload := some [1] }
private def srvTrace := runProfile [
  (ClockSample.both 100, .register rpcMethodUri .record),
  (ClockSample.both 120, .serverAdmit expSrvReq true)
]
private def agedRespEv : ArrivalEvidence :=
  { response := corrResp 0 3 (some 0), responseCreatedAt := 100,
    verdict := .verifiedSuccess (some [42]) }
private def sysAged := stepProfile sysA14_1 (ClockSample.both 105) (.deliver false 0 agedRespEv)

#guard srvTrace.dispatched = []
#guard srvTrace.ingress.serverExpired = 1
#guard (sysAged.slots false).bind ProfileSlot.outcome = none
#guard (sysAged.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .wireExpired)
#guard sysAged.ingress.wireExpired = 1

--  &: late response counted at ingress without mutating slot; observe + full
-- cleanup do NOT drop leaseHeld, blocking slot reuse until explicit dropLease!
private def allPass : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def reuseTrace := runProfile [
  (ClockSample.both 100, .invoke false protInv),
  (ClockSample.both 100, .act false 0 (.submit .ok)),
  (ClockSample.both 105, .deliver false 0 succEv),
  (ClockSample.both 106, .deliver false 0 succEv),
  (ClockSample.both 107, .act false 0 .observe),
  (ClockSample.both 108, .act false 0 (.cleanup allPass)),
  (ClockSample.both 109, .invoke false protInv)
]
private def afterDrop :=
  stepProfile (stepProfile reuseTrace (ClockSample.both 110) (.act false 0 .dropLease))
    (ClockSample.both 111) (.invoke false protInv)

#guard reuseTrace.ingress.lateResponses = 1
#guard (reuseTrace.slots false).any fun s => s.leaseHeld && !slotAvailable s
#guard reuseTrace.refusals.contains .resourceExhausted
#guard (afterDrop.slots false).any fun s => s.tenure == 1

/-! ## 4. Profile Transport Boundary Proofs -/

namespace ProfileChecks

private def zcVarRoute : Route := { zcRoute with fixed := false }
private def zcVarHandle : Handle := ⟨zcVarRoute, zcCap, by decide⟩
private def zcFixHandle : Handle := ⟨zcRoute, zcCap, by decide⟩
/-- Admitted send-only R02 profile handles over the fixed and variable routes. -/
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
  { format := 0, attributes := { goodMsg with payload := none }, present := some false }
private def absentCodec : MetadataDecoder :=
  fun bs => if bs == [1, 2, 3, 4] then some absentMeta else none

/--  + (positive): Full `grantTransmit -> writeTransmit -> publishTransmit`
produces an exact `L`-byte frame, atomically consumes the `ZeroCopy.Pool` writer slot,
and prevents double publication. -/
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
               st2.phase == .published &&
               (match publishTransmit st2 with
                | .error .notInitialized => true | _ => false) &&
               st2.pool.port.queued.length == 2) = true := by decide +kernel

/--  + (negative): Rejects zero `metaLen`, uninitialized publish,
non-empty payload with `present = some false`, payload growth past granted length,
mismatched `metaLen`, and forged `grantAttrs`. -/
theorem neg_invalid_writes_and_uninit_publish_rejected :
    (match UPProtocol.Transport.ZeroCopy.initial zcVarHandle with
     | none => false
     | some p0 =>
       let zeroMetaBad :=
         (grantTransmit zcVarProfile presentCodec p0 ioxLimits 64 128 0 2 goodMsg).isOk == false
       match grantTransmit zcVarProfile presentCodec p0 ioxLimits 64 128 4 2 goodMsg,
             grantTransmit zcVarProfile absentCodec p0 ioxLimits 64 128 4 2 goodMsg with
       | .ok st0, .ok sa0 =>
         let uninitBad :=
           match publishTransmit st0 with | .error .notInitialized => true | _ => false
         -- The absent codec round-trips, so only the non-empty payload is refused.
         let absentNonEmptyBad :=
           (writeTransmit sa0 absentMeta [1, 2, 3, 4] [7] none).isNone
         let growthBad :=
           (writeTransmit st0 decMeta [1, 2, 3, 4] [1, 2, 3] none).isNone
         let metaLenBad :=
           (writeTransmit st0 decMeta [1, 2, 3] [9, 8] none).isNone
         let forgedMeta : Decoded :=
           { format := 0, attributes := { goodMsg with payload := none, ttl := some 99 },
             present := some true }
         let forgedBad :=
           (writeTransmit st0 forgedMeta [1, 2, 3, 4] [9, 8] none).isNone
         zeroMetaBad && uninitBad && absentNonEmptyBad && growthBad &&
           metaLenBad && forgedBad
       | _, _ => false) = true := by decide +kernel

/--  + (negative & positive): LoLa profile setup refuses
`returnLimit < ownerLimit` and admits `returnLimit ≥ ownerLimit`. -/
theorem lola_return_limit_covers_owner_limit :
    (rustSetup zcFixHandle lolaLimits 64 []
      { ownerLimit := 2, workLimit := 2, returnLimit := 1 }).isNone ∧
    (rustSetup zcFixHandle lolaLimits 64 []
      { ownerLimit := 2, workLimit := 2, returnLimit := 2 }).isSome := by decide +kernel

/--  + (negative & positive): Owned profile refuses
`returnLimit < receiverLimit`; `releaseBudgeted` revokes read access while deferring
physical cleanup and retaining receiver charge until `completeReturn`. -/
theorem owned_budget_and_deferred_return :
    let h : Handle := ⟨{ serRoute with zeroLength := true }, ownedCap, by decide⟩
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
                 (completeReturn ba5 rid).isOk == false
         | _ => false) = true := by decide +kernel

/--  + (negative & positive): `provisionEndpoints` partitions `S = A + E`
into `A` active and `E` vacant reserve endpoints; vacant slots reject `.arrive`;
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

/--  + (negative & positive): Retained per-route owner budgets block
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

/--  + (negative): Duplicate route provisioning reports the actual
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

/--  (negative & positive): Zero-size native routes require `zeroLength` capability
and numeric `senderMin` exceeding route/capability `maxBytes` is refused. -/
theorem zero_size_native_and_sender_min :
    let zn : Route :=
      { serRoute with wire := .native 7 0 8, zeroLength := false }
    let znCapOk : Capability := { ownedCap with layouts := [7] }
    let znCapNoZ : Capability := { noZeroCap with layouts := [7] }
    setupProfile .receive zn znCapNoZ = some ⟨10, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile .receive zn znCapOk = none ∧
    setupProfile .sendOnly serRoute ownedCap (some 33) =
      some ⟨10, .invalidArgument, .receiveMinimum 33⟩ ∧
    setupProfile .sendOnly serRoute ownedCap (some 16) = none := by decide +kernel

/--  (positive): `admitProfileRoute` produces a `ProfileHandle` whose `core.route`
is provably equal to `effectiveRoute` and used by `readFrameProfile`. -/
theorem profile_handle_binds_effective_route :
    (admitProfileRoute .receive serRoute ownedCap).any fun ph =>
      ph.core.route.zeroLength &&
        (readFrameProfile ph emptyMsg true (fun bs => .ok bs)).event == .payloadAbsent := by
  decide +kernel

/--  (negative & positive): Profile `iceoryx2` limits cap the enclosing region at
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
    UPProtocol.Transport.Iceoryx2.check pl oversized = some .extent ∧
    UPProtocol.Transport.Iceoryx2.check pl zeroMeta = some .extent := by decide +kernel

end ProfileChecks

/-! ## 4. Wires regressions: every and witness now fails -/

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
private def tab : Replay.Table :=
  {plan := ⟨topic, [⟨"pub",src,topic,.unconfigured⟩],.unconfigured⟩, policy := fun _ => pol false}
private def one : Identity := ⟨"byte",1,1,.scalar .u8 1 1,"abi",true⟩
private def zero : Identity := ⟨"empty",0,1,.empty,"abi",true⟩
private def direct : UPProtocol.Wires.Native.Path := .direct ⟨some 1,1,false,1⟩
private def cp : UPProtocol.Wires.Native.Path := .copy 4096 128 true true
private def ag (p : UPProtocol.Wires.Native.Path) : Agreement :=
  ⟨"r",one,one,0xf020,some ⟨one,0xf020,[⟨0,1⟩],"e2e-native-v1"⟩,0,⟨some 0xf020,[]⟩,p,none⟩
private def c3 : ProfileContext :=
  { record := ⟨profileName, 0xf020, some 0xf020⟩, domain := .rustOnly,
    ports := ⟨1, some 1, 1, some .oneWay, false⟩, addressLimit := 2^64 }
private def frame (bs : UPProtocol.Wires.Bytes) (s : RawSource := src) : Frame :=
  ⟨⟨bs,s,some 0,0xf020,true⟩,256,128,some ⟨one,0,none⟩,1,bs.length,true⟩
private def topicFrame (start n : Nat) : Frame :=
  let s : E2E.Sender := ⟨.ofNat 32 idVal,.ofNat 48 start,1,n+1,true⟩
  frame ((Native.emitValue (ag direct) s false [42]).2.toOption.getD [])
private def prof (t : Replay.Table) (f : Frame) :=
  assessProfile c3 (.ingress t) (ag direct) f none (fun _ => true)
private def tableOf (r : ProfileReport) (t : Replay.Table) := (r.update.map (·.table)).getD t
private def why (r : ProfileReport) := r.charge.map (·.cause)
private def errOf {ε α : Type} (x : Except ε α) : Option ε :=
  match x with
  | .error e => some e
  | .ok _ => none
private def coreTable (r : Report) (t : Replay.Table) := (r.update.map (·.table)).getD t
private def t4 := tableOf (prof tab (topicFrame 0 4)) tab
private def t6 := tableOf (prof t4 (topicFrame 0 6)) t4

-- the join at 4 records coordinates and contributes to neither adoption figure.
#guard (t4.cells idVal).figures.join == some ⟨4,1⟩
#guard (t4.cells idVal).figures.notDelivered == .exact 0
#guard (t4.cells idVal).figures.neverArrived.isNone
#guard (t6.cells idVal).figures.pending == 1

-- refusals keep the committed receipt on both paths, matching the core.
private def late := prof t6 (topicFrame 0 5)
private def lateC := (assessCopy c3 (.ingress t6) (ag cp) (topicFrame 0 5)).1
private def core5 := Native.assess (.ingress t6) (ag direct) (topicFrame 0 5) none (fun _ => true)
#guard why late == some (.replay .lateTopic) && late.update.isSome
#guard why lateC == some (.replay .lateTopic) && lateC.update.isSome
#guard ((tableOf late t6).cells idVal).figures.pending == 0
#guard ((tableOf late t6).cells idVal).figures.late == 1
#guard ((tableOf late t6).cells idVal).state == ((coreTable core5 t6).cells idVal).state
#guard why (prof (tableOf late t6) (topicFrame 0 5)) == some (.replay .duplicate)
private def held := (Replay.acquire t4 idVal ⟨6,1⟩).table
private def lost := prof held (topicFrame 0 5)
#guard why lost == some (.replay .contended) && lost.update.isSome
#guard ((tableOf lost held).cells idVal).figures.refused .contended == 1
private def pfNext (t : Replay.Table) (n : Nat) := tableOf (prof t (topicFrame 7 n)) t
private def cfNext (t : Replay.Table) (n : Nat) :=
  coreTable (Native.assess (.ingress t) (ag direct) (topicFrame 7 n) none (fun _ => true)) t
#guard [0,1,2].all fun n => why (prof t4 (topicFrame 7 n)) == some (.replay .stale) &&
  (prof t4 (topicFrame 7 n)).update.isSome
#guard (([0,1,2].foldl pfNext t4).cells idVal).figures.resyncs == 1
#guard (([0,1,2].foldl pfNext t4).cells idVal).state ==
  (([0,1,2].foldl cfNext t4).cells idVal).state
#guard (([0,1,2].foldl (fun t n => tableOf (assessCopy c3 (.ingress t) (ag cp)
  (topicFrame 7 n)).1 t) t4).cells idVal).figures.resyncs == 1

-- nothing is copied before admission; the tie comes first.
private def val : Reply := ⟨(deriveID key server).getD 0,1,⟨1,1⟩,0,.ok,0⟩
private def resp := frame ((Native.emitReply (ag direct) val (some [7])).toOption.getD []) server
private def rm := Mode.reply client client.tenure
private def wrong := Mode.reply client {client.tenure with generation := 2}
#guard (assessCopy c3 (.ingress tab) (ag cp) (frame [1,2])).2 == []
#guard why (assessCopy c3 (.ingress tab) (ag cp) (frame [1,2])).1 == some .length
private def badEnc := {topicFrame 0 4 with packet := {(topicFrame 0 4).packet with encoding := 1}}
#guard (assessCopy c3 (.ingress tab) (ag cp) badEnc).2 == []
-- On a protected route another identifier is unprotected traffic, refused before any copy.
#guard why (assessCopy c3 (.ingress tab) (ag cp) badEnc).1 == some .unprotected
#guard (assessCopy c3 wrong (ag cp) resp (some 90)).2 == []
#guard why (assessCopy c3 wrong (ag cp) resp (some 90)).1 == some .tie
#guard (assessCopy c3 rm (ag cp) resp (some 90)).2 == [49]
#guard (assessCopy c3 rm (ag cp) resp (some 90)).1.completion == some (.value .responseValue)

-- a corrupted image yields no view, so no typed read of the altered byte exists.
private def badCRC := frame ((topicFrame 0 4).packet.bytes.set 32 43)
#guard why (assessCopy c3 (.ingress tab) (ag cp) badCRC).1 == some (.wire .corrupt)
#guard (acquireCopy c3 (.ingress tab) (ag cp) badCRC).any fun x =>
  (validateImage c3 (.ingress tab) (ag cp) x badCRC.writer).isNone
#guard (acquireCopy c3 (.ingress tab) (ag cp) (topicFrame 0 4)).any fun x =>
  (validateImage c3 (.ingress tab) (ag cp) x (topicFrame 0 4).writer).any fun v =>
    readImage v .held [] 0 == some ⟨.u8,42⟩

-- frame-only time refusals keep the call pending; a failed clock read is uncharged.
private def opFail := assessProfile c3 rm (ag direct) resp (some 90) (fun _ => false)
#guard opFail.client.any fun u => u.call.openCall && u.call.last == some .operation
private def agedP :=
  assessProfile c3 rm (ag direct) resp (some 90) (fun _ => true) (some 1) (some 80)
#guard agedP.client.any fun u => u.call.openCall && u.call.last == some .responseAge
private def noClock := assessProfile c3 rm (ag direct) resp none (fun _ => true)
#guard noClock.charge.isNone && noClock.client.any (!·.call.openCall)
#guard (Native.assess rm (ag direct) resp none (fun _ => true)).charge.isNone
#guard (assessProfile c3 rm (ag direct) resp (some 90) (fun _ => true)).completion ==
  some (.value .responseValue)

-- an advisory at D leaves the call pending on both paths.
private def advisory : Reply := {val with result := 3, status := .aborted, refusal := 2}
private def ctrl : Frame :=
  let f := frame ((Native.emitReply (ag direct) advisory none).toOption.getD []) server
  {f with packet := {f.packet with status := some 10}, writer := none}
#guard (assessProfile c3 rm (ag direct) ctrl (some 100) (fun _ => true)).client.any
  (fun u => u.call.openCall && u.call.advisory == some 2 && u.timeout.isNone)
#guard (Native.assess rm (ag direct) ctrl (some 100) (fun _ => true)).client.any (·.call.openCall)
#guard (UPProtocol.Wires.Rpc.expire client 100).timeout.isNone
#guard (UPProtocol.Wires.Rpc.expire client 101).timeout == some .deadline
#guard (assessProfile c3 rm (ag direct) resp (some 100) (fun _ => true)).completion ==
  some (.value .responseValue)

-- null and unrepresentable storage is refused on every path.
private def az := {ag direct with expected := zero, built := zero, release := none}
private def fz := {frame [] with base := 0, writer := some ⟨zero,0,none⟩}
#guard !(assessProfile c3 .plain az fz none (fun _ => true)).outcome.isOk
#guard (assessProfile c3 .plain az {fz with base := 256} none (fun _ => true)).outcome.isOk
#guard (borrow .plain {az with path := .copy 0 1 true true} {fz with base := 256} .idle).loan.isNone
private def reroute := {ag cp with path := .copy 0 128 true true}
#guard (setupNativeProfile c3 reroute 32).map (·.cause) == some .copyNullDestination
private def addrMax := {resp with base := 2^64 - 48}
#guard (assessProfile c3 rm (ag direct) addrMax (some 90) (fun _ => true)).completion.isNone
#guard why (assessProfile c3 rm (ag direct) addrMax (some 90) (fun _ => true)) == some .storage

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

-- exact setup causes survive admission; the Rust record and domain are checked.
private def initDrop := {ag cp with path := .copy 4096 1 true true}
#guard (setupNativeProfile c3 initDrop 48).map (·.cause) ==
  some (.copyCapacityInsufficient 1 49)
#guard (assessProfile c3 rm initDrop resp (some 90) (fun _ => true)).setupIssue.map (·.cause) ==
  some (.copyCapacityInsufficient 1 49)
#guard why (assessProfile c3 rm initDrop resp (some 90) (fun _ => true)) ==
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

-- the profile supplies finality; the neutral rule alone never finalizes.
private def q : Replay.Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩
private def go (x : Replay.Slot) (s : Stamp) := Replay.account x s (Replay.dispatch q x.state s)
private def joined := go {} ⟨0,1⟩
#guard profileAnswer q joined ⟨0,2⟩ .stale == .control true 1
#guard UPProtocol.Wires.Rpc.answer UPProtocol.Wires.Rpc.advisoryOnly q joined ⟨0,2⟩ .stale ==
  .control false 1
#guard (rustPolicy .topic true ⟨.asil, .e2e, .enforce⟩ q.limit).strict == false
#guard (rustPolicy .request true ⟨.asil, .e2e, .enforce⟩ q.limit).strict == true

-- incoherent roles are refused; emissions follow the role family.
private def pub (res : Nat) : SendingRole :=
  ⟨"publisher", ⟨.publish, res, none, .explicitNone⟩, src, .explicitNone⟩
private def bound (res : Nat) := (openBoundSender (pub res) none (some 0) (some 0)).toOption
#guard (bound 32769).isNone && (bound 32768).isSome
#guard errOf (openBoundSender (pub 32769) none (some 0) (some 0)) ==
  some (.invalidRole "publisher" (pub 32769).key .incoherentResource)
#guard (openBoundSender (pub 32768) none none (some 0)).toOption.isNone
private def missingLoc (r : Nat) : SendingRole :=
  ⟨"same",⟨.publish,r,none,.missing⟩,src,.explicitNone⟩
private def err (r : Nat) : Option SenderSetupError :=
  match openBoundSender (missingLoc r) none (some 0) (some 0) with
  | .ok _ => none
  | .error e => some e
#guard err 32768 != err 32769
private def serv : SendingRole := ⟨"server",key,server,.explicitNone⟩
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

--  (serialized): an aged advisory is refused by name and never recorded as advice.
private def adPkt : UPProtocol.Wires.Rpc.Packet :=
  ⟨(Serialized.emitReply d1 advisory (.detail (some [1])) true).toOption.getD [],server,
    some 10,0xf011,true⟩
private def aged : UPProtocol.Wires.Rpc.Clocks := ⟨some 90, some 1, some 80, true⟩
#guard (UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated client client.tenure d1 adPkt
  aged true).update.call.advisory.isNone
#guard (UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated client client.tenure d1 adPkt
  aged true).update.call.last == some .responseAge
#guard (UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated client client.tenure d1 adPkt
  ⟨some 90, none, none, true⟩ true).update.call.advisory == some 2

-- Tier-1B regression (W04/E05-03): effective writer integrity is the minimum across the
-- service's level and every capable writer, and becomes unknown if any writer is unknown.
#guard effectiveWriter { c3 with
    ports := { c3.ports with serviceLevel := 3, writerLevel := some 2 },
    otherWriters := [some 1] } == some 1 &&
  effectiveWriter { c3 with
    ports := { c3.ports with serviceLevel := 3, writerLevel := some 2 },
    otherWriters := [none] } == none

-- Tier-1B regression (W14): `deployment.native` is the sole authoritative native agreement;
-- built-in `0xF0E2` is never exempt when unagreed, and conflicting record agreements fail setup.
#guard (setupNativeProfile { c3 with record := ⟨profileName, 0xf0e2, none⟩ }
    (ag direct) 48).map (·.cause) == some (.identifierUnagreed 0xf0e2)

end WireChecks

section Tier1BTransportRegressions
-- Tier-1B regression (T01): teardown checks the outside callback barrier before the closed-route
-- no-op; an outside repeat close on an already-closed route still waits while a callback runs,
-- whereas a self-close completes immediately without waiting for itself.
private def t1bCb : Callback := ⟨1, ⟨⟨0, 0, 0⟩, 1⟩⟩
private def t1bClosedRunning : Port := { closed := true, running := some t1bCb }
#guard (admitRoute { serRoute with zeroLength := true } ownedCap).any fun h =>
  (control h t1bClosedRunning .library .close none).1 == none &&
  (control h t1bClosedRunning .library .close (some t1bCb)).1 == some .ok

-- Tier-1B regression (T11): `pullCall` keeps a refused head's charge while advancing to deliver
-- the next admitted sample, and distinguishes genuine `H` exhaustion from `.empty`/`.workLimit`.
private def t1bPullRoute : Route :=
  { number := 7, source := srcUri, storage := .zeroCopy,
    maxBytes := 2, depth := 1, slots := 1, alignment := 1 }
private def t1bPullHandle : Handle := ⟨t1bPullRoute, { storage := .zeroCopy }, by decide⟩
private def t1bPullLimits : UPProtocol.Transport.Iceoryx2.Limits :=
  { metadata := 1, payload := 2, alignment := 1 }
private def t1bRefusedFrm : UPProtocol.Transport.Iceoryx2.Frame :=
  ⟨8, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨0, 0, 0, 1⟩, 64, [0]⟩
private def t1bAdmittedFrm : UPProtocol.Transport.Iceoryx2.Frame :=
  ⟨8, UPProtocol.Transport.Iceoryx2.header .littleEndian ⟨1, 1, 1, 1⟩, 64, [1, 8]⟩
private def t1bPullDecode : UPProtocol.Transport.Bytes → Option Decoded := fun _ =>
  some { attributes := { id := baseId, source := srcUri, kind := .publish, encoding := some 0 },
         present := some true }
private def t1bPullBank (h : Nat) (budgets : List (Nat × Nat)) (arrivals : Nat) : Option Bank := do
  let ep : EndpointProvision :=
    { activeEndpoints := 1, extraEndpoints := 2 * h, routeBudgets := budgets, aggregateH := h,
      bounds := ⟨2, 3, 3⟩, subStorage := 100, retStorage := 100 }
  let b ← (provisionEndpoints ep).toOption
  return (List.replicate arrivals
    ({ actor := .transport, action := .arrive } : UPProtocol.Profile.Transport.ReturnBank.Event)
  ).foldl step b
#guard (t1bPullBank 2 [(7, 2)] 2).any (fun b =>
    match (pullCall b ⟨0, 0⟩ t1bPullHandle t1bPullLimits
      (fun id => if id < 1 then t1bRefusedFrm else t1bAdmittedFrm) t1bPullDecode 2).1 with
    | .delivered _ => true | _ => false) &&
  (t1bPullBank 1 [(7, 1)] 2).any (fun b =>
    (pullCall b ⟨0, 0⟩ t1bPullHandle t1bPullLimits
      (fun id => if id < 1 then t1bRefusedFrm else t1bAdmittedFrm) t1bPullDecode 3).1 ==
    .hExhausted)
end Tier1BTransportRegressions

end UPProtocol.Profile.Examples
