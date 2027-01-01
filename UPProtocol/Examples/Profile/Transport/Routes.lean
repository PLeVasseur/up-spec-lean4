-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Transport.Routes

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Transport.Routes`

Relocated from `UPProtocol.Thm.Profile.Transport.Routes` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Transport

namespace Routes
open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.ZeroCopy

/-- Paired PA4 / PA9 witness: a wire declaring smallest encoding `8` on a binding whose
smallest payload is `1` (`zeroLength = false`, `bindingMin = some 1`) admits the send-only
route and refuses the receive route in both preparation and setup naming `0`. -/
theorem pa4_pa9_paired_witness :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 41, source := src, storage := .owned, wire := .serialized,
        maxBytes := 32, alignment := 8, zeroLength := false }
    let cap : Capability :=
      { storage := .owned, maxBytes := 64, alignment := 16, zeroLength := false,
        backingBytes := 1024 }
    prepareProfile .sendOnly rt cap (some 8) (some 1) = none ∧
    setupProfile .sendOnly rt cap (some 8) (some 1) = none ∧
    prepareProfile .receive rt cap (some 8) (some 1) =
      some ⟨41, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile .receive rt cap (some 8) (some 1) =
      some ⟨41, .invalidArgument, .receiveMinimum 0⟩ := by
  decide +kernel

/-- Paired PA5 witness on a valid RPC response route (`source.resource = 1`, concrete reply
`sink` with `resource = 0`, `role = .rpcResponse`): `H = 48`, `A = 8`, `N = 16`, `E = 64`
is admitted on a binding carrying `48..64` bytes (`bindingMin = some 48`) and refused
naming `48` on a binding whose smallest payload is `49` (`bindingMin = some 49`), while
a mismatched topic source is rejected as a role/URI conflict. -/
theorem pa5_protected_native_response_witness :
    let spec : PayloadSpec := protectedNativeResponseSpec 8 16
    let topicSrc : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let topicRt : Route := { pa5ResponseRoute with source := topicSrc, sink := none }
    prepareProfileSpec .rpcResponse .bidirectional pa5ResponseRoute pa5Capability
      spec none (some 48) = none ∧
    setupProfileSpec .rpcResponse .bidirectional pa5ResponseRoute pa5Capability
      spec none (some 48) = none ∧
    prepareProfileSpec .rpcResponse .bidirectional pa5ResponseRoute pa5Capability
      spec none (some 49) = some ⟨42, .invalidArgument, .receiveMinimum 48⟩ ∧
    setupProfileSpec .rpcResponse .bidirectional pa5ResponseRoute pa5Capability
      spec none (some 49) = some ⟨42, .invalidArgument, .receiveMinimum 48⟩ ∧
    (setupProfileSpec .rpcResponse .bidirectional topicRt pa5Capability
      spec none (some 48)).isSome = true ∧
    (setupProfileSpec .topic .bidirectional pa5ResponseRoute pa5Capability
      spec none (some 48)).isSome = true := by
  decide +kernel

/-- PA8 witness: a route whose smallest payload (`4`) lies below its binding's numeric
minimum (`8`) is refused in both preparation and setup with `.receiveMinimum 4`. -/
theorem pa8_below_binding_min_refused :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 43, source := src, storage := .owned, wire := .serialized,
        maxBytes := 32, alignment := 8, zeroLength := false }
    let cap : Capability :=
      { storage := .owned, maxBytes := 64, alignment := 8, zeroLength := false,
        backingBytes := 1024 }
    prepareProfile .sendOnly rt cap (some 4) (some 8) =
      some ⟨43, .invalidArgument, .receiveMinimum 4⟩ ∧
    setupProfile .sendOnly rt cap (some 4) (some 8) =
      some ⟨43, .invalidArgument, .receiveMinimum 4⟩ := by
  decide +kernel

private def fixtureEvidence (r : Route) (m : Message) : ReadEvidence :=
  { decoded := some
      { format := r.metadataFormat, attributes := { m with payload := none },
        present := some m.payload.isSome, wire := some r.wire, family := some r.family,
        layout := some r.metadataLayout } }

private def rpcEvidence (r : Route) (m : Message) : ReadEvidence :=
  let request : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, kind := .request,
      source := ⟨"ecu1", 0x100, 1, 1, 0⟩, sink := some pa5ResponseRoute.source,
      priority := .cs4, ttl := some 1000 }
  { fixtureEvidence r m with
    tie := some ⟨request, 2, 2, true, some (1, 2), some (1, 2)⟩
    admittedSender := some r.source
    nativePreflight := fun route msg =>
      if route == r && msg == m then .ready else .unavailable }

private def observedExtent (ph : ProfileHandle) (m : Message) : ReadEvent × Nat :=
  let obs := readFrameObserved ph m true Except.ok (rpcEvidence ph.core.route m)
  (obs.event, obs.read.calls)

/-- Regression: conflicting payload descriptors and an oversized outer minimum are
rejected through `checkSingleDeclaration` and `setupTransportProfile`
(a serialized receiver on a nonzero-floor binding is never admitted by attaching a native or
protected spec, and `senderMin = some 33` on a 32-byte route is never erased by
`.wire .serialized none`). -/
theorem r02_conflicting_forms_and_lost_floor_refused :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let serRt : Route :=
      { number := 44, source := src, storage := .owned, wire := .serialized,
        maxBytes := 32, alignment := 8, zeroLength := false }
    let capZero : Capability :=
      { storage := .owned, maxBytes := 64, alignment := 8, zeroLength := true,
        backingBytes := 1024, layouts := [1, 9] }
    let capNonZero : Capability := { capZero with zeroLength := false }
    let dLostFloor : RouteDeclaration :=
      { direction := .bidirectional, route := serRt, senderMin := some 33,
        payloadSpec := some (.wire .serialized none), qos := { role := .topic } }
    let dSerWithNativeSpec : RouteDeclaration :=
      { direction := .receive, route := serRt,
        payloadSpec := some (.wire (.native 1 8 8) none), qos := { role := .topic } }
    let dSerWithProtSpec : RouteDeclaration :=
      { direction := .receive, route := serRt,
        payloadSpec := some (.protectedNativeResponse 48 64), qos := { role := .topic } }
    checkSingleDeclaration dLostFloor capZero =
      some ⟨44, .invalidArgument, .receiveMinimum 33⟩ ∧
    checkSingleDeclaration dSerWithNativeSpec capNonZero (some 1) =
      some ⟨44, .invalidArgument, .payloadConflict "wire_mismatch"⟩ ∧
    checkSingleDeclaration dSerWithProtSpec capNonZero (some 1) =
      some ⟨44, .invalidArgument, .payloadConflict "protected_requires_native"⟩ ∧
    setupTransportProfile [dLostFloor] capZero {} (zeroHManagerEnvelope 1 1) ⟨true, true⟩ =
      some ⟨44, .invalidArgument, .receiveMinimum 33⟩ ∧
    setupTransportProfile [dSerWithNativeSpec] capNonZero {} (zeroHManagerEnvelope 1 1)
      ⟨true, true⟩ (some 1) = some ⟨44, .invalidArgument, .payloadConflict "wire_mismatch"⟩ ∧
    setupTransportProfile [{ dSerWithProtSpec with qos.deadlineNs := some 1024 }]
      capNonZero {} (zeroHManagerEnvelope 1 1) ⟨true, true⟩ (some 1) =
      some ⟨44, .invalidArgument, .payloadConflict "protected_requires_native"⟩ ∧
    setupTransportProfile [{ dLostFloor with senderMin := none }] capZero {}
      (zeroHManagerEnvelope 1 1 (some (1, 1, 1))) ⟨true, true⟩ = none := by
  decide +kernel

/-- Operational regression: on an admitted protected native RPC response handle
(`H = 48, E = 64`), `Route.accepts`, `acceptsSend`, `Metadata.compatibleFor`,
`Owned.allocate`, and `readFrameObserved` all accept lengths `48` and `64` and refuse
`16` and `56`; on a protected native topic (`H = 32, E = 48`) and RPC request
(`H = 48, E = 64`), only outer extent `E` is admitted. -/
theorem r02_protected_extents_operational :
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let respSrc : Uri := ⟨"ecu2", 0x200, 1, 1, 1⟩
    let reply : Uri := ⟨"ecu1", 0x100, 1, 1, 0⟩
    let mkResp (n : Nat) : Message :=
      { id := id, kind := .response, source := respSrc, sink := some reply,
        requestId := some id, encoding := some 0, payload := some (List.replicate n 0) }
    let mkDec (m : Message) : Metadata.Decoded :=
      { format := 0, attributes := { m with payload := none }, present := some true,
        wire := some (.native 9 16 8) }
    let respOk : Bool :=
      match pa5AdmittedHandle with
      | none => false
      | some ph =>
        let r := ph.core.route
        r.extents == some (.dual 48 64) &&
        r.accepts (mkResp 48) && r.accepts (mkResp 64) &&
        !r.accepts (mkResp 16) && !r.accepts (mkResp 56) &&
        ph.acceptsSend (mkResp 48) && ph.acceptsSend (mkResp 64) &&
        !ph.acceptsSend (mkResp 16) && !ph.acceptsSend (mkResp 56) &&
        Metadata.compatibleFor .receive r (mkDec (mkResp 48)) 48 &&
        Metadata.compatibleFor .receive r (mkDec (mkResp 64)) 64 &&
        !Metadata.compatibleFor .receive r (mkDec (mkResp 16)) 16 &&
        !Metadata.compatibleFor .receive r (mkDec (mkResp 56)) 56 &&
        (Owned.allocate ph.core {} (mkResp 48)).isSome &&
        (Owned.allocate ph.core {} (mkResp 64)).isSome &&
        (Owned.allocate ph.core {} (mkResp 16)).isNone &&
        (Owned.allocate ph.core {} (mkResp 56)).isNone &&
        observedExtent ph (mkResp 48) == (.accepted, 1) &&
        observedExtent ph (mkResp 64) == (.accepted, 1) &&
        observedExtent ph (mkResp 16) == (.nativeShape, 0) &&
        observedExtent ph (mkResp 56) == (.nativeShape, 0)
    let topicSrc : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let topicRt : Route :=
      { number := 45, source := topicSrc, storage := .owned, wire := .native 9 16 8,
        maxBytes := 48, alignment := 8, zeroLength := false }
    let mkTopic (n : Nat) : Message :=
      { id := id, kind := .publish, source := topicSrc, encoding := some 0,
        payload := some (List.replicate n 0) }
    let topicOk : Bool :=
      match admitProfileSpec .topic .bidirectional topicRt pa5Capability
          (protectedNativeTopicSpec .topic 8 16) none (some 48) with
      | none => false
      | some ph =>
        ph.core.route.accepts (mkTopic 48) &&
        !ph.core.route.accepts (mkTopic 16) &&
        !ph.core.route.accepts (mkTopic 32)
    let reqRt : Route :=
      { number := 46, source := reply, sink := some respSrc, storage := .owned,
        wire := .native 9 16 8, maxBytes := 64, alignment := 8, zeroLength := false }
    let mkReq (n : Nat) : Message :=
      { id := id, kind := .request, source := reply, sink := some respSrc,
        priority := .cs4, ttl := some 1000, encoding := some 0,
        payload := some (List.replicate n 0) }
    let reqOk : Bool :=
      match admitProfileSpec .rpcRequest .bidirectional reqRt pa5Capability
          (protectedNativeTopicSpec .rpcRequest 8 16) none (some 64) with
      | none => false
      | some ph =>
        ph.core.route.accepts (mkReq 64) &&
        !ph.core.route.accepts (mkReq 48) &&
        !ph.core.route.accepts (mkReq 16)
    respOk = true ∧ topicOk = true ∧ reqOk = true := by
  decide +kernel

/-- `E = H` regression (zero-sized inner native type `N = 0`, `H = E = 48`): setup
admits the response even with `zeroLength = false`, runtime checks accept only `48` (never
`0` or `16`), and branch classification requires the E2E header selector. -/
theorem r02_e_eq_h_requires_header_selector :
    let respSrc : Uri := ⟨"ecu2", 0x200, 1, 1, 1⟩
    let reply : Uri := ⟨"ecu1", 0x100, 1, 1, 0⟩
    let rt : Route :=
      { number := 47, source := respSrc, sink := some reply, storage := .owned,
        wire := .native 9 0 8, maxBytes := 48, alignment := 8, zeroLength := false }
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let mkResp (n : Nat) : Message :=
      { id := id, kind := .response, source := respSrc, sink := some reply,
        requestId := some id, encoding := some 0, payload := some (List.replicate n 0) }
    let admOk : Bool :=
      match admitProfileSpec .rpcResponse .bidirectional rt pa5Capability
          (protectedNativeResponseSpec 8 0) none (some 48) with
      | none => false
      | some ph =>
        ph.core.route.accepts (mkResp 48) &&
        !ph.core.route.accepts (mkResp 0) &&
        !ph.core.route.accepts (mkResp 16)
    admOk = true ∧
    classifyProtectedResponse 48 48 48 none = .needsHeaderSelector ∧
    classifyProtectedResponse 48 48 48 (some true) = .value ∧
    classifyProtectedResponse 48 48 48 (some false) = .headerOnlyAnswer ∧
    classifyProtectedResponse 48 48 0 (some true) = .invalidExtent := by
  decide +kernel

/-- Concrete PP1 verification with an instrumented `StateM Nat` decoder: on a present empty
payload with matching encoding, each PP1 variant ((a) valid empty decode, (b) invalid input
decode error, (c) recoverable allocation failure) invokes the decoder strictly once
(`count = 1`), while an absent payload invokes it zero times (`count = 0`). -/
theorem pp1_variants_single_decoder_call :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 50, source := src, storage := .owned, wire := .serialized,
        encoding := 1, maxBytes := 32, alignment := 8, zeroLength := true }
    let cap : Capability :=
      { storage := .owned, maxBytes := 64, alignment := 8, zeroLength := true,
        backingBytes := 1024 }
    let h := (admitProfileRoute .receive rt cap).get (by decide +kernel)
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let presentEmpty : Message :=
      { id := id, kind := .publish, source := src, encoding := some 1, payload := some [] }
    let absentMsg : Message :=
      { id := id, kind := .publish, source := src, encoding := none, payload := none }
    let countRun (raw : Decoder) (msg : Message) : ObservedRead × Nat :=
      _root_.Id.run <| (readFrameObservedM (μ := StateM Nat) h msg true
        (fun bs => do modify (· + 1); pure (raw bs)) (fixtureEvidence rt msg)).run 0
    let (rA, cA) := countRun (fun _ => .ok []) presentEmpty
    let (rB, cB) := countRun (fun _ => .error .invalidInput) presentEmpty
    let (rC, cC) := countRun (fun _ => .error .allocationFailed) presentEmpty
    let (rAbs, cAbs) := countRun (fun _ => .ok []) absentMsg
    cA = 1 ∧ rA.event = .accepted ∧ rA.read.code = .ok ∧
    cB = 1 ∧ rB.event = .codecFailed .invalidInput ∧ rB.read.code = .invalidArgument ∧
    cC = 1 ∧ rC.event = .codecFailed .allocationFailed ∧ rC.read.code = .resourceExhausted ∧
    cAbs = 0 ∧ rAbs.event = .payloadAbsent := by
  decide +kernel

/-- Instrumented single-call regression: exercise `readFrameObservedM` on an
admitted serialized receive `ProfileHandle` for (1) a typed present-empty payload
(`count = 1`), (2) an absent payload (`count = 0`, `.payloadAbsent`), and (3) a mismatched
encoding identifier (`count = 0`, `.encodingMismatch`), and verify the protected native
response handle invokes the decoder on `H = 48` and `E = 64` while rejecting `16` and `56` with
`0` calls. -/
theorem r06_readFrameObservedM_r02_instances :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route :=
      { number := 51, source := src, storage := .owned, wire := .serialized,
        encoding := 1, maxBytes := 32, alignment := 8, zeroLength := false }
    let cap : Capability :=
      { storage := .owned, maxBytes := 64, alignment := 8, zeroLength := true,
        backingBytes := 1024 }
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let presEmpty : Message :=
      { id := id, kind := .publish, source := src, encoding := some 1, payload := some [] }
    let absent : Message :=
      { id := id, kind := .publish, source := src, encoding := none, payload := none }
    let badEnc : Message :=
      { id := id, kind := .publish, source := src, encoding := some 9, payload := some [] }
    let raw : Decoder := fun bs => .ok bs
    let counted : Bytes → StateM Nat (Except CodecFailure Bytes) :=
      fun bs => do modify (· + 1); pure (raw bs)
    let serOk : Bool :=
      match admitProfileRoute .receive rt cap with
      | none => false
      | some ph =>
        let run (m : Message) :=
          (readFrameObservedM ph m true counted (fixtureEvidence rt m)).run 0
        let (r1, c1) := run presEmpty
        let (r2, c2) := run absent
        let (r3, c3) := run badEnc
        r1 == readFrameObserved ph presEmpty true raw (fixtureEvidence rt presEmpty) && c1 == 1 &&
          r1.event == .accepted &&
        r2 == readFrameObserved ph absent true raw (fixtureEvidence rt absent) && c2 == 0 &&
          r2.event == .payloadAbsent &&
        r3 == readFrameObserved ph badEnc true raw (fixtureEvidence rt badEnc) && c3 == 0 &&
          r3.event == .encodingMismatch 1 (some 9)
    let respSrc : Uri := ⟨"ecu2", 0x200, 1, 1, 1⟩
    let reply : Uri := ⟨"ecu1", 0x100, 1, 1, 0⟩
    let mkResp (n : Nat) : Message :=
      { id := id, kind := .response, source := respSrc, sink := some reply,
        requestId := some id, encoding := some 0, payload := some (List.replicate n 0) }
    let pa5Ok : Bool :=
      match pa5AdmittedHandle with
      | none => false
      | some ph =>
        let run (m : Message) :=
          (readFrameObservedM ph m true counted (rpcEvidence ph.core.route m)).run 0
        let (rH, cH) := run (mkResp 48)
        let (rE, cE) := run (mkResp 64)
        let (rBad, cBad) := run (mkResp 16)
        let (rMid, cMid) := run (mkResp 56)
        cMid == 0 && rMid.event == .nativeShape &&
        cH == 1 && rH.event == .accepted &&
        cE == 1 && rE.event == .accepted &&
        cBad == 0 && rBad.event == .nativeShape
    serOk = true ∧ pa5Ok = true := by
  decide +kernel

/-- Order-independent reliability conflict detection with default resolution
(`req~ssr-qos-consistent-declarations~2`): omitted + explicit default agree, while
omitted + explicit non-default conflict in either declaration order. -/
theorem checkDeclarationConflicts_reliability_order_independent :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route := { number := 77, source := src, storage := .owned }
    let dOmit : RouteDeclaration := { direction := .receive, route := rt, qos := {} }
    let dDef : RouteDeclaration :=
      { direction := .receive, route := rt, qos := { reliability := some .bestEffort } }
    let dRel : RouteDeclaration :=
      { direction := .receive, route := rt, qos := { reliability := some .reliable } }
    checkDeclarationConflicts [dOmit, dDef] = none ∧
    checkDeclarationConflicts [dOmit, dRel] =
      some ⟨77, .invalidArgument, .reliabilityConflict⟩ ∧
    checkDeclarationConflicts [dRel, dOmit] =
      some ⟨77, .invalidArgument, .reliabilityConflict⟩ := by
  decide +kernel

/-- Overflow conflict detection (`req~ssr-qos-consistent-overflow~2`) catches both policy
kind mismatches (including omitted default vs explicit non-default) and differing
`boundedWait` timeout durations. -/
theorem checkDeclarationConflicts_overflow_conflict :
    let src : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rt : Route := { number := 78, source := src, storage := .owned }
    let dW1 : RouteDeclaration :=
      { direction := .sendOnly, route := rt, qos := { overflow := some (.boundedWait 100) } }
    let dW2 : RouteDeclaration :=
      { direction := .sendOnly, route := rt, qos := { overflow := some (.boundedWait 200) } }
    let dOmit : RouteDeclaration := { direction := .sendOnly, route := rt, qos := {} }
    checkDeclarationConflicts [dW1, dW2] =
      some ⟨78, .invalidArgument, .overflowConflict⟩ ∧
    checkDeclarationConflicts [dOmit, dW1] =
      some ⟨78, .invalidArgument, .overflowConflict⟩ := by
  decide +kernel

/-- One uniform receiver with six independent return endpoints. -/
private def receiver6 : SetupEnvelope :=
  { aggregateH := 2, activeEndpoints := 2, extraEndpoints := 4, endpointsS := 6,
    managerBound := 6, ownerRowsReserved := 2, endpointRecordsReserved := 6,
    requestFlagsReserved := 12, returnContextsReserved := 2, managerContextsReserved := 6,
    queueBounds := some (4, 8, 8), subStorage := 24, retStorage := 48,
    contextStacksBounded := true, controlRecordsBounded := true }

/-- Finite setup-envelope shortfalls (`setup-envelope.adoc`) are each refused by
`checkSetupEnvelope`, with split return/manager context reservations. -/
theorem checkSetupEnvelope_refuses_shortfalls :
    let okEnv := receiver6
    checkSetupEnvelope okEnv = none ∧
    checkSetupEnvelope { okEnv with ownerRowsReserved := 1 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "owner_rows"⟩ ∧
    checkSetupEnvelope { okEnv with endpointRecordsReserved := 5 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "endpoint_records"⟩ ∧
    checkSetupEnvelope { okEnv with requestFlagsReserved := 11 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "request_flags"⟩ ∧
    checkSetupEnvelope { okEnv with returnContextsReserved := 1 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "return_contexts"⟩ ∧
    checkSetupEnvelope { okEnv with managerContextsReserved := 5 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "manager_contexts"⟩ ∧
    checkSetupEnvelope { okEnv with contextStacksBounded := false } =
      some ⟨0, .failedPrecondition, .setupEnvelope "context_stacks"⟩ ∧
    checkSetupEnvelope { okEnv with controlRecordsBounded := false } =
      some ⟨0, .failedPrecondition, .setupEnvelope "control_records"⟩ := by
  decide +kernel

/-- R01 regressions covering: both history orders on route 41, omitted vs equal/unequal
history defaults, absent vs explicit RPC history, singleton explicit and defaulted wait 0,
unsupported vs supported wait 5, and independent unsupported priority and deadline. -/
theorem r01_qos_regressions :
    let topicSrc : Uri := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩
    let rpcSrc : Uri := ⟨"ecu1", 0x100, 1, 1, 0⟩
    let rpcSink : Uri := ⟨"ecu2", 0x200, 1, 1, 1⟩
    let rt : Route := { number := 41, source := topicSrc, storage := .owned }
    let rpcRt : Route := { number := 42, source := rpcSrc, sink := some rpcSink, storage := .owned }
    let capNoWait : Capability :=
      { storage := .owned, policies := [.refuse, .evict], backingBytes := 1024 }
    let capWait : Capability :=
      { capNoWait with policies := [.refuse, .evict, .wait] }
    let bqOk : BindingQosCapability := { maxHistory := 2 }
    let env := receiver6
    let ext : ExternalSetupEvidence :=
      { runtimeModeAdmitted := true, externalResourcesProvisioned := true }
    let dH1 : RouteDeclaration :=
      { direction := .receive, route := rt, qos := { history := some 1 } }
    let dH2 : RouteDeclaration :=
      { direction := .receive, route := rt, qos := { history := some 2 } }
    let dHOmit : RouteDeclaration :=
      { direction := .receive, route := rt, qos := {} }
    let dRpcNone : RouteDeclaration :=
      { direction := .receive, route := rpcRt, qos := { role := .rpcRequest } }
    let dRpcHist : RouteDeclaration :=
      { direction := .receive, route := rpcRt,
        qos := { role := .rpcRequest, history := some 1 } }
    let dWait0 : RouteDeclaration :=
      { direction := .receive, route := rt, qos := { overflow := some (.boundedWait 0) } }
    let dWait5 : RouteDeclaration :=
      { direction := .receive, route := rt, qos := { overflow := some (.boundedWait 5) } }
    let dPrio : RouteDeclaration :=
      { direction := .receive, route := rt, qos := { priorityRequired := some true } }
    let dDl : RouteDeclaration :=
      { direction := .receive, route := rt, qos := { deadlineNs := some 2000 } }
    -- Both history orders refused naming route 41 and historyConflict
    setupTransportProfile [dH1, dH2] capNoWait bqOk env ext =
      some ⟨41, .invalidArgument, .historyConflict⟩ ∧
    setupTransportProfile [dH2, dH1] capNoWait bqOk env ext =
      some ⟨41, .invalidArgument, .historyConflict⟩ ∧
    -- Omitted vs equal default (1) admitted in both orders; unequal default (2) refused
    setupTransportProfile [dHOmit, dH1] capNoWait bqOk env ext = none ∧
    setupTransportProfile [dH1, dHOmit] capNoWait bqOk env ext = none ∧
    setupTransportProfile [dHOmit, dH2] capNoWait bqOk env ext =
      some ⟨41, .invalidArgument, .historyConflict⟩ ∧
    setupTransportProfile [dH2, dHOmit] capNoWait bqOk env ext =
      some ⟨41, .invalidArgument, .historyConflict⟩ ∧
    -- Absent RPC history admitted (resolving to none); explicit RPC history refused
    setupTransportProfile [dRpcNone] capNoWait bqOk env ext = none ∧
    (resolveQos dRpcNone.qos).history = none ∧
    setupTransportProfile [dRpcHist] capNoWait bqOk env ext =
      some ⟨42, .invalidArgument, .rpcHistory⟩ ∧
    -- Singleton explicit and defaulted wait 0 refused
    setupTransportProfile [dWait0] capWait bqOk env ext =
      some ⟨41, .invalidArgument, .zeroWaitTimeout⟩ ∧
    setupTransportProfile [dHOmit] capWait bqOk env ext none { overflow := .boundedWait 0 } =
      some ⟨41, .invalidArgument, .zeroWaitTimeout⟩ ∧
    -- Unsupported wait 5 refused; supported wait 5 admitted
    setupTransportProfile [dWait5] capNoWait bqOk env ext =
      some ⟨41, .invalidArgument, .core .overflow⟩ ∧
    setupTransportProfile [dWait5] capWait bqOk env ext = none ∧
    -- Independent unsupported priority and unsupported deadline refused
    setupTransportProfile [dPrio] capNoWait { bqOk with supportsPriority := false } env ext =
      some ⟨41, .invalidArgument, .priorityUnsupported⟩ ∧
    setupTransportProfile [dDl] capNoWait { bqOk with supportsDeadline := false } env ext =
      some ⟨41, .invalidArgument, .deadlineUnsupported⟩ := by
  decide +kernel

/-- R05 regressions: reject `wideEnv` (`H = 2^32, S = 2H + 1`) and producer-word overflow
(`H = 2^63, S = 1`) independently as named arithmetic overflows; reject forbidden request
flags and spare return contexts at `H = 0`; accept the manager-only zero-`H` envelope. The
representable width control passes arithmetic but fails retired capacity
(`H = 2^63 - 1, S = 1, M = 1`). -/
theorem r05_envelope_arithmetic_and_zero_h :
    let hWide : Nat := 2^32
    let sWide : Nat := 2 * hWide + 1
    let wideEnv : SetupEnvelope :=
      { aggregateH := hWide, endpointsS := sWide, managerBound := sWide,
        ownerRowsReserved := hWide, endpointRecordsReserved := sWide,
        requestFlagsReserved := sWide * hWide, returnContextsReserved := hWide,
        managerContextsReserved := sWide,
        contextStacksBounded := true, controlRecordsBounded := true }
    let hProd : Nat := 2^63
    let prodOverflowEnv : SetupEnvelope :=
      { aggregateH := hProd, endpointsS := 1, managerBound := 1,
        ownerRowsReserved := hProd, endpointRecordsReserved := 1,
        requestFlagsReserved := hProd, returnContextsReserved := hProd,
        managerContextsReserved := 1,
        contextStacksBounded := true, controlRecordsBounded := true }
    let hBound : Nat := 2^63 - 1
    let boundaryOkEnv : SetupEnvelope :=
      { aggregateH := hBound, endpointsS := 1, managerBound := 1,
        ownerRowsReserved := hBound, endpointRecordsReserved := 1,
        requestFlagsReserved := hBound, returnContextsReserved := hBound,
        managerContextsReserved := 1,
        contextStacksBounded := true, controlRecordsBounded := true }
    let zeroOk : SetupEnvelope := zeroHManagerEnvelope 1 1
    let zeroBadFlag : SetupEnvelope := { zeroOk with requestFlagsReserved := 1 }
    let zeroBadRet : SetupEnvelope := { zeroOk with returnContextsReserved := 1 }
    checkSetupEnvelope wideEnv =
      some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "request_flags_product"⟩ ∧
    checkSetupEnvelope prodOverflowEnv =
      some ⟨0, .failedPrecondition, .setupEnvelopeOverflow "producer_word_states"⟩ ∧
    checkSetupEnvelope zeroBadFlag =
      some ⟨0, .failedPrecondition, .setupEnvelope "zero_h_request_flags"⟩ ∧
    checkSetupEnvelope zeroBadRet =
      some ⟨0, .failedPrecondition, .setupEnvelope "zero_h_return_contexts"⟩ ∧
    checkSetupEnvelope zeroOk = none ∧
    checkReservations boundaryOkEnv.toReceiverEnvelope = none ∧
    checkSetupEnvelope boundaryOkEnv =
      some ⟨0, .failedPrecondition, .setupEnvelope "active_retired_endpoints"⟩ := by
  decide +kernel

private def topicR : Route :=
  { number := 11, source := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩, storage := .owned,
    encoding := 1, maxBytes := 32 }

private def topicCap : Capability :=
  { storage := .owned, layouts := [9], alignment := 16, backingBytes := 1024 }

private def sampleMsg : Message :=
  { id := ⟨0x03E87000, 0x8000000000000001⟩, kind := .publish, source := topicR.source,
    encoding := some 1, payload := some [9, 8] }

private def checkFloor (dir : Direction) (inner outer : Option Nat) : Bool :=
  let sending := dir == .sendOnly
  let c := { topicCap with zeroLength := !sending }
  let bm := if sending then some 4 else none
  (admitProfileSpec .topic dir topicR c (.wire .serialized inner) outer bm).any fun ph =>
    let d : Decoded := { attributes := { sampleMsg with payload := none }, present := some true }
    ph.sendFloor == 8 && ph.senderMin == some 8 &&
      ph.payloadSpec == some (.wire .serialized (some 8)) &&
      !(encodeProfile ph 2 (fun _ => .ok [9, 8])).isOk &&
      !(checkDecodedFor .sendOnly ph.core.route d 2 ph.senderMin).isOk &&
      (checkDecodedFor .sendOnly ph.core.route d 8 ph.senderMin).isOk &&
      (sending || (checkDecodedFor .receive ph.core.route d 0 ph.senderMin).isOk) &&
      !ph.acceptsSend sampleMsg &&
      ph.acceptsSend { sampleMsg with payload := some (List.replicate 8 0) } &&
      ph.acceptsSend { sampleMsg with payload := none, encoding := none }

/-- The merged floor governs the encoder, metadata and final materialized submission.
Bidirectional receive keeps its separate zero floor. -/
theorem merged_floor_regression :
    [Direction.sendOnly, .bidirectional].all (fun dir =>
      checkFloor dir (some 8) none && checkFloor dir none (some 8) &&
      checkFloor dir (some 8) (some 8) &&
      (admitProfileSpec .topic dir topicR topicCap (.wire .serialized (some 4))
        (some 8)).isNone) = true ∧
    setupProfileSpec .topic .sendOnly topicR topicCap (.wire .serialized (some 4)) (some 8) =
      some ⟨11, .invalidArgument, .payloadConflict "sender_min_conflict"⟩ := by
  decide +kernel

#guard (admitProfileRoute .bidirectional topicR topicCap).any fun ph =>
  let foreign := { sampleMsg with encoding := some 7 }
  ph.acceptsSend sampleMsg && !ph.acceptsSend foreign && ph.acceptsForward foreign

private def extOK : ExternalSetupEvidence := ⟨true, true⟩

private def responseDecl (n : Nat) : RouteDeclaration :=
  { direction := .bidirectional, qos := { role := .rpcResponse },
    route := { pa5ResponseRoute with wire := .native 9 n 8, maxBytes := 48 + n },
    payloadSpec := some (protectedNativeResponseSpec 8 n) }

private def largeCap : Capability :=
  { pa5Capability with maxBytes := 65536, writable := 65536, backingBytes := 200000 }

private def extentCase (n : Nat) : Bool :=
  let d := responseDecl n
  let single := admitProfileSpec .rpcResponse .bidirectional d.route largeCap
    (protectedNativeResponseSpec 8 n) none (some 48)
  let integrated := admitIntegratedSetup [d] largeCap {} receiver6 extOK (some 48)
  if 48 + n ≤ 8192 then single.isSome && integrated.isOk
  else
    let why : ProfileDiagnosis := ⟨42, .invalidArgument, .protectedExtent (48 + n)⟩
    single.isNone && (setupProfileSpec .rpcResponse .bidirectional d.route largeCap
      (protectedNativeResponseSpec 8 n) none (some 48) == some why) &&
      match integrated with
      | .error diag => diag == why
      | .ok _ => false

/-- The Value ceiling applies even if the peer could send only H. Plain native has no cap. -/
theorem protected_extent_regression :
    extentCase 8144 = true ∧ extentCase 8145 = true ∧ extentCase 8152 = true ∧
    extentCase (2^64 - 8) = true ∧
    let topic :=
      { topicR with wire := Wire.native 9 8168 8, maxBytes := 8200, zeroLength := false }
    setupProfileSpec .topic .receive topic largeCap (protectedNativeTopicSpec .topic 8 8168) =
      some ⟨11, .invalidArgument, .protectedExtent 8200⟩ ∧
    setupProfile .receive { topic with wire := .native 9 8200 8 } largeCap = none := by
  decide +kernel

/-- Route-level custom-profile witness: a 64 KiB profile admits `E = 65536` that Stage-5 refuses,
and a `2^40` profile still refuses `E = wireU32Max + 1`. -/
theorem checkedProtectedExtentFor_custom_profile_witness :
    checkedProtectedExtentFor ⟨"e2e-native-camera-64k", 65536⟩ 7 48 64 65472 = .ok 65536 ∧
    checkedProtectedExtent 7 48 64 65472 =
      .error ⟨7, .invalidArgument, .protectedExtent 65536⟩ ∧
    checkedProtectedExtentFor ⟨"e2e-native-huge", 2^40⟩ 7 48 1 (2^32 - 49) = .ok (2^32 - 1) ∧
    checkedProtectedExtentFor ⟨"e2e-native-huge", 2^40⟩ 7 48 1 (2^32 - 48) =
      .error ⟨7, .invalidArgument, .protectedExtent (2^32)⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

private def subscriber : RouteDeclaration := { direction := .receive, route := topicR }

private def acceptedEnv (env : SetupEnvelope) : Bool :=
  (admitIntegratedSetup [subscriber] topicCap {} env extOK).isOk

/-- Independent changes to A, E, S, H, Q, N, Kc and reserved entries each reach setup. -/
theorem receiver_capacity_regression :
    acceptedEnv receiver6 = true ∧
    acceptedEnv { receiver6 with activeEndpoints := 1 } = false ∧
    acceptedEnv { receiver6 with activeEndpoints := 3, extraEndpoints := 3 } = false ∧
    acceptedEnv { receiver6 with endpointsS := 3 } = false ∧
    acceptedEnv
      { receiver6 with
        aggregateH := 3, ownerRowsReserved := 3,
        requestFlagsReserved := 18, returnContextsReserved := 3 } = false ∧
    acceptedEnv { receiver6 with queueBounds := none } = false ∧
    acceptedEnv { receiver6 with queueBounds := some (0, 8, 8) } = false ∧
    acceptedEnv { receiver6 with queueBounds := some (4, 0, 8) } = false ∧
    acceptedEnv { receiver6 with queueBounds := some (4, 9, 8) } = false ∧
    acceptedEnv { receiver6 with queueBounds := some (4, 8, 7) } = false ∧
    acceptedEnv { receiver6 with subStorage := 23 } = false ∧
    acceptedEnv { receiver6 with retStorage := 47 } = false ∧
    acceptedEnv { receiver6 with queueBounds := some (4, 8, 2^63) } = false ∧
    acceptedEnv (zeroHManagerEnvelope 1 1) = false ∧
    acceptedEnv (zeroHManagerEnvelope 1 1 (some (1, 1, 1))) = true := by
  decide +kernel

#guard let other := { receiver6.toReceiverEnvelope with receiver := 2 }
  let d := { subscriber with receiver := 2 }
  let test := fun e => (admitIntegratedSetup [subscriber, d] topicCap {} e extOK).isOk
  !test receiver6 && test { receiver6 with additional := [other] } &&
    !test { receiver6 with additional := [{ other with queueBounds := some (4, 8, 7) }] } &&
    !test { receiver6 with additional := [receiver6.toReceiverEnvelope] }

private def fanoutRoute : Route :=
  { number := 81, source := ⟨"peer", 1, 1, 1, 32769⟩, storage := .zeroCopy,
    maxBytes := 32, encoding := 11, depth := 1, slots := 2, receivers := [0, 1] }

private def fanoutCap : Capability :=
  { storage := .zeroCopy, policies := [.evict, .refuse, .atomic, .wait], atomicFanout := true }

private def zeroSubscriber : RouteDeclaration :=
  { route := { fanoutRoute with receivers := [0] }, direction := .receive, endpoint := 1 }

private def noQueues := zeroHManagerEnvelope 2 2

private def withQueues := zeroHManagerEnvelope 2 2 (some (1, 2, 2))

private def covered (ds : List RouteDeclaration) (env : SetupEnvelope) : Bool :=
  (admitIntegratedSetup ds fanoutCap {} env extOK).isOk

#guard let d := zeroSubscriber
  let valid := withQueues
  covered [] noQueues && covered [{ d with direction := .sendOnly }] noQueues &&
    !covered [d] noQueues && !covered [{ d with direction := .bidirectional }] noQueues &&
    !covered [d] { noQueues with subStorage := 2, retStorage := 4 } &&
    !covered [d] { noQueues with queueBounds := some (1, 2, 2) } &&
    !covered [d] { valid with queueBounds := some (1, 2, 1) } &&
    !covered [d] { valid with subStorage := 1 } && !covered [d] { valid with retStorage := 3 } &&
    covered [d] valid

/-- A referenced zero-H subscriber with slots still consumes both queue products.
Check primary and additional receivers, reversing the declarations independently. -/
theorem zero_budget_subscriber_regression :
    let d := zeroSubscriber
    let other := { d with endpoint := 2, receiver := 7 }
    let pair := fun e : SetupEnvelope =>
      { withQueues with additional := [{ e.toReceiverEnvelope with receiver := 7 }] }
    noQueues.endpointsS = 2 ∧ noQueues.subStorage = 0 ∧ noQueues.retStorage = 0 ∧
    withQueues.subStorage = 2 ∧ withQueues.retStorage = 4 ∧
    covered [] noQueues = true ∧ covered [d] noQueues = false ∧
    checkCoverage d noQueues =
      some ⟨81, .failedPrecondition, .setupEnvelope "independent_return_queues"⟩ ∧
    covered [d] { noQueues with queueBounds := some (1, 2, 2) } = false ∧
    covered [d] withQueues = true ∧ covered [d] (pair noQueues) = true ∧
    covered [d, other] (pair noQueues) = false ∧ covered [other, d] (pair noQueues) = false ∧
    covered [d, other] (pair withQueues) = true ∧ covered [other, d] (pair withQueues) = true := by
  decide +kernel

private def deepSubscriber : RouteDeclaration :=
  { direction := .receive, endpoint := 1, receiver := 0,
    route :=
      { number := 51, source := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩, storage := .zeroCopy,
        wire := .serialized, encoding := 1, maxBytes := 32, alignment := 8, depth := 4,
        slots := 4, receivers := [0] } }

private def deepCap : Capability :=
  { storage := .zeroCopy, maxBytes := 64, alignment := 16, backingBytes := 4096 }

/-- `H = 2`, `A = 1`, `E = 4`, `S = 5`, `M = 5`, `Q = N = Kc = 4`. -/
private def served : SetupEnvelope :=
  { aggregateH := 2, activeEndpoints := 1, extraEndpoints := 4, endpointsS := 5,
    managerBound := 5, ownerRowsReserved := 2, endpointRecordsReserved := 5,
    requestFlagsReserved := 10, returnContextsReserved := 2, managerContextsReserved := 5,
    queueBounds := some (4, 4, 4), subStorage := 20, retStorage := 20,
    contextStacksBounded := true, controlRecordsBounded := true }

private def allZero : SetupEnvelope :=
  { aggregateH := 0, endpointsS := 0, managerBound := 0, ownerRowsReserved := 0,
    endpointRecordsReserved := 0, requestFlagsReserved := 0, returnContextsReserved := 0,
    managerContextsReserved := 0, contextStacksBounded := true, controlRecordsBounded := true }

private def deepSetup (env : SetupEnvelope) : Option ProfileDiagnosis :=
  setupTransportProfile [deepSubscriber] deepCap {} env extOK

private def deepAdmitted (env : SetupEnvelope) : Bool :=
  (admitIntegratedSetup [deepSubscriber] deepCap {} env extOK).isOk

/-- A live receive route of depth 4. An all-zero envelope, a row without an
active publisher slot, a queue below the depth, and a slotted row with no manager bound are
each refused under their own name. The boundary cases pass: `Q` equal to the depth, and an
admitted composition bound `M = 1`. The manager bound and the queue depth are checked
independently, in that order of the plan (coverage before the envelope). -/
theorem underprovisioned_receive_regression :
    deepSetup served = none ∧ deepAdmitted served = true ∧
    deepSetup allZero = some ⟨51, .failedPrecondition, .setupEnvelope "endpoint_slots"⟩ ∧
    deepAdmitted allZero = false ∧
    deepSetup { served with activeEndpoints := 0, extraEndpoints := 5 } =
      some ⟨51, .failedPrecondition, .setupEnvelope "endpoint_slots"⟩ ∧
    deepSetup { served with queueBounds := none } =
      some ⟨51, .failedPrecondition, .setupEnvelope "independent_return_queues"⟩ ∧
    deepSetup { served with queueBounds := some (3, 4, 4) } =
      some ⟨51, .failedPrecondition, .setupEnvelope "queue_depth"⟩ ∧
    deepSetup
      { served with
        queueBounds := some (1, 1, 1), subStorage := 5, retStorage := 5,
        managerBound := 0, managerContextsReserved := 0 } =
      some ⟨51, .failedPrecondition, .setupEnvelope "queue_depth"⟩ ∧
    deepSetup { served with managerBound := 0, managerContextsReserved := 0 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "manager_bound"⟩ ∧
    deepSetup { served with managerBound := 0 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "manager_bound"⟩ ∧
    deepAdmitted { served with managerBound := 1, managerContextsReserved := 1 } = true ∧
    deepAdmitted { served with queueBounds := some (5, 4, 4), subStorage := 25 } = true ∧
    checkSetupEnvelope allZero = none ∧
    checkSetupEnvelope (zeroHManagerEnvelope 0 0) = none ∧
    checkSetupEnvelope (zeroHManagerEnvelope 2 0) =
      some ⟨0, .failedPrecondition, .setupEnvelope "manager_bound"⟩ := by
  decide +kernel

private def perReceiver : RouteDeclaration :=
  { route := fanoutRoute, direction := .sendOnly, qos.overflow := some .dropNewest, endpoint := 3 }

private def mismatched := { perReceiver with route.policy := Overflow.atomic, endpoint := 4 }

private def routeWide := { mismatched with qos.overflow := some ProfileOverflow.atomicRefusal }

private def waiting := { perReceiver with qos.overflow := some (ProfileOverflow.boundedWait 1024) }

-- Publish through every stored route on the same queue snapshot. Only receiver 0 is full.
private def fanoutResults (ds : List RouteDeclaration) (cap : Capability := fanoutCap) :
    Option (List (Overflow × UCode × List Nat)) := do
  let ih ← (admitIntegratedSetup ds cap {} withQueues extOK).toOption
  ih.plan.mapM fun p => do
    let n ← p.payload.toOption
    let s : Port := { queued := [⟨⟨81, 0, 1⟩, 0⟩] }
    let result := publish n.route s ⟨81, 1, 1⟩ .normal
    return (n.route.policy, result.code, result.exposed)

#guard let noAtomic := { fanoutCap with atomicFanout := false }
  let noExtension := { fanoutCap with policies := [Overflow.refuse, .wait] }
  let conflict := some (ProfileDiagnosis.mk 81 .invalidArgument .overflowConflict)
  checkDeclarationConflicts [perReceiver, mismatched] == conflict &&
    checkDeclarationConflicts [mismatched, perReceiver] == conflict &&
    (fanoutResults [mismatched]).isNone &&
    (fanoutResults [perReceiver, mismatched]).isNone &&
    (fanoutResults [mismatched, perReceiver]).isNone &&
    (fanoutResults [routeWide] noAtomic).isNone && (fanoutResults [waiting] noAtomic).isNone &&
    (fanoutResults [routeWide] noExtension).isNone &&
    fanoutResults [perReceiver] noAtomic == some [(.refuse, .ok, [1])] &&
    fanoutResults [routeWide] == some [(.atomic, .resourceExhausted, [])] &&
    fanoutResults [waiting] == some [(.wait, .resourceExhausted, [])]

set_option maxRecDepth 4096 in
/-- Identical drop-newest labels cannot hide atomic refusal. Confirm both orders,
explicit and default drop-newest, and the two distinct route-wide policies. -/
theorem fanout_policy_regression :
    let omitted := { perReceiver with qos.overflow := none, endpoint := 4 }
    let ok := some [(Overflow.refuse, UCode.ok, [1]), (.refuse, .ok, [1])]
    let conflict := some (ProfileDiagnosis.mk 81 .invalidArgument .overflowConflict)
    checkSingleDeclaration mismatched fanoutCap =
      some ⟨81, .invalidArgument, .core .overflow⟩ ∧
    checkDeclarationConflicts [perReceiver, mismatched] = conflict ∧
    checkDeclarationConflicts [mismatched, perReceiver] = conflict ∧
    fanoutResults [perReceiver, mismatched] = none ∧
    fanoutResults [mismatched, perReceiver] = none ∧
    fanoutResults [perReceiver, routeWide] = none ∧ fanoutResults [routeWide, perReceiver] = none ∧
    fanoutResults [perReceiver, omitted] = ok ∧ fanoutResults [omitted, perReceiver] = ok ∧
    fanoutResults [routeWide] = some [(.atomic, .resourceExhausted, [])] ∧
    fanoutResults [waiting] = some [(.wait, .resourceExhausted, [])] ∧
    fanoutResults [waiting, routeWide] = none ∧ fanoutResults [routeWide, waiting] = none := by
  dsimp only
  repeat' first | apply And.intro | decide +kernel

private def twoReceivers (first second : SetupEnvelope) : SetupEnvelope :=
  { first with additional := [{ second.toReceiverEnvelope with receiver := 1 }] }

private def activeSlots (s : Nat) : SetupEnvelope :=
  { receiver6 with
    activeEndpoints := s - 2, extraEndpoints := 2, endpointsS := s,
    aggregateH := 1, ownerRowsReserved := 1, returnContextsReserved := 1,
    endpointRecordsReserved := s, requestFlagsReserved := s, managerBound := s,
    managerContextsReserved := s, queueBounds := some (1, 1, 1), subStorage := s, retStorage := s }

private def receiverPair : List RouteDeclaration :=
  [subscriber, { subscriber with receiver := 1, endpoint := 1, route.receivers := [1] }]

private def pairAccepted (env : SetupEnvelope) : Bool :=
  (admitIntegratedSetup receiverPair topicCap {} env extOK).isOk

private def pairOverflow (env : SetupEnvelope) : Bool :=
  env.execContextsReserved == u64Limit &&
    match admitIntegratedSetup receiverPair topicCap {} env extOK with
    | .error why => why == ⟨0, .failedPrecondition, .setupEnvelopeOverflow "context_sum"⟩
    | .ok _ => false

-- CE03. The two reservations fit separately, even when their sum does not.
#guard let zero := zeroHManagerEnvelope (2^63) (2^63) (some (1, 1, 1))
  let active := activeSlots (2^63 - 1)
  (checkReceiver active.toReceiverEnvelope).isNone &&
    (checkReceiver zero.toReceiverEnvelope).isNone &&
    pairOverflow (twoReceivers active active) && pairOverflow (twoReceivers zero zero)

set_option maxRecDepth 4096 in
/-- CE03. Both active and manager-only pairs accept the last representable sum and
refuse the first overflow. Neither a spare return nor a spare manager is invisible. -/
theorem aggregate_reservation_regression :
    let pair := twoReceivers receiver6 receiver6
    let active := activeSlots (2^63 - 1)
    let zero := zeroHManagerEnvelope (2^63) (2^63) (some (1, 1, 1))
    let fit := twoReceivers active (activeSlots (2^63 - 2))
    let fitZero := twoReceivers zero (zeroHManagerEnvelope (2^63 - 1) (2^63 - 1) (some (1, 1, 1)))
    pair.execContextsReserved = 16 ∧ pairAccepted pair = true ∧
    fit.execContextsReserved = u64Limit - 1 ∧ pairAccepted fit = true ∧
    fitZero.execContextsReserved = u64Limit - 1 ∧ pairAccepted fitZero = true ∧
    pairOverflow (twoReceivers active active) = true ∧
    pairOverflow (twoReceivers zero zero) = true ∧
    pairOverflow { fit with returnContextsReserved := 2 } = true ∧
    pairOverflow { fit with managerContextsReserved := 2^63 } = true := by
  decide +kernel

private def detectorTopic : RouteDeclaration :=
  { subscriber with
    endpoint := 9, route := { topicR with wire := .native 9 16 8, maxBytes := 48 },
    payloadSpec := some (protectedNativeTopicSpec .topic 8 16) }

private def detectorRequest : RouteDeclaration :=
  { direction := .receive, endpoint := 4, qos := { role := .rpcRequest },
    route := { pa5ResponseRoute with
      source := ⟨"ecu1", 0x100, 1, 1, 0⟩,
      sink := some pa5ResponseRoute.source, storage := .zeroCopy },
    payloadSpec := some (protectedNativeTopicSpec .rpcRequest 8 16) }

-- Evaluate the sorted key lists for both peer orders.
#guard let a := detectorTopic
  let b := { a with endpoint := 2, qos.eventOnly := true }
  let good := { a with endpoint := 5, qos.deadlineNs := some 1024 }
  let diag := some (ProfileDiagnosis.mk 11 .invalidArgument (.detectorDeadline [2] [2, 9]))
  setupTransportProfile [a, good, b] topicCap {} receiver6 extOK == diag &&
    setupTransportProfile [b, good, a] topicCap {} receiver6 extOK == diag

/-- Protected native selection cannot be switched off by an omitted serialized flag. -/
theorem detector_deadline_regression :
    let a := detectorTopic
    let b := { a with endpoint := 2, qos.eventOnly := true }
    let good := { a with endpoint := 5, qos.deadlineNs := some 1024 }
    let reqCap := { topicCap with storage := Storage.zeroCopy }
    checkRouteQos a {} = some ⟨11, .invalidArgument, .detectorDeadline [] [9]⟩ ∧
    setupTransportProfile [b] topicCap {} receiver6 extOK =
      some ⟨11, .invalidArgument, .detectorDeadline [2] [2]⟩ ∧
    setupTransportProfile [good] topicCap {} receiver6 extOK = none ∧
    setupTransportProfile [detectorRequest] reqCap {} receiver6 extOK =
      some ⟨42, .invalidArgument, .detectorDeadline [] [4]⟩ ∧
    setupTransportProfile [{ detectorRequest with qos.deadlineNs := some 1024 }] reqCap {}
      receiver6 extOK = none ∧
    setupTransportProfile [{ a with direction := .sendOnly }] topicCap {} receiver6 extOK = none ∧
    setupTransportProfile [responseDecl 16] topicCap {} receiver6 extOK = none ∧
    setupTransportProfile [{ subscriber with
      serializedE2E := true, qos.role := .notification,
      route.sink := pa5ResponseRoute.sink }] topicCap {} receiver6 extOK =
      some ⟨11, .invalidArgument, .detectorDeadline [] [0]⟩ := by
  decide +kernel

private def sendConflict : RouteDeclaration :=
  { subscriber with
    direction := .sendOnly, route.number := 81, endpoint := 37,
    qos.deadlineNs := some 4096, qos.eventOnly := true }

private def timedSetup (ds : List RouteDeclaration) : Option ProfileDiagnosis :=
  setupTransportProfile ds topicCap {} receiver6 extOK

-- CE04. Distinct endpoint choices and omission are valid on a send-only route.
#guard let d := { sendConflict with qos.eventOnly := false }
  let e := { sendConflict with endpoint := 38, qos.deadlineNs := none }
  (timedSetup [d, e]).isNone && (timedSetup [e, d]).isNone &&
    (timedSetup [{ d with qos.deadlineNs := none, serializedE2E := true }]).isNone &&
    (timedSetup [{ e with serializedE2E := true }]).isNone &&
    (timedSetup [sendConflict]).isSome

#guard let d := sendConflict
  let other := { d with endpoint := 2, direction := Direction.receive }
  let both := some (ProfileDiagnosis.mk 81 .invalidArgument (.deadlineAndEventOnly [2, 37]))
  timedSetup [d, other] == both && timedSetup [other, d] == both

/-- CE04. A single contradictory declaration fails even on a non-detector sender.
A simultaneous detector refusal retains all receive-specific endpoint keys. -/
theorem send_only_conflict_regression :
    let d := sendConflict
    let e := { d with serializedE2E := true }
    let other := { d with endpoint := 2, direction := Direction.receive }
    let detector := { other with serializedE2E := true, qos.deadlineNs := none }
    let bad := some (ProfileDiagnosis.mk 81 .invalidArgument (.deadlineAndEventOnly [37]))
    let mixed := some (ProfileDiagnosis.mk 81 .invalidArgument (.deadlineAndDetector [37] [2] [2]))
    checkRouteQos d {} = bad ∧ checkRouteQos e {} = bad ∧
    timedSetup [d] = bad ∧ timedSetup [e] = bad ∧
    (admitIntegratedSetup [d] topicCap {} receiver6 extOK).isOk = false ∧
    timedSetup [detector, e] = mixed ∧ timedSetup [e, detector] = mixed ∧
    timedSetup [{ d with qos.eventOnly := false }] = none ∧
    timedSetup [{ d with qos.deadlineNs := none }] = none := by
  decide +kernel

private def eviction : RouteDeclaration :=
  { subscriber with direction := .bidirectional, qos.overflow := some .dropOldest }

/-- A full queue on the retained operational route must evict. Advertising atomic and
evict simultaneously cannot turn an atomic declaration into drop-oldest. -/
theorem operational_overflow_regression :
    let c := { topicCap with policies := [Overflow.refuse, .evict, .atomic], atomicFanout := true }
    let atomic := { eviction with route.policy := Overflow.atomic }
    let evicts : Bool := match admitIntegratedSetup [eviction] c {} receiver6 extOK with
      | .error _ => false
      | .ok ih => ih.plan.any fun p => p.payload.toOption.any fun n =>
        let old : Key := ⟨11, 0, 1⟩
        let fresh : Key := ⟨11, 1, 1⟩
        let port : Port := { queued := [⟨old, 0⟩] }
        let out := publish n.route port fresh .normal
        droppedOnEnqueue n.route port [0] == [⟨old, 0⟩] && out.code == .ok &&
          out.port.queued == [⟨fresh, 0⟩]
    evicts = true ∧
    setupTransportProfile [atomic] c {} receiver6 extOK =
      some ⟨11, .invalidArgument, .core .overflow⟩ ∧
    setupTransportProfile [{ eviction with qos.reliability := some .reliable }] c {}
      receiver6 extOK = some ⟨11, .invalidArgument, .reliabilityUnsupported⟩ ∧
    setupTransportProfile [eviction] c { maxHistory := 0 } receiver6 extOK =
      some ⟨11, .invalidArgument, .historyUnsupported 1⟩ := by
  decide +kernel

/-- Same-number conflicts are symmetric. Endpoint depth, priority and deadlines stay local. -/
theorem form_agreement_regression :
    let a := subscriber
    let b := { a with route.wire := Wire.native 9 16 8 }
    let other := { a with
      endpoint := 1, route.depth := 2, qos.deadlineNs := some 1024,
      qos.priorityRequired := some true }
    let test := fun (ds : List RouteDeclaration) =>
      setupTransportProfile ds topicCap {} receiver6 extOK
    let bad := some (ProfileDiagnosis.mk 11 .invalidArgument (.payloadConflict "route_form"))
    test [a] = none ∧ test [b] = none ∧ test [a, b] = bad ∧ test [b, a] = bad ∧
    test [a, { a with route.metadataLayout := 3 }] = bad ∧
    test [a, { a with route.maxBytes := 31 }] = bad ∧
    test [a, other] = none ∧ test [other, a] = none ∧
    setupTransportProfile [a, other] topicCap { arrivalLatencyNs := 1024 } receiver6 extOK =
      none ∧
    setupTransportProfile [a, other] topicCap { arrivalLatencyNs := 1025 } receiver6 extOK =
      some ⟨11, .invalidArgument, .deadlineBelowLatency 1024 1025⟩ := by
  decide +kernel

private abbrev Visits := Nat × Nat × Nat

private def countNext (x : Bool × Visits) (k : Unit → Bool × Visits) : Bool × Visits :=
  if x.1 then
    let y := k ()
    (y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
  else x

private def countDescriptors (r : Route) (d : Decoded) : Bool × Visits :=
  foldDescriptors r d (fun b => (b, 1, 0, 0)) (fun b => (b, 0, 1, 0))
    (fun b => (b, 0, 0, 1)) countNext

private def metadataVisits (r : Route) (d : Decoded) (n : Nat) : Visits :=
  if !formatMatches r d then (0, 0, 0)
  else if !fieldsFor .receive d then (0, 0, 0)
  else if d.attributes.encoding.isNone && n != 0 then (0, 0, 0)
  else (countDescriptors r d).2

private def replyMsg (len : Nat) : Message :=
  { id := sampleMsg.id, kind := .response, source := pa5ResponseRoute.source,
    sink := pa5ResponseRoute.sink, requestId := some sampleMsg.id, encoding := some 0,
    payload := some (List.replicate len 0) }

/-- Non-vacuous RPC response witnesses at both admitted extents, including the actual
method source, reply sink, request ID and a valid current-tenure tie. -/
theorem rpc_response_nonvacuity :
    ∃ ph, pa5AdmittedHandle = some ph ∧ ph.role = some .rpcResponse ∧
      ph.core.route.effectiveExtents = .dual 48 64 ∧
      ∀ n, n = 48 ∨ n = 64 →
        (replyMsg n).valid = true ∧ ph.core.route.accepts (replyMsg n) = true ∧
        observedExtent ph (replyMsg n) = (.accepted, 1) := by
  let ph := pa5AdmittedHandle.get (by decide +kernel)
  refine ⟨ph, ?_, ?_, ?_, ?_⟩
  · exact (Option.some_get _).symm
  · rfl
  · rfl
  · intro n casesN
    rcases casesN with rfl | rfl <;> unfold ph <;> decide +kernel

private def countedExit (ph : ProfileHandle) (m : Message) (ev : ReadEvidence) :
    ReadEvent × Nat :=
  let (obs, n) := (readFrameObservedM (μ := StateM Nat) ph m true
    (fun bs => do modify (· + 1); pure (.ok bs)) ev).run 0
  (obs.event, n)

/-- At a legal PA5 extent a foreign numeric encoding passes physical metadata and
reaches solely the unprotected exit. Earlier checks prevent all later work. -/
theorem protected_exit_order :
    let ph := pa5AdmittedHandle.get (by decide +kernel)
    let r := ph.core.route
    let bad := { replyMsg 48 with encoding := some 7, ttl := some 1 }
    let e := { rpcEvidence r bad with wallNow := some (bad.id.unix + 1) }
    let missing := { bad with payload := none, encoding := none, ttl := none }
    let before := { e with admittedSender := none, wallNow := none }
    let malformed := { before with
      decoded := e.decoded.map fun (d : Decoded) => { d with format := 7 } }
    e.decoded.any (fun d => (checkDecodedFor .receive r d 48).isOk) = true ∧
    countedExit ph bad { malformed with tie := none } = (.metadata .decode, 0) ∧
    countedExit ph bad { before with tie := none } = (.untied, 0) ∧
    countedExit ph bad { before with
      tie := e.tie.map fun (t : ResponseTie) => { t with incoming := 1 } } =
      (.untied, 0) ∧
    countedExit ph bad before = (.clockInvalid, 0) ∧
    countedExit ph bad { e with wallNow := none } = (.clockInvalid, 0) ∧
    countedExit ph bad { e with wallNow := some (bad.id.unix + 2) } = (.expired, 0) ∧
    countedExit ph bad e = (.unprotected, 0) ∧
    countedExit ph missing (rpcEvidence r missing) = (.unprotected, 0) ∧
    (readFrameProfile ph bad true Except.ok e).event = .unprotected ∧
    countedExit ph (replyMsg 48) { rpcEvidence r (replyMsg 48) with
      nativePreflight := fun _ _ => .shape } = (.nativeShape, 0) := by
  decide +kernel

private def timelyEvidence (r : Route) (m : Message) : ReadEvidence :=
  { rpcEvidence r m with
    tie := (rpcEvidence r m).tie.map fun t =>
      { t with current := 3, incoming := 3, expectedPeer := some (4, 9), actualPeer := some (4, 9) }
    admittedSender := none
    wallNow := some (m.id.unix + 1) }

private def protectedReply (len enc : Nat) : Message :=
  { replyMsg len with
    id := ⟨0x03E87000, 0x8000000000000002⟩, priority := .cs4, ttl := some 1000,
    encoding := some enc }

private def absentReply : Message :=
  { protectedReply 0 0 with payload := none, encoding := none }

-- CE14a. A response's reply destination never triggers membership. A request or
-- notification with the very same empty authority needs the raw source witness.
#guard let m := { protectedReply 48 7 with sink := some { sampleMsg.source with authority := "" } }
  !rawMembershipRequired m && !rawMembershipRequired { m with kind := .publish } &&
    rawMembershipRequired { m with kind := .request } &&
    rawMembershipRequired { m with kind := .notification } &&
    rawMembershipRequired { m with source.authority := "" }

#guard match pa5AdmittedHandle with
  | none => false
  | some ph =>
    let m := protectedReply 48 7
    let e := timelyEvidence ph.core.route m
    countedExit ph m e == (.unprotected, 0) &&
      countedExit ph m { e with wallNow := some 2001 } == (.expired, 0)

-- Only the uncompleted source can trigger membership for a tied response.
private def localReplyExit (localSource : Bool) (sender : Option Uri) : ReadEvent × Nat :=
  let src := pa5ResponseRoute.source
  let dest := pa5ResponseRoute.sink.get (by decide +kernel)
  let r := { pa5ResponseRoute with
    source := if localSource then { src with authority := "" } else src
    sink := some { dest with authority := "" } }
  let m := { protectedReply 48 7 with source := r.source, sink := r.sink }
  let spec := protectedNativeResponseSpec 8 16
  match admitProfileSpec .rpcResponse .receive r pa5Capability spec with
  | none => (.routeRejected, 0)
  | some ph =>
    let e := timelyEvidence ph.core.route m
    let tie := e.tie.map fun t =>
      { t with request :=
          { t.request with source := { dest with authority := "" }, sink := some r.source } }
    countedExit ph m { e with tie := tie, admittedSender := sender, wallNow := some 2001 }

/-- An empty reply destination does not require membership. A raw local sender must
match as received before the check can fall through to the expired TTL. -/
theorem response_raw_membership_regression :
    localReplyExit false none = (.expired, 0) ∧
    localReplyExit true none = (.undeclaredSender, 0) ∧
    localReplyExit true (some pa5ResponseRoute.source) = (.undeclaredSender, 0) ∧
    localReplyExit true (some { pa5ResponseRoute.source with authority := "" }) =
      (.expired, 0) := by
  decide +kernel

/-- CE14a. The current-tenure tie, time and identifier govern an explicit sender even
when the caller supplies no membership witness. Expiry precedes the unprotected exit. -/
theorem explicit_sender_regression :
    let ph := pa5AdmittedHandle.get (by decide +kernel)
    let r := ph.core.route
    let bad := protectedReply 48 7
    let good := protectedReply 48 0
    let e := timelyEvidence r bad
    countedExit ph bad e = (.unprotected, 0) ∧
    countedExit ph bad { e with admittedSender := some bad.source } = (.unprotected, 0) ∧
    countedExit ph bad { e with admittedSender := some sampleMsg.source } = (.unprotected, 0) ∧
    countedExit ph bad { e with wallNow := some 2001 } = (.expired, 0) ∧
    countedExit ph bad { e with wallNow := none } = (.clockInvalid, 0) ∧
    countedExit ph good (timelyEvidence r good) = (.accepted, 1) ∧
    (readFrameProfile ph bad true Except.ok e).event = .unprotected := by
  decide +kernel

/-- Raw empty source and fixed-sink triggers both check the exact source before TTL. -/
theorem raw_sender_regression :
    let run := fun (role : RouteRole) (m : Message) =>
      let r := { topicR with source := m.source, sink := m.sink }
      (admitProfileSpec role .receive r topicCap (.wire .serialized) none none true).any fun ph =>
        let e := fixtureEvidence r m
        countedExit ph m e == (.undeclaredSender, 0) &&
          countedExit ph m { e with admittedSender := some pa5ResponseRoute.source } ==
            (.undeclaredSender, 0) &&
          countedExit ph m { e with admittedSender := some m.source, wallNow := some m.id.unix } ==
            (.accepted, 1)
    let dest : Uri := ⟨"", 0x200, 1, 1, 0⟩
    run .topic { sampleMsg with source.authority := "" } = true ∧
    run .notification { sampleMsg with kind := .notification, sink := some dest } = true ∧
    run .rpcRequest { sampleMsg with
      kind := .request, source.resource := 0, sink := some { dest with resource := 1 },
      priority := .cs4, ttl := some 1000 } = true := by
  decide +kernel

/-- Shared receive of a request: send validation refuses TTL `0`, receive metadata keeps it,
and the request then stops once under `zeroTtl` with zero decoder calls on both the plain and
the protected route, for present and elided zero TTL, including a present-empty payload. An
earlier filter or membership failure keeps its own cause. Positive TTL decodes once
(`req~ssr-qos-rpc-ttl-zero-server~2`, `req~ssr-qos-rpc-ttl-zero-cause-named~1`,
`req~ssr-peer-rpc-prerequisites-first~1`). -/
theorem zero_ttl_request_receive_order :
    let dest : Uri := ⟨"srv", 0x200, 1, 1, 1⟩
    let base : Message := { sampleMsg with
      kind := .request, source.resource := 0, sink := some dest, priority := .cs4 }
    let run := fun (e2e : Bool) (routeSrc : Uri) (m : Message) (admitted : Bool) =>
      let r := { topicR with source := routeSrc, sink := m.sink }
      match admitProfileSpec .rpcRequest .receive r topicCap (.wire .serialized) none none e2e
      with
      | none => (.routeRejected, 99)
      | some ph =>
        countedExit ph m { fixtureEvidence r m with
          admittedSender := if admitted then some m.source else none
          wallNow := some m.id.unix }
    let loc := { base.source with authority := "" }
    ∀ e2e ∈ [false, true],
      (base.valid = false ∧ { base with ttl := some 0 }.valid = false) ∧
      run e2e base.source { base with ttl := some 0 } true = (.zeroTtl, 0) ∧
      run e2e base.source base true = (.zeroTtl, 0) ∧
      run e2e base.source { base with ttl := some 0, payload := some [] } true = (.zeroTtl, 0) ∧
      run e2e base.source { base with ttl := some 1000 } true = (.accepted, 1) ∧
      run e2e loc { base with ttl := some 0 } true = (.metadata .filter, 0) ∧
      run e2e loc { base with ttl := some 0, source := loc } false =
        (if e2e then .undeclaredSender else .zeroTtl, 0) ∧
      run e2e loc { base with ttl := some 0, source := loc } true = (.zeroTtl, 0) := by
  decide +kernel

/-- Checked admission of the protected Zero-Copy response fixture. Evaluated checks read
this `Option`, so a Spec change that refuses the fixture fails them cleanly instead of
evaluating `Option.get` on `none`. -/
private def zcResponse? : Option ProfileHandle :=
  admitProfileSpec .rpcResponse .receive { pa5ResponseRoute with storage := .zeroCopy }
    { topicCap with storage := .zeroCopy } (protectedNativeResponseSpec 8 16)

private def zcResponse : ProfileHandle :=
  zcResponse?.get (by decide +kernel)

private def transferExit (m : Message) (ev : ReadEvidence) (d : Option Decoded)
    (n : Nat) (ph : ProfileHandle := zcResponse) : ReadEvent × Nat :=
  let header : Bytes := [1, 2, 3, 4, 5, 6, 7, 8]
  let (obs, calls) := (readTransferObservedM (μ := StateM Nat) ph ⟨header, n⟩
    (fun bs => if bs == header then d else none) (fun _ => m.bytes)
    (fun bs => do modify (· + 1); pure (.ok bs)) { ev with decoded := none }).run 0
  (obs.event, calls)

private def checkedReplyWith (ph : ProfileHandle) (m : Message) : ReadEvent × Nat :=
  let ev := timelyEvidence ph.core.route m
  transferExit m ev ev.decoded m.bytes.length ph

private def checkedReply (m : Message) : ReadEvent × Nat :=
  checkedReplyWith zcResponse m

-- CE14b. A valid physical length can be outside the wire's admitted shape set.
#guard zcResponse?.any fun ph =>
  [absentReply, protectedReply 56 7, protectedReply 56 0, protectedReply 48 7,
    protectedReply 48 0, protectedReply 64 0].map (checkedReplyWith ph) ==
    [(.unprotected, 0), (.unprotected, 0), (.nativeShape, 0), (.unprotected, 0),
     (.accepted, 1), (.accepted, 1)]

/-- CE14b. Actual shared metadata admission drives the typed receive. The payload
decoder sees only eligible H and E frames. A write retains the storage predicate. -/
theorem protected_transfer_regression :
    let r := zcResponse.core.route
    let m := protectedReply 56 7
    let e := timelyEvidence r m
    let d := e.decoded.get (by decide +kernel)
    checkDecodedFor .receive r d 56 = .ok d ∧
    checkDecodedFor .sendOnly r d 56 = .error .route ∧
    checkedReply absentReply = (.unprotected, 0) ∧
    checkedReply m = (.unprotected, 0) ∧
    checkedReply (protectedReply 0 0) = (.nativeShape, 0) ∧
    checkedReply (protectedReply 16 0) = (.nativeShape, 0) ∧
    checkedReply (protectedReply 56 0) = (.nativeShape, 0) ∧
    checkedReply (protectedReply 48 0) = (.accepted, 1) ∧
    checkedReply (protectedReply 64 0) = (.accepted, 1) ∧
    transferExit m { e with tie := none } (some d) 56 = (.untied, 0) ∧
    transferExit m { e with wallNow := some 2001 } (some d) 56 = (.expired, 0) := by
  exact ⟨rfl, rfl, by decide +kernel⟩

/-- Check order, a mismatched slice and the enclosing bound remain enforced on ingress. -/
theorem transfer_failures_regression :
    let m := protectedReply 56 7
    let e := timelyEvidence zcResponse.core.route m
    let d := e.decoded.get (by decide +kernel)
    let run := fun d => transferExit m { e with tie := none } (some d) 56
    run { d with format := 1, present := none } = (.metadata .decode, 0) ∧
    run { d with present := none, family := some 1 } = (.metadata .required, 0) ∧
    run { d with present := some false, attributes.encoding := none } =
      (.metadata .presence, 0) ∧
    run { d with family := some 1, attributes.source.authority := "other" } =
      (.metadata .route, 0) ∧
    run { d with attributes.source.authority := "other" } = (.metadata .filter, 0) ∧
    transferExit m e (some d) 48 = (.routeRejected, 0) ∧
    checkedReply (protectedReply 65 7) = (.routeRejected, 0) := by
  decide +kernel

section NativeRegression
open UPProtocol.Wires.E2E UPProtocol.Wires.Native UPProtocol.Profile.Wires.Native

private def rpcServer : RawSource := ⟨"ecu2", 0x200, 1, 1, 1⟩

private def nativeMode : ProfileMode :=
  let key : RouteKey := ⟨.response, 1, none, .explicitNone⟩
  let client : UPProtocol.Wires.Rpc.Client :=
    { tenure := ⟨1, 1, 3⟩, plan := ⟨key, [⟨"srv", rpcServer, key, .unconfigured⟩], .unconfigured⟩,
      clientID := 1, sent := ⟨1, 1⟩, deadline := 2000 }
  .reply client { observed := client.tenure, sent := true, peerMatches := true }

private def identity2 : Identity := ⟨"two", 16, 8, .scalar .u64 2 16, "abi1", true⟩

private def rpcAgreement : Agreement :=
  { route := "42", expected := identity2, built := identity2, encoding := 0xf010,
    release := some ⟨identity2, 0xf010, [⟨0, 16⟩], "e2e-native-v1"⟩,
    peerGeneration := 9, deployment := ⟨some 0xf010, []⟩,
    path := .direct ⟨some 2, 2, false, 2⟩, copyService := none }

private def rpcContext : ProfileContext :=
  { record := ⟨profileName, 0xf010, some 0xf010⟩, domain := .rustOnly,
    ports := ⟨2, some 2, 2, some .oneWay, false⟩, addressLimit := 2^64,
    peerWriter := some ⟨identity2, 9, none⟩ }

-- Establish the sorted release coverage explicitly so the kernel can reduce the
-- actual precheck, including its setup branch, in the regression below.
private theorem wire_setup : setupNativeProfile rpcContext rpcAgreement 48 = none := by
  have coverage : readable [⟨[], .u64, ⟨0, 16⟩⟩] = List.range' 0 16 := by
    change (List.range' 0 16).mergeSort = _
    exact List.mergeSort_of_pairwise (by decide +kernel)
  have spans : complete rpcAgreement ⟨identity2, 0xf010, [⟨0, 16⟩], "e2e-native-v1"⟩
      [⟨[], .u64, ⟨0, 16⟩⟩] = true := by
    unfold complete completeFor
    rw [coverage]
    decide +kernel
  have ok : UPProtocol.Wires.Native.setup rpcAgreement 48 = none := by
    change (if complete rpcAgreement ⟨identity2, 0xf010, [⟨0, 16⟩], "e2e-native-v1"⟩
      [⟨[], .u64, ⟨0, 16⟩⟩] then none
      else some (SetupIssue.mk "42" "two" .spans)) = none
    rw [ite_eq_left spans]
  unfold setupNativeProfile
  rw [ok]
  decide +kernel

/-- Checked admission of the protected native response fixture, read as an `Option` by every
evaluated check (see `zcResponse?`). -/
private def nativeHandle? : Option ProfileHandle :=
  admitProfileSpec .rpcResponse .receive
    { pa5ResponseRoute with storage := .zeroCopy, encoding := rpcAgreement.encoding }
    { pa5Capability with storage := .zeroCopy } (protectedNativeResponseSpec 8 16)

private def nativeHandle : ProfileHandle :=
  nativeHandle?.get (by decide +kernel)

private def descriptorExit (n layoutId : Nat) (formatId : Nat := 0) :
    Visits × ReadEvent × Nat :=
  let r := nativeHandle.core.route
  let m := protectedReply n r.encoding
  let ev := { timelyEvidence r m with nativePreflight := fun _ _ => .agreement }
  let d : Decoded := {
    attributes := { m with payload := none }, present := some true,
    wire := some r.wire, format := formatId, layout := some layoutId }
  (metadataVisits r d n, transferExit m ev (some d) n nativeHandle)

/-- Protected Zero-Copy response 42. A bad layout fails at step four.
An intermediate length reaches the native shape gate. Neither reruns a comparison.
Correct extent reaches agreement and a wrong format skips all three descriptors. -/
theorem single_pass_transfer_regression :
    nativeHandle.core.route.number = 42 ∧ nativeHandle.core.route.encoding = 0xf010 ∧
    nativeHandle.core.route.effectiveExtents = .dual 48 64 ∧
    descriptorExit 64 1 = ((1, 1, 1), .metadata .route, 0) ∧
    descriptorExit 56 0 = ((1, 1, 1), .nativeShape, 0) ∧
    descriptorExit 64 0 = ((1, 1, 1), .nativeAgreement, 0) ∧
    descriptorExit 64 0 1 = ((0, 0, 0), .metadata .decode, 0) := by
  decide +kernel

private def nativeFrame (m : Message) (w : Option Writer) (base : Nat) : Frame :=
  { packet := { bytes := m.bytes.map (fun b => BitVec.ofNat 8 b.toNat), sender := rpcServer,
                status := m.status, encoding := m.encoding.getD 0, present := m.payload.isSome },
    base := base, capacity := 64, writer := w, generation := 9, initialized := m.bytes.length,
    exclusive := true, records := .owned }

private def goodWriter : Option Writer := some ⟨identity2, 9, none⟩

private def badABI : Option Writer := some ⟨{ identity2 with abi := "abi2" }, 9, none⟩

private def nativeExitsWith (ph : ProfileHandle) (n : Nat) (w : Option Writer)
    (base : Nat := 256) : (ReadEvent × Nat) × (ReadEvent × Nat) :=
  let m := protectedReply n rpcAgreement.encoding
  let r := ph.core.route
  let ev := { timelyEvidence r m with
    nativePreflight := fun rt msg =>
      if rt == r && msg == m then
        .ofPrecheck (precheck rpcContext nativeMode rpcAgreement (nativeFrame msg w base))
      else .unavailable }
  (countedExit ph m ev, transferExit m ev ev.decoded n ph)

private def nativeExits (n : Nat) (w : Option Writer) (base : Nat := 256) :
    (ReadEvent × Nat) × (ReadEvent × Nat) :=
  nativeExitsWith nativeHandle n w base

-- The actual wire precheck supplies a single counter debit on a Value disagreement.
#guard (setupNativeProfile rpcContext rpcAgreement 48).isNone &&
  [badABI, none].all fun w =>
    let m := protectedReply 64 rpcAgreement.encoding
    match precheck rpcContext nativeMode rpcAgreement (nativeFrame m w 256) with
    | .error report => report.charge.any fun c =>
      c.counter == .nativeAgreement && c.count == 1 && c.cause == .writer
    | .ok _ => false

#guard nativeHandle?.any fun ph =>
  let changed := some (Writer.mk { identity2 with typeID := "other" } 9 none)
  let stale := some (Writer.mk identity2 8 none)
  let denied := ((ReadEvent.nativeAgreement, 0), (ReadEvent.nativeAgreement, 0))
  nativeExitsWith ph 64 changed == denied && nativeExitsWith ph 64 stale == denied &&
    nativeExitsWith ph 48 badABI == ((.accepted, 1), (.accepted, 1))

#guard nativeHandle?.any fun ph =>
  nativeExitsWith ph 64 badABI == ((.nativeAgreement, 0), (.nativeAgreement, 0)) &&
  nativeExitsWith ph 64 none == ((.nativeAgreement, 0), (.nativeAgreement, 0)) &&
  nativeExitsWith ph 56 badABI == ((.nativeShape, 0), (.nativeShape, 0)) &&
  nativeExitsWith ph 64 badABI 0 == ((.nativeShape, 0), (.nativeShape, 0)) &&
  nativeExitsWith ph 64 goodWriter == ((.accepted, 1), (.accepted, 1)) &&
  nativeExitsWith ph 48 none == ((.accepted, 1), (.accepted, 1))

set_option maxRecDepth 4096 in
/-- A real native RPC precheck drives both typed entry points. Access and extent
precede agreement. Header-only admission requires no writer evidence. -/
theorem native_agreement_regression :
    nativeExits 64 badABI = ((.nativeAgreement, 0), (.nativeAgreement, 0)) ∧
    nativeExits 64 none = ((.nativeAgreement, 0), (.nativeAgreement, 0)) ∧
    nativeExits 56 badABI = ((.nativeShape, 0), (.nativeShape, 0)) ∧
    nativeExits 64 badABI 0 = ((.nativeShape, 0), (.nativeShape, 0)) ∧
    nativeExits 64 goodWriter = ((.accepted, 1), (.accepted, 1)) ∧
    nativeExits 48 none = ((.accepted, 1), (.accepted, 1)) := by
  have setup : setupNativeProfile rpcContext rpcAgreement (header nativeMode.core) = none :=
    wire_setup
  simp only [nativeExits, nativeExitsWith, precheck, setup]
  decide +kernel

end NativeRegression

/-- Non-Ok tied responses skip comparison, missing-payload handling and decoding.
The failure event retains unknown signed statuses for terminal arbitration. -/
theorem plain_failed_response_regression :
    let r := { pa5ResponseRoute with wire := Wire.serialized }
    let failed := { replyMsg 0 with status := some 3 }
    let ok := { failed with status := none }
    let foreign := { failed with encoding := some 7 }
    let missing := { failed with payload := none, encoding := none }
    let unknown := { failed with status := some (-8) }
    let timely := { failed with ttl := some 10 }
    let admitted := admitProfileSpec .rpcResponse .receive r topicCap (.wire .serialized)
    admitted.any (fun ph =>
      let test := fun m => countedExit ph m (rpcEvidence ph.core.route m)
      test failed == (.failedResponse 3, 0) && test foreign == (.failedResponse 3, 0) &&
      test missing == (.failedResponse 3, 0) && test unknown == (.failedResponse (-8), 0) &&
      test ok == (.accepted, 1) && test { ok with encoding := some 7 } ==
        (.encodingMismatch 0 (some 7), 0) &&
      countedExit ph timely { rpcEvidence r timely with wallNow := some (timely.id.unix + 10) } ==
        (.failedResponse 3, 0) &&
      countedExit ph timely { rpcEvidence r timely with wallNow := some (timely.id.unix + 11) } ==
        (.expired, 0) &&
      countedExit ph failed { rpcEvidence r failed with tie := none } == (.untied, 0)) = true := by
  decide +kernel

-- Check 4 alone does not supply the encoding required in check 2.
#guard let unencoded : Decoded :=
    { attributes := { sampleMsg with payload := none, encoding := none }, present := some true }
  compatible topicR unencoded 0 &&
    match checkDecodedFor .receive topicR unencoded 0 with
    | .error .required => true
    | _ => false

-- Owned samples can be absent, empty or short. A fixed promise at index 7 is impossible.
#guard let d : Decoded := { attributes := { sampleMsg with payload := none }, present := some true }
  let fixed := { topicR with paths := [⟨.send, [], none⟩, ⟨.inspect, [], some [7]⟩] }
  let native := { fixed with wire := Wire.native 9 16 8 }
  [0, 2, 32].all (fun n => compatible topicR d n) &&
    setupProfile .receive fixed topicCap ==
      some ⟨11, .failedPrecondition, .core (.requiredExtent .inspect)⟩ &&
    (setupProfile .receive native topicCap).isNone &&
    setupProfile .receive { native with alignment := 16 } topicCap ==
      some ⟨11, .invalidArgument, .core .alignment⟩

#guard let push := { topicR with delivery := Delivery.borrowed }
  let unavailable := { topicCap with methods := [Delivery.borrowed] }
  (admitProfileRoute .receive push unavailable).any (fun ph =>
    ph.receiveStatus .owned .pull == .unimplemented) &&
  (admitProfileRoute .receive push topicCap).any (fun ph =>
    ph.receiveStatus .owned .pull == .failedPrecondition &&
      ph.receiveStatus .owned .borrowed == .ok &&
      ph.receiveStatus .zeroCopy .borrowed == .failedPrecondition) &&
  (admitProfileRoute .sendOnly topicR topicCap).any (fun ph =>
    ph.receiveStatus .owned .pull == .failedPrecondition)

open UPProtocol.Transport.ZeroCopy

/-- On a shared two-receiver Zero-Copy slot, completing both receiver
tickets produces two distinct actor-identified completions (the second reclaims physical
storage once) and rejects any duplicate completion attempt. -/
theorem shared_slot_two_completions_one_reclaim :
    let rt : Route :=
      { number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
        storage := .zeroCopy, fixed := true, maxBytes := 8, depth := 2, receivers := [0, 1] }
    let cp : Capability := { storage := .zeroCopy }
    let h : Handle := ⟨rt, cp, by decide⟩
    let pub : Message :=
      { id := ⟨0x03E87000, 0x8000000000000001⟩, source := rt.source, kind := .publish }
    let k : Key := ⟨7, 0, 1⟩
    let a : Ticket := ⟨k, 0⟩
    let b : Ticket := ⟨k, 1⟩
    let es : List ZeroCopy.Event :=
      [.grant 0 pub, .edit k .initializeTail, .send k 7 .normal,
       .receive 0 false .normal, .receive 1 false .normal,
       .drop a, .drop b, .complete a, .complete b, .complete a]
    ((initTracked h).map fun p =>
      let q := es.foldl (stepTracked h) p
      (q.completions.map fun e => (e.actor, e.reclaimedPhysical), q.pool.returns, q.counts)) =
      some ([(1, true), (0, false)], 1, ⟨2, 2⟩) := by
  decide +kernel

private def reusable : Handle :=
  ⟨{ number := 7, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩,
     storage := .zeroCopy, fixed := true, slots := 1, maxBytes := 8 },
   { storage := .zeroCopy, generationLimit := 2 }, by decide⟩

/-- `count` tenures from the initial tracked pool, or `none` when the pool cannot start. -/
private def cycles (count : Nat) : Option TrackedPool :=
  (initTracked reusable).map fun start =>
  let m : Message :=
    { id := ⟨0x03E87000, 0x8000000000000001⟩, source := reusable.route.source, kind := .publish }
  (List.range count).foldl (fun p i =>
    let k : Key := ⟨7, 0, i + 1⟩
    let t : Ticket := ⟨k, 0⟩
    let stale : Ticket := ⟨⟨7, 0, i⟩, 0⟩
    let es : List Event :=
      [.grant 0 m, .edit k .initializeTail, .send k 7 .normal, .receive 0 false .normal,
       .drop t, .complete stale, .complete t, .complete t]
    es.foldl (stepTracked reusable) p) start

-- Forty tenures past low-word rollover. No stale or duplicate observation survives.
#guard (cycles 40).any fun p =>
  p.counts == ⟨40, 40⟩ && p.pool.returns == 40 && p.pool.port.tickets.isEmpty &&
    p.completions.map (·.ticket.key.generation) == ((List.range 40).map (· + 1)).reverse &&
    p.completions.all fun e =>
      e.observations.element == e.ticket && e.observations.binding == some e.ticket

/-- The earlier receive floor, the sender alone, malformed dual extents, the high bound,
and a competing storage fault give four distinct numbers and one core refusal. -/
theorem competing_minima_controls :
    let c := { topicCap with storage := .zeroCopy }
    let p := PayloadSpec.wire .serialized (some 40)
    failedMinimum .bidirectional topicR c (some 40) (some 2) = some 0 ∧
    failedMinimum .bidirectional topicR c (some 40) none = some 40 ∧
    failedSpecMinimum .bidirectional topicR c (.protectedNativeResponse 50 48) = some 50 ∧
    failedSpecMinimum .bidirectional topicR c (.protectedNativeResponse 8 48) (some 9) =
      some 48 ∧
    setupProfileSpec .topic .bidirectional topicR c p none (some 2) =
      some ⟨11, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile .bidirectional topicR c = some ⟨11, .invalidArgument, .core .storage⟩ ∧
    (admitProfileSpec .topic .bidirectional topicR topicCap p).isNone = true ∧
    (admitProfileSpec .topic .bidirectional topicR topicCap (.wire .serialized (some 32))).isSome
      = true := by decide +kernel

private def pairedRead : Option Bool := do
  let o ← admitProfileRoute .bidirectional topicR topicCap
  let z ← admitProfileRoute .bidirectional { topicR with storage := .zeroCopy }
    { topicCap with storage := .zeroCopy }
  let dec : Decoder := fun bs => .ok bs.reverse
  let enc : Encoder := fun _ => .ok [9, 8]
  let (id, a) ← Owned.allocate o.core {} sampleMsg
  let cancelled ← Owned.releaseSender o.core a id
  let (status, sent) := Owned.send o.core a id .normal
  let .ok (some i, b) := Owned.receive o.core sent 0 false | none
  let released ← Owned.release o.core b i
  let pool ← initial z.core
  let .ok (k, grantPool) := grant z.core pool 2 sampleMsg | none
  let aborted ← giveBack z.core grantPool k
  let (code, published) := encode z.core pool sampleMsg 2 enc
  let held := step z.core published (.receive 0 false .normal)
  let t : Ticket := ⟨k, 0⟩
  let done := step z.core (step z.core held (.drop t)) (.complete t)
  let expected : Read := ⟨.ok, 1, some { sampleMsg with payload := some [8, 9] }⟩
  let other := { sampleMsg with encoding := some 2 }
  let wrong : Handle := ⟨{ topicR with number := 12 }, topicCap, by decide⟩
  let .ok bs := encodeProfile o 2 enc | none
  let .error err := encodeProfile z 1 enc | none
  return status == .ok && code == .ok &&
    (Owned.releaseSender o.core cancelled id).isNone && (giveBack z.core aborted k).isNone &&
    (Owned.send wrong a id .normal).1 == .notFound && (giveBack wrong grantPool k).isNone &&
    bs == [9, 8] && err == .invalidArgument &&
    o.receiveStatus .owned .pull == .ok && z.receiveStatus .owned .pull == .failedPrecondition &&
    Owned.readHeld o.core b i true dec == expected && readHeld z.core held t true dec == expected &&
    (cancelled.live.lookup id).isNone && (released.live.lookup i).isNone &&
    aborted.returns == 1 && (Owned.release o.core released i).isNone &&
    (Owned.read released i).isNone && (read z.core done t).isNone && done.returns == 1 &&
    o.acceptsForward other && !o.acceptsSend other &&
    readFrame z.core other false dec == ⟨.ok, 0, some other⟩ &&
    readFrame z.core other true dec == ⟨.invalidArgument, 0, none⟩

/-- Concrete successful sends, receives and releases on both stores with separate aborts,
a nonidentity decoder, a wrong handle, a bad size and a wrong encoding. -/
theorem paired_read_controls : pairedRead = some true := by decide +kernel

/-- Crossing without a copy budget keeps the original input. A rejected downstream
copy instead ends both lifetimes, charges one allocation and carries the exact cause. -/
theorem classic_loss_controls :
    let h : Handle := ⟨topicR, topicCap, by decide⟩
    let offer : Adapter.Offer := ⟨topicR, .toFrame, .publish, some 1, 32, 1, 1⟩
    let s := Adapter.deposit {} .classic sampleMsg
    let loss := Adapter.Outcome.lost "egress"
    let sent := Adapter.cross h s 0 (some [offer]) .delivered
    let failed := Adapter.cross h s 0 (some [offer]) loss
    sent.1 = .downstream .delivered (some 1) ∧
    (Adapter.cross h sent.2 1 (some [{ offer with direction := .toClassic }]) .delivered).2.live
      = [(2, ⟨.toFrame, none, sampleMsg⟩)] ∧
    Adapter.cross h s 0 (some [{ offer with copies := 0 }]) loss =
      (.refused [.undeclaredCopy], s) ∧
    failed.1 = .downstream loss none ∧ failed.2.live = [] ∧ failed.2.ended = [1, 0] ∧
    failed.2.copies = 1 ∧ failed.2.allocations = 1 := by decide +kernel

end Routes

end Transport

namespace Execution

namespace Pump
open UPProtocol.Execution.Streamer
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Transport (Bytes)

private def route : Route :=
  { id := 7, source := ⟨"a", 1, 1, 1, 32768⟩, ingress := .slot, capacity := 1 }

private def setup : Option ProfileSetup := do
  let h ← Transport.Routes.admitProfileRoute .receive
    { number := 7, source := ⟨"a", 1, 1, 1, 32768⟩, storage := .zeroCopy, fixed := true }
    { storage := .zeroCopy }
  rustSetup h { metadata := 8, payload := 64, alignment := 8 } 64 [] ⟨1, 1, 1⟩

/-- Static-route controls cover all four native pairs and both Classic boundaries. -/
theorem native_controls :
    let id : NativeIdentity := ⟨5, 8, 4⟩
    let check := fun (a b : Binding) =>
      checkNative { route with ingress := a, egress := b, names := [5] }
        [id] id id (.native 5 4 4 99)
    check .slot .slot = none ∧ check .owned .slot = none ∧ check .slot .owned = none ∧
    check .owned .owned = none ∧ check .bytes .slot = some .native ∧
    check .owned .bytes = some .native := by decide +kernel

private def lossTrace : Bool :=
  setup.any fun cfg =>
    let parse := fun (_ : Bytes) => none
    let (res, rx) := pull cfg parse false { queue := [[], [1]] }
    let (next, blocked) := pull cfg parse false rx
    let loss : Input := { event := .receiveFrame .malformed .available .primitive }
    let s := run route [loss, loss]
    let t := account route s 0 none .full .worker {}
    let again := account route t 0 none .full .primitive {}
    let p := shared route { route with id := 8 } {} {} 1 1
      [(true, loss), (true, loss), (false, loss)]
    res == .workLimit && rx.counts == [(7, .envelope)] && rx.pending == [(0, [])] &&
    next == .ownerLimit && blocked == rx && (complete rx 1).isNone &&
    s.next == 1 && t.primitive == [0] && again.primitive == [0] &&
    counter t .malformed == 1 && counter t .full == 0 &&
    p.spentLeft == 1 && p.spentRight == 1 && p.left.journal 0 != p.right.journal 0 &&
    counter p.left .malformed == 1 && counter p.right .malformed == 1

/-- One pending refusal blocks further acquisition. A competing reclassification and
a second left-side dispatch leave the original charges intact. -/
theorem loss_controls : lossTrace = true := by decide +kernel

open UPProtocol.Transport.LoLa in
private def orderedTrace (fromPull : Bool) : Option Bool := do
  let cfg ← setup
  let msg : UPProtocol.Transport.Message :=
    { id := ⟨28672, 9223372036854775808⟩, kind := .publish, source := cfg.core.handle.route.source,
      encoding := some 1, payload := some [9] }
  let parts := partsOf msg [1]
  let raw := assemble parts (header parts 64 8)
  let parse := fun (bs : Bytes) =>
    if bs == [1] then some ({ attributes := { msg with payload := none }, present := some true } :
      Transport.Metadata.Decoded) else none
  let (result, rx) := if fromPull then pull cfg parse false { queue := [raw], next := 3 }
    else (Result.frame 3 msg, { next := 4, held := [(3, raw)], queue := [] })
  let .frame 3 m := result | none
  guard (m == msg)
  let debt ← release rx 3
  let frame : Frame :=
    { id := ⟨28672, 9223372036854775808⟩, kind := .publish, source := route.source,
      payload := .serialized 1 m.bytes }
  let s := run route [{ event := .receiveFrame (.message frame) .available .worker },
    { event := .start 0 }]
  let future : Receiver cfg := { debt with next := 3 }
  let excess : Receiver cfg := { debt with pending := (0, []) :: debt.pending }
  let (done, sent) ← finishAfterReturn debt 3 route s 0 .success (some 1)
  let (_, failed) ← finishAfterReturn debt 3 route s 0 (.failure .invalidArgument) (some 1)
  return (finishAfterReturn rx 3 route s 0 .success none).isNone &&
    (finishAfterReturn future 3 route s 0 .success none).isNone &&
    (finishAfterReturn excess 3 route s 0 .success none).isNone &&
    (finishAfterReturn debt 3 { route with id := 9 } s 0 .success none).isNone &&
    (finishAfterReturn done 3 route sent 0 .success none).isNone &&
    chargedOwners debt == 1 && chargedOwners done == 0 && debt.releases.binding == 0 &&
    done.completions == [⟨3, 7⟩] && done.releases.binding == 1 &&
    s.physical.isEmpty && s.journal 0 == none && sent.physical == [0] &&
    sent.journal 0 == some (.forwarded (transfer route frame)) && sent.activeSlot 0 == none &&
    failed.physical.isEmpty && counter failed (.failed .invalidArgument) == 1

/-- The held input and the full pull through the UTF-8 hint parser both exercise distinct
acquisition and ordinal numbers, success, failure and five blocked finishes. -/
theorem ordered_controls :
    orderedTrace false = some true ∧ orderedTrace true = some true := by
  -- Use the defining equations of String.splitOn for the assembled sample.
  have same : orderedTrace true = orderedTrace false := by cbv
  rw [same]
  decide +kernel

open UPProtocol.Execution.Rpc in
private def wakeTrace : Option Bool := do
  let cfg ← setup
  let rx : Receiver cfg := { next := 1, queue := [], pending := [(0, [])] }
  let done ← complete rx 0
  let s := beginCall 1 5 0
    { source := ⟨"a", 1, 1, 1, 0⟩, method := ⟨"b", 2, 1, 1, 1⟩, micros := 2000 }
  let latched := drive (drive s 1 0 .notify) 1 0 .notify
  let first := drive latched 1 0 (.register 9)
  let second := drive first 1 0 (.register 10)
  let disarmed := { second with reg := some ⟨2, 10, false⟩ }
  let woke := Waiter.notifyReturn rx 0 second 1 2
  let cancel := drive second 1 2 (.abandon {})
  let late := drive second 1 3 (.abandon {})
  return first.wakes == [9] && (drive second 1 0 (.fire 1)) == second &&
    drive disarmed 1 0 (.fire 2) == disarmed &&
    Waiter.notifyReturn rx 0 second 0 2 == second && woke.wakes == [9, 10] &&
    Waiter.notifyReturn done 0 woke 1 2 == woke && woke.outcome == none &&
    cancel.outcome == some .abandoned && late.outcome == some (.delivered (expiry second)) &&
    (drive cancel 1 3 .notify).outcome == some .abandoned

/-- Two coalesced hints, a replaced registration, replay and cancellation on both sides
of the deadline. A stale pass cannot reset the monitor before the late observation. -/
theorem scheduler_controls :
    let m : PassMonitor := { incarnation := 2, started := 0, threshold := 2 }
    wakeTrace = some true ∧
    (m.run [.passCompleted 1 2, .observe (some 3), .passCompleted 2 3]).stalled = true ∧
    (m.run [.observe (some 2), .passCompleted 2 2, .observe (some 3)]).stalled = false := by
  decide +kernel

end Pump

end Execution

end Profile

end UPProtocol
