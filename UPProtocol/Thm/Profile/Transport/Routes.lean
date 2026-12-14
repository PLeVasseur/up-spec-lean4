import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Profile.Transport.ZeroCopy
import UPProtocol.Spec.Transport.Owned

/-!
# Profile Transport route minima, single-call reads, QoS composition and Zero-Copy completions

Proves directional minimum enforcement (unstated serialized wire minimum defaults to 0,
bidirectional routes check both send and receive minima, numeric binding floors, PA4/PA5/
PA8/PA9 witnesses, profile encoder floor enforcement, normalized payload/role/extent
consistency across setup and runtime predicates), single-invocation typed reads agreeing
with neutral `readFrame` (including instrumented PP1 call-count proofs connected to R02
handles), multi-route QoS/conflict/endpoint-capability/64-bit setup-envelope obligations
for `IntegratedSetupHandle`, and actor-specific Zero-Copy completion events independent of
physical reclamation.

## Main theorems

* `serialized_receive_minimum_zero`, `receive_min_zero_enforced`, `send_only_pa4_preserved`,
  `unstated_serialized_min_is_zero`, `bidirectional_checks_sender_min`,
  `acceptsSend_enforces_sender_min`, `encodeProfile_enforces_sender_min`,
  `pa4_pa9_paired_witness`, `pa5_protected_native_response_witness`,
  `pa8_below_binding_min_refused`, `zero_native_requires_zero_length`,
  `serialized_sender_min_positive`, `profile_handle_route_eq`,
  `admitted_profile_has_valid_message`, `serialized_receive_accepts_empty`,
  `r02_conflicting_forms_and_lost_floor_refused`, `r02_protected_extents_operational`,
  `r02_e_eq_h_requires_header_selector`
* `readFrameObserved_read_eq_readFrame`, `readFrameObservedM_id_eq`,
  `readFrameObservedM_count_matches`, `pp1_variants_single_decoder_call`,
  `r06_readFrameObservedM_r02_instances`, `mismatch_distinct_from_absence`
* `checkRouteQos_refuses_zero_wait_timeout`, `checkRouteQos_refuses_short_deadline`,
  `checkRouteQos_refuses_pull_no_arrivals`, `checkRouteQos_refuses_deadline_below_latency`,
  `checkRouteQos_refuses_rpc_history`, `checkDeclarationConflicts_reliability_order_independent`,
  `checkDeclarationConflicts_overflow_conflict`, `checkSetupEnvelope_refuses_shortfalls`,
  `integrated_setup_requires_all_obligations`, `integrated_qos_sound`,
  `r01_qos_regressions`, `admitted_envelope_fits`, `r05_envelope_arithmetic_and_zero_h`
* `completion_unique_per_ticket`, `shared_slot_two_completions_one_reclaim`
-/

namespace UPProtocol.Profile.Transport.Routes

open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.ZeroCopy

/-- On any serialized receive or bidirectional route, the derived receive minimum is 0
independently of `zeroLength`. -/
theorem serialized_receive_minimum_zero (dir : Direction) (h : dir.hasReceiver = true)
    (zl : Bool) : wireMinimum .serialized dir zl = 0 := by
  simp [wireMinimum, receiveMinimum, h]

/-- An incapable receive binding (`c.zeroLength = false`) is refused in both preparation
and setup with route identity and minimum `0` named. -/
theorem receive_min_zero_enforced (dir : Direction) (r : Route) (c : Capability)
    (hRec : dir.hasReceiver = true) (hSer : r.wire = .serialized)
    (hExt : r.extents = none) (hNoZero : c.zeroLength = false) :
    prepareProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ := by
  simp [prepareProfile, setupProfile, normalizePayload, failedSpecMinimum, PayloadSpec.wellFormed,
    PayloadSpec.requiredBound, PayloadSpec.receiveMin, effectiveBindingMin,
    receiveMinimum, effectiveRoute, pure, Except.pure, hRec, hSer, hExt, hNoZero]

/-- An unstated serialized wire minimum defaults to `0` (never inventing `1` from
`zeroLength = false`), so a send-only serialized route with no declared `senderMin` is
refused on a nonzero-only binding (`c.zeroLength = false`) with `.receiveMinimum 0`. -/
theorem unstated_serialized_min_is_zero (r : Route) (c : Capability)
    (hSer : r.wire = .serialized) (hExt : r.extents = none)
    (hNoZero : c.zeroLength = false) :
    wireMinimum .serialized .sendOnly r.zeroLength none = 0 ∧
    prepareProfile .sendOnly r c none = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile .sendOnly r c none = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ := by
  simp [wireMinimum, sendMinimum, Direction.hasReceiver, Direction.hasSender, prepareProfile,
    setupProfile, normalizePayload, failedSpecMinimum, PayloadSpec.wellFormed,
    PayloadSpec.requiredBound, PayloadSpec.receiveMin, PayloadSpec.sendMin,
    effectiveBindingMin, effectiveRoute, pure, Except.pure, hSer, hExt, hNoZero]

/-- A send-only serialized route whose wire declares a positive minimum `n ≥ 1` (e.g. PA4
`n = 8`) on a nonzero-only binding (`c.zeroLength = false`, `bindingMin = some 1`) passes
the directional minimum check whenever `n ≤ r.maxBytes` and `n ≤ c.maxBytes`, while a
receive route on the same binding is refused with `.receiveMinimum 0`. -/
theorem send_only_pa4_preserved (r : Route) (c : Capability) (n : Nat)
    (hSer : r.wire = .serialized) (hExt : r.extents = none) (hC : c.zeroLength = false)
    (hPos : 1 ≤ n) (hRM : n ≤ r.maxBytes) (hCM : n ≤ c.maxBytes) :
    minimumSupported .sendOnly r c (some n) (some 1) = true ∧
    wireMinimum r.wire .sendOnly r.zeroLength (some n) = n ∧
    setupProfile .receive r c (some n) (some 1) =
      some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ := by
  have h1 : ¬ (n > r.maxBytes) := Nat.not_lt.mpr hRM
  have h2 : ¬ (n > c.maxBytes) := Nat.not_lt.mpr hCM
  have h3 : ¬ (1 > n) := Nat.not_lt.mpr hPos
  simp [minimumSupported, failedMinimum, effectiveBindingMin, wireMinimum, sendMinimum,
    receiveMinimum, Direction.hasReceiver, Direction.hasSender, setupProfile, normalizePayload,
    failedSpecMinimum, PayloadSpec.wellFormed, PayloadSpec.requiredBound, PayloadSpec.receiveMin,
    effectiveRoute, pure, Except.pure, hSer, hExt, hC, h1, h2, h3]

/-- On a bidirectional serialized route, both receive (`0`) and send (`senderMin`) minima
are checked: a `senderMin` exceeding `r.maxBytes` is refused in both preparation and setup
with `.receiveMinimum n` even when `c.zeroLength = true`. -/
theorem bidirectional_checks_sender_min (r : Route) (c : Capability) (n : Nat)
    (hSer : r.wire = .serialized) (hExt : r.extents = none)
    (hZero : c.zeroLength = true) (hOver : r.maxBytes < n) :
    prepareProfile .bidirectional r c (some n) =
      some ⟨r.number, .invalidArgument, .receiveMinimum n⟩ ∧
    setupProfile .bidirectional r c (some n) =
      some ⟨r.number, .invalidArgument, .receiveMinimum n⟩ := by
  have hgt : n > r.maxBytes := hOver
  simp [prepareProfile, setupProfile, normalizePayload, failedSpecMinimum,
    PayloadSpec.wellFormed, PayloadSpec.requiredBound, PayloadSpec.receiveMin,
    PayloadSpec.sendMin, effectiveBindingMin, receiveMinimum, sendMinimum, effectiveRoute,
    Direction.hasReceiver, Direction.hasSender, pure, Except.pure, hSer, hExt, hZero, hgt]

/-- A zero-size native layout requires `c.zeroLength = true` in every direction; an
incapable binding (`c.zeroLength = false`) is refused in preparation, setup, and
`admitProfileRoute` with `.receiveMinimum 0`. -/
theorem zero_native_requires_zero_length (dir : Direction) (r : Route) (c : Capability)
    (id align : Nat) (hNat : r.wire = .native id 0 align) (hExt : r.extents = none)
    (hNoZero : c.zeroLength = false) :
    prepareProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    admitProfileRoute dir r c = none := by
  cases dir <;>
    simp [prepareProfile, setupProfile, admitProfileRoute, normalizePayload, failedSpecMinimum,
      PayloadSpec.wellFormed, PayloadSpec.requiredBound, PayloadSpec.receiveMin,
      PayloadSpec.sendMin, effectiveBindingMin, receiveMinimum, sendMinimum, effectiveRoute,
      Direction.hasReceiver, Direction.hasSender, pure, Except.pure, hNat, hExt, hNoZero]

/-- A serialized send-only route can declare an arbitrary positive sender minimum
`n > 1`; a route whose `maxBytes < n` is rejected with `.receiveMinimum n`. -/
theorem serialized_sender_min_positive (r : Route) (c : Capability) (n : Nat)
    (hSer : r.wire = .serialized) (hExt : r.extents = none) (hOver : r.maxBytes < n) :
    prepareProfile .sendOnly r c (some n) =
      some ⟨r.number, .invalidArgument, .receiveMinimum n⟩ ∧
    setupProfile .sendOnly r c (some n) =
      some ⟨r.number, .invalidArgument, .receiveMinimum n⟩ := by
  have hgt : n > r.maxBytes := hOver
  cases n with
  | zero => exact absurd hOver (Nat.not_lt_zero _)
  | succ k =>
    simp [prepareProfile, setupProfile, normalizePayload, failedSpecMinimum,
      PayloadSpec.wellFormed, PayloadSpec.requiredBound, PayloadSpec.receiveMin,
      PayloadSpec.sendMin, effectiveBindingMin, sendMinimum, effectiveRoute,
      Direction.hasReceiver, Direction.hasSender, pure, Except.pure, hSer, hExt, hgt]

/-- `ProfileHandle.acceptsSend` enforces the handle's declared `sendFloor`: a present
payload shorter than `ph.sendFloor` is refused even if neutral `ph.core.route.accepts`
would otherwise allow it. -/
theorem acceptsSend_enforces_sender_min (ph : ProfileHandle) (m : Message) (bs : Bytes)
    (hPres : m.payload = some bs) (hShort : bs.length < ph.sendFloor) :
    ph.acceptsSend m = false := by
  have hNotLe : ¬ (ph.sendFloor ≤ bs.length) := Nat.not_le.mpr hShort
  simp [ProfileHandle.acceptsSend, Message.bytes, hPres, hNotLe]

/-- `encodeProfile` enforces `ph.sendFloor` on both the requested `size` and the actual
byte length returned by an external encoder, rejecting untruthful short outputs. -/
theorem encodeProfile_enforces_sender_min (ph : ProfileHandle) (size : Nat)
    (codec : Encoder) :
    (size < ph.sendFloor → ph.direction.hasSender = true →
      encodeProfile ph size codec = .error .invalidArgument) ∧
    (∀ bs, encodeProfile ph size codec = .ok bs →
      ph.sendFloor ≤ bs.length ∧ bs.length ≤ ph.core.route.maxBytes) := by
  constructor
  · intro hShort hSend
    simp [encodeProfile, hSend, hShort]
  · intro bs hOk
    unfold encodeProfile at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    cases hc : codec size with
    | error f => simp [hc] at hOk
    | ok out =>
      simp only [hc] at hOk
      split at hOk
      · rename_i hCond
        simp only [Except.ok.injEq] at hOk
        subst hOk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        exact ⟨hCond.1.2, hCond.2⟩
      · cases hOk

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

/-- R02 regression: conflicting serialized payload descriptors and omitted `senderMin` inside
`PayloadSpec.wire` are rejected through `checkSingleDeclaration` and `setupTransportProfile`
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
      some ⟨44, .invalidArgument, .payloadConflict "protected_requires_native"⟩ := by
  decide +kernel

/-- R02 operational regression: on an admitted PA5 protected native RPC response handle
(`H = 48, E = 64`), `Route.accepts`, `acceptsSend`, `Metadata.compatibleFor`,
`Owned.allocate`, and `readFrameObserved` all admit lengths `48` and `64` and refuse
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
        (Owned.allocate ph.core {} (mkResp 56)).isNone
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

/-- R02 `E = H` regression (zero-sized inner native type `N = 0`, `H = E = 48`): setup
admits the response even with `zeroLength = false`, runtime checks admit only `48` (never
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

/-- Every `ProfileHandle` carries dependent evidence equating `core.route` to its
normalized effective route. -/
theorem profile_handle_route_eq (ph : ProfileHandle) :
    ph.core.route = match ph.payloadSpec with
      | some spec => effectiveRouteForSpec ph.direction ph.declared spec ph.senderMin
      | none => effectiveRoute ph.direction ph.declared ph.senderMin :=
  ph.routeEq

private theorem unsupported_concrete_and_enc (r : Route) (c : Capability)
    (h : unsupported r c = none) :
    r.source.concrete = true ∧ r.encoding ≤ 65535 := by
  unfold unsupported at h
  by_cases h1 : (!r.source.concrete || !r.sink.all Uri.valid) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1] at h
    have hSrc : r.source.concrete = true := by
      cases hs : r.source.concrete
      · simp [hs] at h1
      · rfl
    refine ⟨hSrc, ?_⟩
    by_cases h2 : (r.storage != c.storage) = true
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2] at h
      by_cases h3 : (!c.methods.contains r.delivery) = true
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3] at h
        by_cases h4 : (r.depth == 0 || decide (r.depth > c.depth)) = true
        · simp only [h4, ↓reduceIte] at h; cases h
        · simp only [h4] at h
          by_cases h5 : (r.slots == 0 || decide (r.slots > c.slots) ||
              c.generationLimit == 0) = true
          · simp only [h5, ↓reduceIte] at h; cases h
          · simp only [h5] at h
            by_cases h6 : r.maxBytes > c.maxBytes
            · simp only [h6, ↓reduceIte] at h; cases h
            · simp only [h6, ↓reduceIte] at h
              by_cases h7 : r.encoding > 65535
              · simp only [h7, ↓reduceIte] at h; cases h
              · omega

private theorem effectiveRoute_src_sink (dir : Direction) (r : Route) (sm : Option Nat) :
    (effectiveRoute dir r sm).source = r.source ∧
    (effectiveRoute dir r sm).sink = r.sink := by
  cases hw : r.wire with
  | serialized =>
    unfold effectiveRoute
    simp only [hw]
    split
    · exact ⟨rfl, rfl⟩
    · cases sm with
      | none => exact ⟨rfl, rfl⟩
      | some n => cases n <;> exact ⟨rfl, rfl⟩
  | native id size align =>
    unfold effectiveRoute
    simp only [hw]
    split <;> exact ⟨rfl, rfl⟩

private theorem effectiveRouteForSpec_src_sink (dir : Direction) (r : Route)
    (spec : PayloadSpec) (sm : Option Nat) :
    (effectiveRouteForSpec dir r spec sm).source = r.source ∧
    (effectiveRouteForSpec dir r spec sm).sink = r.sink := by
  cases spec with
  | wire w s => exact effectiveRoute_src_sink dir r (sm.orElse fun _ => s)
  | protectedNativeTopic _ => exact ⟨rfl, rfl⟩
  | protectedNativeResponse _ _ => exact ⟨rfl, rfl⟩

/-- Every admitted `ProfileHandle` on a concrete topic source (`resource ≥ 32768`,
`sink = none`) admits a concrete valid `Message` accepted by `ph.core.route` (non-vacuity
for serialized, plain native, zero-size native, and protected single/dual-extent native
representations). -/
theorem admitted_profile_has_valid_message (ph : ProfileHandle)
    (hTopic : 32768 ≤ ph.declared.source.resource) (hNoSink : ph.declared.sink = none) :
    ∃ m : Message, ph.core.route.accepts m = true := by
  have hAdm := ph.core.admitted
  have hPrep : prepare ph.core.route ph.core.capability = none := by
    unfold setup at hAdm
    cases hp : prepare ph.core.route ph.core.capability <;> simp_all
  have hUnsup : unsupported ph.core.route ph.core.capability = none := by
    unfold prepare at hPrep
    cases hu : unsupported ph.core.route ph.core.capability <;> simp_all
  obtain ⟨hSrc, hEnc⟩ := unsupported_concrete_and_enc ph.core.route ph.core.capability hUnsup
  have hSS : ph.core.route.source = ph.declared.source ∧ ph.core.route.sink = ph.declared.sink := by
    rw [ph.routeEq]
    cases ph.payloadSpec with
    | none => exact effectiveRoute_src_sink ph.direction ph.declared ph.senderMin
    | some spec => exact effectiveRouteForSpec_src_sink ph.direction ph.declared spec ph.senderMin
  have hTopic' : 32768 ≤ ph.core.route.source.resource := by rw [hSS.1]; exact hTopic
  have hSinkEq : ph.core.route.sink = none := by rw [hSS.2]; exact hNoSink
  let baseId : Id := ⟨0x03E87000, 0x8000000000000001⟩
  have hIdOk : baseId.valid = true := by decide
  cases hw : ph.core.route.wire with
  | serialized =>
    have hExtB : ph.core.route.effectiveExtents = .bounded := by
      unfold setup at hAdm
      rw [hPrep] at hAdm
      simp only [Option.orElse_none] at hAdm
      split at hAdm; · contradiction
      split at hAdm; · contradiction
      split at hAdm; · contradiction
      simp only [hw] at hAdm
      unfold Route.effectiveExtents
      cases he : ph.core.route.extents with
      | none => simp [hw]
      | some e =>
        cases e with
        | bounded => rfl
        | single _ => simp [he] at hAdm
        | dual _ _ => simp [he] at hAdm
    let m : Message :=
      { id := baseId, kind := .publish, source := ph.core.route.source, sink := none }
    refine ⟨m, ?_⟩
    simp [Route.accepts, Message.valid, Message.shape, Message.bodyValid, Message.bytes,
      hw, hExtB, Extents.admits, hIdOk, hSrc, hSinkEq, hTopic', m]
  | native id size align =>
    have hExtValid :
        ph.core.route.effectiveExtents.validFor ph.core.route.maxBytes
          ph.core.route.zeroLength = true ∧
        ph.core.route.effectiveExtents ≠ .bounded := by
      unfold setup at hAdm
      rw [hPrep] at hAdm
      simp only [Option.orElse_none] at hAdm
      split at hAdm; · contradiction
      split at hAdm; · contradiction
      split at hAdm; · contradiction
      simp only [hw] at hAdm
      cases he : ph.core.route.effectiveExtents with
      | bounded => simp [he] at hAdm
      | single exact =>
        simp only [he, Bool.or_eq_true, Bool.not_eq_true'] at hAdm
        split at hAdm; · contradiction
        rename_i hCond
        have hvf : (Extents.single exact).validFor ph.core.route.maxBytes
            ph.core.route.zeroLength = true := by
          cases hv : (Extents.single exact).validFor ph.core.route.maxBytes
              ph.core.route.zeroLength with
          | true => rfl
          | false => simp [hv] at hCond
        exact ⟨hvf, by intro hB; cases hB⟩
      | dual lo hi =>
        simp only [he, Bool.or_eq_true, Bool.not_eq_true'] at hAdm
        split at hAdm; · contradiction
        rename_i hCond
        have hvf : (Extents.dual lo hi).validFor ph.core.route.maxBytes
            ph.core.route.zeroLength = true := by
          cases hv : (Extents.dual lo hi).validFor ph.core.route.maxBytes
              ph.core.route.zeroLength with
          | true => rfl
          | false => simp [hv] at hCond
        exact ⟨hvf, by intro hB; cases hB⟩
    cases he : ph.core.route.effectiveExtents with
    | bounded => exact absurd he hExtValid.2
    | single exact =>
      have hV := hExtValid.1
      simp only [he, Extents.validFor, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, bne_iff_ne, ne_eq] at hV
      let m : Message :=
        { id := baseId, kind := .publish, source := ph.core.route.source, sink := none,
          encoding := some ph.core.route.encoding, payload := some (List.replicate exact 0) }
      refine ⟨m, ?_⟩
      simp [Route.accepts, Message.valid, Message.shape, Message.bodyValid, Message.bytes,
        hw, he, Extents.admits, hIdOk, hSrc, hSinkEq, hTopic', hEnc, hV.1, m]
      rcases hV.2 with hNe | hZ
      · exact Or.inr hNe
      · exact Or.inl hZ
    | dual lo hi =>
      have hV := hExtValid.1
      simp only [he, Extents.validFor, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, bne_iff_ne, ne_eq] at hV
      have hLoLe : lo ≤ ph.core.route.maxBytes := Nat.le_trans hV.1.1 hV.1.2
      let m : Message :=
        { id := baseId, kind := .publish, source := ph.core.route.source, sink := none,
          encoding := some ph.core.route.encoding, payload := some (List.replicate lo 0) }
      refine ⟨m, ?_⟩
      simp [Route.accepts, Message.valid, Message.shape, Message.bodyValid, Message.bytes,
        hw, he, Extents.admits, hIdOk, hSrc, hSinkEq, hTopic', hEnc, hLoLe, m]
      rcases hV.2 with hNe | hZ
      · exact Or.inr hNe
      · exact Or.inl hZ

/-- Serialized metadata admission on a receive route accepts a present empty payload even
when `r.zeroLength = false`. -/
theorem serialized_receive_accepts_empty (r : Route) (d : Decoded)
    (hSer : r.wire = .serialized) (hExt : r.extents = none)
    (hWire : d.wire = some .serialized) (hFam : d.family = some r.family)
    (hLay : d.layout = some r.metadataLayout) (hPres : d.present = some true) :
    compatible r d 0 = true := by
  simp [compatible, compatibleFor, routeMinimum, Route.effectiveExtents, Extents.admits,
    wireMinimum, receiveMinimum, Direction.hasReceiver, hSer, hExt, hWire, hFam, hLay, hPres]

/-- Single-invocation `readFrameObserved` agrees identically with neutral `readFrame` on
its `.read` projection for every handle, message, mode, and decoder. -/
theorem readFrameObserved_read_eq_readFrame (h : Handle) (m : Message) (typed : Bool)
    (dec : Decoder) :
    (readFrameObserved h m typed dec).read = readFrame h m typed dec := by
  unfold readFrameObserved readFrame
  cases hAcc : h.route.accepts m with
  | false => simp
  | true =>
    cases typed with
    | false => simp
    | true =>
      cases hPay : m.payload with
      | none => simp
      | some bs =>
        cases hEnc : (m.encoding != some h.route.encoding) with
        | true => simp
        | false =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isNone_some,
            Bool.false_or]
          cases dec m.bytes <;> rfl

/-- The effectful single-invocation `readFrameObservedM` instantiated at `_root_.Id` equals
`readFrameObserved` identically. -/
theorem readFrameObservedM_id_eq (h : Handle) (m : Message) (typed : Bool) (dec : Decoder) :
    _root_.Id.run (readFrameObservedM (μ := _root_.Id) h m typed (fun bs => pure (dec bs))) =
      readFrameObserved h m typed dec := by
  unfold readFrameObservedM readFrameObserved
  cases h.route.accepts m <;> cases typed <;> cases m.payload <;>
    cases (m.encoding != some h.route.encoding) <;>
    simp only [_root_.Id.run, pure, Bind.bind, Bool.not_false, Bool.not_true,
      ↓reduceIte, Option.isNone_none, Option.isNone_some]
  cases dec m.bytes <;> rfl

/-- Under an instrumented `StateM Nat` decoder that increments a counter on each invocation,
`readFrameObservedM` invokes the decoder strictly once on qualifying typed present frames
and zero times on all non-decoding branches, matching `.read.calls` identically. -/
theorem readFrameObservedM_count_matches (h : Handle) (m : Message) (typed : Bool)
    (raw : Decoder) :
    let counted : Bytes → StateM Nat (Except CodecFailure Bytes) :=
      fun bs => do modify (· + 1); pure (raw bs)
    let (obs, count) := (readFrameObservedM h m typed counted).run 0
    obs = readFrameObserved h m typed raw ∧ count = obs.read.calls := by
  dsimp only
  unfold readFrameObservedM readFrameObserved
  cases hAcc : h.route.accepts m with
  | false => simp [StateT.run, pure, StateT.pure]
  | true =>
    cases typed with
    | false => simp [StateT.run, pure, StateT.pure]
    | true =>
      cases hPay : m.payload with
      | none => simp [StateT.run, pure, StateT.pure]
      | some bs =>
        cases hEnc : (m.encoding != some h.route.encoding) with
        | true => simp [StateT.run, pure, StateT.pure]
        | false =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isNone_some,
            Bind.bind, StateT.bind, StateT.run, modify, modifyGet, MonadStateOf.modifyGet,
            StateT.modifyGet, pure, StateT.pure]
          cases raw m.bytes <;> simp [StateT.pure, pure]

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
    let h : Handle := ⟨rt, cap, by decide⟩
    let id : Id := ⟨0x03E87000, 0x8000000000000001⟩
    let presentEmpty : Message :=
      { id := id, kind := .publish, source := src, encoding := some 1, payload := some [] }
    let absentMsg : Message :=
      { id := id, kind := .publish, source := src, encoding := none, payload := none }
    let countRun (raw : Decoder) (msg : Message) : ObservedRead × Nat :=
      _root_.Id.run <| (readFrameObservedM (μ := StateM Nat) h msg true
        (fun bs => do modify (· + 1); pure (raw bs))).run 0
    let (rA, cA) := countRun (fun _ => .ok []) presentEmpty
    let (rB, cB) := countRun (fun _ => .error .invalidInput) presentEmpty
    let (rC, cC) := countRun (fun _ => .error .allocationFailed) presentEmpty
    let (rAbs, cAbs) := countRun (fun _ => .ok []) absentMsg
    cA = 1 ∧ rA.event = .accepted ∧ rA.read.code = .ok ∧
    cB = 1 ∧ rB.event = .codecFailed .invalidInput ∧ rB.read.code = .invalidArgument ∧
    cC = 1 ∧ rC.event = .codecFailed .allocationFailed ∧ rC.read.code = .resourceExhausted ∧
    cAbs = 0 ∧ rAbs.event = .payloadAbsent := by
  decide +kernel

/-- R06 / R02 regression: directly instantiate `readFrameObservedM_count_matches` on an
R02-admitted serialized receive `ProfileHandle` for (1) a typed present-empty payload
(`count = 1`), (2) an absent payload (`count = 0`, `.payloadAbsent`), and (3) a mismatched
encoding identifier (`count = 0`, `.encodingMismatch`), and verify the PA5 protected native
response handle invokes the decoder on `H = 48` and `E = 64` while rejecting `16` with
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
        let (r1, c1) := (readFrameObservedM ph.core presEmpty true counted).run 0
        let (r2, c2) := (readFrameObservedM ph.core absent true counted).run 0
        let (r3, c3) := (readFrameObservedM ph.core badEnc true counted).run 0
        r1 == readFrameObserved ph.core presEmpty true raw && c1 == 1 &&
          r1.event == .accepted &&
        r2 == readFrameObserved ph.core absent true raw && c2 == 0 &&
          r2.event == .payloadAbsent &&
        r3 == readFrameObserved ph.core badEnc true raw && c3 == 0 &&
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
        let (rH, cH) := (readFrameObservedM ph.core (mkResp 48) true counted).run 0
        let (rE, cE) := (readFrameObservedM ph.core (mkResp 64) true counted).run 0
        let (rBad, cBad) := (readFrameObservedM ph.core (mkResp 16) true counted).run 0
        cH == 1 && rH.event == .accepted &&
        cE == 1 && rE.event == .accepted &&
        cBad == 0 && rBad.event == .routeRejected
    serOk = true ∧ pa5Ok = true := by
  decide +kernel

/-- Encoding mismatch and payload absence emit distinct `ReadEvent` causes even though both
skip decoding. -/
theorem mismatch_distinct_from_absence (h : Handle) (m1 m2 : Message) (dec : Decoder)
    (acc1 : h.route.accepts m1 = true) (acc2 : h.route.accepts m2 = true)
    (pres1 : m1.payload.isSome = true) (mis : m1.encoding ≠ some h.route.encoding)
    (abs : m2.payload = none) :
    (readFrameObserved h m1 true dec).event = .encodingMismatch h.route.encoding m1.encoding ∧
    (readFrameObserved h m2 true dec).event = .payloadAbsent ∧
    (readFrameObserved h m1 true dec).read.calls = 0 ∧
    (readFrameObserved h m2 true dec).read.calls = 0 := by
  have hne : (m1.encoding != some h.route.encoding) = true := bne_iff_ne.mpr mis
  have hnotNone : m1.payload.isNone = false := by cases hm : m1.payload <;> simp_all
  simp [readFrameObserved, acc1, acc2, hne, hnotNone, abs]

/-- `checkRouteQos` refuses a wait overflow policy with a zero timeout (explicit or via
documented defaults), naming the route and `.zeroWaitTimeout`
(`req~ssr-qos-invalid-zero-wait-timeout~1`). -/
theorem checkRouteQos_refuses_zero_wait_timeout (d : RouteDeclaration)
    (bq : BindingQosCapability) (defaults : QosDefaults := {})
    (hZero : (resolveQos d.qos defaults).overflow = .boundedWait 0) :
    checkRouteQos d bq defaults = some ⟨d.route.number, .invalidArgument, .zeroWaitTimeout⟩ := by
  simp [checkRouteQos, hZero]

/-- `checkRouteQos` refuses history on an RPC route (`req~ssr-qos-invalid-rpc-history~1`). -/
theorem checkRouteQos_refuses_rpc_history (d : RouteDeclaration) (bq : BindingQosCapability)
    (defaults : QosDefaults := {})
    (hNoZero : (resolveQos d.qos defaults).overflow ≠ .boundedWait 0)
    (hRpc : d.qos.role.isRpc = true) (hHist : d.qos.history.isSome = true) :
    checkRouteQos d bq defaults = some ⟨d.route.number, .invalidArgument, .rpcHistory⟩ := by
  unfold checkRouteQos
  cases ho : (resolveQos d.qos defaults).overflow with
  | dropOldest => simp [hRpc, hHist]
  | dropNewest => simp [hRpc, hHist]
  | boundedWait t =>
    cases t with
    | zero => exact absurd ho hNoZero
    | succ _ => simp [hRpc, hHist]

/-- `checkRouteQos` refuses a deadline under `1024` ns
(`req~ssr-qos-invalid-short-deadline~1`). -/
theorem checkRouteQos_refuses_short_deadline (d : RouteDeclaration)
    (bq : BindingQosCapability) (dl : Nat) (defaults : QosDefaults := {})
    (hNoZero : (resolveQos d.qos defaults).overflow ≠ .boundedWait 0)
    (hNoRpcHist : (d.qos.role.isRpc && d.qos.history.isSome) = false)
    (hDl : d.qos.deadlineNs = some dl) (hShort : dl < minDeadlineNs) :
    checkRouteQos d bq defaults =
      some ⟨d.route.number, .invalidArgument, .shortDeadline dl⟩ := by
  unfold checkRouteQos
  have hEffDl : (resolveQos d.qos defaults).deadlineNs = some dl := by
    simp [resolveQos, hDl]
  cases ho : (resolveQos d.qos defaults).overflow with
  | dropOldest => simp [hNoRpcHist, hEffDl, hShort]
  | dropNewest => simp [hNoRpcHist, hEffDl, hShort]
  | boundedWait t =>
    cases t with
    | zero => exact absurd ho hNoZero
    | succ _ => simp [hNoRpcHist, hEffDl, hShort]

/-- `checkRouteQos` refuses a deadline on a pull route whose binding cannot report arrivals
(`req~ssr-qos-invalid-pull-no-arrivals~1`). -/
theorem checkRouteQos_refuses_pull_no_arrivals (d : RouteDeclaration)
    (bq : BindingQosCapability) (dl : Nat) (defaults : QosDefaults := {})
    (hNoZero : (resolveQos d.qos defaults).overflow ≠ .boundedWait 0)
    (hNoRpcHist : (d.qos.role.isRpc && d.qos.history.isSome) = false)
    (hDl : d.qos.deadlineNs = some dl) (hLong : minDeadlineNs ≤ dl)
    (hPull : d.route.delivery = .pull) (hNoArr : bq.canReportArrivals = false) :
    checkRouteQos d bq defaults = some ⟨d.route.number, .invalidArgument, .pullNoArrivals⟩ := by
  have hNotShort : ¬ (dl < minDeadlineNs) := Nat.not_lt.mpr hLong
  have hEffDl : (resolveQos d.qos defaults).deadlineNs = some dl := by
    simp [resolveQos, hDl]
  unfold checkRouteQos
  cases ho : (resolveQos d.qos defaults).overflow with
  | dropOldest => simp [hNoRpcHist, hEffDl, hNotShort, hPull, hNoArr]
  | dropNewest => simp [hNoRpcHist, hEffDl, hNotShort, hPull, hNoArr]
  | boundedWait t =>
    cases t with
    | zero => exact absurd ho hNoZero
    | succ _ => simp [hNoRpcHist, hEffDl, hNotShort, hPull, hNoArr]

/-- `checkRouteQos` refuses a deadline shorter than the binding's declared arrival latency
(`req~ssr-qos-invalid-below-arrival-latency~1`). -/
theorem checkRouteQos_refuses_deadline_below_latency (d : RouteDeclaration)
    (bq : BindingQosCapability) (dl : Nat) (defaults : QosDefaults := {})
    (hNoZero : (resolveQos d.qos defaults).overflow ≠ .boundedWait 0)
    (hNoRpcHist : (d.qos.role.isRpc && d.qos.history.isSome) = false)
    (hDl : d.qos.deadlineNs = some dl) (hLong : minDeadlineNs ≤ dl)
    (hArr : bq.canReportArrivals = true) (hBelow : dl < bq.arrivalLatencyNs) :
    checkRouteQos d bq defaults =
      some ⟨d.route.number, .invalidArgument, .deadlineBelowLatency dl bq.arrivalLatencyNs⟩ := by
  have hNotShort : ¬ (dl < minDeadlineNs) := Nat.not_lt.mpr hLong
  have hEffDl : (resolveQos d.qos defaults).deadlineNs = some dl := by
    simp [resolveQos, hDl]
  unfold checkRouteQos
  cases ho : (resolveQos d.qos defaults).overflow with
  | dropOldest => simp [hNoRpcHist, hEffDl, hNotShort, hArr, hBelow]
  | dropNewest => simp [hNoRpcHist, hEffDl, hNotShort, hArr, hBelow]
  | boundedWait t =>
    cases t with
    | zero => exact absurd ho hNoZero
    | succ _ => simp [hNoRpcHist, hEffDl, hNotShort, hArr, hBelow]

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

/-- Finite setup-envelope shortfalls (`setup-envelope.adoc`) are each refused by
`checkSetupEnvelope`, with split return/manager context reservations. -/
theorem checkSetupEnvelope_refuses_shortfalls :
    let okEnv : SetupEnvelope :=
      { aggregateH := 2, endpointsS := 3, managerBound := 3,
        ownerRowsReserved := 2, endpointRecordsReserved := 3,
        requestFlagsReserved := 6, returnContextsReserved := 2,
        managerContextsReserved := 3,
        contextStacksBounded := true, controlRecordsBounded := true }
    checkSetupEnvelope okEnv = none ∧
    checkSetupEnvelope { okEnv with ownerRowsReserved := 1 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "owner_rows"⟩ ∧
    checkSetupEnvelope { okEnv with endpointRecordsReserved := 2 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "endpoint_records"⟩ ∧
    checkSetupEnvelope { okEnv with requestFlagsReserved := 5 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "request_flags"⟩ ∧
    checkSetupEnvelope { okEnv with returnContextsReserved := 1 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "return_contexts"⟩ ∧
    checkSetupEnvelope { okEnv with managerContextsReserved := 2 } =
      some ⟨0, .failedPrecondition, .setupEnvelope "manager_contexts"⟩ ∧
    checkSetupEnvelope { okEnv with contextStacksBounded := false } =
      some ⟨0, .failedPrecondition, .setupEnvelope "context_stacks"⟩ ∧
    checkSetupEnvelope { okEnv with controlRecordsBounded := false } =
      some ⟨0, .failedPrecondition, .setupEnvelope "control_records"⟩ := by
  decide +kernel

/-- Every `IntegratedSetupHandle` carries proof evidence discharging per-route QoS validity,
per-route setup, multi-declaration conflict freedom, finite setup-envelope reservations,
and external runtime/resource obligations. -/
theorem integrated_setup_requires_all_obligations (ih : IntegratedSetupHandle) :
    (∀ d ∈ ih.declarations,
      checkRouteQos d ih.bindingQos ih.defaults = none ∧
      checkSingleDeclaration d ih.capability ih.bindingMin ih.defaults = none) ∧
    checkDeclarationConflicts ih.declarations ih.defaults = none ∧
    checkSetupEnvelope ih.envelope = none ∧
    checkExternalEvidence ih.external = none := by
  have hAdm := ih.admitted
  unfold setupTransportProfile at hAdm
  simp at hAdm
  exact hAdm

private theorem conflict_go_pairwise (defaults : QosDefaults) :
    ∀ (xs : List RouteDeclaration),
      checkDeclarationConflicts.go defaults xs = none →
      ∀ d1 ∈ xs, ∀ d2 ∈ xs, d1.route.number = d2.route.number →
        (resolveQos d1.qos defaults).reliability = (resolveQos d2.qos defaults).reliability ∧
        (resolveQos d1.qos defaults).overflow = (resolveQos d2.qos defaults).overflow ∧
        (resolveQos d1.qos defaults).history = (resolveQos d2.qos defaults).history := by
  intro xs hGo
  induction xs with
  | nil => intro _ h1; cases h1
  | cons d rest ih =>
    unfold checkDeclarationConflicts.go at hGo
    dsimp only at hGo
    split at hGo; · contradiction
    rename_i hNoRel
    split at hGo; · contradiction
    rename_i hNoOv
    split at hGo; · contradiction
    rename_i hNoHist
    have hRest := ih hGo
    have hHead : ∀ o ∈ rest, o.route.number = d.route.number →
        (resolveQos o.qos defaults).reliability = (resolveQos d.qos defaults).reliability ∧
        (resolveQos o.qos defaults).overflow = (resolveQos d.qos defaults).overflow ∧
        (resolveQos o.qos defaults).history = (resolveQos d.qos defaults).history := by
      intro o ho hNum
      have hRel : ¬ ((o.route.number == d.route.number &&
          ((resolveQos o.qos defaults).reliability !=
            (resolveQos d.qos defaults).reliability)) = true) := by
        intro hT
        apply hNoRel
        exact List.any_eq_true.mpr ⟨o, ho, hT⟩
      have hOv : ¬ ((o.route.number == d.route.number &&
          ((resolveQos o.qos defaults).overflow !=
            (resolveQos d.qos defaults).overflow)) = true) := by
        intro hT
        apply hNoOv
        exact List.any_eq_true.mpr ⟨o, ho, hT⟩
      have hHist : ¬ ((o.route.number == d.route.number &&
          ((resolveQos o.qos defaults).history !=
            (resolveQos d.qos defaults).history)) = true) := by
        intro hT
        apply hNoHist
        exact List.any_eq_true.mpr ⟨o, ho, hT⟩
      have hEq1 : (resolveQos o.qos defaults).reliability =
          (resolveQos d.qos defaults).reliability :=
        Decidable.byContradiction fun hNe => by
          apply hRel
          simp [hNum, bne_iff_ne.mpr hNe]
      have hEq2 : (resolveQos o.qos defaults).overflow =
          (resolveQos d.qos defaults).overflow :=
        Decidable.byContradiction fun hNe => by
          apply hOv
          simp [hNum, bne_iff_ne.mpr hNe]
      have hEq3 : (resolveQos o.qos defaults).history =
          (resolveQos d.qos defaults).history :=
        Decidable.byContradiction fun hNe => by
          apply hHist
          simp [hNum, bne_iff_ne.mpr hNe]
      exact ⟨hEq1, hEq2, hEq3⟩
    intro d1 h1 d2 h2 hNum
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · exact ⟨rfl, rfl, rfl⟩
    · have := hHead d2 h2' hNum.symm
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    · exact hHead d1 h1' hNum
    · exact hRest d1 h1' d2 h2' hNum

/-- R01 soundness theorem: every admitted `IntegratedSetupHandle` establishes:
1. For every declaration `d`, effective overflow is never `boundedWait 0`, RPC routes carry
   no explicit history (`d.qos.history = none`), binding policy and multi-receiver fanout
   honor `(resolveQos d.qos ih.defaults).overflow.toCore`, required endpoint priority is
   supported by `ih.bindingQos.supportsPriority`, and every declared deadline meets
   `≥ 1024 ns`, `ih.bindingQos.supportsDeadline`, pull arrival reporting, and arrival
   latency.
2. Any two declarations for the same route number agree on effective reliability, overflow
   (including timeout duration), and non-RPC history (with RPC history resolved to `none`). -/
theorem integrated_qos_sound (ih : IntegratedSetupHandle) :
    (∀ d ∈ ih.declarations,
      let eff := resolveQos d.qos ih.defaults
      eff.overflow ≠ .boundedWait 0 ∧
      (d.qos.role.isRpc = true → d.qos.history = none) ∧
      (eff.priorityRequired = true → ih.bindingQos.supportsPriority = true) ∧
      (∀ dl, d.qos.deadlineNs = some dl →
        minDeadlineNs ≤ dl ∧
        ih.bindingQos.supportsDeadline = true ∧
        (d.route.delivery = .pull → ih.bindingQos.canReportArrivals = true) ∧
        ih.bindingQos.arrivalLatencyNs ≤ dl) ∧
      ih.capability.policies.contains eff.overflow.toCore = true ∧
      (d.route.receivers.length > 1 → eff.overflow.toCore = .wait →
        ih.capability.atomicFanout = true)) ∧
    (∀ d1 ∈ ih.declarations, ∀ d2 ∈ ih.declarations, d1.route.number = d2.route.number →
      (resolveQos d1.qos ih.defaults).reliability = (resolveQos d2.qos ih.defaults).reliability ∧
      (resolveQos d1.qos ih.defaults).overflow = (resolveQos d2.qos ih.defaults).overflow ∧
      (resolveQos d1.qos ih.defaults).history = (resolveQos d2.qos ih.defaults).history) := by
  obtain ⟨hEach, hConf, _, _⟩ := integrated_setup_requires_all_obligations ih
  refine ⟨?_, conflict_go_pairwise ih.defaults ih.declarations hConf⟩
  intro d hd
  obtain ⟨hQos, hSingle⟩ := hEach d hd
  dsimp only
  have hNoZero : (resolveQos d.qos ih.defaults).overflow ≠ .boundedWait 0 := by
    intro hZ
    rw [checkRouteQos_refuses_zero_wait_timeout d ih.bindingQos ih.defaults hZ] at hQos
    cases hQos
  have hNoRpcHist : d.qos.role.isRpc = true → d.qos.history = none := by
    intro hRpc
    cases hh : d.qos.history with
    | none => rfl
    | some _ =>
      have hIsSome : d.qos.history.isSome = true := by simp [hh]
      rw [checkRouteQos_refuses_rpc_history d ih.bindingQos ih.defaults hNoZero hRpc hIsSome]
        at hQos
      cases hQos
  have hNoRpcHistBool : (d.qos.role.isRpc && d.qos.history.isSome) = false := by
    cases hr : d.qos.role.isRpc with
    | false => rfl
    | true => simp [hNoRpcHist hr]
  have hQosTail :
      ((resolveQos d.qos ih.defaults).priorityRequired = true →
        ih.bindingQos.supportsPriority = true) ∧
      (∀ dl, d.qos.deadlineNs = some dl →
        minDeadlineNs ≤ dl ∧
        ih.bindingQos.supportsDeadline = true ∧
        (d.route.delivery = .pull → ih.bindingQos.canReportArrivals = true) ∧
        ih.bindingQos.arrivalLatencyNs ≤ dl) := by
    unfold checkRouteQos at hQos
    cases ho : (resolveQos d.qos ih.defaults).overflow with
    | boundedWait t =>
      cases t with
      | zero => exact absurd ho hNoZero
      | succ _ =>
        simp only [ho, hNoRpcHistBool, Bool.false_eq_true, ↓reduceIte] at hQos
        cases hdl : (resolveQos d.qos ih.defaults).deadlineNs with
        | none =>
          simp only [hdl] at hQos
          refine ⟨?_, fun dl hD => by simp [resolveQos, hD] at hdl⟩
          intro hPr
          cases hSp : ih.bindingQos.supportsPriority with
          | true => rfl
          | false => simp [hPr, hSp] at hQos
        | some dl0 =>
          simp only [hdl] at hQos
          split at hQos; · cases hQos
          rename_i hNotShort
          split at hQos; · cases hQos
          rename_i hNotPull
          split at hQos; · cases hQos
          rename_i hNotLat
          split at hQos; · cases hQos
          rename_i hSupDl
          refine ⟨?_, ?_⟩
          · intro hPr
            cases hSp : ih.bindingQos.supportsPriority with
            | true => rfl
            | false => simp [hPr, hSp] at hQos
          · intro dl hD
            have hEq : dl = dl0 := by
              have : some dl = some dl0 := by simpa [resolveQos, hD] using hdl
              exact Option.some.inj this
            subst hEq
            refine ⟨Nat.le_of_not_lt hNotShort, ?_, ?_, Nat.le_of_not_lt hNotLat⟩
            · cases hs : ih.bindingQos.supportsDeadline <;> simp_all
            · intro hPull
              cases ha : ih.bindingQos.canReportArrivals <;> simp_all
    | dropOldest =>
      simp only [ho, hNoRpcHistBool, Bool.false_eq_true, ↓reduceIte] at hQos
      cases hdl : (resolveQos d.qos ih.defaults).deadlineNs with
      | none =>
        simp only [hdl] at hQos
        refine ⟨?_, fun dl hD => by simp [resolveQos, hD] at hdl⟩
        intro hPr
        cases hSp : ih.bindingQos.supportsPriority with
        | true => rfl
        | false => simp [hPr, hSp] at hQos
      | some dl0 =>
        simp only [hdl] at hQos
        split at hQos; · cases hQos
        rename_i hNotShort
        split at hQos; · cases hQos
        rename_i hNotPull
        split at hQos; · cases hQos
        rename_i hNotLat
        split at hQos; · cases hQos
        rename_i hSupDl
        refine ⟨?_, ?_⟩
        · intro hPr
          cases hSp : ih.bindingQos.supportsPriority with
          | true => rfl
          | false => simp [hPr, hSp] at hQos
        · intro dl hD
          have hEq : dl = dl0 := by
            have : some dl = some dl0 := by simpa [resolveQos, hD] using hdl
            exact Option.some.inj this
          subst hEq
          refine ⟨Nat.le_of_not_lt hNotShort, ?_, ?_, Nat.le_of_not_lt hNotLat⟩
          · cases hs : ih.bindingQos.supportsDeadline <;> simp_all
          · intro hPull
            cases ha : ih.bindingQos.canReportArrivals <;> simp_all
    | dropNewest =>
      simp only [ho, hNoRpcHistBool, Bool.false_eq_true, ↓reduceIte] at hQos
      cases hdl : (resolveQos d.qos ih.defaults).deadlineNs with
      | none =>
        simp only [hdl] at hQos
        refine ⟨?_, fun dl hD => by simp [resolveQos, hD] at hdl⟩
        intro hPr
        cases hSp : ih.bindingQos.supportsPriority with
        | true => rfl
        | false => simp [hPr, hSp] at hQos
      | some dl0 =>
        simp only [hdl] at hQos
        split at hQos; · cases hQos
        rename_i hNotShort
        split at hQos; · cases hQos
        rename_i hNotPull
        split at hQos; · cases hQos
        rename_i hNotLat
        split at hQos; · cases hQos
        rename_i hSupDl
        refine ⟨?_, ?_⟩
        · intro hPr
          cases hSp : ih.bindingQos.supportsPriority with
          | true => rfl
          | false => simp [hPr, hSp] at hQos
        · intro dl hD
          have hEq : dl = dl0 := by
            have : some dl = some dl0 := by simpa [resolveQos, hD] using hdl
            exact Option.some.inj this
          subst hEq
          refine ⟨Nat.le_of_not_lt hNotShort, ?_, ?_, Nat.le_of_not_lt hNotLat⟩
          · cases hs : ih.bindingQos.supportsDeadline <;> simp_all
          · intro hPull
            cases ha : ih.bindingQos.canReportArrivals <;> simp_all
  have hOvCap :
      ih.capability.policies.contains (resolveQos d.qos ih.defaults).overflow.toCore = true ∧
      (d.route.receivers.length > 1 →
        (resolveQos d.qos ih.defaults).overflow.toCore = .wait →
        ih.capability.atomicFanout = true) := by
    unfold checkSingleDeclaration at hSingle
    cases ho : (resolveQos d.qos ih.defaults).overflow with
    | boundedWait t =>
      cases t with
      | zero => exact absurd ho hNoZero
      | succ k =>
        simp only [ho] at hSingle
        cases ha : applyOverflowToRoute d.route (.boundedWait (k + 1)) with
        | error _ => simp [ha] at hSingle
        | ok rQos =>
          have hRecEq : rQos.receivers = d.route.receivers := by
            unfold applyOverflowToRoute at ha
            by_cases h1 : (d.route.policy == .refuse) = true
            · simp only [h1, ↓reduceIte, Except.ok.injEq] at ha; subst ha; rfl
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ha
              by_cases h2 : (d.route.policy == .atomic ||
                  d.route.policy == (ProfileOverflow.boundedWait (k + 1)).toCore) = true
              · simp only [h2, ↓reduceIte, Except.ok.injEq] at ha; subst ha; rfl
              · simp [h2] at ha
          simp only [ha] at hSingle
          cases hc : checkOverflowCapability rQos ih.capability (.boundedWait (k + 1)) with
          | some _ => simp [hc] at hSingle
          | none =>
            unfold checkOverflowCapability at hc
            simp only [ProfileOverflow.toCore, hRecEq] at hc ⊢
            refine ⟨?_, ?_⟩
            · cases hp : ih.capability.policies.contains .wait <;> simp_all
            · intro hLen _
              cases hf : ih.capability.atomicFanout <;> simp_all
    | dropOldest =>
      simp only [ho] at hSingle
      cases ha : applyOverflowToRoute d.route .dropOldest with
      | error _ => simp [ha] at hSingle
      | ok rQos =>
        simp only [ha] at hSingle
        cases hc : checkOverflowCapability rQos ih.capability .dropOldest with
        | some _ => simp [hc] at hSingle
        | none =>
          unfold checkOverflowCapability at hc
          simp only [ProfileOverflow.toCore] at hc ⊢
          refine ⟨?_, fun _ hW => by cases hW⟩
          cases hp : ih.capability.policies.contains .evict <;> simp_all
    | dropNewest =>
      simp only [ho] at hSingle
      cases ha : applyOverflowToRoute d.route .dropNewest with
      | error _ => simp [ha] at hSingle
      | ok rQos =>
        simp only [ha] at hSingle
        cases hc : checkOverflowCapability rQos ih.capability .dropNewest with
        | some _ => simp [hc] at hSingle
        | none =>
          unfold checkOverflowCapability at hc
          simp only [ProfileOverflow.toCore] at hc ⊢
          refine ⟨?_, fun _ hW => by cases hW⟩
          cases hp : ih.capability.policies.contains .refuse <;> simp_all
  exact ⟨hNoZero, hNoRpcHist, hQosTail.1, hQosTail.2, hOvCap.1, hOvCap.2⟩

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
    let bqOk : BindingQosCapability := {}
    let env : SetupEnvelope :=
      { aggregateH := 1, endpointsS := 1, managerBound := 1,
        ownerRowsReserved := 1, endpointRecordsReserved := 1,
        requestFlagsReserved := 1, returnContextsReserved := 1,
        managerContextsReserved := 1,
        contextStacksBounded := true, controlRecordsBounded := true }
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

private theorem checkSetupEnvelope_none (env : SetupEnvelope)
    (hEnv : checkSetupEnvelope env = none) :
    let (sub, pub, comp) := env.queueBounds.getD (0, 0, 0)
    bankArithmeticOk env.aggregateH env.endpointsS env.managerBound sub pub comp = true ∧
    env.aggregateH ≤ env.ownerRowsReserved ∧
    env.endpointsS ≤ env.endpointRecordsReserved ∧
    env.endpointsS * env.aggregateH ≤ env.requestFlagsReserved ∧
    env.aggregateH ≤ env.returnContextsReserved ∧
    env.managerBound ≤ env.managerContextsReserved ∧
    (env.aggregateH = 0 → env.returnContextsReserved = 0 ∧ env.requestFlagsReserved = 0) := by
  cases hqb : env.queueBounds.getD (0, 0, 0) with
  | mk sub rest =>
    cases rest with
    | mk pub comp =>
      unfold checkSetupEnvelope at hEnv
      rw [hqb] at hEnv
      simp only [] at hEnv ⊢
      by_cases h1 : 2 * env.aggregateH + 1 ≥ u64Limit
      · simp only [h1, ↓reduceIte] at hEnv; cases hEnv
      · simp only [h1, ↓reduceIte] at hEnv
        by_cases h2 : env.endpointsS * env.aggregateH ≥ u64Limit
        · simp only [h2, ↓reduceIte] at hEnv; cases hEnv
        · simp only [h2, ↓reduceIte] at hEnv
          by_cases h3 : (decide (env.aggregateH + env.managerBound ≥ u64Limit) ||
              decide (env.aggregateH + env.endpointsS ≥ u64Limit) ||
              decide (env.returnContextsReserved + env.managerContextsReserved ≥ u64Limit)) = true
          · simp only [h3, ↓reduceIte] at hEnv; cases hEnv
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hEnv
            by_cases h4 : (decide (env.endpointsS * sub ≥ u64Limit) ||
                decide (env.endpointsS * comp ≥ u64Limit)) = true
            · simp only [h4, ↓reduceIte] at hEnv; cases hEnv
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hEnv
              by_cases h5 : (!bankArithmeticOk env.aggregateH env.endpointsS env.managerBound
                  sub pub comp ||
                  ![env.ownerRowsReserved, env.endpointRecordsReserved, env.requestFlagsReserved,
                    env.returnContextsReserved, env.managerContextsReserved].all
                    (· < u64Limit)) = true
              · simp only [h5, ↓reduceIte] at hEnv; cases hEnv
              · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hEnv
                by_cases h6 : (env.aggregateH == 0 && env.returnContextsReserved != 0) = true
                · simp only [h6, ↓reduceIte] at hEnv; cases hEnv
                · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hEnv
                  by_cases h7 : (env.aggregateH == 0 && env.requestFlagsReserved != 0) = true
                  · simp only [h7, ↓reduceIte] at hEnv; cases hEnv
                  · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hEnv
                    by_cases h8 : env.ownerRowsReserved < env.aggregateH
                    · simp only [h8, ↓reduceIte] at hEnv; cases hEnv
                    · simp only [h8, ↓reduceIte] at hEnv
                      by_cases h9 : env.endpointRecordsReserved < env.endpointsS
                      · simp only [h9, ↓reduceIte] at hEnv; cases hEnv
                      · simp only [h9, ↓reduceIte] at hEnv
                        by_cases h10 : env.requestFlagsReserved < env.endpointsS * env.aggregateH
                        · simp only [h10, ↓reduceIte] at hEnv; cases hEnv
                        · simp only [h10, ↓reduceIte] at hEnv
                          by_cases h11 : env.returnContextsReserved < env.aggregateH
                          · simp only [h11, ↓reduceIte] at hEnv; cases hEnv
                          · simp only [h11, ↓reduceIte] at hEnv
                            by_cases h12 : env.managerContextsReserved < env.managerBound
                            · simp only [h12, ↓reduceIte] at hEnv; cases hEnv
                            · have hArith : bankArithmeticOk env.aggregateH env.endpointsS
                                  env.managerBound sub pub comp = true := by
                                cases hb : bankArithmeticOk env.aggregateH env.endpointsS
                                    env.managerBound sub pub comp with
                                | true => rfl
                                | false => simp [hb] at h5
                              refine ⟨hArith, Nat.le_of_not_lt h8, Nat.le_of_not_lt h9,
                                Nat.le_of_not_lt h10, Nat.le_of_not_lt h11,
                                Nat.le_of_not_lt h12, ?_⟩
                              intro hZero
                              constructor
                              · exact Decidable.byContradiction fun hNe =>
                                  h6 (by simp [hZero, bne_iff_ne.mpr hNe])
                              · exact Decidable.byContradiction fun hNe =>
                                  h7 (by simp [hZero, bne_iff_ne.mpr hNe])

/-- R05 soundness theorem: every admitted `IntegratedSetupHandle` satisfies the shared
64-bit `bankArithmeticOk` check (matching `ReturnBank.fitsBank`), split return/manager
context reservations, and exact zero-`H` absence of return contexts and request flags. -/
theorem admitted_envelope_fits (ih : IntegratedSetupHandle) :
    let e := ih.envelope
    let (sub, pub, comp) := e.queueBounds.getD (0, 0, 0)
    bankArithmeticOk e.aggregateH e.endpointsS e.managerBound sub pub comp = true ∧
    e.aggregateH ≤ e.ownerRowsReserved ∧
    e.endpointsS ≤ e.endpointRecordsReserved ∧
    e.endpointsS * e.aggregateH ≤ e.requestFlagsReserved ∧
    e.aggregateH ≤ e.returnContextsReserved ∧
    e.managerBound ≤ e.managerContextsReserved ∧
    (e.aggregateH = 0 → e.returnContextsReserved = 0 ∧ e.requestFlagsReserved = 0) :=
  checkSetupEnvelope_none ih.envelope (integrated_setup_requires_all_obligations ih).2.2.1

/-- R05 regressions: reject `wideEnv` (`H = 2^32, S = 2H + 1`) and producer-word overflow
(`H = 2^63, S = 1`) independently as named arithmetic overflows; reject forbidden request
flags and spare return contexts at `H = 0`; accept the manager-only zero-`H` envelope and
the representable 64-bit boundary control (`H = 2^63 - 1, S = 1, M = 1`). -/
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
    checkSetupEnvelope boundaryOkEnv = none := by
  decide +kernel

/-- Completing a Zero-Copy ticket emits one actor-specific event and cannot be repeated
for the same ticket. -/
theorem completion_unique_per_ticket (h : Handle) (tp tp' : TrackedPool) (t : Ticket)
    (ok : completeTracked h tp t = some tp') :
    (∃ rec, tp'.completions = ⟨t, t.receiver, rec⟩ :: tp.completions) ∧
    completeTracked h tp' t = none := by
  unfold completeTracked at ok
  simp only [Bind.bind, Option.bind, guard, pure] at ok
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  cases hClean : cleanup tp.pool.port t with
  | none => simp [hClean] at ok
  | some p' =>
    simp only [hClean] at ok
    cases ok
    refine ⟨⟨decide ((UPProtocol.Transport.ZeroCopy.reconcile tp.pool p').returns >
      tp.pool.returns), rfl⟩, ?_⟩
    simp [completeTracked, guard]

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
      (q.completions.map fun e => (e.actor, e.reclaimedPhysical), q.pool.returns)) =
      some ([(1, true), (0, false)], 1) := by
  decide +kernel

end UPProtocol.Profile.Transport.Routes
