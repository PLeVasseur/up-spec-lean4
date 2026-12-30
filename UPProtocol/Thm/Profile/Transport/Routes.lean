import UPProtocol.Spec.Transport.Adapter
import UPProtocol.Spec.Transport.Owned
import UPProtocol.Thm.Transport.ZeroCopy
import UPProtocol.Thm.Profile.Transport.LoLa
import UPProtocol.Thm.Execution.Streamer
import UPProtocol.Thm.Execution.Rpc

/-!
# Profile Transport route minima, single-call reads, QoS composition and Zero-Copy completions

Proves directional minimum enforcement (unstated serialized wire minimum defaults to 0,
bidirectional routes check both send and receive minima, numeric binding floors, directional
and protected-response witnesses, profile encoder floor enforcement, normalized payload/role/extent
consistency across setup and runtime predicates), ordered single-invocation typed
reads agreeing with neutral `readFrame` on the decoding branch (including instrumented
single-call count proofs connected to admitted profile handles), multi-route QoS and endpoint capability
checks, 64-bit setup-envelope obligations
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
* `receivable_of_valid`, `fieldsFor_of_send`, `zero_ttl_request_receivable`,
  `zero_ttl_read_never_decodes`, `zero_ttl_request_receive_order`
* `readFrameObserved_read_eq_readFrame`, `readFrameObservedM_id_eq`,
  `readFrameObservedM_count_matches`, `pp1_variants_single_decoder_call`,
  `r06_readFrameObservedM_r02_instances`, `mismatch_distinct_from_absence`
* `checkRouteQos_refuses_zero_wait_timeout`, `checkRouteQos_refuses_short_deadline`,
  `checkRouteQos_refuses_pull_no_arrivals`, `checkRouteQos_refuses_deadline_below_latency`,
  `checkRouteQos_refuses_rpc_history`, `checkDeclarationConflicts_reliability_order_independent`,
  `checkDeclarationConflicts_overflow_conflict`, `checkSetupEnvelope_refuses_shortfalls`,
  `integrated_setup_requires_all_obligations`, `integrated_qos_sound`,
  `r01_qos_regressions`, `admitted_envelope_fits`, `r05_envelope_arithmetic_and_zero_h`
* `integrated_receiver_coverage`, `zero_budget_subscriber_regression`,
  `integrated_overflow_agreement`, `integrated_publication_agreement`, `fanout_policy_regression`,
  `native_preflight_projection`, `native_agreement_regression`
* `receive_route_refusal`, `descriptor_visits`, `receive_metadata_of_write`,
  `single_pass_transfer_regression`
* Body pin and API alias, not behavioural theorems: `metadata_single_decision` (restates
  the body of `checkDecodedFor`) and `physical_to_typed_metadata` (returns its premise)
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
    (hAlign : r.alignment = align)
    (hNoZero : c.zeroLength = false) :
    prepareProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    admitProfileRoute dir r c = none := by
  have hMin : ∀ n, normalizePayload dir r none none none = .ok n →
      failedSpecMinimum dir n.route c n.spec none = some 0 := by
    intro n hn
    simp [normalizePayload, hAlign, hNat, hExt, pure, Except.pure] at hn
    subst n
    cases dir <;> simp [failedSpecMinimum, effectiveRoute, PayloadSpec.wellFormed,
      PayloadSpec.requiredBound, PayloadSpec.receiveMin, PayloadSpec.sendMin,
      effectiveBindingMin, receiveMinimum, sendMinimum, Direction.hasReceiver,
      Direction.hasSender, hNat, hNoZero]
  refine ⟨?_, ?_, ?_⟩
  · cases dir <;> simp [prepareProfile, normalizePayload, hNat, hExt, hAlign, pure, Except.pure,
      failedSpecMinimum, effectiveRoute, PayloadSpec.wellFormed, PayloadSpec.requiredBound,
      PayloadSpec.receiveMin, PayloadSpec.sendMin, effectiveBindingMin, receiveMinimum,
      sendMinimum, Direction.hasReceiver, Direction.hasSender, hNoZero]
  · cases dir <;> simp [setupProfile, normalizePayload, hNat, hExt, hAlign, pure, Except.pure,
      failedSpecMinimum, effectiveRoute, PayloadSpec.wellFormed, PayloadSpec.requiredBound,
      PayloadSpec.receiveMin, PayloadSpec.sendMin, effectiveBindingMin, receiveMinimum,
      sendMinimum, Direction.hasReceiver, Direction.hasSender, hNoZero]
  · unfold admitProfileRoute admitPayload
    split
    · rfl
    · rename_i n hn
      simp [hMin n hn]

/-- A serialized send-only route can declare an arbitrary positive sender minimum
`n ≥ 1`; a route whose `maxBytes < n` is rejected with `.receiveMinimum n`. -/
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

/-- Every `ProfileHandle` carries dependent evidence equating `core.route` to its
normalized effective route. -/
theorem profile_handle_route_eq (ph : ProfileHandle) :
    ph.core.route = effectiveRouteForSpec ph.direction ph.declared ph.payload.spec ph.senderMin :=
  ph.routeEq.trans ph.admitted.2.2.2.1

/-- The merged spec's send floor, metadata minimum and encoder floor agree on every handle. -/
theorem profile_floor_canonical (ph : ProfileHandle) :
    ph.sendFloor = ph.payload.spec.sendMin ∧
    normalizePayload ph.direction ph.declared ph.outerMin ph.inputSpec ph.role = .ok ph.payload ∧
    failedSpecMinimum ph.direction ph.core.route ph.core.capability ph.payload.spec
      ph.bindingMin = none := by
  unfold ProfileHandle.sendFloor
  rw [ph.routeEq]
  obtain ⟨_, norm, minOk, _, floor⟩ := ph.admitted
  refine ⟨floor, ?_, minOk⟩
  cases hn : normalizePayload ph.direction ph.declared ph.outerMin ph.inputSpec ph.role <;>
    simp [hn, Except.toOption] at norm ⊢
  exact norm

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
for serialized, plain native, zero-size native, and protected single-extent topic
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
    rw [profile_handle_route_eq ph]
    exact effectiveRouteForSpec_src_sink ph.direction ph.declared ph.payload.spec ph.senderMin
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

/-- Serialized compatibility (check 4 only) accepts a present empty payload even when
`r.zeroLength = false`. Fields, format, presence and filters are separate checks. -/
theorem serialized_receive_accepts_empty (r : Route) (d : Decoded)
    (hSer : r.wire = .serialized) (hExt : r.extents = none)
    (hWire : d.wire = some .serialized) (hFam : d.family = some r.family)
    (hLay : d.layout = some r.metadataLayout) (hPres : d.present = some true) :
    compatible r d 0 = true := by
  simp [compatible, compatibleFor, routeMinimum, Route.effectiveExtents, Extents.admits,
    wireMinimum, receiveMinimum, Direction.hasReceiver, hSer, hExt, hWire, hFam, hLay, hPres]

/-- With the other four checks established, a present empty serialized receive passes
the complete metadata admission check. In particular, `fields` requires the identifier. -/
theorem serialized_empty_metadata_admitted (r : Route) (d : Decoded)
    (ser : r.wire = .serialized) (ext : r.extents = none)
    (wire : d.wire = some .serialized) (fam : d.family = some r.family)
    (lay : d.layout = some r.metadataLayout) (pres : d.present = some true)
    (fmt : formatMatches r d = true) (valid : fieldsFor .receive d = true)
    (src : d.attributes.source = r.source) (dst : d.attributes.sink = r.sink) :
    checkDecodedFor .receive r d 0 = .ok d := by
  have compat := serialized_receive_accepts_empty r d ser ext wire fam lay pres
  have desc : descriptorsMatch r d = true := by
    simp only [compatible, compatibleFor, Bool.and_eq_true] at compat
    simp [descriptorsMatch, foldDescriptors, compat.1.1.1.1.1, compat.1.1.1.1.2, compat.1.1.1.2]
  simp only [checkDecodedFor, fmt, valid, src, dst]
  simp [desc]

/-- On the decoding branch the neutral read projection agrees with transport. Earlier
profile exits, notably a failed response, deliberately have their own result. -/
theorem readFrameObserved_read_eq_readFrame (ph : ProfileHandle) (m : Message)
    (dec : Decoder) (ev : ReadEvidence) (ready : readGate ph m ev = none)
    (acc : ph.core.route.accepts m = true) (pres : m.payload.isNone = false)
    (enc : m.encoding = some ph.core.route.encoding) :
    (readFrameObserved ph m true dec ev).read = readFrame ph.core m true dec := by
  unfold readFrameObserved readFrameObservedM readFrame
  rw [ready]
  simp [acc, pres, enc, Bind.bind, pure]
  cases dec m.bytes <;> simp [decodedRead, enc]

/-- Pure reads specialize the effectful read without repeating any admission checks. -/
theorem readFrameObservedM_id_eq (ph : ProfileHandle) (m : Message) (typed : Bool)
    (dec : Decoder) (ev : ReadEvidence) :
    _root_.Id.run (readFrameObservedM (μ := _root_.Id) ph m typed dec ev) =
      readFrameObserved ph m typed dec ev := rfl

/-- Instrumenting the decoder counts all calls, including zero on every early exit. -/
theorem readFrameObservedM_count_matches (ph : ProfileHandle) (m : Message) (typed : Bool)
    (raw : Decoder) (ev : ReadEvidence) :
    let counted : Bytes → StateM Nat (Except CodecFailure Bytes) :=
      fun bs => do modify (· + 1); pure (raw bs)
    let (obs, count) := (readFrameObservedM ph m typed counted ev).run 0
    obs = readFrameObserved ph m typed raw ev ∧ count = obs.read.calls := by
  dsimp only
  unfold readFrameObserved readFrameObservedM
  cases typed
  · cases (ph.direction.hasReceiver && ph.core.route.accepts m) <;> exact ⟨rfl, rfl⟩
  · cases readGate ph m ev with
    | none =>
      simp only [Bind.bind, StateT.bind, StateT.run, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, StateT.pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases raw m.bytes <;> exact ⟨trivial, rfl⟩
    | some stop => exact ⟨rfl, rfl⟩

/-- Prior refusals preserve the exact first cause without invoking the decoder. -/
theorem typed_early_exit (ph : ProfileHandle) (m : Message) (ev : ReadEvidence)
    (why : ReadEvent) (code : UCode) (dec : Bytes → StateM Nat (Except CodecFailure Bytes))
    (stop : readGate ph m ev = some (skipped why code)) (n : Nat) :
    (readFrameObservedM ph m true dec ev).run n = (earlyRead (skipped why code), n) := by
  unfold readFrameObservedM
  rw [stop]
  rfl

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

/-- Encoding mismatch and payload absence emit distinct `ReadEvent` causes even though both
skip decoding. -/
theorem mismatch_distinct_from_absence (ph : ProfileHandle) (m1 m2 : Message) (dec : Decoder)
    (e1 e2 : ReadEvidence)
    (mis : readGate ph m1 e1 = some (skipped (.encodingMismatch ph.core.route.encoding
      m1.encoding)))
    (abs : readGate ph m2 e2 = some (skipped .payloadAbsent)) :
    (readFrameObserved ph m1 true dec e1).event ≠ (readFrameObserved ph m2 true dec e2).event ∧
    (readFrameObserved ph m1 true dec e1).read.calls = 0 ∧
    (readFrameObserved ph m2 true dec e2).read.calls = 0 := by
  unfold readFrameObserved readFrameObservedM
  rw [mis, abs]
  exact ⟨(by intro h; cases h), rfl, rfl⟩

/-- `checkRouteQos` refuses a wait overflow policy with a zero timeout (explicit or via
documented defaults), naming the route and `.zeroWaitTimeout`
(`req~ssr-qos-invalid-zero-wait-timeout~1`). -/
theorem checkRouteQos_refuses_zero_wait_timeout (d : RouteDeclaration)
    (bq : BindingQosCapability) (defaults : QosDefaults := {})
    (prior : checkDetector [d] d.route.number = none)
    (hZero : (resolveQos d.qos defaults).overflow = .boundedWait 0) :
    checkRouteQos d bq defaults = some ⟨d.route.number, .invalidArgument, .zeroWaitTimeout⟩ := by
  simp [checkRouteQos, checkEndpoint, prior, checkTiming, hZero]

/-- `checkRouteQos` refuses history on an RPC route (`req~ssr-qos-invalid-rpc-history~1`). -/
theorem checkRouteQos_refuses_rpc_history (d : RouteDeclaration) (bq : BindingQosCapability)
    (defaults : QosDefaults := {})
    (prior : checkDetector [d] d.route.number = none)
    (hNoZero : (resolveQos d.qos defaults).overflow ≠ .boundedWait 0)
    (hRpc : d.qos.role.isRpc = true) (hHist : d.qos.history.isSome = true) :
    checkRouteQos d bq defaults = some ⟨d.route.number, .invalidArgument, .rpcHistory⟩ := by
  simp only [checkRouteQos, checkEndpoint, prior, Option.orElse_none]
  unfold checkTiming
  cases ho : (resolveQos d.qos defaults).overflow with
  | dropOldest => simp [hRpc, hHist]
  | dropNewest | atomicRefusal => simp [hRpc, hHist]
  | boundedWait t =>
    cases t with
    | zero => exact absurd ho hNoZero
    | succ _ => simp [hRpc, hHist]

/-- `checkRouteQos` refuses a deadline under `1024` ns
(`req~ssr-qos-invalid-short-deadline~1`). -/
theorem checkRouteQos_refuses_short_deadline (d : RouteDeclaration)
    (bq : BindingQosCapability) (dl : Nat) (defaults : QosDefaults := {})
    (prior : checkDetector [d] d.route.number = none)
    (hNoZero : (resolveQos d.qos defaults).overflow ≠ .boundedWait 0)
    (hNoRpcHist : (d.qos.role.isRpc && d.qos.history.isSome) = false)
    (hDl : d.qos.deadlineNs = some dl) (hShort : dl < minDeadlineNs) :
    checkRouteQos d bq defaults =
      some ⟨d.route.number, .invalidArgument, .shortDeadline dl⟩ := by
  simp only [checkRouteQos, checkEndpoint, prior, Option.orElse_none]
  unfold checkTiming
  have hEffDl : (resolveQos d.qos defaults).deadlineNs = some dl := by
    simp [resolveQos, hDl]
  cases ho : (resolveQos d.qos defaults).overflow with
  | dropOldest => simp [hNoRpcHist, hEffDl, hShort]
  | dropNewest | atomicRefusal => simp [hNoRpcHist, hEffDl, hShort]
  | boundedWait t =>
    cases t with
    | zero => exact absurd ho hNoZero
    | succ _ => simp [hNoRpcHist, hEffDl, hShort]

/-- `checkRouteQos` refuses a deadline on a pull route whose binding cannot report arrivals
(`req~ssr-qos-invalid-pull-no-arrivals~1`). -/
theorem checkRouteQos_refuses_pull_no_arrivals (d : RouteDeclaration)
    (bq : BindingQosCapability) (dl : Nat) (defaults : QosDefaults := {})
    (prior : checkDetector [d] d.route.number = none)
    (hNoZero : (resolveQos d.qos defaults).overflow ≠ .boundedWait 0)
    (hNoRpcHist : (d.qos.role.isRpc && d.qos.history.isSome) = false)
    (hDl : d.qos.deadlineNs = some dl) (hLong : minDeadlineNs ≤ dl)
    (hPull : d.route.delivery = .pull) (hNoArr : bq.canReportArrivals = false) :
    checkRouteQos d bq defaults = some ⟨d.route.number, .invalidArgument, .pullNoArrivals⟩ := by
  have hNotShort : ¬ (dl < minDeadlineNs) := Nat.not_lt.mpr hLong
  have hEffDl : (resolveQos d.qos defaults).deadlineNs = some dl := by
    simp [resolveQos, hDl]
  simp only [checkRouteQos, checkEndpoint, prior, Option.orElse_none]
  unfold checkTiming
  cases ho : (resolveQos d.qos defaults).overflow with
  | dropOldest => simp [hNoRpcHist, hEffDl, hNotShort, hPull, hNoArr]
  | dropNewest | atomicRefusal => simp [hNoRpcHist, hEffDl, hNotShort, hPull, hNoArr]
  | boundedWait t =>
    cases t with
    | zero => exact absurd ho hNoZero
    | succ _ => simp [hNoRpcHist, hEffDl, hNotShort, hPull, hNoArr]

/-- `checkRouteQos` refuses a deadline shorter than the binding's declared arrival latency
(`req~ssr-qos-invalid-below-arrival-latency~1`). -/
theorem checkRouteQos_refuses_deadline_below_latency (d : RouteDeclaration)
    (bq : BindingQosCapability) (dl : Nat) (defaults : QosDefaults := {})
    (prior : checkDetector [d] d.route.number = none)
    (hNoZero : (resolveQos d.qos defaults).overflow ≠ .boundedWait 0)
    (hNoRpcHist : (d.qos.role.isRpc && d.qos.history.isSome) = false)
    (hDl : d.qos.deadlineNs = some dl) (hLong : minDeadlineNs ≤ dl)
    (hArr : bq.canReportArrivals = true) (hBelow : dl < bq.arrivalLatencyNs) :
    checkRouteQos d bq defaults =
      some ⟨d.route.number, .invalidArgument, .deadlineBelowLatency dl bq.arrivalLatencyNs⟩ := by
  have hNotShort : ¬ (dl < minDeadlineNs) := Nat.not_lt.mpr hLong
  have hEffDl : (resolveQos d.qos defaults).deadlineNs = some dl := by
    simp [resolveQos, hDl]
  simp only [checkRouteQos, checkEndpoint, prior, Option.orElse_none]
  unfold checkTiming
  cases ho : (resolveQos d.qos defaults).overflow with
  | dropOldest => simp [hNoRpcHist, hEffDl, hNotShort, hArr, hBelow]
  | dropNewest | atomicRefusal => simp [hNoRpcHist, hEffDl, hNotShort, hArr, hBelow]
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

/-- One uniform receiver with six independent return endpoints. -/
private def receiver6 : SetupEnvelope :=
  { aggregateH := 2, activeEndpoints := 2, extraEndpoints := 4, endpointsS := 6,
    managerBound := 6, ownerRowsReserved := 2, endpointRecordsReserved := 6,
    requestFlagsReserved := 12, returnContextsReserved := 2, managerContextsReserved := 6,
    queueBounds := some (4, 8, 8), subStorage := 24, retStorage := 48,
    contextStacksBounded := true, controlRecordsBounded := true }

private theorem orNone {α : Type} (a : Option α) (b : Unit → Option α) :
    a.orElse b = none ↔ a = none ∧ b () = none := by
  cases a <;> simp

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

/-- Integrated admission checks every stored endpoint, all detector peers and all resources. -/
theorem integrated_plan (ih : IntegratedSetupHandle) :
    (∀ d ∈ ih.plan.map Prepared.input,
      checkDetector (ih.plan.map Prepared.input) d.route.number = none) ∧
    (∀ p ∈ ih.plan,
      checkEndpoint p.input ih.bindingQos p.qos = none ∧
      checkPrepared p ih.capability ih.bindingMin = none ∧
      checkCoverage p.input ih.envelope = none) ∧
    checkPlanConflicts ih.plan = none ∧ checkSetupEnvelope ih.envelope = none ∧
    checkExternalEvidence ih.external = none := by
  simpa [checkPlan] using ih.admitted

/-- The stored plan covers the exact input list, including direction and endpoint identity. -/
theorem integrated_setup_requires_all_obligations (ih : IntegratedSetupHandle) :
    (∀ d ∈ ih.declarations,
      checkRouteQos d ih.bindingQos ih.defaults = none ∧
      checkSingleDeclaration d ih.capability ih.bindingMin ih.defaults = none) ∧
    checkDeclarationConflicts ih.declarations ih.defaults = none ∧
    checkSetupEnvelope ih.envelope = none ∧
    checkExternalEvidence ih.external = none := by
  obtain ⟨_, each, pairs, env, ext⟩ := integrated_plan ih
  rw [ih.prepared] at each pairs
  refine ⟨?_, pairs, env, ext⟩
  intro d hd
  have hp := each _ (List.mem_map_of_mem (f := (prepareDeclaration · ih.defaults)) hd)
  exact ⟨hp.1, hp.2.1⟩

private theorem conflict_go_pairwise (xs : List Prepared) (ok : checkPlanConflicts xs = none) :
    ∀ a ∈ xs, ∀ b ∈ xs, a.input.route.number = b.input.route.number →
      a.qos.reliability = b.qos.reliability ∧ a.qos.overflow = b.qos.overflow ∧
      a.qos.history = b.qos.history ∧ a.form = b.form := by
  induction xs with
  | nil => simp
  | cons d rest ih =>
    rw [checkPlanConflicts] at ok
    split at ok; · contradiction
    rename_i hr
    split at ok; · contradiction
    rename_i ho
    split at ok; · contradiction
    rename_i hh
    split at ok; · contradiction
    rename_i hf
    have head : ∀ a ∈ rest, a.input.route.number = d.input.route.number →
        a.qos.reliability = d.qos.reliability ∧ a.qos.overflow = d.qos.overflow ∧
        a.qos.history = d.qos.history ∧ a.form = d.form := by
      intro a ha hn
      have hmem : a ∈ rest.filter (fun o => o.input.route.number == d.input.route.number) :=
        List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr hn⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply Decidable.byContradiction
        intro ne
        exact hr (List.any_eq_true.mpr ⟨a, hmem, bne_iff_ne.mpr ne⟩)
      · apply Decidable.byContradiction
        intro ne
        have diff : a.overflowKey ≠ d.overflowKey := fun eq => ne (congrArg Prod.fst eq)
        exact ho (List.any_eq_true.mpr ⟨a, hmem, bne_iff_ne.mpr diff⟩)
      · apply Decidable.byContradiction
        intro ne
        exact hh (List.any_eq_true.mpr ⟨a, hmem, bne_iff_ne.mpr ne⟩)
      · apply Decidable.byContradiction
        intro ne
        exact hf (List.any_eq_true.mpr ⟨a, hmem, bne_iff_ne.mpr ne⟩)
    intro a ha b hb hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨a, b, c, d⟩ := head _ hb' hn.symm
      exact ⟨a.symm, b.symm, c.symm, d.symm⟩
    · exact head _ ha' hn
    · exact ih ok _ ha' _ hb' hn

/-- Each operational route is present, admitted by the core, and implements the requested
policy exactly, with binding and fanout support. -/
theorem integrated_operational (ih : IntegratedSetupHandle) (p : Prepared) (hp : p ∈ ih.plan) :
    ∃ n, p.payload = .ok n ∧ setup n.route ih.capability = none ∧
      failedSpecMinimum p.input.direction n.route ih.capability n.spec ih.bindingMin = none ∧
      overflowAdmissible n.route ih.capability = true ∧
      overflowAdmissible { n.route with policy := p.qos.overflow.toCore } ih.capability = true ∧
      n.route.policy.evictsOnFull = p.qos.overflow.toCore.evictsOnFull ∧
      n.route.policy = p.qos.overflow.toCore := by
  have h := ((integrated_plan ih).2.1 p hp).2.1
  unfold checkPrepared at h
  cases hres : p.payload with
  | error diag => simp [hres] at h
  | ok n =>
    simp only [hres, orNone] at h
    obtain ⟨hov, hs⟩ := h
    simp only [checkOverflowCapability] at hov
    split at hov
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      split at hs
      · contradiction
      · rename_i hm
        simp at hs
        refine ⟨n, rfl, hs, hm, hok.1, ?_, congrArg Overflow.evictsOnFull hok.2, hok.2⟩
        rw [← hok.2]
        exact hok.1
    · contradiction

/-- A common route number fixes the entire policy used by publication, including
the distinction between per-receiver refusal and an atomic refusal extension. -/
theorem integrated_overflow_agreement (ih : IntegratedSetupHandle)
    (a b : Prepared) (ha : a ∈ ih.plan) (hb : b ∈ ih.plan)
    (same : a.input.route.number = b.input.route.number)
    (x y : NormalizedPayload) (hx : a.payload = .ok x) (hy : b.payload = .ok y) :
    a.qos.overflow = b.qos.overflow ∧ x.route.policy = y.route.policy := by
  have eq := (conflict_go_pairwise ih.plan (integrated_plan ih).2.2.1 a ha b hb same).2.1
  obtain ⟨_, axPayload, _, _, _, _, _, ap⟩ := integrated_operational ih a ha
  obtain ⟨_, byPayload, _, _, _, _, _, bp⟩ := integrated_operational ih b hb
  obtain rfl := Except.ok.inj (hx.symm.trans axPayload)
  obtain rfl := Except.ok.inj (hy.symm.trans byPayload)
  exact ⟨eq, ap.trans ((congrArg ProfileOverflow.toCore eq).trans bp.symm)⟩

/-- With the same receiver set and local depth, a common admitted route gives
the same publication, including exposed receivers, status and final queues. -/
theorem integrated_publication_agreement (ih : IntegratedSetupHandle)
    (a b : Prepared) (ha : a ∈ ih.plan) (hb : b ∈ ih.plan)
    (same : a.input.route.number = b.input.route.number)
    (x y : NormalizedPayload) (hx : a.payload = .ok x) (hy : b.payload = .ok y)
    (key : x.route.number = y.route.number) (depth : x.route.depth = y.route.depth)
    (receivers : x.route.receivers = y.route.receivers) (s : Port) (k : Key) (signal : Signal) :
    publish x.route s k signal = publish y.route s k signal := by
  have policy := (integrated_overflow_agreement ih a b ha hb same x y hx hy).2
  simp only [publish, plan, enqueue, droppedOnEnqueue, key, depth, receivers, policy]
  rfl

private theorem prepared_receivers (d : RouteDeclaration) (defaults : QosDefaults)
    (n : NormalizedPayload) (hn : (prepareDeclaration d defaults).payload = .ok n) :
    n.route.receivers = d.route.receivers := by
  simp only [prepareDeclaration, Bind.bind, Except.bind] at hn
  split at hn; · contradiction
  split at hn; · contradiction
  split at hn; · contradiction
  rename_i r hr
  have same : r.receivers = d.route.receivers := by
    simp only [applyOverflowToRoute] at hr
    split at hr; · cases hr; rfl
    split at hr; · cases hr; rfl
    contradiction
  rw [← same]
  simp only [normalizePayload, Bind.bind, Except.bind, pure, Except.pure] at hn
  repeat' first | contradiction | split at hn
  all_goals
    cases hn
    simp only [effectiveRouteForSpec, effectiveRoute]
    repeat' first | rfl | split

/-- Every effective timing and service setting is supported. Same-route declarations
agree on reliability, timeout, history and normalized form independently of order. -/
theorem integrated_qos_sound (ih : IntegratedSetupHandle) :
    (∀ d ∈ ih.declarations,
      let eff := resolveQos d.qos ih.defaults
      checkDetector [d] d.route.number = none ∧
      eff.overflow ≠ .boundedWait 0 ∧
      (d.qos.role.isRpc = true → d.qos.history = none) ∧
      (eff.priorityRequired = true → ih.bindingQos.supportsPriority = true) ∧
      (∀ dl, d.qos.deadlineNs = some dl →
        minDeadlineNs ≤ dl ∧ ih.bindingQos.supportsDeadline = true ∧
        (d.route.delivery = .pull → ih.bindingQos.canReportArrivals = true) ∧
        ih.bindingQos.arrivalLatencyNs ≤ dl) ∧
      ih.bindingQos.reliabilities.contains eff.reliability = true ∧
      eff.history.getD 0 ≤ ih.bindingQos.maxHistory ∧
      ih.capability.policies.contains eff.overflow.toCore = true ∧
      (d.route.receivers.length > 1 → eff.overflow.toCore = .wait →
        ih.capability.atomicFanout = true)) ∧
    (∀ a ∈ ih.plan, ∀ b ∈ ih.plan, a.input.route.number = b.input.route.number →
      a.qos.reliability = b.qos.reliability ∧ a.qos.overflow = b.qos.overflow ∧
      a.qos.history = b.qos.history ∧ a.form = b.form) := by
  refine ⟨?_, conflict_go_pairwise ih.plan (integrated_plan ih).2.2.1⟩
  intro d hd
  have hq := ((integrated_setup_requires_all_obligations ih).1 d hd).1
  simp only [checkRouteQos, checkEndpoint, orNone] at hq
  obtain ⟨hdet, ht, hs⟩ := hq
  unfold checkService at hs
  split at hs; · contradiction
  rename_i rel
  split at hs; · contradiction
  rename_i hist
  simp at rel
  have hp : prepareDeclaration d ih.defaults ∈ ih.plan := by
    rw [ih.prepared]
    exact List.mem_map_of_mem hd
  obtain ⟨n, hn, _, _, _, hc, _⟩ := integrated_operational ih _ hp
  have recEq : n.route.receivers = d.route.receivers := by
    exact prepared_receivers d ih.defaults n hn
  change overflowAdmissible
    { n.route with policy := (resolveQos d.qos ih.defaults).overflow.toCore }
    ih.capability = true at hc
  simp only [overflowAdmissible, recEq, Bool.and_eq_true] at hc
  have fan : d.route.receivers.length > 1 → (resolveQos d.qos ih.defaults).overflow.toCore =
      .wait → ih.capability.atomicFanout = true := by
    intro many wait
    simpa [many, wait, Overflow.requiresAtomicFanout] using hc.2
  refine ⟨hdet, ?_, ?_, ?_, ?_, List.contains_iff_mem.mpr rel, Nat.le_of_not_lt hist, hc.1, fan⟩
  · intro h
    simp [checkTiming, h] at ht
  · intro rpc
    simp only [checkTiming] at ht
    split at ht; · contradiction
    split at ht; · contradiction
    rename_i noHist
    simpa [rpc] using noHist
  · intro required
    simp only [checkTiming] at ht
    split at ht; · contradiction
    split at ht; · contradiction
    cases h : ih.bindingQos.supportsPriority with
    | true => rfl
    | false =>
      simp [required, h] at ht
      repeat' first | contradiction | split at ht
  · intro dl deadline
    have hdl : (resolveQos d.qos ih.defaults).deadlineNs = some dl := deadline
    simp only [checkTiming] at ht
    split at ht; · contradiction
    split at ht; · contradiction
    rw [hdl] at ht
    simp only [] at ht
    split at ht; · contradiction
    rename_i short
    split at ht; · contradiction
    rename_i pull
    split at ht; · contradiction
    rename_i lat
    split at ht; · contradiction
    rename_i support
    simp at support pull
    exact ⟨Nat.le_of_not_lt short, support, pull, Nat.le_of_not_lt lat⟩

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

private theorem checkSetupEnvelope_tail (env : ReceiverEnvelope) (sub pub comp : Nat)
    (h5 : ¬(!bankArithmeticOk env.aggregateH env.endpointsS env.managerBound sub pub comp ||
      ![env.ownerRowsReserved, env.endpointRecordsReserved, env.requestFlagsReserved,
        env.returnContextsReserved, env.managerContextsReserved].all (· < u64Limit)) = true)
    (h6 : ¬(env.aggregateH == 0 && env.returnContextsReserved != 0) = true)
    (h7 : ¬(env.aggregateH == 0 && env.requestFlagsReserved != 0) = true)
    (h8 : env.aggregateH ≤ env.ownerRowsReserved)
    (h9 : env.endpointsS ≤ env.endpointRecordsReserved)
    (h10 : env.endpointsS * env.aggregateH ≤ env.requestFlagsReserved)
    (h11 : env.aggregateH ≤ env.returnContextsReserved)
    (hM : ¬(env.endpointsS != 0 && env.managerBound == 0) = true)
    (h12 : env.managerBound ≤ env.managerContextsReserved) :
    bankArithmeticOk env.aggregateH env.endpointsS env.managerBound sub pub comp = true ∧
    env.aggregateH ≤ env.ownerRowsReserved ∧
    env.endpointsS ≤ env.endpointRecordsReserved ∧
    env.endpointsS * env.aggregateH ≤ env.requestFlagsReserved ∧
    env.aggregateH ≤ env.returnContextsReserved ∧
    env.managerBound ≤ env.managerContextsReserved ∧
    (env.aggregateH = 0 → env.returnContextsReserved = 0 ∧ env.requestFlagsReserved = 0) ∧
    (env.endpointsS ≠ 0 → 0 < env.managerBound) := by
  have hArith : bankArithmeticOk env.aggregateH env.endpointsS
      env.managerBound sub pub comp = true := by
    cases hb : bankArithmeticOk env.aggregateH env.endpointsS env.managerBound sub pub comp with
    | true => rfl
    | false => simp [hb] at h5
  refine ⟨hArith, h8, h9, h10, h11, h12, ?_, ?_⟩
  · intro hZero
    constructor
    · exact Decidable.byContradiction fun hNe => h6 (by simp [hZero, bne_iff_ne.mpr hNe])
    · exact Decidable.byContradiction fun hNe => h7 (by simp [hZero, bne_iff_ne.mpr hNe])
  · intro slots
    exact Nat.pos_of_ne_zero fun zero => hM (by simp [slots, zero])

private theorem checkSetupEnvelope_none (env : ReceiverEnvelope)
    (hEnv : checkReservations env = none) :
    let (sub, pub, comp) := env.queueBounds.getD (0, 0, 0)
    bankArithmeticOk env.aggregateH env.endpointsS env.managerBound sub pub comp = true ∧
    env.aggregateH ≤ env.ownerRowsReserved ∧
    env.endpointsS ≤ env.endpointRecordsReserved ∧
    env.endpointsS * env.aggregateH ≤ env.requestFlagsReserved ∧
    env.aggregateH ≤ env.returnContextsReserved ∧
    env.managerBound ≤ env.managerContextsReserved ∧
    (env.aggregateH = 0 → env.returnContextsReserved = 0 ∧ env.requestFlagsReserved = 0) ∧
    (env.endpointsS ≠ 0 → 0 < env.managerBound) := by
  cases hqb : env.queueBounds.getD (0, 0, 0) with
  | mk sub rest =>
    cases rest with
    | mk pub comp =>
      unfold checkReservations at hEnv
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
                            by_cases hM : (env.endpointsS != 0 && env.managerBound == 0) = true
                            · simp only [hM, ↓reduceIte] at hEnv; cases hEnv
                            · simp only [hM, Bool.false_eq_true, ↓reduceIte] at hEnv
                              by_cases h12 : env.managerContextsReserved < env.managerBound
                              · simp only [h12, ↓reduceIte] at hEnv; cases hEnv
                              · exact checkSetupEnvelope_tail env sub pub comp h5 h6 h7
                                  (Nat.le_of_not_lt h8) (Nat.le_of_not_lt h9)
                                  (Nat.le_of_not_lt h10) (Nat.le_of_not_lt h11) hM
                                  (Nat.le_of_not_lt h12)

/-- Each row has an active plus retired slot decomposition, retirement reserve
and checked bounds whenever queues are supplied. Coverage determines applicability. -/
theorem every_receiver_fits (ih : IntegratedSetupHandle) (e : ReceiverEnvelope)
    (he : e ∈ ih.envelope.receivers) :
    checkReservations e = none ∧ e.endpointsS = e.activeEndpoints + e.extraEndpoints ∧
    2 * e.aggregateH ≤ e.extraEndpoints ∧
    (e.queueBounds = none → e.aggregateH = 0) ∧
    (∀ q n kc, e.queueBounds = some (q, n, kc) →
      0 < q ∧ 0 < n ∧ n ≤ kc ∧ e.endpointsS * q ≤ e.subStorage ∧
      e.endpointsS * kc ≤ e.retStorage) := by
  have env := (integrated_plan ih).2.2.2.1
  simp only [checkSetupEnvelope, orNone, List.findSome?_eq_none_iff] at env
  have ok := env.1 e he
  simp only [checkReceiver, orNone] at ok
  obtain ⟨base, cap⟩ := ok
  split at cap; · contradiction
  split at cap; · contradiction
  rename_i endpoints
  split at cap; · contradiction
  rename_i queues
  simp [endpointsFit] at endpoints
  simp at queues
  refine ⟨base, endpoints.1.1, endpoints.1.2, ?_, ?_⟩
  · intro h
    simpa [ReceiverEnvelope.queuesReserved, h] using queues
  · intro q n kc h
    simpa [ReceiverEnvelope.queuesReserved, queuesFit, h, and_assoc] using queues

/-- Every row of an admitted envelope that has endpoint slots has a positive manager bound,
within its reserved manager contexts: the `H + S` (or admitted `H + M`) context reservation is
never discharged at `M = 0` (`req~ssr-binding-iceoryx2-exec-contexts-reserved~2`). -/
theorem admitted_manager_bound (ih : IntegratedSetupHandle) (e : ReceiverEnvelope)
    (he : e ∈ ih.envelope.receivers) (slots : e.endpointsS ≠ 0) :
    0 < e.managerBound ∧ e.managerBound ≤ e.managerContextsReserved := by
  have facts := checkSetupEnvelope_none e (every_receiver_fits ih e he).1
  cases hqb : e.queueBounds.getD (0, 0, 0) with
  | mk sub rest =>
    cases rest with
    | mk pub comp =>
      rw [hqb] at facts
      exact ⟨facts.2.2.2.2.2.2.2 slots, facts.2.2.2.2.2.1⟩

/-- A row without endpoint slots, or without an active publisher slot, covers no receive
declaration: the refusal names the route and `endpoint_slots`. -/
theorem slotless_row_covers_nothing (d : RouteDeclaration) (env : SetupEnvelope)
    (recv : d.direction.hasReceiver = true) (e : ReceiverEnvelope) (he : e ∈ env.receivers)
    (same : e.receiver = d.receiver) (empty : e.endpointsS = 0 ∨ e.activeEndpoints = 0) :
    checkCoverage d env =
      some ⟨d.route.number, .failedPrecondition, .setupEnvelope "endpoint_slots"⟩ := by
  have present : (env.receivers.any (·.receiver == d.receiver)) = true :=
    List.any_eq_true.mpr ⟨e, he, by simp [same]⟩
  have slotless : (env.receivers.any fun x =>
      x.receiver == d.receiver && (x.endpointsS == 0 || x.activeEndpoints == 0)) = true :=
    List.any_eq_true.mpr ⟨e, he, by rcases empty with z | z <;> simp [same, z]⟩
  simp only [checkCoverage, recv, present, slotless, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]

/-- A covering row whose per-connection submission capacity `Q` is below the route's declared
depth is refused by name, once every matching row has slots and bounds
(`def~binding-iceoryx2-service-depth-compatibility~1`). -/
theorem shallow_queue_refused (d : RouteDeclaration) (env : SetupEnvelope)
    (recv : d.direction.hasReceiver = true)
    (slots : ∀ x ∈ env.receivers, x.receiver = d.receiver →
      x.endpointsS ≠ 0 ∧ x.activeEndpoints ≠ 0 ∧ x.queueBounds ≠ none)
    (e : ReceiverEnvelope) (he : e ∈ env.receivers) (same : e.receiver = d.receiver)
    (q n kc : Nat) (bounds : e.queueBounds = some (q, n, kc)) (shallow : q < d.route.depth) :
    checkCoverage d env =
      some ⟨d.route.number, .failedPrecondition, .setupEnvelope "queue_depth"⟩ := by
  have present : (env.receivers.any (·.receiver == d.receiver)) = true :=
    List.any_eq_true.mpr ⟨e, he, by simp [same]⟩
  have slotted : (env.receivers.any fun x =>
      x.receiver == d.receiver && (x.endpointsS == 0 || x.activeEndpoints == 0)) = false := by
    rw [List.any_eq_false]
    intro x hx
    by_cases m : x.receiver = d.receiver
    · have ok := slots x hx m
      simp [m, ok.1, ok.2.1]
    · simp [m]
  have bounded : (env.receivers.any fun x =>
      x.receiver == d.receiver && x.queueBounds.isNone) = false := by
    rw [List.any_eq_false]
    intro x hx
    by_cases m : x.receiver = d.receiver
    · have ok := (slots x hx m).2.2
      cases hq : x.queueBounds <;> simp_all
    · simp [m]
  have low : (env.receivers.any fun x =>
      x.receiver == d.receiver && x.queueBounds.any (fun b => b.1 < d.route.depth)) = true :=
    List.any_eq_true.mpr ⟨e, he, by simp [same, bounds, shallow]⟩
  simp only [checkCoverage, recv, present, slotted, bounded, low, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]

/-- Every admitted receiving declaration has a row, and every matching row can serve it: it has
endpoint slots with an active publisher slot, a positive manager bound within its reserved
manager contexts, and both queue reservations with a submission capacity that supports the
route's declared depth. This holds independently of H, the row's position and the direction of
other declarations. No zero-slot, zero-manager or under-depth row covers a receive route. -/
theorem integrated_receiver_coverage (ih : IntegratedSetupHandle) (d : RouteDeclaration)
    (hd : d ∈ ih.declarations) (recv : d.direction.hasReceiver = true) :
    (∃ e ∈ ih.envelope.receivers, e.receiver = d.receiver) ∧
    ∀ e ∈ ih.envelope.receivers, e.receiver = d.receiver →
      0 < e.endpointsS ∧ 0 < e.activeEndpoints ∧ 0 < e.managerBound ∧
      e.managerBound ≤ e.managerContextsReserved ∧
      ∃ q n kc, e.queueBounds = some (q, n, kc) ∧ d.route.depth ≤ q ∧ 0 < q ∧ 0 < n ∧ n ≤ kc ∧
        e.endpointsS * q ≤ e.subStorage ∧ e.endpointsS * kc ≤ e.retStorage := by
  have hp : prepareDeclaration d ih.defaults ∈ ih.plan := by
    rw [ih.prepared]
    exact List.mem_map_of_mem hd
  have covered : checkCoverage d ih.envelope = none := ((integrated_plan ih).2.1 _ hp).2.2
  simp only [checkCoverage, recv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at covered
  split at covered; · contradiction
  rename_i present
  split at covered; · contradiction
  rename_i slotted
  split at covered; · contradiction
  rename_i bounds
  split at covered; · contradiction
  rename_i deep
  refine ⟨by simpa [List.any_eq_true] using present, ?_⟩
  intro e he same
  have slots : e.endpointsS ≠ 0 ∧ e.activeEndpoints ≠ 0 := by
    refine ⟨fun z => slotted ?_, fun z => slotted ?_⟩ <;>
      exact List.any_eq_true.mpr ⟨e, he, by simp [same, z]⟩
  have managed := admitted_manager_bound ih e he slots.1
  refine ⟨Nat.pos_of_ne_zero slots.1, Nat.pos_of_ne_zero slots.2, managed.1, managed.2, ?_⟩
  cases hq : e.queueBounds with
  | none => exact absurd (List.any_eq_true.mpr ⟨e, he, by simp [same, hq]⟩) bounds
  | some tuple =>
    obtain ⟨q, n, kc⟩ := tuple
    refine ⟨q, n, kc, rfl, Nat.le_of_not_lt fun low => deep ?_,
      (every_receiver_fits ih e he).2.2.2.2 q n kc hq⟩
    exact List.any_eq_true.mpr ⟨e, he, by simp [same, hq, low]⟩

/-- Integrated admission bounds the sum over the entire table. Every subtotal
also fits since all reservation counts are natural numbers. -/
theorem admitted_context_sum (ih : IntegratedSetupHandle) :
    ih.envelope.execContextsReserved =
      (ih.envelope.receivers.map fun e =>
        e.returnContextsReserved + e.managerContextsReserved).sum ∧
    ih.envelope.execContextsReserved < u64Limit := by
  refine ⟨rfl, ?_⟩
  have env := (integrated_plan ih).2.2.2.1
  simp only [checkSetupEnvelope, orNone] at env
  have bound := env.2
  split at bound
  · contradiction
  · exact Nat.lt_of_not_ge (by assumption)

/-- The primary receiver meets both the arithmetic and the actual capacity obligations.
The first conjunct is the width bridge used by ReturnBank. -/
theorem admitted_envelope_fits (ih : IntegratedSetupHandle) :
    let e := ih.envelope
    let (sub, pub, comp) := e.queueBounds.getD (0, 0, 0)
    bankArithmeticOk e.aggregateH e.endpointsS e.managerBound sub pub comp = true ∧
    e.aggregateH ≤ e.ownerRowsReserved ∧
    e.endpointsS ≤ e.endpointRecordsReserved ∧
    e.endpointsS * e.aggregateH ≤ e.requestFlagsReserved ∧
    e.aggregateH ≤ e.returnContextsReserved ∧
    e.managerBound ≤ e.managerContextsReserved ∧
    (e.aggregateH = 0 → e.returnContextsReserved = 0 ∧ e.requestFlagsReserved = 0) ∧
    e.endpointsS = e.activeEndpoints + e.extraEndpoints ∧ 2 * e.aggregateH ≤ e.extraEndpoints ∧
    (e.queueBounds = none → e.aggregateH = 0) ∧
    (∀ q n kc, e.queueBounds = some (q, n, kc) →
      0 < q ∧ 0 < n ∧ n ≤ kc ∧ e.endpointsS * q ≤ e.subStorage ∧
      e.endpointsS * kc ≤ e.retStorage) := by
  obtain ⟨h, rest⟩ := every_receiver_fits ih ih.envelope.toReceiverEnvelope
    (by simp [SetupEnvelope.receivers])
  have facts := checkSetupEnvelope_none _ h
  dsimp only at facts ⊢
  obtain ⟨a, b, c, d, f, g, z, _⟩ := facts
  exact ⟨a, b, c, d, f, g, z, rest⟩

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

/-- On typed sends the writing wire owns the identifier. Raw carrying preserves it. -/
theorem writing_identifier (ph : ProfileHandle) (m : Message)
    (accepted : ph.acceptsSend m = true) (present : m.payload.isSome = true) :
    m.encoding = some ph.core.route.encoding := by
  cases he : m.payload <;> simp [ProfileHandle.acceptsSend, he] at present accepted
  exact accepted.2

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

/-- Zero regression to Stage-5: `checkedProtectedExtent` is, by definition, the generic check at
`NativeProfile.v1`. -/
theorem checkedProtectedExtentFor_v1_eq (route h align size : Nat) :
    checkedProtectedExtentFor UPProtocol.Wires.Native.NativeProfile.v1 route h align size =
      checkedProtectedExtent route h align size := rfl

/-- Every extent the generic route check admits is the exact rounded extent and fits both the
selected profile cap and the 32-bit wire `Length` field, for an arbitrary caller profile. -/
theorem checkedProtectedExtentFor_ok_bounded (p : UPProtocol.Wires.Native.NativeProfile)
    (route h align size e : Nat) (ok : checkedProtectedExtentFor p route h align size = .ok e) :
    e = roundUp h align + size ∧ e ≤ p.maxProtectedExtent ∧
      e ≤ UPProtocol.Wires.Native.wireU32Max := by
  unfold checkedProtectedExtentFor at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i fits
    cases ok
    have le : roundUp h align + size ≤ p.ceiling := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at fits
      exact Nat.le_of_not_lt fits.2
    exact ⟨rfl, Nat.le_trans le (Nat.min_le_left _ _), Nat.le_trans le (Nat.min_le_right _ _)⟩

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

/-- Receive check 2 never refuses a frame that send check 2 admits. The only difference is a
request with TTL `0`, which send validation refuses and receive validation keeps. -/
theorem receivable_of_valid (m : Message) (h : m.valid = true) : receivable m = true := by
  unfold receivable
  by_cases hz : (m.kind == UMessageType.request && m.ttl.getD 0 == 0) = true
  · exfalso
    simp only [Bool.and_eq_true] at hz
    obtain ⟨hk, h0⟩ := hz
    have hk' : m.kind = .request := by
      cases hm : m.kind <;> rw [hm] at hk <;> first | rfl | exact absurd hk (by decide)
    simp [Message.valid, Message.shape, hk', beq_iff_eq.mp h0] at h
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact h

/-- Send check 2 implies check 2 in every direction. -/
theorem fieldsFor_of_send (dir : Direction) (d : Decoded) (h : fieldsFor .sendOnly d = true) :
    fieldsFor dir d = true := by
  cases dir with
  | sendOnly => exact h
  | receive | bidirectional =>
    unfold fieldsFor at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hv := h.2
    simp only [beq_self_eq_true, ↓reduceIte] at hv
    simpa using receivable_of_valid _ hv

/-- Receive check 2 keeps a request with TTL `0`, present or elided, when every other field
is valid, while send check 2 refuses it (`req~ssr-qos-rpc-ttl-zero-server~2`). -/
theorem zero_ttl_request_receivable (m : Message) (req : m.kind = .request)
    (zero : m.ttl.getD 0 = 0) (rest : { m with ttl := some 1 }.valid = true) :
    receivable m = true ∧ m.valid = false := by
  refine ⟨?_, ?_⟩
  · unfold receivable
    have c : (m.kind == UMessageType.request && m.ttl.getD 0 == 0) = true := by
      rw [req, zero]; decide
    simp only [c, ↓reduceIte]
    exact rest
  · simp [Message.valid, Message.shape, req, zero]

/-- In the executable decision both receive directions reduce directly to one
descriptor test, with no dependency on length or sender minimum. -/
theorem receive_route_refusal (r : Route) (d : Decoded) (n : Nat) (sm : Option Nat) :
    (routeRefusal .receive r d n sm).decide = (!descriptorsMatch r d) ∧
    (routeRefusal .bidirectional r d n sm).decide = (!descriptorsMatch r d) :=
  ⟨rfl, rfl⟩

/-- Body pin, not a behavioural theorem. The statement restates the six-line body of
`checkDecodedFor` and closes by `rfl`, so it proves nothing a reader of that body does not
already see. It is kept so that any edit to the body, including its single step-four
decision between presence and filtering, must be mirrored here. Behaviour is stated by
`receive_route_refusal`, `receive_metadata_decision` and `receive_metadata_of_write`. -/
theorem metadata_single_decision (dir : Direction) (r : Route) (d : Decoded) (n : Nat)
    (sm : Option Nat) :
    checkDecodedFor dir r d n sm =
      if !formatMatches r d then .error .decode
      else if !fieldsFor dir d then .error .required
      else if d.attributes.encoding.isNone && n != 0 then .error .presence
      else @ite _ _ (routeRefusal dir r d n sm) (.error .route)
        (if d.attributes.source != r.source || d.attributes.sink != r.sink then .error .filter
         else .ok d) := rfl

private abbrev Visits := Nat × Nat × Nat

private def countNext (x : Bool × Visits) (k : Unit → Bool × Visits) : Bool × Visits :=
  if x.1 then
    let y := k ()
    (y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
  else x

private def countDescriptors (r : Route) (d : Decoded) : Bool × Visits :=
  foldDescriptors r d (fun b => (b, 1, 0, 0)) (fun b => (b, 0, 1, 0))
    (fun b => (b, 0, 0, 1)) countNext

/-- Count actual comparison sites in the shared fold. Each reached component is
visited once. A failed wire or family comparison skips the remaining suffix. -/
theorem descriptor_visits (r : Route) (d : Decoded) :
    let seen := countDescriptors r d
    seen.1 = descriptorsMatch r d ∧
      seen.2 = (1, if d.wire == some r.wire then 1 else 0,
        if d.wire == some r.wire && d.family == some r.family then 1 else 0) := by
  unfold countDescriptors descriptorsMatch foldDescriptors
  cases hw : (d.wire == some r.wire) <;> cases hf : (d.family == some r.family) <;>
    exact ⟨rfl, rfl⟩

private def metadataVisits (r : Route) (d : Decoded) (n : Nat) : Visits :=
  if !formatMatches r d then (0, 0, 0)
  else if !fieldsFor .receive d then (0, 0, 0)
  else if d.attributes.encoding.isNone && n != 0 then (0, 0, 0)
  else (countDescriptors r d).2

/-- Shared ingress depends only on the five ordered metadata checks, at every
length and sender minimum. Neither native shape nor sender floor can cause an
element refusal here, as the receiver checks descriptors directly. -/
theorem receive_metadata_decision (r : Route) (d : Decoded) (n : Nat) (sm : Option Nat)
    (dir : Direction) (recv : dir.hasReceiver = true) :
    checkDecodedFor dir r d n sm =
      if !formatMatches r d then .error .decode
      else if !fieldsFor dir d then .error .required
      else if d.attributes.encoding.isNone && n != 0 then .error .presence
      else if !descriptorsMatch r d then .error .route
      else if d.attributes.source != r.source || d.attributes.sink != r.sink then .error .filter
      else .ok d := by
  cases dir <;> first | rfl | contradiction

/-- A successful write discharges the receiver's descriptor check for the same
metadata. This works for both receive directions without another storage premise. -/
theorem receive_metadata_of_write (r : Route) (d : Decoded) (n : Nat) (sm : Option Nat)
    (dir : Direction) (recv : dir.hasReceiver = true)
    (sent : (checkDecodedFor .sendOnly r d n sm).isOk = true) :
    checkDecodedFor dir r d n = .ok d := by
  rw [receive_metadata_decision r d n none dir recv]
  unfold checkDecodedFor at sent
  split at sent
  · contradiction
  split at sent
  · contradiction
  split at sent
  · contradiction
  dsimp only at sent
  split at sent
  · contradiction
  split at sent
  · contradiction
  rename_i fmt valid present comp filt
  have valid' : fieldsFor dir d = true :=
    fieldsFor_of_send dir d (by simpa using valid)
  have strict : compatibleFor .sendOnly r d n sm = true := by simpa using comp
  have desc : descriptorsMatch r d = true := by
    simp [compatibleFor] at strict
    simp [descriptorsMatch, foldDescriptors, strict]
  simp only [fmt, valid', present, desc, Bool.not_true, Bool.false_eq_true, filt, ↓reduceIte]

/-- A shared receive and a typed read agree for every length and every refusal. -/
theorem receive_metadata_agrees (r : Route) (d : Decoded) (n : Nat) :
    ∀ (parse : Bytes → Option Decoded) (header : Bytes), parse header = some d →
      admission r parse ⟨header, n⟩ = checkTypedMetadata r d n := by
  intro parse header hd
  unfold admission admissionFor
  rw [hd]
  rfl

/-- API alias, not a behavioural theorem: `checkTypedMetadata` unfolds to
`checkDecodedFor .receive`, so the proof returns its premise unchanged. It keeps the typed
read's name available to callers that hold the shared admission result. -/
theorem physical_to_typed_metadata (r : Route) (d : Decoded) (n : Nat)
    (ok : checkDecodedFor .receive r d n = .ok d) :
    checkTypedMetadata r d n = .ok d := ok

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

/-- A typed read that stops on a zero-TTL request never calls the payload decoder and
yields no value (`req~ssr-qos-rpc-ttl-zero-server~2`). -/
theorem zero_ttl_read_never_decodes (ph : ProfileHandle) (m : Message) (dec : Decoder)
    (ev : ReadEvidence) (stop : (readFrameObserved ph m true dec ev).event = .zeroTtl) :
    (readFrameObserved ph m true dec ev).read.calls = 0 ∧
      (readFrameObserved ph m true dec ev).read.value = none := by
  unfold readFrameObserved readFrameObservedM at stop ⊢
  cases h : readGate ph m ev with
  | some why => simp [earlyRead, pure]
  | none =>
    simp only [h, Bind.bind, pure] at stop
    cases hd : dec m.bytes <;> simp [hd, decodedRead] at stop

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

/-- The report's native counter determines the transported cause. A successful
check covers the Value, header-only and tied-extent cases. -/
theorem native_preflight_projection (report : ProfileReport) (extent : AdmittedExtent) :
    (report.charge.map ChargeDetail.counter = some .nativeAgreement →
      NativePreflight.ofPrecheck (.error report) = .agreement) ∧
    (report.charge.map ChargeDetail.counter = some .nativeShape →
      NativePreflight.ofPrecheck (.error report) = .shape) ∧
    NativePreflight.ofPrecheck (.ok extent) = .ready := by
  exact ⟨fun h => by simp [NativePreflight.ofPrecheck, h],
    fun h => by simp [NativePreflight.ofPrecheck, h], rfl⟩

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

/-- The completion decision is independent of both lifetime history and counts. -/
theorem completion_history_independent (h : Handle) (tp : TrackedPool) (t : Ticket) :
    (completeTracked h tp t).map TrackedPool.pool = consumePending h tp.pool t := by
  unfold completeTracked
  cases consumePending h tp.pool t <;> rfl

/-- Successful completion used only a setup-bounded pending set and its exact current ticket.
No evidence survives for another cleanup of this ticket. -/
theorem consumed_ticket (h : Handle) (p q : Pool) (t : Ticket)
    (ok : consumePending h p t = some q) :
    p.port.pending.length ≤ ticketBound h ∧ t ∈ p.port.pending ∧
    (∃ m, lookup h p t.key = some (.shared m)) ∧ t ∉ q.port.tickets ∧
    q = step h p (.complete t) := by
  simp only [consumePending, Bind.bind, Option.bind, guard, pure] at ok
  split at ok; · contradiction
  rename_i budget
  split at ok; · contradiction
  split at ok
  · rename_i m hm
    simp only [cleanup] at ok
    split at ok; · contradiction
    rename_i pending
    dsimp only at ok
    split at ok; · contradiction
    rename_i gone
    cases ok
    simp only [failure] at budget gone
    split at budget
    · rename_i cap
      simp only [Bool.and_eq_true, List.isEmpty_iff, List.drop_eq_nil_iff] at cap
      refine ⟨cap.1.1.1, ?_, ⟨m, hm⟩, ?_, ?_⟩
      · split at pending
        · exact List.contains_iff_mem.mp (by assumption)
        · contradiction
      · split at gone
        · rename_i missing
          simpa [reconcile] using missing
        · contradiction
      · have bound : p.bound = (h.route, h.capability) := by
          apply Classical.byContradiction
          intro bad
          simp [lookup, guard, bad, Alternative.failure] at hm
        simp only [step, ite_eq_right (not_not_intro bound), cleanup]
        rw [pending]
        rfl
    · contradiction
  · contradiction

/-- Missing pending authority prevents a completion, including an immediate replay. -/
theorem no_pending_no_completion (h : Handle) (tp : TrackedPool) (t : Ticket)
    (missing : t ∉ tp.pool.port.pending) : completeTracked h tp t = none := by
  unfold completeTracked
  cases hq : consumePending h tp.pool t with
  | none => rfl
  | some q => exact absurd (consumed_ticket h _ _ t hq).2.1 missing

/-- One element and one deferred-binding observation at actual completion. No count is
conditional on the physical reclaim. Removing the ticket makes replay ineffective. -/
theorem completion_unique_per_ticket (h : Handle) (tp tp' : TrackedPool) (t : Ticket)
    (ok : completeTracked h tp t = some tp') :
    (∃ rec, tp'.completions = ⟨t, t.receiver, rec⟩ :: tp.completions) ∧
    completeTracked h tp' t = none ∧
    tp'.counts.element = tp.counts.element + 1 ∧
    tp'.counts.binding = tp.counts.binding + 1 ∧
    stepTracked h tp' (.complete t) = tp' := by
  have hp : consumePending h tp.pool t = some tp'.pool := by
    rw [← completion_history_independent h tp, ok]
    rfl
  have gone := (consumed_ticket h _ _ t hp).2.2.2.1
  have no := no_pending_no_completion h tp' t (fun mem =>
    gone (List.mem_append_right _ mem))
  refine ⟨?_, no, ?_, ?_, by simp [stepTracked, no]⟩
  all_goals
    simp only [completeTracked, hp, Bind.bind, Option.bind, pure, Option.some.injEq] at ok
    first | exact ⟨_, congrArg TrackedPool.completions ok.symm⟩
          | exact congrArg (fun x => x.counts.element) ok.symm
          | exact congrArg (fun x => x.counts.binding) ok.symm

/-- No request, revocation, ordinary return, or physical reclaim in another operation
credits either observer. -/
theorem noncompletion_uncharged (h : Handle) (tp : TrackedPool) (e : Event)
    (ordinary : ∀ t, e ≠ .complete t) :
    (stepTracked h tp e).counts = tp.counts ∧
    (stepTracked h tp e).completions = tp.completions := by
  cases e <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (ordinary _)

/-- A tracked edit has exactly the neutral one-write-per-native-tenure behavior. -/
theorem tracked_native_write_once (h : Handle) (tp : TrackedPool) (k : Key) (w : Slot)
    (bs : Bytes) (hc : consistent h tp.pool = true) (hn : h.route.wire ≠ .serialized)
    (own : lookup h tp.pool k = some (.writer w)) (done : w.nativeWritten = true) :
    stepTracked h tp (.edit k (.write bs)) = tp := by
  simp [stepTracked, (native_write_once_advance h tp.pool k w bs hc hn own done).2.2]

private def retired (p : Pool) (k : Key) : Prop :=
  ∃ c, p.cells[k.index]? = some c ∧
    (k.generation < c.generation ∨
      (k.generation = c.generation ∧ ∀ w, c.owner ≠ .writer w))

private theorem retired_lookup (h : Handle) (p : Pool) (k : Key) (w : Slot)
    (old : retired p k) : lookup h p k ≠ some (.writer w) := by
  obtain ⟨c, hc, ho⟩ := old
  simp only [lookup, hc, Bind.bind, Option.bind, guard, pure]
  split <;> simp_all
  rcases ho with earlier | ⟨same, dead⟩
  · simp [Nat.ne_of_gt earlier]
  · simp [same, dead]

private theorem retired_of_shared (h : Handle) (p : Pool) (k : Key) (m : Message)
    (live : lookup h p k = some (.shared m)) : retired p k := by
  cases hc : p.cells[k.index]? with
  | none => simp [lookup, hc, guard] at live
  | some c =>
    refine ⟨c, hc, Or.inr ?_⟩
    simp [lookup, hc, guard] at live
    split at live
    · simp at live
      split at live
      · rename_i gen
        simp at live
        exact ⟨gen.symm, by simp [live]⟩
      · contradiction
    · contradiction

private theorem retired_reconcile (p : Pool) (port : Port) (k : Key)
    (old : retired p k) : retired (reconcile p port) k := by
  obtain ⟨c, hc, ho⟩ := old
  have ix := (List.getElem?_eq_some_iff.mp hc).choose
  refine ⟨reclaim port (c, k.index), ?_, ?_⟩
  · have eq : p.cells[k.index] = c := Option.some.inj (by simpa [ix] using hc)
    simp [reconcile, ix, eq]
  · simp only [reclaim]
    split
    · split
      · exact ho
      · rcases ho with lt | ⟨eq, _⟩
        · exact Or.inl lt
        · exact Or.inr ⟨eq, by simp⟩
    · exact ho

private theorem retired_advance (h : Handle) (p : Pool) (k : Key) (e : Event)
    (bound : p.cells.length ≤ h.route.slots)
    (old : retired p k) : retired (advance h p e) k := by
  simp only [advance]
  split
  · rename_i hg
    obtain ⟨c, hc, ho⟩ := old
    let q := step h p e
    obtain ⟨con, ev⟩ := Bool.and_eq_true_iff.mp hg
    simp only [consistent, Bool.and_eq_true] at con
    have len : q.cells.length = h.route.slots := beq_iff_eq.mp con.1.1.1.1.1.2
    have i : k.index < p.cells.length := (List.getElem?_eq_some_iff.mp hc).choose
    have j : k.index < q.cells.length := by omega
    have mem : (p.cells[k.index], q.cells[k.index]) ∈ p.cells.zip q.cells := by
      refine List.mem_iff_getElem.mpr ⟨k.index, by simp; omega, ?_⟩
      simp [List.getElem_zip]
    simp only [evolves, Bool.and_eq_true, List.all_eq_true] at ev
    have pair := ev.2 _ mem
    have eq : p.cells[k.index] = c := Option.some.inj (by simpa [i] using hc)
    rw [eq] at pair
    refine ⟨q.cells[k.index], by change q.cells[k.index]? = _; simp [j], ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pair
    rcases ho with lt | ⟨eq, dead⟩
    · left; omega
    · rcases pair with lt | ⟨eg, owners⟩
      · left; omega
      · right
        refine ⟨eq.trans eg, ?_⟩
        intro w hw
        rw [hw] at owners
        cases ow : c.owner <;> simp [ow] at owners
        exact dead _ ow
  · exact old

private theorem back_preserves (h : Handle) (p : Pool) (k : Key) :
    ((giveBack h p k).getD p).port = p.port := by
  simp only [giveBack, pure]
  cases lookup h p k with
  | none => rfl
  | some c => cases c <;> rfl

private theorem publish_origin (r : Route) (s : Port) (k : Key) (sig : Signal) (t : Ticket)
    (gone : t ∉ s.tickets) (other : k ≠ t.key) : t ∉ (publish r s k sig).port.tickets := by
  simp only [publish]
  split; · exact gone
  split; · exact gone
  split; · exact gone
  simp only [Port.tickets, enqueue, List.mem_append, List.mem_filter, List.mem_map,
    not_or] at gone ⊢
  exact ⟨⟨⟨fun x => gone.1.1 x.1, fun ⟨_, _, eq⟩ =>
    other (congrArg Ticket.key eq)⟩, gone.1.2⟩, gone.2⟩

private theorem submit_origin (h : Handle) (p : Pool) (k : Key) (r : Nat) (sig : Signal)
    (t : Ticket) (gone : t ∉ p.port.tickets) (old : retired p t.key) :
    t ∉ (submit h p k r sig).2.port.tickets := by
  simp only [submit]
  split; · simpa only [back_preserves] using gone
  split; · exact gone
  split
  · rename_i w hw
    have other : k ≠ t.key := by
      intro e
      exact retired_lookup h p _ w old (e ▸ hw)
    split; · simpa only [back_preserves] using gone
    split; · simpa only [back_preserves] using gone
    exact publish_origin h.route _ _ _ t gone other
  · exact gone

private theorem control_origin (h : Handle) (s : Port) (cmd : Control)
    (caller : Option Callback) (t : Ticket) (gone : t ∉ s.tickets) :
    t ∉ (control h s .library cmd caller).2.tickets := by
  simp only [UPProtocol.Transport.control]
  split; · exact gone
  split; · exact gone
  cases cmd <;> repeat' first | exact gone | split
  all_goals simp [Port.close, Port.tickets] at gone ⊢; grind

private theorem receive_origin (h : Handle) (s : Port) (i : Nat) (push : Bool)
    (sig : Signal) (t : Ticket) (gone : t ∉ s.tickets) :
    t ∉ ((takeNextChecked h s i push sig).toOption.map Prod.snd |>.getD s).tickets := by
  simp only [takeNextChecked, takeNext]
  repeat' first | exact gone | split
  all_goals
    rename_i u eq _
    have inQ : u ∈ s.queue i := List.mem_of_mem_head? eq
    have mem : u ∈ s.queued := (List.mem_filter.mp inQ).1
    simp [Except.toOption, Port.tickets] at gone ⊢
    grind [List.mem_of_mem_erase]

private theorem step_origin (h : Handle) (p : Pool) (e : Event) (t : Ticket)
    (cb : callbacks h.route p.port = true) (gone : t ∉ p.port.tickets)
    (old : retired p t.key) : t ∉ (step h p e).port.tickets := by
  by_cases bound : p.bound = (h.route, h.capability)
  case neg => simpa only [(step_mismatch h p e bound).2] using gone
  simp only [step, ite_eq_right (not_not_intro bound)]
  cases e with
  | grant n m =>
    simp only [grant, Bind.bind, Except.bind, pure, Except.pure]
    repeat' first | exact gone | split
  | edit k op =>
    simp only [edit, Bind.bind, Option.bind, pure, guard]
    repeat' first | exact gone | split
  | send k r sig => exact submit_origin h p k r sig t gone old
  | giveBack k => simpa only [back_preserves] using gone
  | receive i push sig => exact receive_origin h p.port i push sig t gone
  | control cmd caller => exact control_origin h p.port cmd caller t gone
  | returned =>
    cases hd : h.route.delivery <;> cases hr : p.port.running <;>
      simp [callbacks, finishCall, hd, hr, Port.tickets] at cb gone ⊢ <;>
      grind [List.mem_of_mem_erase]
  | drop u =>
    simp only [UPProtocol.Transport.drop]
    split; · exact gone
    rename_i accepted
    simp [Port.tickets] at accepted gone ⊢
    grind [List.mem_of_mem_erase]
  | complete u =>
    simp only [cleanup, reconcile]
    split
    · simp [Port.tickets] at gone ⊢
      grind [List.mem_of_mem_erase]
    · exact gone

private def spent (h : Handle) (t : Ticket) (p : Pool) : Prop :=
  p.cells.length ≤ h.route.slots ∧ callbacks h.route p.port = true ∧
    t ∉ p.port.tickets ∧ retired p t.key

private theorem spent_advance (h : Handle) (p : Pool) (t : Ticket) (e : Event)
    (old : spent h t p) : spent h t (advance h p e) := by
  obtain ⟨len, cb, gone, prior⟩ := old
  refine ⟨?_, ?_, ?_, retired_advance h p _ e len prior⟩
  · simp only [advance]
    split
    · rename_i hg
      have valid := (Bool.and_eq_true_iff.mp hg).1
      simp only [consistent, Bool.and_eq_true] at valid
      exact Nat.le_of_eq (beq_iff_eq.mp valid.1.1.1.1.1.2)
    · exact len
  · simp only [advance]
    split
    · exact raw_pins h p e cb
    · exact cb
  · simp only [advance]
    split
    · exact step_origin h p e t cb gone prior
    · exact gone

private theorem spent_reconcile (h : Handle) (p : Pool) (t u : Ticket)
    (len : p.cells.length ≤ h.route.slots) (cb : callbacks h.route p.port = true)
    (gone : t ∉ (step h p (.complete u)).port.tickets) (prior : retired p t.key) :
    spent h t (step h p (.complete u)) := by
  refine ⟨?_, raw_pins h p _ cb, gone, ?_⟩
  · unfold step
    split <;> simpa [reconcile] using len
  · unfold step
    split
    · exact prior
    · exact retired_reconcile p _ _ prior

private theorem spent_step (h : Handle) (tp : TrackedPool) (t : Ticket) (e : Event)
    (old : spent h t tp.pool) : spent h t (stepTracked h tp e).pool := by
  cases e <;> try exact spent_advance h tp.pool t _ old
  rename_i u
  simp only [stepTracked]
  cases eq : completeTracked h tp u with
  | none => exact old
  | some q =>
    have he : consumePending h tp.pool u = some q.pool := by
      rw [← completion_history_independent h tp, eq]
      rfl
    change spent h t q.pool
    rw [(consumed_ticket h _ _ u he).2.2.2.2]
    obtain ⟨len, cb, gone, prior⟩ := old
    exact spent_reconcile h _ _ _ len cb (step_origin h _ _ _ cb gone prior) prior

/-- Once consumed, the same ticket cannot complete again after any tracked history,
including intervening grants on the same slot and arbitrary low-word rollover. -/
theorem completion_once_across_history (h : Handle) (tp q : TrackedPool) (t : Ticket)
    (cb : callbacks h.route tp.pool.port = true)
    (done : completeTracked h tp t = some q) (es : List Event) :
    completeTracked h (es.foldl (stepTracked h) q) t = none := by
  have he : consumePending h tp.pool t = some q.pool := by
    rw [← completion_history_independent h tp, done]
    rfl
  obtain ⟨_, _, ⟨m, hm⟩, gone, action⟩ := consumed_ticket h _ _ _ he
  have len : tp.pool.cells.length ≤ h.route.slots := by
    simp only [consumePending, Bind.bind, Option.bind, guard, pure] at he
    split at he; · contradiction
    rename_i bound
    split at bound
    · rename_i limit
      simp only [Bool.and_eq_true, List.isEmpty_iff, List.drop_eq_nil_iff] at limit
      exact limit.2
    · contradiction
  have start : spent h t q.pool := by
    rw [action] at gone ⊢
    exact spent_reconcile h _ _ _ len cb gone (retired_of_shared h _ _ _ hm)
  have persist : ∀ p : TrackedPool, spent h t p.pool →
      spent h t (es.foldl (stepTracked h) p).pool := by
    induction es with
    | nil => exact fun _ h => h
    | cons e _ ih => exact fun p hp => ih _ (spent_step h p t e hp)
  exact no_pending_no_completion h _ t (fun mem =>
    (persist q start).2.2.1 (List.mem_append_right _ mem))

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

/-! ### `routeMatchesRole`: every role branch -/

/-- A topic sink must select a whole authority: any other sink fails the topic role. -/
theorem topic_sink_not_authority_only (r : Route) (u : Uri) (hs : r.sink = some u)
    (hne : u ≠ authorityOnly u.authority) : routeMatchesRole .topic r = false := by
  simp [routeMatchesRole, hs, hne]

/-- A concrete topic source with a valid named authority-only sink fits the topic role. -/
theorem topic_authority_sink (r : Route) (a : String) (hs : r.sink = some (authorityOnly a))
    (src : r.source.concrete = true) (res : 32768 ≤ r.source.resource) (ha : host a = true)
    (ne : a ≠ "") (nw : a ≠ "*") : routeMatchesRole .topic r = true := by
  simp [routeMatchesRole, hs, src, res, authorityOnly, Uri.valid, ha, ne, nw]

/-- A source resource below the topic range fits neither topic nor notification. -/
theorem topic_low_source_resource (r : Route) (h : r.source.resource < 32768) :
    routeMatchesRole .topic r = false ∧ routeMatchesRole .notification r = false := by
  have : ¬ 32768 ≤ r.source.resource := by omega
  simp [routeMatchesRole, this]

/-- Without a sink there is no reply or method sink: notification and both RPC roles fail. -/
theorem sinkless_route_roles (r : Route) (h : r.sink = none) :
    routeMatchesRole .notification r = false ∧ routeMatchesRole .rpcResponse r = false ∧
      routeMatchesRole .rpcRequest r = false := by
  simp [routeMatchesRole, h]

/-- An RPC request must originate at resource zero. -/
theorem rpcRequest_requires_zero_source (r : Route) (h : r.source.resource ≠ 0) :
    routeMatchesRole .rpcRequest r = false := by
  simp [routeMatchesRole, h]

/-- An RPC response cannot originate at resource zero. -/
theorem rpcResponse_rejects_zero_source (r : Route) (h : r.source.resource = 0) :
    routeMatchesRole .rpcResponse r = false := by
  simp [routeMatchesRole, h]

/-- An RPC response cannot originate in the topic range. -/
theorem rpcResponse_rejects_topic_source (r : Route) (h : 32767 < r.source.resource) :
    routeMatchesRole .rpcResponse r = false := by
  have : ¬ r.source.resource ≤ 32767 := by omega
  simp [routeMatchesRole, this]

/-! ### Directional minimum checks, characterized -/

/-- An `if` returning `some` in its true branch is `none` exactly when the condition fails and
the alternative is `none`. -/
private theorem ite_some_eq_none_iff {p : Prop} [Decidable p] (a : Nat) (b : Option Nat) :
    ((if p then some a else b) = none) ↔ (¬p ∧ b = none) := by
  by_cases h : p <;> simp [h]

/-- No directional minimum fails exactly when every used direction's minimum fits the route
bound and the capability bound and covers the binding floor. Each of the six comparisons is
required on its own. -/
theorem failedMinimum_none_iff (dir : Direction) (r : Route) (c : Capability)
    (senderMin bindingMin : Option Nat) :
    failedMinimum dir r c senderMin bindingMin = none ↔
      (dir.hasReceiver = true →
        receiveMinimum r.wire ≤ r.maxBytes ∧ receiveMinimum r.wire ≤ c.maxBytes ∧
          effectiveBindingMin c bindingMin ≤ receiveMinimum r.wire) ∧
      (dir.hasSender = true →
        sendMinimum r.wire senderMin ≤ r.maxBytes ∧ sendMinimum r.wire senderMin ≤ c.maxBytes ∧
          effectiveBindingMin c bindingMin ≤ sendMinimum r.wire senderMin) := by
  cases dir <;> simp [failedMinimum, Direction.hasReceiver, Direction.hasSender,
    ite_some_eq_none_iff, and_assoc]

/-- `minimumSupported` holds exactly under the same directional conditions. -/
theorem minimumSupported_iff (dir : Direction) (r : Route) (c : Capability)
    (senderMin bindingMin : Option Nat) :
    minimumSupported dir r c senderMin bindingMin = true ↔
      (dir.hasReceiver = true →
        receiveMinimum r.wire ≤ r.maxBytes ∧ receiveMinimum r.wire ≤ c.maxBytes ∧
          effectiveBindingMin c bindingMin ≤ receiveMinimum r.wire) ∧
      (dir.hasSender = true →
        sendMinimum r.wire senderMin ≤ r.maxBytes ∧ sendMinimum r.wire senderMin ≤ c.maxBytes ∧
          effectiveBindingMin c bindingMin ≤ sendMinimum r.wire senderMin) := by
  rw [minimumSupported, Option.isNone_iff_eq_none, failedMinimum_none_iff]

/-- For an explicit `PayloadSpec`, no minimum fails exactly when the spec is well formed, its
required bound fits both bounds, and every used direction's minimum fits the route bound and
the capability bound and covers the binding floor. -/
theorem failedSpecMinimum_none_iff (dir : Direction) (r : Route) (c : Capability)
    (spec : PayloadSpec) (bindingMin : Option Nat) :
    failedSpecMinimum dir r c spec bindingMin = none ↔
      spec.wellFormed = true ∧ spec.requiredBound ≤ r.maxBytes ∧
        spec.requiredBound ≤ c.maxBytes ∧
      (dir.hasReceiver = true →
        spec.receiveMin ≤ r.maxBytes ∧ spec.receiveMin ≤ c.maxBytes ∧
          effectiveBindingMin c bindingMin ≤ spec.receiveMin) ∧
      (dir.hasSender = true →
        spec.sendMin ≤ r.maxBytes ∧ spec.sendMin ≤ c.maxBytes ∧
          effectiveBindingMin c bindingMin ≤ spec.sendMin) := by
  cases dir <;> simp [failedSpecMinimum, Direction.hasReceiver, Direction.hasSender,
    ite_some_eq_none_iff, and_assoc]

/-! ### Exact refusal values and cross-storage operation laws -/

/-- A used direction cannot carry its minimum either above a ceiling or below the floor. -/
def missesMinimum (used : Bool) (r : Route) (c : Capability) (bm : Option Nat) (n : Nat) :
    Prop := used = true ∧ (r.maxBytes < n ∨ c.maxBytes < n ∨ n < effectiveBindingMin c bm)

private theorem first_minimum {p : Prop} [Decidable p] (n m : Nat) (rest : Option Nat) :
    (if p then some n else rest) = some m ↔ (p ∧ n = m) ∨ (¬p ∧ rest = some m) := by
  by_cases h : p <;> simp [h]

/-- Receiver priority is about the chosen value, even when both directions fail. -/
theorem failedMinimum_some_iff (d : Direction) (r : Route) (c : Capability)
    (sm bm : Option Nat) (n : Nat) :
    let rx := receiveMinimum r.wire
    let tx := sendMinimum r.wire sm
    let bad := missesMinimum d.hasReceiver r c bm rx
    failedMinimum d r c sm bm = some n ↔
      (bad ∧ rx = n) ∨ (¬bad ∧ missesMinimum d.hasSender r c bm tx ∧ tx = n) := by
  simp [failedMinimum, first_minimum, missesMinimum, and_assoc, or_assoc]

/-- Internal malformation selects the send minimum. Next comes the largest required
extent, then the receive minimum, then the send minimum. Equal numbers need no uniqueness
assumption on the failing conditions. -/
theorem failedSpecMinimum_some_iff (d : Direction) (r : Route) (c : Capability)
    (p : PayloadSpec) (bm : Option Nat) (n : Nat) :
    let large := r.maxBytes < p.requiredBound ∨ c.maxBytes < p.requiredBound
    let rx := missesMinimum d.hasReceiver r c bm p.receiveMin
    let tx := missesMinimum d.hasSender r c bm p.sendMin
    failedSpecMinimum d r c p bm = some n ↔
      (p.wellFormed = false ∧ p.sendMin = n) ∨
      (p.wellFormed = true ∧ ((large ∧ p.requiredBound = n) ∨
        (¬large ∧ ((rx ∧ p.receiveMin = n) ∨ (¬rx ∧ tx ∧ p.sendMin = n))))) := by
  simp [failedSpecMinimum, first_minimum, missesMinimum, and_assoc, or_assoc]

/-- A normalization error wins before every capacity failure and prevents admission. -/
theorem normalization_refusal_first (role : RouteRole) (d : Direction) (r : Route)
    (c : Capability) (p : PayloadSpec) (sm bm : Option Nat) (why : ProfileDiagnosis)
    (bad : normalizePayload d r sm (some p) (some role) = .error why) :
    prepareProfileSpec role d r c p sm bm = some why ∧
    setupProfileSpec role d r c p sm bm = some why ∧
    admitProfileSpec role d r c p sm bm = none := by
  simp [prepareProfileSpec, setupProfileSpec, admitProfileSpec, admitPayload, bad]
  split <;> simp_all

/-- For a normalized declaration the minimum diagnostic is exact in both checks.
Neither preparation nor setup can disguise a core refusal as a payload minimum. -/
theorem profile_minimum_iff (role : RouteRole) (d : Direction) (r : Route) (c : Capability)
    (p : PayloadSpec) (sm bm : Option Nat) (a : NormalizedPayload) (n : Nat)
    (ok : normalizePayload d r sm (some p) (some role) = .ok a) :
    let why : ProfileDiagnosis := ⟨r.number, .invalidArgument, .receiveMinimum n⟩
    let bad := failedSpecMinimum d a.route c a.spec bm = some n
    (prepareProfileSpec role d r c p sm bm = some why ↔ bad) ∧
    (setupProfileSpec role d r c p sm bm = some why ↔ bad) ∧
    (bad → admitProfileSpec role d r c p sm bm = none) := by
  cases h : failedSpecMinimum d a.route c a.spec bm <;>
    simp [prepareProfileSpec, setupProfileSpec, admitProfileSpec, admitPayload, ok, h]
  intro
  split <;> simp_all

/-- Exact success criteria include the E2E wire restriction and the two canonical
projections checked by admission, beyond the single-route setup diagnostic. -/
theorem profile_admission_iff (role : RouteRole) (d : Direction) (r : Route) (c : Capability)
    (p : PayloadSpec) (sm bm : Option Nat) (e : Bool) (a : NormalizedPayload)
    (ok : normalizePayload d r sm (some p) (some role) = .ok a) :
    (admitProfileSpec role d r c p sm bm e).isSome = true ↔
      setupProfileSpec role d r c p sm bm = none ∧
      (e = true → r.wire = .serialized) ∧
      a.route = effectiveRouteForSpec d r a.spec a.senderMin ∧
      routeMinimum a.route .sendOnly a.senderMin = a.spec.sendMin := by
  simp only [admitProfileSpec, admitPayload, setupProfileSpec, ok]
  cases hm : failedSpecMinimum d a.route c a.spec bm <;>
    cases hc : setup a.route c <;> simp <;> split <;> simp_all
  split <;> simp_all

/-- Operational receive checks are independent of the codec and the physical layout. -/
theorem receiveStatus_ok_iff (h : ProfileHandle) (s : Storage) (m : Delivery) :
    h.receiveStatus s m = .ok ↔ h.core.route.storage = s ∧ h.direction.hasReceiver = true ∧
      m ∈ h.core.capability.methods ∧ h.core.route.delivery = m := by
  simp [ProfileHandle.receiveStatus]
  grind

/-- For any storage, a successful bounded encode and a left inverse at the emitted bytes
give one typed decode, and opaque forwarding bypasses the decoder. -/
theorem encoded_round_trip (h : ProfileHandle) (m : Message) (enc : Encoder) (dec : Decoder)
    (size : Nat) (bs value : Bytes) (encoded : encodeProfile h size enc = .ok bs)
    (inverse : ∀ b, enc size = .ok b → dec b = .ok value)
    (body : m.payload = some bs) (tag : m.encoding = some h.core.route.encoding)
    (valid : h.core.route.accepts m = true) :
    h.acceptsSend m = true ∧
    readFrame h.core m true dec = ⟨.ok, 1, some { m with payload := some value }⟩ ∧
    readFrame h.core m false dec = ⟨.ok, 0, some m⟩ := by
  unfold encodeProfile at encoded
  split at encoded <;> try contradiction
  split at encoded <;> try contradiction
  split at encoded <;> try contradiction
  split at encoded <;> try contradiction
  rename_i b hb
  split at encoded <;> try contradiction
  cases encoded
  have decoded := inverse bs hb
  simp [ProfileHandle.acceptsSend, readFrame, valid, body, tag, Message.bytes, decoded]
  grind

/-- A present payload with another encoding remains forwardable. It cannot be sent as
a typed value or passed to this decoder. -/
theorem mismatched_forward_only (h : ProfileHandle) (m : Message) (bs : Bytes)
    (body : m.payload = some bs) (wrong : m.encoding ≠ some h.core.route.encoding)
    (carry : h.acceptsForward m = true) (dec : Decoder) :
    h.acceptsSend m = false ∧
    readFrame h.core m true dec = ⟨.invalidArgument, 0, none⟩ ∧
    readFrame h.core m false dec = ⟨.ok, 0, some m⟩ := by
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp carry).1).2
  simp [ProfileHandle.acceptsSend, body, wrong, readFrame, valid]

/-- A live Owned copy and a held loan yield the same read as the direct path for any
decoder, even one returning an error. The route comparison ignores only storage. -/
theorem held_reads_agree (o z : Handle) (a : Owned.Arena) (i : Nat) (p : Pool) (t : Ticket)
    (m : Message) (typed : Bool) (dec : Decoder) (bound : a.bound = some o.route)
    (same : z.route = { o.route with storage := .zeroCopy })
    (copy : Owned.read a i = some m) (loan : read z p t = some m) :
    Owned.readHeld o a i typed dec = readFrame o m typed dec ∧
    readHeld z p t typed dec = readFrame o m typed dec := by
  simp [Owned.readHeld, bound, copy, readHeld, loan, readFrame, same, Route.accepts,
    Route.effectiveExtents]

/-- Substituting a different route cannot consume a sender, expose a frame, or cancel
the original reservation in either arena. -/
theorem foreign_handle_inert (h : Handle) (a : Owned.Arena) (p : Pool) (i : Nat) (k : Key)
    (ev : Signal) (other : a.bound ≠ some h.route)
    (pool : p.bound ≠ (h.route, h.capability)) (live : p.port.closed = false) :
    Owned.send h a i ev = (.notFound, a) ∧ Owned.releaseSender h a i = none ∧
    submit h p k k.route ev = (.notFound, p) ∧ giveBack h p k = none := by
  simp [Owned.send, other, submit, pool, live, giveBack, lookup, guard, Owned.releaseSender]
  split <;> constructor <;> rfl

/-- A minimum error also wins over any core failure on the implicit-wire API. -/
theorem plain_minimum_first (d : Direction) (r : Route) (c : Capability)
    (sm bm : Option Nat) (a : NormalizedPayload) (n : Nat)
    (ok : normalizePayload d r sm none none = .ok a)
    (bad : failedSpecMinimum d a.route c a.spec bm = some n) :
    prepareProfile d r c sm bm = some ⟨r.number, .invalidArgument, .receiveMinimum n⟩ ∧
    setupProfile d r c sm bm = some ⟨r.number, .invalidArgument, .receiveMinimum n⟩ ∧
    admitProfileRoute d r c sm bm = none := by
  simp [prepareProfile, setupProfile, admitProfileRoute, admitPayload, ok, bad]
  split <;> simp_all

/-- A core preparation refusal survives element setup unchanged, including path and route. -/
theorem preparation_survives_setup (d : Direction) (r : Route) (c : Capability)
    (sm bm : Option Nat) (why : ProfileDiagnosis)
    (error : prepareProfile d r c sm bm = some why) : setupProfile d r c sm bm = some why := by
  unfold prepareProfile at error
  unfold setupProfile
  cases hn : normalizePayload d r sm none none with
  | error _ => simpa [hn] using error
  | ok a =>
    cases hm : failedSpecMinimum d a.route c a.spec bm with
    | some _ => simpa [hn, hm] using error
    | none =>
      cases hp : prepare a.route c <;> simp [hn, hm, setup, hp] at error ⊢
      exact error

/-- Successful owned release ends the allocation itself. Merely invalidating its
ticket would leave a dead block in the live list. Other identities are unchanged. -/
theorem owned_release_removes_block (h : Handle) (a b : Owned.Arena) (i : Nat)
    (ok : Owned.release h a i = some b) :
    b.live = a.live.filter (·.1 != i) ∧ b.live.lookup i = none ∧ b.next = a.next := by
  unfold Owned.release at ok
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, _, _, rfl⟩ := ok
  simp [Owned.erase, List.lookup_eq_none_iff]
  grind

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

/-- A fresh Classic value crossing to either frame store preserves the original message,
including its encoding. Reversing the crossing gives a distinct Classic owner, with both
temporary identities retired. A second attempt on the retired frame costs nothing. -/
theorem classic_round_trip (h : Handle) (m : Message) (into out : List Adapter.Offer)
    (forward : Adapter.reasons h .toFrame m into = [])
    (back : Adapter.reasons h .toClassic m out = []) :
    let start := Adapter.deposit {} .classic m
    let first := Adapter.cross h start 0 (some into) .delivered
    let last := Adapter.cross h first.2 1 (some out) .delivered
    first.1 = .downstream .delivered (some 1) ∧
    last.1 = .downstream .delivered (some 2) ∧
    last.2.live = [(2, ⟨.toFrame, none, m⟩)] ∧ last.2.ended = [1, 0] ∧
    last.2.copies = 2 ∧ last.2.allocations = 2 ∧
    Adapter.cross h last.2 1 (some out) .delivered = (.refused [.ended], last.2) := by
  have keep : m.payload.map (·.map Adapter.cross.idByte) = m.payload := by
    have same : Adapter.cross.idByte = id := rfl
    simp [same]
  have msg : { m with payload := m.payload.map (·.map Adapter.cross.idByte) } = m := by
    rw [keep]
  simp [Adapter.cross, Adapter.deposit, forward, back, msg, List.filter_cons]
  rfl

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

end UPProtocol.Profile.Transport.Routes

/-!
# Route-local transport losses and scheduled work

These are compositions of existing transitions. The caller supplies the binding between
an acquisition and a Streamer ordinal, and chooses when to notify a waiter. The two identity
spaces need not have the same numbers. No OS scheduling or delivery guarantee is assumed.
-/

namespace UPProtocol.Profile.Execution.Pump

open UPProtocol.Execution.Streamer
open UPProtocol.Profile.Transport.LoLa
open UPProtocol.Transport (Bytes)

/-- A newly reported malformed occurrence increments the primitive ledger and appends
exactly one terminal row. All prior rows are preserved, even at counter saturation. -/
theorem primitive_row (r : Route) (s : State) (room : s.occupied.length < r.capacity)
    (fresh : s.journal s.next = none) :
    let t := receiveFrame r s .malformed .available (some 0) .primitive {}
    let loss := Final.discarded ⟨r.id, .malformed, .primitive, none, none⟩
    t.primitive = s.next :: s.primitive ∧
    t.journal s.next = some loss ∧
    rows t = rows s ++ [(s.next, some loss)] ∧
    account r t s.next none .full .worker {} = t := by
  let t := receiveFrame r s .malformed .available (some 0) .primitive {}
  have facts : t.primitive = s.next :: s.primitive ∧ t.next = s.next + 1 ∧
      t.journal s.next = some (.discarded ⟨r.id, .malformed, .primitive, none, none⟩) ∧
      ∀ i < s.next, t.journal i = s.journal i := by
    simp [t, receiveFrame, foreign, receiveCore, Nat.not_le.mpr room, account,
      takeSlot, settle, fresh]
    intro i lt
    simp [Nat.ne_of_lt lt]
  obtain ⟨charge, count, saved, old⟩ := facts
  refine ⟨charge, saved, ?_, ?_⟩
  · change rows t = _
    simp only [rows, count, List.range_succ, List.map_append, List.map_singleton, saved]
    congr 1
    exact List.map_congr_left fun i mem => by rw [old i (List.mem_range.mp mem)]
  · change account r t s.next none .full .worker {} = t
    simp [account, saved]

/-- An arbitrary fresh disposition records the route, cause, counter owner and optional
failure detail. Only primitive ownership adds to the ledger. No subsequent call for
that ordinal changes any part of the state, even with conflicting detail or owner. -/
theorem loss_identity (r : Route) (s : State) (i : Nat) (f : Option Frame)
    (cause : UPProtocol.Execution.Streamer.Cause) (who : CounterOwner) (v : Reverse)
    (detail : Option FailureDetail) (fresh : s.journal i = none) :
    let t := account r s i f cause who v detail
    (∃ rpc, t.journal i = some (.discarded ⟨r.id, cause, who, rpc, detail⟩)) ∧
    t.primitive = (if who = .primitive then i :: s.primitive else s.primitive) ∧
    ∀ other input why owner rev evidence, account other t i input why owner rev evidence = t := by
  let t := account r s i f cause who v detail
  have saved : ∃ rpc, t.journal i = some (.discarded ⟨r.id, cause, who, rpc, detail⟩) := by
    simp [t, account, fresh, settle]
  refine ⟨saved, ?_, ?_⟩
  · simp [account, fresh, settle]
  · obtain ⟨rpc, entry⟩ := saved
    intro other input why owner rev evidence
    change account other t i input why owner rev evidence = t
    rw [account, entry]
    rfl

/-- Once a primitive has charged an ordinal, no later worker pass, including retries,
can relabel it, change its cause or take the credit. -/
theorem primitive_stable (r : Route) (s : State) (i : Nat)
    (why : UPProtocol.Execution.Streamer.Cause)
    (fresh : s.journal i = none) (budget : Nat) (es : List Input) :
    let t := account r s i none why .primitive {}
    let u := worker r t budget es
    u.journal i = some (.discarded ⟨r.id, why, .primitive, none, none⟩) ∧
    account r u i none .full .worker {} = u := by
  let t := account r s i none why .primitive {}
  have saved : t.journal i = some (.discarded ⟨r.id, why, .primitive, none, none⟩) := by
    simp [t, account, fresh, settle]
  have stable := (trace_invariant r t (es.take budget)).stable i _ saved
  refine ⟨stable, ?_⟩
  change account r (worker r t budget es) i none .full .worker {} = _
  unfold worker
  rw [account, stable]
  rfl

/-- Translating a physically refused envelope into a primitive malformed entry links
the two reports on the same route. Custody remains pending until the return completes. -/
theorem envelope_loss (cfg : ProfileSetup) (r : Route) (bs : Bytes)
    (parse : Bytes → Option UPProtocol.Profile.Transport.Metadata.Decoded)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok)
    (bad : UPProtocol.Transport.LoLa.inspectChecked cfg.core.limits cfg.core.base bs = none)
    (bound : cfg.core.handle.route.number = r.id) (room : 0 < r.capacity) :
    let rx := (pullLoop cfg parse false allowed { queue := [bs] } 1
      cfg.profileChecked.2.2.2.2.2.1).2
    let s := run r [{ event := .receiveFrame .malformed .available .primitive }]
    rx.counts = [(r.id, .envelope)] ∧ rx.pending = [(0, bs)] ∧ rx.releases.element = 0 ∧
    s.journal 0 = some (.discarded ⟨r.id, .malformed, .primitive, none, none⟩) ∧
    s.primitive = [0] ∧ counter s .malformed = 1 := by
  dsimp only
  rw [pullLoop_checked_refusal cfg bs parse false allowed bad]
  simp [bound, run, applyInput, step, receiveFrame, foreign, receiveCore, Nat.not_le.mpr room,
    account, settle, takeSlot, counter, total, rows, List.range_succ]

/-- Lack of owner credit denies acquisition. Project that result as leave-before-take,
so even a malformed candidate cannot create an ordinal or a loss at the worker. -/
theorem backpressure_no_charge (cfg : ProfileSetup) (rx : Receiver cfg) (r : Route) (s : State)
    (parse : Bytes → Option UPProtocol.Profile.Transport.Metadata.Decoded)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok)
    (bs : Bytes) (tail : List Bytes) (queued : rx.queue = bs :: tail)
    (full : cfg.budget.ownerLimit ≤ chargedOwners rx) (input : Ingress) :
    let result := pull cfg parse false rx
    result = (.ownerLimit, rx) ∧
    step r s none {} (.receiveFrame input
      (if result.1 == .ownerLimit then .leave else .available) .primitive) = s := by
  rw [pull_respects_owner_limit cfg parse false rx bs tail allowed queued full]
  simp [step, receiveFrame, receiveCore]

/-- One reserved worker event on each of two routes creates two separate rows even
when their ordinal, cause and counter owner coincide. The left cannot spend a second unit. -/
theorem distinct_route_charges (r q : Route) (different : r.id ≠ q.id)
    (left : 0 < r.capacity) (right : 0 < q.capacity) :
    let loss : Input := { event := .receiveFrame .malformed .available .primitive }
    let p := shared r q {} {} 1 1 [(true, loss), (true, loss), (false, loss)]
    p.spentLeft = 1 ∧ p.spentRight = 1 ∧ p.left.next = 1 ∧ p.right.next = 1 ∧
    p.left.journal 0 ≠ p.right.journal 0 ∧
    counter p.left .malformed = 1 ∧ counter p.right .malformed = 1 := by
  simp [shared, dispatch, applyInput, step, receiveFrame, foreign, receiveCore, takeSlot,
    Nat.not_le.mpr left, Nat.not_le.mpr right, account, settle, counter, total, rows,
    List.range_succ, different]

/-- A proof-level composition for a caller pairing acquisition i with Streamer ordinal j.
No finish event is issued unless the same route has actually completed the return. The
caller still owes the association of the two identities and the reported egress result. -/
def finishAfterReturn {cfg : ProfileSetup} (rx : Receiver cfg) (i : Nat) (r : Route)
    (s : State) (j : Nat) (result : Return) (wall : Option Nat) :
    Option (Receiver cfg × State) := do
  guard (cfg.core.handle.route.number == r.id)
  let done ← complete rx i
  return (done, step r s wall {} (.finish j result))

/-- A failed, future or duplicate return cannot authorize egress. This equivalence also
rules out a vacuous implementation that blocks every finish. -/
theorem finish_enabled_iff {cfg : ProfileSetup} (rx : Receiver cfg) (i : Nat) (r : Route)
    (s : State) (j : Nat) (result : Return) (wall : Option Nat) :
    (finishAfterReturn rx i r s j result wall).isSome = true ↔
      cfg.core.handle.route.number = r.id ∧ rx.pending.length ≤ cfg.budget.returnLimit ∧
      i < rx.next ∧ (rx.pending.lookup i).isSome = true := by
  rw [← complete_eligible]
  by_cases h : cfg.core.handle.route.number = r.id <;>
    cases hc : complete rx i <;> simp [finishAfterReturn, guard, h, hc]

/-- A release request alone leaves the observation counts unchanged. From a bounded,
issued and held acquisition the next return is enabled. It consumes one return, commits
the invoked faithful transfer and leaves no second finish available for that acquisition. -/
theorem return_before_commit {cfg : ProfileSetup} (rx : Receiver cfg) (i : Nat) (bs : Bytes)
    (r : Route) (s : State) (j : Nat) (t : Ticket) (wall : Option Nat)
    (bound : cfg.core.handle.route.number = r.id)
    (within : chargedOwners rx ≤ cfg.budget.ownerLimit) (issued : i < rx.next)
    (held : rx.held.lookup i = some bs) (pending : s.pending j = some t)
    (invoked : t.stage = .invoked) (fresh : s.journal j = none)
    (faithful : faithfulUnder r.semantics r t.frame t.carrier = true) :
    ∃ debt done u, release rx i = some debt ∧ debt.releases = rx.releases ∧
      debt.pending.lookup i = some bs ∧
      finishAfterReturn debt i r s j .success wall = some (done, u) ∧
      done.completions = ⟨i, r.id⟩ :: rx.completions ∧
      done.releases.binding = rx.releases.binding + 1 ∧
      chargedOwners done < chargedOwners debt ∧
      u.journal j = some (.forwarded t.carrier) ∧ u.pending j = none ∧
      u.physical = s.physical ++ [j] ∧ finishAfterReturn done i r u j .success wall = none := by
  obtain ⟨debt, sent, _, ok⟩ := release_always_succeeds rx i bs within held
  obtain ⟨same, history⟩ := request_not_counted rx debt i (.inl sent)
  have next : debt.next = rx.next ∧ debt.pending.lookup i = some bs := by
    simp only [release, held, Bind.bind, Option.bind, guard, pure] at sent
    split at sent <;> first | contradiction | cases sent <;> simp
  have possible := (complete_eligible debt i).2 ⟨ok, next.1.symm ▸ issued, by simp [next.2]⟩
  obtain ⟨done, completion⟩ := Option.isSome_iff_exists.mp possible
  obtain ⟨recorded, _, increment, gone⟩ := complete_emits_observation_once debt done i completion
  have less := (complete_frame debt done i completion).2.2.2.2.2.2
  obtain ⟨journal, physical, _, cleared, _⟩ := commit r s j t wall {} invoked fresh faithful
  refine ⟨debt, done, returned r s j t wall .success {}, sent, same, next.2,
    ?_, ?_, ?_, less, journal, cleared, physical, ?_⟩
  · simp [finishAfterReturn, guard, bound, completion, step, pending]
  · rw [recorded, history, bound]
  · rw [increment, same]
  · simp [finishAfterReturn, guard, bound, gone]

/-- An incarnation is credited only for an ordered completed pass. Reads, a stale pass
and an observation strictly past the threshold leave no opportunity for a late renewal. -/
theorem pass_boundary (p : PassMonitor) (stale : Nat) (old : stale ≠ p.incarnation)
    (live : p.stalled = false) :
    let limit := p.anchor + p.threshold
    let q := p.run [.access p.incarnation, .passCompleted stale limit, .observe (some limit)]
    q = p ∧ (q.step (.passCompleted p.incarnation limit)).passes = p.passes + 1 ∧
    q.run [.observe (some (limit + 1)), .passCompleted p.incarnation (limit + 1)] =
      { p with stalled := true } := by
  simp [PassMonitor.run, PassMonitor.step, old, live, Nat.not_lt.mpr (Nat.le_add_right _ _)]

namespace Waiter

open UPProtocol.Execution.Rpc

/-- The observation edge passed to the runtime is completion, never a queued request.
A stale tenure is still checked by the runtime even if the acquisition did complete. -/
def notifyReturn {cfg : ProfileSetup} (rx : Receiver cfg) (i : Nat)
    (s : Slot) (generation now : Nat) : Slot :=
  if (complete rx i).isSome then drive s generation now .notify else s

/-- No completion, no notification. Even a real completion cannot wake an old tenure. -/
theorem stale_or_spurious {cfg : ProfileSetup} (rx : Receiver cfg) (i : Nat)
    (s : Slot) (g now : Nat) (bad : complete rx i = none ∨ g ≠ s.tenure ∨ now < s.now) :
    notifyReturn rx i s g now = s := by
  rcases bad with h | h | h <;> simp [notifyReturn, drive, h]

/-- Timely return wakes exactly the currently registered target. The consumed acquisition
and a stale timer serial are both inert on replay. -/
theorem completion_wakes_once {cfg : ProfileSetup} (rx done : Receiver cfg) (i : Nat)
    (s : Slot) (r : Request) (reg : Registration) (serial : Nat)
    (completion : complete rx i = some done) (pending : s.outcome = none)
    (req : s.request = some r) (registered : s.reg = some reg)
    (timely : s.now ≤ r.start + r.ttl) (old : serial ≠ reg.serial) :
    let q := notifyReturn rx i s s.tenure s.now
    q.wakes = s.wakes ++ [reg.target] ∧ q.ready = false ∧ q.outcome = none ∧
    notifyReturn done i q q.tenure q.now = q ∧ active q r (.fire serial) = q := by
  have gone := (complete_emits_observation_once rx done i completion).2.2.2
  have eq : notifyReturn rx i s s.tenure s.now =
      { s with wakes := s.wakes ++ [reg.target], ready := false } := by
    simp [notifyReturn, completion, drive, closeIfExpired, pending, req, Nat.not_lt.mpr timely,
      active, activeCore, Action.async, progress, recheck, registered, wakeRetired]
  dsimp only
  rw [eq]
  exact ⟨rfl, rfl, pending, by simp [notifyReturn, gone], old_timer _ r reg serial registered old⟩

/-- Without a registration, repeated on-time notifications coalesce in the one latch.
A later registration drains it once and issues a fresh armed generation. -/
theorem coalesced_registration (s : Slot) (r : Request) (target : Nat)
    (pending : s.outcome = none) (req : s.request = some r) (empty : s.reg = none)
    (live : s.forgotten = false) (timely : s.now ≤ r.start + r.ttl) :
    let a := active s r .notify
    let b := active a r .notify
    let c := active b r (.register target)
    a = b ∧ b.ready = true ∧ b.wakes = s.wakes ∧ c.wakes = s.wakes ++ [target] ∧
    c.ready = false ∧ c.reg = some ⟨s.serial + 1, target, true⟩ := by
  simp [active, activeCore, Action.async, waitStep, progress, recheck, wakeRetired,
    empty, pending, req, live, Nat.not_lt.mpr timely]

/-- Deadline equality still permits cancellation. Strict lateness records expiry instead.
No subsequent notification or cleanup sequence can reverse the selected decision. -/
theorem cancellation_cut (s : Slot) (r : Request) (pass : Pass) (now : Nat)
    (es : List (Nat × Nat × Action)) (pending : s.outcome = none) (req : s.request = some r)
    (live : s.forgotten = false) (clock : s.now ≤ now) :
    let t := drive s s.tenure now (.abandon pass)
    (es.foldl (fun q a => drive q a.1 a.2.1 a.2.2) t).outcome =
      some (if r.start + r.ttl < now then .delivered (expiry s) else .abandoned) := by
  apply terminal_trace
  split
  · exact strict_past_deadline_always_expires s r now _ pending req clock ‹_›
  · rename_i timely
    simp [drive, Nat.not_lt.mpr clock, closeIfExpired, pending, req, timely,
      active, activeCore, Action.async, live, finish, UPProtocol.Execution.Rpc.release]

end Waiter

/-- For each cause bucket the exact count changes by one or zero. Saturation happens
after the addition. A prior primitive charge is never counted again by the worker. -/
theorem counter_delta (r : Route) (s : State) (room : s.occupied.length < r.capacity)
    (fresh : s.journal s.next = none) (why : UPProtocol.Execution.Streamer.Cause) :
    let t := receiveFrame r s .malformed .available (some 0) .primitive {}
    let n := total s fun x => match x with
      | some (.discarded l) => if bucket l.cause == bucket why then 1 else 0
      | _ => 0
    counter (account r t s.next none .full .worker {}) why =
      (min 0xffffffff (n + if bucket .malformed == bucket why then 1 else 0)).toUInt32 := by
  obtain ⟨_, _, appended, once⟩ := primitive_row r s room fresh
  dsimp only
  rw [once]
  simp [counter, total, appended]
  rfl

private def route : Route :=
  { id := 7, source := ⟨"a", 1, 1, 1, 32768⟩, ingress := .slot, capacity := 1 }

private def setup : Option ProfileSetup := do
  let h ← Transport.Routes.admitProfileRoute .receive
    { number := 7, source := ⟨"a", 1, 1, 1, 32768⟩, storage := .zeroCopy, fixed := true }
    { storage := .zeroCopy }
  rustSetup h { metadata := 8, payload := 64, alignment := 8 } 64 [] ⟨1, 1, 1⟩

/-- Native storage is required at both ends, irrespective of the direction of crossing.
For a complete declared representation, this is also sufficient when access is valid. -/
theorem native_legs_iff (r : Route) (n : NativeIdentity) (size slot : Nat)
    (declared : n.name ∈ r.names) (aligned : 0 < n.alignment) (access : r.nativePath ≠ .invalid) :
    checkNative r [n] n n (.native n.name size size slot) = none ↔
      r.ingress ≠ .bytes ∧ r.egress ≠ .bytes := by
  cases hi : r.ingress <;> cases he : r.egress <;>
    simp [checkNative, checkPayload, Route.legs, hi, he, Binding.storage,
      declared, aligned, access]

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

end UPProtocol.Profile.Execution.Pump
