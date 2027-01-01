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

* `receive_min_zero_enforced`, `send_only_pa4_preserved`,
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

private theorem orNone {α : Type} (a : Option α) (b : Unit → Option α) :
    a.orElse b = none ↔ a = none ∧ b () = none := by
  cases a <;> simp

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

/-- On typed sends the writing wire owns the identifier. Raw carrying preserves it. -/
theorem writing_identifier (ph : ProfileHandle) (m : Message)
    (accepted : ph.acceptsSend m = true) (present : m.payload.isSome = true) :
    m.encoding = some ph.core.route.encoding := by
  cases he : m.payload <;> simp [ProfileHandle.acceptsSend, he] at present accepted
  exact accepted.2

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

end NativeRegression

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
  split; · simpa only [UPProtocol.Transport.ZeroCopy.back_port] using gone
  split; · exact gone
  split
  · rename_i w hw
    have other : k ≠ t.key := by
      intro e
      exact retired_lookup h p _ w old (e ▸ hw)
    split; · simpa only [UPProtocol.Transport.ZeroCopy.back_port] using gone
    split; · simpa only [UPProtocol.Transport.ZeroCopy.back_port] using gone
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
  | giveBack k => simpa only [UPProtocol.Transport.ZeroCopy.back_port] using gone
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

/-- Native storage is required at both ends, irrespective of the direction of crossing.
For a complete declared representation, this is also sufficient when access is valid. -/
theorem native_legs_iff (r : Route) (n : NativeIdentity) (size slot : Nat)
    (declared : n.name ∈ r.names) (aligned : 0 < n.alignment) (access : r.nativePath ≠ .invalid) :
    checkNative r [n] n n (.native n.name size size slot) = none ↔
      r.ingress ≠ .bytes ∧ r.egress ≠ .bytes := by
  cases hi : r.ingress <;> cases he : r.egress <;>
    simp [checkNative, checkPayload, Route.legs, hi, he, Binding.storage,
      declared, aligned, access]

end UPProtocol.Profile.Execution.Pump
