import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Profile.Transport.ZeroCopy

/-!
# Profile Transport route minima, mismatch events and Zero-Copy completions

Proves (Rust serialized receive minimum 0 enforced in preparation and setup while
preserving PA4 send-only), (distinct encoding-mismatch vs payload-absence read
events and actor-specific Zero-Copy completion events independent of physical reclamation),
 (zero-size native admission and numeric serialized sender minima), and
(dependent `ProfileHandle` evidence tying `core.route = effectiveRoute`).

## Main theorems

* `serialized_receive_minimum_zero`, `receive_min_zero_enforced`, `send_only_pa4_preserved`,
  `zero_native_requires_zero_length`, `serialized_sender_min_positive`,
  `profile_handle_route_eq`, `admitted_profile_has_valid_message`,
  `serialized_receive_accepts_empty`
* `mismatch_distinct_from_absence`, `completion_unique_per_ticket`,
  `shared_slot_two_completions_one_reclaim`
-/

namespace UPProtocol.Profile.Transport.Routes

open UPProtocol.Transport
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.ZeroCopy

/-- On any serialized receive or bidirectional route, the derived receive minimum is 0
independently of `zeroLength`. -/
theorem serialized_receive_minimum_zero (dir : Direction) (h : dir.hasReceiver = true)
    (zl : Bool) : wireMinimum .serialized dir zl = 0 := by
  simp [wireMinimum, h]

/-- An incapable receive binding (`c.zeroLength = false`) is refused in both preparation
and setup with route identity and minimum `0` named. -/
theorem receive_min_zero_enforced (dir : Direction) (r : Route) (c : Capability)
    (hRec : dir.hasReceiver = true) (hSer : r.wire = .serialized)
    (hNoZero : c.zeroLength = false) :
    prepareProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ := by
  simp [prepareProfile, setupProfile, minimumSupported, wireMinimum, hRec, hSer, hNoZero]

/-- Send-only serialized routes with `zeroLength = false` and `c.zeroLength = false` pass the
minimum check whenever `1 ≤ r.maxBytes` and `1 ≤ c.maxBytes` (PA4 send-only case preserved,
). -/
theorem send_only_pa4_preserved (r : Route) (c : Capability)
    (hSer : r.wire = .serialized) (hR : r.zeroLength = false) (hC : c.zeroLength = false)
    (hRM : 1 ≤ r.maxBytes) (hCM : 1 ≤ c.maxBytes) :
    minimumSupported .sendOnly r c = true ∧ wireMinimum r.wire .sendOnly r.zeroLength = 1 := by
  simp [minimumSupported, wireMinimum, Direction.hasReceiver, hSer, hR, hC, hRM, hCM]

/-- A zero-size native layout requires `c.zeroLength = true` in every direction; an
incapable binding (`c.zeroLength = false`) is refused in preparation, setup, and
`admitProfileRoute` with `.receiveMinimum 0`. -/
theorem zero_native_requires_zero_length (dir : Direction) (r : Route) (c : Capability)
    (id align : Nat) (hNat : r.wire = .native id 0 align) (hNoZero : c.zeroLength = false) :
    prepareProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    setupProfile dir r c = some ⟨r.number, .invalidArgument, .receiveMinimum 0⟩ ∧
    admitProfileRoute dir r c = none := by
  simp [prepareProfile, setupProfile, admitProfileRoute, minimumSupported, wireMinimum,
    hNat, hNoZero]

/-- A serialized send-only route can declare an arbitrary positive sender minimum
`n > 1`; a route whose `maxBytes < n` is rejected with `.receiveMinimum n`. -/
theorem serialized_sender_min_positive (r : Route) (c : Capability) (n : Nat)
    (hSer : r.wire = .serialized) (hOver : r.maxBytes < n) :
    prepareProfile .sendOnly r c (some n) =
      some ⟨r.number, .invalidArgument, .receiveMinimum n⟩ ∧
    setupProfile .sendOnly r c (some n) =
      some ⟨r.number, .invalidArgument, .receiveMinimum n⟩ := by
  simp [prepareProfile, setupProfile, minimumSupported, wireMinimum, Direction.hasReceiver,
    hSer, Nat.not_le.mpr hOver]

/-- Every `ProfileHandle` carries dependent evidence equating `core.route` to the
effective route derived from `direction`, `declared`, and `senderMin`. -/
theorem profile_handle_route_eq (ph : ProfileHandle) :
    ph.core.route = effectiveRoute ph.direction ph.declared ph.senderMin :=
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

/-- Every admitted `ProfileHandle` on a concrete topic source (`resource ≥ 32768`,
`sink = none`) admits a concrete valid `Message` accepted by `ph.core.route` (non-vacuity
for both serialized and native representations, including zero-size native). -/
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
  have hSrcEq : ph.core.route.source = ph.declared.source := by
    rw [ph.routeEq]
    cases hw : ph.declared.wire with
    | serialized =>
      unfold effectiveRoute
      simp only [hw]
      split
      · rfl
      · cases ph.senderMin with
        | none => rfl
        | some n => cases n <;> rfl
    | native id size align =>
      unfold effectiveRoute
      simp only [hw]
      split <;> rfl
  have hSinkEq : ph.core.route.sink = none := by
    rw [ph.routeEq]
    cases hw : ph.declared.wire with
    | serialized =>
      unfold effectiveRoute
      simp only [hw]
      split
      · exact hNoSink
      · cases ph.senderMin with
        | none => exact hNoSink
        | some n => cases n <;> exact hNoSink
    | native id size align =>
      unfold effectiveRoute
      simp only [hw]
      split <;> exact hNoSink
  have hTopic' : 32768 ≤ ph.core.route.source.resource := by rw [hSrcEq]; exact hTopic
  let baseId : Id := ⟨0x03E87000, 0x8000000000000001⟩
  have hIdOk : baseId.valid = true := by decide
  cases hw : ph.core.route.wire with
  | serialized =>
    let m : Message :=
      { id := baseId, kind := .publish, source := ph.core.route.source, sink := none }
    refine ⟨m, ?_⟩
    simp [Route.accepts, Message.valid, Message.shape, Message.bodyValid, Message.bytes,
      hw, hIdOk, hSrc, hSinkEq, hTopic', m]
  | native id size align =>
    have hSizeLe : size ≤ ph.core.route.maxBytes := by
      unfold setup at hAdm
      rw [hPrep] at hAdm
      simp only [Option.orElse_none] at hAdm
      split at hAdm; · contradiction
      split at hAdm; · contradiction
      split at hAdm; · contradiction
      simp only [hw] at hAdm
      split at hAdm; · contradiction
      rename_i hCond
      by_cases hgt : size > ph.core.route.maxBytes
      · simp [hgt] at hCond
      · omega
    have hZeroOk : size = 0 → ph.core.route.zeroLength = true := by
      intro h0
      unfold setup at hAdm
      rw [hPrep] at hAdm
      simp only [Option.orElse_none] at hAdm
      split at hAdm; · contradiction
      split at hAdm; · contradiction
      split at hAdm; · contradiction
      simp only [hw] at hAdm
      split at hAdm; · contradiction
      rename_i hCond
      cases hz : ph.core.route.zeroLength with
      | true => rfl
      | false => simp [h0, hz] at hCond
    let m : Message :=
      { id := baseId, kind := .publish, source := ph.core.route.source, sink := none,
        encoding := some ph.core.route.encoding, payload := some (List.replicate size 0) }
    refine ⟨m, ?_⟩
    simp [Route.accepts, Message.valid, Message.shape, Message.bodyValid, Message.bytes,
      hw, hIdOk, hSrc, hSinkEq, hTopic', hEnc, hSizeLe, m]
    by_cases h0 : size = 0
    · left; exact hZeroOk h0
    · right; exact h0

/-- Serialized metadata admission on a receive route accepts a present empty payload even
when `r.zeroLength = false`. -/
theorem serialized_receive_accepts_empty (r : Route) (d : Decoded)
    (hSer : r.wire = .serialized)
    (hWire : d.wire = some .serialized) (hFam : d.family = some r.family)
    (hLay : d.layout = some r.metadataLayout) (hPres : d.present = some true) :
    compatible r d 0 = true := by
  simp [compatible, compatibleFor, wireMinimum, Direction.hasReceiver,
    hSer, hWire, hFam, hLay, hPres]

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
  simp [readFrameObserved, readFrame, acc1, acc2, hne, hnotNone, abs]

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
