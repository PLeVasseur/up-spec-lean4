import UPProtocol.Spec.Profile.Transport.Metadata

/-!
# Profile ordered metadata admission and receive-side validation proofs

Universal both-polarity characterizations for `receivable` and complete error-constructor pinning
for `admissionFor` across all five `Failure` stages (`.decode`, `.required`, `.presence`, `.route`,
`.filter`) plus `.ok`.

## Main theorems

* `receivable_eq_valid_of_non_request`, `receivable_eq_valid_of_pos_ttl`,
  `receivable_true_of_valid`, `receivable_true_of_zero_ttl_request`,
  `receivable_false_of_zero_ttl_request_invalid`, `receivable_false_of_invalid_non_request`,
  `receivable_false_of_invalid_pos_ttl`.
* `admissionFor_parse_none`, `admissionFor_parse_some`, `admissionFor_bad_format`,
  `admissionFor_bad_fields`, `admissionFor_presence_mismatch`, `admissionFor_route_refused_send`,
  `admissionFor_route_refused_receive`, `admissionFor_filter_mismatch`, `admissionFor_ok`.
* `descriptorsMatch_iff`, `descriptorsMatch_wire_mismatch`, `descriptorsMatch_family_mismatch`,
  `descriptorsMatch_layout_mismatch`, `descriptorsMatch_of_compatibleFor`, `routeRefusal_decide`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/storage/issued-storage-and-metadata-admission.adoc`
  * `req~ssr-metadata-checks-ordered~1`
  * `req~ssr-metadata-checks-once~1`
* `safety/requirements/up-rust/up-l1/route-observation/ttl-judgement-and-rounding.adoc`
  * `req~ssr-qos-rpc-ttl-zero-server~2`
* `safety/requirements/up-rust/up-l1/wires/frame-metadata-contract.adoc`
  * `req~ssr-wire-metadata-format~1`
-/

namespace UPProtocol.Profile.Transport.Metadata

open UPProtocol.Transport

/-! ### `receivable` both-polarity universal theorems -/

/-- For every non-Request message, `receivable` coincides identically with `Message.valid`. -/
theorem receivable_eq_valid_of_non_request (m : Message) (hNe : m.kind ≠ .request) :
    receivable m = m.valid := by
  have hCond : (m.kind == UMessageType.request && m.ttl.getD 0 == 0) = false := by
    cases hk : m.kind with
    | request => exact absurd hk hNe
    | publish | notification | response | unspecified => rfl
  simp only [receivable, hCond, Bool.false_eq_true, ↓reduceIte]

/-- For every message with positive TTL (`m.ttl.getD 0 > 0`), `receivable` coincides identically
with `Message.valid`. -/
theorem receivable_eq_valid_of_pos_ttl (m : Message) (hPos : 0 < m.ttl.getD 0) :
    receivable m = m.valid := by
  have hNe0 : m.ttl.getD 0 ≠ 0 := by omega
  have hBeq : (m.ttl.getD 0 == 0) = false := beq_eq_false_iff_ne.mpr hNe0
  simp only [receivable, hBeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Every message accepted by `Message.valid` is also `receivable = true`. -/
theorem receivable_true_of_valid (m : Message) (hValid : m.valid = true) :
    receivable m = true := by
  have hCond : (m.kind == UMessageType.request && m.ttl.getD 0 == 0) = false := by
    cases hk : m.kind with
    | request =>
      by_cases hz : m.ttl.getD 0 = 0
      · simp [Message.valid, Message.shape, hk, hz] at hValid
      · have hBeq : (m.ttl.getD 0 == 0) = false := beq_eq_false_iff_ne.mpr hz
        simp [hBeq]
    | publish | notification | response | unspecified => rfl
  simp only [receivable, hCond, Bool.false_eq_true, ↓reduceIte]
  exact hValid

/-- A Request with TTL `0` (present or elided) is `receivable = true` whenever the message with
positive TTL `some 1` satisfies `Message.valid`. -/
theorem receivable_true_of_zero_ttl_request (m : Message) (hk : m.kind = .request)
    (hz : m.ttl.getD 0 = 0) (hRest : { m with ttl := some 1 }.valid = true) :
    receivable m = true := by
  have hCond : (m.kind == UMessageType.request && m.ttl.getD 0 == 0) = true := by
    rw [hk, hz]; rfl
  simp only [receivable, hCond, ↓reduceIte]
  exact hRest

/-- A Request with TTL `0` whose remaining fields fail `Message.valid` (under `ttl := some 1`)
is rejected with `receivable = false`. -/
theorem receivable_false_of_zero_ttl_request_invalid (m : Message) (hk : m.kind = .request)
    (hz : m.ttl.getD 0 = 0) (hInv : { m with ttl := some 1 }.valid = false) :
    receivable m = false := by
  have hCond : (m.kind == UMessageType.request && m.ttl.getD 0 == 0) = true := by
    rw [hk, hz]; rfl
  simp only [receivable, hCond, ↓reduceIte]
  exact hInv

/-- Any invalid non-Request message is rejected with `receivable = false`. -/
theorem receivable_false_of_invalid_non_request (m : Message) (hNe : m.kind ≠ .request)
    (hInv : m.valid = false) :
    receivable m = false := by
  rw [receivable_eq_valid_of_non_request m hNe, hInv]

/-- Any invalid message with positive TTL is rejected with `receivable = false`. -/
theorem receivable_false_of_invalid_pos_ttl (m : Message) (hPos : 0 < m.ttl.getD 0)
    (hInv : m.valid = false) :
    receivable m = false := by
  rw [receivable_eq_valid_of_pos_ttl m hPos, hInv]

/-! ### `admissionFor` complete 5-stage error-pinning and acceptance theorems -/

/-- When `parse t.metadata = none`, `admissionFor` stops immediately at Check 1 with
`.error .decode`. -/
theorem admissionFor_parse_none (dir : Direction) (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) (sm : Option Nat) (hNone : parse t.metadata = none) :
    admissionFor dir r parse t sm = .error .decode := by
  simp [admissionFor, hNone]

/-- When `parse t.metadata = some d`, `admissionFor` delegates directly to
`checkDecodedFor dir r d t.length sm`. -/
theorem admissionFor_parse_some (dir : Direction) (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) (sm : Option Nat) (d : Decoded) (hSome : parse t.metadata = some d) :
    admissionFor dir r parse t sm = checkDecodedFor dir r d t.length sm := by
  simp [admissionFor, hSome]

/-- Check 1 format guard: a decoded metadata format disagreeing with `r.metadataFormat` yields
`.error .decode`. -/
theorem admissionFor_bad_format (dir : Direction) (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) (sm : Option Nat) (d : Decoded) (hSome : parse t.metadata = some d)
    (hFmt : d.format ≠ r.metadataFormat) :
    admissionFor dir r parse t sm = .error .decode := by
  have hBeq : (d.format == r.metadataFormat) = false := beq_eq_false_iff_ne.mpr hFmt
  simp [admissionFor, hSome, checkDecodedFor, formatMatches, hBeq]

/-- Check 2 required-field guard: after format matches, `fieldsFor dir d = false` yields
`.error .required`. -/
theorem admissionFor_bad_fields (dir : Direction) (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) (sm : Option Nat) (d : Decoded) (hSome : parse t.metadata = some d)
    (hFmt : d.format = r.metadataFormat) (hFields : fieldsFor dir d = false) :
    admissionFor dir r parse t sm = .error .required := by
  simp [admissionFor, hSome, checkDecodedFor, formatMatches, hFmt, hFields]

/-- Check 3 presence guard: absent encoding with nonzero payload length yields
`.error .presence`. -/
theorem admissionFor_presence_mismatch (dir : Direction) (r : Route)
    (parse : Bytes → Option Decoded) (t : Transfer) (sm : Option Nat) (d : Decoded)
    (hSome : parse t.metadata = some d) (hFmt : d.format = r.metadataFormat)
    (hFields : fieldsFor dir d = true) (hEnc : d.attributes.encoding = none)
    (hLen : t.length ≠ 0) :
    admissionFor dir r parse t sm = .error .presence := by
  have hBne : (t.length != 0) = true := bne_iff_ne.mpr hLen
  simp [admissionFor, hSome, checkDecodedFor, formatMatches, hFmt, hFields, hEnc, hBne]

/-- Check 4 send-direction route guard: after Checks 1–3 pass, `compatibleFor .sendOnly = false`
yields `.error .route`. -/
theorem admissionFor_route_refused_send (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) (sm : Option Nat) (d : Decoded) (hSome : parse t.metadata = some d)
    (hFmt : d.format = r.metadataFormat) (hFields : fieldsFor .sendOnly d = true)
    (hPres : d.attributes.encoding.isSome = true ∨ t.length = 0)
    (hIncomp : compatibleFor .sendOnly r d t.length sm = false) :
    admissionFor .sendOnly r parse t sm = .error .route := by
  have hNotPres : (d.attributes.encoding.isNone && t.length != 0) = false := by
    rcases hPres with h | h
    · cases he : d.attributes.encoding with
      | none => simp [he] at h
      | some _ => simp
    · simp [h]
  simp only [admissionFor, hSome, checkDecodedFor, formatMatches, hFmt, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFields, hNotPres, hIncomp]
  rfl

/-! ### Step-four decision

v0.8.0 moved the agreement proof out of the `routeRefusal` body, so `Spec` holds definitions
only and every edit of `descriptorsMatch` elaborates there. -/

/-- The descriptor comparison holds exactly when all three components equal the route's. -/
theorem descriptorsMatch_iff (r : Route) (d : Decoded) :
    descriptorsMatch r d = true ↔
      d.wire = some r.wire ∧ d.family = some r.family ∧ d.layout = some r.metadataLayout := by
  simp [descriptorsMatch, foldDescriptors, and_assoc]

/-- A wire mismatch alone refuses the descriptors. -/
theorem descriptorsMatch_wire_mismatch (r : Route) (d : Decoded) (h : d.wire ≠ some r.wire) :
    descriptorsMatch r d = false := by
  simp [descriptorsMatch, foldDescriptors, h]

/-- A family mismatch alone refuses the descriptors. -/
theorem descriptorsMatch_family_mismatch (r : Route) (d : Decoded)
    (h : d.family ≠ some r.family) : descriptorsMatch r d = false := by
  simp [descriptorsMatch, foldDescriptors, h]

/-- A layout mismatch alone refuses the descriptors. -/
theorem descriptorsMatch_layout_mismatch (r : Route) (d : Decoded)
    (h : d.layout ≠ some r.metadataLayout) : descriptorsMatch r d = false := by
  simp [descriptorsMatch, foldDescriptors, h]

/-- Strict storage compatibility in either direction implies the descriptor match. -/
theorem descriptorsMatch_of_compatibleFor (dir : Direction) (r : Route) (d : Decoded)
    (n : Nat) (sm : Option Nat) (h : compatibleFor dir r d n sm = true) :
    descriptorsMatch r d = true := by
  simp only [compatibleFor, Bool.and_eq_true] at h
  simp [descriptorsMatch, foldDescriptors, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2]

/-- The per-direction step-four decision agrees with the stored-or-descriptor formulation:
receive needs no storage test because a compatible frame always matches its descriptors. -/
theorem routeRefusal_decide (dir : Direction) (r : Route) (d : Decoded) (len : Nat)
    (sm : Option Nat) :
    (routeRefusal dir r d len sm).decide =
      !(if compatibleFor dir r d len sm then true
        else dir != .sendOnly && descriptorsMatch r d) := by
  cases hc : compatibleFor dir r d len sm with
  | false => cases dir <;> simp [hc]
  | true =>
    have hD := descriptorsMatch_of_compatibleFor dir r d len sm hc
    cases dir <;> simp [hc, hD]

private theorem ite_of_true {α : Type} {c : Prop} (d : Decidable c) {a b : α} (h : c) :
    @ite α c d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_of_false {α : Type} {c : Prop} (d : Decidable c) {a b : α} (h : ¬c) :
    @ite α c d a b = b := by
  cases d with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

/-- Check 4 receive-direction route guard: after Checks 1–3 pass, `descriptorsMatch r d = false`
yields `.error .route`. -/
theorem admissionFor_route_refused_receive (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) (sm : Option Nat) (d : Decoded) (hSome : parse t.metadata = some d)
    (hFmt : d.format = r.metadataFormat) (hFields : fieldsFor .receive d = true)
    (hPres : d.attributes.encoding.isSome = true ∨ t.length = 0)
    (hDesc : descriptorsMatch r d = false) :
    admissionFor .receive r parse t sm = .error .route := by
  have hNotPres : (d.attributes.encoding.isNone && t.length != 0) = false := by
    rcases hPres with h | h
    · cases he : d.attributes.encoding with
      | none => simp [he] at h
      | some _ => simp
    · simp [h]
  have hRoute : (!descriptorsMatch r d) = true := by simp [hDesc]
  simp only [admissionFor, hSome, checkDecodedFor, formatMatches, hFmt, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFields, hNotPres]
  exact ite_of_true (routeRefusal .receive r d t.length sm) hRoute

/-- Check 5 filter guard: after Checks 1–4 pass, source or sink mismatch yields
`.error .filter`. -/
theorem admissionFor_filter_mismatch (dir : Direction) (r : Route)
    (parse : Bytes → Option Decoded) (t : Transfer) (sm : Option Nat) (d : Decoded)
    (hSome : parse t.metadata = some d) (hFmt : d.format = r.metadataFormat)
    (hFields : fieldsFor dir d = true)
    (hPres : d.attributes.encoding.isSome = true ∨ t.length = 0)
    (hComp : compatibleFor dir r d t.length sm = true)
    (hFilt : d.attributes.source ≠ r.source ∨ d.attributes.sink ≠ r.sink) :
    admissionFor dir r parse t sm = .error .filter := by
  have hNotPres : (d.attributes.encoding.isNone && t.length != 0) = false := by
    rcases hPres with h | h
    · cases he : d.attributes.encoding with
      | none => simp [he] at h
      | some _ => simp
    · simp [h]
  have hFiltB : (d.attributes.source != r.source || d.attributes.sink != r.sink) = true := by
    rcases hFilt with h | h
    · simp [bne_iff_ne.mpr h]
    · simp [bne_iff_ne.mpr h]
  have hNotRoute := @of_decide_eq_false _ (routeRefusal dir r d t.length sm)
    (by rw [routeRefusal_decide]; simp [hComp])
  simp only [admissionFor, hSome, checkDecodedFor, formatMatches, hFmt, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFields, hNotPres]
  rw [ite_of_false (routeRefusal dir r d t.length sm) hNotRoute]
  simp [hFiltB]

/-- Positive acceptance: when `parse t.metadata = some d` and all five ordered checks pass,
`admissionFor` returns `.ok d`. -/
theorem admissionFor_ok (dir : Direction) (r : Route) (parse : Bytes → Option Decoded)
    (t : Transfer) (sm : Option Nat) (d : Decoded) (hSome : parse t.metadata = some d)
    (hFmt : d.format = r.metadataFormat) (hFields : fieldsFor dir d = true)
    (hPres : d.attributes.encoding.isSome = true ∨ t.length = 0)
    (hComp : compatibleFor dir r d t.length sm = true)
    (hSrc : d.attributes.source = r.source) (hSink : d.attributes.sink = r.sink) :
    admissionFor dir r parse t sm = .ok d := by
  have hNotPres : (d.attributes.encoding.isNone && t.length != 0) = false := by
    rcases hPres with h | h
    · cases he : d.attributes.encoding with
      | none => simp [he] at h
      | some _ => simp
    · simp [h]
  have hNotRoute := @of_decide_eq_false _ (routeRefusal dir r d t.length sm)
    (by rw [routeRefusal_decide]; simp [hComp])
  simp only [admissionFor, hSome, checkDecodedFor, formatMatches, hFmt, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFields, hNotPres]
  rw [ite_of_false (routeRefusal dir r d t.length sm) hNotRoute]
  simp [hSrc, hSink]

end UPProtocol.Profile.Transport.Metadata
