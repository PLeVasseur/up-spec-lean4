import UPProtocol.Spec.Basics.UAttributes
import UPProtocol.Thm.Basics.Proto

/-!
# Classic validation at the descriptor boundary

## Main definitions
`decode?` handles presence and open enums. `rawOfDecoded`, `sendWireWith` and `sendBytesWith`
adapt protobuf wire decoding to checked submission. `executeSendWith` and `SendTrace.ReachableWith`
connect handover traces directly to `sendWith` inputs and stage order.

## Main theorems
`validation_iff` compares the decision to a separate relation. `invalid_first` orders refusal.
`sendWire_unknown_kind`, `sendBytes_malformed_stops_before_send` and
`sendBytes_writeMessage_eq_send` verify the lossless byte-to-submission boundary.
`traceValue_eq_knownPrefix`, `validWith_knownPrefix` and `sendWith_knownPrefix` bind default
validation and send to `knownPrefixPolicy`.
`success_iff_handed` classifies successful `Decision` outcomes, while `executeSendWith_decision`,
`invalid_never_handed`, `success_requires_handover`, `handed_error_possible` and
`runtime_ambiguous_exposure` prove handover necessity and loss ambiguity on reachable send traces.

## up-spec References
basics/uattributes.adoc:28–130,302–385,741–745,946–1132,
`def~umessage-send-validation-set~2`, `dsn~up-attributes-traceparent~3`,
`dsn~up-attributes-request-priority~2`, `req~uattributes-data-model-proto-read~2`,
`req~uattributes-data-model-proto-write~2`, basics/umessage.adoc:60–97,
`req~umessage-data-model-proto-read~1`, `req~umessage-data-model-proto-write~1`,
basics/upriority.adoc:28–60,
up-core-api/uprotocol/v1/uattributes.proto:29–130, umessage.proto:27–35,
up-l1/utransport.adoc:242–395,516–533, `dsn~utransport-send-refusal-order~1`,
`dsn~utransport-send-handed-over~1`.
-/

namespace UPProtocol.Basics

/-- Every message kind including the sentinel has its own descriptor inverse. -/
theorem kind_inverse (k : UMessageType) : kind? (descriptor k).1 = some k := by
  cases k <;> decide

/-- All retained fields, including present zero credentials and unknown statuses, survive. -/
theorem header_round_trip (a : UAttributes) : decode? (encode a) = some a := by
  cases a with
  | mk k i s t p ttl l tok r c tr enc =>
    cases enc with
    | none => simp [decode?, encode, rebind, kind_inverse]
    | some n =>
      have size : n.val < 2^32 := by omega
      simp [decode?, encode, rebind, kind_inverse, mergeEncoding?, Fin.val_ofNat, -Nat.reducePow,
        Nat.mod_eq_of_lt size, n.isLt]

/-- No over-wide payload encoding can enter the validated domain. -/
theorem width_refused (a : Raw) (n : Scalar32) (h : n.val ≥ 65536) :
    decode? { a with encoding := some [n] } = none := by
  simp [decode?, mergeEncoding?, Nat.not_lt.mpr h]

/-- Even when the final encoding fits, an earlier oversized occurrence fails the
enclosing read: a raw header never stands for a successful read past a bad occurrence. -/
theorem encoding_occurrence (a : Raw) (xs : List Scalar32) (n : Scalar32) (mem : n ∈ xs)
    (big : 65536 ≤ n.val) : decode? (withEncoding a xs) = none := by
  have bad : ¬ xs.all (fun k => decide (k.val < 65536)) :=
    fun h => Nat.not_lt.mpr big (of_decide_eq_true (List.all_eq_true.mp h _ mem))
  have ne : xs.isEmpty = false := by cases xs <;> simp_all
  cases k : kind? a.kind <;> simp [decode?, withEncoding, mergeEncoding?, bad, ne, k]

/-- A successful read accepted every recorded occurrence. -/
theorem decode_checked (a : Raw) (ns : List Scalar32) (u : UAttributes)
    (h : decode? { a with encoding := some ns } = some u) : ∀ n ∈ ns, n.val < 65536 := by
  intro n mem
  cases k : kind? a.kind with
  | none => simp [decode?, k] at h
  | some kd =>
    cases hm : mergeEncoding? ns with
    | none => simp [decode?, k, hm] at h
    | some m =>
      unfold mergeEncoding? at hm
      split at hm
      · rename_i ok
        exact of_decide_eq_true (List.all_eq_true.mp ok n mem)
      · cases hm

/-- An unrecognized signed type tag fails regardless of other fields. -/
theorem unknown_type (a : Raw) (h : a.kind < 0 ∨ 4 < a.kind) : decode? a = none := by
  have k : kind? a.kind = none := by
    unfold kind?
    repeat' first | rfl | split
    all_goals rename_i he; rw [he] at h; revert h; decide
  simp [decode?, k]

/-- A binary API cannot recover the presence of explicit zero. -/
theorem ttl_presence_loss : (none : Option Scalar32) ≠ some 0 ∧
    wireTtl none = wireTtl (some 0) ∧ Proto.scalar 48 0 = [] := by decide

/-- Normalization preserves the duration and expiry for every richer representation. -/
theorem ttl_semantics (t : Option Scalar32) (id : UUID) (now : Nat) :
    (wireTtl t).getD 0 = t.getD 0 ∧ id.expired (wireTtl t) now = id.expired t now := by
  cases t with
  | none => simp [wireTtl]
  | some n =>
    by_cases h : n = 0 <;> simp [wireTtl, Option.filter, h, UUID.expired]

/-- `originatePriority` and `rpcPriority` distinguish API omission, explicit zero and an
out-of-domain priority. -/
theorem priority_edges : (5 : Int32) ≤ 8 ∧ rpcPriority 8 = false ∧
    originatePriority none = 5 ∧ originatePriority (some .unspecified) = 0 := by decide

/-- Recognized API choices pass exactly when they satisfy the declared RPC floor. -/
theorem no_repair (p : UPriority) :
    rpcPriority (originatePriority (some p)) = p.isRpcEligible := by cases p <;> decide

/-- Independent present-address clause combining presence, validity, concreteness and role. -/
def addressRule (o : Option UUri) (r : UUri → Prop) : Prop :=
  ∃ u, o = some u ∧ u.wellFormed ∧ u.concrete ∧ r u

/-- The four type tables with their field-exclusivity clauses. -/
def kindRules (a : UAttributes) : Prop :=
  match a.kind with
  | .unspecified => False
  | .publish =>
    addressRule a.source UUri.topic ∧
    (∀ u, a.sink = some u → u.wellFormed ∧ u.authorityName ≠ "" ∧
      u.authorityName ≠ "*" ∧ u.typeId = 65535 ∧ u.instanceId = 65535 ∧
      u.major = 255 ∧ u.resourceId = 65535) ∧
    a.requestId = none ∧ a.commstatus = none ∧ a.permissionLevel = none ∧ a.token = none
  | .notification =>
    addressRule a.source UUri.topic ∧ addressRule a.sink UUri.reply ∧
    a.requestId = none ∧ a.commstatus = none ∧ a.permissionLevel = none ∧ a.token = none
  | .request =>
    addressRule a.source UUri.reply ∧ addressRule a.sink UUri.method ∧
    a.requestId = none ∧ a.commstatus = none ∧
    (a.priority = 5 ∨ a.priority = 6 ∨ a.priority = 7) ∧ 0 < a.ttl.val
  | .response =>
    addressRule a.source UUri.method ∧ addressRule a.sink UUri.reply ∧
    a.permissionLevel = none ∧ a.token = none ∧ ∃ i, a.requestId = some i ∧ i.isV7

/-- The common rows, ID requirement and kind tables. The field type enforces UInt16. -/
def sendRules (m : UMessage) : Prop :=
  ∃ a, m.attributes = some a ∧ (0 ≤ a.priority ∧ a.priority ≤ 7) ∧
    kindRules a ∧ (∃ i, a.id = some i ∧ i.isV7) ∧
    (∀ s, a.traceparent = some s → s.isEmpty ∨ traceValue s) ∧
    a.encoding.isSome = m.payload.isSome

/-- Each kind decision corresponds to its own endpoint and exclusivity clauses. -/
theorem shape_iff (a : UAttributes) : shape a ↔ kindRules a := by
  cases hk : a.kind <;>
    simp [shape, kindRules, hk, endpoint, publishSink, addressRule, rpcPriority,
      Option.any_eq_true, Option.all_eq_true, and_assoc, or_assoc]

/-- `traceValue` agrees identically with `traceValueKnownPrefix` on every string. -/
theorem traceValue_eq_knownPrefix (s : String) : traceValue s = traceValueKnownPrefix s := rfl

/-- `validWith knownPrefixPolicy` agrees identically with `valid`. -/
theorem validWith_knownPrefix (a : UAttributes) (hasPayload : Bool) :
    validWith knownPrefixPolicy a hasPayload = valid a hasPayload := rfl

/-- `sendWith knownPrefixPolicy` agrees identically with `send`. -/
theorem sendWith_knownPrefix (m : UMessage) (early : Option (RefusalCode × Nat))
    (inside : Bool) (failure : Option (RefusalCode × Nat)) :
    sendWith knownPrefixPolicy m early inside failure = send m early inside failure := rfl

/-- Both directions of Classic validation against the relational tables. -/
theorem validation_iff (m : UMessage) : canSend m ↔ sendRules m := by
  simp [canSend, valid, traceValueOptional, traceValue,
    traceValueKnownPrefix, priorityInDomain, shape_iff, sendRules, Option.any_eq_true,
    Option.all_eq_true, and_assoc]

/-- Encoding choice within the narrow type cannot change validation. -/
theorem opaque_encoding (a : UAttributes) (p : Bool) (i j : Id16) :
    valid { a with encoding := some i } p = valid { a with encoding := some j } p := rfl

/-- Every nonempty trace on a passing message meets the pinned grammar. -/
theorem valid_trace (a : UAttributes) (p : Bool) (s : String) (h : valid a p)
    (hs : a.traceparent = some s) (ne : s.isEmpty = false) : traceValue s := by
  simp only [valid, traceValueOptional, hs, ne, Option.all_some, Bool.false_or,
    Bool.and_eq_true] at h
  exact h.1.2

/-- Independently of version interpretation, a sent nonempty trace stays inside the
visible-ASCII header character domain: no NUL, space or control character in any field. -/
theorem valid_trace_chars (a : UAttributes) (p : Bool) (s : String) (h : valid a p)
    (hs : a.traceparent = some s) (ne : s.isEmpty = false) :
    ∀ c ∈ s.toList, 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7e := by
  have t := valid_trace a p s h hs ne
  simp only [traceValue, traceValueKnownPrefix, traceValueWithPolicy, Bool.and_eq_true] at t
  intro c hc
  have := List.all_eq_true.mp t.1 c hc
  simpa [headerChars] using this

/-- Any extension premise only strengthens the known-prefix reading. -/
theorem extension_premise (ext : List Char → Bool) (s : String) (h : traceValueWith ext s) :
    traceValue s := by
  simp only [traceValue, traceValueKnownPrefix, traceValueWith, traceValueWithPolicy,
    knownPrefixPolicy, Bool.and_eq_true] at h ⊢
  obtain ⟨hc, hm⟩ := h
  refine ⟨hc, ?_⟩
  split at hm
  · rename_i v t q f rest heq
    by_cases hv : v = ['0', '0'] <;> simp_all
  · simp at hm

/-- A malformed message wins over simultaneous contract and mapping failures. -/
theorem invalid_first (m : UMessage) (early late : Option (RefusalCode × Nat)) (inside : Bool)
    (h : ¬ sendRules m) : (send m early inside late).code = .invalidArgument := by
  have bad : canSendWith knownPrefixPolicy m = false := by
    have h1 : canSend m = false := Bool.eq_false_iff.mpr (mt (validation_iff m).mp h)
    simpa [canSendWith, canSend, validWith_knownPrefix] using h1
  simp [send, sendWith, bad, Decision.code]

/-- The priority-domain check applies to every message kind, including responses. -/
theorem unknown_priority (a : UAttributes) (p : Bool) (bad : a.priority < 0 ∨ 7 < a.priority) :
    valid a p = false := by
  have out : ¬ (0 ≤ a.priority ∧ a.priority ≤ 7) := by
    intro h
    exact bad.elim (Int32.not_lt.mpr h.1) (Int32.not_lt.mpr h.2)
  simp [valid, priorityInDomain, out]

/-- A passing request supplies a recognized class, so its copy passes the response domain. -/
theorem request_priority_domain (a : UAttributes) (p : Bool) (h : valid a p) :
    priorityInDomain a.priority := by
  simp [valid] at h
  grind

/-- Unknown kinds reach the same first-stage refusal even under competing failures. -/
theorem raw_unknown (a : Raw) (p : Option Proto.Bytes) (early late : Option (RefusalCode × Nat))
    (inside : Bool) (bad : a.kind < 0 ∨ 4 < a.kind) :
    sendRaw a p early inside late = .invalid := by
  simp [sendRaw, sendRawWith, unknown_type a bad, sendWith, canSendWith]

/-- Unset type cannot pass checked submission, even when its encoding fits. -/
theorem raw_unset (a : Raw) (p : Option Proto.Bytes) (early late : Option (RefusalCode × Nat))
    (inside : Bool) (zero : a.kind = 0) : sendRaw a p early inside late = .invalid := by
  have no : canSendWith knownPrefixPolicy ⟨decode? a, p⟩ = false := by
    cases h : a.encoding with
    | none => simp [canSendWith, decode?, zero, h, kind?, validWith, rebind, shape]
    | some ns =>
      cases hm : mergeEncoding? ns <;>
        simp [canSendWith, decode?, zero, h, kind?, hm, validWith, rebind, shape]
  simp [sendRaw, sendRawWith, sendWith, no]

/-- Classification of successful `Decision` outcomes: `Decision.code = .ok` holds iff `send`
returned `.handed m`. This characterizes only the `Decision` constructor and does not equate `Ok`
with wire handover: per `dsn~utransport-send-handed-over~1` (`up-l1/utransport.adoc:516–533`),
handover is necessary for `Ok` (`success_requires_handover`) but not sufficient, because a
`.runtime` error does not exclude prior wire exposure (for example a lost acknowledgement, modeled
with `.lostAck` in `Spec/Transport/Classic.lean`). -/
theorem success_iff_handed (m : UMessage) (early late : Option (RefusalCode × Nat))
    (inside : Bool) :
    (send m early inside late).code = .ok ↔ send m early inside late = .handed m := by
  unfold send sendWith
  repeat' split
  all_goals simp [Decision.code]
  · rename_i c _
    exact c.property
  · rename_i c _
    exact c.property

/-- Whether a stage-4 runtime failure occurred before or after wire handover. -/
inductive RuntimeStage where
  /-- Failed before handover (for example a disconnected link). -/
  | preHandover
  /-- Handed over to the underlying protocol delivery mechanism before failing (for example a lost
  acknowledgement). -/
  | postHandover
  deriving DecidableEq, BEq

/-- Execution record of one `sendWith` invocation, pairing the caller-observed `Decision` with
whether the message was handed over to the underlying protocol delivery mechanism
(`dsn~utransport-send-handed-over~1`, `up-l1/utransport.adoc:519–533`). Unreachable combinations
such as `⟨.handed m, false⟩` are excluded by `SendTrace.ReachableWith`, not by the type alone. -/
structure SendTrace where
  /-- Caller-observed completion decision. -/
  decision : Decision
  /-- Whether the message was handed over to the underlying protocol delivery mechanism. -/
  handedOver : Bool
  deriving DecidableEq, BEq

/-- Shared stage-ordered transition for `sendWith`: stages 1–3 (`invalid`, `earlier`, `outOfRange`)
always stop before handover (`handedOver = false`); a stage-4 runtime failure may occur either
before or after handover (`stage`); stage-5 completion (`.handed m`) follows handover. -/
def executeSendWith (policy : TraceExtensionPolicy) (m : UMessage)
    (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) (stage : RuntimeStage) : SendTrace :=
  if !canSendWith policy m then ⟨.invalid, false⟩
  else if let some (c, cause) := early then ⟨.earlier c cause, false⟩
  else if !inside then ⟨.outOfRange, false⟩
  else if let some (c, cause) := failure then
    ⟨.runtime c cause, stage == .postHandover⟩
  else ⟨.handed m, true⟩

/-- Default-policy stage-ordered send execution. -/
def executeSend (m : UMessage) (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) (stage : RuntimeStage) : SendTrace :=
  executeSendWith knownPrefixPolicy m early inside failure stage

/-- A `SendTrace` is reachable from `sendWith` inputs `(policy, m, early, inside, failure)` iff
some runtime-stage choice produces it via `executeSendWith`. -/
def SendTrace.ReachableWith (policy : TraceExtensionPolicy) (m : UMessage)
    (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) (t : SendTrace) : Prop :=
  ∃ stage : RuntimeStage, executeSendWith policy m early inside failure stage = t

/-- Reachability from default-policy `send` inputs. -/
abbrev SendTrace.Reachable (m : UMessage) (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) (t : SendTrace) : Prop :=
  t.ReachableWith knownPrefixPolicy m early inside failure

/-- Every step of `executeSendWith` projects to the exact `sendWith` decision. -/
theorem executeSendWith_decision (policy : TraceExtensionPolicy) (m : UMessage)
    (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) (stage : RuntimeStage) :
    (executeSendWith policy m early inside failure stage).decision =
      sendWith policy m early inside failure := by
  cases hc : canSendWith policy m <;> cases early <;> cases inside <;> cases failure <;>
    simp [executeSendWith, sendWith, hc]

/-- Every reachable send trace reports the exact `sendWith` decision for its inputs. -/
theorem reachable_decision (policy : TraceExtensionPolicy) (m : UMessage)
    (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) (t : SendTrace)
    (h : t.ReachableWith policy m early inside failure) :
    t.decision = sendWith policy m early inside failure := by
  obtain ⟨stage, rfl⟩ := h
  exact executeSendWith_decision policy m early inside failure stage

/-- An invalid message never reaches handover on any reachable trace. -/
theorem invalid_never_handed (policy : TraceExtensionPolicy) (m : UMessage)
    (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) (t : SendTrace)
    (hbad : canSendWith policy m = false)
    (hreach : t.ReachableWith policy m early inside failure) :
    t.handedOver = false ∧ t.decision = .invalid := by
  obtain ⟨stage, rfl⟩ := hreach
  simp [executeSendWith, hbad]

/-- `dsn~utransport-send-handed-over~1`: on any reachable trace of `sendWith`, completing with
`UCode.ok` requires passing validation, contract and domain stages and handing over the message. -/
theorem success_requires_handover (policy : TraceExtensionPolicy) (m : UMessage)
    (early : Option (RefusalCode × Nat)) (inside : Bool)
    (failure : Option (RefusalCode × Nat)) (t : SendTrace)
    (hreach : t.ReachableWith policy m early inside failure)
    (hok : t.decision.code = .ok) :
    t.handedOver = true ∧ canSendWith policy m = true ∧ early = none ∧ inside = true ∧
      failure = none ∧ t.decision = .handed m := by
  obtain ⟨stage, rfl⟩ := hreach
  cases hc : canSendWith policy m with
  | false => simp [executeSendWith, hc, Decision.code] at hok
  | true =>
    cases early with
    | some e =>
      simp only [executeSendWith, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Decision.code] at hok
      exact absurd hok e.1.property
    | none =>
      cases inside with
      | false => simp [executeSendWith, hc, Decision.code] at hok
      | true =>
        cases failure with
        | some f =>
          simp only [executeSendWith, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Decision.code] at hok
          exact absurd hok f.1.property
        | none =>
          simp [executeSendWith, hc]

/-- Handover is necessary for `Ok` but not sufficient: for any valid message `m`, a reachable
post-handover runtime error trace agrees with `send` and completes with non-`Ok`. -/
theorem handed_error_possible (m : UMessage) (hvalid : canSend m = true)
    (c : RefusalCode) (cause : Nat) :
    ∃ t : SendTrace,
      t.Reachable m none true (some (c, cause)) ∧
      t.handedOver = true ∧
      t.decision = .runtime c cause ∧
      send m none true (some (c, cause)) = .runtime c cause ∧
      t.decision.code ≠ .ok := by
  have hcan : canSendWith knownPrefixPolicy m = true := by
    simpa [canSendWith, canSend, validWith_knownPrefix] using hvalid
  refine ⟨executeSend m none true (some (c, cause)) .postHandover, ⟨.postHandover, rfl⟩, ?_, ?_,
    ?_, ?_⟩
  · simp [executeSend, executeSendWith, hcan]; decide
  · simp [executeSend, executeSendWith, hcan]
  · simp [send, sendWith, hcan]
  · simp [executeSend, executeSendWith, hcan, Decision.code]
    exact c.property

/-- For any valid message `m`, the exact same `.runtime c cause` decision from `send` is reachable
both before handover (e.g. disconnected link) and after handover (e.g. lost acknowledgement), so a
non-`Ok` completion does not prove absence of handover. -/
theorem runtime_ambiguous_exposure (m : UMessage) (hvalid : canSend m = true)
    (c : RefusalCode) (cause : Nat) :
    ∃ t1 t2 : SendTrace,
      t1.Reachable m none true (some (c, cause)) ∧
      t2.Reachable m none true (some (c, cause)) ∧
      t1.decision = send m none true (some (c, cause)) ∧
      t2.decision = send m none true (some (c, cause)) ∧
      t1.decision = .runtime c cause ∧
      t1.handedOver = false ∧
      t2.handedOver = true := by
  have hcan : canSendWith knownPrefixPolicy m = true := by
    simpa [canSendWith, canSend, validWith_knownPrefix] using hvalid
  refine ⟨executeSend m none true (some (c, cause)) .preHandover,
    executeSend m none true (some (c, cause)) .postHandover,
    ⟨.preHandover, rfl⟩, ⟨.postHandover, rfl⟩,
    executeSendWith_decision _ _ _ _ _ _, executeSendWith_decision _ _ _ _ _ _, ?_, ?_, ?_⟩
  · simp [executeSend, executeSendWith, hcan]
  · simp [executeSend, executeSendWith, hcan]; decide
  · simp [executeSend, executeSendWith, hcan]; decide

/-! ## Lossless wire-decoding to checked-submission boundary (`CA-01:B02`) -/

/-- `rawOfDecoded` is a lossless left inverse to `toDecoded` through `decode?`. -/
theorem decode_rawOfDecoded_toDecoded (a : UAttributes) :
    decode? (rawOfDecoded (toDecoded a)) = some a := by
  simpa [rawOfDecoded, toDecoded, encode, rebind] using header_round_trip a

/-- An unknown signed `kind` decoded from protobuf bytes fails checked submission (`sendWireWith`)
with `.invalid`, even under competing contract, domain or runtime failures. -/
theorem sendWire_unknown_kind (policy : TraceExtensionPolicy) (m : Proto.WireMessage)
    (early late : Option (RefusalCode × Nat)) (inside : Bool)
    (bad : m.attributes.kind < 0 ∨ 4 < m.attributes.kind) :
    sendWireWith policy m early inside late = .invalid := by
  have hdec : decode? (rawOfDecoded m.attributes) = none := unknown_type _ bad
  simp [sendWireWith, sendRawWith, hdec, sendWith, canSendWith]

/-- Malformed protobuf bytes fail decoding in `sendBytesWith` and stop with `none` before send
validation ever runs (`req~umessage-data-model-proto-read~1`). -/
theorem sendBytes_malformed_stops_before_send (d : Proto.Descriptor)
    (policy : TraceExtensionPolicy) (bs : Proto.Bytes)
    (early late : Option (RefusalCode × Nat)) (inside : Bool)
    (hbad : Proto.umessage? d bs = none) :
    sendBytesWith d policy bs early inside late = none := by
  simp [sendBytesWith, hbad]

/-- End-to-end write -> read -> submission coherence: bytes emitted by `Proto.writeMessage?` for a
typed message decode losslessly and yield the exact same `sendWith` decision. -/
theorem sendBytes_writeMessage_eq_send (policy : TraceExtensionPolicy) (a : UAttributes)
    (payload : Option Proto.Bytes) (bs : Proto.Bytes)
    (early late : Option (RefusalCode × Nat)) (inside : Bool)
    (hw : Proto.writeMessage? ⟨toDecoded a, payload⟩ = some bs) :
    sendBytesWith .current policy bs early inside late =
      some (sendWith policy ⟨some a, payload⟩ early inside late) := by
  have hrt := Proto.writeMessage_round_trip ⟨toDecoded a, payload⟩ bs hw
  simp [sendBytesWith, hrt, sendWireWith, sendRawWith, decode_rawOfDecoded_toDecoded]

-- Concrete #guard checks for T07 (single canonical traceparent parser), B06 (reachable valid-input
-- lost-ack vs pre-handover failure traces) and B02 (byte write/read -> checked submission).
private def samplePub (tr : Option String) : UMessage :=
  { attributes := some {
      kind := .publish
      id := some ⟨0x03E87000, 0x8000000000000001⟩
      source := some ⟨"device1", 1, 1, 1, 0x8001⟩
      traceparent := tr } }

private def sampleDown : RefusalCode := ⟨.unavailable, by decide⟩

private def preHandoverTrace : SendTrace :=
  executeSend (samplePub none) none true (some (sampleDown, 1)) .preHandover

private def lostAckTrace : SendTrace :=
  executeSend (samplePub none) none true (some (sampleDown, 1)) .postHandover

#guard canSend (samplePub none) = true
#guard preHandoverTrace.handedOver = false && lostAckTrace.handedOver = true
#guard preHandoverTrace.decision == send (samplePub none) none true (some (sampleDown, 1))
#guard lostAckTrace.decision == send (samplePub none) none true (some (sampleDown, 1))
#guard lostAckTrace.decision == .runtime sampleDown 1
#guard executeSend ⟨none, none⟩ none true (some (sampleDown, 1)) .postHandover == ⟨.invalid, false⟩

-- B02 end-to-end wire regressions: valid write->send, unknown kind refused at send, malformed
-- bytes stopping before send (`none`), and omitted/empty attributes failing validation at send.
#guard (do
  let a ← (samplePub none).attributes
  let bs ← Proto.writeMessage? ⟨toDecoded a, none⟩
  sendBytes .current bs none true none) = some (.handed (samplePub none))
#guard (Proto.umessage? .current [10, 2, 16, 99]).any (fun m => m.attributes.kind == 99)
#guard sendBytes .current [10, 2, 16, 99] none true none = some .invalid
#guard sendBytes .current [] none true none = some .invalid
#guard sendBytes .current [10, 0] none true none = some .invalid
#guard sendBytes .current (Proto.block 10 [96, 128, 128, 4]) none true none = none
#guard sendBytes .current [255] none true none = none
#guard traceValueWithPolicy (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true
#guard traceValueWithPolicy (fun _ ext => ext.isNone)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = false
#guard traceValueWith (fun cs => cs.isEmpty)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01" = true
#guard traceValueWith (fun cs => cs.isEmpty)
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-" = true
#guard traceValueWith (fun cs => cs == ['a', '-', 'b'])
  "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a-b" = true
#guard traceValue "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext" = false
#guard traceValue "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb" = false
#guard traceValue "00-00000000000000000000000000000000-00f067aa0ba902b7-01" = false
#guard traceValue "00-4bf92f3577b34da6a3ce929d0e0e4736-0000000000000000-01" = false
#guard (sendWith (fun _ ext => ext.isNone)
  (samplePub (some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"))
  none true none).code = .ok
#guard (sendWith (fun _ ext => ext.isNone)
  (samplePub (some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-"))
  none true none).code = .invalidArgument
#guard (send (samplePub (some "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext"))
  none true none).code = .invalidArgument
#guard (send (samplePub (some "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb"))
  none true none).code = .invalidArgument
#guard (send (samplePub (some "00-00000000000000000000000000000000-00f067aa0ba902b7-01"))
  none true none).code = .invalidArgument


/-! ## W0C-HAMMERFIX-A1 `H2-08`: later-version empty extension is a policy decision

The pinned W3C text (§3.2, commit `acab820…`) requires the later-version flags to end the value or
be followed by `-`, and leaves every later field unparsed, so a bare trailing `-` is not refused by
the version-independent validator. The default `knownPrefixPolicy` keeps accepting it; the opt-in
`nonEmptyExtensionPolicy` refuses it (`dsn~up-attributes-traceparent~3`). -/

/-- The opt-in strict policy refuses a present but empty extension, whatever the version. -/
theorem nonEmptyExtension_refuses_bare_hyphen (v : List Char) :
    nonEmptyExtensionPolicy v (some "") = false := rfl

/-- The opt-in strict policy accepts exactly the suffixes other than a bare trailing `-`. -/
theorem nonEmptyExtension_iff (v : List Char) (ext : Option String) :
    nonEmptyExtensionPolicy v ext = true ↔ ext ≠ some "" := by
  simp [nonEmptyExtensionPolicy]

/-- The default known-prefix policy keeps the pinned W3C reading of a bare trailing `-`. -/
theorem knownPrefix_accepts_bare_hyphen (v : List Char) :
    knownPrefixPolicy v (some "") = true := rfl

end UPProtocol.Basics
