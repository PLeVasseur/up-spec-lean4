import UPProtocol.Spec.Basics.UAttributes

/-!
# Classic validation at the descriptor boundary

## Main definitions
`decode?` handles presence and open enums. `canSend` checks one complete message.

## Main theorems
`validation_iff` compares the decision to a separate relation. `invalid_first` orders refusal.

## up-spec References
basics/uattributes.adoc:99–137,221–234,613–632,756–792,859–885,
`def~umessage-send-validation-set~2`, `dsn~up-attributes-traceparent~3`,
`dsn~up-attributes-request-priority~2`, basics/upriority.adoc:26–58,
up-core-api/uprotocol/v1/uattributes.proto:29–129, umessage.proto:27–34,
up-l1/utransport.adoc:252–310, `dsn~utransport-send-refusal-order~1`.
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

/--  distinguishes API omission, explicit zero and an out-of-domain priority. -/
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

/-- Both directions of Classic validation against the relational tables. -/
theorem validation_iff (m : UMessage) : canSend m ↔ sendRules m := by
  simp [canSend, valid, priorityInDomain, shape_iff, sendRules, Option.any_eq_true,
    Option.all_eq_true, and_assoc]

/-- Encoding choice within the narrow type cannot change validation. -/
theorem opaque_encoding (a : UAttributes) (p : Bool) (i j : Id16) :
    valid { a with encoding := some i } p = valid { a with encoding := some j } p := rfl

/-- Every nonempty trace on a passing message meets the pinned grammar. -/
theorem valid_trace (a : UAttributes) (p : Bool) (s : String) (h : valid a p)
    (hs : a.traceparent = some s) (ne : s.isEmpty = false) : traceValue s := by
  simp [valid, hs, ne] at h
  grind

/-- Independently of version interpretation, a sent nonempty trace stays inside the
visible-ASCII header character domain: no NUL, space or control character in any field. -/
theorem valid_trace_chars (a : UAttributes) (p : Bool) (s : String) (h : valid a p)
    (hs : a.traceparent = some s) (ne : s.isEmpty = false) :
    ∀ c ∈ s.toList, 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7e := by
  have t := valid_trace a p s h hs ne
  simp only [traceValue, traceValueWith, Bool.and_eq_true] at t
  intro c hc
  have := List.all_eq_true.mp t.1 c hc
  simpa using this

/-- Any extension premise only strengthens the known-prefix reading. -/
theorem extension_premise (ext : List Char → Bool) (s : String) (h : traceValueWith ext s) :
    traceValue s := by
  simp only [traceValue, traceValueWith, Bool.and_eq_true] at h ⊢
  obtain ⟨hc, hm⟩ := h
  refine ⟨hc, ?_⟩
  split at hm
  · rename_i v t q f rest heq
    by_cases hv : v = ['0', '0'] <;> simp_all
  · simp at hm

/-- A malformed message wins over simultaneous contract and mapping failures. -/
theorem invalid_first (m : UMessage) (early late : Option (RefusalCode × Nat)) (inside : Bool)
    (h : ¬ sendRules m) : (send m early inside late).code = .invalidArgument := by
  have bad : canSend m = false := Bool.eq_false_iff.mpr (mt (validation_iff m).mp h)
  simp [send, bad, Decision.code]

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
  simp [sendRaw, unknown_type a bad, send, canSend]

/-- Unset type cannot pass checked submission, even when its encoding fits. -/
theorem raw_unset (a : Raw) (p : Option Proto.Bytes) (early late : Option (RefusalCode × Nat))
    (inside : Bool) (zero : a.kind = 0) : sendRaw a p early inside late = .invalid := by
  have no : canSend ⟨decode? a, p⟩ = false := by
    cases h : a.encoding with
    | none => simp [canSend, decode?, zero, h, kind?, valid, rebind, shape]
    | some ns =>
      cases hm : mergeEncoding? ns <;>
        simp [canSend, decode?, zero, h, kind?, hm, valid, rebind, shape]
  simp [sendRaw, send, no]

/-- The projection is successful exactly on handover of the complete submitted message. -/
theorem success_iff_handed (m : UMessage) (early late : Option (RefusalCode × Nat))
    (inside : Bool) :
    (send m early inside late).code = .ok ↔ send m early inside late = .handed m := by
  unfold send
  repeat' split
  all_goals simp [Decision.code]
  · rename_i c _
    exact c.property
  · rename_i c _
    exact c.property

end UPProtocol.Basics
