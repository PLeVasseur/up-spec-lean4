import UPProtocol.Spec.Basics.UAttributes

/-!
# Classic validation at the descriptor boundary

## Main definitions
`decode?` handles presence and open enums. `canSend` checks one complete message.

## Main theorems
`validation_iff` compares the decision to a separate relation. `invalid_first` orders refusal.

## up-spec References
basics/uattributes.adoc:99–117,206–258,346,413,483,616,742–943,
`def~umessage-send-validation-set~1`, `dsn~up-attributes-traceparent~2`.
basics/upriority.adoc:69–109, up-core-api/uprotocol/v1/uattributes.proto:29–129,
umessage.proto:27–34, up-l1/utransport.adoc:163–167,262, `dsn~utransport-send-refusal-order~1`.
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
      simp [decode?, encode, rebind, kind_inverse, Fin.val_ofNat, -Nat.reducePow,
        Nat.mod_eq_of_lt size, n.isLt]

/-- No over-wide payload encoding can enter the validated domain. -/
theorem width_refused (a : Raw) (n : Scalar32) (h : n.val ≥ 65536) :
    decode? { a with encoding := some n } = none := by
  simp [decode?, Nat.not_lt.mpr h]

/-- An unrecognized signed type tag fails regardless of other fields. -/
theorem unknown_type (a : Raw) (h : a.kind < 0 ∨ 4 < a.kind) : decode? a = none := by
  have k : kind? a.kind = none := by
    unfold kind?
    repeat' first | rfl | split
    all_goals rename_i he; rw [he] at h; revert h; decide
  simp [decode?, k]

/-- A01-S06. A binary API cannot recover the presence of explicit zero. -/
theorem ttl_presence_loss : (none : Option Scalar32) ≠ some 0 ∧
    wireTtl none = wireTtl (some 0) ∧ Proto.scalar 48 0 = [] := by decide

/-- Normalization preserves the duration and expiry for every richer representation. -/
theorem ttl_semantics (t : Option Scalar32) (id : UUID) (now : Nat) :
    (wireTtl t).getD 0 = t.getD 0 ∧ id.expired (wireTtl t) now = id.expired t now := by
  cases t with
  | none => simp [wireTtl]
  | some n =>
    by_cases h : n = 0 <;> simp [wireTtl, Option.filter, h, UUID.expired]

/-- A01-S02. Rank alone accepts an unknown priority and explicit zero differs from omission. -/
theorem priority_edges : (5 : Int32) ≤ 8 ∧ rpcPriority 8 = false ∧
    originatePriority none = 5 ∧ originatePriority (some .unspecified) = 0 := by decide

/-- Recognized API choices pass exactly when they satisfy the declared RPC floor. -/
theorem no_repair (p : UPriority) :
    rpcPriority (originatePriority (some p)) = p.isRpcEligible := by cases p <;> decide

/-- Independent present-address clause combining presence, validity, concreteness and role. -/
def addressRule (o : Option UUri) (r : UUri → Prop) : Prop :=
  ∃ u, o = some u ∧ u.wellFormed ∧ u.concrete ∧ r u

/-- The four tables from lines 766–911, with their field-exclusivity clauses. -/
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
  ∃ a, m.attributes = some a ∧ kindRules a ∧ (∃ i, a.id = some i ∧ i.isV7) ∧
    (∀ s, a.traceparent = some s → s.isEmpty ∨ traceValue s) ∧
    a.encoding.isSome = m.payload.isSome

/-- Each kind decision corresponds to its own endpoint and exclusivity clauses. -/
theorem shape_iff (a : UAttributes) : shape a ↔ kindRules a := by
  cases hk : a.kind <;>
    simp [shape, kindRules, hk, endpoint, publishSink, addressRule, rpcPriority,
      Option.any_eq_true, Option.all_eq_true, and_assoc, or_assoc]

/-- Both directions of Classic validation against the relational tables. -/
theorem validation_iff (m : UMessage) : canSend m ↔ sendRules m := by
  simp [canSend, valid, shape_iff, sendRules, Option.any_eq_true, Option.all_eq_true, and_assoc]

/-- Encoding choice within the narrow type cannot change validation. -/
theorem opaque_encoding (a : UAttributes) (p : Bool) (i j : Id16) :
    valid { a with encoding := some i } p = valid { a with encoding := some j } p := rfl

/-- Every nonempty trace on a passing message meets the pinned grammar. -/
theorem valid_trace (a : UAttributes) (p : Bool) (s : String) (h : valid a p)
    (hs : a.traceparent = some s) (ne : s.isEmpty = false) : traceValue s := by
  simp [valid, hs, ne] at h
  grind

/-- A malformed message wins over simultaneous contract and mapping failures. -/
theorem invalid_first (m : UMessage) (early late : Option (UCode × Nat)) (inside : Bool)
    (h : ¬ sendRules m) : (send m early inside late).code = .invalidArgument := by
  have bad : canSend m = false := Bool.eq_false_iff.mpr (mt (validation_iff m).mp h)
  simp [send, bad, Decision.code]

end UPProtocol.Basics
