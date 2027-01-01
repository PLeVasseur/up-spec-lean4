import UPProtocol.Spec.Basics.Identity
import UPProtocol.Spec.Basics.Envelope

/-! # Grammar, presence and refusal boundaries -/
namespace UPProtocol.Basics

/-- Even a parser that accepts the bytes cannot change the negotiated grammar. -/
theorem wrong_grammar (a b : WireId) (p : Bytes → Option (Raw × Option Bytes × Nat))
    (input : Bytes) (h : a ≠ b) : decodeExact a b p input = none := by
  simp [decodeExact, guard, h]

/-- In particular, a valid prefix cannot hide trailing bytes. -/
theorem short_decode (a : WireId) (raw : Raw) (body : Option Bytes) (n : Nat)
    (input : Bytes) (h : n ≠ input.length) :
    decodeExact a a (fun _ => some (raw, body, n)) input = none := by
  simp [decodeExact, guard, h]

/-- No private agreement can originate a reserved value. -/
theorem reserved_encoding (xs ys : List Id16) (n : Id16)
    (h : Registry.encodingClass n = .reserved) : encodingAllowed xs ys n = false := by
  simp [encodingAllowed, h]

/-- No profile widens the credential budget above the hosted upper bound. -/
theorem capacity_ceiling (p : Capacity) :
    (capacities p).1 ≤ 4096 ∧ (capacities p).2 ≤ 128 := by cases p <;> simp [capacities]

/-- Both the destination and the counter must accommodate the entire text. -/
theorem text_bounds (n cap : Nat) (h : textFits n cap) : n ≤ cap ∧ n < 2^32 := by
  simpa [textFits] using h

/-- Only the checked representation can be originated. -/
theorem originated_valid (p : Capacity) (xs ys : List Id16) (a : UAttributes)
    (body : Option Bytes) (h : originate p xs ys a body = .ok) :
    validWith nonEmptyExtensionPolicy a body.isSome = true := by
  simp only [originate] at h
  split at h
  · contradiction
  · split at h
    · rename_i refused
      rw [h] at refused
      contradiction
    · split at h <;> simp_all

/-- Authorization is applied to the exact endpoint returned to the caller. -/
theorem authorized_endpoint (host : String) (f u v : UUri) (auth : UUri → Bool)
    (h : resolveEndpoint host f u auth = some v) :
    auth v = true ∧ f.checkedMatch v = some true := by
  unfold resolveEndpoint at h
  split at h <;> simp_all
  all_goals grind

/-- Diagnostics are invariant under arbitrary changes of credentials and tracing fields. -/
theorem secret_independent (s : UCode) (a b : UAttributes) (body : Option Bytes) :
    diagnostic s ⟨some a, body⟩ = diagnostic s ⟨some b, body⟩ := rfl


theorem cap_bounds (n caller : Nat) (t : Option Nat) (ok : Registry.permits n caller t) :
    caller ≤ t.getD n ∧ t.getD n ≤ n := by simpa [Registry.permits] using ok

theorem width_first (limits : Nat × Nat) (n m : Nat) (huge : n ≥ 2^32 ∨ m ≥ 2^32) :
    textBudget limits n m = .outOfRange := by simp [textBudget, huge]

theorem no_overflow_scan (p : Capacity) (b : ByteArray) (huge : b.size ≥ 2^32) :
    tokenFromBytes p b = .error .outOfRange := by
  simp [tokenFromBytes, textBudget, huge]

theorem no_oversize_scan (p : Capacity) (b : ByteArray) (fits : b.size < 2^32)
    (large : b.size > (capacities p).1) :
    tokenFromBytes p b = .error .resourceExhausted := by
  simp [tokenFromBytes, textBudget, Nat.not_le.mpr fits, large]

theorem first_refusal (c : Checks) (bad : c.valid = false) :
    refusal c = .invalidArgument := by simp [refusal, bad]

theorem ingress_approved (origin : Ingress) (host : String) (src : UUri)
    (dst : Option UUri) (sec : Option Scalar32) (token : Option String)
    (allow : UAttributes → Bool) (a x : UAttributes) (body : Bool)
    (ok : authorizeIngress origin host src dst sec token allow a body = some x) :
    allow x = true ∧ x.permissionLevel = sec ∧ x.token = token := by
  simp [authorizeIngress, Option.filter_eq_some_iff] at ok
  exact ⟨ok.2.1.1.2, ok.2.1.2, ok.2.2⟩

theorem malformed_authority (host : String) (small : host.utf8ByteSize ≤ 128)
    (nonempty : host.isEmpty = false) (invalid : UUri.hostOnly host = false) :
    checkedUri host 1 1 1 0 = .error .grammar := by
  simp [checkedUri, Nat.not_lt.mpr small, nonempty, invalid]


theorem assigned_range (n : Id16) : Registry.assignedEncoding n ↔ 1 ≤ n.val ∧ n.val ≤ 7 := by
  simp [Registry.assignedEncoding]

theorem token_controls (s : String) (ok : validToken s) (c : Char) (h : c ∈ s.toList) :
    32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 159 < c.toNat) := by
  simp only [validToken, Bool.and_eq_true, List.all_eq_true] at ok
  have allowed := ok.2 c h
  simp only [tokenChar, decide_eq_true_eq] at allowed
  exact ⟨allowed.1, allowed.2.1⟩

theorem ingress_requires_source (o : Ingress) (h : String) (f : UUri) (dst : Option UUri)
    (a : UAttributes) (absent : a.source = none) : resolveIngress o h f dst a = none := by
  simp [resolveIngress, absent]

theorem observation_redacted (a : UAttributes) :
    (observeIngress a).token = none ∧ (observeIngress a).permissionLevel = none := ⟨rfl,rfl⟩

end UPProtocol.Basics

namespace UPProtocol.Wires.E2E

/-- A supplied locality and its projection have the same context after validation. -/
theorem projection_agrees (l : Locality) (given : l ≠ .missing) :
    E2E.context l = Configured.context (.ofLocality l) := by
  cases l <;> simp_all [E2E.context, Configured.context, Configured.ofLocality]

/-- A missing declaration cannot participate, even on an unconfigured endpoint. -/
theorem missing_declaration (s : String) : E2E.context .missing ≠ some s := by
  simp [E2E.context]

/-- A malformed name never falls back to explicit absence. -/
theorem invalid_locality (s : String) (bad : authority s = none) :
    E2E.context (.named s) = none ∧ Configured.context (.name s) = none := by
  simp [E2E.context, Configured.context, bad]

/-- Valid names round-trip on both sides of a locality comparison. -/
theorem named_locality (s t : String) (ok : s.isEmpty = false) (good : authority s = some t) :
    E2E.context (.named s) = some t ∧ Configured.context (.name s) = some t := by
  simp [E2E.context, Configured.context, ok, good]

end UPProtocol.Wires.E2E
