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

private def req : UAttributes :=
  { kind := .request, id := some (V7.mk 1000 0 1).pack, source := some ⟨"", 1, 1, 1, 0⟩
    sink := some ⟨"", 1, 1, 1, 1⟩, priority := 5, ttl := 1, permissionLevel := some 0 }
private def wire : WireId := ⟨1, 2, 3⟩

#guard !textFits (2^32) (2^32)
#guard textFits 65536 65536
#guard originate .compact [] [] req none == .ok
#guard originate .compact [] [] { req with token := some "x" } none == .resourceExhausted
#guard originate .standard [] [] { req with token := some "" } none == .invalidArgument
#guard originate .standard [] [] { req with traceparent := some "" } none == .invalidArgument
#guard originate .ecu [] [] { req with token := some (String.ofList (List.replicate 513 'x')) }
       none == .resourceExhausted
#guard originate .largeToken [2] [] { req with encoding := some 2 } (some []) == .ok
#guard originate .largeToken [] [] { req with encoding := some 2 } (some []) == .invalidArgument
#guard originate .standard [2] [] { req with encoding := some 2 } none == .invalidArgument
#guard !encodingAllowed [65535] [65535] 65535
#guard encodingAllowed [] [61440] 61440
#guard decodeExact wire wire (fun _ => some (encode req, none, 0)) [] == some ⟨some req, none⟩
#guard (decodeExact wire wire (fun _ => some (encode req, none, 0)) [1]).isNone
#guard (resolveEndpoint "a" .all ⟨"", 1, 1, 1, 0⟩ (·.authorityName == "b")).isNone
#guard (resolveEndpoint "a" .all ⟨"", 1, 1, 1, 0⟩ (·.authorityName == "a")).isSome
#guard Registry.carried 0 req && !Registry.carried 0 { req with permissionLevel := none }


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

#guard textBudget (2^32,2^32) (2^32-1) 0 == .ok &&
       textBudget (0,0) (2^32-1) 0 == .resourceExhausted &&
       textBudget (0,0) (2^32) 0 == .outOfRange && textBudget (0,0) 1 (2^32) == .outOfRange
#guard [511,512,513].all fun n =>
  let token := String.ofList (List.replicate n 'x')
  let code := originate .ecu [] [] {req with token := some token} none
  match tokenFromBytes .ecu token.toUTF8 with
  | .ok s => n ≤ 512 && s == token && code == .ok
  | .error c => n == 513 && c == .resourceExhausted && code == c
#guard let base := "01-0123456789abcdef0123456789abcdef-0123456789abcdef-01-"
       let trace := base ++ String.ofList (List.replicate 72 'x')
       trace.utf8ByteSize == 128 &&
         originate .ecu [] [] {req with traceparent := some trace} none == .ok &&
         originate .ecu [] [] {req with traceparent := some (trace ++ "x")} none ==
           .resourceExhausted
#guard let pub : UAttributes :=
         {kind := .publish, id := req.id, source := some ⟨"a",1,1,1,32769⟩}
       originate .compact [] [] {pub with token := some "x"} none == .invalidArgument &&
         originate .ecu [] [] {req with
           kind := .unspecified
           token := some (String.ofList (List.replicate 513 '\x00'))} none == .invalidArgument &&
         ["","*","b"].all fun host =>
           let x := {pub with sink := some {UUri.all with authorityName := host}}
           (resolveIngress (.remote "a" (some "a")) host .all (some .all) x).isSome == (host == "b")

theorem first_refusal (c : Checks) (bad : c.valid = false) :
    refusal c = .invalidArgument := by simp [refusal, bad]

theorem ingress_approved (origin : Ingress) (host : String) (src : UUri)
    (dst : Option UUri) (sec : Option Scalar32) (token : Option String)
    (allow : UAttributes → Bool) (a x : UAttributes) (body : Bool)
    (ok : authorizeIngress origin host src dst sec token allow a body = some x) :
    allow x = true ∧ x.permissionLevel = sec ∧ x.token = token := by
  simp [authorizeIngress, Option.filter_eq_some_iff] at ok
  exact ⟨ok.2.1.1.2, ok.2.1.2, ok.2.2⟩

#guard Registry.permits 5 0 (some 2) && !Registry.permits 5 5 (some 0)
#guard Registry.permits 5 5 none && !Registry.permits 5 0 (some 6)
#guard ([1,2,3,4,5,6,7] : List Id16).all Registry.assignedEncoding
#guard !encodingAllowed [8] [8] 8 && !encodingAllowed [57344] [57344] 57344
#guard encodingAllowed [] [0] 0 && !encodingAllowed [] [] 0
#guard !validToken "a\x00b" && !validToken "a\nb" && !validToken "a\x7fb"
#guard [0x85,0x61c,0x200f,0x2028,0x202e,0x2069].all (fun n => !tokenChar (Char.ofNat n))
theorem utf8_token : tokenFromBytes .ecu "résumé".toUTF8 = .ok "résumé" := rfl
#guard [#[0xc0,0x80], #[0xed,0xa0,0x80], #[0xe2,0x82], #[0xff]].all fun a =>
  match tokenFromBytes .ecu ⟨a⟩ with
  | .error .invalidArgument => true
  | _ => false
#guard (resolveEndpoint "a" .all ⟨"b",1,1,1,0⟩ (fun _ => true)).isNone
#guard let auth := fun origin => authorizeIngress origin "b" .all (some .all)
         (some 0) none (fun _ => true) req false
       (auth (.remote "a" none)).isNone && (auth (.remote "a" (some "b"))).isNone &&
         (auth (.remote "a" (some "a"))).any fun a =>
           a.source.any (·.authorityName == "a") && a.sink.any (·.authorityName == "b")
#guard refusal { valid := false, openRoute := false } == .invalidArgument
#guard refusal { stable := false, intact := false } == .aborted
#guard refusal { intact := false, size := 1 } == .dataLoss
#guard refusal { size := 1 } == .outOfRange
#guard refusal { size := 1, capacity := 1 } == .resourceExhausted
#guard refusal { size := 1, capacity := 1, available := 1 } == .ok
set_option maxRecDepth 4096 in
theorem checked_uri_matrix :
    checkedUri (String.ofList (List.replicate 129 'a')) 1 1 1 0 = .error .hostLength ∧
    checkedUri "" 65536 1 1 0 = .error .typeWidth ∧
    checkedUri "" 1 65536 1 0 = .error .instanceWidth ∧
    checkedUri "" 1 0 1 0 = .error .zeroInstance ∧
    checkedUri "" 1 1 256 0 = .error .versionWidth ∧
    checkedUri "" 1 1 1 65536 = .error .resourceWidth := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem malformed_authority (host : String) (small : host.utf8ByteSize ≤ 128)
    (nonempty : host.isEmpty = false) (invalid : UUri.hostOnly host = false) :
    checkedUri host 1 1 1 0 = .error .grammar := by
  simp [checkedUri, Nat.not_lt.mpr small, nonempty, invalid]

#guard match checkedUri "*" 65535 65535 255 65535 with
       | .ok u => u == .all
       | .error .hostLength | .error .grammar | .error .typeWidth | .error .instanceWidth
       | .error .zeroInstance | .error .versionWidth | .error .resourceWidth => false
#guard match checkedUri "bad/path" 1 1 1 0 with
       | .error .grammar => true
       | _ => false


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
