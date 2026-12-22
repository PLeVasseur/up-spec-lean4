import UPProtocol.Spec.Basics.Status

/-!
# Priority assignments, status parsing and clock boundaries

## Main theorems
`priority_table`, `refusal_rejects_success` and `deadline_past`. The wire-format-agnostic
status domain is covered by `ucode?_ofUCode`, `ucode?_unrecognized`, `ofUCode_injective`,
`ofUCode_toInt`, `ofUCode_range`, `ofUCode_eq_zero_iff`, `UStatus.ucode?_eq_some_iff`,
`UStatus.ucode?_eq_none_iff` and, for any lawful `StatusCodec`, `StatusCodec.write?_sound`.

## up-spec References
basics/upriority.adoc, `def~upriority-classes~1`, up-core-api/uprotocol/v1/ucode.proto,
up-l2/api.adoc (invocation deadline).
-/

namespace UPProtocol.Basics

/-- Every canonical code survives the numeric projection, whatever the message and details
(`req~ustatus-data-model-impl~4`). -/
theorem ucode?_ofUCode (c : UCode) (m : Option String) (d : List Bytes) :
    (UStatus.mk (ofUCode c) m d).ucode? = some c := by
  cases c <;> rfl

/-- Unrecognized signed numbers, including negative ones, are never a canonical code
(`req~ustatus-data-model-impl~4`). -/
theorem ucode?_unrecognized :
    (UStatus.mk 17 none []).ucode? = none ∧ (UStatus.mk (-1) none []).ucode? = none := by
  decide

/-- Distinct canonical codes have distinct numbers. -/
theorem ofUCode_injective (a b : UCode) (h : ofUCode a = ofUCode b) : a = b := by
  have ha := ucode?_ofUCode a none []
  rw [h, ucode?_ofUCode] at ha
  exact (Option.some.inj ha).symm

/-- A status codec is lawful when every representable status it writes reads back exactly. -/
def StatusCodec.Lawful (c : StatusCodec) : Prop :=
  ∀ s, c.representable s = true → c.read? (c.write s) = some s

/-- The checked writer of a lawful codec only emits bytes that read back exactly. -/
theorem StatusCodec.write?_sound (c : StatusCodec) (h : c.Lawful) (s : UStatus) (bs : Bytes)
    (w : c.write? s = some bs) : c.read? bs = some s := by
  unfold StatusCodec.write? at w
  split at w
  · rename_i hr
    cases w
    exact h s hr
  · cases w

/-- The absent registration writes nothing and extracts nothing. -/
theorem StatusCodec.unsupported_inert (s : UStatus) (bs : Bytes) :
    StatusCodec.unsupported.write? s = none ∧ StatusCodec.unsupported.read? bs = none := by
  simp [StatusCodec.unsupported, StatusCodec.write?]

/-- All seven classes are described, with unchanged wire order and CS4 request floor. -/
theorem priority_table (p : UPriority) :
    (priorityGuide p).isSome = decide (1 ≤ p.rank ∧ p.rank ≤ 7) ∧
    p.isRpcEligible = decide (5 ≤ p.rank ∧ p.rank ≤ 7) := by cases p <;> decide

/-- Only a success is rejected at the failure port. -/
theorem refusal_rejects_success (c : UCode) : refusal? c = none ↔ c = .ok := by
  simp [refusal?]

/-- Any strictly later reading misses the deadline, regardless of the overrun. -/
theorem deadline_past (now deadline : MonotonicMs) (late : deadline < now) :
    isWithinDeadline now deadline = false := by
  simp [isWithinDeadline, Nat.not_le.mpr late]

/-! ## Systemic property wave SPW-1: exact priority guide table -/

/-- Only the unspecified class lacks guidance. -/
theorem priorityGuide_none_iff (p : UPriority) : priorityGuide p = none ↔ p = .unspecified := by
  cases p <;> simp [priorityGuide]

/-- Every named class carries guidance; the unspecified class carries none. -/
theorem priorityGuide_isSome_iff (p : UPriority) :
    (priorityGuide p).isSome = true ↔ p ≠ .unspecified := by
  cases p <;> simp [priorityGuide]

/-- Exact class table: each description and typical use belongs to exactly one class. -/
theorem priorityGuide_table (p : UPriority) (g : String × String) :
    priorityGuide p = some g ↔
      (p = .cs0 ∧ g = ("Low priority, with no assured bandwidth", "Bulk data transfer")) ∨
      (p = .cs1 ∧
        g = ("Default class when unset", "Generic, non-specific application-level events")) ∨
      (p = .cs2 ∧ g = ("Operations, Administration, and Management", "OAM traffic")) ∨
      (p = .cs3 ∧ g = ("Streaming of multimedia content", "Audio/Video frames")) ∨
      (p = .cs4 ∧
        g = ("Real-time interactive", "High-priority interactive traffic (RPC messages)")) ∨
      (p = .cs5 ∧ g = ("Important", "Signaling")) ∨
      (p = .cs6 ∧ g = ("Highest priority class", "Network control")) := by
  cases p <;> simp [priorityGuide, eq_comm]

/-- The default-class description names CS1 and no other class. -/
theorem priorityGuide_default_iff (p : UPriority) :
    (priorityGuide p).map (·.1) = some "Default class when unset" ↔ p = .cs1 := by
  cases p <;> simp [priorityGuide]

/-- The RPC typical use names CS4, the request floor, and no other class. -/
theorem priorityGuide_rpc_iff (p : UPriority) :
    (priorityGuide p).map (·.2) = some "High-priority interactive traffic (RPC messages)" ↔
      p = .cs4 := by
  cases p <;> simp [priorityGuide]

/-- Distinct classes never share guidance, so the guide identifies its class. -/
theorem priorityGuide_injective (p q : UPriority) (g : String × String)
    (hp : priorityGuide p = some g) (hq : priorityGuide q = some g) : p = q := by
  have h : priorityGuide p = priorityGuide q := hp.trans hq.symm
  cases p <;> cases q <;> first | rfl | simp [priorityGuide] at h

/-- Rank boundary: guidance starts exactly at rank 1 and is absent at rank 0. -/
theorem priorityGuide_isSome_iff_rank (p : UPriority) :
    (priorityGuide p).isSome = true ↔ 1 ≤ p.rank := by
  cases p <;> simp [priorityGuide, UPriority.rank]

/-! ## v0.7.0: canonical code numbers after the wire-format split -/

/-- The numeric form of a canonical code is its `ucode.proto` tag, read as a signed 32-bit number
(`req~ustatus-data-model-impl~4`). -/
theorem ofUCode_toInt (c : UCode) : (ofUCode c).toInt = c.toNat := by
  cases c <;> rfl

/-- Every canonical code number lies in `0..16`: never negative and never a retained
unrecognized number. -/
theorem ofUCode_range (c : UCode) : 0 ≤ (ofUCode c).toInt ∧ (ofUCode c).toInt ≤ 16 := by
  rw [ofUCode_toInt]
  cases c <;> simp [UCode.toNat]

/-- Only success has code number `0`. -/
theorem ofUCode_eq_zero_iff (c : UCode) : ofUCode c = 0 ↔ c = .ok :=
  ⟨fun h => ofUCode_injective c .ok h, fun h => h ▸ rfl⟩

/-- `UStatus.ucode?` is exactly the partial inverse of `ofUCode`: a status names a canonical
code precisely when its number is that code's number, whatever its message and details. -/
theorem UStatus.ucode?_eq_some_iff (s : UStatus) (c : UCode) :
    s.ucode? = some c ↔ s.code = ofUCode c := by
  constructor
  · intro h
    unfold UStatus.ucode? at h
    split at h
    · have hNat : s.code.toInt.toNat = c.toNat := by
        cases hc : c <;> (
          subst hc
          match hk : s.code.toInt.toNat with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
            rw [hk] at h
            simp [UCode.ofNat?] at h
            try rfl
          | k + 17 =>
            rw [hk] at h
            simp [UCode.ofNat?] at h)
      have hInt : s.code.toInt = (ofUCode c).toInt := by
        rw [ofUCode_toInt]
        omega
      exact Int32.toInt_inj.mp hInt
    · cases h
  · intro h
    obtain ⟨code, m, d⟩ := s
    dsimp only at h
    subst h
    exact ucode?_ofUCode c m d

/-- A status names no canonical code exactly when its number is negative or above `16`
(`req~ustatus-data-model-impl~4`). -/
theorem UStatus.ucode?_eq_none_iff (s : UStatus) :
    s.ucode? = none ↔ s.code.toInt < 0 ∨ 16 < s.code.toInt := by
  unfold UStatus.ucode?
  by_cases hNonneg : 0 ≤ s.code.toInt
  · simp only [hNonneg, ↓reduceIte]
    constructor
    · intro h
      right
      match hk : s.code.toInt.toNat with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
        rw [hk] at h; simp [UCode.ofNat?] at h
      | k + 17 => omega
    · intro h
      have hBig : 17 ≤ s.code.toInt.toNat := by omega
      match hk : s.code.toInt.toNat with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
      | k + 17 => rfl
  · simp only [hNonneg, ↓reduceIte]
    exact ⟨fun _ => Or.inl (by omega), fun _ => trivial⟩

end UPProtocol.Basics
