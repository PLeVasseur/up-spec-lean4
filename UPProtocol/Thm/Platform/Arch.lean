import UPProtocol.Spec.Platform.Arch

/-! # Placement bounds and ABI agreement -/
namespace UPProtocol.Platform

/-- Both widths have the unsigned size used by the placement checker. -/
theorem address_size (t : TargetParams) :
    t.addressMax + 1 = 2 ^ t.width.bits ∧ t.layout.ptrBits = t.width.bits := by
  unfold TargetParams.addressMax TargetParams.layout Basics.Startup.TargetLayout.addressLimit
  cases t.width <;> constructor <;> rfl

/-- The stricter intake check bounds the entire reserved region. -/
theorem region_fits (t : TargetParams) (r : Basics.Startup.Region) (o : Basics.Startup.Object)
    (h : Basics.Startup.fitsOn t.layout o r) : fitsObject t r.base r.size = true := by
  have hb := h.1.1.1
  have hs := h.1.1.2.1
  have he := h.2.1
  unfold fitsObject TargetParams.addressMax
  apply decide_eq_true
  exact ⟨hb, by omega, h.2.2, he⟩

/-- An admitted target has a bounded alignment and a nonempty stack. -/
theorem target_caps (t : TargetParams) (h : t.coherent = true) :
    isPow2 t.routeAlignMax = true ∧ t.routeAlignMax ≤ t.alignmentMax ∧ 0 < t.stackBytes := by
  simp only [TargetParams.coherent, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-- Round-up cannot wrap or shrink the value. -/
theorem round_bounds (t : TargetParams) (n a grant v : Nat)
    (h : roundUp? t n a grant = some v) : n ≤ v ∧ v ≤ t.addressMax := by
  unfold roundUp? at h
  split at h
  · dsimp only at h
    split at h <;> simp_all <;> omega
  · contradiction

/-- A successful native lookup pins both the host and the complete descriptor. -/
theorem native_unique (t : TargetParams) (xs : List NativeAbiDescriptor)
    (a : NativeAbiDescriptor) (h : nativeAbi t xs a = true) :
    a.width = t.width ∧ a.endian = t.endian ∧ xs.filter (fun b => b.tag == a.tag) = [a] := by
  simp only [nativeAbi, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨w, e, reg, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨w, e, reg⟩

/-- Byte order mismatch precludes direct native access. -/
theorem endian_mismatch (t : TargetParams) (xs : List NativeAbiDescriptor)
    (a : NativeAbiDescriptor) (h : a.endian ≠ t.endian) : nativeAbi t xs a = false := by
  simp [nativeAbi, h]

/-- The optimized remainder agrees with divisibility at every power-of-two alignment. -/
theorem mask_remainder (address exponent : Nat) :
    address &&& (2 ^ exponent - 1) = address % (2 ^ exponent) :=
  Nat.and_two_pow_sub_one_eq_mod _ _

/-- Independent participants admitted for the same registry key agree on the entire layout. -/
theorem native_agreement (t u : TargetParams) (xs : List NativeAbiDescriptor)
    (a b : NativeAbiDescriptor) (same : a.tag = b.tag)
    (ha : nativeAbi t xs a = true) (hb : nativeAbi u xs b = true) : a = b := by
  have left := (native_unique t xs a ha).2.2
  rw [same, (native_unique u xs b hb).2.2] at left
  exact (List.cons.inj left).1.symm

/-- The unchecked mathematical sum can be reduced before adding its residues. -/
theorem residue_sum (x y d : Nat) :
    (x % d + y % d) % d = (x + y) % d := (Nat.add_mod x y d).symm

/-- Accepted rounding always lands on an actual multiple of the requested alignment. -/
theorem round_multiple (t : TargetParams) (n a grant v : Nat)
    (h : roundUp? t n a grant = some v) : v % a = 0 := by
  unfold roundUp? at h
  split at h
  · next valid =>
    have pos : 0 < a := by
      simp only [isPow2, Bool.and_eq_true, decide_eq_true_eq] at valid
      exact valid.1.1
    dsimp only at h
    split at h
    · have hv := Option.some.inj h
      rw [← hv, Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
      rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt n pos)), Nat.mod_self]
    · contradiction
  · contradiction

end UPProtocol.Platform
