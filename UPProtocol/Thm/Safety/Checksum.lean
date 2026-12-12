import UPProtocol.Spec.Safety.Checksum

/-!
# A single corrupted octet cannot keep the original checksum

## Main definitions
`crcBit` recovers the outgoing low bit from the next register’s top bit.

## Main theorems
`single_octet_detected` holds at every position for arbitrary prefixes and suffixes.

## up-spec References
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  `req~wire-e2e-common-crc-parameters~1`, `req~wire-e2e-common-serialized-coverage~1`
* safety/elements/up-rust/assumptions-of-use/e2e-threading-residuals-and-counters.adoc
  `aou~seooc-e2e-undetectable-faults-accepted~1`
-/

namespace UPProtocol.Safety

/-- A one-bit logical shift clears bit 63. -/
theorem shift_top_clear (r : UInt64) : (r >>> 1).toNat.testBit 63 = false := by
  rw [UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
  exact Nat.testBit_lt_two_pow r.toNat_lt

/-- Reflected polynomial bit 63 distinguishes the two feedback branches. -/
theorem feedback (r : UInt64) :
    (crcBit r).toNat.testBit 63 = decide (r.toNat % 2 = 1) := by
  unfold crcBit
  split
  · rw [UInt64.toNat_xor, Nat.testBit_xor, shift_top_clear]
    simp_all
    decide
  · rw [shift_top_clear]
    simp_all

/-- Undo a bit step by recovering both parity and the shifted register. -/
theorem crc_bit_injective (a b : UInt64) (h : crcBit a = crcBit b) : a = b := by
  have parity := congrArg (fun r : UInt64 => r.toNat.testBit 63) h
  simp only [feedback, decide_eq_decide] at parity
  have shifted : a >>> 1 = b >>> 1 := by
    by_cases p : a.toNat % 2 = 1
    · simp only [crcBit, p, parity.mp p, ite_true, UInt64.xor_left_inj] at h
      exact h
    · simp [crcBit, p, mt parity.mpr p] at h
      exact h
  have q := congrArg UInt64.toNat shifted
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at q
  apply UInt64.toNat_inj.mp
  omega

/-- Any fixed number of CRC shifts preserves inequality. -/
theorem shifts_injective (n : Nat) (a b : UInt64)
    (h : Nat.repeat crcBit n a = Nat.repeat crcBit n b) : a = b := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (crc_bit_injective _ _ h)

/-- Equal suffixes cannot cancel a difference between register states. -/
theorem suffix_injective (suffix : List UInt8) (a b : UInt64)
    (h : suffix.foldl crcByte a = suffix.foldl crcByte b) : a = b := by
  induction suffix generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    have same := ih (crcByte a x) (crcByte b x) h
    exact (UInt64.xor_left_inj x.toUInt64).mp (shifts_injective 8 _ _ same)

/-- Changing one arbitrary covered octet while retaining the tag is always detected. -/
theorem single_octet_detected (before after : List UInt8) (fault : OctetFault before after) :
    crc before ≠ crc after := by
  obtain ⟨pre, post, x, y, ne, rfl, rfl⟩ := fault
  intro eq
  simp only [crc, List.foldl_append, List.foldl_cons, UInt64.xor_left_inj] at eq
  have step := suffix_injective post _ _ eq
  have same := shifts_injective 8 _ _ step
  exact ne (UInt8.toUInt64_inj.mp ((UInt64.xor_right_inj _).mp same))

end UPProtocol.Safety
