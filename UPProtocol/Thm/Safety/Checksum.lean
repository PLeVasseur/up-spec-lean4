import UPProtocol.Spec.Safety.Checksum
import UPProtocol.Thm.Wires.Profile

/-!
# A single corrupted octet cannot keep the original checksum

## Main definitions
`crcBit`, `crcByte` and `crc` delegate directly to canonical Layer 2 `UPProtocol.Wires.E2E`.

## Main theorems
`single_octet_detected` holds at every position for arbitrary prefixes and suffixes as a
direct corollary of `UPProtocol.Wires.E2E.single_byte_detected`.

## up-spec References
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  `req~wire-e2e-common-crc-parameters~1`, `req~wire-e2e-common-serialized-coverage~1`
* safety/elements/up-rust/assumptions-of-use/e2e-threading-residuals-and-counters.adoc
  `aou~seooc-e2e-undetectable-faults-accepted~1`
-/

namespace UPProtocol.Safety

private theorem uint64_ofBitVec_inj {a b : BitVec 64}
    (h : UInt64.ofBitVec a = UInt64.ofBitVec b) : a = b := by
  have := congrArg UInt64.toBitVec h
  simpa using this

private theorem uint64_toBitVec_inj {a b : UInt64}
    (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem uint8_toBitVec_inj {a b : UInt8}
    (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Undo a bit step by delegating to `Wires.E2E.bit_step_injective`. -/
theorem crc_bit_injective (a b : UInt64) (h : crcBit a = crcBit b) : a = b :=
  uint64_toBitVec_inj (Wires.E2E.bit_step_injective (uint64_ofBitVec_inj h))

/-- Any fixed number of CRC shifts preserves inequality. -/
theorem shifts_injective (n : Nat) (a b : UInt64)
    (h : Nat.repeat crcBit n a = Nat.repeat crcBit n b) : a = b := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (crc_bit_injective _ _ h)

private theorem foldl_crcByte_toBitVec (suffix : List UInt8) (r : UInt64) :
    (suffix.foldl crcByte r).toBitVec =
      (suffix.map UInt8.toBitVec).foldl Wires.E2E.feed r.toBitVec := by
  induction suffix generalizing r with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, crcByte, UInt64.toBitVec_ofBitVec]

/-- Equal suffixes cannot cancel a difference between register states. -/
theorem suffix_injective (suffix : List UInt8) (a b : UInt64)
    (h : suffix.foldl crcByte a = suffix.foldl crcByte b) : a = b := by
  have hbv := congrArg UInt64.toBitVec h
  rw [foldl_crcByte_toBitVec, foldl_crcByte_toBitVec] at hbv
  exact uint64_toBitVec_inj (Wires.E2E.suffix_injective (suffix.map UInt8.toBitVec) hbv)

/-- Changing one arbitrary covered octet while retaining the tag is always detected. -/
theorem single_octet_detected (before after : List UInt8) (fault : OctetFault before after) :
    crc before ≠ crc after := by
  obtain ⟨pre, post, x, y, ne, rfl, rfl⟩ := fault
  intro eq
  have hbv := uint64_ofBitVec_inj eq
  simp only [List.map_append, List.map_cons] at hbv
  exact Wires.E2E.single_byte_detected (pre.map UInt8.toBitVec) (post.map UInt8.toBitVec)
    (fun h => ne (uint8_toBitVec_inj h)) hbv

-- Standard CRC-64/XZ check value `"123456789"` = `0x995DC9BBDF1939FA` agrees with Layer 2.
#guard crc ("123456789".toUTF8.toList) == 0x995DC9BBDF1939FA
#guard bigEndian 4 0x75B13AE9 == [0x75, 0xB1, 0x3A, 0xE9]
#guard number [0x75, 0xB1, 0x3A, 0xE9] == 0x75B13AE9

end UPProtocol.Safety
