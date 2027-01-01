import UPProtocol.Spec.Prelude

/-!
# Eclipse uProtocol — Prelude Theorems

Machine-checked round-trip and boundary lemmas for `UPProtocol.Spec.Prelude`.
-/

namespace UPProtocol

/-- Every canonical `UCode` round-trips faithfully through its canonical numeric tag. -/
theorem ucode_of_nat_to_nat (c : UCode) : UCode.ofNat? c.toNat = some c := by
  cases c <;> rfl

/-- Only tags `0..16` decode to a `UCode`. -/
theorem ucode_of_nat_out_of_range (n : Nat) (h : n > 16) : UCode.ofNat? n = none := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
  | n + 17 => rfl

/-- Exact deadline equality (`nowMs = deadlineMs`) is accepted by `isWithinDeadline`. -/
theorem deadline_tie_accepted (d : MonotonicMs) : isWithinDeadline d d = true := by
  simp [isWithinDeadline]

/-- Any monotonic clock strictly past the deadline (`d + 1 > d`) is rejected. -/
theorem deadline_strictly_past_refused (d : MonotonicMs) :
    isWithinDeadline (d + 1) d = false := by
  simp [isWithinDeadline]

/-- Priority `CS4`, `CS5`, and `CS6` are RPC-eligible; `unspecified` and `CS0..CS3` are not. -/
theorem upriority_rpc_eligible_iff (p : UPriority) :
    p.isRpcEligible = true ↔ p = .cs4 ∨ p = .cs5 ∨ p = .cs6 := by
  cases p <;> decide

/-- `Basics.Bytes` is a plain octet list: concatenation adds lengths and adds no framing. -/
theorem bytes_append_length (a b : Basics.Bytes) :
    (a ++ b : Basics.Bytes).length = a.length + b.length := by
  simp

/-- Loop characterization of `ByteArray.toList`. -/
theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) (hi : i ≤ b.size) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  induction hn : b.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop.eq_def]
    have hge : ¬ (i < b.size) := by omega
    simp only [hge, ↓reduceIte]
    have hlen : b.data.toList.length ≤ i := by
      have : b.size = b.data.toList.length := by cases b; simp [ByteArray.size]
      omega
    rw [List.drop_eq_nil_of_le hlen, List.append_nil]
  | succ k ih =>
    rw [ByteArray.toList.loop.eq_def]
    have hlt : i < b.size := by omega
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) (b.get! i :: r) (by omega) (by omega)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hlen : i < b.data.toList.length := by cases b; simpa [ByteArray.size] using hlt
    have hget : b.get! i = b.data.toList[i]'hlen := by
      cases b with | mk a =>
      have ha : i < a.size := by simpa [ByteArray.size] using hlt
      simp [ByteArray.get!, ha]
    rw [hget, ← List.drop_eq_getElem_cons hlen]

/-- `ByteArray.toList` equals the underlying array's list. -/
theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList
  simpa using byteArray_toList_loop b 0 [] (Nat.zero_le _)

end UPProtocol
