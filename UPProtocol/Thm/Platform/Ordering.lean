import UPProtocol.Spec.Platform.Ordering

/-! # Visibility and revocation laws -/
namespace UPProtocol.Platform

/-- Publication pins both observations to the same attempt. -/
theorem published_same (k : OrderScope) (xs : List (OrderScope × OrderEvent))
    (h : published k xs = true) : xs = [(k, .cpuRelease), (k, .cpuAcquire)] := by
  simp [published, ordered] at h
  exact h.2

/-- Ordering alone cannot complete a doorbell sequence. -/
theorem dmb_insufficient (k ring : OrderScope) (coherent : Bool) :
    mmioDoorbell k ring coherent [(k, .dmb), (k, .doorbell)] = false := by
  cases coherent <;> simp [mmioDoorbell, ordered]

/-- Even exact maintenance traces cannot compensate for a malformed pair of scopes. -/
theorem invalid_scopes (k ring : OrderScope) (xs : List (OrderScope × OrderEvent))
    (bad : k.last < k.first ∨ ring.last < ring.first ∨ ring.installation ≠ k.installation ∨
      ring.attempt ≠ k.attempt ∨ ring.domain ≠ k.domain) :
    mmioDoorbell k ring false xs = false ∧ cpuAcquire k ring false xs = false := by
  rcases bad with h | h | h | h | h <;>
    simp [mmioDoorbell, cpuAcquire, pairedScopes, h, Nat.not_le_of_lt] <;> omega

/-- A generation mismatch never drops a callback charge. -/
theorem stale_leave (f : RevokeFence) (gen : Nat) (h : gen ≠ f.generation) :
    f.leave gen = none := by simp [RevokeFence.leave, h]

/-- New calls cannot race past serialized revocation. -/
theorem revoked_enter (f : RevokeFence) (gen : Nat) : f.revoke.enter gen = none := by
  simp [RevokeFence.enter, RevokeFence.revoke]

/-- The last outstanding charge still prevents reclamation. -/
theorem revoked_quiescent (f : RevokeFence) : f.revoke.quiescent ↔ f.active = 0 := by
  simp [RevokeFence.quiescent, RevokeFence.revoke]

/-- The final completion joins the revoked owner. -/
theorem final_leave (f : RevokeFence) (h : f.active = 1) :
    f.revoke.leave f.generation = some { f.revoke with active := 0 } := by
  simp [RevokeFence.leave, RevokeFence.revoke, h]

end UPProtocol.Platform
