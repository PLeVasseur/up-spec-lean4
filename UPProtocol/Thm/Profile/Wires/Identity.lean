import UPProtocol.Spec.Profile.Wires.Identity
import UPProtocol.Thm.Wires.Identity

/-!
# Profile E2E receiving-route declaration proofs

Proves (profile layer): every receiving-plan refusal preserves `rp.receivingRole`,
the offending sending role (when a relation fails) and the detailed problem cause.

## Main theorems

* `validate_receiving_preserves_role`, `validate_receiving_empty_invalid_rejected`.
-/

namespace UPProtocol.Profile.Wires.Identity

open UPProtocol.Wires.E2E

/-- Every receiving-plan validation refusal preserves `rp.receivingRole`. -/
theorem validate_receiving_preserves_role (rp : ReceivingPlan) (iss : ReceivingIssue)
    (err : validateReceiving rp = .error iss) :
    iss.receivingRole = rp.receivingRole := by
  unfold validateReceiving at err
  split at err
  · contradiction
  · cases err; rfl

/-- An invalid route key with an empty sender roster is rejected with `rp.receivingRole`
named. -/
theorem validate_receiving_empty_invalid_rejected (rp : ReceivingPlan)
    (hLoc : rp.plan.key.locality ≠ .missing)
    (hCtx : (context rp.plan.key.locality).isSome = true)
    (hBad : validRouteKey rp.plan.key = false) :
    validateReceiving rp =
      .error ⟨rp.plan.key, rp.receivingRole, none,
        rp.plan.senders.head?.map Relation.sender, .invalidTuple⟩ := by
  have hVal := empty_invalid_route_rejected rp.plan hLoc hCtx hBad
  unfold validateReceiving
  split
  · rename_i _ hOk; rw [hVal] at hOk; contradiction
  · rename_i iss hErr
    rw [hVal] at hErr
    cases hErr
    rfl

end UPProtocol.Profile.Wires.Identity
