import UPProtocol.Spec.Profile.Wires.Serialized
import UPProtocol.Thm.Profile.Wires.Rpc
import UPProtocol.Thm.Wires.Serialized

/-!
# Profile bounded serialized receive and arbitrated reply proofs

Proves (profile half: frames exceeding `d.maxExtent` are rejected at format
preflight without modifying replay state), (arbitrated serialized reply
reception) and (separately judged clocks on the arbitrated path).

## Main theorems

* `receive_value_bounded_rejects_oversize`, `receive_reply_arbitrated_membership_closes_at_due`,
  `receive_reply_arbitrated_aged_pending`, `receive_reply_arbitrated_clock_no_charge`.
-/

namespace UPProtocol.Profile.Wires.Serialized

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc

/-- A serialized frame exceeding `d.maxExtent` is rejected as `.encoding` before replay
state is updated. -/
theorem receive_value_bounded_rejects_oversize {α : Type} (d : Composition α)
    (t : Table) (a : Arrival) (outer : Nat) (present available : Bool)
    (hMem : member t.plan a.sender = true) (hTime : a.onTime = true)
    (hPres : present = true) (hOuter : outer = d.outer)
    (hSetup : setup d = true) (hKind : d.kind = incoming t.plan.key)
    (hOver : a.payload.length > d.maxExtent) :
    let del := receiveValueBounded d t a outer present available
    del.receipt = ⟨t, .encoding⟩ ∧ del.readback = none := by
  have hNotLe : ¬ (a.payload.length ≤ d.maxExtent) := Nat.not_le.mpr hOver
  simp [receiveValueBounded, receiveValue, ingress, UPProtocol.Wires.Rpc.screen,
    hMem, hTime, hPres, hOuter, hSetup, hKind, receive, preflight, hNotLe, receiptOf,
    Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- On a tied serialized reply with membership failure strictly after `D`, membership
short-circuits the frame checks AND arbitration closes the due call. -/
theorem receive_reply_arbitrated_membership_closes_at_due {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : UPProtocol.Wires.Rpc.Tenure)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (now : Nat) (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c)
    (hCorr : UPProtocol.Wires.Rpc.correlate c tie = some token)
    (hMiss : member c.plan pkt.sender = false) (hWall : k.wall = some now)
    (hDue : c.deadline < now) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.gates = [.membership] ∧
    resp.charge = some (UPProtocol.Wires.Rpc.debit c.plan.key .membership) ∧
    resp.update.call.openCall = false ∧
    resp.update.timeout = some (UPProtocol.Wires.Rpc.timeoutName
      (UPProtocol.Wires.Rpc.refuse token .membership)) := by
  have h := arbitrate_membership_after_deadline_closes (α := α) token now hDue
  simp only at h
  simp [receiveReplyArbitrated, hCorr, UPProtocol.Wires.Rpc.screen, hMiss,
    UPProtocol.Wires.Rpc.Screen.trace, hWall, UPProtocol.Wires.Rpc.Failure.chargesFrame, h]

/-- An aged response (or any frame-only time refusal) on the arbitrated path is
refused under its own name and leaves the call pending for a later reply. -/
theorem receive_reply_arbitrated_aged_pending {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : UPProtocol.Wires.Rpc.Tenure)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (now : Nat) (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c)
    (hCorr : UPProtocol.Wires.Rpc.correlate c tie = some token)
    (hMem : member c.plan pkt.sender = true)
    (hAged : UPProtocol.Wires.Rpc.timeVerdict c.deadline k = .responseAged)
    (hWall : k.wall = some now) (hTimely : now ≤ c.deadline) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.update.call.openCall = true ∧ resp.update.call.last = some .responseAge ∧
      resp.update.timeout = none := by
  simp [receiveReplyArbitrated, hCorr, UPProtocol.Wires.Rpc.screen, hMem, hAged, hWall,
    UPProtocol.Wires.Rpc.Verdict.failure, arbitrateStep, UPProtocol.Wires.Rpc.step,
    UPProtocol.Wires.Rpc.refuse, UPProtocol.Wires.Rpc.claimed, token.pending,
    Nat.not_lt.mpr hTimely]

/-- A failed call-clock read ends the call but posts no frame debit. -/
theorem receive_reply_arbitrated_clock_no_charge {α : Type}
    (c : UPProtocol.Wires.Rpc.Client) (tie : UPProtocol.Wires.Rpc.Tenure)
    (d : Composition α) (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks)
    (avail : Bool) (token : UPProtocol.Wires.Rpc.Claim c)
    (hCorr : UPProtocol.Wires.Rpc.correlate c tie = some token)
    (hMem : member c.plan pkt.sender = true) (hWall : k.wall = none) :
    let resp := receiveReplyArbitrated c tie d pkt k avail
    resp.charge = none ∧ resp.update.call.openCall = false := by
  have v : UPProtocol.Wires.Rpc.timeVerdict c.deadline k = .clockFailed := by
    simp [UPProtocol.Wires.Rpc.timeVerdict, hWall]
  simp [receiveReplyArbitrated, hCorr, UPProtocol.Wires.Rpc.screen, hMem, v, hWall,
    UPProtocol.Wires.Rpc.Verdict.failure, UPProtocol.Wires.Rpc.Failure.chargesFrame,
    arbitrateStep, UPProtocol.Wires.Rpc.step]

end UPProtocol.Profile.Wires.Serialized
