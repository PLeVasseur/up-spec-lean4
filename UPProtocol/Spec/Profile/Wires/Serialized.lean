import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Spec.Profile.Wires.Sender
import UPProtocol.Spec.Wires.Serialized

/-!
# Profile bounded serialized composition and arbitrated reply reception

Owns the profile layer half of (`req~ssr-e2e-max-length-stated~1`: enforcing the
stated `maxExtent` ceiling across incoming serialized frames while admitting every valid
evolved writer) and (arbitrated serialized reply reception).

## Main definitions

`receiveValueBounded`, `receiveReplyArbitrated`.

## Main theorems

See `UPProtocol.Thm.Profile.Wires.Serialized`.

## up-spec References

* `safety/requirements/up-rust/up-l1/wires/e2e/inner-wire-wrapping.adoc`
  * `req~ssr-e2e-max-length-stated~1`
* `safety/requirements/up-rust/up-l2/api/rpc-response-admission-and-outcomes.adoc`
-/

namespace UPProtocol.Profile.Wires.Serialized

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc

/-- Bounded serialized receive enforcing `a.payload.length ≤ d.maxExtent` before replay
and inner decoding, while admitting every valid evolved writer up to `d.maxExtent`
The neutral `receiveValue` now enforces the same ceiling itself ; this
profile wrapper additionally records the outcome in the arrival's format flag. -/
def receiveValueBounded {α : Type} (d : Composition α) (t : Table) (a : Arrival)
    (outer : Nat) (present available : Bool) : Delivery α :=
  let boundedArrival := { a with formatOK := a.formatOK && decide (a.payload.length ≤ d.maxExtent) }
  receiveValue d t boundedArrival outer present available

/-- Serialized reply reception with frame-and-timeout arbitration. The
clocks are judged separately (`Rpc.timeVerdict`): the wall reading, the call deadline, the
response's own creation time and matched TTL, and any operation bound. An aged response or a
missed operation bound is a frame-only refusal that leaves the call pending; call expiry and a
failed clock read end it, and a failed call-clock read posts no frame debit. Membership is still
checked before any clock, and a still-pending call is closed only strictly after `D`. -/
def receiveReplyArbitrated {α : Type} (c : UPProtocol.Wires.Rpc.Client)
    (tie : UPProtocol.Wires.Rpc.Tenure) (d : Composition α)
    (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks) (available : Bool) :
    Response α :=
  match UPProtocol.Wires.Rpc.correlate c tie with
  | none => ⟨{ call := c }, none, none, []⟩
  | some token =>
    let v := UPProtocol.Wires.Rpc.timeVerdict c.deadline k
    let q := UPProtocol.Wires.Rpc.screen c.plan pkt.sender (fun _ => v == .onTime)
      (fun _ => pkt.present && pkt.encoding == d.outer)
      (fun _ =>
        if pkt.bytes.length > d.maxExtent then .error .encoding
        else checkReply c d pkt available)
    let result := match q with
      | .missing => .error .membership
      | .expired => .error v.failure
      | .unprotected => .error .unprotected
      | .checked r => r
    let charge := match result with
      | .error why =>
        if why.chargesFrame then some (UPProtocol.Wires.Rpc.debit c.plan.key why) else none
      | .ok _ => none
    ⟨arbitrateStep c k.wall (.arrival token result), some result, charge, q.trace⟩

end UPProtocol.Profile.Wires.Serialized
