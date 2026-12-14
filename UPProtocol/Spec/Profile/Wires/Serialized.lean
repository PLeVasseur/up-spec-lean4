import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Spec.Profile.Wires.Sender
import UPProtocol.Spec.Wires.Serialized

/-!
# Profile bounded serialized composition and arbitrated reply reception

Owns the profile layer half of (`req~ssr-e2e-max-length-stated~3`: mapping finite inner largest
encoding `M` to `M + H` and unbounded inner wires to no finite maximum, while admitting every
valid evolved writer up to the outer ceiling `min(2^32 - 1, P_max, B)`),
(`req~ssr-e2e-serialized-maximum-setup-refused~1`: refusing bounded serialized route setup when
checked `M + H` overflows extent arithmetic, exceeds `2^32 - 1`, or exceeds composition `P_max`),
and arbitrated serialized reply reception (`req~ssr-e2e-client-refusal-named~3`).

## Main definitions

`profileDeclaredMaxLength`, `profileSetupCheck`, `receiveValueBounded`, `receiveReplyArbitrated`.

## Main theorems

See `UPProtocol.Thm.Profile.Wires.Serialized`.

## up-spec References

* `safety/requirements/up-rust/up-l1/wires/e2e/inner-wire-wrapping.adoc`
  * `req~ssr-e2e-max-length-stated~3`
  * `req~ssr-e2e-serialized-maximum-setup-refused~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/rpc-method-headers.adoc`
  * `req~ssr-e2e-client-refusal-named~3`
* `safety/requirements/up-rust/up-l2/api/rpc-response-admission-and-outcomes.adoc`
-/

namespace UPProtocol.Profile.Wires.Serialized

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc

/-- Profile E2E declared maximum encoded length (`req~ssr-e2e-max-length-stated~3`): maps a finite
inner largest encoding `M` to `M + H` (`H = 32` on topic, `H = 48` on RPC) and an unbounded inner
wire (`none`) to `none`. -/
def profileDeclaredMaxLength {α : Type} (d : Composition α) : Option Nat :=
  d.declaredMaxLength

/-- Profile serialized E2E setup check (`req~ssr-e2e-serialized-maximum-setup-refused~1`):
refuses a bounded serialized inner wire when checked `M + H` overflows `extentLimit`, exceeds the
four-octet `Length` capacity (`2^32 - 1`), or exceeds the serialized composition's physical `P_max`
(`d.maxExtent`), independently of the route's configured payload bound `B`. It is the checked
operational setup, so it also requires the route's deployment policy to be valid, to govern its
deployment and to register exactly `(outer, P_max)`; there is no unchecked structural-only
fallback. -/
def profileSetupCheck {α : Type} (d : Composition α) (extentLimit : Option Nat := none) :
    Except SetupError Unit :=
  setupCheck d extentLimit

/-- Bounded serialized receive enforcing `a.payload.length ≤ d.outerCeiling` (i.e. within header
`Length` capacity `2^32 - 1`, composition `P_max`, and route payload bound `B`) before replay
and inner decoding, while admitting every valid evolved writer up to `d.outerCeiling` without
artificially capping at a smaller local writer output maximum (`req~ssr-e2e-max-length-stated~3`).
The neutral `receiveValue` enforces the same ceiling; this profile wrapper additionally records
the outcome in the arrival's format flag. -/
def receiveValueBounded {α : Type} (d : Composition α) (t : Table) (a : Arrival)
    (outer : Nat) (present available : Bool) : Delivery α :=
  let boundedArrival :=
    { a with formatOK := a.formatOK && decide (a.payload.length ≤ d.outerCeiling) }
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
    let v := fun (_ : Unit) => UPProtocol.Wires.Rpc.timeVerdict c.deadline k
    let q := UPProtocol.Wires.Rpc.screen c.plan pkt.sender (fun _ => v () == .onTime)
      (fun _ => pkt.present && pkt.encoding == d.outer)
      (fun _ =>
        if pkt.bytes.length > d.outerCeiling then .error .encoding
        else checkReply c d pkt available)
    let result := match q with
      | .missing => .error .membership
      | .expired => .error (v ()).failure
      | .unprotected => .error .unprotected
      | .checked r => r
    let charge := match result with
      | .error why =>
        if why.chargesFrame then some (UPProtocol.Wires.Rpc.debit c.plan.key why) else none
      | .ok _ => none
    ⟨arbitrateStep c k.wall (.arrival token result), some result, charge, q.trace⟩

end UPProtocol.Profile.Wires.Serialized
