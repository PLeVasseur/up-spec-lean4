import UPProtocol.Spec.Profile.Wires.Rpc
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
def receiveValueBounded {α : Type} (d : Composition α) (t : RustTable) (a : Arrival)
    (outer : Nat) (present available : Bool) : Delivery α :=
  let boundedArrival :=
    { a with formatOK := a.formatOK && decide (a.payload.length ≤ d.outerCeiling) }
  receiveValue d t.table boundedArrival outer present available

/-- A failed outer tie has one execution debit and no wire charge. -/
structure ArbitratedResponse (α : Type) extends Response α where
  /-- Consume with `postTie` only, before the frame gates. -/
  tieDebit : Option TieRefusal

/-- Serialized reply reception with frame-and-timeout arbitration. A due call (`callDue`:
strictly after `D`, or a failed wall read) ends with expiry first, exactly as the execution
layer closes every due call before an arrival acts. The frame then ties to no open tenure: it
is the one execution debit `late`, with no membership check, no frame debit and no change to
the cause the expiry names (`req~ssr-rpc-ttl-end-names-last-refusal~3`,
`req~ssr-clock-failure-no-frame-refusal~1`). On a call that is not due the clocks are judged
separately through `profileTime` using the wall reading, call deadline, creation time, matched
TTL and operation bound. Missing age evidence, an aged response or a missed operation bound is a
frame-only refusal that leaves the call pending. Membership is still checked before any frame
clock, and a still-pending call is closed only strictly after `D`. -/
def receiveReplyArbitrated {α : Type} (c : UPProtocol.Wires.Rpc.Client)
    (tie : ResponseTie) (d : Composition α)
    (pkt : UPProtocol.Wires.Rpc.Packet) (k : UPProtocol.Wires.Rpc.Clocks) (available : Bool) :
    ArbitratedResponse α :=
  if callDue c k.wall then
    ⟨⟨UPProtocol.Wires.Rpc.step (α := Unit) c k.wall .timer, none, none, []⟩, some .late⟩
  else match decideTenure c tie with
  | .error why => ⟨⟨{ call := c }, none, none, []⟩, some why⟩
  | .ok token =>
    let v := fun (_ : Unit) => profileTime c.deadline k
    let q := UPProtocol.Wires.Rpc.screen c.plan pkt.sender (fun _ => v () == .onTime)
      (fun _ => pkt.present && pkt.encoding == d.outer)
      (fun _ => checkReply c d pkt available)
    let result := match q with
      | .missing => .error .membership
      | .expired => .error (v ()).failure
      | .unprotected => .error .unprotected
      | .checked r => r
    let charge := match result with
      | .error why =>
        if why.chargesFrame then some (UPProtocol.Wires.Rpc.debit c.plan.key why) else none
      | .ok _ => none
    ⟨⟨arbitrateStep c k.wall (.arrival token result), some result, charge, q.trace⟩, none⟩

end UPProtocol.Profile.Wires.Serialized
