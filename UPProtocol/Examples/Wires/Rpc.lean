-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Rpc

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Rpc`

Relocated from `UPProtocol.Thm.Wires.Rpc` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace Rpc
open E2E
open Replay

/-- The time judgements are separate: at wall 20 with call deadline 30 and matched TTL
15, a response created at 3 is aged while one created at 17 is on time; an unreadable clock, wall
31 and a missed operation bound are three further, distinct verdicts. -/
theorem verdicts_distinct :
    timeVerdict 30 ⟨some 20, some 3, some 15, true⟩ = .responseAged ∧
    timeVerdict 30 ⟨some 20, some 17, some 15, true⟩ = .onTime ∧
    timeVerdict 30 ⟨none, some 17, some 15, true⟩ = .clockFailed ∧
    timeVerdict 30 ⟨some 31, some 17, some 15, true⟩ = .callExpired ∧
    timeVerdict 30 ⟨some 20, none, none, false⟩ = .operationExpired := by decide

-- Inner and detail identifiers must be originatable private-use values.
-- Contract-defined `0`, registry `0x1234`, reserved `0xE001` and `0xFFFF`, and `65536` are refused.
#guard idClass 0 == .contract && idClass 0x1234 == .registry && idClass 0xe001 == .reserved &&
  idClass 0xffff == .reserved && idClass 0xf001 == .privateUse && idClass 65536 == .outOfRange

#guard [0, 0x1234, 0xe001, 0xffff, 65536].all fun i =>
  !(Deployment.valid ⟨none, [(0xf006, ⟨i, 3, 2, none, none⟩)]⟩) &&
  !(Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, some ⟨i, 2, 1⟩, none⟩)]⟩) &&
  !(Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, none, some ⟨i, 2, 1⟩⟩)]⟩)

#guard Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, some ⟨0xf002, 2, 1⟩, none⟩)]⟩

-- Native `0xF0E2` reused as the XCDR2 inner identifier under outer `0xF006`
-- fails the shared registry check; a consistent unrelated registry passes it.
private def p12Registry : Deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf0e2, 3, 2, none, none⟩)]⟩

private def unrelatedRegistry : Deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf001, 3, 2, none, none⟩)]⟩

#guard !p12Registry.valid

#guard unrelatedRegistry.valid

-- An error or control detail grammar reusing the native identifier is refused as well.
#guard !(Deployment.valid ⟨some 0xf0e2,
  [(0xf006, ⟨0xf001, 3, 2, some ⟨0xf0e2, 2, 1⟩, none⟩)]⟩)

#guard !(Deployment.valid ⟨some 0xf0e2,
  [(0xf006, ⟨0xf001, 3, 2, none, some ⟨0xf0e2, 2, 1⟩⟩)]⟩)

-- Two versions of one private identifier cannot both be assigned.
#guard !(Deployment.valid ⟨none,
  [(0xf006, ⟨0xf001, 3, 2, none, none⟩), (0xf007, ⟨0xf001, 3, 1, none, none⟩)]⟩)

private def sampleRpcKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩

private def sampleRpcPlan : Plan := ⟨sampleRpcKey, [], .unconfigured⟩

private def sampleClient : Client :=
  { tenure := ⟨1, 7, 0⟩, plan := sampleRpcPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }

-- Idle observation at exact deadline `t = 20` commits nothing; first decision strictly after
-- `D` (`t = 21`) or a failed clock read (`none`) commits expiry.
#guard (step (α := Unit) sampleClient (some 20) .timer).call.openCall == true

#guard (step (α := Unit) sampleClient (some 20) .timer).timeout == none

#guard (step (α := Unit) sampleClient (some 21) .timer).call.openCall == false

#guard (step (α := Unit) sampleClient (some 21) .timer).timeout == some .deadline

#guard (step (α := Unit) sampleClient none .timer).call.openCall == false

#guard (step (α := Unit) sampleClient none .timer).timeout == some .deadline

-- Once committed, later timer deliveries and failed clock reads leave the outcome unchanged.
#guard (step (α := Unit) {sampleClient with openCall := false} (some 25) .timer).timeout == none

#guard (step (α := Unit) {sampleClient with openCall := false} none .timer).timeout == none

-- A provisional claim never delays expiry. At `D = 20` the claimed
-- call stays pending; at `21` or on a failed read it closes once, revoking the claim and
-- keeping the advisory name; a repeat after closure reports nothing.
private def claimedClient : Client := {sampleClient with claimed := true, advisory := some 4}

#guard (expire claimedClient 20).call.openCall && (expire claimedClient 20).call.claimed

#guard (expire claimedClient 20).timeout == none

#guard !(expire claimedClient 21).call.openCall && !(expire claimedClient 21).call.claimed

#guard (expire claimedClient 21).timeout == some (.advisory 4)

#guard (step (α := Unit) claimedClient none .timer).timeout == some (.advisory 4)

#guard !(step (α := Unit) claimedClient none .timer).call.claimed

#guard (expire (expire claimedClient 21).call 22).timeout == none

#guard (step (α := Unit) (expire claimedClient 21).call none .timer).timeout == none

-- The tied token of the pending sample call, refused for encoding with a late
-- reading (`21`) or a failed read, now closes the call with the refusal recorded, so a later
-- rolled-back reading of `20` can no longer correlate the tenure. At exactly `20` the same
-- refusal keeps the call pending.
#guard (correlate sampleClient sampleClient.tenure).any fun tok =>
  let late := step (α := Unit) sampleClient (some 21) (.arrival tok (.error .encoding))
  let blind := step (α := Unit) sampleClient none (.arrival tok (.error .encoding))
  let edge := step (α := Unit) sampleClient (some 20) (.arrival tok (.error .encoding))
  !late.call.openCall && late.call.last == some .encoding &&
    late.timeout == some (.refusal .encoding) &&
    !blind.call.openCall && blind.timeout == some (.refusal .encoding) &&
    edge.call.openCall && edge.timeout == none && edge.call.last == some .encoding &&
    (correlate late.call late.call.tenure).isNone && (correlate blind.call blind.call.tenure).isNone

-- `postOnce` posts only a single-frame debit (eligible cause, `counterFor`
-- bin, count 1). Rejection changes nothing and leaves the frame unrecorded, so a corrected
-- charge for the same frame then posts exactly once.
private def wh0 : ChargeHistory := {}

private def twoCount : Charge := {debit sampleRpcKey .ttl with count := 2}

private def wrongBin : Charge := {debit sampleRpcKey .ttl with counter := .membership}

private def clockCharge : Charge := ⟨sampleRpcKey, .clockFailure, .element .clockFailure, 1, .held⟩

#guard (debit sampleRpcKey .ttl).unitEligible

#guard !twoCount.unitEligible && !wrongBin.unitEligible && !clockCharge.unitEligible

#guard (postOnce wh0 9 sampleRpcPlan twoCount).chargedFrames == []

#guard (postOnce wh0 9 sampleRpcPlan twoCount).ledger sampleRpcPlan sampleRpcKey
  (.element .ttl) == 0

#guard (postOnce wh0 9 sampleRpcPlan wrongBin).ledger sampleRpcPlan sampleRpcKey .membership == 0

#guard (postOnce wh0 9 sampleRpcPlan clockCharge).chargedFrames == []

#guard (postOnce (postOnce wh0 9 sampleRpcPlan twoCount) 9 sampleRpcPlan (debit sampleRpcKey .ttl)
  ).ledger sampleRpcPlan sampleRpcKey (.element .ttl) == 1

#guard (postOnce (postOnce wh0 9 sampleRpcPlan (debit sampleRpcKey .ttl)) 9 sampleRpcPlan
  (debit sampleRpcKey .ttl)).ledger sampleRpcPlan sampleRpcKey (.element .ttl) == 1

private def b01Policy : Policy := ⟨.request, false, false, ⟨2, by decide, by decide⟩⟩

private def b01Stamp : Stamp := ⟨1, 1⟩

private def b01Slot : Slot := account {} b01Stamp (dispatch b01Policy .init b01Stamp)

private def alwaysFinal : FinalityRule := fun _ _ _ _ => true

-- The first dispatch delivers `(1,1)`; the repeat is a duplicate of a delivered tag.
#guard eligible b01Policy

#guard (dispatch b01Policy .init b01Stamp).refusal == none

#guard (dispatch b01Policy b01Slot.state b01Stamp).refusal == some .duplicate

#guard !undeliverable b01Policy b01Slot b01Stamp .duplicate

#guard answer advisoryOnly b01Policy b01Slot b01Stamp .duplicate == .control false 2

#guard answer undeliverable b01Policy b01Slot b01Stamp .duplicate == .control false 2

-- An unconstrained constant-true rule cannot make the delivered duplicate final.
#guard answer alwaysFinal b01Policy b01Slot b01Stamp .duplicate == .control false 2

#guard (toReply 1 2 b01Stamp (answer alwaysFinal b01Policy b01Slot b01Stamp .duplicate)).map
  Reply.result == some 3

#guard (debit sampleRpcKey (.wire .corrupt)).cause != (debit sampleRpcKey .wrongCall).cause

#guard post (post (fun _ _ => 0) (debit sampleRpcKey (.wire .corrupt))) (debit sampleRpcKey
  .wrongCall) sampleRpcKey .e2e == 2

#guard post (post (fun _ _ => 0) (debit sampleRpcKey (.wire .corrupt))) (debit sampleRpcKey
  .wrongCall) sampleRpcKey .membership == 0

private def otherLocalityKey : RouteKey := ⟨.response, 1, none, .named "zone.example"⟩

#guard sampleRpcKey != otherLocalityKey

#guard post (fun _ _ => 0) (debit sampleRpcKey .membership) otherLocalityKey .membership == 0

-- Wall 99 with `D = 100`: removing the creation time or the matched TTL removes the evidence.
#guard Clocks.ageDecided ⟨some 99, some 90, some 20, true⟩

#guard !Clocks.ageDecided ⟨some 99, none, some 20, true⟩

#guard !Clocks.ageDecided ⟨some 99, some 90, none, true⟩

#guard Clocks.ageDecided ⟨some 99, none, some 0, true⟩

-- A positive matched TTL without a creation time fails closed.
#guard timeVerdict 100 ⟨some 99, none, some 20, true⟩ == .responseAged

#guard timeVerdict 100 ⟨some 99, none, some 0, true⟩ == .onTime

#guard timeVerdict 100 ⟨some 101, some 90, some 20, true⟩ == .callExpired

/-- Regression: the sample clocks (`ttl = 100`, no creation time) are refused, while an
explicit zero TTL still needs no creation time. -/
theorem h2_04a_missing_created_regression :
    timeVerdict 1000 { wall := some 500, created := none, ttl := some 100 } = .responseAged ∧
    timeVerdict 1000 { wall := some 500, created := none, ttl := some 0 } = .onTime := by
  decide

namespace W0DClaim

/-- Concrete regression: the first arrival acquires the claim; a second arrival racing on the
claimed state is refused, and after a terminal value the call is closed and refuses again. -/
theorem two_arrivals_regression :
    (acquireClaim sampleClient ⟨1, 7, 0⟩).isSome = true ∧
    ((acquireClaim sampleClient ⟨1, 7, 0⟩).bind fun p => acquireClaim p.1 ⟨1, 7, 0⟩).isNone = true ∧
    ((acquireClaim sampleClient ⟨1, 7, 0⟩).map fun p =>
      (commitHeld (α := Unit) p.1 (some 10) (.arrival p.2 (.ok (.value ())))).call.openCall) =
        some false := by
  decide

end W0DClaim

end Rpc

end Wires

end UPProtocol
