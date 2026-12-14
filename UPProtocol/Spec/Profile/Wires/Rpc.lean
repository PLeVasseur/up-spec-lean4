import UPProtocol.Spec.Wires.Rpc
import UPProtocol.Spec.Wires.Slots

/-!
# Profile E2E RPC frame-and-timeout arbitration, refusal finality and diagnostic policy

Owns (one frame-and-timeout arbitration step that closes a still-pending call after a
nonterminal arrival, without ever running a TTL check on a membership-rejected frame), the
Rust-profile server refusal finality decision over the neutral replay fact
`UPProtocol.Wires.Rpc.undeliverable`, the profile's 32-bit diagnostic publication
ceiling for slot figures and the derivation of the effective strict mode from setup-fixed
route assurance, E2E wire selection, and initialized strict-mode state.

Every expiry is committed strictly after the call deadline `D` or on a failed required
wall-clock read (`req~ssr-wait-returns~5`): an observation at exactly `t = D` that finds the
call still pending commits nothing, so a qualifying terminal response serialized at `t ≤ D`
(including `t = D`), even after an advisory answer, still completes the call, and any
committed outcome is preserved against later timers or clock-read failures.

## Main definitions

`arbitrateStep`, `rustFinal`, `profileAnswer`, `rustCeiling`, `rustSlot`, `rustTable`,
`RouteAssurance`, `WireSelection`, `StrictInitMode`, `StrictApplicability`,
`strictApplicable`, `rustPolicy`.

## Main theorems

See `UPProtocol.Thm.Profile.Wires.Rpc`.

## up-spec References

* `safety/requirements/up-rust/up-l2/api/rpc-response-admission-and-outcomes.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-deadlines-and-correlation.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-response-checks.adoc`
* `safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc`
  * `req~ssr-wait-returns~5`
* `safety/requirements/up-rust/up-l1/wires/e2e/native-protection-and-sets.adoc`
  * `req~ssr-e2e-older-incarnation-refused~1`
  * `req~ssr-e2e-older-incarnation-not-other-routes~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/server-refusal-answers.adoc`
  * `req~ssr-e2e-final-advisory-class~1`
  * `req~ssr-e2e-final-completes-kind-named~1`
  * `req~ssr-e2e-advisory-call-open~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/refusals-and-unprotected.adoc`
  * `req~ssr-e2e-e2e-counter-once~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/sender-membership-checks.adoc`
  * `req~ssr-e2e-membership-check-order~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/receiving-slots-and-refusals.adoc`
  * `req~ssr-e2e-slot-under-lock~1`
  * `req~ssr-e2e-contended-refused~1`
* `safety/requirements/up-rust/up-l1/wires/e2e/diagnostic-figures.adoc`
-/

namespace UPProtocol.Profile.Wires.Rpc

open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Rpc

/-- Frame-and-timeout arbitration step at instant `now` (`req~ssr-wait-returns~5`):
1. Execute the frame/event transition (`Rpc.step c now ev`): a timely terminal completion
   at `t ≤ D` wins and closes the call, while a membership refusal preserves its exact
   membership short-circuit without checking TTL on the rejected frame.
2. Independently run the timer closing step at `now`: if the call is STILL open, unclaimed
   and strictly past its deadline (`D < t`), or the wall reading failed (`now = none`), expire
   it with `timeoutName` (surfacing any advisory received at or before `D`). At exactly `t = D`
   a still-pending call stays open, so a later same-instant terminal response still commits.
   Once committed (`openCall = false`), no subsequent timer or clock failure alters it. -/
def arbitrateStep {α : Type} (c : Client) (now : Option Nat) (ev : Event c α) : Update :=
  let first := Rpc.step c now ev
  if first.call.openCall && !first.call.claimed &&
      now.all (fun t => first.call.deadline < t) then
    Rpc.step (α := Unit) first.call now .timer
  else first

/-- The Rust-profile finality decision: an answer is final exactly in the listed cases where
the shared replay facts show the tag was never and will never be delivered. -/
def rustFinal : FinalityRule := Rpc.undeliverable

/-- Profile-level server refusal answer, instantiating the neutral classifier with the Rust
finality decision. -/
def profileAnswer (p : Policy) (x : Slot) (s : Stamp) (why : Cause) : Answer :=
  Rpc.answer rustFinal p x s why

/-- The profile's diagnostic publication ceiling: every slot figure is a u32 published value. -/
def rustCeiling : Option Nat := some (2^32 - 1)

/-- A fresh profile sender slot publishing under the u32 ceiling. Its cumulative never-arrived
figure is the neutral `Cumulative` record parameterized by `rustCeiling`: a proven floor that
stops at `2^32 - 1`, with independent sticky saturation and incompleteness indications. -/
def rustSlot : Slot := {figures := {ceiling := rustCeiling}}

/-- A fresh profile sender table whose every cell publishes under the u32 ceiling. -/
def rustTable (plan : Plan) (policy : Nat → Policy) : Table :=
  {plan, policy, cells := fun _ => rustSlot}

/-- Setup-fixed assurance classification of a receiving route (`QM` vs `ASIL`). -/
inductive RouteAssurance where
  /-- Quality Management route (non-ASIL). -/
  | qm
  /-- Automotive Safety Integrity Level route (`ASIL`). -/
  | asil
  deriving DecidableEq, Repr

/-- Setup-fixed wire protection selection of a receiving route. -/
inductive WireSelection where
  /-- Route does not select the E2E wire. -/
  | unprotected
  /-- Route selects the E2E wire. -/
  | e2e
  deriving DecidableEq, Repr

/-- Strict-mode state fixed during initialization. -/
inductive StrictInitMode where
  /-- Strict mode off. -/
  | off
  /-- Report-only strict mode. -/
  | report
  /-- Runtime enforcement strict mode. -/
  | enforce
  /-- Build-locked enforcement strict mode. -/
  | locked
  deriving DecidableEq, Repr

/-- Setup-fixed strict-mode applicability inputs for a receiving route
(`req~ssr-e2e-older-incarnation-refused~1`, `req~ssr-e2e-older-incarnation-not-other-routes~1`). -/
structure StrictApplicability where
  /-- Fixed route assurance level (`qm` or `asil`). -/
  assurance : RouteAssurance
  /-- Fixed wire protection selection (`unprotected` or `e2e`). -/
  wire : WireSelection
  /-- Strict-mode state fixed during initialization (`off`, `report`, `enforce`, or `locked`). -/
  initMode : StrictInitMode
  deriving DecidableEq, Repr

/-- Exact applicability projection for strict older-incarnation refusal (OI4): holds iff the
route is an ASIL RPC request route selecting the E2E wire, initialized in `enforce` or `locked`
strict mode, with a declared-increasing sender. -/
def strictApplicable (route : Route) (increasing : Bool) (app : StrictApplicability) : Bool :=
  decide (route = .request) && increasing &&
    decide (app.assurance = .asil) &&
    decide (app.wire = .e2e) &&
    (decide (app.initMode = .enforce) || decide (app.initMode = .locked))

/-- Derive the effective strict mode from explicit setup-fixed route assurance, E2E wire
selection, and initialized strict-mode state (`req~ssr-e2e-older-incarnation-refused~1`,
`req~ssr-e2e-older-incarnation-not-other-routes~1`), never from an unchecked external Boolean. -/
def rustPolicy (route : Route) (increasing : Bool) (app : StrictApplicability)
    (limit : Limit) : Policy :=
  {route, increasing, limit, strict := strictApplicable route increasing app}

end UPProtocol.Profile.Wires.Rpc
