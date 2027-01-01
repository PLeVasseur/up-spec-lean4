import UPProtocol.Spec.Wires.Rpc
import UPProtocol.Spec.Wires.Slots

/-!
# Profile E2E RPC frame-and-timeout arbitration, refusal finality and diagnostic policy

Owns one frame-and-timeout arbitration step that closes a still-pending call after a
nonterminal arrival, without ever running a TTL check on a membership-rejected frame, the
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

`callDue`, `arbitrateStep`, `rustFinal`, `profileAnswer`, `rustCeiling`, `rustSlot`, `rustTable`,
`RouteAssurance`, `WireSelection`, `StrictInitMode`, `StrictApplicability`,
`strictApplicable`, `rustPolicy`, `RustTable`, `ResponseTie`, `decideTenure`, `profileTime`.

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

/-- The call is due at instant `now`: it is still open and either strictly past its deadline
(`D < t`) or the wall reading failed (`now = none`). A due call ends with expiry before any
frame of that instant is tied to it (`req~ssr-rpc-ttl-end-names-cause~2`,
`req~ssr-clock-failure-expired~1`). At exactly `t = D` the call is not due. -/
def callDue (c : Client) (now : Option Nat) : Bool :=
  c.openCall && now.all (fun t => c.deadline < t)

/-- Frame-and-timeout arbitration step at instant `now` (`req~ssr-wait-returns~5`):
1. A due call (`callDue`) expires FIRST, by the timer step alone, with `timeoutName` of the
   state it had before this instant: the latest timely refusal or advisory. Whatever arrives
   with a reading strictly after `D`, or with a failed wall read, is too late to be tied, so it
   can neither complete the call nor replace the cause its expiry names
   (`req~ssr-rpc-ttl-end-names-last-refusal~3`, `req~ssr-deadline-late-refused~1`).
2. Otherwise the frame/event transition runs (`Rpc.step c now ev`): a timely terminal
   completion at `t ≤ D` wins and closes the call, a timely refusal is recorded and leaves it
   pending, and a membership refusal keeps its exact membership short-circuit without checking
   TTL on the rejected frame. At exactly `t = D` a still-pending call stays open, so a later
   same-instant terminal response still commits.
   Once committed (`openCall = false`), no subsequent timer or clock failure alters it. -/
def arbitrateStep {α : Type} (c : Client) (now : Option Nat) (ev : Event c α) : Update :=
  if callDue c now then Rpc.step (α := Unit) c now .timer else Rpc.step c now ev

/-- The Rust-profile finality decision: an answer is final exactly in the listed cases where
the neutral replay predicate holds. Its history interpretation requires a valid reference,
a joined sender and a matching replay chain. -/
def rustFinal : FinalityRule := Rpc.undeliverable

/-- Profile-level server refusal answer, instantiating the neutral classifier with the Rust
finality decision. -/
def profileAnswer (p : Policy) (x : Slot) (s : Stamp) (why : Cause) : Answer :=
  Rpc.answer rustFinal p x s why

/-- The diagnostic ceiling applies to saturating counts and excludes join coordinates. -/
def rustCeiling : Option Nat := some (2^32 - 1)

/-- A fresh profile sender slot publishing under the u32 ceiling. Its cumulative never-arrived
figure is the neutral `Cumulative` record parameterized by `rustCeiling`: a proven floor that
stops at `2^32 - 1`, with independent sticky saturation and incompleteness indications. -/
def rustSlot : Slot := {figures := {ceiling := rustCeiling}}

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

/-- Setup declaration for a sender's incarnation starts. -/
inductive ClientStart where
  /-- No declaration. -/
  | missing
  /-- The declared starts need not increase. -/
  | nonIncreasing
  /-- Strictly increasing, but without a declared counter source. -/
  | increasing
  /-- Strictly increasing and sourced from a counter. -/
  | counter
  deriving DecidableEq, Repr

/-- Runtime OI4 depends on the route and initialization. A bad declaration cannot disable it. -/
def strictApplicable (route : Route) (app : StrictApplicability) : Bool :=
  route == .request && app.assurance == .asil && app.wire == .e2e &&
    (app.initMode == .enforce || app.initMode == .locked)

/-- Setup fails before installing any sender policy. -/
inductive PolicyError where
  /-- Invalid receiving declaration or route. -/
  | invalidPlan
  /-- Forbidden strict-mode finding, including Locked. -/
  | forbidden
  deriving DecidableEq, Repr

/-- Check the client declaration before deriving an effective replay policy.
Applies when strict mode is enabled on an E2E request route. Counter persistence is a deployment
premise. -/
def rustPolicy (route : Route) (start : ClientStart) (app : StrictApplicability)
    (limit : Limit) : Except PolicyError Policy :=
  if strictApplicable route app && start != .counter then .error .forbidden
  else .ok {route, limit, increasing := start == .counter || start == .increasing,
            strict := strictApplicable route app}

/-- Check every declared sender on the validated route before installing the table. -/
def initialTable (plan : Plan) (start : Nat → ClientStart) (app : StrictApplicability)
    (limit : Nat → Limit) : Except PolicyError Table :=
  let route : Route := if plan.key.kind == .request then .request else .topic
  let check := fun i => rustPolicy route (start i) app (limit i)
  match validate plan with
  | .error _ => .error .invalidPlan
  | .ok ids =>
    if !onRoute plan.key route then .error .invalidPlan
    else if (strictApplicable route app && ids.isEmpty) ||
        !(ids.all fun i => (check i).isOk) then .error .forbidden
    else .ok { plan, cells := fun _ => rustSlot, policy := fun i =>
      (check i).toOption.getD ⟨route, false, strictApplicable route app, limit i⟩ }

/-- Exactly the closure of setup under neutral acquisition and transaction updates. -/
inductive TableHistory : Table → Prop where
  /-- Fresh checked policies with every cell initialized under the publication ceiling. -/
  | fresh {t : Table} (p : Plan) (s : Nat → ClientStart) (a : StrictApplicability)
      (l : Nat → Limit) : initialTable p s a l = .ok t → TableHistory t
  /-- An in-flight acquisition or contention. -/
  | lock {t : Table} (i : Nat) (s : Stamp) : TableHistory t →
      TableHistory (acquire t i s).table
  /-- Complete a single replay transaction. -/
  | step {t : Table} (i : Nat) (s : Stamp) : TableHistory t →
      TableHistory (transact t i s).table

/-- Ingress requires an initialized or subsequently witnessed table. -/
structure RustTable where
  private mk ::
  /-- Neutral replay state. -/
  table : Table
  /-- Evidence tied to this state, including all returned receipts. -/
  checked : TableHistory table

/-- Re-enter after a receipt only with the matching history proof. -/
def RustTable.resume (t : Table) (checked : TableHistory t) : RustTable := ⟨t, checked⟩

/-- Checked setup is the only initial state. -/
def rustTable (plan : Plan) (start : Nat → ClientStart) (app : StrictApplicability)
    (limit : Nat → Limit) : Except PolicyError RustTable :=
  match h : initialTable plan start app limit with
  | .error e => .error e
  | .ok t => .ok ⟨t, .fresh plan start app limit h⟩

/-- Result of a failed tie. These are disjoint from wire refusal counters. -/
inductive TieRefusal where
  /-- Ended or reused slot. -/
  | late
  /-- Request still awaiting handoff. -/
  | preSend
  /-- Correlation did not identify this call. -/
  | unrelated
  /-- Matched call but mismatched peer or peer incarnation. -/
  | peerMismatch
  /-- A concurrent claim owns the call. -/
  | busy
  deriving DecidableEq, Repr

/-- Caller-supplied outer tie evidence. The call itself owns the generation and open bits. -/
structure ResponseTie where
  /-- Observed method, request and slot generation. -/
  observed : Tenure
  /-- Execution observed request handoff. -/
  sent : Bool
  /-- Outer peer identity and incarnation agree with execution's binding. -/
  peerMatches : Bool

/-- One correlation owner for both encodings. A failed tie produces exactly one disposition. -/
def decideTenure (c : Client) (t : ResponseTie) : Except TieRefusal (Claim c) :=
  if !c.openCall || t.observed.generation != c.tenure.generation then .error .late
  else if !t.sent then .error .preSend
  else if t.observed != c.tenure || c.plan.key.resource != c.tenure.method ||
      c.plan.key.kind != .response then .error .unrelated
  else if !t.peerMatches then .error .peerMismatch
  else match correlate c t.observed with
    | some token => .ok token
    | none => .error .busy

/-- Consume a failed-tie disposition in one execution bin, outside the frame counters. -/
def postTie (counts : TieRefusal → Nat) (why : TieRefusal) (bin : TieRefusal) : Nat :=
  counts bin + if why = bin then 1 else 0

/-- Missing matched TTL or a missing positive-TTL creation instant blocks admission.
Call expiry and failed call clocks still take precedence. Explicit zero skips frame age.
A missed operation bound keeps its own name. The one exception is a positive matched TTL with no
creation instant: the message expiry rule already refuses that frame at the age gate, which
precedes the operation gate (`dsn~up-attributes-ttl-timeout~3`). A merely absent matched TTL
is missing evidence, never an observed age fault, so it cannot rename the observed operation
fault (`req~rpc-ttl-order~1`). -/
def profileTime (deadline : Nat) (k : Clocks) : Verdict :=
  match timeVerdict deadline k with
  | .onTime => if k.ageDecided then .onTime else .responseAged
  | .operationExpired =>
    if k.ttl.any (0 < ·) && k.created.isNone then .responseAged else .operationExpired
  | v => v

end UPProtocol.Profile.Wires.Rpc
