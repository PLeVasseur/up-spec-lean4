import UPProtocol.Spec.Safety.Timing

/-!
# Four-state policy and route admission

## Main definitions
`Route`, `Evidence`, `inspectRoute`, `buildRoute` and `transition`.

## Main theorems
See `Thm.Safety.StrictMode` for refusal precedence and reachable subjects.

## up-spec References
* safety/elements/up-rust/strict-mode/states.adoc `req~ssr-strict-states~1`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc `req~ssr-strict-init-only~1`
* safety/elements/up-rust/strict-mode/acknowledgements-and-deviations.adoc
  `req~ssr-strict-known-failure-scope-no-unproved-exclusion~1`
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc `req~ssr-strict-report~1`
* safety/requirements/up-rust/up-l1/runtime/qos-timing-and-overflow.adoc
  `req~ssr-claim-unestablished-refused~1`, `req~ssr-detection-bound-refused~1`
-/

namespace UPProtocol.Safety

/-- Four-state policy independent of the transport lifecycle. -/
inductive Mode where
  /-- No local checks. -/
  | off
  /-- Report only. -/
  | report
  /-- Block policy failures. -/
  | enforce
  /-- Enforcement fixed at build. -/
  | locked
  deriving DecidableEq

/-- A locked image exposes no constructor for a weaker policy. -/
inductive Selection : Bool → Type where
  /-- Ordinary default. -/
  | off : Selection false
  /-- Reporting build option. -/
  | report : Selection false
  /-- Deployment enforcement. -/
  | enforce : Selection false
  /-- Only option in a locked image. -/
  | locked : Selection true

/-- Translate deployment data to an available build-time choice. -/
def selectMode (locked : Bool) (request : Option Mode) : Option (Selection locked) :=
  match locked, request with
  | true, none | true, some .locked => some .locked
  | false, none | false, some .off => some .off
  | false, some .report => some .report
  | false, some .enforce => some .enforce
  | _, _ => none

/-- Recover the operational policy after validating deployment data. -/
def Selection.mode {locked : Bool} : Selection locked → Mode
  | .off => .off
  | .report => .report
  | .enforce => .enforce
  | .locked => .locked

/-- Initialization failures from rules on individual routes versus the whole transition. -/
inductive Subject where
  /-- One endpoint key. -/
  | route (id : Nat)
  /-- Whole setup. -/
  | setup
  /-- Transport entering runtime. -/
  | transport
  deriving DecidableEq

/-- Qualification provenance includes both kind and version. -/
inductive Source where
  /-- Part and revision. -/
  | part (id revision : Nat)
  /-- Composition and revision. -/
  | package (id revision : Nat)
  deriving DecidableEq

/-- An exact connected component identity, supplied in the qualified record. -/
structure Issue where
  /-- Owning record. -/
  source : Source
  /-- Record-local identifier. -/
  id : Nat
  /-- Current revision. -/
  revision : Nat
  /-- Required setup fact if restricted. -/
  qualifier : Option Nat
  /-- Known failure rather than deviation. -/
  failure : Bool
  deriving DecidableEq

/-- A single parsed acknowledgement, with no wildcard or type-level constructor. -/
structure Ack where
  /-- Owning record. -/
  source : Source
  /-- One deviation. -/
  id : Nat
  /-- Reviewed revision. -/
  revision : Nat
  /-- Decision reference. -/
  reference : String
  /-- Named approver. -/
  approver : String
  /-- Decision date. -/
  date : String
  deriving DecidableEq

/-- Incomplete, stale or unrelated records cannot discharge a deviation. -/
def current (i : Issue) (a : Ack) : Bool :=
  !i.failure && decide (a.source = i.source ∧ a.id = i.id ∧ a.revision = i.revision) &&
    !a.reference.isEmpty && !a.approver.isEmpty && !a.date.isEmpty

/-- Identifies the endpoint and the required maximum elapsed time in route ticks. -/
inductive Claim where
  /-- True arrival to visible miss. -/
  | detection (maximum : Nat)
  /-- Dispatch request to receive outcome. -/
  | response (maximum : Nat)
  deriving DecidableEq

/-- Functional settings of the modeled serialized Publish endpoint. -/
structure QoS where
  /-- Queue slots. -/
  depth : Nat
  /-- Required priority. -/
  priority : UPriority
  /-- Reliability request. -/
  reliable : Bool
  /-- Evict oldest on overflow if true. -/
  dropOldest : Bool
  /-- Monitor declaration or event-only. -/
  timing : Option Timing
  deriving DecidableEq

/-- Named route and supported-configuration evidence for the requested settings. -/
structure Route where
  /-- Unique endpoint key after normalization. -/
  key : Nat
  /-- Declared functional settings. -/
  requested : QoS
  /-- Capability witness for this endpoint. -/
  offered : QoS
  /-- Required finite endpoint. -/
  finite : Option Claim
  /-- Supported response maximum. -/
  responseBound : Option Nat
  /-- Required assurance scope. -/
  assurance : Option SafetyLevel
  /-- Evidence-backed scope. -/
  assessed : Option SafetyLevel
  /-- Optional detection budget. -/
  budget : Option Nat
  /-- Part and package revisions in use. -/
  sources : List Source
  /-- Established scope fact if available. -/
  fact : Option Nat
  /-- Requested finite recovery after credit exhaustion. -/
  recovery : Option Nat := none
  /-- Requested sustained releases per interval. -/
  throughput : Option Nat := none
  deriving DecidableEq

/-- Declared graph role checked against a part's admitted roles and phase. -/
structure UseSite where
  /-- Declared component. -/
  part : Source
  /-- Actual role. -/
  role : Nat
  /-- Qualified roles. -/
  permitted : List Nat
  /-- Runtime use. -/
  runtime : Bool
  /-- Restricted to initialization. -/
  startupOnly : Bool
  deriving DecidableEq

/-- Local inputs. External checks stay with their producer. -/
structure Evidence where
  /-- Qualification records. -/
  issues : List Issue := []
  /-- All acknowledgement records. -/
  acks : List Ack := []
  /-- Declared uses. -/
  graph : List UseSite := []
  /-- Allowed parts. -/
  declared : List Source := []
  /-- Advisory from transport. -/
  transportCaution : Bool := false
  deriving DecidableEq

/-- Unknown scope facts do not establish exclusion. -/
def reached (r : Route) (i : Issue) : Bool :=
  decide (i.source ∈ r.sources) &&
    match i.qualifier, r.fact with
    | some q, some f => q == f
    | _, _ => true

/-- Reject conflicting revisions at the canonical source and issue key. -/
def normalized (routes : List Route) (e : Evidence) : Bool :=
  decide ((routes.map Route.key).Nodup ∧
    (e.issues.map fun i => (i.source, i.failure, i.id)).Nodup)

/-- Classification controls strict refusal only. -/
inductive Severity where
  /-- Rule violation. -/
  | forbidden
  /-- Unacknowledged deviation. -/
  | denied
  /-- Nonblocking observation. -/
  | warning
  deriving DecidableEq

/-- Check provenance and its actionable remedy are separate from severity. -/
structure Finding where
  /-- Affected subject. -/
  subject : Subject
  /-- Disposition class. -/
  severity : Severity
  /-- Rule or requirement identifier. -/
  rule : String
  /-- Suggested correction. -/
  fix : String
  /-- Original record when applicable. -/
  issue : Option Issue := none
  /-- Graph use responsible for a checker-produced violation. -/
  site : Option UseSite := none
  deriving DecidableEq

/-- Expand one reached record. A current acknowledgement anywhere in the list suffices. -/
def finding (key : Nat) (acks : List Ack) (i : Issue) : Finding :=
  if i.failure then
    ⟨.route key, .forbidden, "req~ssr-strict-known-failure-refused~1",
      "Replace failing revision", some i, none⟩
  else
    ⟨.route key, if acks.any (current i) then .warning else .denied,
      "req~ssr-strict-deviation-refused~1", "Review current deviation", some i, none⟩

/-- A deadline without a budget is outside the strict detection-budget check. -/
def overBudget (r : Route) : Bool :=
  match r.requested.timing, r.budget with
  | some t, some limit => !(t.detection.any fun bound => bound ≤ limit)
  | _, _ => false

-- SPEC-GAP [A05-S04]: Apply rule placement only when policy checks are active.
/-- Run policy when building this route, retaining every reached issue. -/
def inspectRoute (m : Mode) (r : Route) (e : Evidence) : List Finding :=
  if m = .off then [] else
  let issues := (e.issues.filter (reached r)).map (finding r.key e.acks)
  if overBudget r then
    { subject := .route r.key, severity := .forbidden,
      rule := "req~ssr-detection-bound-refused~1", fix := "Establish a fitting bound" } :: issues
  else issues

/-- Compute violations from declared graph membership, roles and actual use phase. -/
def graphFindings (e : Evidence) : List Finding :=
  e.graph.filterMap fun site =>
    if site.part ∉ e.declared ∨ site.role ∉ site.permitted ∨
        (site.runtime ∧ site.startupOnly) then
      some { subject := .setup, severity := .forbidden,
             rule := if site.part ∉ e.declared then
                       "req~ssr-strict-declared-graph-finding-unadmitted~1"
                     else if site.role ∉ site.permitted then
                       "req~ssr-strict-declared-graph-finding-misused-helper~1"
                     else "req~ssr-strict-declared-graph-finding-helper-out-of-phase~1",
             fix := "Use an admitted part, role and phase", site := some site }
    else none

/-- Non-route rules run at transition. A caution is a supplied observation. -/
def transition (m : Mode) (e : Evidence) : List Finding :=
  if m = .off then [] else
  if e.transportCaution then
    { subject := .transport, severity := .warning, rule := "transport advisory",
      fix := "Review transport conditions" } :: graphFindings e
  else graphFindings e

/-- Ordinary failures identify the requested setting or claim and missing evidence. -/
inductive Cause where
  /-- Invalid deadline parameter. -/
  | deadline (setting : DeadlineError)
  /-- Settings differ from offered capability. -/
  | capability
  /-- No queue space declared. -/
  | depth
  /-- Missing or excessive bound. -/
  | timing (endpoint : Claim)
  /-- Missing matching qualification. -/
  | scope (level : SafetyLevel)
  /-- Blocking finding. -/
  | policy (reason : Finding)
  /-- Noncanonical input. -/
  | duplicateKey
  /-- Insufficient caller storage. -/
  | storage
  /-- Clock unavailable. -/
  | clocks
  /-- Time provider failed its configuration check. -/
  | providerFailed
  /-- The deferred profile has no finite recovery evidence. -/
  | recovery (ticks : Nat)
  /-- No minimum release rate is established. -/
  | throughput (rate : Nat)
  /-- Spent initialization handle. -/
  | consumed
  /-- Initialization attempted after entry. -/
  | runtime
  /-- Supervisor stop observed. -/
  | stopped
  deriving DecidableEq

/-- Keep functional QoS, named endpoint evidence and assessed scope independent. -/
def ordinary (r : Route) : Option Cause :=
  let err := r.requested.timing.bind deadlineError
  if err.isSome then err.map Cause.deadline
  else if r.requested.depth = 0 then some .depth
  else if r.requested ≠ r.offered then some .capability
  else if r.recovery.isSome then r.recovery.map Cause.recovery
  else if r.throughput.isSome then r.throughput.map Cause.throughput
  else
    let missing := r.finite.filter fun
      | .detection bound =>
        !((r.requested.timing.bind Timing.detection).any (· ≤ bound))
      | .response bound => !(r.responseBound.any (· ≤ bound))
    match missing with
    | some claim => some (.timing claim)
    | none => (r.assurance.filter fun level => r.assessed ≠ some level).map Cause.scope

/-- Warnings never block. This dispatcher also accepts synthetic non-route denials. -/
def dispatch (m : Mode) (f : Finding) : Option Subject :=
  if (m = .enforce ∨ m = .locked) ∧ f.severity ≠ .warning then some f.subject else none

/-- Route settings and detection parameters remain available even when setup fails. -/
structure RouteResult where
  /-- Requested configuration and supporting records. -/
  route : Route
  /-- Finite bound when established. -/
  detection : Option Nat
  /-- All route findings. -/
  findings : List Finding
  /-- First blocking cause. -/
  error : Option Cause
  deriving DecidableEq

/-- Compute ordinary refusals first. A strict failure can only add a refusal. -/
def buildRoute (m : Mode) (r : Route) (e : Evidence) : RouteResult :=
  let fs := inspectRoute m r e
  let strict := fs.find? (fun f => (dispatch m f).isSome)
  { route := r, detection := r.requested.timing.bind Timing.detection, findings := fs,
    error := (ordinary r).orElse fun _ => strict.map Cause.policy }

/-- Complete acknowledgement inventory, retaining stale records and actual affected keys. -/
def ackRows (routes : List Route) (e : Evidence) : List (Ack × Bool × List Nat) :=
  e.acks.map fun a =>
    let matchesId := e.issues.filter fun i =>
      !i.failure && decide (i.source = a.source ∧ i.id = a.id)
    (a, matchesId.any (fun i => current i a),
      (routes.filter fun r => matchesId.any (reached r)).map Route.key)

/-- Expand every known failure even if no route is affected. -/
def failureRows (routes : List Route) (e : Evidence) : List (Issue × List Nat) :=
  (e.issues.filter Issue.failure).map fun i =>
    (i, (routes.filter fun r => reached r i).map Route.key)

end UPProtocol.Safety
