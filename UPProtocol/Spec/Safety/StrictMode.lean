import UPProtocol.Spec.Safety.Timing

/-!
# Four-state policy and route admission

## Main definitions
`Route`, `Evidence`, `inspectRoute`, `buildRoute` and `transition`.

## Main theorems
See `Thm.Safety.StrictMode` for refusal precedence and reachable subjects.

## up-spec References
* safety/elements/up-rust/strict-mode/declared-graph-admitted.adoc
  `req~ssr-strict-declared-graph-admit-asil-helper~1`
* safety/elements/up-rust/strict-mode/declared-graph-findings.adoc
* safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc
  `req~ssr-qos-consistent-declarations~1`, `req~ssr-qos-consistent-overflow~1`,
  `req~ssr-qos-consistent-history~1`, `req~ssr-qos-endpoint-settings-not-refused~1`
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
  /-- One shared route identifier. -/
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
  /-- History declaration after defaulting. -/
  history : Nat := 0
  /-- Evict oldest on overflow if true. This profile excludes wait policies. -/
  dropOldest : Bool
  /-- Monitor declaration or event-only. -/
  timing : Option Timing
  deriving DecidableEq

/-- A reported record's state. Absence of the entire record is a separate option. -/
inductive EvidenceState where
  /-- Positive assessment. -/
  | established
  /-- Undetermined status. -/
  | unknown
  /-- Record explicitly says missing. -/
  | missing
  /-- Negative result. -/
  | failed
  deriving DecidableEq

/-- One declaration attached to a specific claim. Missing fields remain visible on refusal. -/
structure ClaimSupport where
  /-- Declared execution phases. -/
  phases : Option (List Nat) := none
  /-- Termination or reset domain. -/
  reset : Option Nat := none
  /-- Promised fault sets. -/
  faults : Option (List Nat) := none
  /-- Backing configuration. -/
  configuration : Option Source := none
  /-- Evidence record and its verbatim state. -/
  record : Option (Source × EvidenceState) := none
  deriving DecidableEq

/-- Classification of a setup-observable part or selection. -/
inductive PartKind where
  /-- Startup provisioning only. -/
  | helper
  /-- Serialized owned-value adapter. -/
  | adapter
  /-- Unadmitted optional layer or forbidden crate. -/
  | forbiddenCrate
  /-- Other built component. -/
  | component
  deriving DecidableEq

/-- A setup-visible use. Role identifiers are local to the supplied qualification record. -/
structure UseSite where
  /-- Declared component. -/
  part : Source
  /-- Governing rules. -/
  kind : PartKind
  /-- Setup-observable role. -/
  role : Nat
  /-- Optional declaration, evaluated separately from use. -/
  declaredRole : Option Nat := none
  /-- Qualified startup-backing or wire/provider roles. -/
  permitted : List Nat := []
  /-- Graph accounts for functions, generated code, dependencies and retained state. -/
  accounted : Bool := false
  /-- Explicit functional selection. -/
  selected : Bool := false
  /-- Scheduled after transition. -/
  runtime : Bool := false
  /-- Known admissible replacement, if any. -/
  replacement : Option Source := none
  deriving DecidableEq

/-- Named route and supported-configuration evidence for the requested settings. -/
structure Route where
  /-- Shared route identifier on this transport. -/
  routeId : Nat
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
  /-- Route-specific uses run at build. -/
  uses : List UseSite := []
  /-- Evidence for the requested finite timing claim. -/
  timingSupport : ClaimSupport := {}
  /-- Evidence for the requested assurance claim. -/
  assuranceSupport : ClaimSupport := {}
  /-- Evidence for a separately named recovery claim. -/
  recoverySupport : ClaimSupport := {}
  /-- Evidence for any throughput claim. -/
  throughputSupport : ClaimSupport := {}
  deriving DecidableEq

/-- The package authority is supplied explicitly. Extensions identify their composer. -/
inductive Authority where
  /-- Supported by the element supplier. -/
  | supported
  /-- A named composer takes responsibility for an extension. -/
  | extension (composer : String)
  /-- Unoffered combination. -/
  | gap
  deriving DecidableEq

/-- Versioned package disclosure supplied to the reporting path. -/
structure PackageRow where
  /-- Identity. -/
  id : Nat
  /-- Version. -/
  revision : Nat
  /-- Supplier authority, if supplied. -/
  authority : Option Authority
  /-- Residual gaps. -/
  gaps : List Nat := []
  /-- Unresolved conditions. -/
  conditions : List Nat := []
  /-- Uncovered contexts. -/
  uncovered : List Nat := []
  /-- Missing evidence identifiers. -/
  missing : List Nat := []
  deriving DecidableEq

/-- Supplied setup evidence. An absent graph differs from a declared empty one. -/
structure Evidence where
  /-- Supplied composition package disclosures. -/
  packages : List PackageRow := []
  /-- Qualification records. -/
  issues : List Issue := []
  /-- All acknowledgement records. -/
  acks : List Ack := []
  /-- Allowed qualification sources for this configuration. -/
  declared : List Source := []
  /-- Claimed graph membership. -/
  graph : Option (List Source) := none
  /-- Build-supplied member inventory. -/
  members : Option (List Source) := none
  /-- Transition-scoped selections and uses. -/
  uses : List UseSite := []
  /-- This process contains ASIL traffic. -/
  asil : Bool := false
  /-- Unwinding in the image. -/
  unwinding : Bool := false
  /-- A C/D transport lacks above-capability measures. -/
  aboveMissing : Bool := false
  /-- A transport classification is missing. -/
  unclassified : Bool := false
  /-- No declared restart path. -/
  restartMissing : Bool := false
  /-- A QM transport shares this ASIL process. -/
  sharedQM : Bool := false
  /-- Clock earlier than the advisory threshold. -/
  earlyClock : Bool := false
  deriving DecidableEq

/-- Unknown scope facts do not establish exclusion. -/
def reached (r : Route) (i : Issue) : Bool :=
  decide (i.source ∈ r.sources) &&
    match i.qualifier, r.fact with
    | some q, some f => q == f
    | _, _ => true

/-- Core key normalization is independent of policy record quality. -/
def normalized (routes : List Route) : Bool := decide (routes.map Route.key).Nodup

/-- Report duplicate records separately. No issue key is a core endpoint identifier. -/
def uniqueIssues (e : Evidence) : Bool :=
  decide (e.issues.map fun i => (i.source, i.failure, i.id)).Nodup

/-- A refusal names the shared setting at fault. -/
inductive Shared where
  /-- Delivery guarantee. -/
  | reliability
  /-- Discard policy. -/
  | overflow
  /-- Requested history. -/
  | history
  deriving DecidableEq

/-- Compare shared settings before endpoint normalization. Depth and deadline stay local. -/
def disagreements (a b : Route) : List Shared :=
  if a.routeId ≠ b.routeId then [] else
    (if a.requested.reliable ≠ b.requested.reliable then [.reliability] else []) ++
    (if a.requested.dropOldest ≠ b.requested.dropOldest then [.overflow] else []) ++
    (if a.requested.history ≠ b.requested.history then [.history] else [])

/-- Compare each pair once, retaining all distinct route and setting conflicts. -/
def conflicts : List Route → List (Nat × Shared)
  | [] => []
  | a :: rest =>
    ((rest.flatMap fun b => (disagreements a b).map fun k => (a.routeId, k)) ++
      conflicts rest).eraseDups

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

/-- A local policy trigger can only forbid or warn. Denials require reached deviations. -/
structure Trigger where
  /-- The governing requirement identifier also names the check. -/
  rule : String
  /-- Concrete remedy. -/
  fix : String
  /-- Relevant use, including the replacement where supplied. -/
  site : Option UseSite := none
  /-- Advisory only. -/
  warning : Bool := false
  deriving DecidableEq

/-- Assign placement separately from the rule, retaining its precise subject. -/
def Trigger.place (subject : Subject) (x : Trigger) : Finding :=
  { subject, rule := x.rule, fix := x.fix, site := x.site,
    severity := if x.warning then .warning else .forbidden }

/-- Collect independent selection, membership and role errors at the same use. -/
def siteTriggers (e : Evidence) (u : UseSite) : List Trigger :=
  let flag := fun (bad : Bool) (rule fix : String) =>
    if bad then [Trigger.mk rule fix (some u) false] else []
  let absent := e.graph.any fun parts => u.part ∉ parts
  let invalid := u.kind == .forbiddenCrate
  let helper := u.kind == .helper
  let adapter := u.kind == .adapter
  let misuse := decide (u.role ∉ u.permitted)
  let unapproved := e.asil && (helper || adapter) && (!u.selected || !u.accounted)
  flag (absent || invalid || unapproved)
    "req~ssr-strict-declared-graph-finding-unadmitted~1"
    "Use an admitted component" ++
  flag invalid "req~ssr-strict-declared-graph-finding-forbidden-crate~1"
    "Remove the unadmitted layer" ++
  flag (helper && !u.selected) "req~ssr-strict-declared-graph-finding-misused-helper~1"
    "Select the startup helper explicitly" ++
  flag (helper && (u.runtime || misuse))
    "req~ssr-strict-declared-graph-finding-helper-out-of-phase~1"
    "Restrict use to pre-transition startup backing" ++
  flag (adapter && u.declaredRole.any (· ∉ u.permitted))
    "req~ssr-strict-declared-graph-finding-adapter-declared-out-of-role~1"
    "Declare an existing wire or provider role" ++
  flag (adapter && misuse)
    "req~ssr-strict-declared-graph-finding-adapter-used-out-of-role~1"
    "Use only as a wire or allocation provider"

/-- Check independent missing prerequisites even if graph membership cannot be evaluated. -/
def setupTriggers (m : Mode) (e : Evidence) : List Trigger :=
  let flag := fun (bad : Bool) (rule fix : String) =>
    if bad then [Trigger.mk rule fix none false] else []
  let built := (e.members.getD []).map fun part =>
    { part, kind := .component, role := 0 : UseSite }
  flag (m == .locked && e.graph.isNone)
    "req~ssr-strict-declared-graph-finding-missing-decl~1" "Declare the graph" ++
  flag (e.asil && e.graph.isNone)
    "req~ssr-strict-declared-graph-finding-missing-graph-asil~1" "Declare the ASIL graph" ++
  flag (m == .locked && e.members.isNone)
    "req~ssr-strict-declared-graph-finding-missing-members-strict-build~1"
    "Supply build members" ++
  flag (e.asil && e.members.isNone)
    "req~ssr-strict-declared-graph-finding-missing-members-asil~1" "Supply ASIL members" ++
  flag (e.asil && e.unwinding) "req~ssr-strict-rule-unwinding~1" "Build for abort" ++
  (built ++ e.uses).flatMap (siteTriggers e)

/-- Observable warnings and the transport capability check in RF2 and RF3. -/
def transportTriggers (e : Evidence) : List Trigger :=
  let warn := fun (bad : Bool) (rule fix : String) =>
    if bad then [Trigger.mk rule fix none true] else []
  (if e.aboveMissing then
     [Trigger.mk "req~ssr-strict-rule-capability-ceiling~1" "Supply measures" none false]
   else []) ++
  warn e.unclassified "req~ssr-strict-report-warning-unclassified-transport~1"
    "Classify the transport" ++
  warn e.restartMissing "req~ssr-strict-report-warning-no-restart-path~1"
    "Declare restart supervision" ++
  warn (e.sharedQM && e.asil) "req~ssr-strict-report-warnings~1" "Justify QM coexistence" ++
  warn e.earlyClock "req~ssr-strict-report-warning-early-clock~1" "Check wall synchronization"

/-- In active states perform the applicable local checks at route build. -/
def inspectRoute (m : Mode) (r : Route) (e : Evidence) : List Finding :=
  if m = .off then [] else
  let issues := (e.issues.filter (reached r)).map (finding r.routeId e.acks)
  let checks := (r.uses.flatMap (siteTriggers e)).map (Trigger.place (.route r.routeId))
  if overBudget r then
    { subject := .route r.routeId, severity := .forbidden,
      rule := "req~ssr-detection-bound-refused~1", fix := "Establish a fitting bound" } ::
      (issues ++ checks)
  else issues ++ checks

/-- Remaining local checks run at transition in active modes. -/
def transition (m : Mode) (e : Evidence) : List Finding :=
  if m = .off then [] else
    (setupTriggers m e).map (Trigger.place .setup) ++
    (transportTriggers e).map (Trigger.place .transport)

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
  /-- Shared QoS declarations disagree. -/
  | conflict (setting : Shared)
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
      (routes.filter fun r => matchesId.any (reached r)).map Route.routeId |>.eraseDups)

/-- Preserve reached deviations and acknowledgement state independently of failure rows. -/
def deviationRows (routes : List Route) (e : Evidence) : List (Issue × Bool × List Nat) :=
  e.issues.filterMap fun i =>
    let affected := (routes.filter fun r => reached r i).map Route.routeId |>.eraseDups
    if i.failure || affected.isEmpty then none else some (i, e.acks.any (current i), affected)

/-- Expand every known failure even if no route is affected. -/
def failureRows (routes : List Route) (e : Evidence) : List (Issue × List Nat) :=
  (e.issues.filter Issue.failure).map fun i =>
    (i, (routes.filter fun r => reached r i).map Route.routeId |>.eraseDups)

end UPProtocol.Safety
