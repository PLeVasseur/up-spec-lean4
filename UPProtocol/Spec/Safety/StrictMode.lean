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
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc `req~ssr-strict-report~2`,
  `req~ssr-strict-report-ack-freshness~3`, `req~ssr-strict-report-ack-target-resolution~1`
* safety/elements/up-rust/strict-mode/report-routes-and-deployment.adoc
  `req~ssr-strict-report-routes-ending-paths~2`
* safety/requirements/up-rust/up-l1/runtime/synchronous-traffic-and-qos-declarations.adoc
  `req~ssr-qos-neither-asil-refusal-forbidden~1`
* safety/requirements/up-rust/up-l1/runtime/qos-timing-and-overflow.adoc
  `req~ssr-claim-unestablished-refused~1`, `req~ssr-detection-bound-refused~2`,
  `req~ssr-claim-admitted-on-evidence~1`, `req~ssr-detection-bound-reported~2`,
  `req~ssr-detection-bound-finding-names-endpoint~1`
-/

namespace UPProtocol.Safety

/-- Assurance scope tag used by the safety profile (QM or ASIL-B). It is not a wire-level
protobuf field and is owned by this layer, not by the neutral prelude. -/
inductive SafetyLevel where
  /-- Quality Management (`QM`) scope. -/
  | qm
  /-- Automotive Safety Integrity Level B (`ASIL-B`) scope. -/
  | asilB
  deriving DecidableEq, Repr, BEq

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

/-- A single parsed acknowledgement, with optional explicit supplied-ID list to exercise
record-level target-resolution precedence (`req~ssr-strict-report-ack-target-resolution~1`). -/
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
  /-- Optional explicit supplied `(source?, id)` entries (`none` = single `[ (some source, id) ]`;
  `some []` = missing identifier; `some [_, _,..]` = bundled multi-target record). -/
  suppliedIds : Option (List (Option Source × Nat)) := none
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
  /-- Explicit `event_only` declaration when `timing = none`
  ( `req~ssr-qos-neither-asil-refusal-forbidden~1`). -/
  eventOnly : Bool := true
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

/-- The actual source-specific absence state of a value that the source does not supply
(`req~ssr-strict-report-claims-phases~2`, `req~ssr-strict-report-claims-evidence-state~2`). -/
inductive Absence where
  /-- Undeclared in setup. -/
  | undeclared
  /-- Omitted from a present record. -/
  | missing
  /-- The source record itself is unavailable. -/
  | unavailable
  deriving DecidableEq

/-- A reported claim field: the supplied value, or the actual absence state, never a single
undifferentiated absent marker. -/
inductive Field (α : Type) where
  /-- Supplied value. -/
  | given (value : α)
  /-- No value, with the actual source-specific absence state. -/
  | absent (state : Absence)
  deriving DecidableEq

/-- The supplied value, forgetting how an absence arose. -/
def Field.toOption {α : Type} : Field α → Option α
  | .given v => some v
  | .absent _ => none

/-- A declared protected survival or recovery domain, or the declared `not applicable` marker,
which is distinct from every absence state (`req~ssr-strict-report-claims-domain~3`). -/
inductive Domain where
  /-- Process, partition or reset domain identifier. -/
  | scope (id : Nat)
  /-- The claim promises no survival or recovery. -/
  | notApplicable
  deriving DecidableEq

/-- One declaration attached to a specific claim. Missing fields remain visible on refusal with
their actual absence state. -/
structure ClaimSupport where
  /-- Declared execution phases. -/
  phases : Field (List Nat) := .absent .undeclared
  /-- Protected survival, recovery or reset domain. -/
  reset : Field Domain := .absent .undeclared
  /-- Promised fault sets. -/
  faults : Field (List Nat) := .absent .undeclared
  /-- Backing configuration. -/
  configuration : Field Source := .absent .undeclared
  /-- Evidence record and its verbatim state. -/
  record : Field (Source × EvidenceState) := .absent .undeclared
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

/-- A route's declared non-native, non-shared ending path or explicit `inapplicable` marker,
kept distinct from every 3-way absence state (`undeclared`, `missing`, `unavailable`) under
 `req~ssr-strict-report-routes-ending-paths~2`. -/
inductive EndingPath where
  /-- Declared non-native, non-shared ending path identifier. -/
  | declared (id : Nat)
  /-- Route admits no owned values, so an ending path is inapplicable. -/
  | inapplicable
  deriving DecidableEq

/-- Ending-path evidence of one serialized owned-value route across its setup declaration and a
separate reporting record ( `req~ssr-strict-report-routes-ending-paths~2`). `none`
means the record itself is unavailable; `some none` means the present record omits the field. -/
structure EndingPathSources where
  /-- The route's setup declaration record and its ending-path declaration. -/
  setup : Option (Option EndingPath)
  /-- A separate reporting record supplied apart from setup. -/
  report : Option (Option EndingPath)
  deriving DecidableEq

/-- Reported ending path in deterministic absence precedence
(`req~ssr-strict-report-routes-ending-paths~2`): a declared path is reported verbatim;
`undeclared` whenever a present setup declaration omits it (never `missing`, whatever the
reporting record says); `missing` only when a separate available reporting record omits the
field without evidence of setup non-declaration; otherwise `unavailable`. -/
def endingPathField (src : EndingPathSources) : Field EndingPath :=
  match src.setup with
  | some (some p) => .given p
  | some none => .absent .undeclared
  | none =>
    match src.report with
    | some (some p) => .given p
    | some none => .absent .missing
    | none => .absent .unavailable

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
  /-- Whether this route is a detector route of the E2E wire. -/
  detector : Bool := false
  /-- Declared ending path (or `inapplicable`), or exact 3-way absence state
  ( `req~ssr-strict-report-routes-ending-paths~2`). -/
  endingPath : Field EndingPath := .given .inapplicable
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
  /-- Exact package revisions with a supplied compatibility record. -/
  compatibility : List Source := []
  deriving DecidableEq

/-- Every part the route uses: declared sources plus every setup-visible use. -/
def routeParts (r : Route) : List Source := r.sources ++ r.uses.map UseSite.part

/-- Unknown scope facts do not establish exclusion. Reach is computed from actual use, so a
used part omitted from `sources` is still reached. -/
def reached (r : Route) (i : Issue) : Bool :=
  decide (i.source ∈ routeParts r) &&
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

/-- One failing deadline-declaring endpoint and its complete detection-bound measurement:
`D`, `L`, `r` and `J` in ticks of the stated clock scale, and the established bound
`D + 2L + r + J` or its explicit absence (
`req~ssr-detection-bound-finding-names-endpoint~1`). -/
structure EndpointBound where
  /-- Failing receive endpoint key. -/
  key : Nat
  /-- Declared arrival deadline `D`. -/
  deadline : Nat
  /-- Declared arrival latency `L`. -/
  latency : Nat
  /-- Monitor resolution `r`. -/
  resolution : Nat
  /-- Established configuration bound `J`, or its explicit absence. -/
  publication : Option Nat
  /-- Established detection bound, or explicit absence of a finite bound. -/
  bound : Option Nat
  /-- Units: nanoseconds per tick of the endpoint's clock. -/
  nsPerTick : Nat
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
  /-- Every failing deadline endpoint of a detection-bound finding, sorted by key. -/
  endpoints : List EndpointBound := []
  /-- The route reaction budget a detection-bound finding was compared against. -/
  budget : Option Nat := none
  deriving DecidableEq

/-- Expand one reached record. A current acknowledgement anywhere in the list suffices. -/
def finding (key : Nat) (acks : List Ack) (i : Issue) : Finding :=
  if i.failure then
    { subject := .route key, severity := .forbidden,
      rule := "req~ssr-strict-known-failure-refused~1", fix := "Replace failing revision",
      issue := some i }
  else
    { subject := .route key, severity := if acks.any (current i) then .warning else .denied,
      rule := "req~ssr-strict-deviation-refused~2", fix := "Review current deviation",
      issue := some i }

/-- The normalized route reaction budget: the strictest budget that any endpoint of the shared
route declares, so no endpoint escapes its route's budget by omitting it. -/
def routeBudget (peers : List Route) (id : Nat) : Option Nat :=
  ((peers.filter (·.routeId == id)).filterMap Route.budget).min?

/-- Full measurement of one deadline endpoint. -/
def endpointBound (r : Route) (t : Timing) : EndpointBound :=
  ⟨r.key, t.deadline, t.latency, t.resolution, t.publication, t.detection, t.clock.nsPerTick⟩

/-- An endpoint fails the budget when it declares a deadline and has no finite bound or one
strictly over the budget. Equality passes. A deadline-less endpoint contributes nothing. -/
def failsBudget (limit : Nat) (r : Route) : Bool :=
  r.requested.timing.any fun t => !(t.detection.any (· ≤ limit))

/-- Every failing endpoint of one route, sorted by key so the finding does not depend on
endpoint declaration order. -/
def failingEndpoints (peers : List Route) (id limit : Nat) : List EndpointBound :=
  ((peers.filter fun p => p.routeId == id && failsBudget limit p).filterMap fun p =>
    p.requested.timing.map (endpointBound p)).mergeSort fun a b => a.key ≤ b.key

/-- One detection-bound finding per route with a budget, naming the route, every failing
deadline endpoint with its measurement and the budget. -/
def budgetFinding (peers : List Route) (id : Nat) : Option Finding :=
  (routeBudget peers id).bind fun limit =>
    let failing := failingEndpoints peers id limit
    if failing.isEmpty then none else
      some { subject := .route id, severity := .forbidden,
             rule := "req~ssr-detection-bound-refused~2", fix := "Establish a fitting bound",
             endpoints := failing, budget := some limit }

/-- Route-level detection-budget check over all endpoints, in active modes only. -/
def budgetFindings (m : Mode) (peers : List Route) : List Finding :=
  if m = .off then [] else (peers.map Route.routeId).eraseDups.filterMap (budgetFinding peers)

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
  let declaredBad := u.declaredRole.any (· ∉ u.permitted)
  let undeclared := e.asil && (helper || adapter) && u.declaredRole.isNone
  let undeclaredHelper := undeclared && helper
  let undeclaredAdapter := undeclared && adapter
  let unapproved := e.asil && (helper || adapter) && (!u.selected || !u.accounted)
  flag (absent || invalid || unapproved)
    "req~ssr-strict-declared-graph-finding-unadmitted~1"
    "Use an admitted component" ++
  flag invalid "req~ssr-strict-declared-graph-finding-forbidden-crate~1"
    "Remove the unadmitted layer" ++
  flag (helper && !u.selected) "req~ssr-strict-declared-graph-finding-misused-helper~1"
    "Select the startup helper explicitly" ++
  flag (helper && (u.runtime || misuse || declaredBad))
    "req~ssr-strict-declared-graph-finding-helper-out-of-phase~1"
    "Restrict use to pre-transition startup backing" ++
  flag (adapter && declaredBad)
    "req~ssr-strict-declared-graph-finding-adapter-declared-out-of-role~1"
    "Declare an existing wire or provider role" ++
  flag (adapter && (misuse || declaredBad))
    "req~ssr-strict-declared-graph-finding-adapter-used-out-of-role~1"
    "Use only as a wire or allocation provider" ++
  --  pinned: a missing required declaration of an ASIL helper or adapter selection.
  flag undeclaredHelper "req~ssr-strict-rule-helper-declaration~1"
    "Declare the role of every ASIL helper" ++
  flag undeclaredAdapter "req~ssr-strict-rule-adapter-declaration~1"
    "Declare the wire or allocation-provider role of every ASIL adapter"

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
  warn e.earlyClock "req~ssr-strict-report-warning-early-clock~2" "Check wall synchronization"

/--  pinned to `req~ssr-strict-rule-package-unoffered~1`,
`req~ssr-strict-rule-package-releaser-missing~1` and `req~ssr-strict-rule-package-compat-missing~1`.
Resolve each exact package revision of a route that claims assurance. The claimed support
class is separate from the releaser authority and the compatibility record. -/
def packageTriggers (r : Route) (e : Evidence) : List Trigger :=
  if r.assurance.isNone then [] else
  r.sources.flatMap fun src => match src with
    | .part .. => []
    | .package id rev =>
      match e.packages.find? (fun p => p.id == id && p.revision == rev) with
      | none => [⟨"req~ssr-strict-rule-package-unoffered~1", "Supply this package revision",
          none, false⟩]
      | some row =>
        (match row.authority with
          | some .supported | some (.extension _) => []
          | _ => [⟨"req~ssr-strict-rule-package-releaser-missing~1",
              "Name the releasing authority",
              none, false⟩]) ++
        (if e.compatibility.contains src then [] else
          [⟨"req~ssr-strict-rule-package-compat-missing~1", "Supply the compatibility record",
            none, false⟩])

/-- Route use, linked members and the declared sources must agree before issue checks.
pinned to `req~ssr-strict-known-failure-scope-no-unproved-exclusion~1` (a missing or
inconsistent setup fact never establishes exclusion) with the refusal following the actual
dependency graph (`req~ssr-strict-graph-not-by-name~1`). -/
def inventoryTriggers (r : Route) (e : Evidence) : List Trigger :=
  let unlisted := r.uses.any fun u => u.part ∉ r.sources
  let unlinked := e.members.any fun ms => (routeParts r).any (· ∉ ms)
  if unlisted || unlinked then
    [⟨"req~ssr-strict-known-failure-scope-no-unproved-exclusion~1",
      "List every used part in the route sources and the build members", none, false⟩]
  else []

/--  (`req~ssr-qos-neither-asil-refusal-forbidden~1`): an ASIL non-detector receive
route declaring neither a deadline nor `event_only` yields a `forbidden` finding (blocking in
Enforce and Locked, reported without refusal in Report, not refused in Off). -/
def neitherTriggers (r : Route) (e : Evidence) : List Trigger :=
  if e.asil && !r.detector && r.requested.timing.isNone && !r.requested.eventOnly then
    [⟨"req~ssr-qos-neither-asil-refusal-forbidden~1",
      "Declare a deadline or event_only() on this ASIL non-detector receive route",
      none, false⟩]
  else []

/-- In active states perform the applicable local checks at route build. The detection-budget
check spans all endpoints of a route and runs separately in `budgetFindings`. -/
def inspectRoute (m : Mode) (r : Route) (e : Evidence) : List Finding :=
  if m = .off then [] else
  let issues := (e.issues.filter (reached r)).map (finding r.routeId e.acks)
  let checks := (r.uses.flatMap (siteTriggers e) ++ packageTriggers r e ++
    inventoryTriggers r e ++ neitherTriggers r e).map (Trigger.place (.route r.routeId))
  issues ++ checks

/-- Remaining local checks run at transition in active modes. -/
def transition (m : Mode) (e : Evidence) : List Finding :=
  if m = .off then [] else
    (setupTriggers m e).map (Trigger.place .setup) ++
    (transportTriggers e).map (Trigger.place .transport)

/-- The claim whose support is checked. -/
inductive ClaimKind where
  /-- Finite timing claim. -/
  | timing
  /-- Assurance scope claim. -/
  | assurance
  deriving DecidableEq

/-- The first missing condition of a claim's support. -/
inductive Missing where
  /-- No declared execution phases. -/
  | phases
  /-- No termination or reset domain. -/
  | reset
  /-- No promised fault sets. -/
  | faults
  /-- No backing configuration. -/
  | configuration
  /-- No evidence record at all. -/
  | record
  /-- The record's verbatim state is not established. -/
  | state (s : EvidenceState)
  /-- The record names a revision this route does not use. -/
  | stale (source : Source)
  /-- The backing configuration names a revision this route has not installed. -/
  | uninstalled (source : Source)
  deriving DecidableEq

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
  /-- A required claim lacks established support, with the missing condition. -/
  | unestablished (claim : ClaimKind) (missing : Missing)
  deriving DecidableEq

/-- Established support for the required claim. Timing claims also need their declared phases,
reset domain, fault sets and configuration. Any supplied backing configuration must name a part
or package revision this route actually installed. Every claim needs a record that
is explicitly established and names a part or package revision this route actually uses
-/
def ClaimSupport.missing (r : Route) (kind : ClaimKind) (c : ClaimSupport) : Option Missing :=
  if kind == .timing && c.phases.toOption.isNone then some .phases
  else if kind == .timing && c.reset.toOption.isNone then some .reset
  else if kind == .timing && c.faults.toOption.isNone then some .faults
  else if kind == .timing && c.configuration.toOption.isNone then some .configuration
  else match c.configuration.toOption.filter (fun src => decide (src ∉ r.sources)) with
  | some src => some (.uninstalled src)
  | none => match c.record.toOption with
    | none => some .record
    | some (src, st) =>
      if st != .established then some (.state st)
      else if src ∉ r.sources then some (.stale src)
      else none

/-- Independent support relation: the claim is bound to an established record and,
where supplied or required, to a backing configuration revision that the route installed. -/
def SupportBound (r : Route) (kind : ClaimKind) (c : ClaimSupport) : Prop :=
  (kind = .timing → c.phases.toOption.isSome ∧ c.reset.toOption.isSome ∧
    c.faults.toOption.isSome ∧ ∃ src, c.configuration.toOption = some src) ∧
  (∀ src, c.configuration.toOption = some src → src ∈ r.sources) ∧
  ∃ src, c.record.toOption = some (src, .established) ∧ src ∈ r.sources

/-- Reject every required claim whose support is not established, in every mode. -/
def unestablished (r : Route) : Option Cause :=
  match r.finite.bind (fun _ => r.timingSupport.missing r .timing) with
  | some why => some (.unestablished .timing why)
  | none =>
    (r.assurance.bind fun _ => r.assuranceSupport.missing r .assurance).map
      (Cause.unestablished .assurance)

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
    | none =>
      match r.assurance.filter fun level => r.assessed ≠ some level with
      | some level => some (.scope level)
      | none => unestablished r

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

/-- Three-way revision status of an acknowledgement against the active deviation it identifies
(`req~ssr-strict-report-ack-freshness~3`). -/
inductive AckStatus where
  /-- Names the deviation's active revision. -/
  | current
  /-- Names an earlier, superseded revision. -/
  | stale
  /-- Names a future or unknown revision, or identifies no active deviation. -/
  | unmatched
  deriving DecidableEq

/-- Content validity of an acknowledgement, independent of its revision status. -/
def Ack.complete (a : Ack) : Bool :=
  !a.reference.isEmpty && !a.approver.isEmpty && !a.date.isEmpty

/-- Five-way acknowledgement target-resolution outcome in record-level precedence order
(`req~ssr-strict-report-ack-target-resolution~1`): `multiTarget` first whenever more than one
deviation identifier is bundled, then `missing`, then the active-match count of the single
identifier after source qualification (`0` `zeroTargets`, `1` `resolved`, `> 1`
`sourceCollision`). -/
inductive TargetResolution where
  /-- Exactly one active deviation matches after any source qualification. -/
  | resolved
  /-- Omits the deviation identifier. -/
  | missing
  /-- Identifier matches no active deviation. -/
  | zeroTargets
  /-- Record bundles more than one supplied deviation identifier. -/
  | multiTarget
  /-- More than one active deviation matches the single identifier after any source
  qualification, across part and package records or across several same-category part records. -/
  | sourceCollision
  deriving DecidableEq

/-- Active deviations matching one supplied `(source?, id)` entry: an explicit source
qualification is applied first; an unqualified identifier is matched across every applicable
authoritative record (binding, wire, provider and element part records, and composition-package
records), independently of revision. -/
def ackMatches (e : Evidence) : Option Source × Nat → List Issue
  | (none, id) => e.issues.filter fun i => !i.failure && i.id == id
  | (some src, id) => e.issues.filter fun i => !i.failure && decide (i.source = src ∧ i.id = id)

/-- Resolve an acknowledgement record's target in strict record-level precedence order
(`req~ssr-strict-report-ack-target-resolution~1`):
1. `multiTarget` whenever the record bundles more than one supplied deviation identifier (even if
   one would collide or match zero targets);
2. `missing` when the record supplies no identifier;
3. otherwise count the active deviations matching its single identifier after any source
   qualification: `zeroTargets` for none, `resolved` for exactly one, and `sourceCollision` for
   more than one (across part and package records, or across several same-category part records
   in any declaration order). -/
def resolveAckTarget (e : Evidence) (a : Ack) : TargetResolution :=
  match a.suppliedIds.getD [(some a.source, a.id)] with
  | [] => .missing
  | _ :: _ :: _ => .multiTarget
  | [entry] =>
    match ackMatches e entry with
    | [] => .zeroTargets
    | [_] => .resolved
    | _ :: _ :: _ => .sourceCollision

/-- The active deviation an acknowledgement uniquely identifies. Zero targets, multiple targets,
missing IDs or a source collision resolve to none, so the record is unmatched
(`req~ssr-strict-report-ack-freshness~3`, `req~ssr-strict-report-ack-target-resolution~1`). -/
def activeDeviation (e : Evidence) (a : Ack) : Option Issue :=
  match a.suppliedIds.getD [(some a.source, a.id)] with
  | [entry] =>
    match ackMatches e entry with
    | [i] => some i
    | _ => none
  | _ => none

/-- Revision status, computed independently of the acknowledgement's content validity. -/
def ackStatus (e : Evidence) (a : Ack) : AckStatus :=
  match activeDeviation e a with
  | none => .unmatched
  | some i =>
    if a.revision = i.revision then .current
    else if a.revision < i.revision then .stale
    else .unmatched

/-- One supplied acknowledgement with its target-resolution outcome, revision status, separate
validity and the routes whose reached deviation it identifies. -/
structure AckRow where
  /-- Supplied record. -/
  ack : Ack
  /-- Target-resolution outcome in record-level precedence order. -/
  resolution : TargetResolution
  /-- Current, stale or unmatched. -/
  status : AckStatus
  /-- Content validity, independent of status. -/
  valid : Bool
  /-- Routes reaching the identified deviation. -/
  routes : List Nat
  deriving DecidableEq

/-- Complete acknowledgement inventory, retaining stale records and actual affected keys. -/
def ackRows (routes : List Route) (e : Evidence) : List AckRow :=
  e.acks.map fun a =>
    let matchesId := e.issues.filter fun i =>
      !i.failure && decide (i.source = a.source ∧ i.id = a.id)
    ⟨a, resolveAckTarget e a, ackStatus e a, a.complete,
      (routes.filter fun r => matchesId.any (reached r)).map Route.routeId |>.eraseDups⟩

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
