import UPProtocol.Spec.Safety.StrictMode

/-!
# Image evidence and one-way entry

## Main definitions
`releaseGate`, `prepare` and `advance` separate image, route and transition decisions.

## Main theorems
See `Thm.Safety.Startup` for consumed handles, refusal reports and one-way traces.

## up-spec References
* safety/elements/up-rust/strict-mode/report-claims-and-packages.adoc
  `req~ssr-strict-report-claims-phases~2`, `req~ssr-strict-report-claims-domain~3`,
  `req~ssr-strict-report-claims-fault-sets~2`, `req~ssr-strict-report-claims-evidence-state~2`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc
  `req~ssr-strict-reports-caller-storage~2`, `req~ssr-strict-report-capacity-preflight~1`,
  `req~ssr-strict-report-capacity-shortage-refused~1`
* safety/elements/up-rust/strict-mode/report-guarantees.adoc
  `req~ssr-strict-report-resource-guarantees~1`, `req~ssr-strict-report-rg-admitted~1`
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc
  `req~ssr-strict-report-refused-request-admission~1`
* safety/elements/up-rust/strict-mode/report-routes-and-deployment.adoc
  `req~ssr-strict-report-routes-ending-paths~2`
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc `req~ssr-mode-entry~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-one-way~1`, `req~ssr-mode-fresh-checks-again~1`
* safety/elements/up-rust/build/build-checks-and-classic-routes.adoc
  `req~ssr-asil-build-check-refuses-unwind~1`
* safety/elements/up-rust/assumptions-of-use/build-configuration.adoc
  `aou~seooc-asil-profile-overflow-checks~1`
-/

namespace UPProtocol.Safety

/-- A generated inventory row, with digest covering content as well as location. -/
structure Site where
  /-- Stable site identifier. -/
  location : Nat
  /-- Observed content fingerprint. -/
  digest : Nat
  deriving DecidableEq

/-- Each producer supplies its baseline and observed build and release rows. -/
structure Inventory where
  /-- Accepted inventory. -/
  baseline : List Site
  /-- Generated build inventory. -/
  compiled : List Site
  /-- Generated final inventory. -/
  released : List Site
  /-- Reviewed build deltas. -/
  buildReviews : List (Option Site × Option Site)
  /-- Reviewed release deltas. -/
  releaseReviews : List (Option Site × Option Site)
  deriving DecidableEq

/-- Review old and new rows together, including additions and removals. -/
def reviewed (old new : List Site) (reviews : List (Option Site × Option Site)) : Bool :=
  let lookup := fun (rows : List Site) (key : Nat) => rows.find? (·.location == key)
  decide ((old.map Site.location).Nodup ∧ (new.map Site.location).Nodup) &&
    (old ++ new).all fun site =>
      let before := lookup old site.location
      let after := lookup new site.location
      decide (before = after ∨ (before, after) ∈ reviews)

/-- Final image declaration for the three producers in this profile. -/
structure Image where
  /-- Binary identity. -/
  revision : Nat
  /-- Element inventory. -/
  element : Inventory
  /-- Wire inventory. -/
  wire : Inventory
  /-- Binding inventory. -/
  binding : Inventory
  /-- Observed complete image graph. -/
  linked : List Source
  /-- Panic check embedded. -/
  embedded : Bool
  /-- Integrator-only strict-build switch. -/
  locked : Bool := false
  /-- Abort on panic. -/
  abort : Bool
  /-- Overflow checking active. -/
  overflowChecks : Bool
  /-- Test hook in configuration. -/
  testConfigured : Bool
  /-- Test hook in final image. -/
  testLinked : Bool
  deriving DecidableEq

/-- Embedding the compile guard is optional. Build inventory reviews are independent. -/
def buildGate (i : Image) : Bool :=
  (!i.embedded || i.abort) && [i.element, i.wire, i.binding].all fun p =>
    reviewed p.baseline p.compiled p.buildReviews

/-- Deployment requests are checked against the compiled selector type. -/
def imageMode (i : Image) (m : Mode) : Bool :=
  (selectMode i.locked (some m)).isSome

/-- Compare the final observed graph to the declared revisions and recheck inventories. -/
def releaseGate (i : Image) (declared : List Source) : Bool :=
  buildGate i && i.abort && i.overflowChecks && !i.testConfigured && !i.testLinked &&
    decide (i.linked = declared) && [i.element, i.wire, i.binding].all fun p =>
      reviewed p.baseline p.released p.releaseReviews

/-- Result of the platform check for a specific provider and package revision. -/
structure ClockCheck where
  /-- Checked provider. -/
  provider : Nat
  /-- Package contract against which it was checked. -/
  contract : Source
  /-- Platform's observed contract result. -/
  passed : Bool
  deriving DecidableEq

/-- The four closed resource guarantees reported per route scope. -/
inductive ResourceGuarantee where
  /-- No abnormal cleanup. -/
  | cleanup
  /-- No waiting acquisition. -/
  | acquire
  /-- No waiting release. -/
  | release
  /-- Recoverable exhaustion. -/
  | recover
  deriving DecidableEq

/-- All four guarantees, in report order. -/
def ResourceGuarantee.all : List ResourceGuarantee := [.cleanup, .acquire, .release, .recover]

/-- A reported guarantee scope: a route or a covered assured helper scope. -/
inductive GuaranteeScope where
  /-- One shared route. -/
  | route (id : Nat)
  /-- One covered assured helper scope. -/
  | helper (id : Nat)
  deriving DecidableEq

/-- Declared breadth of a guarantee's evidence. -/
inductive ScopeKind where
  /-- Local to one helper. -/
  | helperLocal
  /-- Covers one route. -/
  | routeScoped
  /-- Covers the whole process. -/
  | processWide
  deriving DecidableEq

/-- One supplied guarantee declaration. Every optional field keeps explicit absence, never a
synthesized value (`req~ssr-strict-report-rg-covered-ops~1`). -/
structure GuaranteeDecl where
  /-- Reported scope. -/
  scope : GuaranteeScope
  /-- Guarantee kind. -/
  guarantee : ResourceGuarantee
  /-- Declared breadth of the evidence. -/
  kind : ScopeKind
  /-- Exact declared covered operations. -/
  covered : Option (List Nat) := none
  /-- Declared transitive closure, verbatim. -/
  closure : Option (List Nat) := none
  /-- Execution contexts. -/
  contexts : Option (List Nat) := none
  /-- Execution phases. -/
  phases : Option (List Nat) := none
  /-- Protected survival or recovery domain. -/
  domain : Option Nat := none
  /-- Failure causes. -/
  causes : Option (List Nat) := none
  /-- Required by the integrator. -/
  required : Bool := false
  /-- Verbatim evidence state. -/
  state : EvidenceState
  /-- Configuration the guarantee rests on. -/
  configuration : Option Source := none
  /-- Evidence the guarantee rests on. -/
  evidence : Option Source := none
  deriving DecidableEq

/-- Established for its exact declared scope: positive state, a configuration and evidence, and
never narrower helper evidence reported as a route-wide guarantee. -/
def GuaranteeDecl.established (d : GuaranteeDecl) : Bool :=
  d.state == .established && d.configuration.isSome && d.evidence.isSome &&
    match d.scope, d.kind with
    | .route _, .helperLocal => false
    | _, _ => true

/-- A single setup attempt. Capacity is measured in report rows. -/
structure Setup where
  /-- Validated policy. -/
  mode : Mode
  /-- Endpoint declarations before shared checks and normalization. -/
  routes : List Route
  /-- Local records. -/
  evidence : Evidence
  /-- Caller row limit. -/
  capacity : Nat
  /-- Clock provider identity. -/
  provider : Nat
  /-- Synchronized wall clock readable. -/
  readable : Bool
  /-- Selected versioned clock contract. -/
  contract : Source
  /-- Evidence must name this provider and contract. -/
  check : ClockCheck
  /-- Storage placed at startup. -/
  placed : Bool
  /-- Supplied guarantee declarations. Absence is reported as unassessed. -/
  guarantees : List GuaranteeDecl := []
  /-- Covered assured helper scopes that each receive four guarantee rows. -/
  helperScopes : List Nat := []
  /-- Cited requirement identifiers adopted by the integrator. -/
  adopted : List String := []
  deriving DecidableEq

/-- Each claim carries independent scope and evidence, including refused requests. -/
inductive Request where
  /-- Finite timing claim. -/
  | timing (claim : Claim)
  /-- Requested safety scope. -/
  | assurance (level : SafetyLevel)
  /-- Recovery claim. -/
  | recovery (ticks : Nat)
  /-- Release-rate claim. -/
  | throughput (rate : Nat)
  deriving DecidableEq

/-- A claim result is about this endpoint build, separate from the transport transition. -/
structure ClaimRow where
  /-- Shared route identity. -/
  route : Nat
  /-- Named endpoint. -/
  endpoint : Nat
  /-- Original request and units. -/
  request : Request
  /-- Supplied fields including explicit absence. -/
  support : ClaimSupport
  /-- Admitted: the endpoint build passed and no applicable shared refusal names the route,
  the setup or the transport. -/
  admitted : Bool
  deriving DecidableEq

/-- Preserve each requested claim even on an endpoint whose first check failed. `refused`
reports whether any setup refusal applies to the claim's route. -/
def claimRows (refused : Nat → Bool) (b : RouteResult) : List ClaimRow :=
  let r := b.route
  let row := fun req proof =>
    ClaimRow.mk r.routeId r.key req proof (b.error.isNone && !refused r.routeId)
  (r.finite.map fun c => row (.timing c) r.timingSupport).toList ++
  (r.assurance.map fun c => row (.assurance c) r.assuranceSupport).toList ++
  (r.recovery.map fun c => row (.recovery c) r.recoverySupport).toList ++
  (r.throughput.map fun c => row (.throughput c) r.throughputSupport).toList

/-- Per-route assurance scope row, present even when no assurance is requested. -/
structure ScopeRow where
  /-- Shared route identity. -/
  route : Nat
  /-- Requested assurance scope. -/
  requested : Option SafetyLevel
  /-- Evidence-backed scope. -/
  assessed : Option SafetyLevel
  /-- Explicit marker: no assurance scope was assessed for this route. -/
  unassessed : Bool
  deriving DecidableEq

/-- One of the four guarantees on one scope. It retains the complete declaration, or none when
unassessed, with separate required, established and admitted fields. -/
structure GuaranteeRow where
  /-- Route or helper scope. -/
  scope : GuaranteeScope
  /-- Guarantee. -/
  guarantee : ResourceGuarantee
  /-- Complete supplied declaration, or none when unassessed. -/
  declared : Option GuaranteeDecl
  /-- Required. -/
  required : Bool
  /-- Established for its exact declared scope. -/
  established : Bool
  /-- Admitted only where both required and established. -/
  admitted : Bool
  deriving DecidableEq

/-- Package classification by its releasing authority. -/
inductive PackageClass where
  /-- Supported by the element supplier. -/
  | supported
  /-- Extension under a named composer. -/
  | extension (composer : String)
  /-- An unoffered combination. -/
  | gap
  /-- No authority supplied. -/
  | unauthorized
  deriving DecidableEq

/-- Classify a package disclosure without trusting a missing authority. -/
def PackageRow.classify (p : PackageRow) : PackageClass :=
  match p.authority with
  | some .supported => .supported
  | some (.extension c) => .extension c
  | some .gap => .gap
  | none => .unauthorized

/-- A missing prerequisite is named separately from checks successfully performed. -/
inductive Skipped where
  /-- No claimed graph for membership comparison. -/
  | graphMembership
  /-- No build inventory for member enumeration. -/
  | buildEnumeration
  deriving DecidableEq

/-- All reports are logical values. A finite sink must reserve enough rows before entry. -/
structure Report where
  /-- Package identities, supplier roles and residual evidence. -/
  packages : List PackageRow
  /-- Supplied issue inventory before route filtering. -/
  records : List Issue
  /-- Each reached deviation with current acknowledgement state and affected routes. -/
  deviations : List (Issue × Bool × List Nat)
  /-- Each route and setting. -/
  builds : List RouteResult
  /-- Per-claim contexts and recorded evidence states. -/
  claims : List ClaimRow
  /-- Checks lacking a required input. -/
  skipped : List Skipped
  /-- Policy inventory diagnostic, independent of core refusal. -/
  duplicateIssues : Bool
  /-- All active findings. -/
  findings : List Finding
  /-- Supplied records with revision status, separate validity and reach. -/
  acknowledgements : List AckRow
  /-- Failure records and affected routes. -/
  failures : List (Issue × List Nat)
  /-- Named missing conditions. -/
  refusals : List (Subject × Cause)
  /-- Clock provider under test. -/
  provider : Nat
  /-- Assurance scope per route, with explicit unassessed markers. -/
  scopes : List ScopeRow
  /-- Four-guarantee rows per route and covered helper scope. -/
  guarantees : List GuaranteeRow
  /-- Package classification by authority. -/
  classes : List (PackageRow × PackageClass)
  /-- Coexistence duty: in an ASIL process, whether a QM transport shares it. -/
  coexistence : Option Bool
  /-- Adoption status of each cited requirement. -/
  items : List (String × Bool)
  /-- Per-route declared ending path or exact 3-way absence state
  ( `req~ssr-strict-report-routes-ending-paths~2`). -/
  endingPaths : List (Nat × Field EndingPath)
  deriving DecidableEq

/-- Rows of caller storage, counting each route, finding, refusal and reference separately. -/
def rows (r : Report) : Nat :=
  1 + r.packages.length + r.records.length + r.scopes.length + r.guarantees.length +
    r.classes.length + r.coexistence.toList.length + r.items.length + r.endingPaths.length +
    (r.deviations.map fun d => 1 + d.2.2.length).sum +
    r.builds.length + r.claims.length + r.skipped.length +
    r.findings.length + r.refusals.length +
    (r.acknowledgements.map fun a => 1 + a.routes.length).sum +
    (r.failures.map fun f => 1 + f.2.length).sum

/-- Refusals retain their stage and subject. A capacity shortage leaves no builds or report. -/
structure Attempt where
  /-- Per-route outcomes. -/
  builds : List RouteResult
  /-- Transition blockers including failed builds. -/
  errors : List (Subject × Cause)
  /-- Compliance report outside Off. -/
  report : Option Report
  /-- Caller-owned sink contents after the attempt. -/
  stored : Option Report
  deriving DecidableEq

/-- A successful write means the caller has the report, including on setup refusal. -/
def Attempt.written (a : Attempt) : Bool := a.stored.isSome

/-- Route resolution names both the shared setting and the route when declarations clash. -/
def coreErrors (s : Setup) : List (Subject × Cause) :=
  (conflicts s.routes).map (fun x => (.route x.1, .conflict x.2)) ++
  (if normalized s.routes then [] else [(.setup, .duplicateKey)]) ++
  (if !s.readable then [(.transport, .clocks)]
   else if s.check ≠ ⟨s.provider, s.contract, true⟩ then [(.transport, .providerFailed)]
   else []) ++
  (if s.placed then [] else [(.transport, .storage)])

/-- Evaluate endpoints independently even if another endpoint already failed. -/
def buildsFor (s : Setup) : List RouteResult :=
  s.routes.map fun r => buildRoute s.mode r s.evidence

/-- Enforced findings become policy refusals of their subject. -/
def policyErrors (m : Mode) (fs : List Finding) : List (Subject × Cause) :=
  fs.filterMap fun f => (dispatch m f).map fun sub => (sub, Cause.policy f)

/-- Core conflicts, endpoint failures, route detection-budget refusals and transition refusals
all survive. -/
def setupErrors (s : Setup) : List (Subject × Cause) :=
  let routeErrors := (buildsFor s).filterMap fun b =>
    b.error.map fun c => (Subject.route b.route.routeId, c)
  coreErrors s ++ routeErrors ++ policyErrors s.mode (budgetFindings s.mode s.routes) ++
    policyErrors s.mode (transition s.mode s.evidence)

/-- Every active finding: endpoint checks, route detection-budget checks and transition. -/
def allFindings (s : Setup) : List Finding :=
  (buildsFor s).flatMap RouteResult.findings ++ budgetFindings s.mode s.routes ++
    transition s.mode s.evidence

/-- A setup refusal applies to a route when it names that route, the setup or the transport. -/
def refusedRoute (errors : List (Subject × Cause)) (id : Nat) : Bool :=
  errors.any fun e => e.1 == .route id || e.1 == .setup || e.1 == .transport

/-- Scope row for one route. -/
def scopeRow (r : Route) : ScopeRow := ⟨r.routeId, r.assurance, r.assessed, r.assessed.isNone⟩

/-- Every reported guarantee scope: each distinct route and each covered helper scope. -/
def guaranteeScopes (s : Setup) : List GuaranteeScope :=
  (s.routes.map Route.routeId).eraseDups.map .route ++ s.helperScopes.map .helper

/-- A setup refusal applies to a guarantee scope when it names the scope's route, the setup or
the transport. -/
def refusedScope (errors : List (Subject × Cause)) : GuaranteeScope → Bool
  | .route id => refusedRoute errors id
  | .helper _ => errors.any fun e => e.1 == .setup || e.1 == .transport

/-- Guarantee row from the supplied declaration, unassessed when absent. A required and
established guarantee on a refused scope is not admitted, the reachable `(true, true, false)`
status of `def~sdk-guarantee-scope-status~2`. -/
def guaranteeRow (s : Setup) (scope : GuaranteeScope) (g : ResourceGuarantee) : GuaranteeRow :=
  let d := s.guarantees.find? fun x => x.scope == scope && x.guarantee == g
  let required := d.any (·.required)
  let established := d.any GuaranteeDecl.established
  ⟨scope, g, d, required, established,
    required && established && !refusedScope (setupErrors s) scope⟩

/-- One adoption status row per distinct cited rule. -/
def itemRows (s : Setup) (fs : List Finding) : List (String × Bool) :=
  (fs.map Finding.rule).eraseDups.map fun rule => (rule, s.adopted.contains rule)

/-- Report obligation over setup facts, stated independently of `reportFor`. It is
quantified over the inputs: every expected finding, refusal, build, record, acknowledgement,
failure, deviation and requested claim must be present, so erasing nonempty content cannot
satisfy it. -/
def ReportObligation (s : Setup) (r : Report) : Prop :=
  (∀ rt ∈ s.routes, ∃ row ∈ r.scopes, row.route = rt.routeId ∧
    row.requested = rt.assurance ∧ (row.unassessed ↔ rt.assessed = none)) ∧
  (∀ sc ∈ guaranteeScopes s, ∀ g : ResourceGuarantee, ∃ row ∈ r.guarantees,
    row.scope = sc ∧ row.guarantee = g ∧
      row.admitted = (row.required && row.established && !refusedScope (setupErrors s) sc)) ∧
  (∀ p ∈ s.evidence.packages, (p, p.classify) ∈ r.classes) ∧
  r.coexistence = (if s.evidence.asil then some s.evidence.sharedQM else none) ∧
  (∀ f ∈ r.findings, (f.rule, s.adopted.contains f.rule) ∈ r.items) ∧
  r.findings = allFindings s ∧ r.refusals = setupErrors s ∧ r.builds = buildsFor s ∧
  r.records = s.evidence.issues ∧ r.acknowledgements = ackRows s.routes s.evidence ∧
  r.failures = failureRows s.routes s.evidence ∧
  r.deviations = deviationRows s.routes s.evidence ∧
  (∀ b ∈ buildsFor s, ∀ c ∈ claimRows (refusedRoute (setupErrors s)) b, c ∈ r.claims) ∧
  r.endingPaths = s.routes.map fun rt => (rt.routeId, rt.endingPath)

/-- Complete logical content for an active mode. -/
def reportFor (s : Setup) : Report :=
  let builds := buildsFor s
  let skipped := (if s.evidence.graph.isNone then [Skipped.graphMembership] else []) ++
    (if s.evidence.members.isNone then [Skipped.buildEnumeration] else [])
  { packages := s.evidence.packages, records := s.evidence.issues,
    deviations := deviationRows s.routes s.evidence,
    builds, claims := builds.flatMap (claimRows (refusedRoute (setupErrors s))), skipped,
    duplicateIssues := !uniqueIssues s.evidence,
    findings := allFindings s,
    acknowledgements := ackRows s.routes s.evidence, failures := failureRows s.routes s.evidence,
    refusals := setupErrors s, provider := s.provider
    scopes := s.routes.map scopeRow
    guarantees := (guaranteeScopes s).flatMap fun sc =>
      ResourceGuarantee.all.map (guaranteeRow s sc)
    classes := s.evidence.packages.map fun p => (p, p.classify)
    coexistence := if s.evidence.asil then some s.evidence.sharedQM else none
    items := itemRows s (allFindings s)
    endingPaths := s.routes.map fun rt => (rt.routeId, rt.endingPath) }

/-- Worst-case transition findings, from setup data alone. -/
def transitionBound (e : Evidence) : Nat :=
  10 + 8 * ((e.members.getD []).length + e.uses.length)

/-- Worst-case active findings, from setup data alone, before any check runs. -/
def findingBound (s : Setup) : Nat :=
  (s.routes.map fun r =>
      s.evidence.issues.length + 8 * r.uses.length + 2 * r.sources.length + 2).sum +
    s.routes.length + transitionBound s.evidence

/-- Capacity preflight: the complete-report capacity `C` required for this setup
configuration, computed from setup data alone before any route-build or transition policy check
runs. It covers every section, finding, named refusal, prerequisite skip and refusal path. -/
def requiredCapacity (s : Setup) : Nat :=
  let routes := s.routes.length
  let issues := s.evidence.issues.length
  4 + 2 * s.evidence.packages.length + issues + 4 * (routes + s.helperScopes.length) +
    2 * findingBound s + (2 * issues + s.evidence.acks.length) * (1 + routes) + 7 * routes +
    (3 * routes * routes + 3 + 2 * routes + transitionBound s.evidence)

/-- Off runs only core checks and emits no report. In active modes the capacity preflight runs
first: a shortage fails setup immediately with a distinct storage failure, running zero checks
and leaving no builds and no report. Otherwise the run writes the one complete report
into caller storage, even when setup ends in a refusal. -/
def prepare (s : Setup) : Attempt :=
  if s.mode = .off then ⟨buildsFor s, setupErrors s, none, none⟩
  else if s.capacity < requiredCapacity s then ⟨[], [(.setup, .storage)], none, none⟩
  else ⟨buildsFor s, setupErrors s, some (reportFor s), some (reportFor s)⟩

/-- A consumed attempt leaves only its successor token or the immutable runtime routes. -/
inductive Phase where
  /-- Available handle generation. -/
  | init (next : Nat)
  /-- Admitted routes. -/
  | running (routes : List Route)
  /-- Supervisor has stopped traffic. -/
  | safeStop (routes : List Route)
  deriving DecidableEq

/-- Supervisor stop observes an instance without reopening it. -/
inductive Action where
  /-- Consume initialization value. -/
  | enter (token : Nat) (setup : Setup)
  /-- Runtime operation. -/
  | traffic
  /-- Supervisor observation. -/
  | stop

/-- Backstop errors preserve state. Every fresh attempt recomputes its decisions. -/
def advance (phase : Phase) (action : Action) : Phase × Option Cause :=
  match phase, action with
  | .init next, .enter token s =>
    if token ≠ next then (phase, some .consumed)
    else match (prepare s).errors with
      | [] => (.running s.routes, none)
      | (_, cause) :: _ => (.init (next + 1), some cause)
  | .init _, _ => (phase, some .runtime)
  | .running _, .enter .. => (phase, some .runtime)
  | .running rs, .stop => (.safeStop rs, none)
  | .running _, .traffic => (phase, none)
  | .safeStop _, _ => (phase, some .stopped)

/-- Ordered group entry retains earlier successes when a subsequent transport fails. -/
def enterGroup : List (Phase × Action) → List Phase
  | [] => []
  | (p, a) :: rest =>
    let (next, error) := advance p a
    next :: (if error.isSome then rest.map Prod.fst else enterGroup rest)

/-- Instance end creates fresh setup values for the entire supervised group together. -/
def restartGroup (group : List Phase) (freshToken : Nat) : List Phase :=
  group.map fun _ => .init freshToken

/-- Fixed settings projection over both runtime and the supervisor's stop observation. -/
def frozen : Phase → Option (List Route)
  | .running rs | .safeStop rs => some rs
  | .init _ => none

/-- Basics startup projection. Runtime entry seals the placement interface. -/
def startupSealed (p : Phase) : Bool := (frozen p).isSome

end UPProtocol.Safety
