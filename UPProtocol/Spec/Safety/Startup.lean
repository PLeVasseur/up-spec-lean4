import UPProtocol.Spec.Safety.StrictMode

/-!
# Image evidence and one-way entry

## Main definitions
`releaseGate`, `prepare` and `advance` separate image, route and transition decisions.

## Main theorems
See `Thm.Safety.Startup` for consumed handles, refusal reports and one-way traces.

## up-spec References
* safety/elements/up-rust/strict-mode/report-claims-and-packages.adoc
  `req~ssr-strict-report-claims-phases~1`, `req~ssr-strict-report-claims-domain~1`,
  `req~ssr-strict-report-claims-fault-sets~1`, `req~ssr-strict-report-claims-evidence-state~1`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc
  `req~ssr-strict-reports-caller-storage~1`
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
  /-- Build admitted this request. -/
  admitted : Bool
  deriving DecidableEq

/-- Preserve each requested claim even on an endpoint whose first check failed. -/
def claimRows (b : RouteResult) : List ClaimRow :=
  let r := b.route
  let row := fun req proof => ClaimRow.mk r.routeId r.key req proof b.error.isNone
  (r.finite.map fun c => row (.timing c) r.timingSupport).toList ++
  (r.assurance.map fun c => row (.assurance c) r.assuranceSupport).toList ++
  (r.recovery.map fun c => row (.recovery c) r.recoverySupport).toList ++
  (r.throughput.map fun c => row (.throughput c) r.throughputSupport).toList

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
  /-- Supplied records with freshness and reach. -/
  acknowledgements : List (Ack × Bool × List Nat)
  /-- Failure records and affected routes. -/
  failures : List (Issue × List Nat)
  /-- Named missing conditions. -/
  refusals : List (Subject × Cause)
  /-- Clock provider under test. -/
  provider : Nat
  deriving DecidableEq

/-- Rows of caller storage, counting each route, finding, refusal and reference separately. -/
def rows (r : Report) : Nat :=
  1 + r.packages.length + r.records.length +
    (r.deviations.map fun d => 1 + d.2.2.length).sum +
    r.builds.length + r.claims.length + r.skipped.length +
    r.findings.length + r.refusals.length +
    (r.acknowledgements.map fun a => 1 + a.2.2.length).sum +
    (r.failures.map fun f => 1 + f.2.length).sum

/-- Refusals retain their stage and subject. The logical report survives a short sink. -/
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

/-- Commit a complete logical report or signal an undersized output sink. -/
def emitReport (builds : List RouteResult) (errors : List (Subject × Cause))
    (report : Report) (capacity : Nat) : Attempt :=
  if rows report ≤ capacity then ⟨builds, errors, some report, some report⟩ else
    let short := errors ++ [(.setup, Cause.storage)]
    ⟨builds, short, some { report with refusals := short }, none⟩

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

/-- Core conflicts, endpoint failures and transition refusals all survive. -/
def setupErrors (s : Setup) : List (Subject × Cause) :=
  let routeErrors := (buildsFor s).filterMap fun b =>
    b.error.map fun c => (Subject.route b.route.routeId, c)
  let checks := transition s.mode s.evidence
  let policy := checks.filterMap fun f => (dispatch s.mode f).map fun sub => (sub, Cause.policy f)
  coreErrors s ++ routeErrors ++ policy

/-- Complete logical content for an active mode before the sink capacity check. -/
def reportFor (s : Setup) : Report :=
  let builds := buildsFor s
  let skipped := (if s.evidence.graph.isNone then [Skipped.graphMembership] else []) ++
    (if s.evidence.members.isNone then [Skipped.buildEnumeration] else [])
  { packages := s.evidence.packages, records := s.evidence.issues,
    deviations := deviationRows s.routes s.evidence,
    builds, claims := builds.flatMap claimRows, skipped,
    duplicateIssues := !uniqueIssues s.evidence,
    findings := builds.flatMap RouteResult.findings ++ transition s.mode s.evidence,
    acknowledgements := ackRows s.routes s.evidence, failures := failureRows s.routes s.evidence,
    refusals := setupErrors s, provider := s.provider }

/-- Off runs only core checks. In active modes write the unified report or fail cleanly. -/
def prepare (s : Setup) : Attempt :=
  if s.mode = .off then ⟨buildsFor s, setupErrors s, none, none⟩ else
    emitReport (buildsFor s) (setupErrors s) (reportFor s) s.capacity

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
