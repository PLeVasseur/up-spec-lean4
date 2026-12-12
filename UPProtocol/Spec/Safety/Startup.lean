import UPProtocol.Spec.Safety.StrictMode

/-!
# Image evidence and one-way entry

## Main definitions
`releaseGate`, `prepare` and `advance` separate image, route and transition decisions.

## Main theorems
See `Thm.Safety.Startup` for consumed handles, refusal reports and one-way traces.

## up-spec References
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

/-- A single setup attempt. Capacity is measured in report rows. -/
structure Setup where
  /-- Validated policy. -/
  mode : Mode
  /-- Normalized endpoint declarations. -/
  routes : List Route
  /-- Local records. -/
  evidence : Evidence
  /-- Caller row limit. -/
  capacity : Nat
  /-- Clock provider identity. -/
  provider : Nat
  /-- Synchronized wall clock readable. -/
  readable : Bool
  /-- Provider passed its contract check. -/
  checked : Bool
  /-- Storage placed at startup. -/
  placed : Bool
  deriving DecidableEq

/-- All reports are logical values. A finite sink must reserve enough rows before entry. -/
structure Report where
  /-- Each route and setting. -/
  builds : List RouteResult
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
  r.builds.length + r.findings.length + r.refusals.length +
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
  /-- Complete report fits the sink. -/
  written : Bool
  deriving DecidableEq

/-- Commit a complete logical report or signal an undersized output sink. -/
def emitReport (builds : List RouteResult) (errors : List (Subject × Cause))
    (report : Report) (capacity : Nat) : Attempt :=
  if rows report ≤ capacity then ⟨builds, errors, some report, true⟩ else
    let short := errors ++ [(.setup, Cause.storage)]
    ⟨builds, short, some { report with refusals := short }, false⟩

/-- Build each endpoint, then evaluate transport-scoped rules against the declared set. -/
def prepare (s : Setup) : Attempt :=
  let builds := s.routes.map fun r => buildRoute s.mode r s.evidence
  let routeErrors : List (Subject × Cause) :=
    builds.filterMap fun b => b.error.map fun c => (.route b.route.key, c)
  let checks := transition s.mode s.evidence
  let policy := checks.filterMap fun f => (dispatch s.mode f).map fun sub => (sub, Cause.policy f)
  let errors := routeErrors ++ policy ++
    (if normalized s.routes s.evidence then [] else [(.setup, .duplicateKey)]) ++
    (if !s.readable then [(.transport, .clocks)]
     else if !s.checked then [(.transport, .providerFailed)] else []) ++
    (if s.placed then [] else [(.transport, .storage)])
  if s.mode = .off then ⟨builds, errors, none, false⟩ else
  let report : Report :=
    { builds, findings := builds.flatMap RouteResult.findings ++ checks,
      acknowledgements := ackRows s.routes s.evidence,
      failures := failureRows s.routes s.evidence, refusals := errors, provider := s.provider }
  emitReport builds errors report s.capacity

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
