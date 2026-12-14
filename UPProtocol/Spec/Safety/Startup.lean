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
  `req~ssr-strict-reports-caller-storage~2`, `req~ssr-strict-report-capacity-preflight~2`,
  `req~ssr-strict-report-capacity-shortage-refused~1`
* safety/elements/up-rust/strict-mode/report-guarantees.adoc
  `req~ssr-strict-report-resource-guarantees~1`, `req~ssr-strict-report-rg-covered-ops~1`,
  `req~ssr-strict-report-rg-transitive-closure~2`, `req~ssr-strict-report-rg-contexts~1`,
  `req~ssr-strict-report-rg-phases~1`, `req~ssr-strict-report-rg-domain~2`,
  `req~ssr-strict-report-rg-failure-causes~1`, `req~ssr-strict-report-rg-scope-kind~1`,
  `req~ssr-strict-report-rg-admitted~1`, `req~ssr-strict-report-rg-required~1`,
  `req~ssr-strict-report-rg-established~1`,
  `req~ssr-strict-report-guarantee-admitted-gate-established~1`
* safety/elements/up-rust/strict-mode/report-duties-and-warnings.adoc
  `req~ssr-strict-report-skipped-checks~1`
* basics/resources/resource-guarantees.adoc `def~sdk-guarantee-scope-status~3`,
  `req~sdk-guarantee-setup-refusal-status~4`
* safety/requirements/up-rust/basics/resources/heap-invariants-and-guarantees.adoc
  `req~ssr-guarantee-ambiguous-refused~1`, `req~ssr-guarantee-ambiguous-scope-refused~1`,
  `req~ssr-guarantee-missing-scope-no-claim~1`, `req~ssr-guarantee-ambiguous-scope-no-claim~1`
* safety/requirements/up-rust/basics/resources/resource-guarantees-admission.adoc
  `req~ssr-guarantee-unestablished-refused~1`
* safety/requirements/up-rust/basics/resources/resource-guarantees-established.adoc
  `req~ssr-guarantee-when-established~1`, `req~ssr-guarantee-when-established-build~1`,
  `req~ssr-guarantee-when-established-context~1`, `req~ssr-guarantee-unevidenced-not-established~1`
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc
  `req~ssr-strict-report-refused-request-admission~1`
* safety/elements/up-rust/strict-mode/report-routes-and-deployment.adoc
  `req~ssr-strict-report-routes-ending-paths~2`
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc `req~ssr-mode-entry~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-one-way~2`, `req~ssr-mode-fresh-checks-again~1`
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

/-- Declared breadth of a guarantee's evidence. -/
inductive ScopeKind where
  /-- Local to one helper. -/
  | helperLocal
  /-- Covers one route. -/
  | routeScoped
  /-- Covers the whole process. -/
  | processWide
  deriving DecidableEq

/-- Promised failure causes of a guarantee scope, or the explicit `not applicable` marker for
a guarantee that promises no survival or recovery; distinct from a blank or omitted field
(`req~ssr-guarantee-ambiguous-refused~1`). -/
inductive Causes where
  /-- Named failure causes. -/
  | named (ids : List Nat)
  /-- No survival or recovery is promised. -/
  | notApplicable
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
  /-- Protected survival or recovery domain, or the explicit `not applicable` marker. -/
  domain : Option Domain := none
  /-- Failure causes, or the explicit `not applicable` marker. -/
  causes : Option Causes := none
  /-- Required by the integrator. -/
  required : Bool := false
  /-- Verbatim evidence state. -/
  state : EvidenceState
  /-- Configuration the guarantee rests on. -/
  configuration : Option Source := none
  /-- Evidence the guarantee rests on. -/
  evidence : Option Source := none
  deriving DecidableEq

/-- A supplied, nonblank list field. -/
def present (x : Option (List Nat)) : Bool := x.any fun l => !l.isEmpty

/-- Every one of the seven scope fields is present and nonblank; domain and failure causes may
carry `not applicable` but are never blank or omitted (`req~ssr-guarantee-ambiguous-refused~1`,
`req~ssr-guarantee-missing-scope-no-claim~1`). The seventh field, the scope kind, is always
present by construction. -/
def GuaranteeDecl.complete (d : GuaranteeDecl) : Bool :=
  present d.covered && present d.closure && present d.contexts && present d.phases &&
    d.domain.isSome &&
    d.causes.any fun | .named ids => !ids.isEmpty | .notApplicable => true

/-- Established for its exact declared scope as far as the declaration itself shows: positive
state, all scope fields, a configuration and evidence, and never narrower helper evidence reported
as a route-wide guarantee. Binding to the installed build is checked by `establishedIn`. -/
def GuaranteeDecl.established (d : GuaranteeDecl) : Bool :=
  d.state == .established && d.complete && d.configuration.isSome && d.evidence.isSome &&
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
  /-- Actual runnable execution contexts for each covered assured helper scope
  (`req~ssr-guarantee-when-established-context~1`). -/
  helperContexts : List (Nat × List Nat) := []
  /-- Guarantees the integrator requires per scope, by name or through a declared dependency,
  independently of any declaration being supplied. -/
  requires : List (GuaranteeScope × ResourceGuarantee) := []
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

/-- Reported state of one guarantee scope field across matching submissions: unanimously absent
(`missing`), unanimously agreed verbatim (`verbatim`), or disagreeing (`ambiguous`, including
mixed presence and absence) (`req~ssr-strict-report-rg-covered-ops~1`,
`req~ssr-strict-report-rg-transitive-closure~2`, `req~ssr-strict-report-rg-contexts~1`,
`req~ssr-strict-report-rg-phases~1`, `req~ssr-strict-report-rg-domain~2`,
`req~ssr-strict-report-rg-failure-causes~1`, `req~ssr-strict-report-rg-scope-kind~1`). -/
inductive ScopeField (α : Type) where
  /-- No matching submission supplied a nonblank value for this field. -/
  | missing
  /-- Every matching submission supplied this exact nonblank value. -/
  | verbatim (value : α)
  /-- Matching submissions disagreed on this field. -/
  | ambiguous
  deriving DecidableEq

/-- Independent fieldwise report projection of all seven scope fields for one scope and
guarantee (`req~ssr-strict-report-rg-transitive-closure~2`). -/
structure GuaranteeFields where
  /-- Exact declared covered operations, verbatim, missing or ambiguous. -/
  covered : ScopeField (List Nat) := .missing
  /-- Declared transitive closure, verbatim even when other fields are missing or ambiguous. -/
  closure : ScopeField (List Nat) := .missing
  /-- Declared execution contexts. -/
  contexts : ScopeField (List Nat) := .missing
  /-- Declared execution phases. -/
  phases : ScopeField (List Nat) := .missing
  /-- Protected survival or recovery domain, preserving explicit `notApplicable`. -/
  domain : ScopeField Domain := .missing
  /-- Failure causes, preserving explicit `notApplicable`. -/
  causes : ScopeField Causes := .missing
  /-- Scope kind (`helperLocal`, `routeScoped` or `processWide`). -/
  kind : ScopeField ScopeKind := .missing
  deriving DecidableEq

/-- Project one scope field across matching submissions independently of declaration order:
zero or unanimously absent entries yield `missing`; unanimously agreed values yield `verbatim`;
any disagreement (including mixed presence and absence) yields `ambiguous`. -/
def projectField {α : Type} [BEq α] (vals : List (Option α)) : ScopeField α :=
  match vals with
  | [] => .missing
  | x :: rest =>
    if rest.all (· == x) then
      match x with
      | none => .missing
      | some v => .verbatim v
    else .ambiguous

/-- Project all seven scope fields independently from the matching submissions for `(sc, g)`. -/
def projectScopeFields (ds : List GuaranteeDecl) (sc : GuaranteeScope)
    (g : ResourceGuarantee) : GuaranteeFields :=
  let ms := ds.filter fun x => x.scope == sc && x.guarantee == g
  { covered := projectField (ms.map fun d => d.covered.filter fun l => !l.isEmpty),
    closure := projectField (ms.map fun d => d.closure.filter fun l => !l.isEmpty),
    contexts := projectField (ms.map fun d => d.contexts.filter fun l => !l.isEmpty),
    phases := projectField (ms.map fun d => d.phases.filter fun l => !l.isEmpty),
    domain := projectField (ms.map GuaranteeDecl.domain),
    causes := projectField (ms.map fun d => d.causes.filter fun
      | .named ids => !ids.isEmpty
      | .notApplicable => true),
    kind := projectField (ms.map fun d => some d.kind) }

/-- One of the four guarantees on one scope. Retains the unique declaration for admission (or
none when omitted/ambiguous), independent fieldwise projections of all seven scope fields, and
separate required, established and admitted flags. -/
structure GuaranteeRow where
  /-- Route or helper scope. -/
  scope : GuaranteeScope
  /-- Guarantee. -/
  guarantee : ResourceGuarantee
  /-- Complete unique supplied declaration for admission, or none when omitted or ambiguous. -/
  declared : Option GuaranteeDecl
  /-- Independent fieldwise projection of all seven scope fields. -/
  fields : GuaranteeFields := {}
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

/-- Whether `sc` is an actually configured route or covered assured helper scope in `s`. -/
def configuredScope (s : Setup) : GuaranteeScope → Bool
  | .route id => s.routes.any (·.routeId == id)
  | .helper id => s.helperScopes.contains id

/-- Every reported guarantee scope: the deduplicated union of configured routes, covered assured
helper scopes, explicitly required scopes and required declarations. Configured membership stays
distinct (`configuredScope`), so unconfigured required scopes are still enumerated and refused
before establishment (`req~ssr-guarantee-unestablished-refused~1`,
`req~sdk-guarantee-setup-refusal-status~4`). -/
def guaranteeScopes (s : Setup) : List GuaranteeScope :=
  ((s.routes.map (fun r => GuaranteeScope.route r.routeId)) ++
    (s.helperScopes.map GuaranteeScope.helper) ++
    (s.requires.map Prod.fst) ++
    ((s.guarantees.filter GuaranteeDecl.required).map GuaranteeDecl.scope)).eraseDups

/-- The source is part of the installed build for the scope: used by every endpoint of the route
(each wire and direction it uses), or declared for a configured helper scope
(`req~ssr-guarantee-when-established-build~1`). Unconfigured route and helper scopes have nothing
installed. -/
def installedIn (s : Setup) : GuaranteeScope → Source → Bool
  | .route id, src =>
    let eps := s.routes.filter (·.routeId == id)
    !eps.isEmpty && eps.all fun r => decide (src ∈ routeParts r)
  | .helper id, src => s.helperScopes.contains id && decide (src ∈ s.evidence.declared)

/-- Installed component parts of a guarantee scope. -/
def scopeParts (s : Setup) : GuaranteeScope → List Source
  | .route id => ((s.routes.filter (·.routeId == id)).flatMap routeParts).eraseDups
  | .helper _ => s.evidence.declared

/-- Actual runnable execution contexts of a guarantee scope
(`req~ssr-guarantee-when-established-context~1`). -/
def scopeContexts (s : Setup) : GuaranteeScope → List Nat
  | .route id => ((s.routes.filter (·.routeId == id)).flatMap Route.contexts).eraseDups
  | .helper id => ((s.helperContexts.filter (·.1 == id)).flatMap Prod.snd).eraseDups

/-- The configuration is a uniquely resolved composition-package revision with a validated
releaser, sharing `resolvePackage` with `packageTriggers`
(`req~ssr-guarantee-when-established~1`). -/
def releaserBound (e : Evidence) : Source → Bool
  | .package id rev =>
    match resolvePackage e id rev with
    | .unique p => p.authority.any Authority.valid
    | _ => false
  | .part .. => false

/-- Established against this setup: the scope is configured, the declaration is established for
its exact scope, its configuration and evidence are installed for that scope, every runnable
context of the scope is in the declaration, and the uniquely resolved package revision's
compatibility statement covers the scope's components, every runnable context and every context
claimed established (`req~ssr-guarantee-when-established-context~1`,
`req~ssr-package-compatibility-contexts~1`, `req~ssr-guarantee-unevidenced-not-established~1`). -/
def establishedIn (s : Setup) (d : GuaranteeDecl) : Bool :=
  configuredScope s d.scope && d.established &&
    d.evidence.any (installedIn s d.scope) &&
    d.configuration.any fun cfg =>
      releaserBound s.evidence cfg && installedIn s d.scope cfg &&
      d.contexts.any fun declCtxs =>
        let runnable := scopeContexts s d.scope
        runnable.all (fun ctx => decide (ctx ∈ declCtxs)) &&
        packageCompatCovered s.evidence cfg (scopeParts s d.scope) (runnable ++ declCtxs)

/-- How the supplied declarations resolve for one scope and guarantee. -/
inductive DeclResolution where
  /-- No declaration. -/
  | omitted
  /-- Every matching declaration is this one. -/
  | unique (d : GuaranteeDecl)
  /-- Distinct declarations disagree (`req~ssr-guarantee-ambiguous-scope-refused~1`). -/
  | ambiguous
  deriving DecidableEq

/-- Resolve the declarations for a scope and guarantee independently of their order: identical
repeats collapse, distinct ones are ambiguous. -/
def resolveDecl (ds : List GuaranteeDecl) (sc : GuaranteeScope) (g : ResourceGuarantee) :
    DeclResolution :=
  match ds.filter (fun x => x.scope == sc && x.guarantee == g) with
  | [] => .omitted
  | d :: rest => if rest.all (· == d) then .unique d else .ambiguous

/-- The unique declaration, if any. -/
def DeclResolution.decl : DeclResolution → Option GuaranteeDecl
  | .unique d => some d
  | _ => none

/-- Required: named in the setup requirements or declared required by any matching declaration
(`def~sdk-guarantee-scope-status~3`). -/
def requiredFor (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee) : Bool :=
  s.requires.contains (sc, g) ||
    s.guarantees.any fun x => x.scope == sc && x.guarantee == g && x.required

/-- Established: a unique declaration established against this setup. Missing, unconfigured or
ambiguous scopes establish nothing (`req~ssr-guarantee-missing-scope-no-claim~1`,
`req~ssr-guarantee-ambiguous-scope-no-claim~1`). -/
def establishedFor (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee) : Bool :=
  (resolveDecl s.guarantees sc g).decl.any (establishedIn s)

/-- The refusal reason of a required but unestablished guarantee, or none. Unconfigured required
scopes are rejected by name before establishment. -/
def gapFor (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee) : Option GuaranteeGap :=
  if !requiredFor s sc g then none else
  if !configuredScope s sc then some .unconfigured else
  match resolveDecl s.guarantees sc g with
  | .omitted => some .omitted
  | .ambiguous => some .ambiguous
  | .unique d =>
    if !d.complete then some .missingField
    else if !establishedIn s d then some .unestablished
    else none

/-- The subject a guarantee refusal names: the route, or the composition for a helper scope. -/
def GuaranteeScope.subject : GuaranteeScope → Subject
  | .route id => .route id
  | .helper _ => .setup

/-- Every required but unestablished guarantee scope is refused by name, in every mode, before
entry (`req~sdk-guarantee-setup-refusal-status~4`, `req~ssr-guarantee-ambiguous-refused~1`,
`req~ssr-guarantee-ambiguous-scope-refused~1`). -/
def guaranteeErrors (s : Setup) : List (Subject × Cause) :=
  (guaranteeScopes s).flatMap fun sc => ResourceGuarantee.all.filterMap fun g =>
    (gapFor s sc g).map fun gap => (sc.subject, .guarantee sc g gap)

/-- Core conflicts, endpoint failures, same-endpoint deadline-choice conflicts, detector and
guarantee refusals, route detection-budget refusals and transition refusals all survive. -/
def setupErrors (s : Setup) : List (Subject × Cause) :=
  let routeErrors := (buildsFor s).filterMap fun b =>
    b.error.map fun c => (Subject.route b.route.routeId, c)
  coreErrors s ++ routeErrors ++ policyErrors s.mode (budgetFindings s.mode s.routes) ++
    policyErrors s.mode (transition s.mode s.evidence) ++ deadlineChoiceRefusals s.routes ++
    detectorRefusals s.routes ++ guaranteeErrors s

/-- Every active finding: endpoint checks, route detection-budget checks and transition. -/
def allFindings (s : Setup) : List Finding :=
  (buildsFor s).flatMap RouteResult.findings ++ budgetFindings s.mode s.routes ++
    transition s.mode s.evidence

/-- A setup refusal applies to a route when it names that route, the setup or the transport. -/
def refusedRoute (errors : List (Subject × Cause)) (id : Nat) : Bool :=
  errors.any fun e => e.1 == .route id || e.1 == .setup || e.1 == .transport

/-- Scope row for one route. -/
def scopeRow (r : Route) : ScopeRow := ⟨r.routeId, r.assurance, r.assessed, r.assessed.isNone⟩

/-- A setup refusal applies to a guarantee scope when it names the scope's route, the setup or
the transport. -/
def refusedScope (errors : List (Subject × Cause)) : GuaranteeScope → Bool
  | .route id => refusedRoute errors id
  | .helper _ => errors.any fun e => e.1 == .setup || e.1 == .transport

/-- Guarantee row from the supplied declarations, unassessed when absent or ambiguous. A required
and established guarantee on a refused scope is not admitted, the reachable `(true, true, false)`
status of `def~sdk-guarantee-scope-status~3`; a required unestablished one is `(true, false,
false)` and its scope is refused by `guaranteeErrors`. -/
def guaranteeRow (s : Setup) (scope : GuaranteeScope) (g : ResourceGuarantee) : GuaranteeRow :=
  let required := requiredFor s scope g
  let established := establishedFor s scope g
  ⟨scope, g, (resolveDecl s.guarantees scope g).decl,
    projectScopeFields s.guarantees scope g, required, established,
    required && established && !refusedScope (setupErrors s) scope⟩

/-- One adoption status row per distinct cited rule. -/
def itemRows (s : Setup) (fs : List Finding) : List (String × Bool) :=
  (fs.map Finding.rule).eraseDups.map fun rule => (rule, s.adopted.contains rule)

/-- Checks skipped for a missing prerequisite, stated from the setup inputs alone
(`req~ssr-strict-report-skipped-checks~1`). -/
def expectedSkipped (e : Evidence) : List Skipped :=
  (if e.graph.isNone then [Skipped.graphMembership] else []) ++
    (if e.members.isNone then [Skipped.buildEnumeration] else [])

/-- Report obligation over setup facts, stated independently of `reportFor`. Every section is
pinned to the setup inputs: package provenance, skipped checks, the provider under test, the
issue-inventory diagnostic, one scope row per route with its actual requested and assessed scopes,
exactly one guarantee row per reported scope and guarantee whose declaration, required,
established and admitted fields follow the declaration-level status definitions
(`req~ssr-strict-report-rg-required~1`, `req~ssr-strict-report-rg-established~1`,
`req~ssr-strict-report-rg-admitted~1`), and every expected finding, refusal, build, record,
acknowledgement, failure, deviation, claim, class, item and ending path. Erasing or altering any
field therefore fails it (`report_obligation_unique`). -/
def ReportObligation (s : Setup) (r : Report) : Prop :=
  r.packages = s.evidence.packages ∧ r.skipped = expectedSkipped s.evidence ∧
  r.provider = s.provider ∧ r.duplicateIssues = !uniqueIssues s.evidence ∧
  r.scopes =
    s.routes.map (fun rt => ⟨rt.routeId, rt.assurance, rt.assessed, rt.assessed.isNone⟩) ∧
  r.guarantees.map (fun row => (row.scope, row.guarantee)) =
    (guaranteeScopes s).flatMap (fun sc => ResourceGuarantee.all.map fun g => (sc, g)) ∧
  (∀ row ∈ r.guarantees,
    row.declared = (resolveDecl s.guarantees row.scope row.guarantee).decl ∧
    row.fields = projectScopeFields s.guarantees row.scope row.guarantee ∧
    row.required = requiredFor s row.scope row.guarantee ∧
    row.established = establishedFor s row.scope row.guarantee ∧
    row.admitted = (row.required && row.established &&
      !refusedScope (setupErrors s) row.scope)) ∧
  r.classes = s.evidence.packages.map (fun p => (p, p.classify)) ∧
  r.coexistence = (if s.evidence.asil then some s.evidence.sharedQM else none) ∧
  r.items = ((allFindings s).map Finding.rule).eraseDups.map
    (fun rule => (rule, s.adopted.contains rule)) ∧
  r.findings = allFindings s ∧ r.refusals = setupErrors s ∧ r.builds = buildsFor s ∧
  r.records = s.evidence.issues ∧ r.acknowledgements = ackRows s.routes s.evidence ∧
  r.failures = failureRows s.routes s.evidence ∧
  r.deviations = deviationRows s.routes s.evidence ∧
  r.claims = (buildsFor s).flatMap (claimRows (refusedRoute (setupErrors s))) ∧
  r.endingPaths = s.routes.map fun rt => (rt.routeId, rt.endingPath)

/-- Complete logical content for an active mode. -/
def reportFor (s : Setup) : Report :=
  let builds := buildsFor s
  let skipped := expectedSkipped s.evidence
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
      s.evidence.issues.length + 8 * r.uses.length + 2 * r.sources.length + 3).sum +
    s.routes.length + transitionBound s.evidence

/-- Capacity preflight: the complete-report capacity `C` required for this setup
configuration, computed from setup data alone before any route-build or transition policy check
runs. It covers every section, finding, named refusal, prerequisite skip and refusal path,
enumerating the deduplicated `guaranteeScopes` union in both row and refusal terms. -/
def requiredCapacity (s : Setup) : Nat :=
  let routes := s.routes.length
  let issues := s.evidence.issues.length
  let gScopes := (guaranteeScopes s).length
  4 + 2 * s.evidence.packages.length + issues + 4 * gScopes +
    2 * findingBound s + (2 * issues + s.evidence.acks.length) * (1 + routes) + 7 * routes +
    (3 * routes * routes + 3 + 4 * routes + transitionBound s.evidence + 4 * gScopes)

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
