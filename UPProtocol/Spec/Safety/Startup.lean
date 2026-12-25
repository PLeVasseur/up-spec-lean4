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
  `req~ssr-strict-report-claims-fault-sets~2`, `req~ssr-strict-report-claims-evidence-state~2`,
  `req~ssr-strict-report-composition-package-authority~2`,
  `req~ssr-strict-report-composition-package-version~2`,
  `req~ssr-strict-report-composition-package~2`,
  `req~ssr-strict-report-status-words-adoption~1`,
  `req~ssr-strict-report-status-words~1`,
  `req~ssr-strict-report-unassessed-scope~1`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc
  `req~ssr-strict-reports-caller-storage~2`, `req~ssr-strict-report-capacity-preflight~2`,
  `req~ssr-strict-report-capacity-shortage-refused~1`,
  `req~ssr-strict-init-only-transition~2`, `req~ssr-strict-lock~1`,
  `req~ssr-strict-lock-deployment-data-refused~1`
* safety/elements/up-rust/strict-mode/states.adoc
  `req~ssr-strict-default-state-locked~1`
* safety/elements/up-rust/strict-mode/report-guarantees.adoc
  `req~ssr-strict-report-resource-guarantees~1`, `req~ssr-strict-report-rg-covered-ops~1`,
  `req~ssr-strict-report-rg-transitive-closure~2`, `req~ssr-strict-report-rg-contexts~1`,
  `req~ssr-strict-report-rg-phases~1`, `req~ssr-strict-report-rg-domain~2`,
  `req~ssr-strict-report-rg-failure-causes~1`, `req~ssr-strict-report-rg-scope-kind~1`,
  `req~ssr-strict-report-rg-admitted~1`, `req~ssr-strict-report-rg-required~1`,
  `req~ssr-strict-report-rg-established~1`,
  `req~ssr-strict-report-guarantee-admitted-gate-established~1`
* safety/elements/up-rust/strict-mode/report-duties-and-warnings.adoc
  `req~ssr-strict-report-skipped-checks~1`, `req~ssr-strict-report-observation-limits~1`,
  `req~ssr-strict-report-duties-overflow-checks~1`,
  `req~ssr-strict-report-duties-custom-platform~1`,
  `req~ssr-strict-report-duties-custom-platform-contract-test~1`,
  `req~ssr-strict-report-ran-check-findings~1`,
  `req~ssr-strict-report-warning-early-clock~2`
* basics/resources/resource-guarantees.adoc `def~sdk-guarantee-scope-status~3`,
  `req~sdk-guarantee-setup-refusal-status~4`
* safety/requirements/up-rust/basics/resources/heap-invariants-and-guarantees.adoc
  `req~ssr-guarantee-ambiguous-refused~1`, `req~ssr-guarantee-ambiguous-scope-refused~1`,
  `req~ssr-guarantee-missing-scope-no-claim~1`, `req~ssr-guarantee-ambiguous-scope-no-claim~1`,
  `req~ssr-guarantee-full-route-scope-retained~1`,
  `req~ssr-guarantee-helper-dependency-recorded~1`
* safety/requirements/up-rust/basics/resources/resource-guarantees-admission.adoc
  `req~ssr-guarantee-unestablished-refused~1`
* safety/requirements/up-rust/basics/resources/resource-guarantees-established.adoc
  `req~ssr-guarantee-when-established~1`, `req~ssr-guarantee-when-established-build~1`,
  `req~ssr-guarantee-when-established-context~1`, `req~ssr-guarantee-unevidenced-not-established~1`,
  `req~ssr-guarantee-evidence-transitive~1`
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc
  `req~ssr-strict-report-refused-request-admission~1`,
  `req~ssr-strict-report-named-refusals~1`
* safety/elements/up-rust/strict-mode/report-routes-and-deployment.adoc
  `req~ssr-strict-report-routes-ending-paths~2`
* safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc
  `req~ssr-recovery-claim-refused~1`, `req~ssr-recovery-claim-refusal-named-element~1`,
  `req~ssr-throughput-claim-refused-element~1`, `req~ssr-throughput-claim-refusal-named-element~1`
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc `req~ssr-mode-entry~1`,
  `req~ssr-mode-entry-route-refused~1`,
  `req~ssr-mode-entry-refusal-names-route~1`,
  `req~ssr-mode-entry-refusal-names-setting~1`,
  `req~ssr-mode-entry-clock-unreadable-refused~1`,
  `req~ssr-mode-entry-clock-unreadable-error~1`,
  `req~ssr-mode-entry-provider-failed-refused~1`,
  `req~ssr-mode-entry-provider-failed-error~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-one-way~2`, `req~ssr-mode-ends-with-process~1`,
  `req~ssr-mode-fresh-checks-again~1`, `req~ssr-mode-fresh-places-again~1`,
  `req~ssr-mode-fresh-no-reuse-runtime-value~1`, `req~ssr-mode-init-failure-consumes-value~1`,
  `req~ssr-mode-init-failure-names-cause~1`, `req~ssr-mode-init-failure-names-route~1`,
  `req~ssr-mode-init-failure-names-setter~1`
* safety/requirements/up-rust/up-l1/runtime/setup-refusal-dispositions.adoc
  `req~ssr-init-one-disposition~2`, `req~ssr-init-disposition-first~1`,
  `req~ssr-init-disposition-established-before-acquisition~1`,
  `req~ssr-init-disposition-happens~1`, `req~ssr-init-destroyed-at-most-once~2`,
  `req~ssr-init-destroyed-on-refusing-path~2`, `req~ssr-init-retain-startup-only~1`,
  `req~ssr-init-no-release-service~1`, `req~ssr-init-no-pending-cleanup-queue~2`
* safety/requirements/up-rust/up-l1/runtime/setup-refusal-and-restart.adoc
  `req~ssr-init-refusal-returned-after-dispositions~1`,
  `req~ssr-init-refusal-reachable-storage-kept~1`, `req~ssr-mode-restart~1`
* safety/elements/up-rust/assumptions-of-use/supervision-and-isolation.adoc
  `aou~seooc-supervisor-restart~1`, `aou~seooc-supervisor-restarts-or-safe-state~1`,
  `aou~seooc-no-runtime-recovery~1`, `aou~seooc-whole-domain-restart~1`
* safety/elements/up-rust/build/build-checks-and-classic-routes.adoc
  `req~ssr-asil-build-check-refuses-unwind~1`
* safety/elements/up-rust/assumptions-of-use/build-configuration.adoc
  `aou~seooc-asil-profile-overflow-checks~1`
* safety/elements/up-rust/strict-mode/enforce-admissions-and-conflicts.adoc
  `req~ssr-strict-rule-policy-conflict~2`,
  `req~ssr-strict-rule-policy-conflict-ambiguous-scope-guarantee~2`
* safety/elements/up-rust/strict-mode/enforce-capability-and-selections.adoc
  `req~ssr-strict-rule-custom-platform~1`, `req~ssr-strict-rule-setup-alive~3`
* safety/elements/up-rust/strict-mode/enforce-authority-and-report-state.adoc
  `req~ssr-strict-rules-report-state~1`, `req~ssr-strict-rules-report-no-refusal~1`
* safety/elements/up-rust/assumptions-of-use/application-reactions-and-platforms.adoc
  `aou~seooc-custom-evidence-named~1`
* safety/requirements/up-rust/basics/resources/resource-guarantees-composition.adoc
  `req~ssr-assured-helper-admission~1`,
  `req~ssr-assured-helper-refusal-named~1`,
  `req~ssr-assured-helper-refused~1`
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
  kind : Option ScopeKind := none
  /-- Exact message type for which the guarantee is claimed. -/
  message : Option Nat := none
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
`req~ssr-guarantee-missing-scope-no-claim~1`). Scope kind is checked independently. -/
def GuaranteeDecl.complete (d : GuaranteeDecl) : Bool :=
  d.kind.isSome && present d.covered && present d.closure && present d.contexts &&
    present d.phases &&
    d.domain.isSome &&
    d.causes.any fun | .named ids => !ids.isEmpty | .notApplicable => true

/-- Established for its exact declared scope as far as the declaration itself shows: positive
state, all scope fields, a configuration and evidence, and never narrower helper evidence reported
as a route-wide guarantee. Binding to the installed build is checked by `establishedIn`. -/
def GuaranteeDecl.established (d : GuaranteeDecl) : Bool :=
  d.state == .established && d.complete && d.configuration.isSome && d.evidence.isSome &&
    match d.scope, d.kind with
    | .route _, some .helperLocal | _, none => false
    | _, _ => true

/-- Independent build analysis of the operations reached by a configured scope. -/
structure Reachability where
  /-- An actual route or helper. -/
  scope : GuaranteeScope
  /-- Guarantee whose defined paths were traversed. -/
  guarantee : ResourceGuarantee
  /-- Actual message identity. -/
  message : Nat
  /-- Roots, including applicable setup work. -/
  roots : List Nat
  /-- Actual reachable operations including roots, dependencies and release. -/
  reached : List Nat
  deriving DecidableEq

/-- A package releaser's evidence for one actual operation, separate from compatibility. -/
structure OperationEvidence where
  /-- Exact build configuration. -/
  configuration : Source
  /-- Exact release authority. -/
  releaser : Authority
  /-- Installed evidence record. -/
  record : Source
  /-- Affected scope. -/
  scope : GuaranteeScope
  /-- Exact guarantee. -/
  guarantee : ResourceGuarantee
  /-- Exact message identity. -/
  message : Nat
  /-- Operation or dependency identity. -/
  operation : Nat
  deriving DecidableEq

/-- A repository status entry keyed by repository revision and complete cited SID. -/
structure ItemStatus where
  /-- Revision of the repository, independent of the deployment. -/
  repository : String
  /-- Complete cited item identifier. -/
  sid : String
  /-- Recorded revision of the item. -/
  revision : Nat
  /-- Recorded status word. Absent adoption defaults to Draft. -/
  adoption : Option String
  deriving DecidableEq

/-- The three stated failure dispositions chosen and established before acquiring or creating a
setup resource or initialized value (`req~ssr-init-one-disposition~2`,
`req~ssr-init-disposition-first~1`,
`req~ssr-init-disposition-established-before-acquisition~1`). -/
inductive FailureDisposition where
  /-- Returned untouched to its caller/owner. -/
  | returned
  /-- Destroyed once synchronously on the refusing path within setup. -/
  | destroyed
  /-- Retained under the configuration's stated retention policy (startup storage only). -/
  | retained
  deriving DecidableEq

/-- A resource or initialized value associated with a setup attempt together with its
pre-acquisition established failure disposition and ownership flag
(`req~ssr-init-one-disposition~2`,
`req~ssr-init-disposition-established-before-acquisition~1`,
`req~ssr-init-retain-startup-only~1`). -/
structure SetupResource where
  /-- Resource or initialized value identifier. -/
  id : Nat
  /-- Failure disposition chosen and established before acquisition. -/
  disposition : FailureDisposition
  /-- True when element setup acquired/created (or received via helper transfer) and still owns
  this value at the refusal; false for unacquired or already transferred-out values. -/
  ownedBySetup : Bool := true
  /-- True when the resource is startup storage (`req~ssr-init-retain-startup-only~1`). -/
  startupStorage : Bool := false
  deriving DecidableEq

/-- Retention is permitted only for startup storage (`req~ssr-init-retain-startup-only~1`). -/
def SetupResource.lawfulDisposition (r : SetupResource) : Bool :=
  r.disposition != .retained || r.startupStorage

/-- Completed refusal-path disposition record executed synchronously on the refusing path before
returning refusal, never via a runtime release service or pending-cleanup queue
(`req~ssr-init-one-disposition~2`, `req~ssr-init-disposition-happens~1`,
`req~ssr-init-destroyed-at-most-once~2`, `req~ssr-init-destroyed-on-refusing-path~2`,
`req~ssr-init-no-release-service~1`, `req~ssr-init-no-pending-cleanup-queue~2`,
`req~ssr-init-refusal-returned-after-dispositions~1`). -/
structure DispositionRecord where
  /-- Identifier of the disposed resource or initialized value. -/
  resourceId : Nat
  /-- The pre-established failure disposition that actually happened. -/
  executed : FailureDisposition
  /-- Executed synchronously on the refusing path within setup. -/
  onRefusingPath : Bool := true
  /-- Handed to a runtime release service (always `false`). -/
  usedReleaseService : Bool := false
  /-- Submitted to a pending-cleanup queue (always `false`). -/
  usedPendingCleanup : Bool := false
  deriving DecidableEq

/-- An owned statement is disposable exactly when every owned statement for the same identity is
lawful (`SetupResource.lawfulDisposition`: retention only for startup storage) and states the same
disposition: one stated, lawfully established disposition per still-owned identity
(`req~ssr-init-one-disposition~2`, `req~ssr-init-retain-startup-only~1`,
`req~ssr-init-disposition-established-before-acquisition~1`). A non-startup value stated as
`Retained`, or an identity stated with two different dispositions, has no lawfully established
disposition; it is never executed (no unlawful retention, no substituted destruction of storage
that may still be reachable, `req~ssr-init-refusal-reachable-storage-kept~1`) and is reported by
`unaccountedOwned` instead. -/
def SetupResource.disposable (rs : List SetupResource) (r : SetupResource) : Bool :=
  r.ownedBySetup && (rs.filter fun x => x.ownedBySetup && x.id == r.id).all fun x =>
    x.lawfulDisposition && x.disposition == r.disposition

/-- Keep the first statement of every resource identity not yet in `seen`, preserving order. -/
def firstById (seen : List Nat) : List SetupResource → List SetupResource
  | [] => []
  | r :: rest =>
    if r.id ∈ seen then firstById seen rest else r :: firstById (r.id :: seen) rest

/-- The validated refusal-path inventory: one entry per still-owned identity whose disposition is
lawfully and consistently established, keyed by resource identity
(`req~ssr-init-one-disposition~2`, `req~ssr-init-destroyed-at-most-once~2`,
`req~ssr-init-retain-startup-only~1`). -/
def disposalInventory (rs : List SetupResource) : List SetupResource :=
  firstById [] (rs.filter (SetupResource.disposable rs))

/-- Execute the pre-established failure disposition exactly once per still-owned resource
identity on the refusing path, keyed by identity so a duplicated inventory row can never destroy a
value twice, executing only lawfully established dispositions (never retaining non-startup
storage), leaving unowned/transferred-out values untouched and submitting nothing to any runtime
release service or pending-cleanup queue (`req~ssr-init-one-disposition~2`,
`req~ssr-init-disposition-happens~1`, `req~ssr-init-destroyed-at-most-once~2`,
`req~ssr-init-destroyed-on-refusing-path~2`, `req~ssr-init-retain-startup-only~1`,
`req~ssr-init-no-release-service~1`, `req~ssr-init-no-pending-cleanup-queue~2`,
`req~ssr-init-refusal-returned-after-dispositions~1`,
`req~ssr-init-refusal-reachable-storage-kept~1`). -/
def disposeOwned (rs : List SetupResource) : List DispositionRecord :=
  (disposalInventory rs).map fun r =>
    { resourceId := r.id, executed := r.disposition,
      onRefusingPath := true, usedReleaseService := false, usedPendingCleanup := false }

/-- Number of completed disposition records targeting resource identifier `id`
(`req~ssr-init-destroyed-at-most-once~2`, `req~ssr-init-refusal-reachable-storage-kept~1`). -/
def dispositionCount (id : Nat) (ds : List DispositionRecord) : Nat :=
  (ds.filter fun d => d.resourceId == id).length

/-- Owned setup resources not accounted for by exactly one completed, synchronous refusal-path
disposition record for their identity matching a lawful pre-established choice: an exact
identity-keyed bijection between still-owned identities and completed records. A statement whose
disposition is unlawful, an identity with zero or several records, or a record executing a
different disposition leaves the resource unaccounted (`req~ssr-init-one-disposition~2`,
`req~ssr-init-disposition-happens~1`, `req~ssr-init-destroyed-at-most-once~2`,
`req~ssr-init-retain-startup-only~1`). -/
def unaccountedOwned (rs : List SetupResource) (ds : List DispositionRecord) :
    List SetupResource :=
  (rs.filter SetupResource.ownedBySetup).filter fun r =>
    !(r.lawfulDisposition && dispositionCount r.id ds == 1 && ds.any fun d =>
      d.resourceId == r.id && d.executed == r.disposition &&
      d.onRefusingPath && !d.usedReleaseService && !d.usedPendingCleanup)

/-- The owned inventory states one lawful, consistent disposition per identity, so a refusal
leaves nothing unaccounted (`dispose_owned_unaccounted_iff`). -/
def inventoryValid (rs : List SetupResource) : Bool :=
  (rs.filter SetupResource.ownedBySetup).all (SetupResource.disposable rs)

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
  /-- Observed UTC nanoseconds since the Unix epoch. Absence is unreadability. -/
  utcNs : Option Nat
  /-- Documented Gregorian release date in days since the same epoch. -/
  releaseDay : Nat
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
  /-- Actual components of each helper, independent of the global disclosure list. -/
  helperParts : List (Nat × List Source) := []
  /-- Composition package selected for each helper, independent of the clock contract. -/
  helperPackages : List (Nat × Source) := []
  /-- Direct dependencies by affected route, helper identity and guarantee. -/
  routeDependencies : List (Nat × Nat × ResourceGuarantee) := []
  /-- Claim dependencies in the exact composition contract. -/
  contractDependencies : List (Source × Nat × ResourceGuarantee) := []
  /-- Independently stated claim dependencies in the released package. -/
  packageDependencies : List (Source × Nat × ResourceGuarantee) := []
  /-- Build observations distinct from declared guarantee scopes. -/
  reachability : List Reachability := []
  /-- Individually bound operation evidence. -/
  operations : List OperationEvidence := []
  /-- Repository revision declared by the element. -/
  repository : String := "44d43ce34f28020c1a7d0ea400c6d661fe86c2ba"
  /-- Versioned repository status records, independent of integrator choices. -/
  statuses : List ItemStatus := []
  /-- Multi-core target. -/
  multicore : Bool := false
  /-- Custom initialization platform. -/
  customPlatform : Bool := false
  /-- Named contract-test evidence for a custom initialization platform, independent of `ClockCheck`
  (`req~ssr-strict-rule-custom-platform~1`, `aou~seooc-custom-evidence-named~1`). -/
  customEvidence : Option String := none
  /-- Deployment/fixture diagnosis for an unreadable wall-clock refusal: provider-selection setter
  or explicit non-setter diagnosis (`req~ssr-mode-entry-clock-unreadable-error~1`,
  `req~ssr-mode-init-failure-names-setter~1`). The default is `.nonSetter`.
  -/
  clockReadDiagnosis : ClockDiagnosis := .nonSetter
  /-- Deployment/fixture diagnosis for a failed time-provider setup check: provider-selection
  setter or explicit non-setter diagnosis (`req~ssr-mode-entry-provider-failed-error~1`,
  `req~ssr-mode-init-failure-names-setter~1`). The default is `.providerSetter`.
  -/
  providerCheckDiagnosis : ClockDiagnosis := .providerSetter
  /-- Cited requirement identifiers adopted by the integrator. -/
  adopted : List String := []
  /-- Build-time strict-build lock carried from the image into every setup entry point; defaults
  to unlocked so unlocked inputs stay invariant (`req~ssr-strict-lock~1`,
  `req~ssr-strict-lock-deployment-data-refused~1`, `req~ssr-strict-default-state-locked~1`). -/
  locked : Bool := false
  /-- Resources and initialized values acquired or created during setup, each carrying its
  pre-acquisition established failure disposition (`req~ssr-init-one-disposition~2`,
  `req~ssr-init-disposition-established-before-acquisition~1`). -/
  ownedResources : List SetupResource := []
  deriving DecidableEq

/-- Bind a compile-time `Selection locked` into a `Setup` without ever weakening an existing
strict-build lock: the result is locked when either the setup was already locked or the selection
comes from a locked image. Re-selecting `.off`, `.report` or `.enforce` on an already locked setup
therefore keeps `locked = true` and is refused by `strictLockConflict` instead of silently
downgrading the image lock (`req~ssr-strict-lock~1`,
`req~ssr-strict-lock-deployment-data-refused~1`, `req~ssr-strict-default-state-locked~1`). A setup
for a genuinely different image is built with `Setup.forImage` from that image's evidence. -/
def Setup.withSelection {locked : Bool} (s : Setup) (sel : Selection locked) : Setup :=
  { s with locked := s.locked || locked, mode := sel.mode }

/-- Bind a setup to the immutable strict-build lock of the image it runs in: the lock is taken
from the image evidence alone and the operational state must be a `Selection` available in that
image (`selectMode i.locked`), so a locked image admits only `Locked` and an unlocked image can
never be given a lock it does not carry (`req~ssr-strict-lock~1`,
`req~ssr-strict-lock-deployment-data-refused~1`, `req~ssr-strict-default-state-locked~1`). -/
def Setup.forImage (s : Setup) (i : Image) (sel : Selection i.locked) : Setup :=
  { s with locked := i.locked, mode := sel.mode }

/-- Installation of an owned serialized receiver requires actual independent path evidence
in all modes. Bind its transport declaration to the memory-side reader level. -/
def receiverReady (s : Setup) (r : Route) (a : Access) : Bool :=
  decide (transportLevel s.evidence.level = reader a) &&
    (effectiveRoute r s.evidence).owns && r.hasIndependentEnding

/-- The same UTC observation feeds both the clock gate and any early warning. -/
def Setup.readable (s : Setup) : Bool := s.utcNs.isSome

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
  /-- No matching submission supplied a value for this field. -/
  | missing
  /-- Every matching submission supplied this exact value, even a blank. -/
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
  { covered := projectField (ms.map GuaranteeDecl.covered),
    closure := projectField (ms.map GuaranteeDecl.closure),
    contexts := projectField (ms.map GuaranteeDecl.contexts),
    phases := projectField (ms.map GuaranteeDecl.phases),
    domain := projectField (ms.map GuaranteeDecl.domain),
    causes := projectField (ms.map GuaranteeDecl.causes),
    kind := projectField (ms.map GuaranteeDecl.kind) }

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
  /-- No helper package selected. No conclusion about availability follows. -/
  | missing
  /-- No authority supplied. -/
  | unauthorized
  deriving DecidableEq

/-- Classify a package disclosure without trusting a missing authority. -/
def PackageRow.classify (p : PackageRow) : PackageClass :=
  match p.authority with
  | some .supported => .supported
  | some (.extension c) => if nonBlank c then .extension c else .unauthorized
  | some .gap => .gap
  | none => .unauthorized

/-- A missing prerequisite is named separately from checks successfully performed. -/
inductive Skipped where
  /-- No claimed graph for membership comparison. -/
  | graphMembership
  /-- No build inventory for member enumeration. -/
  | buildEnumeration
  deriving DecidableEq

/-- One combination selected by a route or helper. Absent identity and version mean
explicit inapplicability, never a synthesized package. -/
structure Combination where
  /-- Distinguishes helper and transport selections from route claims. -/
  scope : GuaranteeScope
  /-- Requested identity and version, retained even when unoffered. -/
  requested : Option (Nat × Nat)
  /-- Applicable package identity and version, or explicitly inapplicable. -/
  offered : Option (Nat × Nat)
  /-- Resolved supplier authority or gap. -/
  authority : PackageClass
  deriving DecidableEq

/-- A subject can run one rule for several independent inputs. -/
structure CheckTarget where
  /-- The subject affected by a refusal. -/
  subject : Subject
  /-- Input identity is present for clean, failed and skipped invocations alike. -/
  input : CheckInput
  deriving DecidableEq

/-- A single decision over the whole setup. -/
def CheckTarget.setup : CheckTarget := ⟨.setup, .whole⟩

/-- A single decision over the whole transport. -/
def CheckTarget.transport : CheckTarget := ⟨.transport, .whole⟩

/-- A single decision over a shared route. -/
def CheckTarget.route (id : Nat) : CheckTarget := ⟨.route id, .whole⟩

/-- Placement, discriminating inputs and decision SID form the execution identity. -/
abbrev CheckKey := CheckTarget × String

/-- Outcome of an executed rule, distinct from a prerequisite skip. -/
inductive CheckOutcome where
  /-- Ran with zero findings. -/
  | passed
  /-- Ran and emitted at least one finding. -/
  | failed
  deriving DecidableEq

/-- Status entry with references to the corresponding findings in the report. -/
structure CheckRow where
  /-- Placement and decision identity. -/
  key : CheckKey
  /-- A clean check is recorded explicitly. -/
  outcome : CheckOutcome
  /-- All findings of this check, in report order. -/
  findings : List Finding
  deriving DecidableEq

/-- Exact supplier edge. A missing revision records an unresolved explicit dependency. -/
structure HelperEdge where
  /-- No route means the whole transport uses the helper without a current endpoint. -/
  route : Option Nat
  /-- Stable identity, retained even if the explicit dependency cannot be resolved. -/
  helper : Nat
  /-- Exact participating part revision. -/
  part : Option Source
  /-- This dependency is local to the helper. -/
  guarantee : ResourceGuarantee
  deriving DecidableEq

/-- Dependency status for the particular containing route or composition. -/
structure DependencyRow where
  /-- Observed edge. -/
  edge : HelperEdge
  /-- Actual composition choice, absent on missing or conflicting selections. -/
  package : Option Source
  /-- Admission of this edge, separate from the aggregate helper status. -/
  admitted : Bool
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
  classes : List Combination
  /-- Coexistence duty: in an ASIL process, whether a QM transport shares it. -/
  coexistence : Option Bool
  /-- Adoption status of each cited requirement. -/
  items : List ItemStatus
  /-- Exact dependency edges with route-specific admission. -/
  dependencies : List DependencyRow
  /-- Skipped identities in the same key space as executed checks. -/
  unrun : List CheckKey
  /-- Limit on what the reported predicates establish. -/
  observation : String
  /-- Every applicable setup policy check, including clean outcomes. -/
  checks : List CheckRow
  /-- Mandatory reminders and applicable deployment duties. -/
  duties : List String
  /-- Route admission does not imply process coverage without an explicit certificate. -/
  processUnassessed : Bool
  /-- Per-route declared ending path or exact 3-way absence state
  ( `req~ssr-strict-report-routes-ending-paths~2`). -/
  endingPaths : List (Nat × Field EndingPath)
  deriving DecidableEq

/-- Rows of caller storage, counting each route, finding, refusal and reference separately. -/
def rows (r : Report) : Nat :=
  3 + r.dependencies.length + r.unrun.length + r.checks.length + r.duties.length +
    r.packages.length + r.records.length + r.scopes.length +
    r.guarantees.length +
    r.classes.length + r.coexistence.toList.length + r.items.length + r.endingPaths.length +
    (r.deviations.map fun d => 1 + d.2.2.length).sum +
    r.builds.length + r.claims.length + r.skipped.length +
    r.findings.length + r.refusals.length +
    (r.acknowledgements.map fun a => 1 + a.routes.length).sum +
    (r.failures.map fun f => 1 + f.2.length).sum

/-- Refusals retain their stage, subject, and completed refusal-path dispositions for owned
resources. A capacity shortage leaves no builds or report (`req~ssr-init-one-disposition~2`). -/
structure Attempt where
  /-- Per-route outcomes. -/
  builds : List RouteResult
  /-- Transition blockers including failed builds. -/
  errors : List (Subject × Cause)
  /-- Compliance report outside Off. -/
  report : Option Report
  /-- Caller-owned sink contents after the attempt. -/
  stored : Option Report
  /-- Completed refusal-path dispositions executed synchronously before returning refusal (empty
  when `errors` is empty, `req~ssr-init-one-disposition~2`,
  `req~ssr-init-refusal-returned-after-dispositions~1`). -/
  dispositions : List DispositionRecord := []
  deriving DecidableEq

/-- A successful write means the caller has the report, including on setup refusal. -/
def Attempt.written (a : Attempt) : Bool := a.stored.isSome

/-- Shared identifier for a role and its component inventory. -/
def helperId : Source → Nat
  | .part id _ | .package id _ => id

/-- Explicit selection remains independent of physical participation. -/
def selectedSite (u : UseSite) : Bool :=
  u.selected && (u.kind == .helper || u.kind == .adapter)

/-- Keep each exact selection, independently of whether it resolves uniquely. -/
def choicesFor (s : Setup) (id : Nat) : List Source :=
  ((s.helperPackages.filter (·.1 == id)).map Prod.snd).eraseDups

/-- All actual components of this role, including the observed transitive closure. -/
def helperInventory (s : Setup) (id : Nat) : List Source :=
  ((s.helperParts.filter (·.1 == id)).flatMap Prod.snd).eraseDups

/-- Resolve physical work before inspecting claims or issues. Retain the original declarations
for the caller and keep supplier identities separate from the route's own package citations. -/
def Setup.resolve (s : Setup) (r : Route) : Route :=
  let sites := (effectiveRoute r s.evidence).uses.filter UseSite.participates
  let ids := (sites.map fun u => helperId u.part).eraseDups
  let work := ids.flatMap fun id => helperInventory s id ++ choicesFor s id
  let contexts := (s.helperContexts.filter fun x => ids.contains x.1).flatMap Prod.snd
  { r with dependencies := (r.dependencies ++ work).eraseDups,
           contexts := (r.contexts ++ contexts).eraseDups }

/-- The complete peer set under the same resolution as the endpoint under test. -/
def Setup.resolvedRoutes (s : Setup) : List Route := s.routes.map s.resolve

/-- A serialized adapter needs a real route and an eligible wire or provider role. -/
def unboundAdapter (s : Setup) : Option UseSite :=
  (s.evidence.uses ++ s.routes.flatMap Route.uses).find? fun u =>
    u.serialized && (s.routes.isEmpty || u.wrongBinding)

/-- Strict-build lock refusal finding when deployment data names any state other than `Locked`
under the strict-build setting (`req~ssr-strict-lock-deployment-data-refused~1`,
`req~ssr-strict-default-state-locked~1`). -/
def strictLockFinding : Finding :=
  { subject := .setup, severity := .forbidden,
    rule := "req~ssr-strict-lock-deployment-data-refused~1",
    fix := "Select the Locked strict-mode state or omit deployment strict-mode override" }

/-- True when a strict-build locked setup requests a non-`Locked` deployment mode (`Off`,
`Report`, or explicit `Enforce`), checked via `selectMode` (`req~ssr-strict-lock~1`,
`req~ssr-strict-lock-deployment-data-refused~1`). Always `false` on unlocked builds. -/
def strictLockConflict (s : Setup) : Bool :=
  s.locked && (selectMode true (some s.mode)).isNone

/-- Named setup refusal emitted before entry whenever a strict-build image receives deployment
data selecting a state other than `Locked` (`req~ssr-strict-lock-deployment-data-refused~1`,
`req~ssr-strict-default-state-locked~1`). Empty on unlocked builds. -/
def strictLockErrors (s : Setup) : List (Subject × Cause) :=
  if strictLockConflict s then [(.setup, .policy strictLockFinding)] else []

/-- Route resolution names both the shared setting and the route when declarations clash.
Strict-build lock conflicts are checked first so `Off`, `Report`, and explicit `Enforce` are
refused across every entry point (`req~ssr-strict-lock-deployment-data-refused~1`). -/
def coreErrors (s : Setup) : List (Subject × Cause) :=
  strictLockErrors s ++
  (conflicts s.routes).map (fun x => (.route x.1, .conflict x.2)) ++
  (if normalized s.routes then [] else [(.setup, .duplicateKey)]) ++
  (if !s.readable then [(.transport, .clocks s.provider s.clockReadDiagnosis)] else []) ++
  (if s.check ≠ ⟨s.provider, s.contract, true⟩ then
     [(.transport, .providerFailed s.provider s.providerCheckDiagnosis)]
   else []) ++
  (if s.placed then [] else [(.transport, .storage)]) ++
  ((unboundAdapter s).map fun u => (Subject.setup, Cause.unboundAdapter u.part)).toList

/-- Evaluate endpoints independently even if another endpoint already failed. A strict-build
lock conflict refuses the deployment-selected state before entry, so no route build executes
under that refused state in any mode (`req~ssr-strict-lock-deployment-data-refused~1`). -/
def buildsFor (s : Setup) : List RouteResult :=
  if strictLockConflict s then [] else
  s.routes.map fun r =>
    { buildRoute s.mode (s.resolve r) s.evidence s.resolvedRoutes with route := r }

/-- Enforced findings become policy refusals of their subject. -/
def policyErrors (m : Mode) (fs : List Finding) : List (Subject × Cause) :=
  fs.filterMap fun f => (dispatch m f).map fun sub => (sub, Cause.policy f)

/-- Whether `sc` is an actually configured route or covered assured helper scope in `s`. -/
def configuredScope (s : Setup) : GuaranteeScope → Bool
  | .route id => s.routes.any (·.routeId == id)
  | .helper id => s.helperScopes.contains id

/-- Resolve all participating roles, retaining exact revisions and consumer identity.
Transport-wide selections also apply when there are no routes yet. -/
def roleConsumers (s : Setup) (assuredOnly : Bool) (usesRole : UseSite → Bool) :
    List (Option Nat × Source) :=
  let selected := fun (id : Option Nat) (sites : List UseSite) =>
    sites.filterMap fun u =>
      if usesRole u then some (id, u.part)
      else none
  let active := !assuredOnly || transportLevel s.evidence.level != .qm
  if s.routes.isEmpty && active then selected none s.evidence.uses else
    (s.routes.flatMap fun r =>
      if active || routeClaimsAsil s.routes r.routeId then
        selected (some r.routeId) (effectiveRoute r s.evidence).uses
      else []).eraseDups

/-- Physical reach does not confer authorization or select an assured admission. -/
def participants (s : Setup) := roleConsumers s false UseSite.participates

/-- Explicit selections alone activate the supplier's assurance contract. -/
def selections (s : Setup) (assuredOnly : Bool) := roleConsumers s assuredOnly selectedSite

/-- ASIL selections impose recovery and cleanup without a separate request. -/
def helperSelections (s : Setup) := selections s true

/-- A named dependency must resolve to exactly one participating helper revision. -/
def explicitEdge (s : Setup) (dep : Nat × Nat × ResourceGuarantee) : HelperEdge :=
  let (route, id, g) := dep
  let candidates := (participants s).filterMap fun (rid, p) =>
    if rid == some route && helperId p == id then some p else none
  ⟨some route, id, (match candidates.eraseDups with | [p] => some p | _ => none), g⟩

/-- Supplier declarations affect only a live admission or the exact configuration of a
requested timing or assurance claim (`req~ssr-guarantee-when-required~2`). -/
def supplierEdges (s : Setup) : List HelperEdge :=
  let paired := s.contractDependencies.filter s.packageDependencies.contains
  let admissions := (helperSelections s).flatMap fun (rid, p) =>
    paired.filterMap fun (cfg, id, g) =>
      if id == helperId p && (choicesFor s id).contains cfg then
        some (HelperEdge.mk rid id (some p) g)
      else none
  let claims := s.routes.flatMap fun r =>
    let targets := r.claimConfigurations
    paired.filterMap fun (cfg, id, g) =>
      if targets.contains cfg then some (explicitEdge s (r.routeId, id, g)) else none
  admissions ++ claims

/-- Union of actual claim, explicit and mandatory edges. Keep unresolved consumers. -/
def helperEdges (s : Setup) : List HelperEdge :=
  ((s.routeDependencies.map (explicitEdge s)) ++ (supplierEdges s ++
    (helperSelections s).flatMap fun (rid, p) =>
      [ResourceGuarantee.recover, .cleanup].map fun g =>
        HelperEdge.mk rid (helperId p) (some p) g)).eraseDups

/-- Mandatory scopes are discovered before considering submitted guarantee flags. -/
def selectedScopes (s : Setup) : List GuaranteeScope :=
  (helperEdges s).map fun edge => .helper edge.helper

/-- Every actual or required route and helper contributes exactly four rows. -/
def guaranteeScopes (s : Setup) : List GuaranteeScope :=
  (selectedScopes s ++ (s.routes.map (fun r => GuaranteeScope.route r.routeId)) ++
    (s.helperScopes.map GuaranteeScope.helper) ++
    (s.requires.map Prod.fst) ++
    ((s.guarantees.filter GuaranteeDecl.required).map GuaranteeDecl.scope)).eraseDups

/-- A helper cannot borrow credentials from the global declaration inventory. -/
def scopeParts (s : Setup) : GuaranteeScope → List Source
  | .route id => ((s.routes.filter (·.routeId == id)).flatMap fun r =>
      participatingParts (s.resolve r) s.evidence).eraseDups
  | .helper id => helperInventory s id

/-- Every referenced component must occur both in the scope and the actual build. -/
def installedIn (s : Setup) (sc : GuaranteeScope) (src : Source) : Bool :=
  s.evidence.members.any (fun ms => decide (src ∈ ms)) &&
    decide (src ∈ scopeParts s sc) &&
    match sc with
    | .route id =>
      let eps := s.routes.filter (·.routeId == id)
      !eps.isEmpty && eps.all fun r => decide (src ∈ participatingParts (s.resolve r) s.evidence)
    | .helper id => s.helperScopes.contains id

/-- Actual runnable execution contexts of a guarantee scope
(`req~ssr-guarantee-when-established-context~1`). -/
def scopeContexts (s : Setup) : GuaranteeScope → List Nat
  | .route id => ((s.resolvedRoutes.filter (·.routeId == id)).flatMap Route.contexts).eraseDups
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

/-- Require a helper-local guarantee exactly when it is a resolved or requested dependency. -/
def mandatoryHelper (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee) : Bool :=
  (helperEdges s).any fun edge => sc == .helper edge.helper && edge.guarantee == g

/-- Conflicting or absent configuration choices cannot name a helper's releaser. -/
def helperPackage (s : Setup) (id : Nat) : Option Source :=
  match choicesFor s id with
  | [pkg] => some pkg
  | _ => none

/-- Check route naming (direct or inherited) and the two independent supplier declarations. -/
def dependencyGap (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee) :
    Option GuaranteeGap :=
  if !mandatoryHelper s sc g then none else
    match sc with
    | .route _ => none
    | .helper id =>
      let cfg := helperPackage s id
      let package := cfg.any fun p => s.packageDependencies.contains (p, id, g)
      let missing := (helperEdges s).findSome? fun edge =>
        edge.route.bind fun r =>
          if edge.helper == id && edge.guarantee == g &&
              (edge.part.isNone || !(s.routeDependencies.contains (r, id, g) || package))
          then some r else none
      if let some r := missing then some (.dependency r)
      else if !(cfg.any fun p => s.contractDependencies.contains (p, id, g)) then
        some .contract
      else if !package then some .package
      else none

/-- Each participating revision must occur in the helper’s local component list. -/
def selectionParts (s : Setup) (sc : GuaranteeScope) : List Source :=
  (participants s).filterMap fun (_, src) =>
    if sc == .helper (helperId src) then some src else none

/-- Name the first missing build or scope component, including configuration and record. -/
def componentGap (s : Setup) (d : GuaranteeDecl) : Option Source :=
  let parts := scopeParts s d.scope
  let used := selectionParts s d.scope ++ d.configuration.toList ++ d.evidence.toList
  (used.find? fun p => !installedIn s d.scope p).orElse fun _ =>
    parts.find? fun p => !(s.evidence.members.any (fun ms => decide (p ∈ ms)))

/-- Bind each operation to this declaration's configuration, actual message and releaser. -/
def operationBound (s : Setup) (d : GuaranteeDecl) (msg op : Nat) : Bool :=
  s.operations.any fun w =>
    w.scope == d.scope && w.guarantee == d.guarantee && w.operation == op &&
    w.message == msg && some w.configuration == d.configuration &&
    some w.record == d.evidence &&
      match w.configuration with
      | .part .. => false
      | .package id rev =>
        match resolvePackage s.evidence id rev with
        | .unique row => row.authority == some w.releaser && w.releaser.valid
        | _ => false

/-- A complete reachability witness must agree with the declared scope. Check every actual
operation, including setup roots, against the independently supplied releaser records. -/
def coverageGap (s : Setup) (d : GuaranteeDecl) : Option GuaranteeGap :=
  match s.reachability.filter (fun x => x.scope == d.scope && x.guarantee == d.guarantee) with
  | [x] =>
    let roots := d.covered.getD []
    let closure := d.closure.getD []
    let missing := (x.roots ++ x.reached ++ roots ++ closure).find? fun op =>
      !x.reached.contains op || !closure.contains op ||
        (roots.contains op != x.roots.contains op) || !operationBound s d x.message op
    if x.roots.isEmpty then some .roots
    else if d.message != some x.message then some (.message x.message d.message)
    else missing.map GuaranteeGap.operation
  | [] => some .reachability
  | _ => some .competingAnalyses

/-- Check actual selection for every helper guarantee, including independent requests. -/
def choiceGap (s : Setup) (d : GuaranteeDecl) : Option GuaranteeGap :=
  match d.scope with
  | .route _ => none
  | .helper id =>
    let actual := helperPackage s id
    if actual.isSome && d.configuration == actual then none
    else some (.choice actual d.configuration)

/-- Keep supplier, package, context, operation and compatibility failures distinguishable. -/
def evidenceGap (s : Setup) (d : GuaranteeDecl) : Option GuaranteeGap :=
  (choiceGap s d).orElse fun _ =>
  (dependencyGap s d.scope d.guarantee).orElse fun _ =>
  ((componentGap s d).map GuaranteeGap.component).orElse fun _ =>
  if d.evidence.isNone || d.configuration.isNone then some .record else
  (coverageGap s d).orElse fun _ =>
    let runnable := scopeContexts s d.scope
    let declared := d.contexts.getD []
    if runnable.isEmpty || !(runnable.all declared.contains) then some .context
    else if !(d.configuration.any fun cfg =>
      packageCompatCovered s.evidence cfg (scopeParts s d.scope) (runnable ++ declared))
    then some .compatibility
    else none

/-- Established against this setup: the scope is configured, the declaration is established for
its exact scope, its configuration and evidence are installed for that scope, every runnable
context of the scope is in the declaration, and the uniquely resolved package revision's
compatibility statement covers the scope's components, every runnable context and every context
claimed established (`req~ssr-guarantee-when-established-context~1`,
`req~ssr-package-compatibility-contexts~1`, `req~ssr-guarantee-unevidenced-not-established~1`). -/
def establishedIn (s : Setup) (d : GuaranteeDecl) : Bool :=
  configuredScope s d.scope && (d.established && (evidenceGap s d).isNone &&
    !(scopeContexts s d.scope).isEmpty) &&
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
  (mandatoryHelper s sc g || s.requires.contains (sc, g)) ||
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
  | .omitted => some ((dependencyGap s sc g).getD .omitted)
  | .ambiguous => some .ambiguous
  | .unique d =>
    if !d.complete then some .missingField
    else if !establishedIn s d then some ((evidenceGap s d).getD .unestablished)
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

/-- Active package requests use scope identity, never a synthetic route number. -/
abbrev PackageRequest := GuaranteeScope × Option (Nat × Nat)

/-- Include active setup-wide and explicit helper selections. Bare package disclosures
and the clock provider's contract alone do not constitute a support claim. -/
def helperRequests (s : Setup) : List PackageRequest :=
  let used := (participants s).map (fun p => helperId p.2)
  let active := (selections s false).map (fun p => helperId p.2) ++
    used.filter (fun id => !(choicesFor s id).isEmpty) ++
    s.routeDependencies.map (fun d => d.2.1) ++ s.helperScopes.filter fun id =>
      ResourceGuarantee.all.any (requiredFor s (.helper id))
  active.eraseDups.flatMap fun id =>
    match choicesFor s id with
    | [] => [(.helper id, none)]
    | choices => choices.map fun src =>
      (.helper id, match src with
        | .part .. => none
        | .package i rev => some (i, rev))

/-- A route and all its active claims use the same exact request inventory. -/
def routeRequests (r : Route) : List PackageRequest :=
  match citedPackages r with
  | [] => [(.route r.routeId, none)]
  | ps => ps.map fun p => (.route r.routeId, some p)

/-- Actual combinations separately from raw disclosures. -/
def combinations (s : Setup) : List PackageRequest :=
  (s.routes.flatMap routeRequests).eraseDups ++ helperRequests s

/-- Missing or explicitly unoffered combinations have no applicable package identity. -/
def classifyCombination (e : Evidence) (request : PackageRequest) : Combination :=
  let (scope, requested) := request
  let resolution := match requested with
    | none => PackageResolution.missing
    | some (id, rev) => resolvePackage e id rev
  if requested.isNone && (match scope with | .helper _ => true | _ => false) then
    ⟨scope, requested, none, .missing⟩
  else if resolution.unoffered then ⟨scope, requested, none, .gap⟩ else
    let authority := match resolution with
      | .unique row => row.classify
      | _ => .unauthorized
    ⟨scope, requested, requested, authority⟩

/-- Credential checks need a resolved record. A genuine gap is already reported by name. -/
def helperRecord (s : Setup) (request : PackageRequest) : Bool :=
  let c := classifyCombination s.evidence request
  c.authority != .gap && c.authority != .missing

/-- Independent authority and compatibility checks for an active helper package. -/
def helperCredentials (s : Setup) (request : PackageRequest) : List Finding :=
  let fail := fun (rule fix : String) =>
    { subject := Subject.setup, severity := .forbidden, rule, fix,
      combination := some request, input := .package none request.1 request.2 : Finding }
  let authority := "req~ssr-strict-rule-package-releaser-missing~1"
  let compatibility := "req~ssr-strict-rule-package-compat-missing~1"
  let c := classifyCombination s.evidence request
  if c.authority == .missing then [fail authority "Select a specific package revision"]
  else if !helperRecord s request then []
  else
    let parts := scopeParts s c.scope
    let contexts := scopeContexts s c.scope
    let valid := c.requested.any fun (id, rev) =>
      let cfg := Source.package id rev
      !contexts.isEmpty && parts.contains cfg &&
        (selectionParts s c.scope).all parts.contains &&
        s.evidence.members.any (fun ms => parts.all ms.contains) &&
        packageCompatCovered s.evidence cfg parts contexts
    (if c.authority == .unauthorized then [fail authority "Name the package releaser"]
      else []) ++
    (if valid then [] else [fail compatibility "Cover the installed parts and contexts"])

/-- Conflicting selections remain visible as separate package rows and a named conflict. -/
def choiceConflicts (s : Setup) : List Nat :=
  ((helperRequests s).filterMap fun
    | (.helper id, _) => if (choicesFor s id).length > 1 then some id else none
    | _ => none).eraseDups

/-- A helper combination is a composition decision, even on a transport without routes. -/
def helperFinding (s : Setup) (request : PackageRequest) : Option Finding :=
  let c := classifyCombination s.evidence request
  if c.authority != .gap then none else
    some { subject := c.scope.subject, combination := some request
           input := .package none request.1 request.2
           rule := "req~ssr-strict-rule-package-unoffered~1",
           severity := .forbidden, fix := "Supply the selected helper's offered package" }

/-- Distinguish raw disagreement from a uniformly blank or omitted required dimension. -/
def ScopeField.ambiguousValue {α : Type} : ScopeField α → Bool
  | .ambiguous => true
  | _ => false

/-- A blank list is a supplied value, but cannot satisfy a required dimension. -/
def ScopeField.missingValue {α : Type} (blank : α → Bool) : ScopeField α → Bool
  | .verbatim x => blank x
  | .missing => true
  | .ambiguous => false

/-- Validate all seven dimensions separately from the verbatim projection. -/
def GuaranteeFields.missing (f : GuaranteeFields) : Bool :=
  f.covered.missingValue List.isEmpty || f.closure.missingValue List.isEmpty ||
    f.contexts.missingValue List.isEmpty || f.phases.missingValue List.isEmpty ||
    f.domain.missingValue (fun _ => false) || f.kind.missingValue (fun _ => false) ||
    f.causes.missingValue (fun | .named ids => ids.isEmpty | .notApplicable => false)

/-- Any mixed presence or unequal values constitute a scope disagreement. -/
def GuaranteeFields.ambiguous (f : GuaranteeFields) : Bool :=
  f.covered.ambiguousValue || f.closure.ambiguousValue || f.contexts.ambiguousValue ||
    f.phases.ambiguousValue || f.domain.ambiguousValue || f.kind.ambiguousValue ||
    f.causes.ambiguousValue

/-- Mandatory resource checks are derived before running the evidence checks. -/
def requiredChecks (s : Setup) : List (GuaranteeScope × ResourceGuarantee) :=
  (guaranteeScopes s).flatMap fun sc =>
    (ResourceGuarantee.all.filter (requiredFor s sc)).map (Prod.mk sc)

/-- Missing and ambiguous dimensions have distinct policy identities. -/
def scopeRules : List String :=
  ["req~ssr-strict-rule-policy-conflict~2",
   "req~ssr-strict-rule-policy-conflict-ambiguous-scope-guarantee~2"]

/-- Fail both checks if different dimensions independently warrant them. -/
def scopeFindings (s : Setup) (k : GuaranteeScope × ResourceGuarantee) : List Finding :=
  let f := projectScopeFields s.guarantees k.1 k.2
  let fail := fun (rule : String) (fix : String) =>
    { subject := k.1.subject, severity := .forbidden, rule, fix, resource := some k,
      input := .resource k.1 k.2 : Finding }
  (if f.missing then [fail "req~ssr-strict-rule-policy-conflict~2"
    "Supply every required scope dimension"] else []) ++
  (if f.ambiguous then [fail "req~ssr-strict-rule-policy-conflict-ambiguous-scope-guarantee~2"
    "Resolve disagreeing scope dimensions"] else [])

/-- A check carries its decision identity even on success. -/
abbrev AdmissionCheck := CheckKey × (Unit → Bool) × (Unit → Option Finding)

/-- Only the binding of operation evidence needs an actual releaser. A missing or
unoffered revision leaves the naming checks runnable. -/
def evidenceReady (s : Setup) (id : Nat) : Bool :=
  (helperPackage s id).any (releaserBound s.evidence)

/-- Execute a scheduled check only after its prerequisites are available. -/
def runAdmission (task : AdmissionCheck) : Option Finding :=
  if task.2.1 () then task.2.2 () else none

/-- Evaluate naming and transitive evidence separately. A missing contract cannot suppress an
operation failure. The route check accepts explicit package coverage or direct naming. -/
def admissionChecks (s : Setup) (selection : Option Nat × Source)
    (g : ResourceGuarantee) : List AdmissionCheck :=
  let (route, p) := selection
  let id := helperId p
  let sc := GuaranteeScope.helper id
  let cfg := fun (_ : Unit) => helperPackage s id
  let supplied := fun (_ : Unit) => (cfg ()).any fun c => s.packageDependencies.contains (c, id, g)
  let contract := fun (_ : Unit) => (cfg ()).any fun c => s.contractDependencies.contains (c, id, g)
  let evidence := fun (_ : Unit) => (resolveDecl s.guarantees sc g).decl.any fun d =>
    let actual := scopeContexts s sc
    d.established && (choiceGap s d).isNone && (componentGap s d).isNone &&
      (coverageGap s d).isNone && !actual.isEmpty &&
      d.contexts.any fun declared => actual.all declared.contains
  let input := CheckInput.admission route p g (choicesFor s id)
  let check := fun (subject : Subject) (rule fix : String) (ok : Unit → Bool) =>
    let ready := fun (_ : Unit) =>
      if rule == "req~ssr-strict-rule-assured-helper-exhaustion-evidence~2" ||
          rule == "req~ssr-strict-rule-assured-helper-cleanup-evidence~2"
        then evidenceReady s id else true
    (((⟨subject, input⟩, rule), ready, fun _ => if ok () then none else some
      { subject, severity := .forbidden, rule, fix, input,
        resource := some (sc, g) }) : AdmissionCheck)
  let recover := g == .recover
  [check .setup (if recover then "req~ssr-strict-rule-assured-helper~1"
      else "req~ssr-strict-rule-assured-helper-cleanup-named-contract~1")
      "Name the guarantee in the contract" contract,
    check .setup (if recover then "req~ssr-strict-rule-assured-helper-exhaustion-named-package~1"
      else "req~ssr-strict-rule-assured-helper-cleanup-named-package~1")
      "Name the guarantee in the package" supplied,
    check .setup (if recover then "req~ssr-strict-rule-assured-helper-exhaustion-evidence~2"
      else "req~ssr-strict-rule-assured-helper-cleanup-evidence~2")
      "Bind every actual operation to the selected releaser" evidence] ++
    route.toList.map fun rid =>
      check (.route rid)
        (if recover then "req~ssr-strict-rule-assured-helper-exhaustion-named-route~1"
        else "req~ssr-strict-rule-assured-helper-cleanup-named-route~1")
        "Name the dependency directly or in the package"
        (fun _ => supplied () || s.routeDependencies.contains (rid, id, g))

/-- Selection determines the schedule. The results are demanded only after preflight. -/
def admissionPlan (s : Setup) : List AdmissionCheck :=
  (helperSelections s).flatMap fun site =>
    [ResourceGuarantee.recover, .cleanup].flatMap (admissionChecks s site)

/-- Resolve process scope before any checks. An explicit ASIL-B extension of an active
supplier record is a process claim even when the flag is clear. Unused offers, timing
records and route assurance by itself do not bring a QM process into scope. -/
def Setup.processAsil (s : Setup) : Bool :=
  s.evidence.asil || s.evidence.processCertificates.any fun w =>
    w.target == .assurance .asilB && s.evidence.certificates.contains w &&
      s.routes.any fun r =>
        r.claimsAsil && w.route == r.routeId && w.support == r.assuranceSupport

/-- Reconcile observed dependencies with the claimed graph, including outside claims. -/
def observedGraph (s : Setup) : Evidence :=
  let parts := (participants s).flatMap fun (_, p) => helperInventory s (helperId p)
  let actual := parts ++ s.routes.flatMap Route.dependencies
  let sites := actual.eraseDups.filterMap fun
    | .part i v => some { part := Source.part i v, kind := PartKind.component, role := 0 : UseSite }
    | .package .. => none
  { s.evidence with asil := s.processAsil, uses := s.evidence.uses ++ sites }

/-- A participating orphan has no serialized endpoint at which to check its ending path. -/
def orphanFindings (s : Setup) : List Finding :=
  if s.routes.isEmpty then
    ((unboundAdapter s).map fun site =>
      { subject := Subject.setup, severity := Severity.forbidden, site := some site,
        rule := "req~ssr-strict-rule-ending-path~2",
        fix := "Bind the adapter to a serialized route with an independent ending" :
        Finding }).toList
  else []

/-- Additional composition decisions. The mandatory guarantee gate remains active in Off. -/
def compositionFindings (s : Setup) : List Finding :=
  if s.mode = .off then [] else
    (requiredChecks s).flatMap (scopeFindings s) ++
      ((helperRequests s).filterMap (helperFinding s) ++
        ((helperRequests s).flatMap (helperCredentials s) ++
          ((admissionPlan s).filterMap runAdmission ++ orphanFindings s)))

/-- Findings from the actual route builds, shared results stored once. -/
def buildFindings (s : Setup) : List Finding :=
  ((buildsFor s).flatMap RouteResult.findings).eraseDups

/-- Setup-level forbidden finding emitted in active modes when a custom initialization platform
names no contract-test evidence (`req~ssr-strict-rule-custom-platform~1`,
`aou~seooc-custom-evidence-named~1`). -/
def customPlatformFinding : Finding :=
  { subject := .setup, severity := .forbidden,
    rule := "req~ssr-strict-rule-custom-platform~1",
    fix := "Name the custom platform's contract-test evidence" }

/-- Custom-platform contract-test evidence check (`EC6`): emits `customPlatformFinding` in active
modes when `s.customPlatform` is true and no evidence name containing a non-whitespace character
is provided: absent, empty and whitespace-only names (`some "   "`, `some "\t\n"`) all name nothing
(`nonBlank`; `req~ssr-strict-rule-custom-platform~1`, `req~ssr-strict-rules-report-state~1`,
`req~ssr-strict-rules-report-no-refusal~1`, `aou~seooc-custom-evidence-named~1`). -/
def customPlatformFindings (s : Setup) : List Finding :=
  if s.mode != .off && s.customPlatform && !s.customEvidence.any nonBlank then
    [customPlatformFinding]
  else []

/-- The transition uses the identical wall reading tested by the core clock gate and checks
custom-platform contract-test evidence in active modes (`req~ssr-strict-rule-custom-platform~1`).
-/
def transitionFindings (s : Setup) : List Finding :=
  (transition s.mode (observedGraph s) s.utcNs s.releaseDay (s.routes.any Route.claimsAsil) ++
    customPlatformFindings s) ++ compositionFindings s

/-- The strict-build lock finding recorded in the report whenever deployment data selects a
state other than `Locked` on a strict-build image (`req~ssr-strict-lock-deployment-data-refused~1`).
Empty on unlocked builds and on `Locked`. -/
def strictLockFindings (s : Setup) : List Finding :=
  if strictLockConflict s then [strictLockFinding] else []

/-- All findings in placement order, including those accompanying an ordinary refusal and the
strict-build lock finding (`req~ssr-strict-lock-deployment-data-refused~1`). -/
def allFindings (s : Setup) : List Finding :=
  buildFindings s ++ transitionFindings s ++ strictLockFindings s

/-- When the mandatory path failure and its enforcing finding coincide, use the named
finding once in the refusal list. The ordinary cause stays in the individual build. -/
def namedRefusal (s : Setup) (error : Subject × Cause) : Subject × Cause :=
  match error.2 with
  | .endingPath .. =>
    let same := (buildFindings s).find? fun f =>
      f.rule == "req~ssr-strict-rule-ending-path~2" && dispatch s.mode f == some error.1
    (same.map fun f => (error.1, Cause.policy f)).getD error
  | _ => error

/-- Named build refusals include every enforcing policy failure and every refused recovery or
throughput claim alongside primary ordinary causes (`req~ssr-recovery-claim-refused~1`,
`req~ssr-recovery-claim-refusal-named-element~1`, `req~ssr-throughput-claim-refused-element~1`,
`req~ssr-throughput-claim-refusal-named-element~1`, `req~ssr-strict-report-named-refusals~1`). -/
def buildErrors (s : Setup) : List (Subject × Cause) :=
  let primary := (buildsFor s).filterMap fun b =>
    b.error.map fun c => (Subject.route b.route.routeId, c)
  let claims := (buildsFor s).flatMap fun b =>
    (b.route.recovery.map fun t => (Subject.route b.route.routeId, Cause.recovery t)).toList ++
      (b.route.throughput.map fun k =>
        (Subject.route b.route.routeId, Cause.throughput k)).toList
  (primary.map (namedRefusal s) ++ claims ++ policyErrors s.mode (buildFindings s)).eraseDups

/-- No first-error projection can suppress a named shared-route refusal. -/
def setupErrors (s : Setup) : List (Subject × Cause) :=
  coreErrors s ++ buildErrors s ++ policyErrors s.mode (transitionFindings s) ++
    deadlineChoiceRefusals s.routes ++ detectorRefusals s.routes ++ guaranteeErrors s ++
    (choiceConflicts s).map (fun id => (.setup, .packageChoice id (choicesFor s id)))

/-- A setup refusal applies to a route when it names that route, the setup or the transport. -/
def refusedRoute (errors : List (Subject × Cause)) (id : Nat) : Bool :=
  errors.any fun e => e.1 == .route id || e.1 == .setup || e.1 == .transport

/-- Scope row for one route. -/
def admittedAssurance (s : Setup) (id : Nat) : Bool :=
  ((buildsFor s).flatMap (claimRows (refusedRoute (setupErrors s)))).any fun c =>
    c.route == id && c.admitted && match c.request with
      | .assurance _ => true
      | _ => false

/-- A process scope must be explicit in a certified, admitted assurance record. -/
def processUnassessed (s : Setup) : Bool :=
  let claims := (buildsFor s).flatMap (claimRows (refusedRoute (setupErrors s)))
  !s.processAsil || !(claims.any fun c =>
    c.admitted && match c.request with
      | .assurance .asilB => s.evidence.processCertificates.any fun w =>
        s.evidence.certificates.contains w && w.target == .assurance .asilB &&
          w.route == c.route && w.support == c.support &&
          (s.resolvedRoutes.filter (·.routeId == c.route)).all fun r =>
            r.contexts.all fun ctx => w.contexts.contains ctx
      | _ => false)

/-- Assessment evidence survives refusals. Only admitted assurance removes the marker. -/
def scopeRow (s : Setup) (r : Route) : ScopeRow :=
  ⟨r.routeId, r.assurance, r.assessed, !admittedAssurance s r.routeId⟩

/-- A dependency can be admitted only for its own accepted route or composition. -/
def edgeRefused (errors : List (Subject × Cause)) (edge : HelperEdge) : Bool :=
  match edge.route with
  | some id => refusedRoute errors id
  | none => errors.any fun e => e.1 == .setup || e.1 == .transport

/-- Shared helper credit requires at least one accepted consumer. Independent requests
without a route are scoped to the composition. -/
def refusedScope (s : Setup) (sc : GuaranteeScope) (g : ResourceGuarantee) : Bool :=
  let errors := setupErrors s
  match sc with
  | .route id => refusedRoute errors id
  | .helper id =>
    let uses := (helperEdges s).filter fun edge => edge.helper == id && edge.guarantee == g
    if uses.isEmpty then errors.any fun e => e.1 == .setup || e.1 == .transport
    else uses.all (edgeRefused errors)

/-- Keep each dependency visible, including refused consumers of an otherwise admitted helper. -/
def dependencyRow (s : Setup) (edge : HelperEdge) : DependencyRow :=
  ⟨edge, helperPackage s edge.helper, establishedFor s (.helper edge.helper) edge.guarantee &&
    !edgeRefused (setupErrors s) edge⟩

/-- Guarantee row from the supplied declarations, unassessed when absent or ambiguous. A required
and established guarantee on a refused scope is not admitted, the reachable `(true, true, false)`
status of `def~sdk-guarantee-scope-status~3`; a required unestablished one is `(true, false,
false)` and its scope is refused by `guaranteeErrors`. -/
def guaranteeRow (s : Setup) (scope : GuaranteeScope) (g : ResourceGuarantee) : GuaranteeRow :=
  let required := requiredFor s scope g
  let established := establishedFor s scope g
  ⟨scope, g, (resolveDecl s.guarantees scope g).decl,
    projectScopeFields s.guarantees scope g, required, established,
    required && established && !refusedScope s scope g⟩

/-- Each independent limit has both a repository citation and a statement in the report. -/
def boundaries : List (String × String) :=
  [("req~ssr-strict-report-observation-limits-no-part-qualification~1",
    "Passing checks and producing this report qualifies no part."),
   ("req~ssr-strict-report-observation-limits-no-composition-qualification~1",
    "Passing checks and producing this report qualifies no composition."),
   ("req~ssr-strict-report-observation-limits-not-safety-qualification~1",
    "Passing checks and producing this report provides no safety qualification."),
   ("req~ssr-strict-report-observation-limits-not-assessment~1",
    "Passing checks and producing this report provides no assessment."),
   ("req~ssr-strict-report-observation-limits-no-aou-discharge~1",
    "This report discharges no assumption of use."),
   ("req~ssr-strict-report-observation-limits-aou-remain~1",
    "The integrator must validate every applicable assumption of use for the item."),
   ("req~ssr-strict-report-observation-limits-states-not-image-classification~1",
    "Off, Report, Enforce and Locked remain separate from complete-image classification."),
   ("req~ssr-strict-report-observation-limits-states-not-build-profile~1",
    "Off, Report, Enforce and Locked remain separate from Cargo's ASIL build profile."),
   ("req~ssr-strict-report-observation-limits-states-not-assurance-scope~1",
    "Off, Report, Enforce and Locked remain separate from the selected assurance scope."),
   ("req~ssr-strict-report-observation-limits-states-not-qualification~1",
    "Off, Report, Enforce and Locked remain separate from actual qualification."),
   ("req~ssr-strict-report-observation-limits-states-no-stronger-guarantees~1",
    "Off, Report, Enforce and Locked never confer stronger resource guarantees.")]

/-- Every active report, including a group with no attempted members, carries these duties. -/
def basicDuties : List String :=
  ["req~ssr-strict-report-duties-overflow-checks~1",
   "req~ssr-strict-report-duties-stack-sizing~1", "req~ssr-strict-report-observation-limits~1"] ++
    boundaries.map Prod.fst

/-- The meaning of positive credit is part of the report itself. -/
def observationLimits : String :=
  "Only predicates of named checks that executed and passed are established. " ++
  "Skipped, unexecuted and failed checks establish nothing. " ++
  String.intercalate " " (boundaries.map Prod.snd)

/-- Checklist obligations are derived without running policy checks. -/
def checklist (s : Setup) : List String :=
  basicDuties ++
  (if s.multicore then ["req~ssr-strict-report-duties-coherence~1"] else []) ++
  (if s.customPlatform then ["req~ssr-strict-report-duties-custom-platform~1",
     "req~ssr-strict-report-duties-custom-platform-contract-test~1"] else []) ++
  (if (transportLevel s.evidence.level == .c || transportLevel s.evidence.level == .d) then
     ["req~ssr-strict-report-duties-above-asil-b~1",
      "req~ssr-strict-report-duties-above-asil-b-decomposition~1"] else [])

/-- Identity of the prerequisite-dependent graph comparison. -/
def membershipRule := "req~ssr-strict-declared-graph-finding-unadmitted~1"

/-- Direct use validation (roles, selection and known outside status) can run without
enumerating the linked graph. -/
def useRule := "req~ssr-strict-graph-not-by-name~2"

/-- Checks applicable to all setup-observable component selections at a placement. -/
def siteRules : List String :=
  [membershipRule, useRule,
   "req~ssr-strict-declared-graph-finding-forbidden-crate~1",
   "req~ssr-strict-declared-graph-finding-misused-helper~1",
   "req~ssr-strict-declared-graph-finding-helper-out-of-phase~1",
   "req~ssr-strict-declared-graph-finding-adapter-declared-out-of-role~1",
   "req~ssr-strict-declared-graph-finding-adapter-used-out-of-role~1",
   "req~ssr-strict-rule-helper-declaration~1", "req~ssr-strict-rule-adapter-declaration~1"]

/-- Package decisions for a route or a helper with an active package request. -/
def packageRules : List String :=
  ["req~ssr-strict-rule-package-unoffered~1", "req~ssr-strict-rule-package-releaser-missing~1",
   "req~ssr-strict-rule-package-compat-missing~1"]

/-- One applicable rule set per shared route. Preconditions are declaration facts. -/
def routeRules (s : Setup) (r : Route) : List String :=
  ["req~ssr-strict-known-failure-refused~1", "req~ssr-strict-deviation-refused~2",
   "req~ssr-strict-known-failure-scope-no-unproved-exclusion~1"] ++
  (if r.uses.isEmpty then [membershipRule, useRule] else siteRules) ++
  (if (effectiveRoute r s.evidence).owns then ["req~ssr-strict-rule-ending-path~2"] else []) ++
  (if r.budget.isSome then [budgetRule s.mode] else []) ++
  (if transportLevel s.evidence.level != .qm && !isDetector s.routes r.routeId then
    [if s.mode == .report then "req~ssr-qos-neither-asil-reported~2"
     else "req~ssr-qos-neither-asil-refused~2"] else [])

/-- Retain the exact package request, including the absence of a selected revision. -/
def packageTarget (endpoint : Option Nat) (req : PackageRequest) : CheckTarget :=
  ⟨req.1.subject, .package endpoint req.1 req.2⟩

/-- Selection is independent of record availability. Prerequisites are tested after preflight. -/
def packageTargets (s : Setup) : List CheckTarget :=
  (helperRequests s).map (packageTarget none) ++ s.routes.flatMap fun r =>
    if r.assurance.isNone && (citedPackages r).isEmpty then []
    else (routeRequests r).map (packageTarget (some r.key))

/-- Both the setup and endpoint placements compare actual roles to their declarations. -/
def bindingKeys (s : Setup) : List CheckKey :=
  let keys := fun (subject : Subject) (uses : List UseSite) (claimed : Bool) =>
    (uses.filter fun u => bindingApplies s.evidence u claimed).map fun u =>
      ((⟨subject, .binding u⟩, adapterRoleRule) : CheckKey)
  keys .setup s.evidence.uses (s.routes.any Route.claimsAsil) ++
    s.routes.flatMap fun r =>
      keys (.route r.routeId) r.uses (routeClaimsAsil s.routes r.routeId)

/-- Independent execution schedule, computed from declared inputs before any check runs.
Missing graph and member inputs skip the corresponding comparisons only. -/
def plannedKeys (s : Setup) : List CheckKey :=
  let uses := (observedGraph s).uses
  -- Dependencies and helper inventory contribute components, never role declarations.
  let sites := if uses.isEmpty then [membershipRule]
    else if uses.all (·.kind == .component) then [membershipRule, useRule] else siteRules
  let setup :=
    (if s.mode == .locked then ["req~ssr-strict-declared-graph-finding-missing-decl~1",
       "req~ssr-strict-declared-graph-finding-missing-members-strict-build~1"] else []) ++
    (if s.processAsil then ["req~ssr-strict-declared-graph-finding-missing-graph-asil~1",
       "req~ssr-strict-declared-graph-finding-missing-members-asil~1",
       "req~ssr-strict-rule-unwinding~1"] else []) ++
    sites ++
    (if s.routes.isEmpty && s.evidence.uses.any UseSite.serialized then
       ["req~ssr-strict-rule-ending-path~2"] else []) ++
    (if s.customPlatform then ["req~ssr-strict-rule-custom-platform~1"] else [])
  let transport := ["req~ssr-strict-rule-capability-ceiling~1",
    "req~ssr-strict-report-warning-unclassified-transport~1",
    "req~ssr-strict-report-warning-no-restart-path~1",
    "req~ssr-strict-report-warnings~1", "req~ssr-strict-report-warning-early-clock~2"]
  if s.mode == .off then [] else
    (s.routes.flatMap fun r =>
      (routeRules s r).map (Prod.mk (CheckTarget.route r.routeId))).eraseDups ++
      setup.map (Prod.mk CheckTarget.setup) ++ transport.map (Prod.mk CheckTarget.transport) ++
      bindingKeys s ++ ((packageTargets s).flatMap fun t => packageRules.map (Prod.mk t)) ++
      (admissionPlan s).map Prod.fst ++ (requiredChecks s).flatMap fun k =>
        scopeRules.map (Prod.mk (CheckTarget.mk k.1.subject (.resource k.1 k.2)))

/-- Comparing linked members requires both lists. Comparing a route's own sources
requires the graph alone and must run even on a missing inventory. -/
def readyFor (e : Evidence) (k : CheckKey) : Bool :=
  k.2 != membershipRule || (if k.1 == .setup then e.compareMembers else e.graph.isSome)

/-- Each credential check sees only the actual request of this invocation. -/
def packageInputs (s : Setup) (t : CheckTarget) : List PackageRequest :=
  if !(packageTargets s).contains t then [] else
    match t.input with
    | .package _ sc req => [(sc, req)]
    | _ => []

/-- A missing prerequisite skips this invocation, independently of its peers. -/
def packageReady (s : Setup) (k : CheckKey) : Bool :=
  if !(packageRules.contains k.2) then true else
    let inputs := packageInputs s k.1
    !inputs.isEmpty && ((k.2 == "req~ssr-strict-rule-package-unoffered~1" &&
      (k.1.subject != .setup || inputs.all (·.2.isSome))) ||
      inputs.all fun req => req.2.any fun (id, rev) =>
        match resolvePackage s.evidence id rev with
        | .unique _ => k.1.subject != .setup || helperRecord s req
        | _ => false)

/-- A clean comparison requires the declaration. An independently observable violation
still records a failed check through its finding (`req~ssr-strict-report-skipped-checks~1`). -/
def bindingReady (t : CheckTarget) : Bool :=
  match t.input with
  | .binding u => u.declaredRole.isSome
  | _ => true

/-- Each successful execution requires its own inputs. -/
def executed (s : Setup) (k : CheckKey) : Bool :=
  readyFor s.evidence k && (packageReady s k && (bindingReady k.1 &&
    (admissionPlan s).all fun task => task.1 != k || task.2.1 ()))

/-- Each ready invocation is recorded even if a peer cannot run. Under a strict-build lock
conflict the deployment-selected state is refused before entry, so no planned check executes and
none can claim a pass; each stays named as unrun and only the lock finding's failed row is
recorded (`req~ssr-strict-lock-deployment-data-refused~1`,
`req~ssr-strict-report-skipped-checks~1`). -/
def checkKeys (s : Setup) : List CheckKey :=
  if strictLockConflict s then [] else
  ((plannedKeys s).filter (executed s)).eraseDups

/-- Match the exact consumer scope used at trigger generation. -/
def Setup.claimedAt (s : Setup) : Subject → Bool
  | .route id => routeClaimsAsil s.routes id
  | .setup => s.routes.any Route.claimsAsil
  | .transport => false

/-- An unadmitted use can be observed independently of a skipped comparison. Keep the
classification SID on the finding, linking it to the runnable use check. -/
def findingKey (s : Setup) (f : Finding) : CheckKey :=
  let e := s.evidence
  let key : CheckKey := (⟨f.subject, f.input⟩, f.rule)
  if f.rule == membershipRule && f.site.any (fun u => invalidUse e u (s.claimedAt f.subject))
    then (⟨f.subject, .whole⟩, useRule)
  else if readyFor e key then key else (⟨f.subject, .whole⟩, useRule)

/-- A finding is also evidence of execution. Merge by identity with clean scheduled checks. -/
def recordedKeys (s : Setup) : List CheckKey :=
  (checkKeys s ++ (allFindings s).map (findingKey s)).eraseDups

/-- Never label the same invocation both failed and skipped. -/
def skippedKeys (s : Setup) : List CheckKey :=
  let done := recordedKeys s
  ((plannedKeys s).filter fun k => !done.contains k).eraseDups

/-- If a role violation also fails an executed membership comparison, it defeats positive
credit on both predicates. Store the finding once and link both outcomes to it. -/
def checkEmitted (s : Setup) (f : Finding) (key : CheckKey) : Bool :=
  let e := s.evidence
  findingKey s f == key || (key == (⟨f.subject, .whole⟩, membershipRule) &&
    f.rule == membershipRule && readyFor e key &&
    f.site.any fun u => (e.graph.any fun parts => u.part ∉ parts) ||
      e.members.any fun parts => u.part ∉ parts)

/-- Link a status to exactly the findings of the same invocation. -/
def checkRow (s : Setup) (fs : List Finding) (key : CheckKey) : CheckRow :=
  let emitted := fs.filter fun f => checkEmitted s f key
  ⟨key, if emitted.isEmpty then .passed else .failed, emitted⟩

/-- Repository snapshot lookup. The sealed SID supplies the revision for an unlisted draft.
No deployment adoption list is consulted. -/
def statusAt (repository : String) (statuses : List ItemStatus) (sid : String) : ItemStatus :=
  let revision := ((sid.splitOn "~").getLast?.bind String.toNat?).getD 0
  let matching := statuses.filter fun x =>
    x.repository == repository && x.sid == sid && x.revision == revision
  match matching.eraseDups with
  | [row] => { row with adoption := some (row.adoption.getD "Draft") }
  | _ => ⟨repository, sid, revision, some "Draft"⟩

/-- Reported adoption status word: a missing or blank record states no adoption and is reported
as Draft (`req~ssr-strict-report-status-words-adoption~1`). -/
def adoptionWord : Option String → String
  | some w => if nonBlank w then w else "Draft"
  | none => "Draft"

/-- Strict revision of a cited item identifier: exactly three tilde-separated segments (kind,
name, revision), both name segments non-blank and the revision a positive decimal number.
Anything else is malformed. -/
def sidRevision? (sid : String) : Option Nat :=
  match sid.splitOn "~" with
  | [kind, name, rev] =>
    if nonBlank kind && nonBlank name then (rev.toNat?).filter fun n => decide (0 < n) else none
  | _ => none

/-- Use `statusAt` for the report row and supply a nonblank adoption word
when the lookup returns no word or a blank one
(`req~ssr-strict-report-status-words-adoption~1`). Revision lookup and contradictory-record
handling are those of `statusAt`. -/
def statusAtReported (repository : String) (statuses : List ItemStatus) (sid : String) :
    ItemStatus :=
  let row := statusAt repository statuses sid
  { row with adoption := some (adoptionWord row.adoption) }

/-- Named refusal of a status lookup. -/
inductive StatusError where
  /-- The cited identifier has no strict three-segment form with a positive revision. -/
  | malformedSid (sid : String)
  deriving DecidableEq

/-- Checked status lookup: a malformed cited identifier is refused by name instead of being given
revision `0`; otherwise the row is `statusAtReported`. -/
def statusAtChecked (repository : String) (statuses : List ItemStatus) (sid : String) :
    Except StatusError ItemStatus :=
  match sidRevision? sid with
  | none => .error (.malformedSid sid)
  | some _ => .ok (statusAtReported repository statuses sid)

/-- Every cited decision, served requirement and checklist item gets a status row. -/
def itemRows (s : Setup) (fs : List Finding) : List ItemStatus :=
  ((checkKeys s ++ skippedKeys s).map Prod.snd ++ checklist s ++
    fs.flatMap (fun f => (findingKey s f).2 :: f.requirements)).eraseDups.map
    (statusAtReported s.repository s.statuses)

/-- Checks skipped for a missing prerequisite, stated from the setup inputs alone
(`req~ssr-strict-report-skipped-checks~1`). -/
def expectedSkipped (e : Evidence) : List Skipped :=
  (if e.graph.isNone then [Skipped.graphMembership] else []) ++
    (if e.members.isNone then [Skipped.buildEnumeration] else [])

/-- Independent credit and coverage conditions. A failed prerequisite rules out execution,
including a purported clean row, even if a schedule erroneously lists it. Conversely, a
resolved use requires an executed setup row even if membership cannot run or the schedule
omits the check (`req~ssr-strict-report-ran-check-findings~1`). -/
def CheckCoverage (s : Setup) (r : Report) : Prop :=
  (∀ k ∈ plannedKeys s, k ∈ r.checks.map CheckRow.key ∨ k ∈ r.unrun) ∧
  (∀ c ∈ r.checks, c.outcome = .passed →
    c.key ∈ plannedKeys s ∧ executed s c.key ∧ c.findings = []) ∧
  (∀ c ∈ r.checks, c.outcome = .passed →
    ∀ u, c.key.1.input = .binding u → u.declaredRole.isSome) ∧
  (∀ c ∈ r.checks, c.key ∉ r.unrun ∧
    (c.key.2 = membershipRule → s.evidence.graph.isSome ∧
      (c.key.1 = .setup → s.evidence.members.isSome))) ∧
  (∀ f ∈ r.findings, ∃ c ∈ r.checks, c.key = findingKey s f ∧
    f ∈ c.findings ∧ c.outcome = .failed) ∧
  (s.mode ≠ .off → s.evidence.graph = none → (.setup, membershipRule) ∈ r.unrun) ∧
  (s.mode ≠ .off → strictLockConflict s = false → (observedGraph s).uses ≠ [] →
    (CheckTarget.setup, useRule) ∈ r.checks.map CheckRow.key) ∧
  "req~ssr-strict-report-observation-limits~1" ∈ r.duties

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
  r.scopes = s.routes.map (fun rt =>
    ⟨rt.routeId, rt.assurance, rt.assessed, !admittedAssurance s rt.routeId⟩) ∧
  r.guarantees.map (fun row => (row.scope, row.guarantee)) =
    (guaranteeScopes s).flatMap (fun sc => ResourceGuarantee.all.map fun g => (sc, g)) ∧
  (∀ row ∈ r.guarantees,
    row.declared = (resolveDecl s.guarantees row.scope row.guarantee).decl ∧
    row.fields = projectScopeFields s.guarantees row.scope row.guarantee ∧
    row.required = requiredFor s row.scope row.guarantee ∧
    row.established = establishedFor s row.scope row.guarantee ∧
    row.admitted = (row.required && row.established &&
      !refusedScope s row.scope row.guarantee)) ∧
  r.classes = (combinations s).map (classifyCombination s.evidence) ∧
  r.coexistence = (if s.processAsil then some (qmPresent s.evidence) else none) ∧
  r.items = itemRows s (allFindings s) ∧
  r.findings = allFindings s ∧ r.refusals = setupErrors s ∧ r.builds = buildsFor s ∧
  r.records = s.evidence.issues ∧ r.acknowledgements = ackRows s.resolvedRoutes s.evidence ∧
  r.failures = failureRows s.resolvedRoutes s.evidence ∧
  r.deviations = deviationRows s.resolvedRoutes s.evidence ∧
  r.claims = (buildsFor s).flatMap (claimRows (refusedRoute (setupErrors s))) ∧
  r.endingPaths = s.routes.map (fun rt => (rt.routeId, (effectiveRoute rt s.evidence).endingPath)) ∧
  r.processUnassessed = processUnassessed s ∧
  r.checks.map CheckRow.key = recordedKeys s ∧
  (∀ c ∈ r.checks, c.findings = r.findings.filter (fun f => checkEmitted s f c.key) ∧
    c.outcome = if c.findings.isEmpty then .passed else .failed) ∧
  r.dependencies = (helperEdges s).map (dependencyRow s) ∧
  r.unrun = skippedKeys s ∧ r.observation = observationLimits ∧
  r.duties = checklist s ∧ "req~ssr-strict-report-duties-overflow-checks~1" ∈ r.duties ∧
  "req~ssr-strict-report-duties-stack-sizing~1" ∈ r.duties ∧ CheckCoverage s r

/-- Complete logical content for an active mode. -/
def reportFor (s : Setup) : Report :=
  let builds := buildsFor s
  let skipped := expectedSkipped s.evidence
  { packages := s.evidence.packages, records := s.evidence.issues,
    deviations := deviationRows s.resolvedRoutes s.evidence,
    builds, claims := builds.flatMap (claimRows (refusedRoute (setupErrors s))), skipped,
    duplicateIssues := !uniqueIssues s.evidence,
    findings := allFindings s,
    acknowledgements := ackRows s.resolvedRoutes s.evidence,
    failures := failureRows s.resolvedRoutes s.evidence,
    refusals := setupErrors s, provider := s.provider
    scopes := s.routes.map (scopeRow s)
    processUnassessed := processUnassessed s
    checks := (recordedKeys s).map (checkRow s (allFindings s))
    dependencies := (helperEdges s).map (dependencyRow s)
    unrun := skippedKeys s, observation := observationLimits
    duties := checklist s
    guarantees := (guaranteeScopes s).flatMap fun sc =>
      ResourceGuarantee.all.map (guaranteeRow s sc)
    classes := (combinations s).map (classifyCombination s.evidence)
    coexistence := if s.processAsil then some (qmPresent s.evidence) else none
    items := itemRows s (allFindings s)
    endingPaths := s.routes.map fun rt => (rt.routeId, (effectiveRoute rt s.evidence).endingPath) }

/-- Worst-case transition findings, from setup data alone. -/
def transitionBound (e : Evidence) : Nat :=
  10 + 9 * ((e.members.getD []).length + e.uses.length)

/-- Worst-case active findings, from setup data alone, before any check runs. -/
def findingBound (s : Setup) : Nat :=
  (s.routes.map fun r =>
      s.evidence.issues.length + 9 * r.uses.length + r.sources.length +
        3 * (citedPackages r).length + 5).sum +
    (transitionBound (observedGraph s) +
      (2 * (requiredChecks s).length + (3 * (helperRequests s).length +
        (admissionPlan s).length + 1))) +
    (if s.customPlatform && s.mode != .off then 1 else 0) +
    if strictLockConflict s then 1 else 0

/-- Capacity preflight: the complete-report capacity `C` required for this setup
configuration, computed from setup data alone before any route-build or transition policy check
runs. It covers every section, finding, named refusal, prerequisite skip and refusal path,
enumerating the deduplicated `guaranteeScopes` union in both row and refusal terms. The
strict-lock row is charged whenever the setup carries the lock or runs the `Locked` state, which
only a locked image offers, so a setup whose lock flag drifted from its image is sized exactly
like the image-bound setup (`req~ssr-strict-lock~1`). -/
def requiredCapacity (s : Setup) : Nat :=
  let routes := s.routes.length
  let issues := s.evidence.issues.length
  let gScopes := (guaranteeScopes s).length
  6 + (helperEdges s).length +
    s.evidence.packages.length + (combinations s).length + issues + 4 * gScopes +
    2 * (2 * (plannedKeys s).length + (checklist s).length) +
    7 * findingBound s +
    (2 * issues + s.evidence.acks.length) * (1 + routes) + 7 * routes +
    (3 * routes * routes + 4 + (if s.locked || s.mode == .locked then 1 else 0) + 5 * routes +
      findingBound s +
      4 * gScopes + (helperRequests s).length)

/-- Refusal-path dispositions completed when `errors` is non-empty, or empty on admission
(`req~ssr-init-one-disposition~2`, `req~ssr-init-disposition-happens~1`,
`req~ssr-init-refusal-returned-after-dispositions~1`). -/
def refusalDispositions (s : Setup) (errors : List (Subject × Cause)) :
    List DispositionRecord :=
  if errors.isEmpty then [] else disposeOwned s.ownedResources

/-- Off runs only core checks (including strict-build lock refusal, with zero builds on a
strict-lock conflict, as in every mode through `buildsFor`) and emits no report. In active modes
the capacity preflight runs first: a shortage fails setup immediately with a distinct storage
failure, running zero checks and leaving no builds and no report. Otherwise the run writes the
one complete report into caller storage, even when setup ends in a refusal. On any refusal,
every resource still owned by setup receives its pre-established failure disposition
synchronously before returning (`req~ssr-strict-lock-deployment-data-refused~1`,
`req~ssr-init-one-disposition~2`, `req~ssr-init-refusal-returned-after-dispositions~1`). -/
def prepare (s : Setup) : Attempt :=
  if s.mode = .off then
    let errs := setupErrors s
    { builds := if strictLockConflict s then [] else buildsFor s,
      errors := errs, report := none, stored := none,
      dispositions := refusalDispositions s errs }
  else if s.capacity < requiredCapacity s then
    let errs := [(.setup, .storage)]
    { builds := [], errors := errs, report := none, stored := none,
      dispositions := refusalDispositions s errs }
  else
    let errs := setupErrors s
    { builds := buildsFor s, errors := errs,
      report := some (reportFor s), stored := some (reportFor s),
      dispositions := refusalDispositions s errs }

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

/-- Configuration setter to change when a startup refusal is caused by setup configuration
(`req~ssr-mode-init-failure-names-setter~1`). -/
inductive InitSetter where
  /-- Caller-provided report storage capacity (`req~ssr-strict-report-capacity-shortage-refused~1`).
  -/
  | reportCapacity
  /-- Clock provider selection and contract configuration. -/
  | clockProvider
  /-- Queue depth declaration on the named route. -/
  | queueDepth
  /-- Deadline, timing, or `event_only()` declaration on the named route. -/
  | timing
  /-- Shared route QoS setting (`reliability`, `overflow`, or `history`). -/
  | sharedSetting (setting : Shared)
  /-- Requested QoS capability settings on the named route. -/
  | capability
  /-- Specific differing `QoS` capability settings on the named route across all seven `QoS`
  fields (`req~ssr-mode-entry-refusal-names-setting~1`,
  `req~ssr-mode-init-failure-names-setter~1`). -/
  | qosSettings (settings : List QoSSetting)
  /-- Endpoint key uniqueness / normalization. -/
  | endpointKey
  /-- Independent serialized ending path declaration. -/
  | endingPath
  /-- Serialized adapter role or binding selection. -/
  | adapterSelection
  /-- Composition package selection for a helper. -/
  | packageChoice
  /-- Requested assurance scope or claim support evidence. -/
  | claimSupport
  /-- Required resource guarantee declaration or evidence. -/
  | guarantee
  /-- Strict-mode policy configuration identified by the finding's rule. -/
  | policy (rule : String)
  deriving DecidableEq

/-- Explicit non-setter diagnosis for non-configuration and lifecycle startup refusals
(`req~ssr-mode-init-failure-names-setter~1`). -/
inductive NonSetterDiagnosis where
  /-- Physical placement into transport storage failed after capacity preflight. -/
  | placementFailed
  /-- Time provider failed to supply a readable wall-clock observation. -/
  | clockUnreadable
  /-- Time provider unavailable or exhausted (explicit non-setter diagnosis). -/
  | providerUnavailable
  /-- Initialization handle was already consumed. -/
  | handleConsumed
  /-- Action is invalid for the current lifecycle phase. -/
  | invalidPhase
  /-- Instance has been stopped by supervisor observation. -/
  | instanceStopped
  deriving DecidableEq

/-- Applicable configuration setter or explicit non-setter diagnosis for a startup refusal
(`req~ssr-mode-init-failure-names-setter~1`). -/
inductive InitDiagnosis where
  /-- Configuration setter to adjust. -/
  | setter (target : InitSetter)
  /-- Explicit non-setter diagnosis for a placement, clock, or lifecycle condition. -/
  | nonSetter (reason : NonSetterDiagnosis)
  deriving DecidableEq

/-- Diagnostic returned by `advance` on a refused transition or backstop error: preserves the
failing subject (naming the route where there is one, and separating setup report-capacity
shortage from transport physical placement), the exact refusal cause, the failing clock provider
identity where applicable, the applicable setter or explicit non-setter diagnosis, and the
completed refusal-path dispositions for every resource still owned by the refused setup
(`req~ssr-mode-init-failure-names-cause~1`, `req~ssr-mode-init-failure-names-route~1`,
`req~ssr-mode-init-failure-names-setter~1`, `req~ssr-strict-report-capacity-shortage-refused~1`,
`req~ssr-init-one-disposition~2`, `req~ssr-init-refusal-returned-after-dispositions~1`). -/
structure AdvanceError where
  /-- Failing subject (route, setup preflight/config, or transport). -/
  subject : Subject
  /-- Exact refusal cause. -/
  cause : Cause
  /-- Clock provider identity when the refusal concerns the setup's clock/time provider. -/
  provider : Option Nat := none
  /-- Applicable configuration setter or explicit non-setter diagnosis. -/
  diagnosis : InitDiagnosis
  /-- Completed synchronous refusal-path dispositions for resources owned by the refused setup
  (empty on pre-transfer stale-handle or runtime/stopped backstop refusals). -/
  dispositions : List DispositionRecord := []
  deriving DecidableEq

/-- Applicable configuration setter or explicit non-setter diagnosis for a `(subject, cause)`
refusal (`req~ssr-mode-init-failure-names-setter~1`,
`req~ssr-strict-report-capacity-shortage-refused~1`). -/
def initDiagnosis (subject : Subject) (cause : Cause) : InitDiagnosis :=
  match cause with
  | .storage =>
    match subject with
    | .setup => .setter .reportCapacity
    | .route _ | .transport => .nonSetter .placementFailed
  | .clocks _ .nonSetter => .nonSetter .clockUnreadable
  | .clocks _ .providerSetter => .setter .clockProvider
  | .providerFailed _ .providerSetter => .setter .clockProvider
  | .providerFailed _ .nonSetter => .nonSetter .providerUnavailable
  | .depth => .setter .queueDepth
  | .deadline _ | .deadlineAndEventOnly _ _ _ | .timing _ | .detectorDeadline _ _ =>
    .setter .timing
  | .conflict sh => .setter (.sharedSetting sh)
  | .capability => .setter .capability
  | .qosMismatch settings => .setter (.qosSettings settings)
  | .duplicateKey => .setter .endpointKey
  | .endingPath _ _ => .setter .endingPath
  | .unboundAdapter _ => .setter .adapterSelection
  | .packageChoice _ _ => .setter .packageChoice
  | .scope _ | .recovery _ | .throughput _ | .unestablished _ _ => .setter .claimSupport
  | .guarantee _ _ _ => .setter .guarantee
  | .policy f => .setter (.policy f.rule)
  | .consumed => .nonSetter .handleConsumed
  | .runtime => .nonSetter .invalidPhase
  | .stopped => .nonSetter .instanceStopped

/-- Classify a startup refusal `(subject, cause)` with its provider identity (for clock and
provider failures), applicable setter or explicit non-setter diagnosis, and completed
refusal-path dispositions (`req~ssr-mode-init-failure-names-cause~1`,
`req~ssr-mode-init-failure-names-route~1`, `req~ssr-mode-init-failure-names-setter~1`,
`req~ssr-strict-report-capacity-shortage-refused~1`, `req~ssr-init-one-disposition~2`). -/
def advanceError (provider : Option Nat) (subject : Subject) (cause : Cause)
    (dispositions : List DispositionRecord := []) : AdvanceError :=
  { subject, cause,
    provider := match cause with
      | .clocks p _ | .providerFailed p _ => some p
      | _ => provider.bind fun _ => none,
    diagnosis := initDiagnosis subject cause,
    dispositions }

/-- Backstop errors preserve state. Every fresh attempt recomputes its decisions, preserves
the failing subject, cause, clock provider identity (when applicable), and setter or explicit
non-setter diagnosis, and on a refused entry completes every pre-established disposition for
setup-owned resources before returning (`req~ssr-mode-init-failure-consumes-value~1`,
`req~ssr-mode-init-failure-names-cause~1`, `req~ssr-mode-init-failure-names-route~1`,
`req~ssr-mode-init-failure-names-setter~1`, `req~ssr-strict-report-capacity-shortage-refused~1`,
`req~ssr-init-one-disposition~2`, `req~ssr-init-refusal-returned-after-dispositions~1`). -/
def advance (phase : Phase) (action : Action) : Phase × Option AdvanceError :=
  match phase, action with
  | .init next, .enter token s =>
    if token ≠ next then (phase, some (advanceError none .setup .consumed))
    else
      let prep := prepare s
      match prep.errors with
      | [] => (.running s.routes, none)
      | (sub, cause) :: _ =>
        (.init (next + 1), some (advanceError (some s.provider) sub cause prep.dispositions))
  | .init _, _ => (phase, some (advanceError none .transport .runtime))
  | .running _, .enter .. => (phase, some (advanceError none .transport .runtime))
  | .running rs, .stop => (.safeStop rs, none)
  | .running _, .traffic => (phase, none)
  | .safeStop _, _ => (phase, some (advanceError none .transport .stopped))

/-- A live setup in the ordered group call. A failed attempt returns to initialization. -/
structure GroupMember where
  /-- Unique application setup identity. -/
  id : Nat
  /-- Current initialization handle. -/
  next : Nat
  /-- Handle submitted for entry. -/
  token : Nat
  /-- Individual setup with its reserved slice of report storage. -/
  setup : Setup
  deriving DecidableEq

/-- Bounded inventory of initially live unentered setups, partitioned by participation.
Already ended or running setups cannot be survivors. No memory filter is applied. -/
structure GroupCall where
  /-- Shared policy across all members. -/
  mode : Mode
  /-- Setups to attempt in order. -/
  members : List GroupMember
  /-- All other live unentered setup identities, including those on untouched memories. -/
  omitted : List Nat
  /-- Total application storage for all member reports and finalization. -/
  capacity : Nat
  /-- Repository snapshot for finalization, independent of member order and participation. -/
  repository : String
  /-- Status words for the finalization snapshot. -/
  statuses : List ItemStatus
  deriving DecidableEq

/-- The complete inventory, including every member even on partial returns. -/
def GroupCall.inventory (g : GroupCall) : List Nat := g.members.map GroupMember.id ++ g.omitted

/-- Individual immutable result. Unattempted members retain their original handle. -/
structure GroupOutcome where
  /-- Setup identity. -/
  id : Nat
  /-- Entry was attempted. -/
  attempted : Bool
  /-- Return phase. -/
  phase : Phase
  /-- All individual causes, including failures distinct from finalization. -/
  errors : List (Subject × Cause)
  /-- Complete individual report if checks began. -/
  stored : Option Report
  deriving DecidableEq

/-- Finalization covers every survivor by setup identity. -/
structure GroupReport where
  /-- Complete per-member results including any individual reports. -/
  members : List GroupOutcome
  /-- Group-level checklist independent of whether any member ran. -/
  duties : List String
  /-- Group check and duty citations in the finalization snapshot. -/
  items : List ItemStatus
  /-- What the group report establishes. -/
  observation : String
  /-- One check status for group finalization. -/
  finalCheck : CheckOutcome
  /-- Transition findings by setup identity. -/
  findings : List (Nat × Finding)
  /-- Named enforcing refusals, separate from member errors. -/
  refusals : List (Nat × Cause)
  deriving DecidableEq

/-- Group entry distinguishes a preflight failure from a completed partial result. -/
structure GroupResult where
  /-- Individual phases and errors. -/
  outcomes : List GroupOutcome
  /-- True exactly when the call entered all members and has no strict refusal. -/
  success : Bool
  /-- Distinct failure before any check. -/
  preflight : Option Cause
  /-- Off and preflight failures have no report. -/
  report : Option GroupReport
  deriving DecidableEq

/-- Finalization always cites the survivor check, even for a clean return. -/
def groupCitations : List String := "req~ssr-strict-rule-setup-alive~3" :: basicDuties

/-- Reserve all citations, the checklist, observation limits, one final status, one finding
and one refusal for each potential survivor, regardless of memory overlap. -/
def requiredGroupCapacity (g : GroupCall) : Nat :=
  (g.members.map fun m => 1 + requiredCapacity m.setup).sum + 2 +
    basicDuties.length + groupCitations.length + 2 * g.inventory.length

/-- A group independently carries all boundary statements and binds their citations to
the group repository, even if no member was attempted. -/
def GroupReportObligation (g : GroupCall) (r : GroupReport) : Prop :=
  r.duties = basicDuties ∧ r.observation = observationLimits ∧
    r.items = groupCitations.map (statusAtReported g.repository g.statuses)

/-- Actual total in the same row units as single-setup preflight. -/
def groupRows (r : GroupReport) : Nat :=
  (r.members.map fun o => 1 + ((o.stored.map rows).getD 0)).sum +
    2 + r.duties.length + r.items.length + r.findings.length + r.refusals.length

/-- A member is checked at most once. A stale handle starts no check. -/
def attemptMember (m : GroupMember) : GroupOutcome :=
  if m.token ≠ m.next then ⟨m.id, true, .init m.next, [(.setup, .consumed)], none⟩ else
    let a := prepare m.setup
    let phase := if a.errors.isEmpty then Phase.running m.setup.routes else .init (m.next + 1)
    ⟨m.id, true, phase, a.errors, a.stored⟩

/-- Retain the successful prefix, the failing member and each untouched suffix entry. -/
def runMembers : Bool → List GroupMember → List GroupOutcome
  | _, [] => []
  | proceed, m :: rest =>
    let o := if proceed then attemptMember m else ⟨m.id, false, .init m.next, [], none⟩
    o :: runMembers (proceed && o.errors.isEmpty) rest

/-- Finalize from the return inventory, including live failed and unattempted setups. -/
def survivors (g : GroupCall) (os : List GroupOutcome) : List Nat :=
  g.inventory.filter fun id => !(os.any fun o => o.id == id && match o.phase with
    | .running _ | .safeStop _ => true
    | .init _ => false)

/-- The check is transition-scoped. The containing row names the specific survivor. -/
def survivorFinding : Finding :=
  { subject := .transport, severity := .forbidden, rule := "req~ssr-strict-rule-setup-alive~3",
    fix := "Enter or end this setup before group return" }

/-- Publish once, after all individual outcomes are fixed. -/
def finalizeGroup (g : GroupCall) (os : List GroupOutcome) : GroupResult :=
  let entered := os.all fun o => o.attempted && o.errors.isEmpty
  if g.mode = .off then ⟨os, entered, none, none⟩ else
    let live := survivors g os
    let findings := live.map fun id => (id, survivorFinding)
    let refusals := if g.mode = .report then [] else
      live.map fun id => (id, Cause.policy survivorFinding)
    let status := if live.isEmpty then CheckOutcome.passed else .failed
    ⟨os, entered && refusals.isEmpty, none, some ⟨os, basicDuties,
      groupCitations.map (statusAtReported g.repository g.statuses), observationLimits,
      status, findings, refusals⟩⟩

/-- Check total and member storage before running even the first build. Inconsistent mode
or duplicate identities invalidate the call before dispatch. -/
def enterGroup (g : GroupCall) : GroupResult :=
  if g.mode != .off && (g.capacity < requiredGroupCapacity g ||
      g.members.any fun m => m.setup.capacity < requiredCapacity m.setup) then
    ⟨[], false, some .storage, none⟩
  else if !decide g.inventory.Nodup then ⟨[], false, some .duplicateKey, none⟩
  else if g.members.any (fun m => m.setup.mode != g.mode) then
    ⟨[], false, some .capability, none⟩
  else finalizeGroup g (runMembers true g.members)

/-- Every member of a group call carries the same strict-build lock bit: the members run in one
image, whose lock is immutable (`req~ssr-strict-lock~1`, `req~ssr-strict-default-state-locked~1`).
-/
def GroupCall.lockUniform (g : GroupCall) : Bool :=
  match g.members with
  | [] => true
  | m :: ms => ms.all fun x => x.setup.locked == m.setup.locked

/-- Some member's deployment-selected state conflicts with its strict-build lock
(`req~ssr-strict-lock-deployment-data-refused~1`). -/
def GroupCall.lockConflict (g : GroupCall) : Bool :=
  g.members.any fun m => strictLockConflict m.setup

/-- Strict-lock group preflight wrapped around the governed `enterGroup` (whose source stays
byte-identical): a group whose members disagree on the image lock, or in which any member's
deployment-selected state is refused by its strict-build lock, is refused before any member is
attempted, so no member of such a group can reach `.running` ahead of a lock refusal of a peer
(`req~ssr-strict-lock-deployment-data-refused~1`, `req~ssr-strict-rule-setup-alive~3`). Otherwise
the result is exactly `enterGroup g`. -/
def enterGroupLocked (g : GroupCall) : GroupResult :=
  if !g.lockUniform then ⟨[], false, some .capability, none⟩
  else if g.lockConflict then ⟨[], false, some (.policy strictLockFinding), none⟩
  else enterGroup g

/-- The completed refusal-path dispositions of one attempted member, exactly as its individual
`prepare` executed them: none for a stale handle (no check starts and nothing transfers) or an
admitted member, and every owned resource's disposition on a refused fresh entry
(`req~ssr-init-one-disposition~2`, `req~ssr-init-refusal-returned-after-dispositions~1`). -/
def memberDispositions (m : GroupMember) : List DispositionRecord :=
  if m.token ≠ m.next then [] else (prepare m.setup).dispositions

/-- Group-level disposition ledger, projected next to the governed `GroupOutcome` (which carries
no disposition field and whose source stays byte-identical): one entry per attempted member, keyed
by setup identity. Unattempted members and preflight refusals attempt no setup, consume no handle
and run no check; their setups stay live and are returned untouched to the caller
(`req~ssr-init-one-disposition~2`, `req~ssr-init-refusal-returned-after-dispositions~1`). -/
def groupDispositions (g : GroupCall) (r : GroupResult) : List (Nat × List DispositionRecord) :=
  r.outcomes.filterMap fun o =>
    if o.attempted then
      (g.members.find? fun m => m.id == o.id).map fun m => (o.id, memberDispositions m)
    else none

/-- Group entry with the strict-lock preflight and the per-member disposition ledger
(`req~ssr-strict-lock-deployment-data-refused~1`, `req~ssr-init-one-disposition~2`). -/
def enterGroupDisposed (g : GroupCall) : GroupResult × List (Nat × List DispositionRecord) :=
  let r := enterGroupLocked g
  (r, groupDispositions g r)

/-- A participant (process, partition, core, peer, or DMA engine) belonging to a supervised
memory-sharing reset domain (`req~ssr-mode-ends-with-process~1`,
`aou~seooc-whole-domain-restart~1`). -/
structure DomainParticipant where
  /-- Participant identity inside the reset domain. -/
  id : Nat
  /-- True when the external supervisor has terminated or reset this participant. -/
  terminated : Bool
  deriving DecidableEq

/-- Complete memory-sharing reset domain observed by an external supervisor at instance end
(`req~ssr-mode-one-way~2`, `req~ssr-mode-ends-with-process~1`,
`aou~seooc-supervisor-restart~1`, `aou~seooc-whole-domain-restart~1`). -/
structure ResetDomain where
  /-- Supervised reset-domain identifier. -/
  domainId : Nat
  /-- Ended instance incarnation number. -/
  endedIncarnation : Nat
  /-- Complete transport phase snapshot of the whole reset domain at instance end. -/
  members : List Phase
  /-- All participants sharing the reset domain's memory. -/
  participants : List DomainParticipant
  /-- Every initialization handle the external supervisor recorded as issued in the ended
  instance, both active (`.init`) and historical (consumed by members now running or stopped),
  bounding every prior token independently of the current phase snapshot
  (`req~ssr-mode-fresh-no-reuse-runtime-value~1`). -/
  tokenHistory : List Nat
  deriving DecidableEq

/-- True exactly when every participant in the whole reset domain has terminated
(`req~ssr-mode-ends-with-process~1`, `aou~seooc-whole-domain-restart~1`). -/
def ResetDomain.wholeDomainEnded (d : ResetDomain) : Bool :=
  d.participants.all DomainParticipant.terminated

/-- External-supervisor premise witnessing that the entire memory-sharing reset domain
`domain` (matching `group`) ended its process, partition, or bare-metal firmware instance
with every domain participant terminated, a strictly fresh successor incarnation, and fresh
instance-scoped handles (`req~ssr-mode-one-way~2`, `req~ssr-mode-ends-with-process~1`,
`req~ssr-mode-fresh-no-reuse-runtime-value~1`, `req~ssr-mode-restart~1`,
`aou~seooc-supervisor-restart~1`, `aou~seooc-whole-domain-restart~1`). This is strictly an
external-supervisor environment premise, never an element API check or gated element recovery
operation (`aou~seooc-no-runtime-recovery~1`). -/
structure SupervisorDomainEnd (group : List Phase) where
  /-- Complete reset domain ended by the external supervisor. -/
  domain : ResetDomain
  /-- The restarted group is the entire reset domain, not a subset. -/
  coversWholeDomain : domain.members = group
  /-- Participant identities in the reset-domain inventory are distinct, so a repeated
  participant can never stand in for an omitted one (`aou~seooc-whole-domain-restart~1`). -/
  participantsUnique : (domain.participants.map DomainParticipant.id).Nodup
  /-- The inventory of distinct participants covers at least every transport in the restarted
  group. -/
  coversParticipants : group.length ≤ domain.participants.length
  /-- Every participant in the whole reset domain terminated together. -/
  domainEnded : domain.wholeDomainEnded = true
  /-- Successor instance incarnation strictly advances past the ended instance. -/
  nextIncarnation : Nat
  /-- Strict incarnation monotonicity: old runtime values never cross the instance boundary. -/
  freshIncarnation : domain.endedIncarnation < nextIncarnation
  /-- Fresh instance-scoped starting token for the successor instance's setups. -/
  freshToken : Nat
  /-- The recorded token history contains every live initialization handle in the group. -/
  historyCoversLive : ∀ n, Phase.init n ∈ group → n ∈ domain.tokenHistory
  /-- Every member of the ended instance was issued at least one handle, so the history is never
  empty for a non-empty domain, including one whose members are all running or stopped. -/
  historyPerMember : group.length ≤ domain.tokenHistory.length
  /-- Fresh token strictly exceeds every recorded prior initialization handle, active or
  historical, so a saved `.enter` of the ended instance is refused as consumed after restart. -/
  tokenFresh : ∀ n ∈ domain.tokenHistory, n < freshToken

/-- Apply one element-level `Action` to member `idx` of a supervised group, leaving all other
members unchanged (`req~ssr-mode-one-way~2`). -/
def groupElementStep (group : List Phase) (idx : Nat) (action : Action) : List Phase :=
  match group, idx with
  | [], _ => []
  | p :: ps, 0 => (advance p action).1 :: ps
  | p :: ps, k + 1 => p :: groupElementStep ps k action

/-- External-supervisor whole-domain restart: given external-supervisor evidence
`SupervisorDomainEnd group` that the entire reset domain has terminated and a strictly fresh
successor incarnation with fresh instance-scoped handles has begun, produces fresh
initialization phases for the successor instance (`req~ssr-mode-one-way~2`,
`req~ssr-mode-ends-with-process~1`, `req~ssr-mode-fresh-no-reuse-runtime-value~1`,
`req~ssr-mode-restart~1`, `aou~seooc-whole-domain-restart~1`). Never a premise-free or
element-callable recovery operation. -/
def restartGroup (group : List Phase) (ended : SupervisorDomainEnd group) : List Phase :=
  group.map fun _ => .init ended.freshToken

/-- Fixed settings projection over both runtime and the supervisor's stop observation. -/
def frozen : Phase → Option (List Route)
  | .running rs | .safeStop rs => some rs
  | .init _ => none

/-- Basics startup projection. Runtime entry seals the placement interface. -/
def startupSealed (p : Phase) : Bool := (frozen p).isSome

/-- Deployment facts checked before assuming the strict policy's helper domains. -/
structure StrictWitness where
  /-- One row per required route, with the actual contexts and component versions used. -/
  coverage : List (Nat × List Nat × List Nat)
  /-- Declared routes, independently supplied. -/
  routes : List Nat
  /-- Whole reset group at the supervision boundary. -/
  reset : ResetDomain
  /-- Status citations in the report. -/
  citations : List String
  /-- Finite wait capabilities and configured deadline. -/
  waits : WaitSetup × Nat
  /-- Isolation paths and number of required owner-return slots. -/
  returns : Graph × Nat
  /-- Actual timing and deployment budget, in ticks. -/
  timing : Timing × Budget
  /-- Required and observed indivisible header sizes. -/
  header : Nat × Nat

/-- Refuse incomplete evidence without invoking partial helpers on an empty domain. -/
inductive PolicyIssue where
  /-- Empty or incomplete route contexts and components. -/
  | coverage
  /-- Missing or live reset participants. -/
  | participants
  /-- Unresolvable status revision. -/
  | citation
  /-- Missing finite wait or setup capability. -/
  | wait
  /-- No physical return slot or missing release paths. -/
  | slots
  /-- Unsatisfied time constraints. -/
  | budget
  /-- Mismatched or unsupported framing. -/
  | header
  deriving DecidableEq

/-- Check the independent inventories before readiness is consumed. -/
def strictIssue (w : StrictWitness) : Option PolicyIssue :=
  let d := w.reset
  let (t,b) := w.timing
  let ids := w.coverage.map Prod.fst
  if w.routes.isEmpty || !decide w.routes.Nodup || !decide ids.Nodup ||
      !w.routes.all ids.contains || !ids.all w.routes.contains ||
      w.coverage.any (fun e => e.2.1.isEmpty || e.2.2.isEmpty) then some .coverage
  else if d.members.isEmpty || d.participants.length < d.members.length ||
      !decide (d.participants.map DomainParticipant.id).Nodup || !d.wholeDomainEnded then
    some .participants
  else if w.citations.isEmpty || w.citations.any (fun s => (sidRevision? s).isNone) then
    some .citation
  else if w.waits.2 = 0 ∨ t.clock.maxDuration < w.waits.2 ∨
      admitWait w.waits.1 w.waits.2 = none then some .wait
  else if w.returns.2 = 0 ∨ ¬coversSlots w.returns.1 w.returns.2 then some .slots
  else if (deadlineError t).isSome || !reactionFits t b || b.ftti > t.clock.maxDuration then
    some .budget
  else if w.header.1 ≠ 72 ∨ w.header.2 ≠ w.header.1 then some .header
  else none

end UPProtocol.Safety
