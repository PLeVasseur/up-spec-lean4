import UPProtocol.Spec.Safety.Timing
import UPProtocol.Spec.Safety.PendingCleanup

/-!
# Four-state policy and route admission

## Main definitions
`Route`, `Evidence`, `inspectRoute`, `buildRoute` and `transition`.

## Main theorems
See `Thm.Safety.StrictMode` for refusal precedence and reachable subjects.

## up-spec References
* safety/elements/up-rust/strict-mode/declared-graph-admitted.adoc
  `req~ssr-strict-declared-graph-admit-asil-helper~2`,
  `req~ssr-strict-declared-graph-admit-route-wires~1`,
  `req~ssr-strict-declared-graph-setup-observe-built-parts~1`
* safety/elements/up-rust/strict-mode/declared-graph-findings.adoc
  `req~ssr-strict-graph-not-by-name~2`,
  `req~ssr-strict-declared-graph-finding-unadmitted~1`
* safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc
  `req~ssr-qos-consistent-declarations~2`, `req~ssr-qos-consistent-overflow~2`,
  `req~ssr-qos-consistent-history~2`, `req~ssr-qos-endpoint-settings-not-refused~1`
* safety/elements/up-rust/strict-mode/states.adoc `req~ssr-strict-states~1`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc `req~ssr-strict-init-only~1`
* safety/elements/up-rust/strict-mode/acknowledgements-and-deviations.adoc
  `req~ssr-strict-known-failure-scope~1`,
  `req~ssr-strict-known-failure-scope-no-unproved-exclusion~1`, `req~ssr-strict-ack-revision~1`,
  `req~ssr-strict-ack-names-identifier~1`, `req~ssr-strict-ack-scope-bound~1`,
  `req~ssr-strict-deviation-refused~2`
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc `req~ssr-strict-report~2`,
  `req~ssr-strict-report-ack-freshness~3`, `req~ssr-strict-report-ack-target-resolution~1`,
  `req~ssr-strict-report-ack-deviation-id~2`, `req~ssr-strict-report-ack-deviation-revision~2`,
  `req~ssr-strict-report-ack-route-reach~2`, `req~ssr-strict-report-reached-deviation-ack-state~2`,
  `req~ssr-strict-report-findings-requirement-ids~1`
* safety/elements/up-rust/strict-mode/enforce-authority-and-report-state.adoc
  `req~ssr-strict-rule-package-unoffered~1`, `req~ssr-strict-rule-package-releaser-missing~1`,
  `req~ssr-strict-rule-package-compat-missing~1`
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~3`,
  `req~ssr-package-compatibility-evidence~1`, `req~ssr-package-compatibility-coverage~1`,
  `req~ssr-package-compatibility-contexts~1`
* safety/elements/up-rust/strict-mode/report-routes-and-deployment.adoc
  `req~ssr-strict-report-routes-ending-paths~2`
* safety/requirements/up-rust/up-l1/runtime/synchronous-traffic-and-qos-declarations.adoc
  `req~ssr-qos-deadline-and-event-only~2`, `req~ssr-qos-deadline-event-only-route-named~1`,
  `req~ssr-qos-deadline-event-only-setting-named~1`,
  `req~ssr-qos-neither-asil-refusal-forbidden~1`,
  `req~ssr-qos-neither-asil-refusal-names-endpoint~1`,
  `req~ssr-qos-neither-asil-finding-names-endpoint~1`, `req~ssr-qos-detector-deadline~2`,
  `req~ssr-qos-detector-no-deadline-refused~2`, `req~ssr-qos-detector-event-only-names-endpoint~1`,
  `req~ssr-qos-detector-no-deadline-names-endpoint~1`,
  `req~ssr-qos-neither-asil-refused~2`,
  `req~ssr-qos-neither-asil-reported~2`
* safety/requirements/up-rust/up-l1/runtime/qos-timing-and-overflow.adoc
  `req~ssr-claim-unestablished-refused~1`, `req~ssr-detection-bound-refused~2`,
  `req~ssr-claim-admitted-on-evidence~1`, `req~ssr-detection-bound-reported~2`,
  `req~ssr-detection-bound-finding-names-endpoint~2`
* basics/resources/resource-guarantees.adoc `def~sdk-guarantee-scope-status~3`
* safety/requirements/up-rust/basics/resources/heap-invariants-and-guarantees.adoc
  `req~ssr-guarantee-ambiguous-refused~1`, `req~ssr-guarantee-ambiguous-scope-refused~1`
* safety/elements/up-rust/strict-mode/enforce-admissions-and-conflicts.adoc
  `req~ssr-strict-rule-ending-path~2`
* safety/elements/up-rust/strict-mode/enforce-capability-and-selections.adoc
  `req~ssr-strict-rule-adapter-role~2`
* safety/elements/up-rust/strict-mode/enforce-universal-checks.adoc
  `req~ssr-strict-rules-declared-graph-ending-path~3`
* safety/elements/up-rust/strict-mode/severities-and-refusals.adoc
  `req~ssr-strict-enforce-refuses~1`
* safety/requirements/up-rust/up-l1/integrity/integrity-levels-and-views.adoc
  `req~ssr-integrity-declared-qm-default~1`,
  `req~ssr-integrity-route-level~1`
* safety/elements/up-rust/strict-mode/report-duties-and-warnings.adoc
  `req~ssr-strict-report-warnings~1`
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc
  `req~ssr-mode-entry-route-refused~1`,
  `req~ssr-mode-entry-refusal-names-route~1`,
  `req~ssr-mode-entry-refusal-names-setting~1`,
  `req~ssr-mode-entry-clock-unreadable-refused~1`,
  `req~ssr-mode-entry-clock-unreadable-error~1`,
  `req~ssr-mode-entry-provider-failed-refused~1`,
  `req~ssr-mode-entry-provider-failed-error~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-init-failure-names-setter~1`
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
  /-- Known earlier, superseded revisions of this exact source and deviation
  (`req~ssr-strict-report-ack-freshness~3`). -/
  superseded : List Nat := []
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
  /-- Optional explicit supplied revisions, verbatim, each `none` where the record omits it
  (`req~ssr-strict-report-ack-deviation-revision~2`). `none` = one revision `[some revision]`
  per supplied identifier. -/
  suppliedRevisions : Option (List (Option Nat)) := none
  deriving DecidableEq

/-- The deviation identifiers the record supplies, verbatim (`[]` = the explicit `missing`
marker of `req~ssr-strict-report-ack-deviation-id~2`). -/
def Ack.ids (a : Ack) : List (Option Source × Nat) :=
  a.suppliedIds.getD [(some a.source, a.id)]

/-- The revisions the record supplies, verbatim, each paired by position with its identifier. -/
def Ack.revisions (a : Ack) : List (Option Nat) :=
  a.suppliedRevisions.getD (a.ids.map fun _ => some a.revision)

/-- The one revision of a single-deviation record, or none when it is missing or bundled. -/
def Ack.singleRevision (a : Ack) : Option Nat :=
  match a.revisions with
  | [some r] => some r
  | _ => none

/-- The one supplied identifier of a single-deviation record (`req~ssr-strict-ack-revision~1`). -/
def Ack.single (a : Ack) : Option (Option Source × Nat) :=
  match a.ids with
  | [x] => some x
  | _ => none

/-- A provenance or evidence name is present only when it contains at least one
non-whitespace character: the empty string and whitespace-only strings (spaces, tabs, line
breaks) name nothing (`req~ssr-strict-rule-custom-platform~1`,
`aou~seooc-custom-evidence-named~1`, `req~ssr-strict-rule-package-releaser-missing~1`). -/
def nonBlank (s : String) : Bool :=
  s.toList.any fun c => !c.isWhitespace

/-- Provenance values: reference, approver and date are all present, each naming at least one
non-whitespace character (`nonBlank`). -/
def Ack.complete (a : Ack) : Bool :=
  nonBlank a.reference && nonBlank a.approver && nonBlank a.date

/-- A supplied `(source?, id)` entry names the issue: by identifier, never by type, and within
the stated source when qualified (`req~ssr-strict-ack-names-identifier~1`). -/
def entryNames (x : Option Source × Nat) (i : Issue) : Bool :=
  x.2 == i.id && x.1.all fun s => decide (s = i.source)

/-- Incomplete, stale, bundled, identifier-less, revision-less or unrelated records cannot
discharge a deviation (`req~ssr-strict-ack-revision~1`, `req~ssr-strict-ack-scope-bound~1`).
Only the supplied entry is used; the record's default source and identifier are never a fallback
for an explicitly missing or bundled identifier. -/
def current (i : Issue) (a : Ack) : Bool :=
  !i.failure && a.single.any (entryNames · i) && a.singleRevision == some i.revision &&
    a.complete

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
  /-- Explicit `event_only` declaration; omission defaults to `false` so deadline-bearing
  declarations never silently carry `event_only()` (`req~ssr-qos-deadline-and-event-only~2`,
  `req~ssr-qos-neither-asil-refusal-forbidden~1`). -/
  eventOnly : Bool := false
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
  /-- Reaction budget in this endpoint's ticks, or nanoseconds without a timing clock. -/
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
  /-- Work through selected helpers. Package identities affect issue reach but are not
  physical components of the route's compatibility statement. -/
  dependencies : List Source := []
  /-- Whether this route is a detector route of the E2E wire. -/
  detector : Bool := false
  /-- Whether the serialized route admits owned values. Omission is conservative. -/
  ownedValues : Bool := true
  /-- Independent setup and reporting declarations. -/
  endingSources : EndingPathSources := ⟨none, none⟩
  /-- Work origin for the exact declared path. Service readiness alone is insufficient. -/
  endingContext : Option (Nat × ExecContext) := none
  /-- Actual runnable execution contexts for this route
  (`req~ssr-package-compatibility-contexts~1`,
  `req~ssr-guarantee-when-established-context~1`). -/
  contexts : List Nat := []
  deriving DecidableEq

/-- Scheduled work is physical participation even without explicit authorization.
Passive package disclosures do not supply a use. -/
def UseSite.participates (u : UseSite) : Bool :=
  (u.selected || u.runtime) && (u.kind == .helper || u.kind == .adapter)

/-- Serialized work requires an independent path even if selection was omitted. -/
def UseSite.serialized (u : UseSite) : Bool := u.participates && u.kind == .adapter

/-- A selected or scheduled serialized adapter always introduces owned values. -/
def Route.owns (r : Route) : Bool :=
  r.ownedValues || r.uses.any UseSite.serialized

/-- Only a route with no owned values may report inapplicability. A spurious marker
in an owned declaration supplies no path at that source. -/
def Route.endingPath (r : Route) : Field EndingPath :=
  if !r.owns then .given .inapplicable else
    let path := fun (p : Option EndingPath) => p.filter (· != .inapplicable)
    endingPathField ⟨r.endingSources.setup.map path, r.endingSources.report.map path⟩

/-- Check the setup declaration itself, never a reporting fallback. -/
def Route.hasIndependentEnding (r : Route) : Bool :=
  match r.endingSources.setup, r.endingContext with
  | some (some (.declared id)), some (actual, ctx) => id == actual && independentEnding ctx
  | _, _ => false

/-- The precise service limit or assurance level backed by a supplier record. -/
inductive ClaimTarget where
  /-- Finite service claim. -/
  | timing (claim : Claim)
  /-- Assessment for this level. -/
  | assurance (level : SafetyLevel)
  deriving DecidableEq

/-- Evidence inventory independent of the claim supplied by a route. -/
structure ClaimCertificate where
  /-- Covered route. -/
  route : Nat
  /-- Exact claim, including bound or level. -/
  target : ClaimTarget
  /-- Configuration, record, phase, domain and fault set as certified. -/
  support : ClaimSupport
  /-- Execution contexts covered by this claim. -/
  contexts : List Nat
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

/-- A validated releaser identity: the element supplier, or an extension composer that is
actually named. An unnamed composer (`extension ""`), a whitespace-only composer
(`extension "   "`) or a gap names no releaser (`req~ssr-strict-rule-package-releaser-missing~1`).
-/
def Authority.valid : Authority → Bool
  | .supported => true
  | .extension composer => nonBlank composer
  | .gap => false

/-- A revision-bound compatibility statement supplied by the package's releaser
(`req~ssr-package-compatibility-evidence~1`): the exact package revision it is about, the releaser
that provides it, the exact component versions it covers
(`req~ssr-package-compatibility-coverage~1`) and the execution contexts it covers
(`req~ssr-package-compatibility-contexts~1`). -/
structure CompatRecord where
  /-- Exact package revision the statement is about. -/
  package : Source
  /-- Releaser providing the statement. -/
  releaser : Authority
  /-- Exact component versions covered; never the package itself. -/
  components : List Source
  /-- Execution contexts covered. -/
  contexts : List Nat
  deriving DecidableEq

/-- The record witnesses compatibility of package revision `src` for a route using `parts` and
running in `contexts`: it is about exactly `src`, provided by the disclosed validated releaser,
names at least one context, is not self-referential, covers the exact version of every other part
used, and covers every required execution context without any required context being disclosed as
uncovered (`req~ssr-package-compatibility-contexts~1`). -/
def CompatRecord.witnesses (c : CompatRecord) (row : PackageRow) (parts : List Source)
    (src : Source) (contexts : List Nat := []) : Bool :=
  decide (c.package = src) && decide (row.authority = some c.releaser) && c.releaser.valid &&
    !c.contexts.isEmpty && !c.components.isEmpty && decide (src ∉ c.components) &&
    parts.all (fun p => decide (p = src) || decide (p ∈ c.components)) &&
    contexts.all fun ctx => decide (ctx ∈ c.contexts ∧ ctx ∉ row.uncovered)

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
  /-- Exact application revisions accounted for outside the claimed safety graph. -/
  outside : List Source := []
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
  /-- Current transport declaration. Process coexistence does not override this. -/
  level : Option Level := none
  /-- Independently established timing and assurance records. -/
  certificates : List ClaimCertificate := []
  /-- Subset of the certificates that explicitly extend assurance to the whole process. -/
  processCertificates : List ClaimCertificate := []
  /-- Exact package revisions disclosed as having a compatibility record. A disclosure alone is
  not the record (`req~ssr-strict-rule-package-compat-missing~1`). -/
  compatibility : List Source := []
  /-- The supplied revision-bound compatibility statements. -/
  compatRecords : List CompatRecord := []
  deriving DecidableEq

/-- Every part the route uses: declared sources plus every setup-visible use. -/
def routeParts (r : Route) : List Source := r.sources ++ r.uses.map UseSite.part

/-- Resolve transport-wide uses before deciding route ownership or credential coverage.
The original endpoint declaration is retained in the build result. -/
def effectiveRoute (r : Route) (e : Evidence) : Route :=
  { r with uses := r.uses ++ e.uses }

/-- A transport-wide adapter participates even when the endpoint names only its own parts. -/
def participatingParts (r : Route) (e : Evidence) : List Source :=
  routeParts (effectiveRoute r e) ++ r.dependencies.filter fun
    | .part .. => true
    | .package .. => false

/-- Only requested claims can introduce configuration identities. Their declarations
remain evidence of a request even when the redundant route citation is inconsistent. -/
def Route.claimConfigurations (r : Route) : List Source :=
  (if r.finite.isSome then r.timingSupport.configuration.toOption.toList else []) ++
  (if r.assurance.isSome then r.assuranceSupport.configuration.toOption.toList else [])

/-- Issue scope includes both revision-bound inputs, even if either citation is missing.
These are dependencies for reach only. They do not supply ordinary validation evidence. -/
def ClaimSupport.supplierSources (c : ClaimSupport) : List Source :=
  c.configuration.toOption.toList ++ c.record.toOption.toList.map Prod.fst

/-- Project suppliers only for active requests, including requests refused at setup. -/
def Route.claimSources (r : Route) : List Source :=
  (if r.finite.isSome then r.timingSupport.supplierSources else []) ++
  (if r.assurance.isSome then r.assuranceSupport.supplierSources else []) ++
  (if r.recovery.isSome then r.recoverySupport.supplierSources else []) ++
  (if r.throughput.isSome then r.throughputSupport.supplierSources else [])

/-- Unknown scope facts do not establish exclusion. Reach is computed from actual use, so a
used part or active claim package omitted from `sources` is still reached. A passive offer
does not count as use (`req~ssr-strict-known-failure-scope~1`). -/
def reached (r : Route) (i : Issue) : Bool :=
  (decide (i.source ∈ routeParts r ++ r.dependencies) || decide (i.source ∈ r.claimSources)) &&
    match i.qualifier, r.fact with
    | some q, some f => q == f
    | _, _ => true

/-- Core key normalization is independent of policy record quality. -/
def normalized (routes : List Route) : Bool := decide (routes.map Route.key).Nodup

/-- Report duplicate records separately. No issue key is a core endpoint identifier. -/
def uniqueIssues (e : Evidence) : Bool :=
  decide (e.issues.map fun i => (i.source, i.failure, i.id)).Nodup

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

/-- Revision status, computed independently of the acknowledgement's content validity. `current`
requires equality with the uniquely resolved active deviation's revision; `stale` requires a
strictly lower revision present in that exact deviation's superseded history; all other unknown,
future, missing or ambiguous records are `unmatched` (`req~ssr-strict-report-ack-freshness~3`). -/
def ackStatus (e : Evidence) (a : Ack) : AckStatus :=
  match activeDeviation e a, a.singleRevision with
  | some i, some rev =>
    if rev = i.revision then .current
    else if rev < i.revision && i.superseded.contains rev then .stale
    else .unmatched
  | _, _ => .unmatched

/-- Records that pass the single-deviation cardinality check: exactly one supplied identifier
resolving to exactly one active deviation (`req~ssr-strict-ack-revision~1`). -/
def resolvedAcks (e : Evidence) : List Ack :=
  e.acks.filter fun a => resolveAckTarget e a == .resolved

/-- A valid current acknowledgement of this exact deviation: all seven validity checks hold and
its revision status is `current` (`req~ssr-strict-deviation-refused~2`,
`req~ssr-strict-report-reached-deviation-ack-state~2`). -/
def covers (e : Evidence) (i : Issue) (a : Ack) : Bool :=
  resolveAckTarget e a == .resolved && current i a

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

/-- The element's one documented default for each shared setting (`req~ssr-qos-declared~1`,
`req~ssr-qos-overflow-declared~1`, `req~ssr-qos-history-declared~2`). -/
structure SharedDefaults where
  /-- Documented reliability default. -/
  reliable : Bool
  /-- Documented overflow default (drop-oldest when true). -/
  dropOldest : Bool
  /-- Documented history default. -/
  history : Nat
  deriving DecidableEq

/-- Shared settings as written in one declaration; `none` means omitted. -/
structure SharedDecl where
  /-- Declared reliability, if any. -/
  reliable : Option Bool := none
  /-- Declared overflow policy, if any. -/
  dropOldest : Option Bool := none
  /-- Declared history, if any. -/
  history : Option Nat := none
  deriving DecidableEq

/-- Resolve every omitted shared setting to its documented default before comparison
(`req~ssr-qos-consistent-declarations~2`, `req~ssr-qos-consistent-overflow~2`,
`req~ssr-qos-consistent-history~2`). -/
def SharedDecl.resolve (d : SharedDefaults) (x : SharedDecl) (q : QoS) : QoS :=
  { q with reliable := x.reliable.getD d.reliable, dropOldest := x.dropOldest.getD d.dropOldest,
           history := x.history.getD d.history }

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
`req~ssr-detection-bound-finding-names-endpoint~2`). -/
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

/-- The input that distinguishes invocations at one subject under the same requirement. -/
inductive CheckInput where
  /-- One decision over the whole subject, such as its linked-member comparison. -/
  | whole
  /-- Role pairing at a setup-visible use. -/
  | binding (site : UseSite)
  /-- A consumer, actual role revision, guarantee and its supplied package choices. -/
  | admission (consumer : Option Nat) (part : Source) (guarantee : ResourceGuarantee)
      (choices : List Source)
  /-- One projection of a resource declaration. -/
  | resource (scope : GuaranteeScope) (guarantee : ResourceGuarantee)
  /-- Package decisions distinguish endpoint consumers as well as revisions. -/
  | package (endpoint : Option Nat) (scope : GuaranteeScope) (requested : Option (Nat × Nat))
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
  /-- The normalized reaction budget in nanoseconds. -/
  budget : Option Nat := none
  /-- Every offending receive endpoint key named by an endpoint-declaration finding
  (`req~ssr-qos-neither-asil-finding-names-endpoint~1`). -/
  keys : List Nat := []
  /-- Exact guarantee referenced by a resource-policy finding, including helper identity. -/
  resource : Option (GuaranteeScope × ResourceGuarantee) := none
  /-- A failed helper selection retains its scope even when there is no current route. -/
  combination : Option (GuaranteeScope × Option (Nat × Nat)) := none
  /-- Exact invocation that emitted this result. -/
  input : CheckInput := .whole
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

/-- Convert the declaring endpoint's reaction budget to nanoseconds before comparison. -/
def Route.budgetNs (r : Route) : Option Nat :=
  r.budget.map fun ticks => ticks * ((r.requested.timing.map (·.clock.nsPerTick)).getD 1)

/-- Minimize physical durations, including budgets declared on deadline-less peers. -/
def routeBudget (peers : List Route) (id : Nat) : Option Nat :=
  ((peers.filter (·.routeId == id)).filterMap Route.budgetNs).min?

/-- Full measurement of one deadline endpoint. -/
def endpointBound (r : Route) (t : Timing) : EndpointBound :=
  ⟨r.key, t.deadline, t.latency, t.resolution, t.publication, t.detection, t.clock.nsPerTick⟩

/-- An endpoint fails the budget when it declares a deadline and has no finite bound or one
strictly over the budget. Equality passes. A deadline-less endpoint contributes nothing. -/
def failsBudget (limit : Nat) (r : Route) : Bool :=
  r.requested.timing.any fun t =>
    !(t.detection.any (fun ticks => ticks * t.clock.nsPerTick ≤ limit))

/-- Every failing endpoint of one route, sorted by key so the finding does not depend on
endpoint declaration order. -/
def failingEndpoints (peers : List Route) (id limit : Nat) : List EndpointBound :=
  ((peers.filter fun p => p.routeId == id && failsBudget limit p).filterMap fun p =>
    p.requested.timing.map (endpointBound p)).mergeSort fun a b => a.key ≤ b.key

/-- The applicable policy SID depends on whether the decision is advisory. -/
def budgetRule (m : Mode) : String :=
  if m == .report then "req~ssr-detection-bound-reported~2"
  else "req~ssr-detection-bound-refused~2"

/-- One inline finding with a nanosecond budget and native endpoint units. -/
def budgetFinding (peers : List Route) (id : Nat) (m : Mode := .locked) : Option Finding :=
  (routeBudget peers id).bind fun limit =>
    let failing := failingEndpoints peers id limit
    if failing.isEmpty then none else
      some { subject := .route id, severity := .forbidden,
             rule := budgetRule m, fix := "Establish a fitting bound",
             endpoints := failing, budget := some limit }

/-- Route-level detection-budget check over all endpoints, in active modes only. -/
def budgetFindings (m : Mode) (peers : List Route) : List Finding :=
  if m = .off then [] else
    (peers.map Route.routeId).eraseDups.filterMap (fun id => budgetFinding peers id m)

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
  /-- Input identity carried through placement, including a missing package choice. -/
  input : CheckInput := .whole
  deriving DecidableEq

/-- Assign placement separately from the rule, retaining its precise subject. -/
def Trigger.place (subject : Subject) (x : Trigger) : Finding :=
  { subject, rule := x.rule, fix := x.fix, site := x.site, input := x.input,
    severity := if x.warning then .warning else .forbidden }

/-- An ASIL transport or a request on the consuming route suffices for a use check.
An independent QM route does not inherit another route's request. -/
def graphAsil (e : Evidence) (claimed : Bool) : Bool :=
  e.asil || transportLevel e.level != .qm || claimed

/-- Role admission is observable even if the membership comparison lacks a graph. -/
def invalidUse (e : Evidence) (u : UseSite) (claimed : Bool := false) : Bool :=
  e.outside.contains u.part || u.kind == .forbiddenCrate ||
    (graphAsil e claimed && (u.kind == .helper || u.kind == .adapter) &&
      (!u.selected || !u.accounted))

/-- The declared-to-observed pairing is separate from checking each role in isolation. -/
def UseSite.wrongBinding (u : UseSite) : Bool :=
  !u.permitted.contains u.role || u.declaredRole.any (· != u.role)

/-- An explicit assurance request puts its configuration on the ASIL path even if
the process or transport declarations conflict (`req~ssr-element-configurations~3`). -/
def Route.claimsAsil (r : Route) : Bool := r.assurance == some .asilB

/-- A request on any endpoint covers the same route, independently of transport integrity. -/
def routeClaimsAsil (routes : List Route) (id : Nat) : Bool :=
  routes.any fun r => r.routeId == id && r.claimsAsil

/-- ES3 and ES4 share the same scope for selected or scheduled serialized adapters. -/
def bindingApplies (e : Evidence) (u : UseSite) (claimed : Bool := false) : Bool :=
  u.serialized && graphAsil e claimed

/-- An adapter bound outside its declaration is a forbidden policy finding. -/
def adapterRoleRule := "req~ssr-strict-rule-adapter-role~2"

/-- Collect independent selection, membership and role errors at the same use. -/
def siteTriggers (e : Evidence) (u : UseSite) (claimed : Bool := false) : List Trigger :=
  let flag := fun (bad : Bool) (rule fix : String) =>
    if bad then [Trigger.mk rule fix (some u) false .whole] else []
  let absent := (e.graph.any fun parts => u.part ∉ parts) ||
    e.members.any fun parts => u.part ∉ parts
  let invalid := u.kind == .forbiddenCrate
  let helper := u.kind == .helper
  let adapter := u.kind == .adapter
  let misuse := decide (u.role ∉ u.permitted)
  let declaredBad := u.declaredRole.any (· ∉ u.permitted)
  let binding := bindingApplies e u claimed
  let undeclaredHelper := graphAsil e claimed && helper && u.declaredRole.isNone
  let undeclaredAdapter := (graphAsil e claimed && adapter) && u.declaredRole.isNone
  flag (absent || invalidUse e u claimed)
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
    "Declare the wire or allocation-provider role of every ASIL adapter" ++
  (if binding && u.wrongBinding then
    [⟨adapterRoleRule, "Use the adapter in its declared role", some u, false, .binding u⟩]
   else [])

/-- Installed packages are evidence. Only linked parts require crate accounting, and
outside application code gets this exemption only in the passive inventory. Actual uses
are always checked, even if the same revision is also listed outside. -/
def linkedSites (e : Evidence) : List UseSite :=
  (e.members.getD []).filterMap fun
    | .package .. => none
    | .part id rev =>
      let part := Source.part id rev
      if e.outside.contains part then none else some { part, kind := .component, role := 0 }

/-- A linked-member comparison needs both the claimed graph and the build inventory. -/
def Evidence.compareMembers (e : Evidence) : Bool := e.graph.isSome && e.members.isSome

/-- Check independent missing prerequisites even if graph membership cannot be evaluated. -/
def setupTriggers (m : Mode) (e : Evidence) (claimed : Bool := false) : List Trigger :=
  let flag := fun (bad : Bool) (rule fix : String) =>
    if bad then [Trigger.mk rule fix none false .whole] else []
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
  ((if e.compareMembers then linkedSites e else []) ++ e.uses).flatMap fun u =>
    siteTriggers e u claimed

/-- Strictly earlier UTC instant, never inferred from an absent clock. -/
def earlyClock (utcNs : Option Nat) (releaseDay : Nat) : Bool :=
  utcNs.any (fun t => t < releaseDay * 86400000000000)

/-- Process coexistence and the current transport are independent observations. -/
def qmPresent (e : Evidence) : Bool := e.sharedQM || transportLevel e.level == .qm

/-- Compare the setup UTC instant against midnight of the documented Gregorian epoch day. -/
def transportTriggers (e : Evidence) (utcNs : Option Nat := none) (releaseDay : Nat := 0) :
    List Trigger :=
  let warn := fun (bad : Bool) (rule fix : String) =>
    if bad then [Trigger.mk rule fix none true .whole] else []
  (if e.aboveMissing then
     [Trigger.mk "req~ssr-strict-rule-capability-ceiling~1" "Supply measures" none false .whole]
   else []) ++
  warn e.unclassified "req~ssr-strict-report-warning-unclassified-transport~1"
    "Classify the transport" ++
  warn e.restartMissing "req~ssr-strict-report-warning-no-restart-path~1"
    "Declare restart supervision" ++
  warn (qmPresent e && e.asil) "req~ssr-strict-report-warnings~1" "Justify QM coexistence" ++
  warn (earlyClock utcNs releaseDay) "req~ssr-strict-report-warning-early-clock~2"
    "Check wall synchronization"

/-- Order-independent resolution of disclosures for one exact composition-package revision
`(id, rev)`: identical disclosures collapse, while conflicting disclosures are ambiguous
(`req~ssr-strict-rule-package-unoffered~1`, `req~ssr-strict-rule-package-releaser-missing~1`). -/
inductive PackageResolution where
  /-- No disclosure supplied for this exact `(id, rev)`. -/
  | missing
  /-- All matching disclosures agree on this exact row. -/
  | unique (row : PackageRow)
  /-- Matching disclosures disagree. -/
  | ambiguous
  deriving DecidableEq

/-- Resolve disclosures for exact package revision `(id, rev)` independently of list order. -/
def resolvePackage (e : Evidence) (id rev : Nat) : PackageResolution :=
  match e.packages.filter (fun p => p.id == id && p.revision == rev) with
  | [] => .missing
  | p :: rest => if rest.all (· == p) then .unique p else .ambiguous

/-- Whether `e` supplies a uniquely resolved, releaser-valid disclosure and a revision-bound
compatibility statement for `src` covering all `parts` and all `contexts`
(`req~ssr-package-compatibility-evidence~1`, `req~ssr-package-compatibility-coverage~1`,
`req~ssr-package-compatibility-contexts~1`). -/
def packageCompatCovered (e : Evidence) (src : Source) (parts : List Source)
    (contexts : List Nat) : Bool :=
  match src with
  | .part .. => false
  | .package id rev =>
    match resolvePackage e id rev with
    | .unique row =>
      row.authority.any Authority.valid &&
      e.compatibility.contains src &&
      e.compatRecords.any (·.witnesses row parts src contexts)
    | _ => false

/-- Exact package requests from both sources. Never infer a revision from passive offers. -/
def citedPackages (r : Route) : List (Nat × Nat) :=
  ((r.sources ++ r.claimConfigurations).filterMap fun
    | .package id rev => some (id, rev)
    | .part .. => none).eraseDups

/-- Missing and explicitly unoffered packages share the same admission and report outcome. -/
def PackageResolution.unoffered : PackageResolution → Bool
  | .missing => true
  | .unique p => p.authority == some .gap
  | .ambiguous => false

/-- Additional endpoints of this route. A missing, repeated or stale copy of the requester
cannot change its own citations. The setup already resolved each endpoint's helper work. -/
def assurancePeers (r : Route) (peers : List Route) : List Route :=
  peers.filter fun p => p.routeId == r.routeId && p.key != r.key

/-- One physical composition for the claim. No peer can supply a missing local citation. -/
def claimParts (r : Route) (e : Evidence) (others : List Route) : List Source :=
  (r :: others).flatMap fun p => participatingParts p e

/-- Contexts include every peer's resolved helper work. -/
def claimContexts (r : Route) (others : List Route) : List Nat :=
  (r :: others).flatMap Route.contexts

/-- Pinned to `req~ssr-strict-rule-package-unoffered~1`,
`req~ssr-strict-rule-package-releaser-missing~1` and `req~ssr-strict-rule-package-compat-missing~1`.
An assured route must identify at least one composition package. Each cited `(id, rev)` is resolved
once via `resolvePackage`, collapsing identical disclosures and rejecting conflicting authority as
ambiguous, and its compatibility record must cover every used part and runnable context. -/
def packageTriggers (r : Route) (e : Evidence) (others : List Route := []) : List Trigger :=
  if r.assurance.isNone && (citedPackages r).isEmpty then [] else
  if (citedPackages r).isEmpty then
    [⟨"req~ssr-strict-rule-package-unoffered~1",
      "Cite a supported composition package for this assured route", none, false,
      .package (some r.key) (.route r.routeId) none⟩]
  else
    (citedPackages r).flatMap fun (id, rev) =>
      let src := Source.package id rev
      let scope := if r.assurance.isSome && r.assuranceSupport.configuration.toOption == some src
        then others else []
      let input := CheckInput.package (some r.key) (.route r.routeId) (some (id, rev))
      match resolvePackage e id rev with
      | .missing =>
        [⟨"req~ssr-strict-rule-package-unoffered~1", "Supply this package revision",
          none, false, input⟩]
      | .ambiguous =>
        [⟨"req~ssr-strict-rule-package-releaser-missing~1",
          "Resolve conflicting package authority disclosures", none, false, input⟩]
      | .unique row =>
        (if (PackageResolution.unique row).unoffered then
          [⟨"req~ssr-strict-rule-package-unoffered~1", "Select an offered combination",
            none, false, input⟩] else []) ++
        (if row.authority.any Authority.valid then [] else
          [⟨"req~ssr-strict-rule-package-releaser-missing~1",
            "Name the releasing authority", none, false, input⟩]) ++
        (if e.compatibility.contains src &&
            e.compatRecords.any (·.witnesses row (claimParts r e scope) src (claimContexts r scope))
          then [] else
          [⟨"req~ssr-strict-rule-package-compat-missing~1", "Supply the compatibility record",
            none, false, input⟩])

/-- Route use, linked members and the declared sources must agree before issue checks.
pinned to `req~ssr-strict-known-failure-scope-no-unproved-exclusion~1` (a missing or
inconsistent setup fact never establishes exclusion) with the refusal following the actual
dependency graph (`req~ssr-strict-graph-not-by-name~2`). -/
def inventoryTriggers (r : Route) (e : Evidence) : List Trigger :=
  let unlisted := r.uses.any fun u => u.part ∉ r.sources
  let uncited := r.claimConfigurations.any (· ∉ r.sources)
  let unlinked := e.members.any fun ms => (participatingParts r e).any (· ∉ ms)
  if unlisted || uncited || unlinked then
    [⟨"req~ssr-strict-known-failure-scope-no-unproved-exclusion~1",
      "List every part and claim configuration in sources and members", none, false,
      .whole⟩]
  else []

/-- Check observable route components directly. A package citation is a disclosure. -/
def sourceTriggers (r : Route) (e : Evidence) : List Trigger :=
  r.sources.filterMap fun
    | .package .. => none
    | .part id rev =>
      let part := Source.part id rev
      if e.outside.contains part || e.graph.any (fun parts => part ∉ parts) then
        some ⟨"req~ssr-strict-declared-graph-finding-unadmitted~1",
          "Use an admitted component", some { part, kind := .component, role := 0 },
          false, .whole⟩
      else none

/-- Policy requires an independent setup path on every owned serialized route. -/
def endingTriggers (r : Route) : List Trigger :=
  if r.owns && !r.hasIndependentEnding then
    [⟨"req~ssr-strict-rule-ending-path~2", "Declare independent ending work",
      none, false, .whole⟩]
  else []

/-- The detector role is shared by all receive declarations of a route. -/
def isDetector (peers : List Route) (id : Nat) : Bool :=
  peers.any fun p => p.routeId == id && p.detector

/-- Declaration order cannot affect the list of offending receive endpoints. -/
def neitherKeys (peers : List Route) (id : Nat) : List Nat :=
  ((peers.filter fun p =>
    p.routeId == id && p.requested.timing.isNone && !p.requested.eventOnly).map
    Route.key).mergeSort fun a b => a ≤ b

/-- A non-detector ASIL route missing both choices produces one named finding. -/
def neitherTriggers (m : Mode) (level : Level) (peers : List Route) (id : Nat) : List Finding :=
  let keys := neitherKeys peers id
  if m != .off && level != .qm && !isDetector peers id && !keys.isEmpty then
    [{ subject := .route id, severity := .forbidden, keys,
       rule := if m == .report then "req~ssr-qos-neither-asil-reported~2"
         else "req~ssr-qos-neither-asil-refused~2"
       fix := "Declare a deadline or event_only() for every listed endpoint" }]
  else []

/-- A finding serves the decision rule and the applicable classification and naming rules. -/
def Finding.requirements (f : Finding) : List String :=
  if f.rule == "req~ssr-qos-neither-asil-refused~2" then
    [f.rule, "req~ssr-qos-neither-asil-refusal-forbidden~1",
      "req~ssr-qos-neither-asil-refusal-names-route~1",
      "req~ssr-qos-neither-asil-refusal-names-endpoint~1"]
  else if f.rule == "req~ssr-qos-neither-asil-reported~2" then
    [f.rule, "req~ssr-qos-neither-asil-finding-names-route~1",
      "req~ssr-qos-neither-asil-finding-names-endpoint~1"]
  else if f.rule == budgetRule .report then
    [f.rule, "req~ssr-detection-bound-finding-names-endpoint~2",
      "req~ssr-detection-bound-finding-not-refused~2"]
  else if f.rule == budgetRule .locked then
    [f.rule, "req~ssr-detection-bound-finding-names-endpoint~2"]
  else if f.rule == "req~ssr-strict-rule-ending-path~2" then
    [f.rule, "req~ssr-strict-rules-declared-graph-ending-path~3"]
  else [f.rule]

/-- Findings for a shared route are attached to each affected build. -/
def sharedFindings (m : Mode) (e : Evidence) (peers : List Route) (id : Nat) : List Finding :=
  if m = .off then [] else
    neitherTriggers m (transportLevel e.level) peers id ++ (budgetFinding peers id m).toList

/-- The actual endpoint takes precedence over a missing, stale or repeated peer declaration.
A normalized complete peer set passes through unchanged. -/
def peersFor (r : Route) (peers : List Route) : List Route :=
  if peers.filter (·.key == r.key) == [r] then peers
  else r :: peers.filter (·.key != r.key)

/-- A standalone call builds a singleton. Setup always passes the full declaration set. -/
def inspectRoute (m : Mode) (r : Route) (e : Evidence) (peers : List Route := [r]) :
    List Finding :=
  if m = .off then [] else
  let issues := (e.issues.filter (reached (effectiveRoute r e))).map
    (finding r.routeId (resolvedAcks e))
  let endpoints := peersFor r peers
  let claimed := routeClaimsAsil endpoints r.routeId
  let sites := r.uses.flatMap fun u => siteTriggers e u claimed
  let packages := packageTriggers r e (assurancePeers r peers)
  let checks := (sites ++ packages ++ inventoryTriggers r e).map
    (Trigger.place (.route r.routeId))
  let extra := (sourceTriggers r e ++ endingTriggers (effectiveRoute r e)).map
    (Trigger.place (.route r.routeId))
  issues ++ checks ++ (extra ++ sharedFindings m e endpoints r.routeId)

/-- The setup and transport checks run only in active modes. -/
def transition (m : Mode) (e : Evidence) (utcNs : Option Nat := none)
    (releaseDay : Nat := 0) (claimed : Bool := false) : List Finding :=
  if m = .off then [] else
    (setupTriggers m e claimed).map (Trigger.place .setup) ++
    (transportTriggers e utcNs releaseDay).map (Trigger.place .transport)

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
  /-- No compatible, installed configuration and exact certified scope. -/
  | unsupported
  deriving DecidableEq

/-- Why a required guarantee scope is refused at setup (`def~sdk-guarantee-scope-status~3`,
`req~ssr-guarantee-missing-scope-refusal-names-reason~2`). -/
inductive GuaranteeGap where
  /-- The required route or helper scope is not configured in setup. -/
  | unconfigured
  /-- No scope declaration was supplied for the required guarantee. -/
  | omitted
  /-- The declaration lacks a required scope field (blank or omitted). -/
  | missingField
  /-- Distinct declarations of the same scope and guarantee disagree. -/
  | ambiguous
  /-- The complete, unique declaration is not established against the installed build. -/
  | unestablished
  /-- Route lacks an explicit or inherited helper dependency. -/
  | dependency (route : Nat)
  /-- No matching composition contract dependency. -/
  | contract
  /-- No matching package dependency. -/
  | package
  /-- An actual reached operation lacks its matching evidence. -/
  | operation (id : Nat)
  /-- Missing or contradictory build component. -/
  | component (part : Source)
  /-- No independent reachability analysis was provided. -/
  | reachability
  /-- More than one analysis competes for this scope. -/
  | competingAnalyses
  /-- The message in the analysis differs from the supplied claim. -/
  | message (expected : Nat) (supplied : Option Nat)
  /-- No setup root in the independent analysis. -/
  | roots
  /-- The configured package is absent, conflicting or differs from the declaration. -/
  | choice (actual claimed : Option Source)
  /-- Missing actual context or missing declared coverage. -/
  | context
  /-- No exact, authorized compatibility witness. -/
  | compatibility
  /-- No evidence revision or configuration was named. -/
  | record
  deriving DecidableEq

/-- Conflicting endpoint settings named by a same-endpoint deadline-choice refusal
(`req~ssr-qos-deadline-event-only-setting-named~1`). -/
inductive ChoiceSetting where
  /-- Arrival deadline setting. -/
  | deadline
  /-- Explicit `event_only()` setting. -/
  | eventOnly
  deriving DecidableEq

/-- Diagnosis carried by clock and time-provider startup refusals: either the provider-selection
configuration setter or an explicit non-setter diagnosis for a transient or non-configuration
failure (`req~ssr-mode-entry-clock-unreadable-error~1`,
`req~ssr-mode-entry-provider-failed-error~1`, `req~ssr-mode-init-failure-names-setter~1`). -/
inductive ClockDiagnosis where
  /-- Time-provider selection configuration setter. -/
  | providerSetter
  /-- Explicit non-setter diagnosis (transient clock-read error or exhausted provider). -/
  | nonSetter
  deriving DecidableEq

/-- Individual `QoS` capability setting named by a route-capability mismatch refusal, covering
all seven fields of `QoS` (`req~ssr-mode-entry-route-refused~1`,
`req~ssr-mode-entry-refusal-names-route~1`, `req~ssr-mode-entry-refusal-names-setting~1`,
`req~ssr-mode-init-failure-names-setter~1`). -/
inductive QoSSetting where
  /-- Queue depth (`QoS.depth`). -/
  | depth
  /-- Message priority (`QoS.priority`). -/
  | priority
  /-- Reliability (`QoS.reliable`). -/
  | reliable
  /-- History depth (`QoS.history`). -/
  | history
  /-- Overflow policy (`QoS.dropOldest`). -/
  | dropOldest
  /-- Arrival deadline / timing monitor (`QoS.timing`). -/
  | timing
  /-- Explicit `event_only()` declaration (`QoS.eventOnly`). -/
  | eventOnly
  deriving DecidableEq

/-- Canonical configuration setter name for each of the seven `QoS` fields
(`req~ssr-mode-entry-refusal-names-setting~1`, `req~ssr-mode-init-failure-names-setter~1`). -/
def QoSSetting.setter : QoSSetting → String
  | .depth => "queue_depth"
  | .priority => "priority"
  | .reliable => "reliable"
  | .history => "history"
  | .dropOldest => "overflow"
  | .timing => "deadline"
  | .eventOnly => "event_only"

/-- Exact list of `QoS` settings where `requested` differs from `offered` across all seven fields
of `QoS`, in canonical field order (`req~ssr-mode-entry-refusal-names-setting~1`,
`req~ssr-mode-init-failure-names-setter~1`). -/
def qosMismatches (requested offered : QoS) : List QoSSetting :=
  (if requested.depth ≠ offered.depth then [.depth] else []) ++
  (if requested.priority ≠ offered.priority then [.priority] else []) ++
  (if requested.reliable ≠ offered.reliable then [.reliable] else []) ++
  (if requested.history ≠ offered.history then [.history] else []) ++
  (if requested.dropOldest ≠ offered.dropOldest then [.dropOldest] else []) ++
  (if requested.timing ≠ offered.timing then [.timing] else []) ++
  (if requested.eventOnly ≠ offered.eventOnly then [.eventOnly] else [])

/-- Ordinary failures identify the requested setting or claim and missing evidence. -/
inductive Cause where
  /-- No independent path for owned values at the named route and endpoint. -/
  | endingPath (route key : Nat)
  /-- A selected serialized adapter has no permitted route role. -/
  | unboundAdapter (part : Source)
  /-- The helper was assigned competing package revisions. -/
  | packageChoice (id : Nat) (alternatives : List Source)
  /-- Invalid deadline parameter. -/
  | deadline (setting : DeadlineError)
  /-- One endpoint declaration gives both a deadline and `event_only()`, naming the route,
  conflicting settings and sorted offending endpoint keys
  (`req~ssr-qos-deadline-and-event-only~2`, `req~ssr-qos-deadline-event-only-route-named~1`,
  `req~ssr-qos-deadline-event-only-setting-named~1`). -/
  | deadlineAndEventOnly (route : Nat) (settings : List ChoiceSetting) (keys : List Nat)
  /-- Settings differ from offered capability. -/
  | capability
  /-- Requested route `QoS` settings differ from offered binding capability, naming every
  differing field across all seven `QoS` fields (`req~ssr-mode-entry-route-refused~1`,
  `req~ssr-mode-entry-refusal-names-route~1`, `req~ssr-mode-entry-refusal-names-setting~1`,
  `req~ssr-mode-init-failure-names-setter~1`). -/
  | qosMismatch (settings : List QoSSetting)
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
  /-- Wall clock could not be read, naming the failing time provider identity and either the
  provider-selection setter or an explicit non-setter diagnosis
  (`req~ssr-mode-entry-clock-unreadable-refused~1`,
  `req~ssr-mode-entry-clock-unreadable-error~1`, `req~ssr-mode-init-failure-names-setter~1`). -/
  | clocks (provider : Nat) (diagnosis : ClockDiagnosis)
  /-- Time provider failed its configuration check, naming the failing time provider identity and
  either the provider-selection setter or an explicit non-setter diagnosis
  (`req~ssr-mode-entry-provider-failed-refused~1`,
  `req~ssr-mode-entry-provider-failed-error~1`, `req~ssr-mode-init-failure-names-setter~1`). -/
  | providerFailed (provider : Nat) (diagnosis : ClockDiagnosis)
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
  /-- An E2E detector route has receive endpoints without a deadline, named by key: those that
  declare `event_only()` and all that declare no deadline (`req~ssr-qos-detector-deadline~2`,
  `req~ssr-qos-detector-no-deadline-refused~2`). -/
  | detectorDeadline (eventOnly noDeadline : List Nat)
  /-- A required stronger guarantee on this scope is not established, with the reason
  (`req~sdk-guarantee-setup-refusal-status~4`). -/
  | guarantee (scope : GuaranteeScope) (kind : ResourceGuarantee) (gap : GuaranteeGap)
  deriving DecidableEq

/-- Check the actual installed composition, the precise claim and its context coverage.
An established tag alone grants no admission. -/
def certified (r : Route) (e : Evidence) (k : ClaimKind) (c : ClaimSupport)
    (cfg src : Source) (others : List Route := []) : Bool :=
  let target := match k with
    | .timing => r.finite.map ClaimTarget.timing
    | .assurance => r.assurance.map ClaimTarget.assurance
  let parts := claimParts r e others
  let contexts := claimContexts r others
  (r :: others).all (fun p => !p.contexts.isEmpty) &&
    e.members.any (fun ms => parts.all (fun p => decide (p ∈ ms))) &&
    packageCompatCovered e cfg parts contexts &&
    e.certificates.any fun w =>
      w.route == r.routeId && some w.target == target && w.support == c &&
      c.record.toOption == some (src, .established) &&
      contexts.all fun ctx => decide (ctx ∈ w.contexts)

/-- Return the precise first missing support condition in every mode. -/
def ClaimSupport.missing (r : Route) (kind : ClaimKind) (c : ClaimSupport) (e : Evidence)
    (others : List Route := []) : Option Missing :=
  if kind == .timing && c.phases.toOption.isNone then some .phases
  else if kind == .timing && c.reset.toOption.isNone then some .reset
  else if kind == .timing && c.faults.toOption.isNone then some .faults
  else match c.record.toOption with
    | none => some .record
    | some (src, st) =>
      if st != .established then some (.state st)
      else if src ∉ r.sources then some (.stale src)
      else match c.configuration.toOption with
        | none => some .configuration
        | some cfg =>
          if cfg ∉ r.sources then some (.uninstalled cfg)
          else if certified r e kind c cfg src others then none else some .unsupported

/-- Independent support relation for both kinds of mandatory claim. -/
def SupportBound (r : Route) (kind : ClaimKind) (c : ClaimSupport) (e : Evidence)
    (others : List Route := []) : Prop :=
  (kind = .timing → c.phases.toOption.isSome ∧ c.reset.toOption.isSome ∧
    c.faults.toOption.isSome) ∧
  ∃ cfg ∈ r.sources, ∃ src ∈ r.sources, c.configuration.toOption = some cfg ∧
    c.record.toOption = some (src, .established) ∧ certified r e kind c cfg src others = true

/-- Refuse a required claim lacking support, independently of strict policy. -/
def unestablished (r : Route) (e : Evidence) (others : List Route := []) : Option Cause :=
  match r.finite.bind (fun _ => r.timingSupport.missing r .timing e) with
  | some why => some (.unestablished .timing why)
  | none =>
    (r.assurance.bind fun _ => r.assuranceSupport.missing r .assurance e others).map
      (Cause.unestablished .assurance)

/-- The basic refusal applies even when strict checking is disabled
(`req~ssr-strict-rule-core-refusals-every-state~2`, `req~ssr-ending-path-required~1`). -/
def endingError (r : Route) (e : Evidence) : Option Cause :=
  if (effectiveRoute r e).owns && !r.hasIndependentEnding then
    some (.endingPath r.routeId r.key)
  else none

/-- Ordinary checks always run, including in Off. -/
def ordinary (r : Route) (e : Evidence) (others : List Route := []) : Option Cause :=
  let err := r.requested.timing.bind deadlineError
  if err.isSome then err.map Cause.deadline
  else if r.requested.timing.isSome && r.requested.eventOnly then
    some (.deadlineAndEventOnly r.routeId [.deadline, .eventOnly] [r.key])
  else if r.requested.depth = 0 then some .depth
  else if r.requested ≠ r.offered then some (.qosMismatch (qosMismatches r.requested r.offered))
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
      | none => (unestablished r e others).orElse fun _ => endingError r e

/-- Sorted receive endpoint keys, so a refusal does not depend on declaration order. -/
def sortedKeys (rs : List Route) : List Nat :=
  (rs.map Route.key).mergeSort fun a b => a ≤ b

/-- Endpoints of route `id` that declare both a deadline and `event_only()` on the same
endpoint (`req~ssr-qos-deadline-and-event-only~2`). -/
def bothDeadlineAndEventOnly (peers : List Route) (id : Nat) : List Route :=
  peers.filter fun p => p.routeId == id && p.requested.timing.isSome && p.requested.eventOnly

/-- Mode-independent same-endpoint deadline-choice conflict refusal for route `id`, naming the
route, both conflicting settings and all offending endpoint keys in sorted order
(`req~ssr-qos-deadline-and-event-only~2`, `req~ssr-qos-deadline-event-only-route-named~1`,
`req~ssr-qos-deadline-event-only-setting-named~1`). -/
def deadlineChoiceRefusal (peers : List Route) (id : Nat) : Option (Subject × Cause) :=
  let bad := bothDeadlineAndEventOnly peers id
  if bad.isEmpty then none else
    some (.route id, .deadlineAndEventOnly id [.deadline, .eventOnly] (sortedKeys bad))

/-- Mode-independent same-endpoint deadline-choice conflict refusals, at most one per route. -/
def deadlineChoiceRefusals (peers : List Route) : List (Subject × Cause) :=
  (peers.map Route.routeId).eraseDups.filterMap (deadlineChoiceRefusal peers)

/-- The receive endpoints of route `id` that declare no deadline. -/
def deadlineless (peers : List Route) (id : Nat) : List Route :=
  peers.filter fun p => p.routeId == id && p.requested.timing.isNone

/-- The receive endpoints of route `id` that declare `event_only()`. -/
def eventOnlyEndpoints (peers : List Route) (id : Nat) : List Route :=
  peers.filter fun p => p.routeId == id && p.requested.eventOnly

/-- A detector route of the E2E wire whose receive endpoints declare `event_only()` or omit a
deadline is refused at setup in every strict-mode state and at every integrity level, collecting
`event_only()` and missing-deadline endpoint keys independently and sorted whatever the
declaration order (`req~ssr-qos-detector-deadline~2`,
`req~ssr-qos-detector-no-deadline-refused~2`, `req~ssr-qos-detector-event-only-names-endpoint~1`,
`req~ssr-qos-detector-no-deadline-names-endpoint~1`). -/
def detectorRefusal (peers : List Route) (id : Nat) : Option (Subject × Cause) :=
  let ev := eventOnlyEndpoints peers id
  let nd := deadlineless peers id
  if isDetector peers id && (!ev.isEmpty || !nd.isEmpty) then
    some (.route id, .detectorDeadline (sortedKeys ev) (sortedKeys nd))
  else none

/-- Mode-independent detector refusals, at most one per route. -/
def detectorRefusals (peers : List Route) : List (Subject × Cause) :=
  (peers.map Route.routeId).eraseDups.filterMap (detectorRefusal peers)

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
def buildRoute (m : Mode) (r : Route) (e : Evidence) (peers : List Route := [r]) :
    RouteResult :=
  let fs := inspectRoute m r e peers
  let strict := fs.find? (fun f => (dispatch m f).isSome)
  { route := r, detection := r.requested.timing.bind Timing.detection, findings := fs,
    error := (ordinary r e (assurancePeers r peers)).orElse fun _ => strict.map Cause.policy }

/-- The active deviation whose route reach a record reports: none (the explicit `unresolved`
reach state) when the record omits its identifier or revision, or fails unique-target resolution,
even where its identifier alone would resolve (`req~ssr-strict-report-ack-route-reach~2`). -/
def reachTarget (e : Evidence) (a : Ack) : Option Issue :=
  a.singleRevision.bind fun _ => activeDeviation e a

/-- One supplied acknowledgement with its target-resolution outcome, revision status, separate
validity and the routes whose reached deviation it uniquely identifies. The supplied identifiers
and revisions stay verbatim in `ack` (`Ack.ids`, `Ack.revisions`). -/
structure AckRow where
  /-- Supplied record. -/
  ack : Ack
  /-- Target-resolution outcome in record-level precedence order. -/
  resolution : TargetResolution
  /-- Current, stale or unmatched. -/
  status : AckStatus
  /-- All seven validity checks: single resolved deviation, identifier and revision present,
  reference, approver and date. Independent of revision status. -/
  valid : Bool
  /-- Routes reaching the uniquely identified deviation; empty when `unresolved`. -/
  routes : List Nat
  /-- Explicit `unresolved` reach state, never invented route reach. -/
  unresolved : Bool
  deriving DecidableEq

/-- Seven-check validity of one record (`req~ssr-strict-ack-revision~1`,
`req~ssr-strict-ack-names-identifier~1`): a single resolved target, a supplied revision and the
three provenance values. -/
def ackValid (e : Evidence) (a : Ack) : Bool :=
  resolveAckTarget e a == .resolved && a.singleRevision.isSome && a.complete

/-- Complete acknowledgement inventory, retaining stale records and actual affected keys. -/
def ackRows (routes : List Route) (e : Evidence) : List AckRow :=
  e.acks.map fun a =>
    ⟨a, resolveAckTarget e a, ackStatus e a, ackValid e a,
      ((reachTarget e a).map fun i =>
        (routes.filter fun r => reached (effectiveRoute r e) i).map Route.routeId
          |>.eraseDups).getD [],
      (reachTarget e a).isNone⟩

/-- Preserve reached deviations and acknowledgement state independently of failure rows. A
deviation is covered only by a record that uniquely resolves to it at its current revision. -/
def deviationRows (routes : List Route) (e : Evidence) : List (Issue × Bool × List Nat) :=
  e.issues.filterMap fun i =>
    let affected :=
      (routes.filter fun r => reached (effectiveRoute r e) i).map Route.routeId |>.eraseDups
    if i.failure || affected.isEmpty then none else some (i, e.acks.any (covers e i), affected)

/-- Expand every known failure even if no route is affected. -/
def failureRows (routes : List Route) (e : Evidence) : List (Issue × List Nat) :=
  (e.issues.filter Issue.failure).map fun i =>
    (i, (routes.filter fun r => reached (effectiveRoute r e) i).map Route.routeId |>.eraseDups)

end UPProtocol.Safety
