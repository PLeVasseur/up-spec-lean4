import UPProtocol.Spec.Basics.Permits

/-!
# Prepared-route heap checks and startup reporting

## Main definitions
`inventory` lists both directions. `issues` collects causes. `startupReport` requires evidence.
`allocators` must agree with the route allocation declaration. `survives` composes process
survival over an explicit fault domain, separately from the four scoped guarantees.
`attachmentsValid` validates every supplied permit and `sharedFaults` reconciles each shared record
with its route. `derived?` forms the maximum only from complete declarations. Mechanism and service
evidence is indexed by coverage scope (`CoverageScope.covers`). `prepare` refuses with a `Refusal`
that keeps every issue and the `(true, false, false)` diagnostic entry of every failing scope.

## Main theorems
`admitted_exact`, `permit_survives`, `reason_applies` and scoped establishment checks.
`allocation_declared`, `undeclared_refused`, `survival_composed` and `survival_domain`.
`shared_reconciled`, `supplied_permits_valid`, `refusal_complete`, `runtime_rows_ignore_setup`,
`survival_resolved` and `permit_identity` (in `UPProtocol.Thm.Basics.HeapClasses`).

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-route-class-checked~2`,
basics/resources/heap-refusals-and-reports.adoc:383–473,583–585,
`req~sdk-heap-missing-class-refused~3`, `req~sdk-heap-startup-report-class2-permit~3`,
`req~sdk-heap-startup-report-guarantee-status~3`,
basics/resources/resource-guarantees.adoc:29–77,108–208,258–348,
`def~sdk-guarantee-scope-status~3`, `def~sdk-guarantee-refusal-record~1`,
`req~sdk-guarantee-setup-refusal-diagnostic~1`, `req~sdk-guarantee-deployed-scope~1`,
`req~sdk-guarantee-destructor-nothing-else~1`, `req~sdk-guarantee-policy-mechanism-established~1`,
basics/configurations.adoc, `req~sdk-owned-frame-extension-admitted-by-setup-checks~2`.
-/

namespace UPProtocol.Basics.Heap

open HeapClass

/-- Class order for comparing declarations. -/
def rank : HeapClass → Nat
  | .class1NoHeap => 1
  | .class2PermittedMiddleware => 2
  | .class3SerializedAllocation => 3

/-- Maximum of the declarations. The empty tail contributes no allocation. -/
def highest : List HeapClass → HeapClass
  | [] => .class1NoHeap
  | c :: cs =>
    let tail := highest cs
    if rank tail ≤ rank c then c else tail

/-- One declaration supplied by a part. Missing fields do not confer defaults. -/
structure Declaration where
  /-- Stated class for this part and direction. -/
  stated : Option HeapClass
  /-- Named dependencies. -/
  dependencies : List Nat := []
  /-- Named allocator-domain pairs. -/
  domains : List (Nat × Nat) := []
  /-- Per-path contract disclosures. -/
  paths : List Path := []
  /-- Provider policy including setup-only use and nonallocating providers. -/
  policy : Option Policy := none
  /-- Permit attached to this part. -/
  permit : Option Permit := none
  /-- Shared named permit record referenced on the same route. -/
  shared : Option Shared := none
  deriving DecidableEq

/-- Whether ending a decoded value runs any code, independent of allocation. -/
inductive Teardown where
  /-- The type has not been audited. -/
  | unknown
  /-- Positive type evidence of no teardown code. -/
  | absent
  /-- Code runs, possibly without any heap access. -/
  | code (policy : Policy)

/-- Callers that must be transitively isolated from deferred cleanup (SG6–SG12). -/
inductive Protected where
  /-- Bounded operations. -/
  | bounded
  /-- Other ownership releases. -/
  | releases
  /-- Transfers. -/
  | transfers
  /-- Accounting. -/
  | accounting
  /-- Health observation. -/
  | health
  /-- Unrelated slot returns. -/
  | slots
  deriving DecidableEq

/-- Reviewed service evidence covers the entire ending path of this site. -/
structure Service where
  /-- Identity of the independent cleanup mechanism. -/
  id : Nat
  /-- Caller-side wait policy, distinguished from physical return. -/
  handoff : Wait
  /-- Holds the route charge up to physical completion. -/
  chargedUntilCompletion : Bool
  /-- Proven transitive isolation for the listed caller categories. -/
  isolated : List Protected

/-- No required category may be absent from the isolation review. -/
def Service.valid (s : Service) : Bool :=
  decide (s.handoff = .immediate) && s.chargedUntilCompletion &&
  [Protected.bounded, .releases, .transfers, .accounting, .health, .slots].all
    (fun k => decide (k ∈ s.isolated))

/-- Independent deployment inventory and the declaration submitted for it. -/
structure Entry where
  /-- Reached dependencies in canonical inventory order. -/
  dependencies : List Nat := []
  /-- Reached allocation, growth, shrink, release and other lifecycle paths. -/
  paths : List Path := []
  /-- Additional replacement, destruction and deferred-return paths. -/
  endings : List Path := []
  /-- Actual build for middleware allocation, absent for direct code. -/
  middleware : Option Configuration := none
  /-- Stated contract of a provider or source, including setup-only providers. -/
  providerPolicy : Option Policy := none
  /-- Allocation permission would extend to shared native metadata. -/
  sharedAllocation : Bool := false
  /-- No inference from the number of allocation paths. -/
  teardown : Teardown := .unknown
  /-- Optional reviewed alternative to direct physical release. -/
  service : Option Service := none
  /-- Missing declaration is independent of use. -/
  declaration : Declaration

/-- A wire cannot omit its unused direction from the inventory. -/
structure Wire where
  /-- Installed identity. -/
  id : Nat
  /-- Encoder deployment and declarations. -/
  encoder : Entry
  /-- Decoder deployment and declarations, including destruction. -/
  decoder : Entry
  /-- Encoding used by this route. -/
  sends : Bool
  /-- Decoding used by this route. -/
  receives : Bool

/-- An attributed inventory entry. -/
structure Site where
  /-- Identity including wire direction. -/
  actor : Actor
  /-- Whether to include this entry in the route maximum. -/
  used : Bool
  /-- Both expected and supplied data. -/
  entry : Entry

/-- The binding is a unique contributor on every route. -/
def binding : Actor → Bool
  | .binding _ => true
  | _ => false

/-- Full allocator lifetime, including decoded destruction or deferred cleanup. -/
def reached (e : Entry) : List Path := e.paths ++ e.endings

/-- Derive the class from the prepared lifecycle and middleware location. -/
def actual (e : Entry) : HeapClass :=
  if (reached e).isEmpty then .class1NoHeap
  else if e.middleware.isSome then .class2PermittedMiddleware else .class3SerializedAllocation

/-- `req~sdk-heap-class2-permit~2` requires a permit from every Class 2 binding, used wire
direction and used provider (`eachPart`). `bindingOnly` is a deliberate negative control that
omits non-binding declarers; it never certifies a route. -/
inductive Attachment where
  /-- Only the explicit binding attachment clauses. -/
  | bindingOnly
  /-- Require independent attribution for every allocating middleware part. -/
  | eachPart
  deriving DecidableEq

/-- Mixed-route binding duties never depend on the route maximum. -/
def needsPermit (choice : Attachment) (actor : Actor) (c : HeapClass) : Bool :=
  decide (c = .class2PermittedMiddleware) && (binding actor || decide (choice = .eachPart))

/-- The exact scope a permit must cover for one site: route, part and direction, admitted
middleware, every reached operation and every reached dependency of the deployment. -/
def siteScope (route : Nat) (site : Site) (c : Configuration) : Scope :=
  ⟨route, site.actor, c, reached site.entry, site.entry.dependencies⟩

/-- An attached permit or a referenced shared permit covers this exact scope. This is the
"at least one cover" half of permit validation; `suppliedJustified` is the other half. -/
def coveredBy (sc : Scope) (d : Declaration) : Bool :=
  d.permit.any (matchesScope sc) || d.shared.any (Shared.covers sc)

/-- A complete permit is compared to the independently reached operations and dependencies. -/
def covered (route : Nat) (site : Site) : Bool :=
  site.entry.middleware.any fun c => coveredBy (siteScope route site c) site.entry.declaration

/-- Every supplied permit is part of the active declaration and must itself be justified for the
exact scope: a declaration that supplies both a direct attachment and a shared reference is valid
only when both cover the scope, so a valid shared reference can never mask an unjustified direct
permit (and conversely). A declaration that supplies one permit is checked by `coveredBy` alone. -/
def suppliedJustified (sc : Scope) (d : Declaration) : Bool :=
  match d.permit, d.shared with
  | some p, some sh => matchesScope sc p && sh.covers sc
  | _, _ => true

/-- Every permit supplied by a site's declaration is justified for that site's exact scope. -/
def attachmentsValid (route : Nat) (site : Site) : Bool :=
  site.entry.middleware.all fun c =>
    suppliedJustified (siteScope route site c) site.entry.declaration

/-- The four closed resource guarantees. Process survival is not a scoped guarantee row. It is
a separate composed result over a whole fault domain (`SurvivalClaim`, `survives`). -/
inductive Guarantee where
  /-- No abnormal cleanup. -/
  | cleanup
  /-- No waiting acquisition. -/
  | acquire
  /-- No waiting release. -/
  | release
  /-- Recoverable exhaustion. -/
  | recover
  deriving DecidableEq

/-- Unknowns do not establish stronger guarantees. -/
def supports (p : Policy) : Guarantee → Bool
  | .cleanup => [p.destruction, p.releasing, p.cleanup].all fun e =>
    decide (e.abnormal = some false ∧ e.processExit = some false)
  | .acquire => decide (p.acquisition = .immediate)
  | .release => decide (p.release = .immediate ∧ p.retirement = .immediate)
  | .recover =>
    p.exhaustion.any (fun c => decide (c ≠ .ok)) &&
      decide (p.processLoss = some false ∧ p.abnormalLoss = some false)

/-- Local fact about one policy: none of its endings or losses terminates the process. This is
never a process survival result by itself (resource-guarantees.adoc:364–368). -/
def localNonTermination (p : Policy) : Bool :=
  decide (p.processLoss = some false) &&
    [p.destruction, p.releasing, p.cleanup].all (fun e => decide (e.processExit = some false))

/-- Different scopes must never borrow evidence from each other. -/
inductive CoverageScope where
  /-- All runtime operations of the part. -/
  | part
  /-- One identified allocator operation on that part. -/
  | trigger (id : Nat)
  /-- Only destruction of a decoded value. -/
  | decoded
  /-- Startup acquisition and disposition on failure, outside runtime class derivation. -/
  | startup
  deriving DecidableEq

/-- Explicit coverage evidence for reusing mechanism evidence recorded for scope `outer` as
evidence for scope `inner` of the same part: the whole runtime part covers each of its runtime
operations, an operation or decoded-value scope covers only itself, and startup covers only startup.
Runtime and startup scopes never cover each other. -/
def CoverageScope.covers : CoverageScope → CoverageScope → Bool
  | .part, .part | .part, .trigger _ | .part, .decoded => true
  | .trigger a, .trigger b => a == b
  | .decoded, .decoded => true
  | .startup, .startup => true
  | _, _ => false

/-- Scoped guarantee and independent mechanism evidence. -/
structure Requirement where
  /-- Which part and direction this request covers. -/
  actor : Actor
  /-- The exact operations covered by this request. -/
  scope : CoverageScope
  /-- Property under review. -/
  property : Guarantee
  /-- Explicit demand, independent of actual support. -/
  required : Bool
  /-- Reviewed enforcing mechanism identity, if any. -/
  mechanism : Option Nat
  deriving DecidableEq

/-- Policies include all outcomes setup cannot exclude, even for startup-only backing. -/
structure SetupSite where
  /-- Startup source or provider. -/
  actor : Actor
  /-- Acquisition and exhaustion policy. -/
  acquisition : Policy
  /-- Disposition after failure, including all cleanup dependencies. -/
  disposition : Policy
  /-- Optional isolated service for the disposition path. -/
  service : Option Service := none

/-- Process survival is a composed claim over an explicit fault domain, never a scoped row. -/
structure SurvivalClaim where
  /-- Every actor whose faults the claim covers. It must include each used and setup part. -/
  domain : List Actor
  /-- Explicit demand, independent of whether the composition holds. -/
  required : Bool
  deriving DecidableEq

/-- Reviewed runtime enforcing mechanism evidence for one whole part and guarantee, independent of
requests. Its recorded scope is `.part`: it covers that part's runtime operations only (each
trigger and the decoded-value scope included) and is never evidence for a startup scope. -/
structure Mechanism where
  /-- Part and direction the mechanism covers. -/
  actor : Actor
  /-- Guarantee the mechanism enforces. -/
  property : Guarantee
  /-- Mechanism identity. -/
  id : Nat
  deriving DecidableEq

/-- Reviewed enforcing mechanism evidence indexed by part, exact recorded scope and guarantee. It
is reused for another scope of the same part only under `CoverageScope.covers`. -/
structure ScopedMechanism where
  /-- Part and direction the mechanism covers. -/
  actor : Actor
  /-- Exact scope the review covered. -/
  scope : CoverageScope
  /-- Guarantee the mechanism enforces. -/
  property : Guarantee
  /-- Mechanism identity. -/
  id : Nat
  deriving DecidableEq

/-- Setup data is separate from the route's own declaration. -/
structure Route where
  /-- Stable input index used even for anonymous submissions. -/
  id : Nat
  /-- Native route restrictions. -/
  native : Bool
  /-- Proposed class. -/
  declared : Option HeapClass
  /-- Installed binding with route-specific data. -/
  transport : Nat × Entry
  /-- Independent prepared wire inventory. -/
  wires : List Wire
  /-- Every runtime provider on the route. -/
  providers : List (Nat × Entry) := []
  /-- Setup-only sources and providers, including all nonexcluded contract outcomes. -/
  setup : List SetupSite := []
  /-- Reachable primitives requiring eager initialization. -/
  lazyPrimitives : List Nat := []
  /-- Forced before runtime. -/
  forced : List Nat := []
  /-- Values whose ending path must be non-native and non-shared. -/
  owned : List Nat := []
  /-- Private ending paths offered, indexed by owned value. -/
  privateEndings : List Nat := []
  /-- Requested and optional guarantee scopes. -/
  guarantees : List Requirement := []
  /-- Route-level allocation declaration keyed by part and direction. Every used part
  whose prepared lifecycle allocates must be named here, independently of any class maximum. -/
  allocating : List Actor
  /-- Separately requested process survival results. -/
  survival : List SurvivalClaim := []
  /-- Reviewed runtime whole-part enforcing mechanisms recorded at setup independently of any
  request. -/
  mechanisms : List Mechanism := []
  /-- Reviewed enforcing mechanisms with an explicit recorded scope, including startup scopes. -/
  scopedMechanisms : List ScopedMechanism := []

/-- Build both directional records, even for a receive-only wire. -/
def directions (w : Wire) : List Site :=
  [⟨.encode w.id, w.sends, w.encoder⟩, ⟨.decode w.id, w.receives, w.decoder⟩]

/-- The prepared route fixes the complete component graph used for declaration checks. -/
def inventory (r : Route) : List Site :=
  ⟨.binding r.transport.1, true, r.transport.2⟩ ::
    (r.wires.flatMap directions ++ r.providers.map (fun p => ⟨.provider p.1, true, p.2⟩))

/-- The maximum omits unused directions. Both declarations remain mandatory. This fold skips a
used part that states no class, so it is meaningful only when `derived?` is `some`; checks and
reports compare against `derived?`. -/
def derived (r : Route) : HeapClass :=
  highest (((inventory r).filter (·.used)).filterMap (·.entry.declaration.stated))

/-- The route maximum, formed only after every used part states its class. A used part with no
stated class leaves the maximum unavailable rather than silently dropping that part. -/
def derived? (r : Route) : Option HeapClass :=
  (((inventory r).filter (·.used)).mapM fun (s : Site) => s.entry.declaration.stated).map highest

/-- Each used part that references a shared record and has admitted middleware, paired with its
exact scope derived from the independent inventory. -/
def sharedParticipants (r : Route) : List (Shared × Scope) :=
  ((inventory r).filter (·.used)).filterMap fun s =>
    match s.entry.middleware, s.entry.declaration.shared with
    | some c, some sh => some (sh, siteScope r.id s c)
    | _, _ => none

/-- The actual participants referencing the shared name `name` on this route. -/
def participantsOf (r : Route) (name : String) : List (Shared × Scope) :=
  (sharedParticipants r).filter (·.1.name == name)

/-- A shared name resolves to one immutable route record: every referencing participant cites
the identical record, and that record reconciles with the complete participating scopes. -/
def sharedReconciled (r : Route) (name : String) : Bool :=
  let refs := participantsOf r name
  refs.all (fun x => refs.all fun y => decide (x.1 = y.1)) &&
    refs.all fun x => x.1.reconciles (refs.map (·.2))

/-- Used parts whose prepared lifecycle actually allocates, by part and direction. -/
def allocators (r : Route) : List Actor :=
  ((inventory r).filter fun s => s.used && decide (actual s.entry ≠ .class1NoHeap)).map (·.actor)

/-- A used decoder's teardown is part of its exposure. Unaudited teardown might terminate. -/
def teardownLocal (s : Site) : Bool :=
  match s.actor with
  | .decode _ =>
    match s.entry.teardown with
    | .unknown => false
    | .absent => true
    | .code p => localNonTermination p
  | _ => true

/-- A covered provider's stated and declared policies are both present and locally
non-terminating, including cleanup, whether or not any of its paths allocate. Other
parts have no provider-wide policy to check. -/
def providerLocal (s : Site) : Bool :=
  match s.actor with
  | .provider _ =>
    s.entry.providerPolicy.any localNonTermination &&
      s.entry.declaration.policy.any localNonTermination
  | _ => s.entry.providerPolicy.all localNonTermination

/-- One operation in a survival claim's fault set that can end the process, or a part the
claimed domain omits. -/
inductive Exposed where
  /-- A used or setup part outside the claimed domain. -/
  | outside (actor : Actor)
  /-- A reached allocation, growth, release or ending path. -/
  | path (actor : Actor) (trigger : Nat)
  /-- Decoded-value teardown that is unaudited or can end the process. -/
  | teardown (actor : Actor)
  /-- A provider-wide policy, including cleanup, that is absent or can end the process. -/
  | provider (actor : Actor)
  /-- Startup acquisition or failure disposition. -/
  | setup (actor : Actor)
  /-- A domain member that resolves to no inventory part or setup site of the route, so no
  explicit policy for it is known. -/
  | unresolved (actor : Actor)
  deriving DecidableEq

/-- A named actor resolves to an explicit inventory part or setup site of the route. -/
def resolved (r : Route) (a : Actor) : Bool :=
  (inventory r).any (fun s => decide (s.actor = a)) || r.setup.any (fun s => decide (s.actor = a))

/-- The fault set of a claim is every used part and setup site of the route, with every reached
path, teardown, provider policy and setup policy, plus every named domain member that resolves to
no explicit part or setup policy. This lists each exposed operation. -/
def exposures (r : Route) (c : SurvivalClaim) : List Exposed :=
  ((inventory r).filter (·.used)).flatMap (fun s =>
    (if c.domain.contains s.actor then [] else [.outside s.actor]) ++
    ((reached s.entry).filter (fun p => !localNonTermination p.policy)).map
      (fun p => .path s.actor p.trigger) ++
    (if teardownLocal s then [] else [.teardown s.actor]) ++
    (if providerLocal s then [] else [.provider s.actor])) ++
  r.setup.flatMap (fun s =>
    (if c.domain.contains s.actor then [] else [.outside s.actor]) ++
    (if localNonTermination s.acquisition && localNonTermination s.disposition then []
     else [.setup s.actor])) ++
  (c.domain.filter (fun a => !resolved r a)).map .unresolved

/-- Composition: the claimed domain covers the whole fault set and no operation in it can end
the process. A binding-only local fact never suffices. -/
def survives (r : Route) (c : SurvivalClaim) : Bool := (exposures r c).isEmpty

/-- Alternative service proof for release alone. Its reviewer must name this service. -/
def serviced (req : Requirement) (service : Option Service) : Bool :=
  decide (req.property = .release) &&
    service.any (fun s => decide (req.mechanism = some s.id) && s.valid)

/-- A mechanism ID alone cannot exclude waiting or any other contradictory policy. -/
def enforced (req : Requirement) (service : Option Service) (p : Policy) : Bool :=
  req.mechanism.isSome && (supports p req.property || serviced req service)

/-- Setup checks acquisition and failure disposition independently of the runtime maximum. -/
def setupSupports (req : Requirement) (s : SetupSite) : Bool :=
  match req.property with
  | .acquire | .recover => enforced req none s.acquisition
  | .cleanup | .release => enforced req s.service s.disposition

/-- Only two destruction guarantees can follow from affirmative absence evidence alone. -/
def destruction (req : Requirement) (e : Entry) : Bool :=
  let ending := decide (req.property = .cleanup ∨ req.property = .release)
  match e.teardown with
  | .unknown => false
  | .absent => ending && e.endings.isEmpty
  | .code p =>
    ending && enforced req e.service p &&
      e.endings.all fun path => enforced req e.service path.policy

/-- A whole decoder also covers its nonallocating destructor, whenever relevant. -/
def teardownCovered (req : Requirement) (e : Entry) : Bool :=
  match req.actor, req.scope, req.property with
  | .decode _, .part, .cleanup | .decode _, .part, .release => destruction req e
  | _, _, _ => true

/-- A narrower operation never cancels an adverse provider-wide declaration here. -/
def runtimeSupports (req : Requirement) (e : Entry) : Bool :=
  let checkPolicy := enforced req e.service
  let paths := (reached e).filter fun p =>
    match req.scope with
    | .trigger n => n == p.trigger
    | _ => true
  let providerOk := match req.actor with
    | .provider _ => e.providerPolicy.any checkPolicy && e.declaration.policy.any checkPolicy
    | _ => !paths.isEmpty
  providerOk && (decide (req.scope = .part) || !paths.isEmpty) &&
    paths.all (fun p => checkPolicy p.policy) && teardownCovered req e

/-- Setup-only resources are considered here, never in the route class fold. -/
def established (r : Route) (req : Requirement) : Bool :=
  match req.scope with
  | .startup =>
    let sites := r.setup.filter fun s => decide (s.actor = req.actor)
    match req.actor with
    | .source _ | .provider _ => !sites.isEmpty && sites.all (setupSupports req)
    | _ => false
  | .decoded => (inventory r).any fun s =>
    s.used && decide (s.actor = req.actor) &&
      match s.actor with
      | .decode _ => destruction req s.entry
      | _ => false
  | .part | .trigger _ => (inventory r).any fun s =>
    s.used && decide (s.actor = req.actor) && runtimeSupports req s.entry

/-- Exact reporting key for one guarantee in one scope (`def~sdk-guarantee-scope-status~3`).
Demands are merged by this key, so one scope never receives two rows. -/
structure ScopeKey where
  /-- Part and direction. -/
  actor : Actor
  /-- Exact covered operations. -/
  scope : CoverageScope
  /-- Guarantee under review. -/
  property : Guarantee
  deriving DecidableEq

/-- The key a request is merged under. -/
def Requirement.key (q : Requirement) : ScopeKey := ⟨q.actor, q.scope, q.property⟩

/-- Order-preserving duplicate removal. The last occurrence of each value is kept. -/
def uniq {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ uniq as then uniq as else a :: uniq as

/-- The four guarantees, in a fixed order. -/
def allGuarantees : List Guarantee := [.cleanup, .acquire, .release, .recover]

/-- Runtime scopes that can apply to a used site: the whole part, each reached trigger, and the
decoded-value scope of a decoder. -/
def runtimeScopes (s : Site) : List CoverageScope :=
  .part :: (reached s.entry).map (fun p => .trigger p.trigger) ++
    match s.actor with
    | .decode _ => [.decoded]
    | _ => []

/-- Every applicable scope key of a route, enumerated from the prepared inventory and the setup
sites independently of any request, plus every requested key. -/
def candidates (r : Route) : List ScopeKey :=
  uniq (r.guarantees.map Requirement.key ++
    ((inventory r).filter (·.used)).flatMap (fun s =>
      (runtimeScopes s).flatMap fun sc => allGuarantees.map fun g => ⟨s.actor, sc, g⟩) ++
    r.setup.flatMap (fun s => allGuarantees.map fun g => ⟨s.actor, .startup, g⟩))

/-- Any request for this key states a demand. -/
def keyRequired (r : Route) (k : ScopeKey) : Bool :=
  r.guarantees.any fun q => decide (q.key = k) && q.required

/-- Mechanism identities named by a request for this key. -/
def requestedMechanisms (r : Route) (k : ScopeKey) : List (Option Nat) :=
  (r.guarantees.filter (fun q => decide (q.key = k))).map (·.mechanism)

/-- Reviewed mechanisms recorded at setup for this part and property whose recorded scope covers
the key's scope, independent of requests. Whole-part runtime mechanisms cover runtime scopes
only. -/
def recordedMechanisms (r : Route) (k : ScopeKey) : List (Option Nat) :=
  (r.mechanisms.filter (fun m => decide (m.actor = k.actor ∧ m.property = k.property) &&
      CoverageScope.part.covers k.scope)).map (fun m => some m.id) ++
    (r.scopedMechanisms.filter (fun m => decide (m.actor = k.actor ∧ m.property = k.property) &&
      m.scope.covers k.scope)).map (fun m => some m.id)

/-- Release services available to a key's scope: runtime scopes draw only on the services of the
part's runtime inventory entry, and a startup scope draws only on its setup sites' disposition
services. Startup evidence never reaches a runtime row, and runtime evidence never a startup row. -/
def scopedServices (r : Route) (k : ScopeKey) : List Service :=
  if k.scope = .startup then
    (r.setup.filter (fun s => decide (s.actor = k.actor))).filterMap (·.service)
  else ((inventory r).filter (fun s => decide (s.actor = k.actor))).filterMap (·.entry.service)

/-- Reviewed release services of this part in the key's scope. Only a valid service, and only for
the release guarantee, is evidence; an unrelated or invalid service never changes any key. -/
def serviceMechanisms (r : Route) (k : ScopeKey) : List (Option Nat) :=
  if k.property = .release then
    (scopedServices r k).filterMap fun svc => if svc.valid then some (some svc.id) else none
  else []

/-- Mechanism evidence for one key, resolved once per part, scope and guarantee: no mechanism,
each mechanism named by a request for the key, each recorded mechanism of the part and property
whose scope covers the key, and each valid release service of the part in the key's scope. -/
def mechanismsFor (r : Route) (k : ScopeKey) : List (Option Nat) :=
  none :: requestedMechanisms r k ++ recordedMechanisms r k ++ serviceMechanisms r k

/-- The request evaluated for a key with one candidate mechanism. -/
def probe (r : Route) (k : ScopeKey) (m : Option Nat) : Requirement :=
  ⟨k.actor, k.scope, k.property, keyRequired r k, m⟩

/-- Established when some recorded mechanism establishes the key. -/
def keyEstablished (r : Route) (k : ScopeKey) : Bool :=
  (mechanismsFor r k).any fun m => established r (probe r k m)

/-- The establishing mechanism, if any. -/
def keyMechanism (r : Route) (k : ScopeKey) : Option Nat :=
  ((mechanismsFor r k).find? fun m => established r (probe r k m)).getD none

/-- Required keys left unestablished by the same per-key resolution the report uses: setup,
refusal flags and the status rows never disagree. -/
def conflicts (r : Route) : List ScopeKey :=
  (uniq (r.guarantees.map Requirement.key)).filter fun k => keyRequired r k && !keyEstablished r k

/-- A refusal identifies the precise field and affected component where applicable. -/
inductive Cause where
  /-- No used wire or repeated actor. -/
  | inventory
  /-- Missing declaration. -/
  | missingClass
  /-- Mismatch with observed allocation or route maximum. -/
  | mismatch (expected stated : HeapClass)
  /-- Dependency inventory differs. -/
  | dependency
  /-- Allocator/domain pairs differ. -/
  | allocator
  /-- Missing or mismatched path contract. -/
  | policy
  /-- Missing or inapplicable permit. -/
  | permit
  /-- Native allocation outside binding middleware. -/
  | nativeAllocation
  /-- Attempt to allocate shared native metadata. -/
  | shared
  /-- First-use primitive left on a reachable runtime path. -/
  | lazyState (primitive : Nat)
  /-- No exclusive ending path. -/
  | ending (value : Nat)
  /-- Required scope key whose shared evidence resolution is unestablished. -/
  | conflict (key : ScopeKey)
  /-- A used allocating part is absent from the route allocation declaration. -/
  | undeclaredAllocation
  /-- The route declares an allocation for a part that is unused or does not allocate. -/
  | spuriousAllocation
  /-- A required process survival composition does not hold, naming the exposed operations. -/
  | survival (claim : SurvivalClaim) (exposed : List Exposed)
  /-- The participants referencing this shared permit name cite differing records, or the record
  does not reconcile with the complete participating scopes of the route. -/
  | sharedRecord (name : String)
  deriving DecidableEq

/-- Route, direction or part, and failing field. No universal order is presumed. -/
structure Issue where
  /-- Stable route input index. -/
  route : Nat
  /-- None only for a route-wide error. -/
  part : Option Actor
  /-- Concrete cause. -/
  cause : Cause
  deriving DecidableEq

/-- Distinguish absent class from overstatement and understatement. -/
def compareClass (expected : HeapClass) : Option HeapClass → List Cause
  | none => [.missingClass]
  | some c => if c = expected then [] else [.mismatch expected c]

/-- Collect every applicable declaration failure before selecting a refusal. -/
def faults (route : Nat) (native : Bool) (choice : Attachment) (site : Site) : List Cause :=
  let e := site.entry
  let d := e.declaration
  let paths := reached e
  let level := actual e
  let providerOk := match site.actor with
    | .provider _ => e.providerPolicy.isSome && decide (d.policy = e.providerPolicy)
    | _ => true
  let illegal := native && site.used && decide (level ≠ .class1NoHeap) &&
    !(binding site.actor && decide (level = .class2PermittedMiddleware))
  compareClass level d.stated ++
    (if d.dependencies ≠ e.dependencies then [.dependency] else []) ++
    (if d.domains ≠ paths.map (fun p => (p.allocator, p.domain)) then [.allocator] else []) ++
    (if d.paths ≠ paths ∨ !providerOk then [.policy] else []) ++
    (if illegal then [.nativeAllocation] else []) ++
    (if site.used && e.sharedAllocation then [.shared] else []) ++
    (if site.used && needsPermit choice site.actor level &&
        (!covered route site || !attachmentsValid route site) then [.permit]
     else [])

/-- Each shared permit name on the route that does not resolve to one reconciled record. -/
def sharedFaults (r : Route) : List Issue :=
  ((uniq ((sharedParticipants r).map (·.1.name))).filter (fun n => !sharedReconciled r n)).map
    fun n => ⟨r.id, none, .sharedRecord n⟩

/-- Complete route and part findings. Inventory completeness precedes the used-direction fold.
The route maximum is compared only when every used part states a class; a missing class is
already attributed to its part, so no secondary mismatch against an unavailable maximum arises. -/
def issues (r : Route) (choice : Attachment) : List Issue :=
  let routeFault := fun cause => Issue.mk r.id none cause
  let good := (r.wires.any fun w => w.sends || w.receives) &&
    decide (((inventory r).map (·.actor)).Nodup)
  (if good then [] else [routeFault .inventory]) ++
    ((inventory r).flatMap fun site =>
      (faults r.id r.native choice site).map (fun c => ⟨r.id, some site.actor, c⟩)) ++
    ((derived? r).elim [] (fun m => compareClass m r.declared)).map routeFault ++
    (r.lazyPrimitives.filter (fun id => !r.forced.contains id)).map
      (fun id => routeFault (.lazyState id)) ++
    (r.owned.filter (fun id => !r.native && !r.privateEndings.contains id)).map
      (fun id => routeFault (.ending id)) ++
    (conflicts r).map (fun k => ⟨r.id, some k.actor, .conflict k⟩) ++
    ((allocators r).filter (fun a => !r.allocating.contains a)).map
      (fun a => ⟨r.id, some a, .undeclaredAllocation⟩) ++
    (r.allocating.filter (fun a => !(allocators r).contains a)).map
      (fun a => ⟨r.id, some a, .spuriousAllocation⟩) ++
    (r.survival.filter (fun c => c.required && !survives r c)).map
      (fun c => routeFault (.survival c (exposures r c))) ++
    sharedFaults r

/-- Store required, established and admitted separately for every scoped guarantee. -/
structure Coverage where
  /-- Includes the requested flag, operation scope and mechanism. -/
  request : Requirement
  /-- What the policy and mechanism establish. -/
  established : Bool
  /-- What the route relies on. -/
  admitted : Bool

/-- `def~sdk-guarantee-scope-status~3`: required, established and admitted for one key.
Admitted holds exactly when required and established, and only once preparation has succeeded. -/
def statusRow (r : Route) (k : ScopeKey) : Coverage :=
  ⟨probe r k (keyMechanism r k), keyEstablished r k,
    keyRequired r k && keyEstablished r k && (issues r .eachPart).isEmpty⟩

/-- A scope is active when it is required or established. Inactive scopes may be omitted. -/
def active (r : Route) (k : ScopeKey) : Bool := keyRequired r k || keyEstablished r k

/-- Setup refusal diagnostic (`def~sdk-guarantee-refusal-record~1`,
`req~sdk-guarantee-setup-refusal-diagnostic~1`): the refused route by name, every applicable issue
(setup conflicts and transition faults together, none dropped), and one entry for every failing
required scope, each carrying its own `(true, false, false)` status row. -/
structure Refusal where
  /-- Refused route by its stable input index. -/
  route : Nat
  /-- Every attributable issue, in the order `issues` computes them. -/
  issues : List Issue
  /-- One status row per failing required scope; never a startup report. -/
  diagnostic : List Coverage

/-- The structured refusal of a route: all issues and a diagnostic entry for each conflict. -/
def refusal (r : Route) : Refusal :=
  ⟨r.id, issues r .eachPart, (conflicts r).map (statusRow r)⟩

/-- Only full coverage certifies a route. Binding-only output is a diagnostic comparison. -/
structure Prepared (r : Route) : Type where
  /-- All declaration, lifecycle and setup obligations have passed. -/
  checked : issues r .eachPart = []

/-- Produce a checked input or the complete structured refusal. The caller observes every
issue and every failing scope with its status, never only the first issue. -/
def prepare (r : Route) : Except Refusal (Prepared r) :=
  match h : issues r .eachPart with
  | [] => .ok ⟨h⟩
  | _ :: _ => .error (refusal r)

/-- Reported permit identity (`req~sdk-heap-startup-report-class2-permit~3`): the permit name
together with its validated exact middleware build, version/patch and configuration. -/
structure PermitIdentity where
  /-- Permit name. -/
  name : String
  /-- Exact middleware build. -/
  build : String
  /-- Exact version and patch. -/
  patch : String
  /-- Exact configuration. -/
  config : String
  deriving DecidableEq

/-- Identity of a validated configuration under a permit name. -/
def PermitIdentity.of (name : String) (c : Configuration) : PermitIdentity :=
  ⟨name, c.build, c.patch, c.config⟩

/-- Every named permit carried by a used Class 2 part, keyed by part and direction: a direct
permit with its own validated record and a shared reference with the part's validated scope. -/
def permitIdentities (r : Route) : List (Actor × PermitIdentity) :=
  ((inventory r).filter fun s => s.used && decide (actual s.entry = .class2PermittedMiddleware))
    |>.flatMap fun s => match s.entry.middleware with
      | none => []
      | some c =>
        s.entry.declaration.permit.toList.map (fun p => (s.actor, .of p.name p.scope.config)) ++
          s.entry.declaration.shared.toList.map (fun sh => (s.actor, .of sh.name c))

/-- Startup report retaining exact accepted records, including setup-only dependencies. -/
structure Report where
  /-- Route index. -/
  route : Nat
  /-- Verified maximum among used parts. -/
  level : HeapClass
  /-- Full directional listing, allocator and dependency identities, contracts and permits. -/
  sites : List Site
  /-- Any allocating wire direction in use. -/
  wireAllocates : Bool
  /-- Any binding allocation. -/
  bindingAllocates : Bool
  /-- Any runtime provider allocation. -/
  providerAllocates : Bool
  /-- Source and provider policies even when used only at setup. -/
  setup : List SetupSite
  /-- Possible process loss including explicit uncertainty. -/
  exposure : List (Actor × Path)
  /-- Known exhaustion results, separate from possible process loss. -/
  failures : List (Actor × Path)
  /-- Scope-specific guarantee results: one row per active key, never two for one key. -/
  scopes : List Coverage
  /-- Route allocation declaration, by part and direction. -/
  allocating : List Actor
  /-- Composed survival results, separate from the four scoped guarantees. -/
  survival : List (SurvivalClaim × Bool)
  /-- Identity of every named Class 2 permit, keyed by covered part and direction. -/
  permits : List (Actor × PermitIdentity)

/-- The startup report retains binding permit details on mixed routes and separates exposure
from failures. -/
def startupReport (r : Route) (_witness : Prepared r) : Report :=
  let sites := inventory r
  let paths := (sites.filter (·.used)).flatMap fun site =>
    (reached site.entry).map (fun path => (site.actor, path))
  let wires := r.wires.any fun w =>
    w.sends && !(reached w.encoder).isEmpty || w.receives && !(reached w.decoder).isEmpty
  { route := r.id, level := derived r, sites, wireAllocates := wires
    bindingAllocates := !(reached r.transport.2).isEmpty
    providerAllocates := r.providers.any (fun p => !(reached p.2).isEmpty)
    setup := r.setup
    exposure := paths.filter (fun x => x.2.policy.processLoss != some false)
    failures := paths.filter (fun x => x.2.policy.exhaustion.isSome)
    scopes := ((candidates r).filter (active r)).map (statusRow r)
    allocating := r.allocating
    survival := r.survival.map fun c => (c, survives r c)
    permits := permitIdentities r }

end UPProtocol.Basics.Heap
