import UPProtocol.Spec.Basics.Permits

/-!
# Prepared-route heap checks and startup reporting

## Main definitions
`inventory` lists both directions. `issues` collects causes. `startupReport` requires evidence.

## Main theorems
`admitted_exact`, `permit_survives`, `reason_applies` and scoped establishment checks.

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-route-class-checked~1`,
basics/resources/heap-refusals-and-reports.adoc:383–473,583–585,
`req~sdk-heap-missing-class-refused~1`, `req~sdk-heap-startup-report-class2-permit~1`,
`req~sdk-heap-startup-report-guarantee-status~1`,
basics/resources/resource-guarantees.adoc:29–76,107–207,257–347,
`req~sdk-guarantee-destructor-nothing-else~1`, `req~sdk-guarantee-policy-mechanism-established~1`,
basics/configurations.adoc, `req~sdk-owned-frame-extension-admitted-by-setup-checks~1`.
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

-- SPEC-GAP [A06-S06] Attachment is explicit for bindings. Other contributors are ambiguous.
/-- Compare a literal binding-only requirement against a per-part attachment interpretation. -/
inductive Attachment where
  /-- Only the explicit binding attachment clauses. -/
  | bindingOnly
  /-- Require independent attribution for every allocating middleware part. -/
  | eachPart
  deriving DecidableEq

/-- Mixed-route binding duties never depend on the route maximum. -/
def needsPermit (choice : Attachment) (actor : Actor) (c : HeapClass) : Bool :=
  decide (c = .class2PermittedMiddleware) && (binding actor || decide (choice = .eachPart))

/-- A complete permit is compared to the independently reached operations. -/
def covered (route : Nat) (site : Site) : Bool :=
  site.entry.middleware.any fun c =>
    site.entry.declaration.permit.any (matchesScope ⟨route, site.actor, c, reached site.entry⟩)

/-- Four independent guarantees plus separately requested process survival. -/
inductive Guarantee where
  /-- No abnormal cleanup. -/
  | cleanup
  /-- No waiting acquisition. -/
  | acquire
  /-- No waiting release. -/
  | release
  /-- Recoverable exhaustion. -/
  | recover
  /-- Process survival for the named scope. -/
  | survive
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
  | .survive =>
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

/-- Build both directional records, even for a receive-only wire. -/
def directions (w : Wire) : List Site :=
  [⟨.encode w.id, w.sends, w.encoder⟩, ⟨.decode w.id, w.receives, w.decoder⟩]

/-- The prepared route fixes the complete component graph used for declaration checks. -/
def inventory (r : Route) : List Site :=
  ⟨.binding r.transport.1, true, r.transport.2⟩ ::
    (r.wires.flatMap directions ++ r.providers.map (fun p => ⟨.provider p.1, true, p.2⟩))

/-- The maximum omits unused directions. Both declarations remain mandatory. -/
def derived (r : Route) : HeapClass :=
  highest (((inventory r).filter (·.used)).filterMap (·.entry.declaration.stated))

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
  | .survive => enforced req none s.acquisition && enforced req none s.disposition

/-- Only two destruction guarantees can follow from affirmative absence evidence alone. -/
def destruction (req : Requirement) (e : Entry) : Bool :=
  let ending := decide (req.property = .cleanup ∨ req.property = .release)
  match e.teardown with
  | .unknown => false
  | .absent => ending && e.endings.isEmpty
  | .code p =>
    (ending || decide (req.property = .survive)) && enforced req e.service p &&
      e.endings.all fun path => enforced req e.service path.policy

/-- A whole decoder also covers its nonallocating destructor, whenever relevant. -/
def teardownCovered (req : Requirement) (e : Entry) : Bool :=
  match req.actor, req.scope, req.property with
  | .decode _, .part, .cleanup | .decode _, .part, .release => destruction req e
  | .decode _, .part, .survive =>
    match e.teardown with
    | .unknown => false
    | .absent => e.endings.isEmpty
    | .code p => enforced req none p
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
  /-- Required scoped property unestablished. -/
  | conflict (req : Requirement)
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
    (if needsPermit choice site.actor level && !covered route site then [.permit] else [])

/-- Complete route and part findings. Inventory completeness precedes the used-direction fold. -/
def issues (r : Route) (choice : Attachment) : List Issue :=
  let routeFault := fun cause => Issue.mk r.id none cause
  let good := (r.wires.any fun w => w.sends || w.receives) &&
    decide (((inventory r).map (·.actor)).Nodup)
  (if good then [] else [routeFault .inventory]) ++
    ((inventory r).flatMap fun site =>
      (faults r.id r.native choice site).map (fun c => ⟨r.id, some site.actor, c⟩)) ++
    (compareClass (derived r) r.declared).map routeFault ++
    (r.lazyPrimitives.filter (fun id => !r.forced.contains id)).map
      (fun id => routeFault (.lazyState id)) ++
    (r.owned.filter (fun id => !r.native && !r.privateEndings.contains id)).map
      (fun id => routeFault (.ending id)) ++
    (r.guarantees.filter (fun g => g.required && !established r g)).map
      (fun g => ⟨r.id, some g.actor, .conflict g⟩)

/-- Only full coverage certifies a route. Binding-only output is a diagnostic comparison. -/
structure Prepared (r : Route) : Type where
  /-- All declaration, lifecycle and setup obligations have passed. -/
  checked : issues r .eachPart = []

/-- Produce a checked input or one applicable, attributable cause. -/
def prepare (r : Route) : Except Issue (Prepared r) :=
  match h : issues r .eachPart with
  | [] => .ok ⟨h⟩
  | i :: _ => .error i

/-- Store required, established and admitted separately for every scoped guarantee. -/
structure Coverage where
  /-- Includes the requested flag, operation scope and mechanism. -/
  request : Requirement
  /-- What the policy and mechanism establish. -/
  established : Bool
  /-- What the route relies on. -/
  admitted : Bool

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
  /-- Scope-specific guarantee results. -/
  scopes : List Coverage

/-- Type evidence also establishes unrequested destruction guarantees. Add each such scope
once when it was not already included among the explicit checks. -/
def assessed (r : Route) : List Requirement :=
  let implicitScopes := r.wires.flatMap fun wire =>
    [Guarantee.cleanup, .release].filterMap fun g =>
      let req : Requirement := ⟨.decode wire.id, .decoded, g, false, none⟩
      let present := r.guarantees.any fun other =>
        decide (other.actor = req.actor ∧ other.scope = req.scope ∧ other.property = g)
      if !present && established r req then some req else none
  r.guarantees ++ implicitScopes

/-- W637 retains binding permit details on mixed routes and separates exposure from failures. -/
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
    scopes := (assessed r).map fun g =>
      let holds := established r g
      ⟨g, holds, g.required && holds⟩ }

end UPProtocol.Basics.Heap
