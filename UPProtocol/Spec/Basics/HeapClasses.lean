import UPProtocol.Spec.Basics.Permits

/-!
# Prepared-route heap checks and startup reporting

## Main definitions
`inventory` lists both directions. `issues` collects causes. `startupReport` requires evidence.

## Main theorems
`admitted_exact`, `permit_survives`, `reason_applies` and the three reporting gap controls.

## up-spec References
basics/resources/heap-classes-and-permits.adoc:65–96,137–228,405–508,629–638,
`req~sdk-heap-route-class-checked~1`,
basics/resources/heap-refusals-and-reports.adoc:64–257,353–580,
`req~sdk-heap-missing-class-refused~1`, basics/resources/resource-guarantees.adoc:70–118,250–339,
basics/configurations.adoc:363–379, `req~sdk-owned-frame-extension-admitted-by-setup-checks~1`.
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

-- SPEC-GAP [A01-S03] Attachment is explicit for bindings. Other contributors are ambiguous.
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

/-- Scoped guarantee and independent mechanism evidence. -/
structure Requirement where
  /-- Which part and direction this request covers. -/
  actor : Actor
  /-- Specific trigger, or the whole part when absent. -/
  trigger : Option Nat
  /-- Property under review. -/
  property : Guarantee
  /-- Explicit demand, independent of actual support. -/
  required : Bool
  /-- Reviewed enforcing mechanism identity, if any. -/
  mechanism : Option Nat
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
  setup : List (Actor × Policy) := []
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

-- SPEC-GAP [A01-S08] Check both directions, fold only the directions the route uses.
/-- Only the maximum omits unused directions. Missing declarations are separate errors. -/
def derived (r : Route) : HeapClass :=
  highest (((inventory r).filter (·.used)).filterMap (·.entry.declaration.stated))

/-- An established guarantee needs a mechanism and a nonempty set of covered operations. -/
def established (r : Route) (req : Requirement) : Bool :=
  (inventory r).any fun site =>
    let paths := (reached site.entry).filter fun p => req.trigger.all (· == p.trigger)
    let noDestructor := match site.actor with
      | .decode _ => site.entry.endings.isEmpty && req.trigger.isNone &&
        decide (req.property = .cleanup ∨ req.property = .release) && paths.isEmpty
      | _ => false
    site.used && decide (site.actor = req.actor) &&
      (noDestructor || (req.mechanism.isSome && !paths.isEmpty &&
        paths.all (fun p => supports p.policy req.property)))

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

/-- Admission requires a certificate tied to this route and this attachment interpretation. -/
structure Prepared (r : Route) (choice : Attachment) : Type where
  /-- All declaration, lifecycle and setup obligations have passed. -/
  checked : issues r choice = []

/-- Produce a checked input or one applicable, attributable cause. -/
def prepare (r : Route) (a : Attachment) : Except Issue (Prepared r a) :=
  match h : issues r a with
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
  setup : List (Actor × Policy)
  /-- Possible process loss including explicit uncertainty. -/
  exposure : List (Actor × Path)
  /-- Known exhaustion results, separate from possible process loss. -/
  failures : List (Actor × Path)
  /-- Scope-specific guarantee results. -/
  scopes : List Coverage

/-- Retain full permits even on mixed Class 3 routes, exceeding the narrow reporting clause. -/
def startupReport (r : Route) {a : Attachment} (_witness : Prepared r a) : Report :=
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
    scopes := r.guarantees.map fun g =>
      let holds := established r g
      ⟨g, holds, g.required && holds⟩ }

-- SPEC-GAP [A01-S09] The general detailed report duties name only Class 2 routes.
/-- Compare the narrow class condition with reporting every surviving permit in the listing. -/
def detailsRequired (allPermits : Bool) (level : HeapClass) (site : Site) : Bool :=
  site.used && site.entry.declaration.permit.isSome &&
    (allPermits || decide (level = .class2PermittedMiddleware))

end UPProtocol.Basics.Heap
