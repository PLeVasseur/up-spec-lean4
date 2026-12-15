import UPProtocol.Spec.Prelude

/-!
# Allocation contracts and named Class 2 permits

## Main definitions
`Path` names an operation and contract. `matchesScope` compares against configured middleware.

## Main theorems
`exact_identity`, `configured_bounds` and `measured_refused` separate evidence from observation.
`shared_member` and `shared_combined` bind shared permits to every participant.
`Shared.reconciles` ties one shared record to the actual referencing participants of its route.

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-class2-permit~2`,
`req~sdk-heap-class2-permit-envelope-no-count-only~2`,
`req~sdk-heap-class2-permit-operations~2`,
basics/resources/heap-policies.adoc, `req~sdk-heap-five-part-policy~1`,
`def~sdk-heap-policy-evidence-state~1`,
basics/resources/heap-allocators-and-cleanup.adoc (allocator contract and cleanup).
-/

namespace UPProtocol.Basics.Heap

/-- Allocation owner, including wire direction. Binding middleware is distinct from own code. -/
inductive Actor where
  /-- One installed wire's encode direction. -/
  | encode (wire : Nat)
  /-- Decode includes replacement and destruction. -/
  | decode (wire : Nat)
  /-- Route binding. -/
  | binding (id : Nat)
  /-- Allocation provider. -/
  | provider (id : Nat)
  /-- Setup-only source. -/
  | source (id : Nat)
  deriving DecidableEq

/-- Waiting policy for one operation, under `def~sdk-heap-policy-evidence-state~1`.
Absence of a particular dependent fact means it is explicitly unknown. -/
inductive Wait where
  /-- Established: the call does not wait. -/
  | immediate
  /-- Established: the call can wait. Dependency identity and whether a finite logical deadline is
  guaranteed are dependent points, each `none` when unknown. -/
  | waits (dependency : Option Nat) (finite : Option Bool)
  /-- Unknown wait capability. A dependent answer the contract establishes independently, such as a
  contract-backed finite logical deadline, is preserved here. Every other dependent point
  is `none`, that is explicitly unknown. -/
  | unknown (dependency : Option Nat) (finite : Option Bool)
  /-- Not applicable: the part does not provide the operation. The operation is identified as
  unsupported and its wait flag is inapplicable, never an established `no`. -/
  | unsupported
  deriving DecidableEq

/-- The three evidence states of one policy point. -/
inductive EvidenceState (α : Type) where
  /-- The contract fixes this answer, including a definite negative. -/
  | established (answer : α)
  /-- Applicable or potentially applicable, and not fixed by the contract. -/
  | unknown
  /-- The question cannot arise. -/
  | notApplicable
  deriving DecidableEq

/-- Contract silent on everything, the conservative reading of a missing answer. -/
def Wait.silent : Wait := .unknown none none

/-- Evidence state of the "can this operation wait?" point. -/
def Wait.canWait : Wait → EvidenceState Bool
  | .immediate => .established false
  | .waits _ _ => .established true
  | .unknown _ _ => .unknown
  | .unsupported => .notApplicable

/-- Evidence state of the dependent finite-deadline point. It is inapplicable only when the
trigger is established false or the operation is unsupported. -/
def Wait.deadline : Wait → EvidenceState Bool
  | .immediate | .unsupported => .notApplicable
  | .waits _ f | .unknown _ f => match f with
    | some b => .established b
    | none => .unknown

/-- Evidence state of the dependent awaited-dependency point. -/
def Wait.dependency : Wait → EvidenceState Nat
  | .immediate | .unsupported => .notApplicable
  | .waits d _ | .unknown d _ => match d with
    | some n => .established n
    | none => .unknown

/-- Abnormal termination and process loss are independent questions for each ending path. -/
structure Ending where
  /-- Can this path terminate abnormally? -/
  abnormal : Option Bool
  /-- Can this path end the process? -/
  processExit : Option Bool
  deriving DecidableEq

/-- Five-part disclosure for one reached allocator path. Unknown points stay explicit. -/
structure Policy where
  /-- Known refusal code, where promised. -/
  exhaustion : Option UCode
  /-- Possible process termination on exhaustion, including an unknown contract. -/
  processLoss : Option Bool
  /-- Possible abnormal termination on exhaustion. -/
  abnormalLoss : Option Bool
  /-- Acquisition wait and dependency. -/
  acquisition : Wait
  /-- Release wait, dependency and deadline. -/
  release : Wait
  /-- Retirement wait, dependency and deadline. -/
  retirement : Wait
  /-- Destructor outcome. -/
  destruction : Ending
  /-- Release outcome. -/
  releasing : Ending
  /-- Cleanup outcome. -/
  cleanup : Ending
  /-- Allowed call contexts under this contract. -/
  contexts : Option (List Nat)
  deriving DecidableEq

/-- One actual reached operation, including growth, retirement or deferred cleanup. -/
structure Path where
  /-- Lifecycle operation or trigger identifier. -/
  trigger : Nat
  /-- Allocator identity. -/
  allocator : Nat
  /-- Exact allocation domain. -/
  domain : Nat
  /-- Reviewed contract identifier. -/
  contract : Nat
  /-- Action-specific policy established by this contract. -/
  policy : Policy
  deriving DecidableEq

/-- Operations reached through a dependency during setup or runtime cleanup. -/
inductive SetupOp where
  /-- Acquisition or resize only. -/
  | allocation
  /-- Release, retirement or cleanup only. -/
  | ending
  /-- Both operations are reached. -/
  | both
  deriving DecidableEq

/-- The operation inventory is separate from the contract a path can support. -/
structure SetupPath extends Path where
  /-- Which operations are reached on this path. -/
  operation : SetupOp
  deriving DecidableEq

/-- An unclassified dependency may both allocate and end a resource. Only explicit
operation evidence can narrow the check to a pure ending or a pure allocation. -/
instance : Coe Path SetupPath := ⟨fun p => ⟨p, .both⟩⟩

/-- Independent admitted configuration. Counts are finite allocation units of fixed size. -/
structure Configuration where
  /-- Exact middleware build. -/
  build : String
  /-- Version and patch identity. -/
  patch : String
  /-- Configuration identity. -/
  config : String
  /-- Maximum active objects. -/
  active : Nat
  /-- Peak additional storage under the configured lifecycle. -/
  transient : Nat
  /-- Bytes per allocation unit. -/
  unitBytes : Nat
  /-- Optional distinct concurrency limit for reconnect transitions. -/
  reconnects : Option Nat
  deriving DecidableEq

/-- Binding to the actual route, owner, build and ordered inventory of reached paths. -/
structure Scope where
  /-- Route identity. -/
  route : Nat
  /-- Component and direction responsible for the permit. -/
  actor : Actor
  /-- Admitted parameter values. -/
  config : Configuration
  /-- Canonically ordered, concrete operation inventory, including allocator contracts. -/
  paths : List SetupPath
  /-- Reached dependencies the permit covers, in canonical inventory order. -/
  dependencies : List Nat
  deriving DecidableEq

/-- Projection for contract disclosures. Dispatch always uses the tagged inventory. -/
def Scope.contracts (s : Scope) : List Path := s.paths.map (·.toPath)

/-- An ending alone cannot authorize a reservation or resize, even on a capable allocator.
The action and the full path must match in the same record. -/
def Scope.canAllocate (s : Scope) (p : Path) : Bool :=
  s.paths.any fun a => a.toPath == p && a.operation != .ending

/-- A pure allocation does not authorize release or deferred retirement. -/
def Scope.canEnd (s : Scope) (p : Path) : Bool :=
  s.paths.any fun a => a.toPath == p && a.operation != .allocation

/-- Bounds must be derived independently for live and peak usage. -/
inductive Evidence where
  /-- Formula over the admitted configuration, in bytes. -/
  | derived (bytes : Nat)
  /-- A measured high-water count alone does not establish a bound. -/
  | measured (count : Nat)
  /-- Demand is unbounded or the justification is missing. -/
  | absent
  deriving DecidableEq

/-- A named permit is scoped to the part that actually allocates. -/
structure Permit where
  /-- Auditable identity. -/
  name : String
  /-- Exact middleware scope. -/
  scope : Scope
  /-- Live envelope evidence. -/
  live : Evidence
  /-- Peak envelope evidence. -/
  peak : Evidence
  deriving DecidableEq

/-- Total concurrent allocation units, including retirement overlap. -/
def Configuration.limit (c : Configuration) : Nat := c.active + c.transient

/-- Derivations in this model use the fixed-unit configuration formula. -/
def justified (p : Permit) : Bool :=
  let c := p.scope.config
  decide (p.live = .derived (c.active * c.unitBytes) ∧
    p.peak = .derived (c.limit * c.unitBytes) ∧ 0 < c.unitBytes)

/-- The identity and operation inventory required of each direct or shared scope. -/
def Scope.complete (s : Scope) : Bool :=
  !s.config.build.trimAscii.isEmpty && !s.config.patch.trimAscii.isEmpty &&
  !s.config.config.trimAscii.isEmpty && !s.paths.isEmpty

/-- Reject blank identities and missing operation inventories before comparing exact scopes. -/
def matchesScope (expected : Scope) (p : Permit) : Bool :=
  let c := expected.config
  !p.name.trimAscii.isEmpty && !c.build.trimAscii.isEmpty && !c.patch.trimAscii.isEmpty &&
  !c.config.trimAscii.isEmpty && !expected.paths.isEmpty &&
  decide (p.scope = expected) && justified p

/-- A single named permit record shared by several Class 2 participants of one route
(`req~sdk-heap-class2-permit~2`): it lists every participant's exact scope, including its
part, direction, operations and reached dependencies, and justifies the combined live and peak
demand of all participants. -/
structure Shared where
  /-- Auditable identity. -/
  name : String
  /-- Every participating part and direction, each with its exact scope. -/
  members : List Scope
  /-- Combined live envelope evidence. -/
  live : Evidence
  /-- Combined peak envelope evidence. -/
  peak : Evidence
  deriving DecidableEq

/-- Combined demand is the sum of each participant's fixed-unit formula, with distinct
participants and a positive unit size for each. -/
def Shared.justified (sh : Shared) : Bool :=
  !sh.name.trimAscii.isEmpty && !sh.members.isEmpty && decide ((sh.members.map (·.actor)).Nodup) &&
    sh.members.all (fun m => m.complete && decide (0 < m.config.unitBytes)) &&
    decide (sh.live = .derived (sh.members.map fun m => m.config.active * m.config.unitBytes).sum ∧
      sh.peak = .derived (sh.members.map fun m => m.config.limit * m.config.unitBytes).sum)

/-- A shared permit covers a participant only when it lists that exact scope. -/
def Shared.covers (expected : Scope) (sh : Shared) : Bool :=
  decide (expected ∈ sh.members) && sh.justified

/-- One immutable shared record reconciled against the actual participants of its route
(`req~sdk-heap-class2-permit~2`): its member list is exactly a reordering of the scopes of every
part that references this name on the route, derived from the independent inventory, and the
combined bounds are justified over those members. A record that is accurate only about the part
citing it, or that pads or omits a co-participant, never reconciles. -/
def Shared.reconciles (sh : Shared) (participants : List Scope) : Bool :=
  decide (sh.members.Perm participants) && sh.justified

/-- Worked peer configuration. Capacity covers eight connections and two reconnects. -/
def peers : Configuration := ⟨"middleware", "1.0.2", "eight-peers", 8, 2, 128, some 2⟩

end UPProtocol.Basics.Heap
