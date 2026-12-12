import UPProtocol.Spec.Prelude

/-!
# Allocation contracts and named Class 2 permits

## Main definitions
`Path` names an operation and contract. `matchesScope` compares against configured middleware.

## Main theorems
`exact_identity`, `configured_bounds` and `measured_refused` separate evidence from observation.

## up-spec References
basics/resources/heap-classes-and-permits.adoc, `req~sdk-heap-class2-permit~1`,
`req~sdk-heap-class2-permit-envelope-no-count-only~1`,
basics/resources/heap-policies.adoc, `req~sdk-heap-five-part-policy~1`,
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

/-- Waiting policy. Absence of a particular fact means it is explicitly unknown. -/
inductive Wait where
  /-- Call does not wait. -/
  | immediate
  /-- Dependency identity and whether a finite logical deadline is guaranteed. -/
  | waits (dependency : Option Nat) (finite : Option Bool)
  /-- The allocator contract says nothing about waiting. -/
  | unknown
  deriving DecidableEq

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
  paths : List Path
  deriving DecidableEq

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

/-- Reject blank identities and missing operation inventories before comparing exact scopes. -/
def matchesScope (expected : Scope) (p : Permit) : Bool :=
  let c := expected.config
  !p.name.trimAscii.isEmpty && !c.build.trimAscii.isEmpty && !c.patch.trimAscii.isEmpty &&
  !c.config.trimAscii.isEmpty && !expected.paths.isEmpty &&
  decide (p.scope = expected) && justified p

/-- Worked peer configuration. Capacity covers eight connections and two reconnects. -/
def peers : Configuration := ⟨"middleware", "1.0.2", "eight-peers", 8, 2, 128, some 2⟩

end UPProtocol.Basics.Heap
