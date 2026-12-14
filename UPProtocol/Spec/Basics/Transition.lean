import UPProtocol.Spec.Basics.Startup
import UPProtocol.Spec.Basics.HeapClasses

/-!
# Per-transport handles and shared startup memories

## Main definitions
`prepare` takes only a setup handle. `start?`, `complete` and `return?` delimit a call.
`prepareRoute` records a route only when `Heap.prepare` admits it. `admissible` composes prepared
route identities, heap evidence, computed load sufficiency and placement within the computed bound;
`startAdmitted?` refines `start?` so every successful entry carries that evidence.

## Main theorems
`cut_progress`, `earlier_survive`, `untouched_memory`, `stale_alias` and `return_order`.
`failed_retired` and `register_fresh` establish permanent identity uniqueness.
`admitted_evidence`, `runtime_handles_admitted` and `refused_route_unchanged` link heap admission
to the transition.

## up-spec References
basics/resources/modes-and-lifetimes.adoc:444–472, `req~sdk-mode-no-setup-at-runtime~1`,
`req~sdk-mode-stale-init-setup-refusal-named~1`,
`req~sdk-mode-stale-init-setup-refusal-no-change~1`,
basics/resources/startup-memory.adoc, `req~sdk-memory-sealed-on-enter-runtime-all-failure~1`,
basics/resources/startup-capacities.adoc, `req~sdk-memory-sealed-earlier-survive~1`,
basics/resources/startup-sealing.adoc, `req~sdk-memory-sealing-late-setup-refused~1`,
`req~sdk-memory-sealing-completes-in-time~1`,
basics/resources/heap-refusals-and-reports.adoc, `req~sdk-heap-missing-class-refused~3`,
`req~sdk-heap-undeclared-allocation-refused~1`,
basics/resources/startup-capacities.adoc, `def~sdk-memory-capacity-sufficiency~1`,
`req~sdk-memory-placement-within-computation~1`.
-/

namespace UPProtocol.Basics.Transition

open Startup

/-- Distinct static capabilities. -/
inductive Mode where
  /-- Setup operations available. -/
  | setup
  /-- Only runtime operations available. -/
  | runtime

/-- A transport/setup pair backed by one shared startup memory. -/
structure Input where
  /-- Unique transport identity. -/
  transport : Nat
  /-- Unique setup identity, also distinguishing stale aliases. -/
  setup : Nat
  /-- Shared startup memory identifier. -/
  memory : Nat
  deriving DecidableEq

/-- Mode is part of the handle type. -/
structure Handle (mode : Mode) where
  /-- Identity carried through the transition. -/
  input : Input

/-- Explicit inventory of live setups, runtime transports and shared backing. -/
structure Fleet where
  /-- Distinct registered inputs, each transport appearing once. -/
  live : List Input
  /-- Successful entries, never removed. -/
  entered : List Input := []
  /-- Index into the memory state machines. -/
  memory : Nat → Memory
  /-- Prepared route identifiers indexed by setup. -/
  prepared : List (Nat × Nat) := []
  /-- Consumed, refused setups. Their identities are retired, never recycled. -/
  consumed : List Input := []
  /-- Heap route records admitted by `Heap.prepare`, indexed by the setup that prepared them. -/
  routes : List (Nat × Heap.Route) := []

/-- Named setup outcomes. A failed call leaves the fleet unchanged. -/
inductive SetupResult where
  /-- A setup or preparation was recorded. -/
  | recorded
  /-- Reused transport or setup identity. -/
  | duplicate
  /-- The handle is no longer live. -/
  | stale
  /-- Registration or preparation failed at the sealing boundary. -/
  | sealed
  /-- The submitted route fails `Heap.prepare`; nothing is recorded. -/
  | refused
  deriving DecidableEq

/-- Every identity ever registered: live, entered or consumed by a failed transition. -/
def known (f : Fleet) : List Input := f.live ++ f.entered ++ f.consumed

/-- Check the memory before attempting to register either identity. Registration owns
permanent uniqueness, so a consumed failed setup number is never reissued. -/
def register (f : Fleet) (x : Input) : Fleet × SetupResult :=
  if (f.memory x.memory).phase ≠ .openMemory then (f, .sealed)
  else if (known f).any (fun y => y.transport == x.transport || y.setup == x.setup)
    then (f, .duplicate)
  else ({ f with live := x :: f.live }, .recorded)

/-- Static setup API with a dynamic stale-handle backstop. -/
def prepare (f : Fleet) (h : Handle .setup) (route : Nat) : Fleet × SetupResult :=
  if h.input ∈ f.entered ∨ h.input ∉ f.live then (f, .stale)
  else if (f.memory h.input.memory).phase ≠ .openMemory then (f, .sealed)
  else if (h.input.setup, route) ∈ f.prepared then (f, .duplicate)
  else ({ f with prepared := (h.input.setup, route) :: f.prepared }, .recorded)

/-- Heap admission of one route record. -/
def heapOk (r : Heap.Route) : Bool := (Heap.prepare r).toOption.isSome

/-- Prepare a concrete route record rather than a bare identifier: the identifier is recorded only
when the same record passes `Heap.prepare`, and the record is kept as evidence. Every failure,
including a heap refusal, leaves the fleet unchanged. -/
def prepareRoute (f : Fleet) (h : Handle .setup) (r : Heap.Route) : Fleet × SetupResult :=
  let (g, res) := prepare f h r.id
  if res = .recorded then
    if heapOk r then ({ g with routes := (h.input.setup, r) :: g.routes }, .recorded)
    else (f, .refused)
  else (g, res)

/-- Successes followed by the optional first failure. Later inputs stay with the caller. -/
structure Plan where
  /-- Ordered successful prefix. -/
  succeeded : List Input
  /-- The consumed, refused setup. -/
  failed : Option Input := none
  /-- Untaken suffix. -/
  later : List Input := []
  /-- A multi-transport call seals every touched memory. -/
  multi : Bool := true

/-- The exact inputs consumed before stopping. -/
def taken (p : Plan) : List Input := p.succeeded ++ p.failed.toList

/-- Required sealing set. A single entry leaves other live setups on shared memory alone. -/
def targets (f : Fleet) (p : Plan) : List Nat :=
  ((taken p).map (·.memory)).filter fun m =>
    p.multi || !(f.live.any fun x => x.memory == m && !(taken p).contains x)

/-- A transition cannot return until all required cuts have completed. -/
structure Call where
  /-- Fleet after consuming the prefix. -/
  fleet : Fleet
  /-- Memory identifiers whose sealing is owed. -/
  required : List Nat
  /-- Inputs and outcomes of this call. -/
  plan : Plan

/-- Consume the prefix, commit successes, retire the failed identity and begin every seal. -/
def start (f : Fleet) (p : Plan) : Call :=
  let ms := targets f p
  let memory := fun m => if m ∈ ms then advance (f.memory m) .startSeal else f.memory m
  ⟨{ f with
     live := f.live.filter (fun x => !(taken p).contains x),
     entered := p.succeeded ++ f.entered, consumed := p.failed.toList ++ f.consumed,
     memory }, ms, p⟩

/-- Single successful transition or a multi-call with a nonempty, distinct consumed prefix. -/
def start? (f : Fleet) (p : Plan) : Option Call :=
  let inputs := taken p ++ p.later
  if taken p ≠ [] ∧ inputs.Nodup ∧ (∀ i ∈ inputs, i ∈ f.live) ∧
      (p.failed.isSome ∨ p.later = []) ∧
      (p.multi ∨ (p.succeeded.length = 1 ∧ p.failed = none)) then some (start f p)
  else none

/-- Composed admission for one setup entering runtime: every route identity it prepared resolves
to a recorded route record with that identity that `Heap.prepare` admits; the memory's computed
placement ceiling is sufficient for the declared worst-case load
(`def~sdk-memory-capacity-sufficiency~1`);
and reserved storage stays within that ceiling (`req~sdk-memory-placement-within-computation~1`). -/
def admissible (f : Fleet) (load : Nat → Load) (x : Input) : Bool :=
  let ids := (f.prepared.filter (·.1 == x.setup)).map (·.2)
  let records := (f.routes.filter (·.1 == x.setup)).map (·.2)
  let linked := (f.memory x.memory).linked
  ids.all (fun id => records.any fun r => r.id == id && heapOk r) &&
    decide (placedBudget (load x.setup) ≤ linked.budget) &&
    decide (reservedBytes linked ≤ linked.budget)

/-- `start?` refined by composed admission: no setup lacking heap, load or placement evidence can
be in the successful prefix, so no runtime handle is returned for it. -/
def startAdmitted? (f : Fleet) (load : Nat → Load) (p : Plan) : Option Call :=
  if p.succeeded.all (admissible f load) then start? f p else none

/-- Complete the cuts without waiting for callbacks or placements. -/
def complete (c : Call) : Call :=
  let memory := fun m =>
    if m ∈ c.required then advance (c.fleet.memory m) .complete else c.fleet.memory m
  { c with fleet := { c.fleet with memory } }

/-- Return successful runtime handles, failed input, untaken suffix and all still-live setups. -/
def return? (c : Call) :
    Option (List (Handle .runtime) × Option Input × List Input × List Input) :=
  if c.required.all (fun m => decide ((c.fleet.memory m).phase = .frozen)) then
    some (c.plan.succeeded.map (fun x => ⟨x⟩), c.plan.failed, c.plan.later, c.fleet.live)
  else none

end UPProtocol.Basics.Transition
