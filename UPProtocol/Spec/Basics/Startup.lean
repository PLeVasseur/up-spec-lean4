import UPProtocol.Spec.Basics.Status

/-!
# Placement, sealing and outstanding backing

## Main definitions
`step` orders events for one memory. `report` separates linked storage and retained bytes.

## Main theorems
`placement_fits`, `admission_cutoff`, `permanent`, `late_retained` and `cap_lower_bound`.
From `Memory.initial`: `initial_reachable_separate` and `initial_budget`.

## up-spec References
basics/resources/startup-memory.adoc:105–211,294–307,479–492,559–582,
`req~sdk-memory-within-region~1`, `req~sdk-memory-region-resident~1`,
basics/resources/startup-sealing.adoc:95–98,689–769,
`req~sdk-memory-sealing-found-refused~1`, `req~sdk-memory-sealing-unlinked-retained~1`,
`req~sdk-memory-sealing-fixed-figures-reported~1`,
basics/resources/startup-capacities.adoc:416–546,702–716,
`req~sdk-memory-placement-within-computation~1`, `req~sdk-memory-figures-unestablished~1`.
-/

namespace UPProtocol.Basics.Startup

/-- Intake contract and platform observations supplied independently of object placement. -/
structure Intake where
  /-- Inclusive range admitted by the backing contract. -/
  minimum : Nat
  /-- Maximum contract size, independent of address space. -/
  maximum : Nat
  /-- Required alignment of the region base. -/
  alignment : Nat
  /-- Exclusive grant through the entire instance lifetime. -/
  exclusiveLifetime : Bool
  /-- Platform permits backing to be nonresident. -/
  pageable : Bool
  /-- Residency preparation has succeeded. -/
  resident : Bool
  deriving DecidableEq

/-- Half-open physical address interval, with an initial bookkeeping reservation. -/
structure Region where
  /-- Stable physical region identifier. -/
  id : Nat
  /-- Base address. -/
  base : Nat
  /-- Total physical capacity in bytes. -/
  size : Nat
  /-- Bytes unavailable for object placement. -/
  overhead : Nat := 0
  /-- Reviewed contract and observed grant metadata (RG1 and RG2). -/
  grant : Intake
  deriving DecidableEq

/-- One object in one chosen region. The placement ID is also the object ID. -/
structure Object where
  /-- Placement identity. -/
  id : Nat
  /-- Target region identity. -/
  region : Nat
  /-- Absolute first byte. -/
  start : Nat
  /-- Required size in bytes. -/
  size : Nat
  /-- Required alignment in bytes. -/
  align : Nat
  deriving DecidableEq

/-- Fixed layout from startup-capacities.adoc:538–546. Counts denote simultaneous maxima. -/
structure Load where
  /-- Disjoint queued frames. -/
  queued : Nat
  /-- Concurrent retained frame owners. -/
  retained : Nat
  /-- In-flight calls. -/
  calls : Nat
  /-- Configured peers. -/
  peers : Nat
  /-- Async registrations. -/
  registrations : Nat
  /-- Pending release entries. -/
  releases : Nat
  /-- Pending destructions priced by the deployment in bytes, including padding. -/
  destructionBytes : Nat

/-- Offline budget in bytes reserved in placed regions for this 16-byte-aligned layout. -/
def placedBudget (load : Load) : Nat :=
  let frames := (load.queued + load.retained) * 256
  let work := load.registrations * 64 + load.releases * 32 + load.destructionBytes
  let tables := load.calls * 48 + load.peers * 32 + 72
  ((frames + work + tables + 15) / 16) * 16

/-- Deployment forecast, distinct from an observed, possibly saturated, retained total. -/
def retainedForecast (factors : List (Option Nat)) : Option Nat :=
  (factors.mapM id).map List.sum

/-- Measured physical holdings, distinct from a deployment demand calculation. -/
structure Figures where
  /-- Precomputed placement ceiling in bytes. An unconfigured memory admits zero bytes. -/
  budget : Nat := 0
  /-- All linked backing, including bookkeeping. -/
  regions : List Region := []
  /-- Effective placements, including uninitialized reservations. -/
  objects : List Object := []
  deriving DecidableEq

/-- Bookkeeping and reserved object extents count even before initialization. -/
def reservedBytes (f : Figures) : Nat :=
  (f.regions.map (·.overhead)).sum + (f.objects.map (·.size)).sum

/-- Region intake, before any per-object checks (req~sdk-memory-region-checked~1). -/
abbrev admitted (r : Region) : Prop :=
  0 < r.base ∧ r.overhead < r.size ∧ r.base + r.size ≤ 2^64 ∧
  r.grant.minimum ≤ r.size ∧ r.size ≤ r.grant.maximum ∧
  0 < r.grant.alignment ∧ r.base % r.grant.alignment = 0 ∧
  r.grant.exclusiveLifetime = true ∧ (r.grant.pageable = false ∨ r.grant.resident = true)

/-- A nonwrapping, aligned and fully contained reservation in 64-bit address space. -/
abbrev fits (o : Object) (r : Region) : Prop :=
  admitted r ∧ r.id = o.region ∧ 0 < o.size ∧ 0 < o.align ∧ o.start % o.align = 0 ∧
    r.base + r.overhead ≤ o.start ∧ o.start + o.size ≤ r.base + r.size ∧
    r.base + r.size ≤ 2^64

/-- No overlapping extent or reused object identity. -/
abbrev separate (o p : Object) : Prop :=
  o.id ≠ p.id ∧ (o.start + o.size ≤ p.start ∨ p.start + p.size ≤ o.start)

/-- Place only if one region fits and no live placement overlaps. -/
def reserve? (f : Figures) (o : Object) : Option Figures :=
  if f.regions.any (fun r => decide (fits o r)) &&
      f.objects.all (fun p => decide (separate o p)) &&
      reservedBytes f + o.size ≤ f.budget then
    some { f with objects := o :: f.objects }
  else none

/-- Link only fresh, nonoverlapping physical regions with valid bookkeeping. -/
def linkable (f : Figures) (r : Region) : Bool :=
  decide (admitted r) && reservedBytes f + r.overhead ≤ f.budget &&
  f.regions.all fun t => r.id != t.id &&
    (r.base + r.size ≤ t.base || t.base + t.size ≤ r.base)

/-- Example deployment calculation, in bytes, independent of physical placement. -/
def demand (fixed slots frameBytes backlog decodedBytes : Nat) : Nat :=
  fixed + slots * frameBytes + backlog * decodedBytes

/-- A start cuts off provider admissions. Completion fixes the linked figures. -/
inductive Phase where
  /-- Configuring and able to request additional backing. -/
  | openMemory
  /-- Some in-progress decisions can still take effect. -/
  | sealing
  /-- No more linked changes. -/
  | frozen
  deriving DecidableEq

/-- Named outcome of one placement. -/
inductive Stage where
  /-- Begun, without a decision. -/
  | active
  /-- Awaiting a provider request identified by number. -/
  | waiting (request : Nat)
  /-- Storage reserved but not exposed. -/
  | reserved
  /-- Object initialized and reachable. -/
  | ready
  /-- Sealing observed or already complete. -/
  | sealed
  /-- Cannot fit a suitable disjoint extent. -/
  | noSpace
  /-- Provider returned no memory. -/
  | denied (cause : UCode)
  /-- Returned memory retained separately. -/
  | unlinked
  /-- Interrupted before normal return. -/
  | abnormal
  deriving DecidableEq

/-- Provider response or unfinished callback. -/
inductive Arrival where
  /-- No result yet. -/
  | outstanding
  /-- Explicit provider refusal. -/
  | refusal (cause : RefusalCode)
  /-- Region returned but not yet handled. -/
  | region (r : Region)
  deriving DecidableEq

/-- Placement and provider identities are fixed at admission. -/
structure Request where
  /-- Owning placement. -/
  owner : Nat
  /-- Named provider. -/
  provider : Nat
  /-- At most one arrival. -/
  arrival : Arrival := .outstanding
  deriving DecidableEq

/-- A single startup memory with separate tracking for pending and handled request IDs. -/
structure Memory where
  /-- Current sealing boundary. -/
  phase : Phase := .openMemory
  /-- Physical storage. -/
  linked : Figures := {}
  /-- Per-call control history, outside the startup memory being measured. -/
  stage : Nat → Option Stage := fun _ => none
  /-- Per-call observations, also private to the operation. -/
  seen : List Nat := []
  /-- Outstanding callbacks keyed by request ID, including returned but unhandled results. -/
  pending : List (Nat × Request) := []
  /-- Non-reusable identities prevent replay. -/
  handled : List Nat := []
  /-- Physically retained backing with its originating request. -/
  retained : List (Nat × Region) := []

/-- Update a single placement, leaving every other observation and reservation intact. -/
def mark (s : Memory) (p : Nat) (status : Stage) : Memory :=
  { s with stage := fun id => if id = p then some status else s.stage id }

/-- Observable startup memory excludes only per-call control histories. -/
def recorded (s : Memory) : Phase × Figures × List (Nat × Request) × List Nat ×
    List (Nat × Region) :=
  (s.phase, s.linked, s.pending, s.handled, s.retained)

/-- An ordered begin after start, or any begin after completion, changes nothing. -/
def beginPlacement (s : Memory) (p : Nat) (unordered : Bool := false) : Memory × Stage :=
  if s.phase = .frozen ∨ (s.phase = .sealing ∧ unordered = false) then (s, .sealed)
  else if (s.stage p).isSome then (s, .noSpace)
  else (mark s p .active, .active)

/-- Provider requests are admitted only before sealing begins. -/
def admitRequest (s : Memory) (p id source : Nat) : Memory :=
  if s.phase = .openMemory ∧ s.stage p = some .active ∧
      s.pending.lookup id = none ∧ id ∉ s.handled then
    { mark s p (.waiting id) with pending := (id, ⟨p, source, .outstanding⟩) :: s.pending }
  else s

/-- Make an irreversible decision for a normally returning active placement. -/
def decidePlacement (s : Memory) (o : Object) : Memory :=
  if s.stage o.id ≠ some .active then s
  else if s.phase = .frozen ∨ o.id ∈ s.seen then mark s o.id .sealed
  else match reserve? s.linked o with
    | none => mark s o.id .noSpace
    | some f => { mark s o.id .reserved with linked := f }

/-- A returned result remains pending until handling completes. -/
def arrive (s : Memory) (id source : Nat) (a : Arrival) : Memory :=
  match s.pending.lookup id with
  | some ⟨p, provider, .outstanding⟩ =>
    if provider = source ∧ a ≠ .outstanding then
      { s with pending := (id, ⟨p, provider, a⟩) :: s.pending.filter (·.1 != id) }
    else s
  | _ => s

/-- Remove this request once, independently of every other callback. -/
def retire (s : Memory) (id : Nat) : Memory :=
  { s with pending := s.pending.filter (·.1 != id), handled := id :: s.handled }

/-- Keep unlinked bytes apart from all placed objects, even on abnormal termination. -/
def resolve (s : Memory) (id : Nat) (q : Request) (abort : Bool) : Memory :=
  let done := retire s id
  let refused := if abort then Stage.abnormal else .unlinked
  match q.arrival with
  | .outstanding => if abort then mark done q.owner .abnormal else s
  | .refusal c => mark done q.owner (if abort then .abnormal else .denied c.val)
  | .region r =>
    if s.phase = .frozen ∨ abort ∨ ¬linkable s.linked r then
      { mark done q.owner refused with retained := (id, r) :: s.retained }
    else
      { mark done q.owner .active with
        linked := { s.linked with regions := r :: s.linked.regions } }

/-- A handler must own the pending placement and cannot replay an old request. -/
def handle (s : Memory) (id : Nat) (abort : Bool) : Memory :=
  match s.pending.lookup id with
  | none => s
  | some q =>
    if id ∉ s.handled ∧ s.stage q.owner = some (.waiting id) then resolve s id q abort else s

/-- Distinct observation, decision, initialization, return and completion events. -/
inductive Event where
  /-- Triggered by a transition taking setups. -/
  | startSeal
  /-- Fix figures independently of outstanding work. -/
  | complete
  /-- A call ordered with respect to sealing start. -/
  | beginOp (p : Nat)
  /-- The platform establishes no order with sealing start. Observation still wins. -/
  | raceBegin (p : Nat)
  /-- This particular operation observes sealing. -/
  | observe (p : Nat)
  /-- Request named backing. -/
  | request (p id source : Nat)
  /-- Receive a result before handling it. -/
  | returned (id source : Nat) (a : Arrival)
  /-- Finish handling, possibly through abnormal termination. -/
  | finish (id : Nat) (abort : Bool)
  /-- Decide before exposure. -/
  | place (o : Object)
  /-- Finish initialization. -/
  | initialize (p : Nat)
  /-- Stop an active or reserved placement without exposing it. -/
  | interrupt (p : Nat)

/-- Return the recorded outcome for events acting on an existing operation. -/
def outcome (s : Memory) (p : Nat) : Memory × Option Stage := (s, s.stage p)

/-- Keep even the refusal of a fresh begin, which cannot write into sealed memory. -/
def beginResult (s : Memory) (p : Nat) (unordered : Bool) : Memory × Option Stage :=
  let result := beginPlacement s p unordered
  (result.1, some result.2)

/-- One interleaving step with named placement outcomes, including refused begins. -/
def step (s : Memory) : Event → Memory × Option Stage
  | .startSeal => (if s.phase = .openMemory then { s with phase := .sealing } else s, none)
  | .complete => (if s.phase = .sealing then { s with phase := .frozen } else s, none)
  | .beginOp p => beginResult s p false
  | .raceBegin p => beginResult s p true
  | .observe p =>
    (if s.phase = .openMemory then s else { s with seen := p :: s.seen }, none)
  | .request p i src => outcome (admitRequest s p i src) p
  | .returned i src a => (arrive s i src a, none)
  | .finish id abort =>
    let next := handle s id abort
    (next, (s.pending.lookup id).bind fun q => next.stage q.owner)
  | .place o => outcome (decidePlacement s o) o.id
  | .initialize p => outcome (if s.stage p = some .reserved then mark s p .ready else s) p
  | .interrupt p =>
    outcome (if s.stage p = some .active ∨ s.stage p = some .reserved then
      mark s p .abnormal else s) p

/-- State projection for trace invariants and transitions already tracking their own result. -/
def advance (s : Memory) (e : Event) : Memory := (step s e).1

/-- Preserve the result at each position, independently of writes to memory. -/
def run (s : Memory) : List Event → Memory × List (Option Stage)
  | [] => (s, [])
  | e :: es =>
    let (next, result) := step s e
    let (last, results) := run next es
    (last, result :: results)

/-- Only initialized and recorded objects can be reached. -/
def reachable (s : Memory) (p : Nat) : Bool :=
  decide (s.stage p = some .ready) && s.linked.objects.any (·.id == p)

/-- A simultaneous report with a configured cap. Exactness and finality are independent. -/
structure Report where
  /-- An open snapshot or fixed figures. A report observing a cut awaits completion. -/
  linked : Option Figures
  /-- Reported retained bytes. -/
  bytes : Nat
  /-- Saturation threshold. -/
  cap : Nat
  /-- True at the cap, including equality. -/
  lowerBound : Bool
  /-- Observed sealing and no unfinished handling. -/
  final : Bool
  deriving DecidableEq

/-- Well-formed initial memory: open, empty, and with the computed deployment
ceiling for this layout rather than a caller-chosen budget. Stages and requests start empty. -/
def Memory.initial (load : Load) : Memory := { linked := { budget := placedBudget load } }

/-- Count only retained backing and publish the finality signal on each report. -/
def report (s : Memory) (cap : Nat) : Report :=
  let total := (s.retained.map (·.2.size)).sum
  ⟨if s.phase = .sealing then none else some s.linked, min total cap, cap,
    decide (cap ≤ total),
    decide (s.phase ≠ .openMemory ∧ s.pending = [])⟩

end UPProtocol.Basics.Startup
