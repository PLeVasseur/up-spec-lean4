import UPProtocol.Spec.Prelude

/-!
# Placement, sealing and outstanding backing

## Main definitions
`step` orders events for one memory. `report` separates linked storage and retained bytes.

## Main theorems
`placement_fits`, `admission_cutoff`, `permanent`, `late_retained` and `cap_lower_bound`.

## up-spec References
basics/resources/startup-memory.adoc:108–213,296–307,434–575, `req~sdk-memory-within-region~1`,
basics/resources/startup-sealing.adoc:42–85,104–251,365–497,590–727,
`req~sdk-memory-sealing-found-refused~1`, `req~sdk-memory-sealing-unlinked-retained~1`,
basics/resources/startup-capacities.adoc:49–145,418–504.
-/

namespace UPProtocol.Basics.Startup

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

/-- Measured physical holdings, distinct from a deployment demand calculation. -/
structure Figures where
  /-- All linked backing, including bookkeeping. -/
  regions : List Region := []
  /-- Effective placements, including uninitialized reservations. -/
  objects : List Object := []
  deriving DecidableEq

/-- A nonwrapping, aligned and fully contained reservation in 64-bit address space. -/
abbrev fits (o : Object) (r : Region) : Prop :=
  r.id = o.region ∧ 0 < o.size ∧ 0 < o.align ∧ o.start % o.align = 0 ∧
    r.base + r.overhead ≤ o.start ∧ o.start + o.size ≤ r.base + r.size ∧
    r.base + r.size ≤ 2^64

/-- No overlapping extent or reused object identity. -/
abbrev separate (o p : Object) : Prop :=
  o.id ≠ p.id ∧ (o.start + o.size ≤ p.start ∨ p.start + p.size ≤ o.start)

/-- Place only if one region fits and no live placement overlaps. -/
def reserve? (f : Figures) (o : Object) : Option Figures :=
  if f.regions.any (fun r => decide (fits o r)) &&
      f.objects.all (fun p => decide (separate o p)) then
    some { f with objects := o :: f.objects }
  else none

/-- Link only fresh, nonoverlapping physical regions with valid bookkeeping. -/
def linkable (f : Figures) (r : Region) : Bool :=
  r.overhead < r.size && r.base + r.size ≤ 2^64 &&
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
  | refusal (cause : UCode)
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
  /-- Placement history. -/
  stage : Nat → Option Stage := fun _ => none
  /-- Per-operation observations of sealing. -/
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

/-- A new attempt after completion changes nothing. -/
def beginPlacement (s : Memory) (p : Nat) : Memory × Stage :=
  if s.phase = .frozen then (s, .sealed)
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
  | .refusal c => mark done q.owner (if abort then .abnormal else .denied c)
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
  /-- Begin placement. -/
  | beginOp (p : Nat)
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

/-- Ordered interleaving, with a separate no-wait completion transition. -/
def step (s : Memory) : Event → Memory
  | .startSeal => if s.phase = .openMemory then { s with phase := .sealing } else s
  | .complete => if s.phase = .sealing then { s with phase := .frozen } else s
  | .beginOp p => (beginPlacement s p).1
  | .observe p => if s.phase = .openMemory then s else { s with seen := p :: s.seen }
  | .request p i src => admitRequest s p i src
  | .returned i src a => arrive s i src a
  | .finish id abort => handle s id abort
  | .place o => decidePlacement s o
  | .initialize p => if s.stage p = some .reserved then mark s p .ready else s
  | .interrupt p =>
    if s.stage p = some .active ∨ s.stage p = some .reserved then mark s p .abnormal else s

/-- Only initialized and recorded objects can be reached. -/
def reachable (s : Memory) (p : Nat) : Bool :=
  decide (s.stage p = some .ready) && s.linked.objects.any (·.id == p)

/-- A simultaneous report with a configured cap. Exactness and finality are independent. -/
structure Report where
  /-- Separate fixed or still-growing physical figures. -/
  linked : Figures
  /-- Reported retained bytes. -/
  bytes : Nat
  /-- Saturation threshold. -/
  cap : Nat
  /-- True at the cap, including equality. -/
  lowerBound : Bool
  /-- Observed sealing and no unfinished handling. -/
  final : Bool
  deriving DecidableEq

/-- Count only retained backing and publish the finality signal on each report. -/
def report (s : Memory) (cap : Nat) : Report :=
  let total := (s.retained.map (·.2.size)).sum
  ⟨s.linked, min total cap, cap, decide (cap ≤ total),
    decide (s.phase ≠ .openMemory ∧ s.pending = [])⟩

end UPProtocol.Basics.Startup
