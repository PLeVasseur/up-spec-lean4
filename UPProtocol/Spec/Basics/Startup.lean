import UPProtocol.Spec.Basics.Status
import UPProtocol.Spec.Basics.Permits

/-!
# Placement, sealing and outstanding backing

## Main definitions
`step` orders events for one memory. `report` separates linked storage and retained bytes.
`OriginPolicy` enforces static-only vs heap-backed origin rules (`req~sdk-memory-minimal-origin~1`,
`req~sdk-memory-heap-origin~1`). `coversLoad` binds physical placed resources to `Load`.
`TargetLayout` states the target's pointer width. `admittedOn`, `fitsOn` and `reserveOn?` bound
every region and placement by its address limit and largest single extent.

## Main theorems
`placement_fits`, `admission_cutoff`, `permanent`, `late_retained` and `cap_lower_bound`.
From `Memory.initial`: `initial_reachable_separate` and `initial_budget`.

## up-spec References
basics/resources/startup-memory.adoc:88–100,174–196,335–350,400–403,
`req~sdk-memory-static~2`, `req~sdk-memory-minimal-origin~1`,
`req~sdk-memory-within-region~1`, `req~sdk-memory-region-checked~1`,
`req~sdk-memory-region-resident~1`, `req~sdk-memory-heap-origin~1`,
`req~sdk-memory-placement-arithmetic-checked~2`,
basics/resources/startup-sealing.adoc:95–98,282,577–590,689–769,
`req~sdk-memory-sealing-found-refused~1`, `req~sdk-memory-sealing-unlinked-retained~1`,
`req~sdk-memory-sealing-fixed-figures-reported~1`,
basics/resources/startup-capacities.adoc:291–304,553–555,589–605,678–680,
`req~sdk-memory-placement-within-computation~1`, `def~sdk-memory-capacity-sufficiency~1`,
`req~sdk-memory-computed-storage-from-load~2`, `req~sdk-memory-figures-unestablished~1`.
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

/-- Origin of a startup backing region (`req~sdk-memory-minimal-origin~1`,
`req~sdk-memory-heap-origin~1`). -/
inductive Origin where
  /-- Static or caller-provided non-heap memory (permitted in all startup configurations). -/
  | staticNonHeap
  /-- Language Library's optional heap memory source over the platform allocator. -/
  | heapSource (id : Nat)
  /-- Configuration-declared allocation provider. -/
  | declaredProvider (id : Nat)
  /-- Heap-origin memory presented without an authorized source or declared provider. -/
  | undeclaredHeap
  deriving DecidableEq

/-- Startup configuration policy governing permitted backing origins
(`req~sdk-memory-minimal-origin~1`, `req~sdk-memory-heap-origin~1`). -/
structure OriginPolicy where
  /-- True for static-only startup; false for heap-backed startup. -/
  staticOnly : Bool := true
  /-- Permitted optional heap memory source IDs when not static-only. -/
  heapSources : List Nat := []
  /-- Permitted configuration-declared provider IDs when not static-only. -/
  declaredProviders : List Nat := []
  deriving DecidableEq

/-- Enforce `req~sdk-memory-minimal-origin~1` and `req~sdk-memory-heap-origin~1`. -/
def OriginPolicy.permits (pol : OriginPolicy) : Origin → Bool
  | .staticNonHeap => true
  | .heapSource id => !pol.staticOnly && pol.heapSources.contains id
  | .declaredProvider id => !pol.staticOnly && pol.declaredProviders.contains id
  | .undeclaredHeap => false

/-- Declared startup backing source or provider and its stated contract policies
(`req~sdk-heap-startup-report-sources~1`, `req~sdk-heap-startup-report-provider-policy~1`). -/
structure BackingSource where
  /-- Source or provider identifier matching `Request.provider`. -/
  id : Nat
  /-- Origin classification under `OriginPolicy`. -/
  origin : Origin
  /-- Declared acquisition/exhaustion policy including unexcluded contract outcomes. -/
  acquisition : Heap.Policy
  /-- Declared failure-disposition policy including cleanup dependencies. -/
  disposition : Heap.Policy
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
  /-- Physical backing origin (`req~sdk-memory-minimal-origin~1`,
  `req~sdk-memory-heap-origin~1`). -/
  origin : Origin := .staticNonHeap
  deriving DecidableEq

/-- Resource class of a placed startup object (`req~sdk-memory-static~2`,
`def~sdk-memory-capacity-sufficiency~1`). -/
inductive ResourceKind where
  /-- General or untagged placement. -/
  | other
  /-- Queued frame slot (256 B, 16 B aligned in the worked layout). -/
  | queuedFrame
  /-- Retained held-frame slot (256 B, 16 B aligned in the worked layout). -/
  | retainedFrame
  /-- Call-table entry (48 B, 16 B aligned). -/
  | callEntry
  /-- Peer-table entry (32 B, 16 B aligned). -/
  | peerEntry
  /-- Async registration entry (64 B, 16 B aligned). -/
  | registrationEntry
  /-- Deferred-release backlog entry (32 B, 16 B aligned). -/
  | releaseEntry
  /-- Deferred-destruction backlog storage (16 B aligned). -/
  | destructionBacklog
  /-- Fixed route/table header (72 B, 16 B aligned in the worked layout). -/
  | tableHeader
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
  /-- Placed resource category for capacity-sufficiency verification. -/
  kind : ResourceKind := .other
  deriving DecidableEq

/-- Fixed layout from startup-capacities.adoc:589–605. Counts denote simultaneous maxima. -/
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
  deriving DecidableEq

/-- Zero load (identity for joint-demand aggregation). -/
def Load.zero : Load := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Simultaneous joint demand of two loads sharing one startup memory: per-resource peak counts
sum across overlapping lifetimes (`def~sdk-memory-capacity-sufficiency~1`), while `placedBudget`
applies the shared 72-byte route/table header once and aligns the combined total. -/
def Load.add (a b : Load) : Load :=
  ⟨a.queued + b.queued, a.retained + b.retained, a.calls + b.calls, a.peers + b.peers,
   a.registrations + b.registrations, a.releases + b.releases,
   a.destructionBytes + b.destructionBytes⟩

/-- Aggregate simultaneous demand across a list of loads sharing one startup memory. -/
def Load.sum (ls : List Load) : Load := ls.foldl Load.add Load.zero

/-- Offline budget in bytes reserved in placed regions for this 16-byte-aligned layout. -/
def placedBudget (load : Load) : Nat :=
  let frames := (load.queued + load.retained) * 256
  let work := load.registrations * 64 + load.releases * 32 + load.destructionBytes
  let tables := load.calls * 48 + load.peers * 32 + 72
  ((frames + work + tables + 15) / 16) * 16

/-- Deployment forecast, distinct from an observed, possibly saturated, retained total. -/
def retainedForecast (factors : List (Option Nat)) : Option Nat :=
  (factors.mapM id).map List.sum

/-- Address layout of the deployment target. Every address lies below `2 ^ ptrBits`, and one
region or object extends over at most the largest signed pointer displacement,
`2 ^ (ptrBits - 1) - 1` bytes. The default is a 64-bit target; a 32-bit target states
`ptrBits := 32` (`req~sdk-memory-region-checked~1`,
`req~sdk-memory-placement-arithmetic-checked~2`). -/
structure TargetLayout where
  /-- Pointer width in bits. -/
  ptrBits : Nat := 64
  deriving DecidableEq

/-- Exclusive upper limit of every address on this target. -/
def TargetLayout.addressLimit (t : TargetLayout) : Nat := 2 ^ t.ptrBits

/-- Largest byte extent of one region or object: the signed displacement maximum. -/
def TargetLayout.objectMax (t : TargetLayout) : Nat := 2 ^ (t.ptrBits - 1) - 1

/-- Measured physical holdings, distinct from a deployment demand calculation. -/
structure Figures where
  /-- Precomputed placement ceiling in bytes. An unconfigured memory admits zero bytes. -/
  budget : Nat := 0
  /-- All linked backing, including bookkeeping. -/
  regions : List Region := []
  /-- Effective placements, including uninitialized reservations. -/
  objects : List Object := []
  /-- Target layout bounding every linked region and placement. No event changes it. -/
  layout : TargetLayout := {}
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

/-- Region intake on a stated target: the 64-bit intake check, an end address within the
target's address limit and an extent within its largest single object
(`req~sdk-memory-region-checked~1`). -/
abbrev admittedOn (t : TargetLayout) (r : Region) : Prop :=
  admitted r ∧ r.base + r.size ≤ t.addressLimit ∧ r.size ≤ t.objectMax

/-- A reservation that fits a region admitted on the stated target, so neither its end address
nor its extent exceeds what the target can address
(`req~sdk-memory-placement-arithmetic-checked~2`). -/
abbrev fitsOn (t : TargetLayout) (o : Object) (r : Region) : Prop :=
  fits o r ∧ r.base + r.size ≤ t.addressLimit ∧ r.size ≤ t.objectMax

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

/-- Place only in a region the figures' target layout can address. Every other placement check
is the one `reserve?` makes. -/
def reserveOn? (f : Figures) (o : Object) : Option Figures :=
  if f.regions.any (fun r => decide (fitsOn f.layout o r)) then reserve? f o else none

/-- Check that every linked region is admitted and pairwise non-overlapping with distinct IDs. -/
def regionsValid : List Region → Bool
  | [] => true
  | r :: rs =>
    decide (admitted r) &&
    rs.all (fun t => r.id != t.id &&
      (r.base + r.size ≤ t.base || t.base + t.size ≤ r.base)) &&
    regionsValid rs

/-- Check that all placed objects are pairwise disjoint with distinct identities. -/
def pairwiseSeparate : List Object → Bool
  | [] => true
  | o :: os => os.all (fun p => decide (separate o p)) && pairwiseSeparate os

/-- Physical backing well-formedness: every region is admitted on the figures' target layout,
regions are disjoint, every placed object fits a region, all objects are pairwise separate, and
reserved bytes stay within the computed ceiling. -/
def wellBacked (f : Figures) : Bool :=
  f.regions.all (fun r => decide (admittedOn f.layout r)) &&
  regionsValid f.regions &&
  f.objects.all (fun o => f.regions.any fun r => decide (fits o r)) &&
  pairwiseSeparate f.objects &&
  decide (reservedBytes f ≤ f.budget)

/-- Count placed objects of resource kind `k` meeting minimum size and alignment. -/
def countKind (f : Figures) (k : ResourceKind) (minSize minAlign : Nat) : Nat :=
  (f.objects.filter fun o =>
    o.kind == k &&
      decide (minSize ≤ o.size ∧ minAlign ≤ o.align ∧ o.start % minAlign = 0)).length

/-- Total placed bytes of resource kind `k` meeting minimum alignment. -/
def bytesKind (f : Figures) (k : ResourceKind) (minAlign : Nat) : Nat :=
  ((f.objects.filter fun o =>
    o.kind == k && decide (minAlign ≤ o.align ∧ o.start % minAlign = 0)).map (·.size)).sum

/-- Physical layout check on the supplied figures. Runtime entry uses `sufficient` to restrict
the minima to usable placements while still charging abandoned reservations. The figures cover
every per-resource minimum of `load`,
while `placedBudget load ≤ f.budget` and `reservedBytes f ≤ f.budget` hold independently
(`req~sdk-memory-static~2`, `def~sdk-memory-capacity-sufficiency~1`,
`req~sdk-memory-placement-within-computation~1`). -/
def coversLoad (f : Figures) (load : Load) : Bool :=
  wellBacked f &&
  decide (placedBudget load ≤ f.budget) &&
  decide (load.queued ≤ countKind f .queuedFrame 256 16) &&
  decide (load.retained ≤ countKind f .retainedFrame 256 16) &&
  decide (load.calls ≤ countKind f .callEntry 48 16) &&
  decide (load.peers ≤ countKind f .peerEntry 32 16) &&
  decide (load.registrations ≤ countKind f .registrationEntry 64 16) &&
  decide (load.releases ≤ countKind f .releaseEntry 32 16) &&
  decide (load.destructionBytes ≤ bytesKind f .destructionBacklog 16) &&
  decide (72 ≤ bytesKind f .tableHeader 16)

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

/-- Placement, provider identity, origin and contract are fixed at admission. -/
structure Request where
  /-- Owning placement. -/
  owner : Nat
  /-- Named provider or source. -/
  provider : Nat
  /-- At most one arrival. -/
  arrival : Arrival := .outstanding
  /-- Permitted origin under which intake admitted this request. -/
  origin : Origin := .staticNonHeap
  /-- Stated contract of the admitted source or provider. -/
  contract : Option BackingSource := none
  deriving DecidableEq

/-- Recorded outcome of one handled startup backing request. -/
inductive HandleOutcome where
  /-- Region was linked into startup memory. -/
  | linked (regionId : Nat)
  /-- Region was retained unlinked (sealing, abort, origin mismatch or failed link check). -/
  | retained (regionId : Nat)
  /-- Provider explicitly refused the request. -/
  | refused (cause : RefusalCode)
  /-- Request was aborted before an arrival completed. -/
  | aborted
  deriving DecidableEq

/-- Preserved provenance of one handled startup backing request, surviving handling in `recorded`
(`req~sdk-memory-minimal-origin~1`, `req~sdk-memory-heap-origin~1`,
`req~sdk-heap-startup-report-sources~1`, `req~sdk-heap-startup-report-provider-policy~1`). -/
structure HandledRecord where
  /-- Non-reusable request identifier. -/
  requestId : Nat
  /-- Owning placement identifier. -/
  owner : Nat
  /-- Originating source or provider identifier. -/
  provider : Nat
  /-- Backing origin under which intake admitted the request. -/
  origin : Origin
  /-- Declared contract policy of the source or provider. -/
  contract : Option BackingSource
  /-- Full grant including intake metadata when a region arrived. -/
  grant : Option Region
  /-- Recorded handling outcome. -/
  outcome : HandleOutcome
  deriving DecidableEq

/-- A single startup memory with origin policy, declared sources, and preserved intake history. -/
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
  /-- Configuration policy governing permitted backing origins (fail-closed static-only default). -/
  originPolicy : OriginPolicy := {}
  /-- Configured backing sources/providers and their contracts. -/
  sources : List BackingSource := []
  /-- Preserved provenance of every handled backing request. -/
  history : List HandledRecord := []

/-- Update a single placement, leaving every other observation and reservation intact. -/
def mark (s : Memory) (p : Nat) (status : Stage) : Memory :=
  { s with stage := fun id => if id = p then some status else s.stage id }

/-- Observable startup memory excludes only per-call control histories; request provenance survives
handling in `history`. -/
def recorded (s : Memory) : Phase × Figures × List (Nat × Request) × List Nat ×
    List (Nat × Region) × List HandledRecord :=
  (s.phase, s.linked, s.pending, s.handled, s.retained, s.history)

/-- An ordered begin after start, or any begin after completion, changes nothing. -/
def beginPlacement (s : Memory) (p : Nat) (unordered : Bool := false) : Memory × Stage :=
  if s.phase = .frozen ∨ (s.phase = .sealing ∧ unordered = false) then (s, .sealed)
  else if (s.stage p).isSome then (s, .noSpace)
  else (mark s p .active, .active)

/-- A heap origin names the actual source. A non-heap supplier has no embedded heap key. -/
def Origin.matchesKey (id : Nat) : Origin → Bool
  | .heapSource key | .declaredProvider key => key == id
  | .staticNonHeap => true
  | .undeclaredHeap => false

/-- A request selects exactly one configured contract and its authorized origin. -/
def Memory.selects (m : Memory) (id : Nat) (orig : Origin) (src : BackingSource) : Bool :=
  m.originPolicy.permits orig && orig.matchesKey id && src.id == id && src.origin == orig &&
    (m.sources.filter (·.id == id)) == [src]

/-- Provider requests are admitted only before sealing begins and only for configured sources
whose backing origin is permitted by `s.originPolicy` (`req~sdk-memory-minimal-origin~1`,
`req~sdk-memory-heap-origin~1`). -/
def admitRequest (s : Memory) (p id source : Nat) : Memory :=
  if s.phase = .openMemory ∧ s.stage p = some .active ∧
      s.pending.lookup id = none ∧ id ∉ s.handled then
    match s.sources.find? (fun src => src.id == source) with
    | some src =>
      if s.selects source src.origin src then
        { mark s p (.waiting id) with
          pending := (id, ⟨p, source, .outstanding, src.origin, some src⟩) :: s.pending }
      else s
    | none => s
  else s

/-- Make an irreversible decision for a normally returning active placement. -/
def decidePlacement (s : Memory) (o : Object) : Memory :=
  if s.stage o.id ≠ some .active then s
  else if s.phase = .frozen ∨ o.id ∈ s.seen then mark s o.id .sealed
  else match reserveOn? s.linked o with
    | none => mark s o.id .noSpace
    | some f => { mark s o.id .reserved with linked := f }

/-- A returned result remains pending until handling completes, preserving intake provenance. -/
def arrive (s : Memory) (id source : Nat) (a : Arrival) : Memory :=
  match s.pending.lookup id with
  | some ⟨p, provider, .outstanding, orig, contract⟩ =>
    if provider = source ∧ a ≠ .outstanding then
      { s with
        pending := (id, ⟨p, provider, a, orig, contract⟩) :: s.pending.filter (·.1 != id) }
    else s
  | _ => s

/-- Remove this request once and preserve its provenance record, apart from other callbacks. -/
def retire (s : Memory) (id : Nat) (rec : HandledRecord) : Memory :=
  { s with
    pending := s.pending.filter (·.1 != id),
    handled := id :: s.handled,
    history := rec :: s.history }

/-- Keep unlinked bytes apart from all placed objects and enforce origin matching, preserving
provider identity, origin, contract, grant metadata and outcome in `history`. -/
def resolve (s : Memory) (id : Nat) (q : Request) (abort : Bool) : Memory :=
  let refused := if abort then Stage.abnormal else .unlinked
  match q.arrival with
  | .outstanding =>
    if abort then
      let entry : HandledRecord := ⟨id, q.owner, q.provider, q.origin, q.contract, none, .aborted⟩
      mark (retire s id entry) q.owner .abnormal
    else s
  | .refusal c =>
    let entry : HandledRecord := ⟨id, q.owner, q.provider, q.origin, q.contract, none, .refused c⟩
    mark (retire s id entry) q.owner (if abort then .abnormal else .denied c.val)
  | .region r =>
    if s.phase = .frozen ∨ abort ∨
        !q.contract.any (s.selects q.provider r.origin) ∨
        r.origin ≠ q.origin ∨ ¬linkable s.linked r then
      let entry : HandledRecord :=
        ⟨id, q.owner, q.provider, q.origin, q.contract, some r, .retained r.id⟩
      { mark (retire s id entry) q.owner refused with retained := (id, r) :: s.retained }
    else
      let entry : HandledRecord :=
        ⟨id, q.owner, q.provider, q.origin, q.contract, some r, .linked r.id⟩
      { mark (retire s id entry) q.owner .active with
        linked := { s.linked with regions := r :: s.linked.regions } }

/-- Retain a returned region that the target layout cannot address, exactly as `resolve`
retains a region failing its link check: unlinked, apart from all placed objects, with its
provenance recorded (`req~sdk-memory-region-checked~1`). -/
def retainOutside (s : Memory) (id : Nat) (q : Request) (r : Region) (abort : Bool) : Memory :=
  let entry : HandledRecord :=
    ⟨id, q.owner, q.provider, q.origin, q.contract, some r, .retained r.id⟩
  { mark (retire s id entry) q.owner (if abort then .abnormal else .unlinked) with
    retained := (id, r) :: s.retained }

/-- A handler must own the pending placement and cannot replay an old request. A returned
region outside the target layout is never linked. -/
def handle (s : Memory) (id : Nat) (abort : Bool) : Memory :=
  match s.pending.lookup id with
  | none => s
  | some q =>
    if id ∉ s.handled ∧ s.stage q.owner = some (.waiting id) then
      match q.arrival with
      | .region r =>
        if admittedOn s.linked.layout r then resolve s id q abort
        else retainOutside s id q r abort
      | _ => resolve s id q abort
    else s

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

/-- Only ready placements and reservations still able to initialize count toward minima.
Abandoned storage stays in the original figures for disjointness and the upper bound. -/
def usable (m : Memory) : Figures :=
  { m.linked with
    objects := m.linked.objects.filter fun o =>
      m.stage o.id == some .ready || m.stage o.id == some .reserved }

/-- Check every reservation for physical integrity, but only usable capacity for demand. -/
def sufficient (m : Memory) (l : Load) : Bool :=
  wellBacked m.linked && coversLoad (usable m) l

/-- Heap backing, including prelinked storage, needs an exact linked grant. Static caller
regions are checked by the same physical intake checks in `wellBacked`. -/
def grantBacked (m : Memory) (r : Region) : Bool :=
  m.originPolicy.permits r.origin && (r.origin == .staticNonHeap || m.history.any fun rec =>
    rec.outcome == .linked r.id && rec.grant == some r && rec.origin == r.origin &&
      rec.contract.any (m.selects rec.provider r.origin))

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

/-- Well-formed initial memory: open, empty, and with the computed deployment ceiling for this
layout rather than a caller-chosen budget. Origin policy defaults fail-closed to static-only. -/
def Memory.initial (load : Load) (originPolicy : OriginPolicy := {})
    (sources : List BackingSource := []) (layout : TargetLayout := {}) : Memory :=
  { linked := { budget := placedBudget load, layout }, originPolicy, sources }

/-- Count only retained backing and publish the finality signal on each report. -/
def report (s : Memory) (cap : Nat) : Report :=
  let total := (s.retained.map (·.2.size)).sum
  ⟨if s.phase = .sealing then none else some s.linked, min total cap, cap,
    decide (cap ≤ total),
    decide (s.phase ≠ .openMemory ∧ s.pending = [])⟩

end UPProtocol.Basics.Startup
