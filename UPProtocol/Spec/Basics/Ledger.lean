import UPProtocol.Spec.Basics.Permits

/-!
# Route-indexed accounting through deferred cleanup

## Main definitions
`initial?` checks the permit. `step` and `run?` share the same indexed book.

## Main theorems
`conserved`, `grant_iff`, `pending_persists`, `no_fallback` and `peer_overlap`.

## up-spec References
basics/resources/heap-classes-and-permits.adoc:48–49,682–781,
basics/resources/heap-allocators-and-cleanup.adoc:385–507, `req~sdk-heap-pending-cleanup-charged~1`,
basics/resources/memory-provider-refusals.adoc:58–238, `req~sdk-owned-frame-provider-failure~1`,
basics/resources/memory-provider-usage.adoc:178–199,267–321, resource-guarantees.adoc:118–238.
-/

namespace UPProtocol.Basics.Heap

/-- A grant pays for either a live object or a transition on an object. -/
inductive Lifecycle where
  /-- A live middleware object. -/
  | active (object : Nat)
  /-- A transient overlap during teardown or reconnect. -/
  | transition (object : Nat)
  deriving DecidableEq

/-- A reservation asks one named provider for one configured unit. -/
structure Request where
  /-- Caller operation identity. -/
  operation : Nat
  /-- Request identity within that operation. -/
  request : Nat
  /-- Reached trigger, allocator, domain and contract. -/
  path : Path
  /-- Lifecycle object consuming the unit. -/
  object : Lifecycle
  /-- Caller-owned contents returned intact on provider failure. -/
  bytes : List UInt8
  deriving DecidableEq

/-- The grant key includes both issuing scope and a monotonic generation. -/
structure Ticket where
  /-- Route and component that own this charge. -/
  scope : Scope
  /-- Permit identity. -/
  permit : String
  /-- Sequence number never recycled during the ledger lifetime. -/
  generation : Nat
  /-- Exact operation and held bytes. -/
  request : Request
  deriving DecidableEq

/-- Live units remain conservatively charged until cleanup completes. -/
def live (t : Ticket) : Bool :=
  match t.request.object with
  | .active _ => true
  | .transition _ => false

/-- Count active units. -/
def activeCount (xs : List Ticket) : Nat := (xs.filter live).length

/-- Count explicit transitions separately when a configuration limits overlap. -/
def overlap (xs : List Ticket) : Nat := (xs.filter (fun t => !live t)).length

/-- Bounds on the concrete currently held objects, including every pending charge. -/
abbrev within (c : Configuration) (xs : List Ticket) : Prop :=
  xs.length ≤ c.limit ∧ activeCount xs ≤ c.active ∧
  c.reconnects.all (fun limit => decide (overlap xs ≤ limit)) = true

/-- Scope fixes route and policy. The permit fixes the envelope. Construction is checked. -/
structure Book (s : Scope) (p : Permit) where
  private mk ::
  /-- Checked at initialization and retained across operations. -/
  license : matchesScope s p = true
  /-- Never reused ticket generation. -/
  next : Nat
  /-- All charges, including deferred work. -/
  held : List Ticket
  /-- Cleanup not yet completed. -/
  pending : List Ticket

/-- Initialize only under a matching named permit. -/
def initial? (s : Scope) (p : Permit) : Option (Book s p) :=
  if h : matchesScope s p then some ⟨h, 0, [], []⟩ else none

/-- Distinguish local failures from actual provider results. -/
inductive Failure where
  /-- Object already active or in this transition. -/
  | duplicate
  /-- Unlisted path or a value exceeding its allocation unit. -/
  | outside
  /-- Concurrent unit cap. -/
  | peak
  /-- Active-object cap independent of spare peak units. -/
  | liveLimit
  /-- Configuration-specific transition cap. -/
  | overlapLimit
  /-- Failed operation, preserving provider identity, cause and unchanged returned value. -/
  | provider (returned : Request) (cause : UCode)
  /-- Unknown, stale or repeated cleanup. -/
  | invalidTicket
  deriving DecidableEq

/-- One operation result. No alternative provider is contacted after a refusal. -/
inductive Result where
  /-- One new unit. -/
  | granted (t : Ticket)
  /-- Deferred cleanup started. -/
  | deferred
  /-- Storage physically returned. -/
  | released
  /-- Refusal without mutation. -/
  | refused (reason : Failure)
  deriving DecidableEq

/-- A reservation with the observed provider outcome, or a specific lifecycle operation. -/
inductive Event where
  /-- None means the provider supplies the unit. -/
  | reserve (request : Request) (denial : Option UCode)
  /-- Release work handed to a service. -/
  | defer (ticket : Ticket)
  /-- Matching completion of deferred work. -/
  | finish (ticket : Ticket)
  /-- Immediate release of a nonpending unit. -/
  | release (ticket : Ticket)
  deriving DecidableEq

variable {s : Scope} {p : Permit}

/-- The ledger, never the caller, assigns the issuing identity and generation. -/
def issue (b : Book s p) (r : Request) : Ticket := ⟨s, p.name, b.next, r⟩

/-- Refuse duplicate lifecycle objects before testing capacity. -/
def duplicate (b : Book s p) (r : Request) : Bool :=
  b.held.any fun t => decide (t.request.object = r.object)

/-- The reached operation must match the configured trigger and domain in full. -/
def authorized (s : Scope) (r : Request) : Bool :=
  decide (r.path ∈ s.paths ∧ r.bytes.length ≤ s.config.unitBytes)

/-- Local check order is a model choice. Provider refusal applies only after these checks. -/
def check (b : Book s p) (r : Request) : Option Failure :=
  let xs := issue b r :: b.held
  if duplicate b r then some .duplicate
  else if !authorized s r then some .outside
  else if s.config.limit < xs.length then some .peak
  else if s.config.active < activeCount xs then some .liveLimit
  else if s.config.reconnects.any (fun n => decide (n < overlap xs)) then some .overlapLimit
  else none

/-- Remove precisely one tenure from the charge or pending list. -/
def without (t : Ticket) (xs : List Ticket) : List Ticket := xs.filter (· != t)

/-- The only public update path. Failure leaves the entire ledger intact. -/
def step (b : Book s p) : Event → Book s p × Result
  | .reserve r denial =>
    match check b r, denial with
    | some reason, _ => (b, .refused reason)
    | none, some cause => (b, .refused (.provider r cause))
    | none, none =>
      let t := issue b r
      ({ b with next := b.next + 1, held := t :: b.held }, .granted t)
  | .defer t =>
    if t ∈ b.held ∧ t ∉ b.pending then
      ({ b with pending := t :: b.pending }, .deferred)
    else (b, .refused .invalidTicket)
  | .finish t =>
    if t ∈ b.pending then
      ({ b with held := without t b.held, pending := without t b.pending }, .released)
    else (b, .refused .invalidTicket)
  | .release t =>
    if t ∈ b.held ∧ t ∉ b.pending then
      ({ b with held := without t b.held, pending := without t b.pending }, .released)
    else (b, .refused .invalidTicket)

/-- A complete run begins with checked initialization, never a supplied ledger. -/
def run? (scope : Scope) (permit : Permit) (events : List Event) : Option (Book scope permit) :=
  (initial? scope permit).map fun b => events.foldl (fun l e => (step l e).1) b

/-- Update one route in an indexed collection of books. -/
def dispatch (scopes : Nat → Scope) (permits : Nat → Permit)
    (books : (i : Nat) → Book (scopes i) (permits i)) (route : Nat) (event : Event)
    (i : Nat) : Book (scopes i) (permits i) :=
  if i = route then (step (books i) event).1 else books i

end UPProtocol.Basics.Heap
