import UPProtocol.Spec.Transport.Iceoryx2

/-!
# iceoryx2 deferred return, endpoint pins and producer arbitration

## Main definitions

`Bank`, `winner`, `lifecycle`, `localStep`, `workerStep`, `propose`, `valid`, `step`.

## Main theorems

See `UPProtocol.Thm.Transport.Iceoryx2` for proofs of the following results.
`reserve_requires_debit`, `arrivals_accounted`, `repayment_unique`, `stale_worker`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc`
  * `req~ssr-binding-iceoryx2-completion-queue-reserved~1`
  * `req~ssr-binding-iceoryx2-completion-queue-bound~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/cell-reuse-and-teardown.adoc`
  * `req~ssr-binding-iceoryx2-t-reserves-h-before-reserved~1`
  * `req~ssr-binding-iceoryx2-done-ends-h-once~1`
  * `req~ssr-binding-iceoryx2-t-observes-ack-before-replace~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-release-and-accounting.adoc`
  * `req~ssr-binding-iceoryx2-terminal-accounting-window~1`
  * `req~ssr-binding-iceoryx2-four-distinct-milestones~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-arbitration.adoc`
  * `req~ssr-binding-iceoryx2-arbitrator-selects-first-true~1`
-/

namespace UPProtocol.Transport.Iceoryx2

/-- Endpoint slots keep their S charge through destruction and failed cleanup. -/
inductive Membership where
  /-- Active registry slot. -/
  | active
  /-- Retired but queued data may still drain. -/
  | retiredOpen
  /-- Acquire-sealed with zero pins. -/
  | sealed
  /-- Detached and destruction-ready. -/
  | detached
  /-- Manager has exclusive destruction authority. -/
  | destroying
  /-- Cleanup failed and S remains charged. -/
  | failed
  /-- Destruction-complete published. -/
  | acknowledged
  deriving DecidableEq

/-- A lease pins one exact incarnation, never an endpoint number alone. -/
structure Lease where
  /-- Index into the endpoint ledger. -/
  endpoint : Nat
  /-- Identity of this endpoint lifetime. -/
  incarnation : Nat
  deriving DecidableEq

/-- Producer control is a single protected word per return queue. -/
inductive Producer where
  /-- No producer capability outstanding. -/
  | free
  /-- One worker holds arbitration authority. -/
  | arbitrating (worker : Nat)
  /-- Only the named worker may produce. -/
  | granted (worker : Nat)
  deriving DecidableEq

/-- Per-endpoint request flags, round-robin cursor and actual arrival/return queues. -/
structure Endpoint where
  /-- Replacement generation. -/
  incarnation : Nat := 0
  /-- Retirement and destruction status. -/
  membership : Membership := .active
  /-- Sample identities awaiting acquisition. -/
  incoming : List Nat := []
  /-- Samples physically committed to the return queue. -/
  returned : List Nat := []
  /-- Exclusive queue authorization. -/
  producer : Producer := .free
  /-- Workers with a published request. -/
  requests : List Nat := []
  /-- First position for the next cyclic arbitration. -/
  cursor : Nat := 0
  deriving DecidableEq

/-- A pre-reservation debit is external to the physical FREE cell. -/
inductive Phase where
  /-- Uncharged physical cell. -/
  | free
  /-- External H debit before RESERVED. -/
  | debited
  /-- Charged cell reserved. -/
  | reserved
  /-- Endpoint pinned before queue access. -/
  | pinned
  /-- Holder owns the sample. -/
  | live
  /-- Drop published the body. -/
  | ready
  /-- Private worker acquired READY. -/
  | claimed
  /-- Request flag published. -/
  | requested
  /-- Producer grant acquired and request cleared. -/
  | producing
  /-- Return physically committed. -/
  | committed
  /-- Queue method completed. -/
  | finished
  /-- Producer authority released. -/
  | released
  /-- Payload access disarmed. -/
  | inert
  /-- Final pin removed, H still charged. -/
  | decremented
  /-- Terminal word published and H repaid. -/
  | done
  /-- Fault pending, custody retained. -/
  | fault
  deriving DecidableEq

/-- Fault observations distinguish proved rollback from an uncertain producer. -/
inductive Fault where
  /-- No commit and queue proved quiescent. -/
  | uncommittedQuiescent
  /-- Producer custody remains uncertain. -/
  | uncertain
  deriving DecidableEq

/-- Per-cell terminal word models a lifetime wrapping tally alongside the phase. -/
structure Owner where
  /-- Fresh identity assigned on debit. -/
  tenure : Nat := 0
  /-- Physical or logical milestone. -/
  phase : Phase := .free
  /-- Exact pin while endpoint access remains possible. -/
  lease : Option Lease := none
  /-- Armed sample before physical commit. -/
  sample : Option Nat := none
  /-- Distinct fault observations for the tenure. -/
  faults : List Fault := []
  /-- Lifetime completion count modulo 2^32. -/
  tally : UInt32 := 0
  deriving DecidableEq

/-- Per-endpoint queue geometry is independent of aggregate owners H and endpoints S. -/
structure Bounds where
  /-- Submission queue Q. -/
  submission : Nat
  /-- Static publisher sample count N. -/
  publisher : Nat
  /-- Installed completion capacity Kc. -/
  completion : Nat
  deriving DecidableEq

/-- Aggregate H and S budgets, physical slots, and an unbounded proof log of repayments. -/
structure Bank where
  /-- Aggregate H budget. -/
  capacity : Nat
  /-- Endpoint S budget. -/
  slots : Nat
  /-- Uniform per-endpoint queue capacities for this instance. -/
  bounds : Bounds
  /-- Reserved storage, distinct from both operating queues and history. -/
  reserved : Nat × Nat
  /-- Refusals by sample, holding route and first responsible actor. -/
  refusals : List (Nat × Nat × Refusal) := []
  /-- Independent owner cells. -/
  cells : List Owner
  /-- Fixed endpoint ledger. -/
  endpoints : List Endpoint
  /-- Fresh identity supply shared by arrivals and tenures. -/
  next : Nat := 0
  /-- H credits debited before reservation and repaid on rollback or DONE. -/
  debits : Nat := 0
  /-- Arrival history for the sample-conservation check. -/
  arrivals : List Nat := []
  /-- Returns whose endpoint has since been replaced. -/
  archived : List Nat := []
  /-- Ghost record of terminal tenures. -/
  repayments : List Nat := []
  deriving DecidableEq

/-- Provision a uniform queue envelope. Arithmetic is unbounded in the logical model. -/
def provision (h s : Nat) (q : Bounds) : Bank :=
  { capacity := h, slots := s, cells := List.replicate h {}, endpoints := List.replicate s {}
    bounds := q, reserved := (s * q.submission,s * q.completion) }

/-- Check the uniform queue, context, flag and producer bounds at 64-bit width. -/
def fitsBank (h s : Nat) (q : Bounds) : Bool :=
  [q.submission,q.publisher,q.completion,h+s,s*h,2*h+1,s*q.submission,s*q.completion].all
    (· < 2^64)

/-- Refuse insufficient completion capacity or storage for any endpoint. -/
def configure (h s : Nat) (q : Bounds) (sub ret : Nat) : Option Bank :=
  if !fitsBank h s q || q.submission == 0 || q.publisher == 0 || q.completion < q.publisher ||
      sub < s * q.submission || ret < s * q.completion then none
  else some (provision h s q)

/-- A finite default envelope, with one incoming position and H further publisher slots. -/
def initial (h s : Nat) : Bank := provision h s ⟨1,h+1,h+1⟩

/-- The tally is not an incarnation token. Tenures are minted at the external debit. -/
def charged (c : Owner) : Bool := c.phase != .free && c.phase != .done

/-- Aggregate H includes pending reservations, faulted cells and outstanding leases. -/
def used (b : Bank) : Nat := (b.cells.filter charged).length

/-- Aggregate n is the ledger of all exact endpoint leases, including pre-pop pins. -/
def pins (b : Bank) (l : Lease) : Nat := (b.cells.filter (·.lease == some l)).length

/-- The authority of T or a specific worker/manager is part of every event. -/
inductive Actor where
  /-- Exclusive transport authority T. -/
  | transport
  /-- Cell's dedicated worker with tenure. -/
  | worker (index tenure : Nat)
  /-- Endpoint's destruction manager. -/
  | manager (lease : Lease)
  /-- Live sample holder. -/
  | holder (sample : Nat)
  deriving DecidableEq

/-- Each operation is an atomic observation or publication at the stated ordering. -/
inductive Action where
  /-- Enqueue fresh sample. -/
  | arrive
  /-- Publisher takes a committed return out of the finite queue. -/
  | collect
  /-- Acquire aggregate credit. -/
  | debit
  /-- Install RESERVED. -/
  | reserve
  /-- Acquire endpoint lease. -/
  | pin
  /-- Inspect or remove queue head. -/
  | pop
  /-- Roll back an unpinned reservation. -/
  | cancel
  /-- Release-publish READY. -/
  | drop
  /-- Acquire-claim READY. -/
  | claim
  /-- Publish SeqCst request. -/
  | request
  /-- Attempt FREE to ARBITRATING. -/
  | arbitrate
  /-- Scan flags and transfer producer authority. -/
  | grant
  /-- Acquire grant and clear flag. -/
  | acquire
  /-- Physically publish to the return queue. -/
  | commit
  /-- Finish the queue method. -/
  | finish
  /-- Publish producer FREE. -/
  | release
  /-- Disable payload access. -/
  | disarm
  /-- Release the endpoint pin. -/
  | decrement
  /-- Release-publish the terminal word. -/
  | done
  /-- Acquire-observe DONE and reclaim. -/
  | reclaim
  /-- Enter retired-open. -/
  | retire
  /-- Acquire-seal retired zero. -/
  | seal
  /-- Detach registry core. -/
  | detach
  /-- Manager acquires destruction authority. -/
  | destroy
  /-- Destruction fails. -/
  | failed
  /-- Publish successful destruction. -/
  | acknowledge
  /-- Acquire acknowledgement and reset. -/
  | replace
  /-- Record distinct fault evidence. -/
  | fault (reason : Fault)
  deriving DecidableEq

/-- One event selects a cell and an exact endpoint. -/
structure Event where
  /-- Authority acting at this step. -/
  actor : Actor
  /-- Selected atomic milestone. -/
  action : Action
  /-- Owner cell index. -/
  cell : Nat := 0
  /-- Endpoint and incarnation for endpoint-dependent steps. -/
  endpoint : Lease := ⟨0,0⟩
  deriving DecidableEq

/-- Select one request in a single cyclic pass without reading any other owner's body. -/
def winner (h : Nat) (e : Endpoint) : Option Nat :=
  ((List.range h).map (fun i => (e.cursor + i) % h)).find? e.requests.contains

/-- T and D coordinate retirement, Acquire sealing, destruction and fresh replacement. -/
def lifecycle (b : Bank) (v : Event) (e : Endpoint) : Option Endpoint := do
  let t := v.actor == .transport
  let manager := v.actor == .manager v.endpoint
  match v.action, e.membership with
  | .retire, .active => guard t; return { e with membership := .retiredOpen }
  | .seal, .retiredOpen =>
    guard (t && e.incoming.isEmpty && pins b v.endpoint == 0 && e.producer == .free)
    return { e with membership := .sealed }
  | .detach, .sealed => guard t; return { e with membership := .detached }
  | .destroy, .detached => guard manager; return { e with membership := .destroying }
  | .failed, .destroying => guard manager; return { e with membership := .failed }
  | .acknowledge, .destroying => guard manager; return { e with membership := .acknowledged }
  | .replace, .acknowledged => guard t; return { incarnation := e.incarnation + 1 }
  | _, _ => none

/-- Replace only the selected cell. -/
def setOwner (b : Bank) (i : Nat) (c : Owner) : Bank := { b with cells := b.cells.set i c }

/-- Replace only the selected return queue. -/
def setEndpoint (b : Bank) (i : Nat) (e : Endpoint) : Bank :=
  { b with endpoints := b.endpoints.set i e }

/-- Endpoint-independent steps. Old DONE may follow a new endpoint incarnation. -/
def localStep (b : Bank) (v : Event) (c : Owner) : Option Bank := do
  let t := v.actor == .transport
  let worker := v.actor == .worker v.cell c.tenure
  let put := setOwner b v.cell
  let phase := fun p => put { c with phase := p }
  match v.action, c.phase with
  | .debit, .free =>
    guard (t && b.debits < b.capacity && used b < b.capacity)
    let booked := put { c with phase := .debited, tenure := b.next }
    return { booked with next := b.next + 1, debits := b.debits + 1 }
  | .reserve, .debited => guard t; return phase .reserved
  | .cancel, .debited | .cancel, .reserved =>
    guard t
    return { put { tally := c.tally } with debits := b.debits - 1 }
  | .drop, .live =>
    let some id := c.sample | none
    guard (v.actor == .holder id)
    return phase .ready
  | .claim, .ready => guard worker; return phase .claimed
  | .done, .decremented =>
    guard (worker && !b.repayments.contains c.tenure)
    let terminal := { c with phase := Phase.done, tally := c.tally + 1 }
    return { put terminal with repayments := c.tenure :: b.repayments, debits := b.debits - 1 }
  | .reclaim, .done => guard t; return put { tally := c.tally }
  | _, _ => none

/-- Validate and pin before the pop. Empty undoes n, the reservation and H, without DONE. -/
def acquireSample (b : Bank) (v : Event) (c : Owner) (e : Endpoint) : Option Bank := do
  guard (v.actor == .transport)
  guard (e.membership == .active || e.membership == .retiredOpen)
  match v.action, c.phase with
  | .pin, .reserved =>
    return setOwner b v.cell { c with phase := .pinned, lease := some v.endpoint }
  | .pop, .pinned =>
    guard (c.lease == some v.endpoint)
    match e.incoming with
    | [] => return { setOwner b v.cell { tally := c.tally } with debits := b.debits - 1 }
    | id :: rest =>
      let a := setOwner b v.cell { c with phase := .live, sample := some id }
      return setEndpoint a v.endpoint.endpoint { e with incoming := rest }
  | _, _ => none

/-- Transfer physical custody, retaining the lease through the subsequent release steps. -/
def commit (b : Bank) (i j id : Nat) (c : Owner) (e : Endpoint) : Bank :=
  setEndpoint (setOwner b i { c with phase := .committed, sample := none }) j
    { e with returned := e.returned ++ [id] }

/-- SeqCst request operations and Acquire/Release producer-word handoff are atomic here. -/
def workerStep (b : Bank) (v : Event) (c : Owner) (e : Endpoint) : Option Bank := do
  let i := v.cell
  guard (v.actor == .worker i c.tenure && c.lease == some v.endpoint)
  let put := fun x y => setEndpoint (setOwner b i x) v.endpoint.endpoint y
  let phase := fun p => { c with phase := p }
  match v.action, c.phase with
  | .request, .claimed =>
    return put (phase .requested) { e with requests := i :: e.requests }
  | .arbitrate, .requested =>
    guard (e.producer == .free)
    return put c { e with producer := .arbitrating i }
  | .grant, .requested =>
    guard (e.producer == .arbitrating i)
    match winner b.capacity e with
    | none => return put c { e with producer := .free }
    | some d =>
      return put c { e with producer := .granted d, cursor := (d + 1) % b.capacity }
  | .acquire, .requested =>
    guard (e.producer == .granted i && e.requests.contains i)
    return put (phase .producing) { e with requests := e.requests.erase i }
  | .commit, .producing =>
    guard (e.producer == .granted i && e.returned.length < b.bounds.completion)
    guard (b.cells[i]? == some c && b.endpoints[v.endpoint.endpoint]? == some e &&
      e.incarnation == v.endpoint.incarnation)
    let some id := c.sample | none
    return commit b i v.endpoint.endpoint id c e
  | .finish, .committed => return put (phase .finished) e
  | .release, .finished =>
    guard (e.producer == .granted i)
    return put (phase .released) { e with producer := .free }
  | .disarm, .released => return setOwner b i (phase .inert)
  | .decrement, .inert =>
    return setOwner b i { c with phase := .decremented, lease := none }
  | .fault why, .producing =>
    let p := if why == .uncommittedQuiescent then Producer.free else e.producer
    return put { c with phase := .fault, faults := [why] } { e with producer := p }
  | .fault why, .fault =>
    guard (!c.faults.contains why)
    return setOwner b i { c with faults := why :: c.faults }
  | _, _ => none

/-- Publisher slots remain occupied through physical return until collection. -/
def occupied (b : Bank) (l : Lease) (e : Endpoint) : Nat :=
  let armed := b.cells.filter fun c => c.lease == some l && c.sample.isSome
  e.incoming.length + armed.length + e.returned.length

/-- A stale incarnation cannot touch a replacement. Arrivals mint distinct sample identities. -/
def propose (b : Bank) (v : Event) : Option Bank :=
  let cell := b.cells[v.cell]?
  (cell.bind (localStep b v)).orElse fun _ => do
    let e ← b.endpoints[v.endpoint.endpoint]?
    guard (e.incarnation == v.endpoint.incarnation)
    if v.action == .arrive then
      guard (v.actor == .transport && e.membership == .active)
      guard (e.incoming.length < b.bounds.submission)
      guard (occupied b v.endpoint e < b.bounds.publisher)
      let newer : Endpoint := { e with incoming := e.incoming ++ [b.next] }
      let a := setEndpoint b v.endpoint.endpoint newer
      return { a with next := b.next + 1, arrivals := b.next :: b.arrivals }
    if v.action == .collect then
      guard (v.actor == .transport)
      let id :: tail := e.returned | none
      let a := setEndpoint b v.endpoint.endpoint { e with returned := tail }
      return { a with archived := id :: b.archived }
    if let some updated := lifecycle b v e then
      let a := setEndpoint b v.endpoint.endpoint updated
      if v.action == .replace then return { a with archived := e.returned ++ b.archived }
      return a
    let c ← cell
    (acquireSample b v c e).orElse fun _ => workerStep b v c e

/-- Custody is disjoint across all arrivals, workers and committed returns. -/
def owners (b : Bank) : List Nat :=
  b.archived ++ b.cells.filterMap Owner.sample ++
    b.endpoints.flatMap fun e => e.incoming ++ e.returned

/-- Validate a live lease against the exact current endpoint. -/
def leaseValid (b : Bank) (l : Lease) : Bool :=
  b.endpoints[l.endpoint]?.any fun e => e.incarnation == l.incarnation &&
    (e.membership == .active || e.membership == .retiredOpen)

/-- Check the independent H ledger and both inclusions of the sample histories. -/
def conserved (b : Bank) : Bool :=
  b.debits == used b && b.arrivals.all (owners b).contains && (owners b).all b.arrivals.contains

/-- The same worker and tenure control the producer across its publication point. -/
def producerView (c : Owner) : Owner :=
  if c.phase == .producing && c.sample.isSome then { c with phase := .committed, sample := none }
  else c

/-- Completion storage is accounted separately from the endpoint control record. -/
def endpointView (e : Endpoint) : Endpoint := { e with returned := [] }

/-- Match a request or producer to the exact cell, endpoint incarnation and phase. -/
def workerAt (cs : List Owner) (l : Lease) (i : Nat) (phases : List Phase) : Bool :=
  cs[i]?.any fun c => c.lease == some l && phases.contains c.phase

/-- Bidirectional producer and request ownership with distinct active tenures. -/
def controls (cs : List Owner) (es : List Endpoint) (next : Nat) : Bool :=
  let active := cs.filter charged
  decide (active.map Owner.tenure).Nodup && active.all (·.tenure < next) &&
    (cs.zipIdx.all fun (c,i) =>
      let check := fun (l : Lease) => es[l.endpoint]?.any fun e =>
        e.incarnation == l.incarnation && (e.membership == .active ||
          e.membership == .retiredOpen) && match c.phase with
          | .requested => e.requests.contains i
          | .producing => false
          | .committed | .finished => e.producer == .granted i
          | _ => true
      let pinned := ![Phase.free,.debited,.reserved,.decremented,.done].contains c.phase
      let armed := [Phase.live,.ready,.claimed,.requested,.fault].contains c.phase
      c.lease.isSome == pinned && c.sample.isSome == armed && c.lease.all check) &&
    es.zipIdx.all fun (e,j) =>
      let atSlot := workerAt cs ⟨j,e.incarnation⟩
      decide e.requests.Nodup && e.requests.all (atSlot · [.requested]) &&
        match e.producer with
        | .free => true
        | .arbitrating i => atSlot i [.requested]
        | .granted i => atSlot i [.requested,.committed,.finished,.fault]

/-- These control checks are independent of which side holds a committed sample. -/
def disciplined (b : Bank) : Bool :=
  let cs := b.cells.map producerView
  let es := b.endpoints.map endpointView
  controls cs es b.next && cs.all (fun c => !charged c || !b.repayments.contains c.tenure) &&
    decide (b.refusals.map Prod.fst).Nodup &&
    b.bounds.publisher ≤ b.bounds.completion &&
    b.reserved == (b.slots * b.bounds.submission,b.slots * b.bounds.completion)

/-- Separate operational queue caps. History never consumes either quota. -/
def within (q : Bounds) (e : Endpoint) : Bool :=
  e.incoming.length ≤ q.submission && e.returned.length ≤ q.completion

/-- Global checks at the commit point, including disjoint ownership, S, H, n and payments. -/
def valid (b : Bank) : Bool :=
  conserved b && b.cells.length == b.capacity && b.endpoints.length == b.slots &&
    used b ≤ b.capacity && decide (owners b).Nodup && decide b.repayments.Nodup &&
    (disciplined b && b.endpoints.all (within b.bounds))

/-- A refused step cannot affect an unrelated endpoint or fabricate a completion. -/
def step (b : Bank) (v : Event) : Bank :=
  match propose b v with
  | none => b
  | some q => if valid q then q else b

/-- Observers distinguish disabled actions, ledger violations and actual changes. -/
inductive Outcome where
  /-- Actor or operation precondition failed, including queue pressure. -/
  | disabled
  /-- Proposed transition breaks a conservation or control invariant. -/
  | rejected
  /-- Successor was installed. -/
  | applied
  deriving DecidableEq

/-- Observable result of the exact proposal and ledger checks used by step. -/
def outcome (b : Bank) (v : Event) : Outcome :=
  match propose b v with
  | none => .disabled
  | some q => if valid q then .applied else .rejected

/-- Process a pinned pop using the actual frame provided by the queue at its head ID.
A failed check publishes READY directly, with the original lease and only one count. -/
def receiveHead (b : Bank) (i : Nat) (l : Lease) (h : Handle) (r : Limits)
    (fetch : Nat → Frame) (decode : Bytes → Option Metadata.Decoded) :
    Option (Option Message × Bank) := do
  guard (r.alignment == h.route.alignment && r.payload == h.route.maxBytes)
  let v := Event.mk .transport .pop i l
  let c ← b.cells[i]?
  guard (c.phase == .pinned && c.lease == some l)
  let a ← propose b v
  let cell ← a.cells[i]?
  let some id := cell.sample | do
    guard (valid a)
    return (none,a)
  match receive r h decode (fetch id) with
  | .ok m =>
    guard (valid a)
    return (some m,a)
  | .error why =>
    let q := setOwner a i { cell with phase := .ready }
    let refused := { q with refusals := (id,h.route.number,why) :: q.refusals }
    guard (valid refused)
    return (none,refused)

end UPProtocol.Transport.Iceoryx2
