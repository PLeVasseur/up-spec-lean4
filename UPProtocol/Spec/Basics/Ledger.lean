import UPProtocol.Spec.Basics.Permits
import UPProtocol.Spec.Basics.Status

/-!
# Route-indexed accounting through deferred cleanup

## Main definitions
`initial?` checks the permit. `step` and `run?` share the same indexed book.

## Main theorems
`conserved`, `grant_iff`, `pending_persists`, `no_fallback` and `peer_overlap`.
`run_issued`, `hold_provenance`, `hold_owner_unique`, `grant_binds_owner`,
`unsupported_release_refused`, `raw_release_marks_record_released`,
`operate_in_unissued`, `operate_in_release` and `stale_refused`.

## up-spec References
basics/resources/heap-classes-and-permits.adoc:790–805,
`req~sdk-heap-class2-permit-operations~2`, `req~sdk-heap-class2-permit-domain~2`,
`req~sdk-owned-frame-provider-selection~1`, `req~sdk-owned-frame-provider-ownership~1`,
`req~sdk-owned-frame-provider-ownership-at-most-once~1`,
basics/resources/heap-allocators-and-cleanup.adoc, `req~sdk-heap-pending-cleanup-charged~1`,
basics/resources/memory-providers.adoc:81–238,546–592,821–823,
`req~sdk-owned-frame-provider-no-fallback~1`,
`req~sdk-owned-frame-provider-contract-policy-release-wait~3`,
`req~sdk-owned-frame-provider-contract-size-zero~1`,
basics/resources/memory-provider-refusals.adoc:30–238, `req~sdk-owned-frame-provider-failure~1`,
basics/resources/memory-provider-usage.adoc:251–320,427–445,652–654,757–798,
`req~sdk-owned-frame-provider-calls-supported~1`,
`req~sdk-owned-frame-provider-calls-conditions-supported~1`,
`req~sdk-owned-frame-provider-hands-initialization~3`,
`req~sdk-owned-frame-provider-held-not-reused~2`,
`req~sdk-owned-frame-provider-resize-replaces~1`,
`req~sdk-owned-frame-provider-refused-resize-contents-kept~1`.
-/

namespace UPProtocol.Basics.Heap

/-- A grant pays for either a live object or a transition on an object. -/
inductive Lifecycle where
  /-- A live middleware object. -/
  | active (object : Nat)
  /-- A transient overlap during teardown or reconnect. -/
  | transition (object : Nat)
  deriving DecidableEq

/-- Inputs from selection and the pre-dispatch review of a particular provider call. -/
structure CallEvidence where
  /-- Allocator and domain selected for this operation, independently of the submitted path. -/
  selected : Nat × Nat
  /-- Actual calling context. -/
  context : Nat
  /-- Validity, ownership, concurrent-use and operation-specific contract conditions are
  positively supported (policy-level unsupported acquisition/release is checked directly
  against `Policy`). -/
  conditionsSupported : Bool
  /-- Checkable process-end and abnormal termination conditions have been excluded. -/
  prechecked : Bool
  /-- Provider contract affirmatively supports size-zero resize
  (`req~sdk-owned-frame-provider-contract-size-zero~1`). -/
  zeroResizeSupported : Bool := false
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
  /-- Reviewed before dispatch, even when the permit lists this allocator. -/
  call : CallEvidence
  /-- Authenticated holder to whom the granted block is bound
  (`req~sdk-owned-frame-provider-held-not-reused~2`). -/
  owner : Nat := 0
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

/-- Dispatch history is distinct from charges. Operation IDs are local to the route book. -/
structure Operations where
  /-- A provider denial terminates its operation, including any remaining requests. -/
  refused : List (Request × RefusalCode) := []
  /-- Completed requests cannot be reissued by changing their path or recycling a ticket. -/
  granted : List Request := []

/-- A closed operation or a spent request cannot dispatch again. -/
def Operations.closed (ops : Operations) (r : Request) : Bool :=
  ops.refused.any (fun row => row.1.operation == r.operation) ||
    ops.granted.any (fun q => q.operation == r.operation && q.request == r.request)

/-- One provider hold in the fixed-unit model. A move invalidates the old revision.
The charge ticket identifies the hold through every resize (memory-provider-usage.adoc:757–759). -/
structure Hold where
  /-- Original owner, authenticated by the caller. -/
  owner : Nat
  /-- Stable issuing scope, original allocator and domain. -/
  ticket : Ticket
  /-- Current handle generation within this hold. -/
  revision : Nat := 0
  /-- Logical size within the charged unit. -/
  size : Nat
  /-- Current block contents, separate from `ticket.request.bytes`
  (`req~sdk-owned-frame-provider-hands-initialization~3`,
  `req~sdk-owned-frame-provider-refused-resize-contents-kept~1`). -/
  contents : List UInt8 := ticket.request.bytes
  /-- Provider attempts already resolved, including unsuccessful ones. -/
  spent : List Nat := []
  /-- A completed release ends all access. -/
  released : Bool := false
  deriving DecidableEq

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
  /-- Persist operation outcomes without altering the charge book on denial. -/
  operations : Operations
  /-- Current owner, size, revision, spent attempts and release state of every hold that has
  been acted on, keyed by its ticket. Stale handles are compared against it. -/
  holds : List Hold

/-- Initialize only under a matching named permit. -/
def initial? (s : Scope) (p : Permit) : Option (Book s p) :=
  if h : matchesScope s p then some ⟨h, 0, [], [], {}, []⟩ else none

/-- Distinguish local failures from actual provider results. -/
inductive Failure where
  /-- Object already active or in this transition. -/
  | duplicate
  /-- Unlisted path or a value exceeding its allocation unit. -/
  | outside
  /-- Terminal operation or already issued request. -/
  | closed
  /-- Unsupported context, conditions or an unsuccessful termination precheck. -/
  | precheck
  /-- Concurrent unit cap. -/
  | peak
  /-- Active-object cap independent of spare peak units. -/
  | liveLimit
  /-- Configuration-specific transition cap. -/
  | overlapLimit
  /-- Failed operation, preserving provider identity, cause and unchanged returned value. -/
  | provider (returned : Request) (cause : RefusalCode)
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
  /-- Refusal without a charge or a change to any earlier hold. -/
  | refused (reason : Failure)
  deriving DecidableEq

/-- The actual ending operation and the exact grant to which this call pertains.
An unrelated ending in the inventory never selects itself by sharing an allocator. -/
structure EndingTarget where
  /-- Original ticket, including operation and generation. -/
  charge : Ticket
  /-- Reached ending trigger and its action-specific contract policy. -/
  path : Path
  deriving DecidableEq

/-- Observed provider call for an explicit ending or retirement. -/
structure EndingCall where
  /-- Reviewed binding between the ending and this charge. -/
  target : EndingTarget
  /-- Fresh attempt on this hold. -/
  operation : Nat
  /-- Authenticated holder at dispatch. -/
  caller : Nat
  /-- Current revision, including any successful move. -/
  revision : Nat
  /-- Selection and prechecks for this ending, independent of the allocation. -/
  evidence : CallEvidence
  deriving DecidableEq

/-- A reservation with the observed provider outcome, or a specific lifecycle operation. -/
inductive Event where
  /-- None means the provider supplies the unit. -/
  | reserve (request : Request) (denial : Option RefusalCode)
  /-- Release work handed to a service. -/
  | defer (ticket : Ticket) (via : Option EndingCall := none)
  /-- Matching completion of deferred work. -/
  | finish (ticket : Ticket)
  /-- Observed successful immediate return of a nonpending unit. -/
  | release (ticket : Ticket) (via : Option EndingCall := none)
  deriving DecidableEq

variable {s : Scope} {p : Permit}

/-- The ledger, never the caller, assigns the issuing identity and generation. -/
def issue (b : Book s p) (r : Request) : Ticket := ⟨s, p.name, b.next, r⟩

/-- Refuse duplicate lifecycle objects before testing capacity. -/
def duplicate (b : Book s p) (r : Request) : Bool :=
  b.held.any fun t => decide (t.request.object = r.object)

/-- Context, condition and termination-precheck review shared by provider calls. -/
def callPrechecked (policy : Policy) (call : CallEvidence) : Bool :=
  policy.contexts.any (·.contains call.context) &&
    call.conditionsSupported && call.prechecked

/-- Unstated contexts, unsupported acquisition, and unsupported conditions confer no
permission to send the acquisition request. -/
def callable (r : Request) : Bool :=
  r.path.policy.acquisition != .unsupported &&
    callPrechecked r.path.policy r.call

/-- The reached operation must match the configured trigger and domain in full. -/
def authorized (s : Scope) (r : Request) : Bool :=
  s.canAllocate r.path && decide (r.bytes.length ≤ s.config.unitBytes ∧
    r.call.selected = (r.path.allocator, r.path.domain))

/-- Local check order is a model choice. Provider refusal applies only after these checks. -/
def check (b : Book s p) (r : Request) : Option Failure :=
  let xs := issue b r :: b.held
  if duplicate b r then some .duplicate
  else if b.operations.closed r then some .closed
  else if !authorized s r then some .outside
  else if !callable r then some .precheck
  else if s.config.limit < xs.length then some .peak
  else if s.config.active < activeCount xs then some .liveLimit
  else if s.config.reconnects.any (fun n => decide (n < overlap xs)) then some .overlapLimit
  else none

/-- Remove precisely one tenure from the charge or pending list. -/
def without (t : Ticket) (xs : List Ticket) : List Ticket := xs.filter (· != t)

/-- The book's current record for a ticket's hold, if recorded. -/
def Book.record? (b : Book s p) (t : Ticket) : Option Hold :=
  b.holds.find? fun h => decide (h.ticket = t)

/-- Replace the record for one hold. -/
def Book.store (b : Book s p) (h : Hold) : Book s p :=
  { b with holds := h :: b.holds.filter fun x => decide (x.ticket ≠ h.ticket) }

/-- Mark any stored hold record for `t` as released so `record?` agrees with `held`
after raw ledger lifecycle transitions. -/
def Book.markReleased (b : Book s p) (t : Ticket) : Book s p :=
  match b.record? t with
  | some h => b.store { h with released := true }
  | none => b

/-- Failed dispatch adds a terminal record with the original request and denial. -/
def deny (b : Book s p) (r : Request) (cause : RefusalCode) : Book s p :=
  { b with operations := { b.operations with refused := (r, cause) :: b.operations.refused } }

/-- Provider action on a previously granted hold. -/
inductive Action where
  /-- Resize in place or by moving to a fresh revision, initializing bytes beyond `min(old, new)`
  with the request’s initializer (`req~sdk-owned-frame-provider-hands-initialization~3`). -/
  | resize (bytes : Nat) (moves : Bool) (init : Nat → UInt8 := fun _ => 0)
  /-- End the named charge at its listed ending. Omission selects only the grant path. -/
  | release (target : Option EndingTarget := none)

/-- The supplied context is checked independently at each resize and release. -/
structure Attempt where
  /-- Fresh operation within this hold. -/
  operation : Nat
  /-- Authenticated caller. -/
  caller : Nat
  /-- Presented revision. -/
  revision : Nat
  /-- Actual target, context and contract review. -/
  evidence : CallEvidence
  /-- Operation requested. -/
  action : Action

/-- A moved or released handle gives the caller no further access. -/
def current (h : Hold) (caller revision : Nat) : Bool :=
  !h.released && h.owner == caller && h.revision == revision

/-- Recheck the original provider pair, context/condition review, and contract support for the
requested action. An action whose policy operation is `.unsupported` cannot be called; size-zero
resize is permitted only when the provider contract affirmatively supports it
(`req~sdk-owned-frame-provider-contract-size-zero~1`). -/
def mayCall (h : Hold) (a : Attempt) : Bool :=
  let r := h.ticket.request
  current h a.caller a.revision && !h.spent.contains a.operation &&
    decide (a.evidence.selected = (r.path.allocator, r.path.domain)) &&
    match a.action with
    | .release target =>
      let dest := target.getD ⟨h.ticket, r.path⟩
      dest.charge == h.ticket && h.ticket.scope.canAllocate r.path &&
        h.ticket.scope.canEnd dest.path && dest.path.allocator == r.path.allocator &&
        dest.path.domain == r.path.domain && dest.path.contract == r.path.contract &&
        dest.path.policy.release != .unsupported && callPrechecked dest.path.policy a.evidence
    | .resize n _ _ =>
      callPrechecked r.path.policy a.evidence && h.ticket.scope.canAllocate r.path &&
      r.path.policy.acquisition != .unsupported &&
      decide ((0 < n ∨ a.evidence.zeroResizeSupported = true) ∧
        n ≤ h.ticket.scope.config.unitBytes)

/-- Use the same evidence and target for a provider attempt and a ledger event. -/
def EndingCall.attempt (c : EndingCall) : Attempt :=
  ⟨c.operation, c.caller, c.revision, c.evidence, .release (some c.target)⟩

/-- With no call, the raw event observes a return on the grant path only. A distinct trigger
requires a fresh checked call on the current record. The book retains the original ticket
through retirement, so `finish` acknowledges that exact pending charge without redispatch. -/
def Book.permitsEnding (b : Book s p) (t : Ticket) : Option EndingCall → Bool
  | none => s.canEnd t.request.path && t.request.path.policy.release != .unsupported
  | some c => t.scope == s && (b.record? t).any fun h => mayCall h c.attempt

/-- Resolve only the supplied ending or the original path, never another listed operation. -/
def endingPath (t : Ticket) (via : Option EndingCall) : Path :=
  (via.map (·.target.path)).getD t.request.path

/-- Only actual provider outcomes consume identities. Local failures do not contact a provider. -/
def step (b : Book s p) : Event → Book s p × Result
  | .reserve r denial =>
    match check b r, denial with
    | some reason, _ => (b, .refused reason)
    | none, some cause => (deny b r cause, .refused (.provider r cause))
    | none, none =>
      let t := issue b r
      let b' := b.store { owner := r.owner, ticket := t, size := r.bytes.length,
                          contents := r.bytes }
      ({ b' with next := b.next + 1, held := t :: b.held
                 operations := { b.operations with granted := r :: b.operations.granted } },
        .granted t)
  | .defer t via =>
    if t ∈ b.held ∧ t ∉ b.pending then
      if !b.permitsEnding t via || (endingPath t via).policy.retirement == .unsupported then
        (b, .refused .precheck)
      else
        ({ b with pending := t :: b.pending }, .deferred)
    else (b, .refused .invalidTicket)
  | .finish t =>
    if t ∈ b.pending then
      let b' := b.markReleased t
      ({ b' with held := without t b'.held, pending := without t b'.pending }, .released)
    else (b, .refused .invalidTicket)
  | .release t via =>
    if t ∈ b.held ∧ t ∉ b.pending then
      if !b.permitsEnding t via then
        (b, .refused .precheck)
      else
        let b' := b.markReleased t
        ({ b' with held := without t b'.held, pending := without t b'.pending }, .released)
    else (b, .refused .invalidTicket)

/-- A complete run begins with checked initialization, never a supplied ledger. -/
def run? (scope : Scope) (permit : Permit) (events : List Event) : Option (Book scope permit) :=
  (initial? scope permit).map fun b => events.foldl (fun l e => (step l e).1) b

/-- Update one route in an indexed collection of books. -/
def dispatch (scopes : Nat → Scope) (permits : Nat → Permit)
    (books : (i : Nat) → Book (scopes i) (permits i)) (route : Nat) (event : Event)
    (i : Nat) : Book (scopes i) (permits i) :=
  if i = route then (step (books i) event).1 else books i

/-- Compute replacement block contents on a successful resize: keep the leading
`min(old.length, n)` bytes intact and initialize any extension beyond that retained prefix with
the contract initializer indexed from zero within the extension
(`req~sdk-owned-frame-provider-hands-initialization~3`). -/
def resizeContents (old : List UInt8) (n : Nat) (init : Nat → UInt8 := fun _ => 0) : List UInt8 :=
  old.take n ++ (List.range (n - old.length)).map init

/-- Refusal consumes the attempt only and preserves current block contents. A moved replacement
continues the same hold and updates current contents with the retained prefix and initialized
extension. Use `Book.hold?` and `operateIn` to check provenance. -/
def operate (h : Hold) (a : Attempt) (denial : Option RefusalCode) :
    Hold × Option Failure :=
  if !mayCall h a then (h, some .precheck)
  else
    let next := { h with spent := a.operation :: h.spent }
    match denial with
    | some cause =>
      let path := match a.action with
        | .release (some dest) => dest.path
        | _ => h.ticket.request.path
      let r := { h.ticket.request with operation := a.operation, call := a.evidence, path }
      (next, some (.provider r cause))
    | none =>
      match a.action with
      | .resize n moved init =>
        ({ next with
            revision := if moved then h.revision + 1 else h.revision,
            size := n,
            contents := resizeContents h.contents n init }, none)
      | .release _ => ({ next with released := true }, none)

/-- Construct a hold only from a ticket this book currently charges and has not deferred,
and only for the owner bound to that ticket's hold record (or grant request). Once
recorded, the same owner gets the current size, contents, revision and spent attempts, and any
other caller gets nothing. -/
def Book.hold? (b : Book s p) (owner : Nat) (t : Ticket) : Option Hold :=
  if t ∈ b.held ∧ t ∉ b.pending then
    match b.record? t with
    | some h => if h.owner = owner ∧ !h.released then some h else none
    | none =>
      if t.request.owner = owner then
        some { owner, ticket := t, size := t.request.bytes.length, contents := t.request.bytes }
      else none
  else none

/-- Book-checked hold action. The presented hold must be exactly the book's
current hold for its live charge, so a stale revision, forgotten spent attempt or other owner is
refused. Every resolved attempt is recorded. A completed release removes that charge in the same
transition. A refusal changes no charge. -/
def operateIn (b : Book s p) (h : Hold) (a : Attempt) (denial : Option RefusalCode) :
    Book s p × Hold × Option Failure :=
  if b.hold? h.owner h.ticket = some h then
    let next := operate h a denial
    if next.1 = h then (b, h, next.2)
    else
      let b' := b.store next.1
      if next.2.isNone && next.1.released then
        ({ b' with held := without h.ticket b'.held }, next.1, none)
      else (b', next.1, next.2)
  else (b, h, some .invalidTicket)

end UPProtocol.Basics.Heap
