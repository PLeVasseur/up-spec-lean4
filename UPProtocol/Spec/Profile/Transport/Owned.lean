import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Profile.Transport.ZeroCopy
import UPProtocol.Spec.Transport.Owned

/-!
# Profile resource budgets for Owned transport routes

Owns setup-fixed sender, receiver, pending-return and work budgets above
neutral `UPProtocol.Spec.Transport.Owned`.

## Main definitions

`OwnedBudget`, `BudgetError`, `BudgetedArena`, `initBudgeted`, `allocateBudgeted`,
`receiveBudgeted`, `releaseBudgeted`, `forgetOwner`, `completeReturn`, `withinBudget`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.Owned` for proofs of `init_within_budget`,
`budget_return_covers_receivers`, `budget_invariant_allocate`, `budget_invariant_receive`,
`allocate_refused_at_sender_limit`, `receive_refused_at_receiver_limit`,
`release_revokes_without_cleanup`, `forgotten_stays_charged`,
`complete_return_records_observation`.

## up-spec References

* `safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc`
* `safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc`
* `safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc`
  * `req~ssr-release-completion-counted~1`
  * `req~ssr-release-completion-counted-binding~1`
* `up-l1/utransport-owned/overview-and-send.adoc`
  * `req~utransport-owned-prepare-property-failed-precondition~2`
* `up-l1/utransport-owned/receive-and-teardown.adoc`
  * `req~utransport-owned-pull-least-recent~1`
-/

namespace UPProtocol.Profile.Transport.Owned

open UPProtocol.Transport
open UPProtocol.Transport.Owned
open UPProtocol.Profile.Transport.Routes

/-- Setup-fixed budgets for an Owned route. Budgets are fixed at setup and
never overridden per call. -/
structure OwnedBudget where
  /-- Maximum live sender allocations, zero on receive-only profiles. -/
  senderLimit : Nat
  /-- Maximum receiver charges including pending and forgotten, zero on send-only profiles. -/
  receiverLimit : Nat
  /-- Maximum pending return entries. -/
  returnLimit : Nat
  /-- Maximum work units per receive invocation. -/
  workLimit : Nat
  /-- Whether private sender allocations draw from an arena separate from backing slots. -/
  separateSenderArena : Bool := false
  /-- Reserved backing bytes for sender allocations in either arena. -/
  senderBackingBytes : Nat
  deriving DecidableEq, Repr

/-- Typed refusal when setup or runtime budgets are exceeded. -/
inductive BudgetError where
  /-- Setup budget invalid or exceeds physical backing. -/
  | invalidBudget
  /-- Sender count or sender backing bytes exhausted. -/
  | senderBudgetExhausted
  /-- Receiver owner budget exhausted (live + pending + forgotten). -/
  | receiverBudgetExhausted
  /-- Pending return queue capacity exhausted. -/
  | returnBudgetExhausted
  /-- Underlying neutral arena rejected the operation. -/
  | transportError (code : UCode)
  deriving DecidableEq, Repr

/-- Reserve each full sender stride, even for absent or short logical values.
A separate sender arena supplies its own bytes. Shared storage must cover both partitions.
Even the first full fan-out must have space for every receiver to take its copy. -/
def backingFits (h : Handle) (b : OwnedBudget) : Bool :=
  h.route.receivers.length ≤ h.route.slots &&
    b.senderLimit * h.route.stride ≤ b.senderBackingBytes &&
    h.route.stride * h.route.slots + (if b.separateSenderArena then 0 else b.senderBackingBytes)
      ≤ h.capability.backingBytes

/-- Each nonzero budget requires its admitted direction. One-way routes set the unused
limit to zero. Every admitted owner has room to submit a return. -/
def budgetValid (h : ProfileHandle) (b : OwnedBudget) : Bool :=
  h.core.route.storage == .owned &&
    (decide (0 < b.senderLimit) == h.direction.hasSender) &&
    (decide (0 < b.receiverLimit) == h.direction.hasReceiver) &&
    0 < b.workLimit && b.receiverLimit ≤ b.returnLimit && backingFits h.core b

/-- Owned arena paired with setup-fixed budgets and explicit deferred-return and forgotten
owner sets. -/
structure BudgetedArena where
  /-- Admitted route handle. -/
  handle : ProfileHandle
  /-- Fixed budgets established at setup. -/
  budget : OwnedBudget
  /-- Setup evidence for budgets, including `receiverLimit ≤ returnLimit`. -/
  checked : budgetValid handle budget = true
  /-- Underlying neutral owned arena. -/
  arena : Arena := {}
  /-- Pending deferred returns pairing owner ID with its revoked ticket until
  `completeReturn` runs physical cleanup. -/
  pendingReturns : List (Nat × Ticket) := []
  /-- Forgotten owner IDs (permanently charged). -/
  forgottenOwners : List Nat := []
  /-- Completion observations emitted per completed return ID. -/
  completedReturns : List Nat := []
  /-- Completion identities include the route and the neutral ticket generation. -/
  observations : List (ZeroCopy.ReleaseObservations (Nat × Ticket)) := []
  /-- Logical counters are independent of arena reclamation and the history. -/
  releases : ZeroCopy.ReleaseCounts := {}

/-- Count of currently live sender blocks in the arena. -/
def liveSenders (s : BudgetedArena) : Nat :=
  (s.arena.live.filter fun e => match e.2 with | .sender _ => true | _ => false).length

/-- Count of currently live receiver blocks in the arena. -/
def liveReceivers (s : BudgetedArena) : Nat :=
  (s.arena.live.filter fun e => match e.2 with | .receiver _ _ => true | _ => false).length

/-- Total charged receiver owners: live + pending returns + forgotten owners. -/
def chargedReceivers (s : BudgetedArena) : Nat :=
  liveReceivers s + s.pendingReturns.length + s.forgottenOwners.length

/-- Physical middleware block identities. One block can serve several pending deliveries. -/
def middlewareIds (s : BudgetedArena) : List Nat :=
  (s.arena.live.filter fun e => match e.2 with | .middleware _ => true | _ => false).map Prod.fst

/-- Physical occupancy including deferred returns and forgotten owners. -/
def transportSlots (s : BudgetedArena) : Nat :=
  (middlewareIds s).length + chargedReceivers s

/-- Reserve one stride per outstanding delivery. Each pull converts one reservation to
an owner charge. The final ticket releases the shared middleware block in that step. -/
def reservedSlots (s : BudgetedArena) : Nat :=
  s.arena.port.queued.length + chargedReceivers s

/-- Live capacity of the two partitions. The setup proof binds these counts to bytes. -/
abbrev withinBudget (s : BudgetedArena) : Prop :=
  liveSenders s ≤ s.budget.senderLimit ∧
    chargedReceivers s ≤ s.budget.receiverLimit ∧
    s.pendingReturns.length ≤ s.budget.returnLimit ∧
    transportSlots s ≤ s.handle.core.route.slots ∧
    reservedSlots s ≤ s.handle.core.route.slots ∧
    (middlewareIds s).Nodup ∧ ∀ x ∈ middlewareIds s, x < s.arena.next

/-- Queued ticket count that one publication on `r` would leave in `p`. -/
def plannedQueued (r : Route) (p : Port) : Nat :=
  let targets := plan r p
  let dropped := droppedOnEnqueue r p targets
  (p.queued.filter (!dropped.contains ·)).length + targets.length

/-- Reserve both partitions before the first transfer. The arena is bound to the admitted
route at setup, so a receive-only profile (which never allocates a sender) still reads,
releases and forgets on the same route binding that admitted its receive charge. -/
def initBudgeted (h : ProfileHandle) (b : OwnedBudget) : Except BudgetError BudgetedArena :=
  if ok : budgetValid h b = true then
    .ok { handle := h, budget := b, checked := ok, arena := { bound := some h.core.route } }
  else if !backingFits h.core b then .error (.transportError .failedPrecondition)
  else .error .invalidBudget

/-- Check the actual direction, then that the route is still known, then the budget and the
canonical writing wire, before reserving a sender. A route that was torn down or is bound
elsewhere is `NOT_FOUND`, exactly as `sendBudgeted` reports it and ahead of every budget or
message refusal (`req~utransport-owned-unknown-route-send-not-found~1`). -/
def allocateBudgeted (s : BudgetedArena) (m : Message) :
    Except BudgetError (Nat × BudgetedArena) :=
  if !s.handle.direction.hasSender then .error (.transportError .failedPrecondition)
  else if !Owned.routeKnown s.handle.core s.arena then .error (.transportError .notFound)
  else if liveSenders s ≥ s.budget.senderLimit then .error .senderBudgetExhausted
  else if !s.handle.acceptsSend m then .error (.transportError .invalidArgument)
  else match Owned.allocate s.handle.core s.arena m with
    | none => .error (.transportError .invalidArgument)
    | some (id, a') => .ok (id, { s with arena := a' })

/-- Revalidate the live sender at the linearization point and check transport-slot room before
invoking the neutral transfer, so capacity failure cannot expose a copy. Keep any committed
error state. -/
def sendBudgeted (s : BudgetedArena) (id : Nat) (ev : Signal) : UCode × BudgetedArena :=
  if !s.handle.direction.hasSender then (.failedPrecondition, s)
  else if !Owned.routeKnown s.handle.core s.arena || s.arena.bound != some s.handle.core.route then
    (.notFound, s)
  else match s.arena.live.lookup id with
    | some (.sender block) =>
      if !s.handle.acceptsSend block.message || id ≥ s.arena.next ||
          !s.handle.core.route.accepts block.message ||
          (consume s.handle.core block .send).isNone then (.invalidArgument, s)
      else if ev != .linkDown && ev != .overrun &&
          !(plan s.handle.core.route s.arena.port).isEmpty &&
          plannedQueued s.handle.core.route s.arena.port + chargedReceivers s >
            s.handle.core.route.slots then (.resourceExhausted, s)
      else
        let result := Owned.send s.handle.core s.arena id ev
        (result.1, { s with arena := result.2 })
    | _ => (.failedPrecondition, s)

/-- Reserve an Owned sender for opaque forwarding. Forwarding preserves the original serialized
encoding identifier, so it is gated by `acceptsForward` rather than the typed-origination
`acceptsSend` predicate. The neutral allocator still performs the same single binding write. -/
def allocateForwardBudgeted (s : BudgetedArena) (m : Message) :
    Except BudgetError (Nat × BudgetedArena) :=
  if !s.handle.direction.hasSender then .error (.transportError .failedPrecondition)
  else if !Owned.routeKnown s.handle.core s.arena then .error (.transportError .notFound)
  else if liveSenders s ≥ s.budget.senderLimit then .error .senderBudgetExhausted
  else if !s.handle.acceptsForward m then .error (.transportError .invalidArgument)
  else match Owned.allocate s.handle.core s.arena m with
    | none => .error (.transportError .invalidArgument)
    | some (id, a') => .ok (id, { s with arena := a' })

/-- Direct-span forwarding send. It admits foreign serialized IDs under `acceptsForward`,
checks transport-slot room before performing the Owned binding transfer once, and leaves the
sender available when the binding reports an error so the caller may retry or abandon it. -/
def sendForwardSpanBudgeted (s : BudgetedArena) (id : Nat) (ev : Signal) :
    UCode × BudgetedArena :=
  if !s.handle.direction.hasSender then (.failedPrecondition, s)
  else if !Owned.routeKnown s.handle.core s.arena || s.arena.bound != some s.handle.core.route then
    (.notFound, s)
  else match s.arena.live.lookup id with
    | some (.sender block) =>
      if !s.handle.acceptsForward block.message || id ≥ s.arena.next ||
          !s.handle.core.route.accepts block.message ||
          (consume s.handle.core block .send).isNone then (.invalidArgument, s)
      else if ev != .linkDown && ev != .overrun &&
          !(plan s.handle.core.route s.arena.port).isEmpty &&
          plannedQueued s.handle.core.route s.arena.port + chargedReceivers s >
            s.handle.core.route.slots then (.resourceExhausted, s)
      else
        let result := Owned.send s.handle.core s.arena id ev
        (result.1, { s with arena := result.2 })
    | _ => (.failedPrecondition, s)

/-- Resolve storage, route and method before touching the queue. An arena that is not bound
to this exact route is unknown: a receive charge is admitted only where `readHeld`,
`releaseBudgeted` and `forgetOwner` can later find the same binding, so no charged receiver
can be trapped unreadable and unreleasable. -/
def receiveStatus (s : BudgetedArena) (push : Bool) : UCode :=
  if !Owned.routeKnown s.handle.core s.arena || s.arena.bound != some s.handle.core.route then
    .notFound
  else if push && s.handle.core.route.delivery == .pull then .failedPrecondition
  else s.handle.receiveStatus .owned (if push then s.handle.core.route.delivery else .pull)

/-- Exactly one neutral head attempt after the entry checks. The work projection counts
candidate inspections conservatively, including an empty attempt. -/
def receiveStep (s : BudgetedArena) (i : Nat) (push : Bool) (ev : Signal) :
    Nat × Except BudgetError (Option Nat × BudgetedArena) :=
  let code := receiveStatus s push
  if code ≠ .ok then (0, .error (.transportError code))
  else if chargedReceivers s ≥ s.budget.receiverLimit then (0, .error .receiverBudgetExhausted)
  else (1, match Owned.receive s.handle.core s.arena i push ev with
    | .error err => .error (.transportError err)
    | .ok (id, a') => .ok (id, { s with arena := a' }))

/-- Reserve credit before acquiring a received block. -/
def receiveBudgeted (s : BudgetedArena) (i : Nat) (push : Bool) (ev := Signal.normal) :
    Except BudgetError (Option Nat × BudgetedArena) :=
  (receiveStep s i push ev).2

/-- Revoke a live receiver block immediately and queue its deferred return without running
physical cleanup yet. Because `receiverLimit ≤ returnLimit`,
every admitted live receiver owner has a reserved return position. -/
def releaseBudgeted (s : BudgetedArena) (id : Nat) : Except BudgetError BudgetedArena :=
  if s.pendingReturns.length ≥ s.budget.returnLimit then .error .returnBudgetExhausted
  else match Owned.revoke s.handle.core s.arena id with
    | none => .error (.transportError .failedPrecondition)
    | some (t, a') =>
      .ok { s with arena := a', pendingReturns := (id, t) :: s.pendingReturns }

/-- Abandon a live sender block that was never sent or whose send was refused, restoring its
sender credit (`req~sdk-handoff-send-failure-frame-kept~1`). This is the budgeted form of the
neutral `Owned.releaseSender`: single use, no copy, and no effect on the route port, so it also
works after teardown. An arena bound to another route is `NOT_FOUND`; an identity that is not a
live sender block is `FAILED_PRECONDITION`. -/
def releaseSenderBudgeted (s : BudgetedArena) (id : Nat) : Except BudgetError BudgetedArena :=
  if s.arena.bound != some s.handle.core.route then .error (.transportError .notFound)
  else match Owned.releaseSender s.handle.core s.arena id with
    | none => .error (.transportError .failedPrecondition)
    | some a' => .ok { s with arena := a' }

/-- Forget a live receiver owner: removes read access while keeping the owner permanently
charged against `receiverLimit`. A frame that a running borrowed callback still holds cannot be
forgotten, exactly as it cannot be dropped (`Transport.drop`): the binding ends that borrow when
the callback returns, so forgetting it would leave a permanent charge for a frame that no longer
exists (`req~sdk-owned-frame-receive-borrowed-not-kept~1`,
`req~utransport-owned-push-borrowed-valid~1`). -/
def forgetOwner (s : BudgetedArena) (id : Nat) : Except BudgetError BudgetedArena :=
  if s.arena.bound != some s.handle.core.route then .error (.transportError .notFound)
  else match s.arena.live.lookup id with
    | some (.receiver _ t) =>
      if s.handle.core.route.delivery == .borrowed &&
          s.arena.port.running.any (·.ticket == t) then
        .error (.transportError .failedPrecondition)
      else
        .ok { s with
          arena := Owned.erase s.arena id
          forgottenOwners := id :: s.forgottenOwners }
    | _ => .error (.transportError .failedPrecondition)

/-- Complete physical cleanup for one pending deferred return, restoring its receiver credit
and recording one completion observation. -/
def completeReturn (s : BudgetedArena) (id : Nat) : Except BudgetError BudgetedArena :=
  if !(s.pendingReturns.drop s.budget.returnLimit).isEmpty ||
      !(s.arena.port.pending.drop s.budget.returnLimit).isEmpty || id ≥ s.arena.next then
    .error (.transportError .failedPrecondition)
  else match s.pendingReturns.lookup id with
    | none => .error (.transportError .notFound)
    | some t =>
      if t.key.route != s.handle.core.route.number then .error (.transportError .notFound)
      else match Owned.completeDeferred s.handle.core s.arena t with
        | none => .error (.transportError .failedPrecondition)
        | some a' =>
          let obs := ZeroCopy.observeRelease (id, t) true
          .ok { s with
            arena := a'
            pendingReturns := s.pendingReturns.filter (·.1 != id)
            completedReturns := id :: s.completedReturns
            observations := obs :: s.observations
            releases := s.releases.record obs }

/-- Budgeted delivery under the checked capability table. -/
def takeBudgeted (s : BudgetedArena) (i : Nat) (push : Bool) (ev := Signal.normal) :
    Nat × Except BudgetError (Option Nat × BudgetedArena) :=
  let code := receiveStatus s push
  if code ≠ .ok then (0, .error (.transportError code))
  else if chargedReceivers s ≥ s.budget.receiverLimit then (0, .error .receiverBudgetExhausted)
  else (1, match Owned.receiveChecked s.handle.core s.arena i push ev with
    | .error err => .error (.transportError err)
    | .ok (id, a') => .ok (id, { s with arena := a' }))

/-- Teardown does not release a foreign charge. Binding survives route closure. -/
def returnBound (s : BudgetedArena) (id : Nat) (complete : Bool) :
    Except BudgetError BudgetedArena :=
  if s.arena.bound ≠ some s.handle.core.route then .error (.transportError .notFound)
  else if complete then completeReturn s id else releaseBudgeted s id

end UPProtocol.Profile.Transport.Owned
