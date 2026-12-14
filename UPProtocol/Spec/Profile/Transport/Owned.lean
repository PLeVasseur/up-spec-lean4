import UPProtocol.Spec.Profile.Transport.Routes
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
* `safety/requirements/up-rust/up-l1/bindings/lola/capacity-and-overflow.adoc`
-/

namespace UPProtocol.Profile.Transport.Owned

open UPProtocol.Transport
open UPProtocol.Transport.Owned

/-- Setup-fixed budgets for an Owned route. Budgets are fixed at setup and
never overridden per call. -/
structure OwnedBudget where
  /-- Maximum concurrent live sender allocations. -/
  senderLimit : Nat
  /-- Maximum concurrent live receiver + pending + forgotten owners. -/
  receiverLimit : Nat
  /-- Maximum pending return entries. -/
  returnLimit : Nat
  /-- Maximum work units per receive invocation. -/
  workLimit : Nat
  /-- Whether private sender allocations draw from an arena separate from backing slots. -/
  separateSenderArena : Bool := false
  /-- Reserved backing bytes for sender allocations when sharing the physical region. -/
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
  /-- Work limit exhausted. -/
  | workLimitExhausted
  /-- Underlying neutral arena rejected the operation. -/
  | transportError (code : UCode)
  deriving DecidableEq, Repr

/-- Validate that setup budgets are positive, return capacity covers every admitted
receiver owner (`receiverLimit ≤ returnLimit`), and shared backing fits (
). -/
def budgetValid (h : Handle) (b : OwnedBudget) : Bool :=
  0 < b.senderLimit && 0 < b.receiverLimit && 0 < b.returnLimit && 0 < b.workLimit &&
    b.receiverLimit ≤ b.returnLimit &&
    (b.separateSenderArena ||
      (b.senderLimit * h.route.stride ≤ b.senderBackingBytes &&
       b.senderBackingBytes ≤ h.capability.backingBytes))

/-- Owned arena paired with setup-fixed budgets and explicit deferred-return and forgotten
owner sets. -/
structure BudgetedArena where
  /-- Admitted route handle. -/
  handle : Handle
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

/-- Count of currently live sender blocks in the arena. -/
def liveSenders (s : BudgetedArena) : Nat :=
  (s.arena.live.filter fun e => match e.2 with | .sender _ => true | _ => false).length

/-- Count of currently live receiver blocks in the arena. -/
def liveReceivers (s : BudgetedArena) : Nat :=
  (s.arena.live.filter fun e => match e.2 with | .receiver _ _ => true | _ => false).length

/-- Total charged receiver owners: live + pending returns + forgotten owners. -/
def chargedReceivers (s : BudgetedArena) : Nat :=
  liveReceivers s + s.pendingReturns.length + s.forgottenOwners.length

/-- Invariant tying all live, pending and forgotten owners to the setup-fixed budgets. -/
def withinBudget (s : BudgetedArena) : Prop :=
  liveSenders s ≤ s.budget.senderLimit ∧
    chargedReceivers s ≤ s.budget.receiverLimit ∧
    s.pendingReturns.length ≤ s.budget.returnLimit

/-- Initialize a budgeted arena only after verifying setup budgets against backing. -/
def initBudgeted (h : Handle) (b : OwnedBudget) : Except BudgetError BudgetedArena :=
  if ok : budgetValid h b = true then
    .ok ⟨h, b, ok, {}, [], [], []⟩
  else .error .invalidBudget

/-- Reserve sender budget BEFORE acquiring a private sender allocation. -/
def allocateBudgeted (s : BudgetedArena) (m : Message) :
    Except BudgetError (Nat × BudgetedArena) :=
  if liveSenders s ≥ s.budget.senderLimit then .error .senderBudgetExhausted
  else match Owned.allocate s.handle s.arena m with
    | none => .error (.transportError .invalidArgument)
    | some (id, a') => .ok (id, { s with arena := a' })

/-- Send through the underlying neutral arena, preserving fixed budgets. -/
def sendBudgeted (s : BudgetedArena) (id : Nat) (ev : Signal) : UCode × BudgetedArena :=
  let (code, a') := Owned.send s.handle s.arena id ev
  (code, { s with arena := a' })

/-- Reserve receiver owner budget BEFORE acquiring a received block. -/
def receiveBudgeted (s : BudgetedArena) (i : Nat) (push : Bool) (ev := Signal.normal) :
    Except BudgetError (Option Nat × BudgetedArena) :=
  if chargedReceivers s ≥ s.budget.receiverLimit then .error .receiverBudgetExhausted
  else match Owned.receive s.handle s.arena i push ev with
    | .error code => .error (.transportError code)
    | .ok (optId, a') => .ok (optId, { s with arena := a' })

/-- Revoke a live receiver block immediately and queue its deferred return without running
physical cleanup yet. Because `receiverLimit ≤ returnLimit`,
every admitted live receiver owner has a reserved return position. -/
def releaseBudgeted (s : BudgetedArena) (id : Nat) : Except BudgetError BudgetedArena :=
  if s.pendingReturns.length ≥ s.budget.returnLimit then .error .returnBudgetExhausted
  else match Owned.revoke s.handle s.arena id with
    | none => .error (.transportError .failedPrecondition)
    | some (t, a') =>
      .ok { s with arena := a', pendingReturns := (id, t) :: s.pendingReturns }

/-- Forget a live receiver owner: removes read access while keeping the owner permanently
charged against `receiverLimit`. -/
def forgetOwner (s : BudgetedArena) (id : Nat) : Except BudgetError BudgetedArena :=
  match s.arena.live.lookup id with
  | some (.receiver _ _) =>
    .ok { s with
      arena := Owned.erase s.arena id
      forgottenOwners := id :: s.forgottenOwners }
  | _ => .error (.transportError .failedPrecondition)

/-- Complete physical cleanup for one pending deferred return, restoring its receiver credit
and recording one completion observation. -/
def completeReturn (s : BudgetedArena) (id : Nat) : Except BudgetError BudgetedArena :=
  match s.pendingReturns.lookup id with
  | none => .error (.transportError .notFound)
  | some t =>
    match Owned.completeDeferred s.handle s.arena t with
    | none => .error (.transportError .failedPrecondition)
    | some a' =>
      .ok { s with
        arena := a'
        pendingReturns := s.pendingReturns.filter (·.1 != id)
        completedReturns := id :: s.completedReturns }

end UPProtocol.Profile.Transport.Owned
