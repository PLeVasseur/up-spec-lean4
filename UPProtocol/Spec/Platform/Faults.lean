import UPProtocol.Spec.Platform.Ordering

/-! # Publication, cancellation and crash cuts -/
namespace UPProtocol.Platform

/-- Attempt identity persists through loss of the caller. -/
structure Attempt where
  /-- Sender. -/
  origin : Nat
  /-- Reservation. -/
  slot : Nat
  /-- Incarnation. -/
  generation : Nat
  /-- Sequence consumed by this invocation. -/
  ordinal : Nat
  deriving DecidableEq

/-- Knowledge of external effects, independent of the returned status. -/
inductive Exposure where
  /-- Proven private. -/
  | notExposed
  /-- Lost acknowledgement. -/
  | uncertain
  /-- Accepted, possibly without recipients. -/
  | committed
  deriving DecidableEq

/-- Terminal judgment, including the point of failure. -/
inductive Judgment where
  /-- Still private and revocable. -/
  | handoffFailed
  /-- Token consumed, no publication. -/
  | commitFailed
  /-- No safe automatic retry. -/
  | lostAck
  /-- Acceptance by the port. -/
  | delivered (recipients : List Nat)
  /-- Receiver counter accepted before decoding. -/
  | decodeRejected
  deriving DecidableEq

/-- Independent accounting retained in the owner after terminal publication. -/
structure Receipt where
  /-- Operation charged. -/
  attempt : Attempt
  /-- Terminal diagnostic. -/
  status : Judgment
  /-- May a peer observe an effect? -/
  exposure : Exposure
  /-- Confirmed deliveries. -/
  recipients : List Nat
  /-- Live reservation transferred back. -/
  returnedReservation : Bool
  /-- Committed receive high-water mark. -/
  replay : Nat
  /-- Exclusive sender high-water mark. -/
  spent : Nat
  /-- Notifications owed. -/
  wakeDebt : Nat
  /-- Outside returns owed. -/
  physicalDebt : Nat
  deriving DecidableEq

/-- The wake is recorded at publication. No external code executes in this transition. -/
def judge (k : Attempt) (prior physical : Nat) (j : Judgment) : Receipt :=
  let spent := k.ordinal + 1
  match j with
  | .handoffFailed => ⟨k, j, .notExposed, [], true, prior, spent, 1, physical⟩
  | .commitFailed => ⟨k, j, .notExposed, [], false, prior, spent, 1, physical⟩
  | .lostAck => ⟨k, j, .uncertain, [], false, prior, spent, 1, physical⟩
  | .delivered rs => ⟨k, j, .committed, rs, false, prior, spent, 1, physical⟩
  | .decodeRejected => ⟨k, j, .committed, [], false, prior + 1, spent, 1, physical⟩

/-- The independent owner holds the only live ticket across suspension. -/
inductive Owner where
  /-- No invocation has started. -/
  | idle (replay : Nat)
  /-- Revocable by the owner. -/
  | pending (k : Attempt) (prior physical : Nat)
  /-- Outcome recorded even after cancellation. -/
  | settled (receipt : Receipt)
  deriving DecidableEq

/-- Timeout, shutdown and abandonment use the same serialized sweep. -/
inductive Cut where
  /-- Register the independent charge. -/
  | reserve (k : Attempt) (physical : Nat)
  /-- Revoke before judgment. -/
  | sweep
  /-- Commit status, accounting and notification debt. -/
  | decide (j : Judgment)
  /-- Caller disappears without cleanup. -/
  | forget
  /-- Notification has completed. -/
  | wakeReturned
  /-- Physical completion observed. -/
  | returned
  deriving DecidableEq

/-- One invocation. A terminal judgment cannot be repeated or undone. -/
def ownerStep : Owner → Cut → Owner
  | .idle r, .reserve k n => .pending k r n
  | .pending k r n, .sweep => .settled (judge k r n .handoffFailed)
  | .pending k r n, .decide j => .settled (judge k r n j)
  | .settled v, .wakeReturned => .settled { v with wakeDebt := v.wakeDebt - 1 }
  | .settled v, .returned => .settled { v with physicalDebt := v.physicalDebt - 1 }
  | s, _ => s

/-- One ordered prefix of owner observations. -/
def ownerRun (s : Owner) (xs : List Cut) : Owner := xs.foldl ownerStep s

/-- An interrupted process cannot prove completion by running a destructor. -/
structure Durable where
  /-- Last fenced incarnation. -/
  generation : Nat
  /-- Durably recorded sender high-water mark. -/
  spent : Nat
  /-- Durably recorded receiver state. -/
  replay : Nat
  deriving DecidableEq

/-- Recovery requires the exact last durable projection and confirmed physical return. -/
def recover? (f : RevokeFence) (v : Receipt) (saved : Option Durable)
    (next : Nat) : Option Durable := do
  let d ← saved
  guard (decide (f.quiescent ∧ f.generation = v.attempt.generation ∧
    d.generation = f.generation ∧ d.generation < next ∧ v.physicalDebt = 0 ∧
    v.wakeDebt = 0 ∧ d.spent = v.spent ∧ d.replay = v.replay))
  return { d with generation := next }

/-- A restart consumes only the receipt at the actual cut of this installation. -/
def restart? (serial : Nat) (owner : Owner) (f : RevokeFence)
    (saved : Option Durable) (next : Nat) : Option Durable :=
  match owner with
  | .settled v => if f.generation = serial then recover? f v saved next else none
  | _ => none

end UPProtocol.Platform
