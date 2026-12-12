import UPProtocol.Prelude
import UPProtocol.Basics.Startup
import UPProtocol.Basics.HeapClasses

/-!
# Exclusive frame and value ownership, shared immutable backing
`basics/ownership.adoc` — `req~sdk-owned-frame-one-owner~1`,
`req~sdk-owned-frame-one-owner-receive-lease~1`, `req~sdk-owned-frame-one-owner-decoded-value~1`,
`req~sdk-owned-frame-held-not-reached~1`, `req~sdk-owned-frame-held-not-reused~1`,
`req~sdk-owned-frame-held-not-ended~1`. The companion startup and heap modules
model `basics/resources/startup-memory.adoc` (`req~sdk-memory-sealed~1`) and
`basics/resources/heap-classes-and-permits.adoc` (`req~sdk-heap-route-class-checked~1`).

One machine represents one object identity. An actor is an authenticated owner
identity. A failed step returns none and the caller keeps the original state.
-/

namespace UPProtocol.Basics.Ownership

/-- The owner of an Owned buffer or a decoded value. -/
inductive Owner where
  | endpoint (id : Nat)
  | transport
  deriving DecidableEq, Repr

/-- Absent until acquisition and again after return or destruction. -/
abbrev Exclusive := Option Owner

/-- A grant, access, voluntary handoff or end for a single object. -/
inductive Action where
  | acquire
  | access
  | handoff (recipient : Owner)
  | finish
  deriving DecidableEq, Repr

/-- The outside option reports permission. A successful finish returns an empty cell. -/
def step (cell : Exclusive) (actor : Owner) (op : Action) : Option Exclusive :=
  match op with
  | .acquire => if cell.isNone then some (some actor) else none
  | .access => if cell = some actor then some cell else none
  | .handoff recipient => if cell = some actor then some (some recipient) else none
  | .finish => if cell = some actor then some none else none

/-- A second owner cannot reach, transfer, destroy or reacquire a held object. -/
theorem exclusive (holder other : Owner) (different : holder ≠ other) (op : Action) :
    step (some holder) other op = none := by
  cases op <;> simp [step, different]

/-- Even an owner cannot obtain a second grant over its live object. -/
theorem no_regrant (holder actor : Owner) : step (some holder) actor .acquire = none := by
  rfl

/-- On an Owned send failure the caller keeps its cell. Success hands it to transport. -/
def ownedSend (cell : Exclusive) (sender : Nat) (success : Bool) : Option Exclusive :=
  step cell (.endpoint sender) (if success then .handoff .transport else .access)

/-- The two outcomes differ in exactly who owns the frame afterwards. -/
theorem owned_outcomes (n : Nat) :
    ownedSend (some (.endpoint n)) n false = some (some (.endpoint n)) ∧
    ownedSend (some (.endpoint n)) n true = some (some .transport) := by
  simp [ownedSend, step]

/-- Each delivered read-only lease has a handle identity and one receiving endpoint. -/
structure Lease where
  handle : Nat
  receiver : Nat
  deriving DecidableEq, Repr

/-- One Zero-Copy storage slot. Only the writing phase gives a sender mutable access. -/
inductive Slot where
  | free
  | writing (sender : Nat)
  | published (leases : List Lease)
  deriving DecidableEq, Repr

/-- Deliver and reclaim are middleware actions. Read and release present the receiver's lease. -/
inductive SlotOp where
  | grant (sender : Nat)
  | write (sender : Nat)
  | send (sender : Nat) (success : Bool)
  | deliver (lease : Lease)
  | read (lease : Lease)
  | release (lease : Lease)
  | reclaim
  deriving DecidableEq, Repr

namespace Slot

/-- A successful publication ends the writer's tenure. Failure returns the slot to the binding. -/
def step : Slot → SlotOp → Option Slot
  | .free, .grant sender => some (.writing sender)
  | .writing owner, .write sender => if sender = owner then some (.writing owner) else none
  | .writing owner, .send sender success =>
    if sender = owner then some (if success then .published [] else .free) else none
  | .published ls, .deliver l =>
    if l.handle ∈ ls.map Lease.handle then none else some (.published (l :: ls))
  | .published ls, .read l => if l ∈ ls then some (.published ls) else none
  | .published ls, .release l =>
    if l ∈ ls then some (.published (ls.filter (·.handle != l.handle))) else none
  | .published [], .reclaim => some .free
  | _, _ => none

/-- Distinct live handles can refer to the same backing slot. -/
def Safe : Slot → Prop
  | .published ls => (ls.map Lease.handle).Nodup
  | _ => True

/-- Every accepted transition preserves uniqueness of all active lease identities. -/
theorem step_safe (s t : Slot) (op : SlotOp) (safe : s.Safe) (ok : s.step op = some t) :
    t.Safe := by
  cases s with
  | free => cases op <;> simp [step] at ok; subst t; trivial
  | writing n =>
    cases op <;> simp [step] at ok
    · obtain ⟨_, rfl⟩ := ok; trivial
    · obtain ⟨_, rfl⟩ := ok
      split <;> simp [Safe]
  | published ls =>
    change (ls.map Lease.handle).Nodup at safe
    cases op <;> simp [step] at ok
    · obtain ⟨fresh, rfl⟩ := ok
      simpa [Safe, safe] using fresh
    · obtain ⟨_, rfl⟩ := ok
      exact safe
    · obtain ⟨_, rfl⟩ := ok
      exact safe.sublist (List.filter_sublist.map Lease.handle)
    · cases ls <;> simp at ok
      subst t; trivial

/-- A handle cannot authorize two distinct receivers, even across separate reads. -/
theorem one_receiver (ls : List Lease) (safe : (published ls).Safe)
    (h a b : Nat) (ha : Lease.mk h a ∈ ls) (hb : Lease.mk h b ∈ ls) : a = b := by
  induction ls with
  | nil => contradiction
  | cons l ls ih =>
    change ((l :: ls).map Lease.handle).Nodup at safe
    simp only [List.map_cons, List.nodup_cons] at safe
    rcases List.mem_cons.mp ha with rfl | haTail
    · rcases List.mem_cons.mp hb with e | hb
      · exact (Lease.mk.inj e).2.symm
      · exact False.elim (safe.1 (List.mem_map.mpr ⟨_, hb, rfl⟩))
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (safe.1 (List.mem_map.mpr ⟨⟨h, a⟩, haTail, rfl⟩))
      · exact ih safe.2 haTail hb

/-- One outstanding lease blocks writing, reuse and reclamation for every sender. -/
theorem lease_protects (ls : List Lease) (l : Lease) (active : l ∈ ls) (sender : Nat) :
    (published ls).step (.write sender) = none ∧
    (published ls).step (.grant sender) = none ∧ (published ls).step .reclaim = none := by
  cases ls
  · contradiction
  · exact ⟨rfl, rfl, rfl⟩

/-- Releasing one lease leaves every independent reader attached to this slot. -/
theorem release_preserves (ls : List Lease) (a b : Lease)
    (ha : a ∈ ls) (hb : b ∈ ls) (distinct : b.handle ≠ a.handle) :
    ∃ rest, (published ls).step (.release a) = some (.published rest) ∧ b ∈ rest := by
  refine ⟨ls.filter (·.handle != a.handle), ?_, ?_⟩
  · simp [step, ha]
  · simp [hb, distinct]

/-- The sender cannot keep a slot on a Zero-Copy error. -/
theorem failed_send_reclaims (n : Nat) : (writing n).step (.send n false) = some free := by
  simp [step]

/-- Replay a sequence stopping at the first ownership fault. -/
def run (s : Slot) : List SlotOp → Option Slot
  | [] => some s
  | op :: rest => (s.step op).bind fun next => next.run rest

/-- Arbitrarily long accepted traces from a free slot preserve the single-owner invariant. -/
theorem run_safe (s t : Slot) (ops : List SlotOp) (safe : s.Safe) (ok : s.run ops = some t) :
    t.Safe := by
  induction ops generalizing s with
  | nil => simp [run] at ok; subst t; exact safe
  | cons op rest ih =>
    cases h : s.step op with
    | none => simp [run, h] at ok
    | some next => exact ih next (step_safe s next op safe h) (by simpa [run, h] using ok)

/-- Decode into a separate, unoccupied value cell through a live read-only handle. -/
def decode (s : Slot) (l : Lease) (value : Exclusive) : Option Exclusive :=
  (s.step (.read l)).bind fun _ => Ownership.step value (.endpoint l.receiver) .acquire

end Slot

private def a : Owner := .endpoint 1
private def b : Owner := .endpoint 2
private def l₁ : Lease := ⟨10, 1⟩
private def l₂ : Lease := ⟨11, 2⟩
private def publish : List SlotOp := [.grant 5, .write 5, .send 5 true]
private def shared : List SlotOp := publish ++ [.deliver l₁, .deliver l₂, .read l₁, .read l₂]

#guard step none a .acquire = some (some a)
#guard step (some a) b .access = none
#guard step (some a) b .finish = none
#guard step (some a) a (.handoff b) = some (some b)
#guard step (some b) b .finish = some none
#guard ownedSend (some a) 1 false = some (some a)
#guard ownedSend (some a) 1 true = some (some .transport)
#guard ownedSend (some a) 2 true = none
#guard Slot.free.run [.grant 5, .send 5 false] = some .free
#guard Slot.free.run [.grant 5, .write 6] = none
#guard Slot.free.run shared = some (.published [l₂, l₁])
#guard Slot.free.run (shared ++ [.release l₁, .read l₂, .release l₂, .reclaim]) = some .free
#guard Slot.free.run (shared ++ [.release l₁, .reclaim]) = none
#guard Slot.free.run (shared ++ [.release l₁, .read l₁]) = none
#guard Slot.free.run (shared ++ [.write 5]) = none
#guard Slot.free.run (shared ++ [.deliver ⟨10, 2⟩]) = none
#guard Slot.free.run (shared ++ [.release ⟨10, 2⟩]) = none
#guard (Slot.published [l₂]).decode l₂ none = some (some b)
#guard (Slot.published [l₂]).decode l₁ none = none
#guard (Slot.published [l₂]).decode l₂ (some a) = none

end UPProtocol.Basics.Ownership
