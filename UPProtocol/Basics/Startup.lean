import UPProtocol.Prelude

/-!
# Startup memory at the sealing boundary
`basics/resources/startup-memory.adoc` — `req~sdk-memory-sealed~1`,
`req~sdk-memory-sealed-permanent~1`, `req~sdk-memory-sealed-no-unseal-operation~1`.
`basics/resources/startup-sealing.adoc` — `req~sdk-memory-sealed-frozen~1`,
`req~sdk-memory-sealed-no-record-setup~1`, `req~sdk-memory-sealing-unlinked-retained~1`.
`basics/resources/modes-and-lifetimes.adoc` — `req~sdk-mode-no-setup-at-runtime~1`.

Events denote ordered decisions for one startup memory. Sealing start and completion
are one atomic cut in this model. Outstanding requests can still return. A setup
registration here is distinct from a runtime operation using preallocated slots.
-/

namespace UPProtocol.Basics.Startup

/-- Linked storage and setup counts. Quantities of memory are in bytes. -/
structure Figures where
  capacity : Nat
  placed : Nat
  setups : Nat
  deriving DecidableEq, Repr

/-- The only two phases visible on either side of a completed seal. -/
inductive Phase where
  | configuring
  | sealed
  deriving DecidableEq, Repr

/-- Outstanding requests were admitted before the cut. Late, unlinked bytes stay separate. -/
structure State where
  phase : Phase
  linked : Figures
  outstanding : Nat
  retained : Nat
  deriving DecidableEq, Repr

/-- A last-setup entry or either outcome of a multi-transport transition seals this memory. -/
inductive Trigger where
  | lastSetup
  | enterAllSucceeded
  | enterAllFailed
  deriving DecidableEq, Repr

/-- Commands and external events at the memory boundary. No operation reopens the memory. -/
inductive Event where
  | place (bytes : Nat)
  | registerSetup
  | request
  | returned (bytes : Nat)
  | seal (why : Trigger)
  deriving DecidableEq, Repr

/-- Named outcomes distinguish a late return from a new, prohibited request. -/
inductive Result where
  | accepted
  | alreadySealed
  | noSpace
  | unexpectedReturn
  | unlinkedRefusal
  deriving DecidableEq, Repr

/-- State with a previously admitted region and no placements or outstanding requests. -/
def start (capacity : Nat) : State := ⟨.configuring, ⟨capacity, 0, 0⟩, 0, 0⟩

/-- A returned region is linked only on the configuring side of the cut. -/
def returned (s : State) (bytes : Nat) : State × Result :=
  if s.outstanding = 0 then (s, .unexpectedReturn)
  else
    let done := { s with outstanding := s.outstanding - 1 }
    match s.phase with
    | .sealed => ({ done with retained := s.retained + bytes }, .unlinkedRefusal)
    | .configuring =>
      let linked := { s.linked with capacity := s.linked.capacity + bytes }
      ({ done with linked }, .accepted)

/-- A placement uses already checked, aligned storage. Refusing a new operation changes nothing. -/
def step (s : State) (event : Event) : State × Result :=
  match event with
  | .returned bytes => returned s bytes
  | .seal _ => ({ s with phase := .sealed }, .accepted)
  | .request =>
    if s.phase = .sealed then (s, .alreadySealed)
    else ({ s with outstanding := s.outstanding + 1 }, .accepted)
  | .registerSetup =>
    if s.phase = .sealed then (s, .alreadySealed)
    else ({ s with linked.setups := s.linked.setups + 1 }, .accepted)
  | .place bytes =>
    if s.phase = .sealed then (s, .alreadySealed)
    else if s.linked.placed + bytes ≤ s.linked.capacity then
      ({ s with linked.placed := s.linked.placed + bytes }, .accepted)
    else (s, .noSpace)

/-- Replay decisions including refusals, preserving any late returns. -/
def run (s : State) (events : List Event) : State :=
  events.foldl (fun prior e => (step prior e).1) s

/-- Each sealing trigger takes effect before returning, even with outstanding requests. -/
theorem seal_complete (s : State) (why : Trigger) :
    step s (.seal why) = ({ s with phase := .sealed }, .accepted) := by
  rfl

/-- No startup placement, region request or new setup can succeed after the cut. -/
theorem sealed_refusal (s : State) (closed : s.phase = .sealed) (bytes : Nat) :
    step s (.place bytes) = (s, .alreadySealed) ∧
    step s .request = (s, .alreadySealed) ∧ step s .registerSetup = (s, .alreadySealed) := by
  simp [step, closed]

/-- An old request completing late is charged separately, refused and never linked. -/
theorem late_return (s : State) (closed : s.phase = .sealed) (pending : 0 < s.outstanding)
    (bytes : Nat) :
    step s (.returned bytes) =
      ({ s with outstanding := s.outstanding - 1, retained := s.retained + bytes },
       .unlinkedRefusal) := by
  simp [step, returned, closed, Nat.ne_of_gt pending]

/-- The cut freezes the linked figures. It never increases admissions or loses retained bytes. -/
theorem frozen_step (s : State) (closed : s.phase = .sealed) (e : Event) :
    (step s e).1.phase = .sealed ∧ (step s e).1.linked = s.linked ∧
    (step s e).1.outstanding ≤ s.outstanding ∧ s.retained ≤ (step s e).1.retained := by
  cases e <;> simp [step, returned, closed]
  split <;> simp [closed]

/-- After a completed seal, no finite trace can unseal, allocate or register a setup. -/
theorem permanent (s : State) (closed : s.phase = .sealed) (events : List Event) :
    (run s events).phase = .sealed ∧ (run s events).linked = s.linked ∧
    (run s events).outstanding ≤ s.outstanding ∧ s.retained ≤ (run s events).retained := by
  induction events generalizing s with
  | nil => exact ⟨closed, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | cons e rest ih =>
    obtain ⟨phase, fixed, fewer, kept⟩ := frozen_step s closed e
    obtain ⟨last, linked, outstanding, retained⟩ := ih _ phase
    exact ⟨last, linked.trans fixed, Nat.le_trans outstanding fewer, Nat.le_trans kept retained⟩

/-- No sequence of successful or refused actions can overrun admitted capacity. -/
theorem within_capacity (s : State) (events : List Event)
    (bound : s.linked.placed ≤ s.linked.capacity) :
    (run s events).linked.placed ≤ (run s events).linked.capacity := by
  induction events generalizing s with
  | nil => exact bound
  | cons e rest ih =>
    apply ih (step s e).1
    cases e <;> simp only [step, returned] <;> grind

private def setup := run (start 32) [.registerSetup, .place 24, .request]
private def locked := run setup [.seal .enterAllFailed]

#guard setup = State.mk .configuring ⟨32, 24, 1⟩ 1 0
#guard step setup (.place 8) = ({ setup with linked.placed := 32 }, .accepted)
#guard step setup (.place 9) = (setup, .noSpace)
#guard (step setup (.returned 8)).1.linked.capacity = 40
#guard locked.phase = .sealed
#guard run setup [.seal .lastSetup] = locked
#guard run setup [.seal .enterAllSucceeded] = locked
#guard step locked (.place 1) = (locked, .alreadySealed)
#guard step locked .registerSetup = (locked, .alreadySealed)
#guard step locked .request = (locked, .alreadySealed)
#guard step locked (.returned 64) = ({ locked with retained := 64, outstanding := 0 }, .unlinkedRefusal)
#guard run locked [.returned 64, .returned 64, .registerSetup, .place 4] =
  { locked with retained := 64, outstanding := 0 }
#guard step (start 0) (.returned 100) = (start 0, .unexpectedReturn)

end UPProtocol.Basics.Startup
