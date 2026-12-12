import UPProtocol.Prelude

/-!
# Named Class 2 permits and finite resource accounting
`basics/resources/heap-classes-and-permits.adoc` — `req~sdk-heap-class2-permit~1`,
`req~sdk-heap-class2-permit-envelope-finite~1`, `req~sdk-heap-class2-permit-envelope-peak-evidenced~1`,
`req~sdk-heap-class2-permit-envelope-live-evidenced~1`, `req~sdk-heap-class2-permit-policy~1`.
`basics/resources/resource-guarantees.adoc` — `req~sdk-guarantee-recoverable-exhaustion~1`.
`basics/resources/memory-provider-refusals.adoc` — `req~sdk-owned-frame-provider-failure-cause~1`.
`basics/resources/heap-allocators-and-cleanup.adoc` — `req~sdk-heap-pending-cleanup-charged~1`.

This ledger uses the chapter's equal-size connection record example. A permit is
a declaration. Each charge consumes one unit of its envelope, including overlap.
-/

namespace UPProtocol.Basics.Heap

/-- The five disclosures are checked externally against the reached allocator contracts.
Each bit attests presence, including an explicit unknown. No bit implies a guarantee. -/
structure Policy where
  exhaustion : Bool
  acquisitionWait : Bool
  releaseAndRetirementWait : Bool
  cleanupTermination : Bool
  callContexts : Bool
  deriving DecidableEq, Repr

/-- Missing a disclosure invalidates an allocating declaration. -/
def Policy.complete (p : Policy) : Bool :=
  p.exhaustion && p.acquisitionWait && p.releaseAndRetirementWait &&
    p.cleanupTermination && p.callContexts

/-- Finite input parameters for fixed-size records, with overlap beyond steady state. -/
structure Envelope where
  unitBytes : Nat
  live : Nat
  overlap : Nat
  deriving DecidableEq, Repr

/-- Maximum simultaneous units, including transient storage. -/
def Envelope.peak (e : Envelope) := e.live + e.overlap

/-- Derived steady-state byte bound. -/
def Envelope.liveBytes (e : Envelope) := e.live * e.unitBytes

/-- Derived byte bound with reconnect overlap. -/
def Envelope.peakBytes (e : Envelope) := e.peak * e.unitBytes

/-- A permit explicitly names its middleware, triggers and allocation domain.
The evidence flag records independent justification of the configuration bounds. -/
structure Permit where
  name : String
  build : String
  version : String
  configuration : String
  operations : List String
  domain : String
  envelope : Option Envelope
  boundsJustified : Bool
  policy : Policy
  deriving DecidableEq, Repr

/-- A measured count alone cannot establish the envelope. No missing field is defaulted. -/
def Permit.complete (p : Permit) : Bool :=
  [p.name, p.build, p.version, p.configuration, p.domain].all (fun text => !text.isEmpty) &&
  !p.operations.isEmpty && p.operations.all (fun text => !text.isEmpty) &&
  p.envelope.any (fun e => 0 < e.unitBytes) && p.boundsJustified && p.policy.complete

/-- Identity of a held unit. The flag distinguishes steady-state from transient overlap. -/
structure Ticket where
  id : Nat
  live : Bool
  deriving DecidableEq, Repr

/-- One ledger per admitted permit. A deferred cleanup stays held until completion. -/
structure Book where
  free : Nat
  held : List Ticket
  deriving DecidableEq, Repr

/-- Report separate causes for local bounds, a provider refusal, and protocol misuse. -/
inductive Outcome where
  | granted
  | returned
  | pending
  | duplicate
  | invalidReturn
  | exhausted
  | providerRefusal (cause : { c : UCode // c ≠ .ok })
  | outsidePermit
  deriving DecidableEq, Repr

/-- A step records reservation, deferral, actual return, or an already refused request. -/
inductive Operation where
  | reserve (ticket : Ticket)
  | deferRelease (ticket : Ticket)
  | finish (ticket : Ticket)
  | refused (cause : { c : UCode // c ≠ .ok })
  deriving DecidableEq, Repr

/-- Count the steady-state subset of outstanding charges. -/
def Book.liveCount (b : Book) := (b.held.filter Ticket.live).length

/-- Unused and held units partition the peak. Live and identity checks are independent. -/
def Book.Valid (b : Book) (e : Envelope) : Prop :=
  b.free + b.held.length = e.peak ∧ b.liveCount ≤ e.live ∧ (b.held.map Ticket.id).Nodup

instance (b : Book) (e : Envelope) : Decidable (b.Valid e) := by
  unfold Book.Valid
  infer_instance

/-- All capacity starts free. This is accounting, independent of host availability. -/
def initial (e : Envelope) : Book := ⟨e.peak, []⟩

/-- Each fresh reservation consumes one peak unit and, when live, one live unit. -/
def reserve (e : Envelope) (b : Book) (t : Ticket) : Book × Outcome :=
  if t.id ∈ b.held.map Ticket.id then (b, .duplicate)
  else if b.free = 0 ∨ (t.live = true ∧ e.live ≤ b.liveCount) then (b, .exhausted)
  else (⟨b.free - 1, t :: b.held⟩, .granted)

/-- An actual release returns exactly one held unit. A provider failure grants no unit. -/
def step (e : Envelope) (b : Book) : Operation → Book × Outcome
  | .reserve t => reserve e b t
  | .deferRelease t => (b, if t ∈ b.held then .pending else .invalidReturn)
  | .finish t =>
    if t ∈ b.held then (⟨b.free + 1, b.held.erase t⟩, .returned) else (b, .invalidReturn)
  | .refused cause => (b, .providerRefusal cause)

/-- Check the named domain and enumerated trigger before accessing a permit's ledger. -/
def underPermit (p : Permit) (domain trigger : String) (b : Book) (op : Operation) :
    Book × Outcome :=
  match p.envelope with
  | some e =>
    if p.complete && p.domain == domain && p.operations.contains trigger then step e b op
    else (b, .outsidePermit)
  | none => (b, .outsidePermit)

/-- A fresh charge at either applicable limit is refused without touching prior holdings. -/
theorem exhaustion (e : Envelope) (b : Book) (t : Ticket) (fresh : t.id ∉ b.held.map Ticket.id)
    (full : b.free = 0 ∨ (t.live = true ∧ e.live ≤ b.liveCount)) :
    step e b (.reserve t) = (b, .exhausted) := by
  simp only [step, reserve, ite_eq_right fresh, ite_eq_left full]

-- SPEC-GAP [L01-GAP-03]: The resource chapters require a named exhaustion refusal
-- where recoverability applies, without fixing its UCode. This projection chooses
-- RESOURCE_EXHAUSTED and keeps provider refusals distinguishable in Outcome.
/-- Status projection for an interface that reports recoverable allocation errors via UCode. -/
def Outcome.code : Outcome → UCode
  | .granted | .returned | .pending => .ok
  | .exhausted => .resourceExhausted
  | .providerRefusal cause => cause.val
  | .duplicate | .invalidReturn | .outsidePermit => .failedPrecondition

/-- Recoverable exhaustion is distinct from an invalid release or duplicate ticket. -/
theorem full_code (e : Envelope) (b : Book) (t : Ticket) (fresh : t.id ∉ b.held.map Ticket.id)
    (full : b.free = 0) : (step e b (.reserve t)).2.code = .resourceExhausted := by
  rw [exhaustion e b t fresh (.inl full)]
  rfl

/-- A provider's refusal leaves every charge in place and preserves the cause. -/
theorem provider_refused (e : Envelope) (b : Book) (cause : { c : UCode // c ≠ .ok }) :
    step e b (.refused cause) = (b, .providerRefusal cause) := by
  rfl

/-- Starting deferred cleanup cannot make its storage available again. -/
theorem deferred_charged (e : Envelope) (b : Book) (t : Ticket) (held : t ∈ b.held) :
    step e b (.deferRelease t) = (b, .pending) := by
  simp [step, held]

/-- A reservation cannot overdraw either bound or duplicate an active identity. -/
theorem reserve_valid (e : Envelope) (b : Book) (t : Ticket) (valid : b.Valid e) :
    (reserve e b t).1.Valid e := by
  unfold reserve
  split
  · exact valid
  split
  · exact valid
  rename_i fresh room
  obtain ⟨total, live, unique⟩ := valid
  refine ⟨?_, ?_, List.nodup_cons.mpr ⟨fresh, unique⟩⟩
  · simp only [List.length_cons]
    omega
  · cases flag : t.live <;> simp [Book.liveCount, flag] at room live ⊢ <;> omega

/-- Release and refusal conserve the same budget as acquisition. -/
theorem step_valid (e : Envelope) (b : Book) (op : Operation) (valid : b.Valid e) :
    (step e b op).1.Valid e := by
  cases op with
  | reserve t => exact reserve_valid e b t valid
  | refused | deferRelease => exact valid
  | finish t =>
    simp only [step]
    split
    · rename_i held
      obtain ⟨total, live, unique⟩ := valid
      have sub : (b.held.erase t).Sublist b.held := List.erase_sublist
      refine ⟨?_, Nat.le_trans (sub.filter Ticket.live).length_le live,
        unique.sublist (sub.map Ticket.id)⟩
      have pos := List.length_pos_of_mem held
      simp only [List.length_erase_of_mem held]
      omega
    · exact valid

/-- A checked domain/trigger step preserves the same invariants as its ledger. -/
theorem permit_valid (p : Permit) (e : Envelope) (domain trigger : String)
    (b : Book) (op : Operation) (envelope : p.envelope = some e) (valid : b.Valid e) :
    (underPermit p domain trigger b op).1.Valid e := by
  simp only [underPermit, envelope]
  split
  · exact step_valid e b op valid
  · exact valid

/-- Replay any finite sequence of ledger operations, continuing after refused attempts. -/
def run (e : Envelope) (b : Book) (ops : List Operation) : Book :=
  ops.foldl (fun book op => (step e book op).1) b

/-- Every finite ledger trace from an empty book conserves both bounds, including failures. -/
theorem conserved (e : Envelope) (ops : List Operation) : (run e (initial e) ops).Valid e := by
  have replay (b : Book) (valid : b.Valid e) : (run e b ops).Valid e := by
    induction ops generalizing b with
    | nil => exact valid
    | cons op rest ih => exact ih _ (step_valid e b op valid)
  exact replay _ (by simp [Book.Valid, Book.liveCount, initial])

/-- Accounting in allocation units implies simultaneous peak and live byte bounds. -/
theorem byte_bounds (e : Envelope) (b : Book) (valid : b.Valid e) :
    b.held.length * e.unitBytes ≤ e.peakBytes ∧ b.liveCount * e.unitBytes ≤ e.liveBytes := by
  obtain ⟨total, live, _⟩ := valid
  exact ⟨Nat.mul_le_mul_right _ (show b.held.length ≤ e.peak by omega),
    Nat.mul_le_mul_right _ live⟩

private def small : Envelope := ⟨128, 1, 1⟩
private def active : Ticket := ⟨1, true⟩
private def overlap : Ticket := ⟨2, false⟩
private def steady := run small (initial small) [.reserve active]
private def full := run small steady [.reserve overlap, .deferRelease active]
private def permit : Permit :=
  ⟨"connections", "mw", "1.2.3", "small", ["connect"], "local", some small,
    true, ⟨true, true, true, true, true⟩⟩

#guard (Envelope.mk 128 8 2).liveBytes = 1024
#guard (Envelope.mk 128 8 2).peakBytes = 1280
#guard underPermit permit "local" "connect" (initial small) (.reserve active) = (steady, .granted)
#guard underPermit permit "other" "connect" steady (.reserve overlap) = (steady, .outsidePermit)
#guard underPermit permit "local" "other" steady (.reserve overlap) = (steady, .outsidePermit)
#guard step small steady (.reserve ⟨2, true⟩) = (steady, .exhausted)
#guard step small steady (.reserve active) = (steady, .duplicate)
#guard full.Valid small && full.free == 0
#guard ¬(Book.mk 0 [active, active]).Valid small
#guard step small full (.reserve ⟨3, false⟩) = (full, .exhausted)
#guard step small full (.refused ⟨.resourceExhausted, by decide⟩) = (full, .providerRefusal ⟨.resourceExhausted, by decide⟩)
#guard step small full (.finish overlap) = (steady, .returned)
#guard step small steady (.finish overlap) = (steady, .invalidReturn)
#guard run small full [.finish active, .finish overlap] = initial small

end UPProtocol.Basics.Heap
