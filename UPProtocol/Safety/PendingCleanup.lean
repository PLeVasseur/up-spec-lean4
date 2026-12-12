import UPProtocol.Prelude

/-!
# Deferred return of a pre-reserved owner, with one shared credit ledger

* safety/requirements/up-rust/up-l1/runtime/deferred-release-admission.adoc —
  req~ssr-nonwaiting-drop-handoff~1, req~ssr-pending-value-owned~1,
  req~ssr-stall-charged-element~1, req~ssr-stall-charged-binding~1
* safety/requirements/up-rust/up-l1/runtime/ownership-passing-and-no-replay.adoc —
  req~ssr-ownership-passed-once~1, req~ssr-charge-restored-on-completion~1,
  req~ssr-charge-restored-on-completion-binding~1, req~ssr-cleanup-not-replayed~1
* safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc —
  req~ssr-return-reserved~1, req~ssr-return-reserved-binding~1,
  req~ssr-service-work-bounded~1, req~ssr-service-work-bounded-binding~1
* safety/requirements/up-rust/up-l1/runtime/pending-cleanup-isolation.adoc —
  req~ssr-cleanup-isolated~1, req~ssr-cleanup-isolated-hold-bounded-op-binding~1,
  req~ssr-cleanup-isolated-occupy-bounded-op-binding~1
* safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc —
  req~ssr-cleanup-isolation-transitive~1, req~ssr-exhaustion-genuine~1,
  req~ssr-recovery-claim-refused~1

One permit here is a reusable sample credit. A named Class 2 allocation permit
is a policy declaration, never consumed by this ledger. Work counts protocol
transitions per owner, independently of elapsed time at a named dependency.
-/

namespace UPProtocol.Safety.PendingCleanup

/-- The element may hand off a decoded value, the binding a retained sample. -/
inductive Owner where
  | element | binding
  deriving DecidableEq

/-- A sealed slot retains the actual serialized payload until physical completion. -/
abbrev Payload := List UInt8

/-- Each slot doubles as its own pre-reserved release record. -/
inductive Occupancy where
  | free
  | held (value : Payload)
  | submitted (byWhom : Owner) (value : Payload)
  | releasing (byWhom : Owner) (value : Payload)
  deriving DecidableEq

/-- Issue numbers are logical tenures. The counter of completions is shared across layers. -/
structure Slot where
  occupancy : Occupancy
  issued : Nat
  completed : Nat
  deriving DecidableEq

/-- An unused slot with one available permit. -/
def empty : Slot := ⟨.free, 0, 0⟩

/-- The only available permit is the one belonging to a free slot. -/
def available (s : Slot) : Nat :=
  if s.occupancy = .free then 1 else 0

/-- Each issued credit is either returned exactly once or still outstanding. -/
def Balanced (s : Slot) : Prop :=
  s.completed + 1 = s.issued + available s

/-- Acquire only unused capacity. A full slot reports exhaustion without mutation. -/
def acquire (s : Slot) (value : Payload) : Option Slot :=
  if s.occupancy = .free then some ⟨.held value, s.issued + 1, s.completed⟩ else none

/-- The initial credit ledger is balanced. -/
theorem empty_balanced : Balanced empty := by rfl

/-- Acquiring a permit consumes one credit and preserves conservation. -/
theorem acquire_balanced (s s' : Slot) (value : Payload) (before : Balanced s)
    (ok : acquire s value = some s') : Balanced s' ∧ available s' = 0 := by
  simp [acquire] at ok
  obtain ⟨free, rfl⟩ := ok
  simp [Balanced, available, free] at before ⊢
  exact before

-- SPEC-GAP [L05-GAP-07]: A release may stall indefinitely. Only confirmed completion returns credit.
/-- Only physical completion authorizes the last transition. Stalls produce no event. -/
inductive Action where
  | submit | dispatch | physicalCompletion
  deriving DecidableEq

/-- A service token binds a release to both its owner and its logical slot tenure. -/
structure Token where
  owner : Owner
  tenure : Nat
  action : Action
  deriving DecidableEq

/-- The service never takes ownership twice or credits a different owner's return. -/
def release (s : Slot) (t : Token) : Option Slot :=
  if t.tenure ≠ s.issued then none else
    match s.occupancy, t.action with
    | .held v, .submit => some { s with occupancy := .submitted t.owner v }
    | .submitted o v, .dispatch =>
        if t.owner = o then some { s with occupancy := .releasing o v } else none
    | .releasing o _, .physicalCompletion =>
        if t.owner = o then some ⟨.free, s.issued, s.completed + 1⟩ else none
    | _, _ => none

/-- Remaining protocol actions for this tenure. Dependency waiting consumes no work here. -/
def remaining (s : Slot) : Nat :=
  match s.occupancy with
  | .held _ => 3
  | .submitted .. => 2
  | .releasing .. => 1
  | .free => 0

/-- Each accepted service action preserves credit and consumes exactly one stage. -/
theorem release_accounting (s s' : Slot) (t : Token) (before : Balanced s)
    (ok : release s t = some s') :
    Balanced s' ∧ remaining s' + 1 = remaining s ∧ s'.issued = s.issued := by
  rcases s with ⟨state, issued, completed⟩
  rcases t with ⟨owner, tenure, action⟩
  cases state <;> cases action <;>
    simp [release, Balanced, available, remaining] at before ok ⊢ <;>
    grind [available, remaining]

/-- The only event that increases completion count is actual release of this tenure. -/
theorem credit_requires_completion (s s' : Slot) (t : Token)
    (ok : release s t = some s') (restored : available s' = 1) :
    t.action = .physicalCompletion ∧ t.tenure = s.issued ∧
    (∃ v, s.occupancy = .releasing t.owner v) ∧ s'.completed = s.completed + 1 := by
  rcases s with ⟨state, issued, completed⟩
  rcases t with ⟨owner, tenure, action⟩
  cases state <;> cases action <;>
    simp [release, available] at ok restored ⊢ <;> grind

/-- Even indefinitely pending cleanup cannot give away its permit or overwrite its value. -/
theorem pending_charged (o : Owner) (v : Payload) (issued completed : Nat) (next : Payload) :
    acquire ⟨.submitted o v, issued, completed⟩ next = none ∧
    acquire ⟨.releasing o v, issued, completed⟩ next = none := by
  exact ⟨rfl, rfl⟩

/-- Refuse stale submissions or completions even after the slot is reused. -/
theorem stale_token (s : Slot) (t : Token) (old : t.tenure < s.issued) :
    release s t = none := by
  simp [release, Nat.ne_of_lt old]

/-- Run only the service actions for one issued owner. An illegal step rejects the trace. -/
def cleanup (s : Slot) : List Token → Option Slot
  | [] => some s
  | t :: rest => (release s t).bind fun next => cleanup next rest

/-- A complete deferred path, independent of any future caller operation. -/
def returnPath (o : Owner) (n : Nat) : List Token :=
  [⟨o, n, .submit⟩, ⟨o, n, .dispatch⟩, ⟨o, n, .physicalCompletion⟩]

/-- Actual completion returns the only permit. Replaying the same release is rejected. -/
theorem complete_once (o : Owner) (v : Payload) (n c : Nat) :
    cleanup ⟨.held v, n, c⟩ (returnPath o n) = some ⟨.free, n, c + 1⟩ ∧
    cleanup ⟨.free, n, c + 1⟩ (returnPath o n) = none := by
  simp [cleanup, returnPath, release]

/-- A full acquire/return cycle neither leaks permits nor credits a second observer. -/
theorem round_trip (o : Owner) (value : Payload) (n : Nat) :
    ((acquire ⟨.free, n, n⟩ value).bind fun s => cleanup s (returnPath o (n+1))) =
    some ⟨.free, n+1, n+1⟩ := by
  exact (complete_once o value (n+1) n).1

/-- Work conservation for arbitrary prefixes, including a release that stalls forever. -/
theorem cleanup_accounting (s s' : Slot) (ts : List Token) (before : Balanced s)
    (ok : cleanup s ts = some s') :
    Balanced s' ∧ remaining s' + ts.length = remaining s := by
  induction ts generalizing s with
  | nil => simp [cleanup] at ok; subst s'; exact ⟨before, rfl⟩
  | cons t ts ih =>
    obtain ⟨next, taken, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨balance, work, _⟩ := release_accounting s next t before taken
    obtain ⟨after, rest⟩ := ih next balance tail
    exact ⟨after, by simp only [List.length_cons]; omega⟩

/-- No volume of peer traffic can increase the three-action bound for an owner. -/
theorem bounded_cleanup (s s' : Slot) (ts : List Token) (before : Balanced s)
    (ok : cleanup s ts = some s') : ts.length ≤ 3 := by
  have total := (cleanup_accounting s s' ts before ok).2
  have small : remaining s ≤ 3 := by unfold remaining; cases s.occupancy <;> simp
  omega

/-- Caller paths, accounting and observations are protected even when cleanup stalls. -/
inductive Operation where
  | bounded | receive | send | drop | handoff | arrival | deadline | expiry
  | peerFailure | health | capacity | unrelatedReturn
  deriving DecidableEq

/-- IDs denote concrete resources, including transitive locks and dispatch capacity. -/
structure Footprint where
  owner : Owner
  dependency : Nat
  held : List Nat
  occupied : List Nat
  deriving DecidableEq

/-- The protected set contains each resource in the operation's dependency closure. -/
structure Need where
  operation : Operation
  resource : Nat
  deriving DecidableEq

/-- Setup screens retention and execution separately, for either cleanup owner. -/
def isolated (resources : List Need) (pending : Footprint) : Bool :=
  resources.all fun need =>
    decide (need.resource ∉ pending.held ∧ need.resource ∉ pending.occupied)

/-- In this deferred-only profile, both owners need autonomous service and isolation.
The input lists are the service's full transitive resource closures. -/
def servicesReady (resources : List Need) (paths : List Footprint) : Bool :=
  paths.any (fun p => decide (p.owner = .element)) &&
  paths.any (fun p => decide (p.owner = .binding)) &&
  paths.all (isolated resources)

/-- A missing service cannot be replaced by an otherwise isolated path. -/
theorem both_services (rs : List Need) (paths : List Footprint) (ok : servicesReady rs paths = true) :
    (∃ p ∈ paths, p.owner = .element) ∧ (∃ p ∈ paths, p.owner = .binding) := by
  simp [servicesReady] at ok
  exact ok.1

/-- No accepted dependency closure blocks a protected operation by holding or occupation. -/
theorem protected_paths (rs : List Need) (p : Footprint) (op : Operation) (id : Nat)
    (ok : isolated rs p = true) (uses : (⟨op, id⟩ : Need) ∈ rs) :
    id ∉ p.held ∧ id ∉ p.occupied := by
  simp [isolated] at ok
  exact ok _ uses

/-- Another owner's release may wait only on the same named dependency. -/
def sharesWait (p : Footprint) (otherDependency : Nat) : Bool :=
  p.dependency == otherDependency

/-- A request can target either partition. Authority comes from outside the request. -/
inductive Request (n : Nat) where
  | take (target : SafetyLevel) (index : Fin n) (payload : Payload)
  | give (target : SafetyLevel) (index : Fin n) (token : Token)
  deriving DecidableEq

/-- Sealed, disjoint tables. Only the contents of a selected slot may change. -/
abbrev Memory (n : Nat) := SafetyLevel → Fin n → Slot

/-- Authorize a single-slot operation. Rejected actions leave the entire table intact. -/
def update {n : Nat} (m : Memory n) (actor target : SafetyLevel) (i : Fin n)
    (change : Slot → Option Slot) : Memory n :=
  fun level index =>
    if actor = target ∧ level = target ∧ index = i then
      (change (m target i)).getD (m target i)
    else m level index

/-- Dispatch a single reserve or release without scanning another route's backlog. -/
def applyRequest {n : Nat} (actor : SafetyLevel) (m : Memory n) : Request n → Memory n
  | .take target i v => update m actor target i (fun s => acquire s v)
  | .give target i t => update m actor target i (fun s => release s t)

/-- No operation from one partition can write a slot belonging to the other. -/
theorem other_partition {n : Nat} (m : Memory n) (a b : SafetyLevel) (q : Request n)
    (distinct : a ≠ b) : applyRequest a m q b = m b := by
  funext i
  cases q <;> simp only [applyRequest, update] <;> split <;> grind

/-- The targeted slot is the only slot the caller can change, even within one partition. -/
theorem other_slot {n : Nat} (m : Memory n) (a b : SafetyLevel) (i k : Fin n)
    (change : Slot → Option Slot) (different : k ≠ i) :
    update m a a i change b k = m b k := by
  simp [update, different]

/-- Every physical slot has an independent, balanced sample ledger. -/
def Conserves {n : Nat} (m : Memory n) : Prop := ∀ l i, Balanced (m l i)

/-- Even a rejected request preserves all ledger balances, in either partition. -/
theorem request_conserves {n : Nat} (m : Memory n) (a : SafetyLevel) (q : Request n)
    (ok : Conserves m) : Conserves (applyRequest a m q) := by
  intro l i
  cases q with
  | take target k v =>
    simp only [applyRequest, update]
    split
    · cases h : acquire (m target k) v with
      | none => exact ok target k
      | some s => exact (acquire_balanced _ _ _ (ok target k) h).1
    · exact ok l i
  | give target k t =>
    simp only [applyRequest, update]
    split
    · cases h : release (m target k) t with
      | none => exact ok target k
      | some s => exact (release_accounting _ _ _ (ok target k) h).1
    · exact ok l i

/-- A QM prefix can contain arbitrarily many stalled, forged or replayed requests. -/
def peerTrace {n : Nat} (m : Memory n) (qs : List (Request n)) : Memory n :=
  qs.foldl (applyRequest .qm) m

/-- Every QM prefix preserves the entire ASIL table, including payloads and permits. -/
theorem qm_isolation {n : Nat} (m : Memory n) (qs : List (Request n)) :
    peerTrace m qs .asilB = m .asilB := by
  induction qs generalizing m with
  | nil => rfl
  | cons q rest ih =>
    exact (ih (applyRequest .qm m q)).trans (other_partition m .qm .asilB q (by decide))

/-- An ASIL allocation with genuine capacity still succeeds after every QM prefix. -/
theorem asil_progress {n : Nat} (m : Memory n) (qs : List (Request n)) (i : Fin n) (v : Payload)
    (free : (m .asilB i).occupancy = .free) :
    applyRequest .asilB (peerTrace m qs) (.take .asilB i v) .asilB i =
      ⟨.held v, (m .asilB i).issued + 1, (m .asilB i).completed⟩ := by
  simp [applyRequest, update, qm_isolation, acquire, free]

/-- A one-slot deployment before QM exhaustion. -/
def exampleMemory : Memory 1 := fun _ _ => empty

/-- One stalled QM return and two attempted writes across the partition boundary. -/
def backlog : List (Request 1) :=
  [.take .qm 0 [10], .give .qm 0 ⟨.binding, 1, .submit⟩,
   .give .qm 0 ⟨.binding, 1, .dispatch⟩, .take .qm 0 [11], .take .asilB 0 [33],
   .give .asilB 0 ⟨.element, 1, .physicalCompletion⟩]

#guard cleanup ⟨.held [9], 1, 0⟩ (returnPath .element 1) = some ⟨.free, 1, 1⟩
#guard cleanup ⟨.held [9], 1, 0⟩ (returnPath .binding 1) = some ⟨.free, 1, 1⟩
#guard cleanup ⟨.held [9], 1, 0⟩ (returnPath .binding 2) = none
#guard release ⟨.releasing .element [9], 1, 0⟩ ⟨.binding, 1, .physicalCompletion⟩ = none
#guard release ⟨.submitted .binding [9], 1, 0⟩ ⟨.binding, 1, .physicalCompletion⟩ = none
#guard release ⟨.free, 1, 1⟩ ⟨.binding, 1, .physicalCompletion⟩ = none
#guard servicesReady [⟨.deadline, 5⟩] [⟨.element, 4, [], []⟩, ⟨.binding, 9, [1], [2]⟩]
#guard !servicesReady [⟨.deadline, 5⟩] [⟨.element, 4, [], []⟩]
#guard isolated [⟨.deadline, 5⟩] ⟨.binding, 4, [1], [2]⟩
#guard !isolated [⟨.health, 5⟩] ⟨.element, 4, [5], []⟩
#guard !isolated [⟨.receive, 5⟩] ⟨.binding, 4, [], [5]⟩
#guard sharesWait ⟨.binding, 4, [], []⟩ 4
#guard !sharesWait ⟨.element, 4, [], []⟩ 3
#guard peerTrace exampleMemory backlog .qm 0 = ⟨.releasing .binding [10], 1, 0⟩
#guard peerTrace exampleMemory backlog .asilB 0 = empty
#guard (applyRequest .asilB (peerTrace exampleMemory backlog) (.take .asilB 0 [12]) .asilB 0).occupancy
  = .held [12]

end UPProtocol.Safety.PendingCleanup
