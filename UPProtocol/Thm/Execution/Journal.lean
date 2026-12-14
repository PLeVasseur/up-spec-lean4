import UPProtocol.Spec.Execution.Streamer

/-!
# Immutable decisions and route bounds across arbitrary schedules

## Main theorems
 `trace_invariant` preserves committed data and counts, gate latching and capacity.
`rpc_partition` and `attempt_partition` work on every occurrence of the executed trace.

## up-spec References
* up-l2/dispatchers/README.adoc:70-97,133-216,317-370,386-441
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:95-108,271-283,390-448,469-617
* up-l2/streamer/workers-and-route-gates.adoc:431-455,628
* up-l2/streamer/egress-metadata-and-invariants.adoc:24-59,139-199,525-550,724-759
-/

namespace UPProtocol.Execution.Streamer

/-- Safety obligations between arbitrary cuts of one route history. -/
structure Extends (r : Route) (s t : State) : Prop where
  /-- Accounting is immutable. -/
  stable : ∀ i x, s.journal i = some x → t.journal i = some x
  /-- First cause latches. -/
  gate : s.gate.isSome → t.gate = s.gate
  /-- Bounded retention. -/
  capacity : s.parked.length ≤ r.slots → t.parked.length ≤ r.slots
  /-- An admitted ordinal remains in the journal domain. -/
  count : s.next ≤ t.next

/-- Preservation composes across arbitrary intervening events. -/
theorem extends_trans {r : Route} {s t u : State} (h : Extends r s t) (k : Extends r t u) :
    Extends r s u := by
  have latched (g : s.gate.isSome) : t.gate.isSome := (h.gate g).symm ▸ g
  exact ⟨fun i x e => k.stable i x (h.stable i x e),
    fun g => (k.gate (latched g)).trans (h.gate g),
    fun b => k.capacity (h.capacity b), Nat.le_trans h.count k.count⟩

/-- Preserving journal and gate suffices when the capacity and ordinal bounds hold. -/
private theorem unchanged {r : Route} {s t : State} (j : t.journal = s.journal)
    (g : t.gate = s.gate) (b : s.parked.length ≤ r.slots → t.parked.length ≤ r.slots)
    (n : s.next ≤ t.next) : Extends r s t := by
  exact ⟨fun _ _ h => j.symm ▸ h, fun _ => g, b, n⟩

/-- An idle step preserves the invariant. -/
private theorem same (r : Route) (s : State) : Extends r s s :=
  unchanged rfl rfl id (Nat.le_refl _)

/-- Settlement preserves prior decisions and erases at most one parked ticket. -/
private theorem settle_safe (r : Route) (s : State) (i : Nat) (x : Final)
    : Extends r s (settle s i x) := by
  unfold settle
  split
  · exact same r s
  · rename_i free
    constructor
    · intro n y eq
      by_cases h : n = i
      · subst n
        simp [eq] at free
      · simp [h, eq]
    · exact fun _ => rfl
    · exact Nat.le_trans List.length_erase_le
    · exact Nat.le_refl _

/-- The reverse reservation change and subsequent loss settlement preserve the invariant. -/
private theorem account_safe (r : Route) (s : State) (i : Nat) (input : Option Frame)
    (why : Cause) (who : CounterOwner) (rev : Reverse) :
    Extends r s (account r s i input why who rev) := by
  unfold account
  split
  · exact same r s
  · apply extends_trans _ (settle_safe r _ _ _)
    exact unchanged rfl rfl id (Nat.le_refl _)

/-- A worker drop either lacks a ticket or safely accounts for it. -/
private theorem drop_safe (r : Route) (s : State) (i : Nat) (why : Cause) (rev : Reverse) :
    Extends r s (drop r s i why rev) := by
  unfold drop
  split
  · exact same r s
  · exact account_safe ..

/-- An eviction replaces one ticket and a free-slot admission grows within capacity. -/
private theorem park_safe (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (rev : Reverse) : Extends r s (park r s i t w rev) := by
  unfold park
  split
  · refine unchanged rfl rfl ?_ (Nat.le_refl _)
    simp
    omega
  · split
    · rename_i x xs _ h
      have d := drop_safe r (hold s i { t with stage := .parked }) x
        (victimCause (hold s i { t with stage := .parked }) x w) rev
      exact ⟨d.stable, d.gate, by simp [h], d.count⟩
    · exact account_safe ..

/-- A fresh admission takes one ordinal before checking refusal or retention. -/
private theorem admittedCore (r : Route) (s : State) (x : Ingress) (cap : Capacity)
    (w : Option Nat) (who : CounterOwner) (v : Reverse) :
    Extends r s (receiveCore r s x cap w who v) := by
  unfold receiveCore
  split
  · exact same r s
  · split
    · apply extends_trans _ (account_safe ..)
      exact unchanged rfl rfl id (Nat.le_succ _)
    · split
      · apply extends_trans _ (account_safe ..)
        exact unchanged rfl rfl id (Nat.le_succ _)
      · split
        · apply extends_trans _ (park_safe ..)
          exact unchanged rfl rfl id (Nat.le_succ _)
        · exact unchanged rfl rfl id (Nat.le_succ _)

/-- A foreign frame leaves the route unchanged; any other input is a core admission. -/
private theorem admitted (r : Route) (s : State) (x : Ingress) (cap : Capacity)
    (w : Option Nat) (who : CounterOwner) (v : Reverse) :
    Extends r s (receiveFrame r s x cap w who v) := by
  unfold receiveFrame
  split
  · exact same r s
  · exact admittedCore ..

/-- Failure processing preserves capacity and all prior dispositions. -/
private theorem failure_safe (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (c : UCode) (v : Reverse) : Extends r s (onFailure r s i t w c v) := by
  unfold onFailure
  split
  · exact drop_safe ..
  · exact park_safe ..

/-- All transport returns preserve journal safety. -/
private theorem return_safe (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (a : Return) (v : Reverse) : Extends r s (returned r s i t w a v) := by
  let u := { s with physical := s.physical ++ [i] }
  have physical : Extends r s u := unchanged rfl rfl id (Nat.le_refl _)
  unfold returned
  dsimp only
  split
  · exact same r s
  · cases a with
    | success =>
      dsimp only
      split
      · exact extends_trans physical (settle_safe ..)
      · exact extends_trans physical (drop_safe ..)
    | failure => exact failure_safe ..
    | ackLost => exact extends_trans physical (failure_safe ..)

/-- Each worker primitive, gate change and return preserves earlier commitments and losses. -/
theorem step_invariant (r : Route) (s : State) (w : Option Nat) (v : Reverse) (e : Event) :
    Extends r s (step r s w v e) := by
  cases e with
  | receiveFrame => exact admitted ..
  | close reason =>
    constructor
    · exact fun _ _ h => h
    · cases h : s.gate <;> simp [step, h]
    · exact id
    · exact Nat.le_refl _
  | start i =>
    simp only [step]
    cases s.pending i with
    | none => exact same r s
    | some t =>
      simp only [Option.elim, submit]
      split
      · exact same r s
      · split
        · exact drop_safe ..
        · exact unchanged rfl rfl (Nat.le_trans List.length_erase_le) (Nat.le_refl _)
  | finish i a =>
    simp only [step]
    cases s.pending i with
    | none => exact same r s
    | some t => exact return_safe r s i t w a v
  | drain =>
    simp only [step, sweep]
    split
    · exact same r s
    · split
      · exact same r s
      · split
        · exact drop_safe ..
        · split
          · exact drop_safe ..
          · exact same r s
  | release | reverseDone =>
    simp only [step]
    split <;> exact unchanged rfl rfl id (Nat.le_refl _)

/-- An arbitrary extension preserves every earlier disposition and cannot exceed capacity. -/
theorem trace_invariant (r : Route) (s : State) (es : List Input) :
    Extends r s (es.foldl (applyInput r) s) := by
  induction es generalizing s with
  | nil => exact same r s
  | cons a _ ih => exact extends_trans (step_invariant r s a.wall a.reverse a.event) (ih _)

/-- Activated routes fit the declared retained budget for every event sequence. -/
theorem trace_fits (r : Route) (es : List Input) : (run r es).parked.length ≤ r.slots :=
  (trace_invariant r {} es).capacity (Nat.zero_le _)

/-- No repeated ordinal, even for identical carrier values. -/
theorem unique_occurrences (s : State) : ((rows s).map Prod.fst).Nodup := by
  simp [rows, Function.comp_def]
  exact List.nodup_range

/-- Pure journal cardinality. See Conservation for reachable ownership. -/
theorem row_count (s : State) :
    total s (fun x => if x.isSome then 1 else 0) +
    total s (fun x => if x.isNone then 1 else 0) = s.next := by
  have size : (rows s).length = s.next := by simp [rows]
  unfold total
  conv => rhs; rw [← size]
  induction rows s with
  | nil => rfl
  | cons x _ ih =>
    simp at ih
    cases h : x.2 <;> simp [h] <;> omega

/-- Each RPC loss is sent or unsent, with failed attempts counted in the unsent bucket. -/
theorem rpc_partition (s : State) :
    total s (fun x => if rpc x == some .sent then 1 else 0) +
    total s (fun x => if (rpc x).any (· != .sent) then 1 else 0) =
    total s (fun x => if (rpc x).isSome then 1 else 0) := by
  unfold total
  induction rows s with
  | nil => rfl
  | cons x _ ih =>
    simp at ih
    simp only [List.map_cons, List.sum_cons]
    cases h : rpc x.2 with
    | none => simp [ih]
    | some o => cases o <;> simp <;> omega

/-- Total submissions equal successful plus failed attempts. Skipped answers add zero. -/
theorem attempt_partition (s : State) :
    total s (fun x => if rpc x == some .sent then 1 else 0) +
    total s (fun x => if rpc x == some .failed then 1 else 0) =
    total s (fun x => if (rpc x).any (· != .skipped) then 1 else 0) := by
  unfold total
  induction rows s with
  | nil => rfl
  | cons x _ ih =>
    simp at ih
    simp only [List.map_cons, List.sum_cons]
    cases h : rpc x.2 with
    | none => simp [ih]
    | some o => cases o <;> simp <;> omega

end UPProtocol.Execution.Streamer
