import UPProtocol.Spec.Execution.Streamer

/-!
# Immutable decisions and route bounds across arbitrary schedules

## Main theorems
 `trace_invariant` preserves committed data and counts, gate latching and capacity.
`rpc_partition` and `attempt_partition` work on every occurrence of the executed trace.

## up-spec References
* up-l2/dispatchers/README.adoc:107-196,313-345,402-441
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:75-105,193-253,395-439,460-608
* up-l2/streamer/workers-and-route-gates.adoc:390-504
* up-l2/streamer/egress-metadata-and-invariants.adoc:127-199,520-652
-/

namespace UPProtocol.Execution.Streamer

/-- Safety obligations between arbitrary cuts of one route history. -/
structure Extends (r : Route) (s t : State) : Prop where
  /-- Accounting is immutable. -/
  stable : ∀ i x, s.journal i = some x → t.journal i = some x
  /-- First cause latches. -/
  gate : s.gate.isSome → t.gate = s.gate
  /-- No new commit after gate closure. -/
  closed : s.gate.isSome → ∀ i c,
    t.journal i = some (.forwarded c) → s.journal i = some (.forwarded c)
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
    fun g i c e => h.closed g i c (k.closed (latched g) i c e),
    fun b => k.capacity (h.capacity b), Nat.le_trans h.count k.count⟩

/-- Preserving journal and gate suffices when the capacity and ordinal bounds hold. -/
private theorem unchanged {r : Route} {s t : State} (j : t.journal = s.journal)
    (g : t.gate = s.gate) (b : s.parked.length ≤ r.slots → t.parked.length ≤ r.slots)
    (n : s.next ≤ t.next) : Extends r s t := by
  exact ⟨fun _ _ h => j.symm ▸ h, fun _ => g, fun _ _ _ h => j ▸ h, b, n⟩

/-- An idle step preserves the invariant. -/
private theorem same (r : Route) (s : State) : Extends r s s :=
  unchanged rfl rfl id (Nat.le_refl _)

/-- Settlement preserves prior decisions and erases at most one parked ticket. -/
private theorem settle_safe (r : Route) (s : State) (i : Nat) (x : Final)
    (ok : ∀ c, x = .forwarded c → s.gate.isSome = false) : Extends r s (settle s i x) := by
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
    · intro g n c
      by_cases h : n = i
      · subst n
        have no : x ≠ .forwarded c := fun e => by grind
        simp [no]
      · simp [h]
    · exact Nat.le_trans List.length_erase_le
    · exact Nat.le_refl _

/-- The reverse reservation change and subsequent loss settlement preserve the invariant. -/
private theorem account_safe (r : Route) (s : State) (i : Nat) (input : Option Frame)
    (why : Cause) (who : CounterOwner) (rev : Reverse) :
    Extends r s (account r s i input why who rev) := by
  unfold account
  split
  · exact same r s
  · apply extends_trans _ (settle_safe r _ _ _ (by intro c h; contradiction))
    exact unchanged rfl rfl id (Nat.le_refl _)

/-- A worker drop either lacks a ticket or safely accounts for it. -/
private theorem drop_safe (r : Route) (s : State) (i : Nat) (why : Cause) (rev : Reverse) :
    Extends r s (drop r s i why rev) := by
  unfold drop
  split
  · exact same r s
  · exact account_safe ..

/-- An eviction replaces one ticket and a free-slot admission grows within capacity. -/
private theorem park_safe (r : Route) (s : State) (i : Nat) (t : Ticket) (rev : Reverse) :
    Extends r s (park r s i t rev) := by
  unfold park
  split
  · refine unchanged rfl rfl ?_ (Nat.le_refl _)
    simp [hold]
    omega
  · split
    · rename_i x xs _ h
      have d := drop_safe r s x .full rev
      exact ⟨d.stable, d.gate, d.closed, by simp [hold, h], d.count⟩
    · exact account_safe ..

/-- A fresh admission takes one ordinal before checking refusal or retention. -/
private theorem admitted (r : Route) (s : State) (x : Ingress) (cap : Capacity)
    (w : Option Nat) (who : CounterOwner) (v : Reverse) :
    Extends r s (receiveFrame r s x cap w who v) := by
  let u := { s with next := s.next + 1 }
  have fresh : Extends r s u := unchanged rfl rfl id (Nat.le_succ _)
  unfold receiveFrame
  split
  · exact same r s
  · apply extends_trans fresh
    split
    · exact account_safe ..
    · split
      · exact account_safe ..
      · split
        · exact park_safe ..
        · exact unchanged rfl rfl id (Nat.le_refl _)

/-- Failure processing preserves capacity and all prior dispositions. -/
private theorem failure_safe (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (c : UCode) (v : Reverse) : Extends r s (onFailure r s i t w c v) := by
  unfold onFailure
  split
  · exact drop_safe ..
  · split
    · exact drop_safe ..
    · exact unchanged rfl rfl id (Nat.le_refl _)
    · exact park_safe ..

/-- Both interlocked and weak transport returns preserve journal safety. -/
private theorem return_safe (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (a : Return) (lock : Bool) (v : Reverse) : Extends r s (returned r s i t w a lock v) := by
  let u := { s with physical := s.physical ++ [i] }
  have physical : Extends r s u := unchanged rfl rfl id (Nat.le_refl _)
  unfold returned
  split
  · exact same r s
  · split
    · split
      · exact extends_trans physical (drop_safe ..)
      · exact drop_safe ..
    · rename_i openGate
      cases a with
      | success =>
        apply extends_trans physical (settle_safe ..)
        intro _ _
        exact Bool.eq_false_iff.mpr openGate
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
    · exact fun _ _ _ h => h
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
  | finish i a lock =>
    simp only [step]
    cases s.pending i with
    | none => exact same r s
    | some t => exact return_safe r s i t w a lock v
  | drain =>
    simp only [step, sweep]
    split
    · exact same r s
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

/-- Losses, transfers and open obligations partition every taken occurrence. -/
theorem trace_balanced (s : State) :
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
