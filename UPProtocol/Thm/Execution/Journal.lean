import UPProtocol.Spec.Execution.Streamer

/-!
# Immutable decisions and route bounds across arbitrary schedules

## Main theorems
 `trace_invariant` preserves committed data and counts, gate latching and capacity.
`rpc_partition` and `attempt_partition` work on every occurrence of the executed trace.

## up-spec References
* up-l2/dispatchers/README.adoc:184-217,327-347,471-520
  (`dsn~dispatcher-queue-unacknowledged~4`, `dsn~dispatcher-retry~4`,
  `dsn~dispatcher-retention-capacity-bounded~1`,
  `dsn~dispatcher-rpc-error-response-unsent-accounted~1`)
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:77-117,230-271,518-526,710-726
  (`req~up-streamer-retry-parked-only~1`, `req~up-streamer-dispatch-obligations~2`)
* up-l2/streamer/workers-and-route-gates.adoc:630-659,704-739
  (`req~up-streamer-submit-eligibility-sampled~3`, `req~up-streamer-submit-success-forwarded~1`)
* up-l2/streamer/egress-metadata-and-invariants.adoc:659-724
  (`req~up-streamer-park-within-budget~1`)
-/

namespace UPProtocol.Execution.Streamer

/-- Safety obligations between arbitrary cuts of one route history. -/
structure Extends (r : Route) (s t : State) : Prop where
  /-- Accounting is immutable. -/
  stable : ∀ i x, s.journal i = some x → t.journal i = some x
  /-- First cause latches. -/
  gate : s.gate.isSome → t.gate = s.gate
  /-- Bounded retention. -/
  capacity : s.owners.length ≤ r.slots → t.owners.length ≤ r.slots
  /-- An admitted ordinal remains in the journal domain. -/
  count : s.next ≤ t.next
  /-- Neither occurrence nor loss of exactness can be cleared by another transition. -/
  sticky : ∀ c, ((s.causes c).present → (t.causes c).present) ∧
    ((s.causes c).overflow → (t.causes c).overflow)

/-- Preservation composes across arbitrary intervening events. -/
theorem extends_trans {r : Route} {s t u : State} (h : Extends r s t) (k : Extends r t u) :
    Extends r s u := by
  have latched (g : s.gate.isSome) : t.gate.isSome := (h.gate g).symm ▸ g
  exact ⟨fun i x e => k.stable i x (h.stable i x e),
    fun g => (k.gate (latched g)).trans (h.gate g),
    fun b => k.capacity (h.capacity b), Nat.le_trans h.count k.count,
    fun c => ⟨(k.sticky c).1 ∘ (h.sticky c).1, (k.sticky c).2 ∘ (h.sticky c).2⟩⟩

/-- Preserving journal and gate suffices when the capacity and ordinal bounds hold. -/
private theorem unchanged {r : Route} {s t : State} (j : t.journal = s.journal)
    (g : t.gate = s.gate) (b : s.owners.length ≤ r.slots → t.owners.length ≤ r.slots)
    (n : s.next ≤ t.next) (c : t.causes = s.causes) : Extends r s t := by
  exact ⟨fun _ _ h => j.symm ▸ h, fun _ => g, b, n, by simp [c]⟩

/-- An idle step preserves the invariant. -/
private theorem same (r : Route) (s : State) : Extends r s s :=
  unchanged rfl rfl id (Nat.le_refl _) rfl

/-- Settlement preserves prior decisions and releases at most one owner. -/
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
    · exact fun _ => ⟨id, id⟩

/-- The reverse reservation change and subsequent loss settlement preserve the invariant. -/
private theorem account_safe (r : Route) (s : State) (i : Nat) (input : Option Frame)
    (why : Cause) (who : CounterOwner) (rev : Reverse) (detail : Option FailureDetail) :
    Extends r s (account r s i input why who rev detail) := by
  unfold account
  split
  · exact same r s
  · apply extends_trans _ (settle_safe r _ _ _)
    exact unchanged rfl rfl id (Nat.le_refl _) rfl

/-- A worker drop either lacks a ticket or safely accounts for it. -/
private theorem drop_safe (r : Route) (s : State) (i : Nat) (why : Cause) (rev : Reverse)
    (detail : Option FailureDetail) :
    Extends r s (drop r s i why rev detail) := by
  unfold drop
  split
  · exact same r s
  · exact account_safe ..

/-- A newly reserved slot fits, and moving an existing owner never grows the set. -/
private theorem enqueue_safe (r : Route) (s : State) (i : Nat) (t : Ticket)
    (room : hasRoom r s i) : Extends r s (enqueue s i t) := by
  refine unchanged rfl rfl ?_ (Nat.le_refl _) rfl
  intro bound
  simp only [enqueue, List.length_append, List.length_cons, List.length_nil]
  by_cases h : i ∈ s.owners
  · rw [List.length_erase_of_mem h]
    have := List.length_pos_of_mem h
    omega
  · simp [hasRoom, h] at room
    rw [List.erase_of_not_mem h]; omega

/-- Full admission may replace only a runnable ticket. -/
private theorem park_safe (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (rev : Reverse) : Extends r s (park r s i t w rev) := by
  unfold park
  split
  · exact enqueue_safe _ _ _ _ (by assumption)
  · split
    · rename_i x _ _ _
      have d := drop_safe r s x (victimCause s x w) rev none
      dsimp only
      split
      · exact extends_trans d (enqueue_safe _ _ _ _ (by assumption))
      · exact extends_trans d (account_safe ..)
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
      exact unchanged rfl rfl id (Nat.le_succ _) rfl
    · split
      · apply extends_trans _ (account_safe ..)
        exact unchanged rfl rfl id (Nat.le_succ _) rfl
      · split
        · apply extends_trans _ (park_safe ..)
          exact unchanged rfl rfl id (Nat.le_succ _) rfl
        · exact unchanged rfl rfl id (Nat.le_succ _) rfl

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
  dsimp only
  split
  · exact drop_safe ..
  · exact park_safe ..

/-- All transport returns preserve journal safety. -/
private theorem return_safe (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (a : Return) (v : Reverse) : Extends r s (returned r s i t w a v) := by
  let u := { s with physical := s.physical ++ [i] }
  have physical : Extends r s u := unchanged rfl rfl id (Nat.le_refl _) rfl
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
    simp only [step]
    split
    · constructor
      · exact fun _ _ h => h
      · cases s.gate <;> simp
      · exact id
      · exact Nat.le_refl _
      · intro c
        by_cases e : c = reason
        · subst c; simp [Tally.bump]; split <;> simp
        · simp [e]
    · exact same r s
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
        · exact unchanged rfl rfl id (Nat.le_refl _) rfl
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
    split <;> exact unchanged rfl rfl id (Nat.le_refl _) rfl

/-- An arbitrary extension preserves every earlier disposition and cannot exceed capacity. -/
theorem trace_invariant (r : Route) (s : State) (es : List Input) :
    Extends r s (es.foldl (applyInput r) s) := by
  induction es generalizing s with
  | nil => exact same r s
  | cons a _ ih => exact extends_trans (step_invariant r s a.wall a.reverse a.event) (ih _)

/-- Activated routes fit the declared retained budget for every event sequence. -/
theorem trace_fits (r : Route) (es : List Input) : (run r es).owners.length ≤ r.slots :=
  (trace_invariant r {} es).capacity (Nat.zero_le _)

/-- The runnable queue is a subset of the charged owners. -/
theorem runnable_fits (r : Route) (es : List Input) : (run r es).parked.length ≤ r.slots :=
  Nat.le_trans (List.length_filter_le ..) (trace_fits r es)

/-- Leaving the FIFO to start a submit keeps the owner's slot even if the FIFO becomes empty. -/
theorem invoke_retained (r : Route) (s : State) (i : Nat) (w : Option Nat) (v : Reverse)
    (t : Ticket) (p : s.pending i = some t) (ready : t.stage = .parked)
    (ok : routeRefusal r s.gate.isSome w t.frame = none) :
    let u := step r s w v (.start i)
    u.owners = s.owners ∧ i ∉ u.parked ∧ (u.pending i).map Ticket.stage = some .invoked := by
  simp [step, p, submit, ready, ok, invoke, hold, State.parked]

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

/-- The deployed increment agrees with a saturating projection of every exact ordinal. -/
theorem tally_increment (n : Nat) :
    (Tally.ofOrdinal n).bump = Tally.ofOrdinal (n + 1) := by
  by_cases h : n < 0xffffffff
  · have low : n.toUInt32 ≠ 0xffffffff := by
      intro eq
      have bad := congrArg UInt32.toNat eq
      simp [Nat.toUInt32, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)] at bad
      omega
    simp [Tally.ofOrdinal, Tally.bump, Nat.min_eq_right (Nat.le_of_lt h),
      Nat.min_eq_right (show n + 1 ≤ 0xffffffff by omega), low, Nat.not_lt_of_ge (Nat.le_of_lt h),
      show ¬0xffffffff < n + 1 by omega]
  · simp [Tally.ofOrdinal, Tally.bump, Nat.min_eq_left (show 0xffffffff ≤ n by omega),
      Nat.min_eq_left (show 0xffffffff ≤ n + 1 by omega), show 0xffffffff < n + 1 by omega]

/-- Every configured cause has its own cell in both reports, even before the first event. -/
theorem cause_reported (r : Route) (s : State) (c : Closure) (valid : declared r c) :
    (modeReport r s).2 = routeReport r s ∧
    (routeReport r s).gate = s.gate ∧ (c, s.causes c) ∈ (routeReport r s).records := by
  refine ⟨rfl, rfl, List.mem_map.mpr ⟨c, ?_, rfl⟩⟩
  cases c with
  | disabled => exact List.mem_cons_self
  | tripped m condition =>
    simp [declared] at valid
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp valid
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨(condition, m), ?_, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨m, by simp [h], by simp [List.getElem_zipIdx, e]⟩

/-- A declared closure updates just one cell. Only the first closure selects the gate state. -/
theorem close_effect (r : Route) (s : State) (c : Closure) (valid : declared r c)
    (w : Option Nat) (v : Reverse) :
    let u := step r s w v (.close c)
    u.gate = (s.gate <|> some c) ∧ u.causes c = (s.causes c).bump ∧
    (∀ d, d ≠ c → u.causes d = s.causes d) := by
  simp [step, valid]
  grind

end UPProtocol.Execution.Streamer
