import UPProtocol.Thm.Execution.Journal
import UPProtocol.Thm.Execution.Retry

/-!
# Conservation from activation through arbitrary worker schedules

The input history, primitive increments and reverse calls are recorded separately.
The invariant connects these observations to the pending table and the journal.

## up-spec References
* up-l2/dispatchers/README.adoc:200-216,317-349
* up-l2/streamer/egress-metadata-and-invariants.adoc:525-550,724-759
* up-l2/streamer/per-frame-checks-and-filters.adoc:315-334
-/

namespace UPProtocol.Execution.Streamer

/-- The input alone determines whether a discard owes a report. -/
def requested (f : Option Frame) : Bool := f.any fun x => decide (x.kind = .request)

/-- The exact number of reverse calls owed by the recorded outcome. -/
def calls : Option Report → Nat
  | some ⟨_, .sent⟩ | some ⟨_, .failed⟩ => 1
  | _ => 0

/-- Including future indices makes fresh allocation safe without assuming a clean slot. -/
def aligned (s : State) (i : Nat) : Prop :=
  match s.journal i with
  | none =>
    (s.pending i).isSome = decide (i < s.next) ∧ (s.pending i).map Ticket.frame = s.taken i ∧
    s.primitive.count i = 0 ∧ s.attemptsLog.count i = 0 ∧
    s.occupied.count i = (if i < s.next then 1 else 0) ∧ i ∉ s.released
  | some (.forwarded x) =>
    i < s.next ∧ s.pending i = none ∧ s.occupied.count i = 0 ∧
    s.primitive.count i = 0 ∧ s.attemptsLog.count i = 0 ∧
    s.taken i = some x.frame ∧ witnessed x = true
  | some (.discarded d) =>
    i < s.next ∧ s.pending i = none ∧
    s.occupied.count i = (if i ∈ s.released then 0 else 1) ∧
    d.rpc.isSome = requested (s.taken i) ∧
    s.primitive.count i = (if d.counted = .primitive then 1 else 0) ∧
    s.attemptsLog.count i = calls d.rpc

/-- Resource capacity covers live work and unreleased discards together. -/
structure Conserved (r : Route) (s : State) : Prop where
  /-- Every index agrees with the observations. -/
  atIndex : ∀ i, aligned s i
  /-- Total occupancy is bounded independently of the parked FIFO. -/
  fits : s.occupied.length ≤ r.capacity

variable {r : Route} {s : State} {i : Nat} {t : Ticket}

private theorem live (ok : Conserved r s) (p : s.pending i = some t) :
    s.journal i = none ∧ i < s.next ∧ s.taken i = some t.frame := by
  have h := ok.atIndex i
  unfold aligned at h
  cases e : s.journal i with
  | none => simp [e, p] at h; exact ⟨rfl, h.1, h.2.1.symm⟩
  | some x => cases x <;> simp [e, p] at h

private theorem fresh (ok : Conserved r s) :
    s.journal s.next = none ∧ s.primitive.count s.next = 0 ∧
    s.attemptsLog.count s.next = 0 ∧ s.occupied.count s.next = 0 ∧ s.next ∉ s.released := by
  have h := ok.atIndex s.next
  unfold aligned at h
  cases e : s.journal s.next with
  | none => simp [e] at h; exact ⟨rfl, h.2.2⟩
  | some x => cases x <;> simp [e] at h

private theorem replace (ok : Conserved r s) (p : s.pending i = some t)
    (u : Ticket) (same : u.frame = t.frame) :
    Conserved r (hold s i u) := by
  refine ⟨fun j => ?_, ok.fits⟩
  have h := ok.atIndex j
  by_cases eq : j = i
  · subst j
    obtain ⟨free, lt, input⟩ := live ok p
    simp [aligned, hold, free, lt, input, same, p] at h ⊢
    exact h
  · simpa [aligned, hold, eq] using h

private theorem other_take (s : State) (f : Option Frame) (j : Nat) (ne : j ≠ s.next)
    (h : aligned s j) : aligned (takeSlot s f) j := by
  have eq : j < s.next + 1 ↔ j < s.next := by omega
  simpa [aligned, takeSlot, eq, ne, List.count_cons, Ne.symm ne] using h

private theorem charge_slot (ok : Conserved r s) (room : s.occupied.length < r.capacity)
    (u : Ticket) : Conserved r (hold (takeSlot s (some u.frame)) s.next u) := by
  refine ⟨fun j => ?_, by simp [hold, takeSlot]; omega⟩
  by_cases eq : j = s.next
  · subst j
    obtain ⟨a,b,c,d,e⟩ := fresh ok
    simp [aligned, hold, takeSlot, a,b,c,d,e]
  · simpa [aligned, hold, eq] using other_take s (some u.frame) j eq (ok.atIndex j)

private theorem increment (xs : List Nat) (flag : Bool) {j : Nat} (ne : j ≠ i) :
    (if flag then i :: xs else xs).count j = xs.count j := by
  cases flag <;> simp [Ne.symm ne]

private theorem account_at (s : State) (r : Route) (i : Nat) (f : Option Frame)
    (why : Cause) (who : CounterOwner) (v : Reverse)
    (free : s.journal i = none) (lt : i < s.next) (input : s.taken i = f)
    (prim : s.primitive.count i = 0) (sent : s.attemptsLog.count i = 0)
    (paid : s.occupied.count i = 1) (held : i ∉ s.released)
    (rest : ∀ j, j ≠ i → aligned s j) (fits : s.occupied.length ≤ r.capacity) :
    Conserved r (account r s i f why who v) := by
  refine ⟨fun j => ?_, by simp [account, settle, free, fits]⟩
  by_cases eq : j = i
  · subst j
    cases f with
    | none =>
      cases who <;> simp [aligned, account, settle, free, lt, input, prim, sent, paid,
        held, calls, requested]
    | some x =>
      by_cases kind : x.kind = .request <;> cases who <;>
        cases a : attempts r x s.busy v <;>
        simp [aligned, account, settle, free, lt, input, prim, sent, paid, held,
          calls, requested, kind, report, a] <;> by_cases h : v.submit = .ok <;> simp [h]
  · cases who <;>
      simpa [aligned, account, settle, free, eq, increment _ _ eq, Ne.symm eq] using rest j eq

private theorem loss (ok : Conserved r s) (p : s.pending i = some t)
    (c : Cause) (who : CounterOwner) (v : Reverse) :
    Conserved r (account r s i (some t.frame) c who v) := by
  obtain ⟨free, lt, input⟩ := live ok p
  have h := ok.atIndex i
  simp [aligned, free, lt, p, input] at h
  exact account_at s r i _ c who v free lt input h.1 h.2.1 h.2.2.1 h.2.2.2
    (fun j _ => ok.atIndex j) ok.fits

private theorem dropped (ok : Conserved r s) (n : Nat) (c : Cause) (v : Reverse) :
    Conserved r (drop r s n c v) := by
  unfold drop
  split
  · exact ok
  · exact loss ok (by assumption) c .worker v

private theorem moved (ok : Conserved r s) (p : s.pending i = some t) (x : Transfer)
    (same : x.frame = t.frame) (wit : witnessed x = true) :
    Conserved r (settle s i (.forwarded x)) := by
  obtain ⟨free, lt, input⟩ := live ok p
  refine ⟨fun j => ?_, ?_⟩
  · have h := ok.atIndex j
    by_cases eq : j = i
    · subst j
      simp [aligned, settle, free, lt, p, input, same, wit] at h ⊢
      simp [h]
    · simpa [aligned, settle, free, eq, List.count_erase_of_ne eq] using h
  · simp [settle, free]
    exact Nat.le_trans List.length_erase_le ok.fits

private theorem parked (ok : Conserved r s) (p : s.pending i = some t) (n : Nat)
    (w : Option Nat) (v : Reverse) :
    Conserved r (park r s i { t with fuel := n } w v) := by
  have kept := replace ok p ⟨t.frame, n, .parked⟩ rfl
  unfold park
  split
  · exact ⟨kept.atIndex, kept.fits⟩
  · split
    · rename_i x _ _ _
      have old := dropped kept x (victimCause (hold s i ⟨t.frame, n, .parked⟩) x w) v
      exact ⟨old.atIndex, old.fits⟩
    · exact loss ok p _ _ _

private theorem takenCore (ok : Conserved r s) (x : Ingress) (c : Capacity) (w : Option Nat)
    (who : CounterOwner) (v : Reverse) : Conserved r (receiveCore r s x c w who v) := by
  unfold receiveCore
  split
  · exact ok
  · rename_i room
    simp at room
    cases x with
    | malformed =>
      obtain ⟨a,b,d,e,g⟩ := fresh ok
      apply account_at (takeSlot s none) r s.next none .malformed who v a (Nat.lt_succ_self _)
      · simp [takeSlot]
      · exact b
      · exact d
      · simp [takeSlot, e]
      · exact g
      · exact fun j ne => other_take _ _ _ ne (ok.atIndex j)
      · simp [takeSlot]; omega
    | message f =>
      let u : Ticket := ⟨f, r.retries, .preparing⟩
      let a := hold (takeSlot s (some f)) s.next u
      have good : Conserved r a := charge_slot ok room.2 u
      have held : a.pending s.next = some u := by simp [a, hold]
      dsimp only
      split
      · exact loss good held _ _ _
      · split
        · exact parked good held _ _ _
        · exact good

private theorem taken (ok : Conserved r s) (x : Ingress) (c : Capacity) (w : Option Nat)
    (who : CounterOwner) (v : Reverse) : Conserved r (receiveFrame r s x c w who v) := by
  unfold receiveFrame
  split
  · exact ok
  · exact takenCore ok x c w who v

private theorem failure (ok : Conserved r s) (p : s.pending i = some t)
    (w : Option Nat) (c : UCode) (v : Reverse) : Conserved r (onFailure r s i t w c v) := by
  unfold onFailure
  split
  · exact dropped ok _ _ _
  · exact parked ok p t.fuel w v

private theorem finished (ok : Conserved r s) (p : s.pending i = some t)
    (w : Option Nat) (a : Return) (v : Reverse) :
    Conserved r (returned r s i t w a v) := by
  have sent : Conserved r { s with physical := s.physical ++ [i] } :=
    ⟨ok.atIndex, ok.fits⟩
  unfold returned
  dsimp only
  split
  · exact ok
  · cases a with
    | success =>
      dsimp only
      split
      · exact moved sent p _ rfl (by assumption)
      · exact dropped sent _ _ _
    | failure => exact failure ok p _ _ _
    | ackLost => exact failure sent p _ _ _

private theorem released (ok : Conserved r s) (d : Loss)
    (lost : s.journal i = some (.discarded d)) :
    Conserved r { s with released := s.released.insert i, occupied := s.occupied.erase i } := by
  refine ⟨fun j => ?_, Nat.le_trans List.length_erase_le ok.fits⟩
  have h := ok.atIndex j
  by_cases eq : j = i
  · subst j
    by_cases old : i ∈ s.released <;> simp [aligned, lost, old, List.insert] at h ⊢ <;>
      simp [h]
  · simpa [aligned, eq, List.count_erase_of_ne eq] using h

/-- The conservation law is inductive under every control and worker input. -/
theorem conserve_step (ok : Conserved r s) (a : Input) :
    Conserved r (applyInput r s a) := by
  rcases a with ⟨e, w, v⟩
  cases e with
  | receiveFrame => exact taken ok ..
  | close => exact ⟨ok.atIndex, ok.fits⟩
  | reverseDone =>
    simp only [applyInput, step]
    split <;> exact ⟨ok.atIndex, ok.fits⟩
  | release =>
    simp only [applyInput, step]
    split
    · exact released ok _ (by assumption)
    · exact ok
  | start n =>
    simp only [applyInput, step]
    cases p : s.pending n with
    | none => exact ok
    | some t =>
      simp only [Option.elim, submit]
      split
      · exact ok
      · split
        · exact dropped ok _ _ _
        · have k := replace ok p ⟨t.frame, if t.stage == .parked then t.fuel - 1
              else t.fuel, .invoked⟩ rfl
          exact ⟨k.atIndex, k.fits⟩
  | finish n =>
    simp only [applyInput, step]
    cases p : s.pending n with
    | none => exact ok
    | some t => exact finished ok p _ _ v
  | drain =>
    simp only [applyInput, step, sweep]
    split
    · exact ok
    · split
      · exact ok
      · split
        · exact dropped ok _ _ _
        · split
          · exact dropped ok _ _ _
          · exact ok

/-- From activation, total capacity and coverage hold even with arbitrary release delays. -/
theorem conservation (r : Route) (xs : List Input) : Conserved r (run r xs) := by
  have start : Conserved r {} := ⟨by simp [aligned], Nat.zero_le _⟩
  suffices ∀ s, Conserved r s → Conserved r (xs.foldl (applyInput r) s) from this {} start
  induction xs with
  | nil => exact fun _ ok => ok
  | cons a _ ih => exact fun _ ok => ih _ (conserve_step ok a)

/-- Every taken ordinal owns exactly one live ticket or one terminal record. -/
theorem trace_balanced (r : Route) (xs : List Input) (j : Nat) (lt : j < (run r xs).next) :
    let u := run r xs
    ((u.pending j).isSome ∧ u.journal j = none) ∨
      (u.pending j = none ∧ (u.journal j).isSome) := by
  have h := (conservation r xs).atIndex j
  unfold aligned at h
  cases e : (run r xs).journal j with
  | none => simp [e, lt] at h; simp [e, h]
  | some x => cases x <;> simp [e] at h <;> simp [e, h]

/-- A discarded request has one report. Primitive and reverse counts agree independently. -/
theorem accounted (r : Route) (xs : List Input) (j : Nat) (d : Loss)
    (lost : (run r xs).journal j = some (.discarded d)) :
    let u := run r xs
    d.rpc.isSome = requested (u.taken j) ∧
      u.primitive.count j = (if d.counted = .primitive then 1 else 0) ∧
      u.attemptsLog.count j = calls d.rpc := by
  have h := (conservation r xs).atIndex j
  unfold aligned at h
  rw [lost] at h
  exact h.2.2.2

/-- Both routes retain all occupancy guarantees on the actual shared schedule. -/
theorem shared_slots (q : Route) (p : Pool) (l k : Nat) (xs : List (Bool × Input))
    (left : Conserved r p.left) (right : Conserved q p.right) :
    let t := xs.foldl (dispatch r q l k) p
    Conserved r t.left ∧ Conserved q t.right := by
  induction xs generalizing p with
  | nil => exact ⟨left, right⟩
  | cons a _ ih =>
    apply ih <;> unfold dispatch <;> (repeat' split) <;>
      first | exact left | exact right | exact conserve_step left _ | exact conserve_step right _

end UPProtocol.Execution.Streamer
