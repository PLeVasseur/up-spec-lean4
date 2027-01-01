import UPProtocol.Thm.Execution.Journal
import UPProtocol.Thm.Execution.Retry
import UPProtocol.Thm.Execution.Streamer

/-!
# Conservation from activation through arbitrary worker schedules

The input history, primitive increments and reverse calls are recorded separately.
The invariant connects these observations to the pending table and the journal.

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

/-- The input alone determines whether a discard owes a report. -/
def requested (f : Option Frame) : Bool := f.any fun x => decide (x.kind = .request)

/-- The exact number of reverse calls owed by the recorded outcome. -/
def calls : Option Report → Nat
  | some ⟨_, .sent⟩ | some ⟨_, .failed⟩ => 1
  | _ => 0

/-- Including future indices makes fresh allocation safe without assuming a clean slot.
Every live ticket retains a semantically faithful transfer for `r`, and every forwarded
journal entry satisfies `faithfulUnder r.semantics r`. -/
def aligned (r : Route) (s : State) (i : Nat) : Prop :=
  match s.journal i with
  | none =>
    (s.pending i).isSome = decide (i < s.next) ∧ (s.pending i).map Ticket.frame = s.taken i ∧
    (s.pending i).all (fun t => faithfulUnder r.semantics r t.frame t.carrier) = true ∧
    s.primitive.count i = 0 ∧ s.attemptsLog.count i = 0 ∧
    s.occupied.count i = (if i < s.next then 1 else 0) ∧ i ∉ s.released
  | some (.forwarded x) =>
    i < s.next ∧ s.pending i = none ∧ s.occupied.count i = 0 ∧
    s.primitive.count i = 0 ∧ s.attemptsLog.count i = 0 ∧
    s.taken i = some x.frame ∧ faithfulUnder r.semantics r x.frame x = true
  | some (.discarded d) =>
    i < s.next ∧ s.pending i = none ∧
    s.occupied.count i = (if i ∈ s.released then 0 else 1) ∧
    d.rpc.isSome = requested (s.taken i) ∧
    s.primitive.count i = (if d.counted = .primitive then 1 else 0) ∧
    s.attemptsLog.count i = calls d.rpc ∧
    ∀ a, d.rpc.bind Report.generated = some a → a.fresh = .reserved r.id i

/-- Exact submit history for one occurrence, including failed and outstanding calls. -/
def logFits (r : Route) (i : Nat) (f : Option Frame) (xs : List Attempt) : Prop :=
  xs.length ≤ r.retries + 1 ∧
  match f with
  | none => xs = []
  | some frame => xs = (List.range xs.length).map (attempt r i frame)

/-- Stage, budget, reservation multiplicity and attempt count describe the same ticket.
An invoked first send may already own a slot from a deferred admission. -/
def stageFits (r : Route) (n k : Nat) : Option Ticket → Prop
  | none => k = 0
  | some t =>
    match t.stage with
    | .preparing => k = 0 ∧ n = 0 ∧ t.fuel = r.retries
    | .parked => k = 1 ∧ n + t.fuel = r.retries + 1 ∧ 0 < t.fuel
    | .invoked => k ≤ 1 ∧ n + t.fuel = r.retries + 1 ∧ 0 < n ∧ (1 < n → k = 1)

/-- Conservation of reservations and actual effects across the whole occurrence lifetime. -/
def recorded (r : Route) (s : State) (i : Nat) : Prop :=
  logFits r i (s.taken i) (s.tx i) ∧
    stageFits r (s.tx i).length (s.owners.count i) (s.pending i)

/-- Resource capacity covers live work and unreleased discards together. -/
structure Balanced (r : Route) (s : State) : Prop where
  /-- Every index agrees with the observations. -/
  atIndex : ∀ i, aligned r s i
  /-- Total occupancy is bounded independently of the parked FIFO. -/
  fits : s.occupied.length ≤ r.capacity
  /-- Executed attempts and each owner's reservation agree with its stage. -/
  ledger : ∀ i, recorded r s i

/-- Capacity includes in-flight retained sends, independently of occupied resources. -/
structure Conserved (r : Route) (s : State) : Prop extends Balanced r s where
  /-- All owners fit, including those absent from the runnable queue. -/
  retention : s.owners.length ≤ r.slots

variable {r : Route} {s : State} {i : Nat} {t : Ticket}

private theorem live (ok : Balanced r s) (p : s.pending i = some t) :
    s.journal i = none ∧ i < s.next ∧ s.taken i = some t.frame ∧
    faithfulUnder r.semantics r t.frame t.carrier = true := by
  have h := ok.atIndex i
  unfold aligned at h
  cases e : s.journal i with
  | none => simp [e, p] at h; exact ⟨rfl, h.1, h.2.1.symm, h.2.2.1⟩
  | some x => cases x <;> simp [e, p] at h

private theorem fresh (ok : Balanced r s) :
    s.journal s.next = none ∧ s.primitive.count s.next = 0 ∧
    s.attemptsLog.count s.next = 0 ∧ s.occupied.count s.next = 0 ∧ s.next ∉ s.released := by
  have h := ok.atIndex s.next
  unfold aligned at h
  cases e : s.journal s.next with
  | none => simp [e] at h; exact ⟨rfl, h.2.2.2⟩
  | some x => cases x <;> simp [e] at h

private theorem vacant (ok : Balanced r s) :
    s.pending s.next = none ∧ s.tx s.next = [] ∧ s.owners.count s.next = 0 := by
  have h := ok.atIndex s.next
  simp [aligned, (fresh ok).1] at h
  have pending : s.pending s.next = none := h.1
  have absent : s.taken s.next = none := by simpa [pending] using h.2.1.symm
  have g := ok.ledger s.next
  simp [recorded, logFits, pending, absent, stageFits] at g
  exact ⟨pending, g.1.2, g.2⟩

private theorem ledger_take (ok : Balanced r s) (f : Option Frame) :
    ∀ j, recorded r (takeSlot s f) j := by
  intro j
  by_cases eq : j = s.next
  · subst j
    obtain ⟨a,b,c⟩ := vacant ok
    cases f <;> simp [recorded, takeSlot, a, b, c, stageFits, logFits]
  · simpa [recorded, takeSlot, eq] using ok.ledger j

private theorem owner_bound (h : recorded r s i) : s.owners.count i ≤ 1 := by
  have g := h.2
  cases p : s.pending i with
  | none => simp only [p, stageFits] at g; omega
  | some u => cases a : u.stage <;> simp only [p, stageFits, a] at g <;> omega

private theorem ledger_settle (h : ∀ j, recorded r s j) (i : Nat) (x : Final) :
    ∀ j, recorded r (settle s i x) j := by
  intro j
  unfold settle
  split
  · exact h j
  · by_cases eq : j = i
    · subst j
      refine ⟨(h i).1, ?_⟩
      have := owner_bound (h i)
      simp only [beq_self_eq_true, ↓reduceIte, stageFits, List.count_erase_self]
      omega
    · simpa [recorded, eq, List.count_erase_of_ne eq] using h j

private theorem other_take (r : Route) (s : State) (f : Option Frame) (j : Nat) (ne : j ≠ s.next)
    (h : aligned r s j) : aligned r (takeSlot s f) j := by
  have eq : j < s.next + 1 ↔ j < s.next := by omega
  simpa [aligned, takeSlot, eq, ne, List.count_cons, Ne.symm ne] using h

private theorem charge_slot (ok : Balanced r s) (room : s.occupied.length < r.capacity)
    (f : Frame) (hf : faithfulUnder r.semantics r f (transfer r f) = true) :
    Balanced r (hold (takeSlot s (some f)) s.next ⟨f, r.retries, .preparing, transfer r f⟩) := by
  refine ⟨fun j => ?_, by simp [hold, takeSlot]; omega, fun j => ?_⟩
  · by_cases eq : j = s.next
    · subst j
      obtain ⟨a,b,c,d,e⟩ := fresh ok
      simp [aligned, hold, takeSlot, a,b,c,d,e,hf]
    · simpa [aligned, hold, eq] using other_take r s (some f) j eq (ok.atIndex j)
  · by_cases eq : j = s.next
    · subst j
      obtain ⟨_,b,c⟩ := vacant ok
      simp [recorded, takeSlot, hold, b, c, stageFits, logFits]
    · simpa [recorded, hold, eq] using ledger_take ok (some f) j

private theorem increment (xs : List Nat) (flag : Bool) {j : Nat} (ne : j ≠ i) :
    (if flag then i :: xs else xs).count j = xs.count j := by
  cases flag <;> simp [Ne.symm ne]

private theorem account_at (s : State) (r : Route) (i : Nat) (f : Option Frame)
    (why : Cause) (who : CounterOwner) (v : Reverse) (detail : Option FailureDetail)
    (free : s.journal i = none) (lt : i < s.next) (input : s.taken i = f)
    (prim : s.primitive.count i = 0) (sent : s.attemptsLog.count i = 0)
    (paid : s.occupied.count i = 1) (held : i ∉ s.released)
    (ledger : ∀ j, recorded r s j)
    (rest : ∀ j, j ≠ i → aligned r s j) (fits : s.occupied.length ≤ r.capacity) :
    Balanced r (account r s i f why who v detail) := by
  refine ⟨fun j => ?_, by simp [account, settle, free, fits], ?_⟩
  case refine_2 =>
    unfold account
    split
    · exact ledger
    · apply ledger_settle
      exact ledger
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
          calls, requested, kind, report, a] <;> by_cases h : v.submit = .ok <;>
          (try simp [h]) <;> grind
  · cases who <;>
      simpa [aligned, account, settle, free, eq, increment _ _ eq, Ne.symm eq] using rest j eq

private theorem loss (ok : Balanced r s) (p : s.pending i = some t)
    (c : Cause) (who : CounterOwner) (v : Reverse) (detail : Option FailureDetail) :
    Balanced r (account r s i (some t.frame) c who v detail) := by
  obtain ⟨free, lt, input, _⟩ := live ok p
  have h := ok.atIndex i
  simp [aligned, free, lt, p, input] at h
  exact account_at s r i _ c who v detail free lt input h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    ok.ledger (fun j _ => ok.atIndex j) ok.fits

private theorem dropped (ok : Balanced r s) (n : Nat) (c : Cause) (v : Reverse)
    (detail : Option FailureDetail := none) :
    Balanced r (drop r s n c v detail) := by
  unfold drop
  split
  · exact ok
  · exact loss ok (by assumption) c .worker v detail

private theorem moved (ok : Balanced r s) (p : s.pending i = some t) (x : Transfer)
    (same : x.frame = t.frame) (wit : faithfulUnder r.semantics r x.frame x = true) :
    Balanced r (settle s i (.forwarded x)) := by
  obtain ⟨free, lt, input, _⟩ := live ok p
  refine ⟨fun j => ?_, ?_, ledger_settle ok.ledger i _⟩
  · have h := ok.atIndex j
    by_cases eq : j = i
    · subst j
      have wit' : faithfulUnder r.semantics r t.frame x = true := same ▸ wit
      simp [aligned, settle, free, lt, p, input, same, wit'] at h ⊢
      simp [h]
    · simpa [aligned, settle, free, eq, List.count_erase_of_ne eq] using h
  · simp [settle, free]
    exact Nat.le_trans List.length_erase_le ok.fits

private theorem enqueued (ok : Balanced r s) (p : s.pending i = some t) (n : Nat)
    (budget : (s.tx i).length + n = r.retries + 1) (pos : 0 < n) :
    Balanced r (enqueue s i { t with fuel := n }) := by
  refine ⟨fun j => ?_, ok.fits, fun j => ?_⟩
  · have h := ok.atIndex j
    by_cases eq : j = i
    · subst j
      simpa [aligned, enqueue, hold, p] using h
    · simpa [aligned, enqueue, hold, eq] using h
  · by_cases eq : j = i
    · subst j
      refine ⟨(ok.ledger i).1, ?_⟩
      have bound := owner_bound (ok.ledger i)
      simp [enqueue, hold, stageFits, List.count_erase_self, budget, pos]
      omega
    · simpa [recorded, enqueue, hold, eq, Ne.symm eq, List.count_erase_of_ne eq] using ok.ledger j

private theorem parked (ok : Balanced r s) (p : s.pending i = some t) (n : Nat)
    (w : Option Nat) (v : Reverse) (budget : (s.tx i).length + n = r.retries + 1) (pos : 0 < n) :
    Balanced r (park r s i { t with fuel := n } w v) := by
  unfold park
  split
  · exact enqueued ok p n budget pos
  · rename_i full
    split
    · rename_i x xs _ hx
      have mem : x ∈ s.parked := hx.symm ▸ List.mem_cons_self
      have ne : i ≠ x := by
        simp [hasRoom] at full
        exact fun e => full.1 (e.symm ▸ (List.mem_filter.mp mem).1)
      let u := drop r s x (victimCause s x w) v
      have old : Balanced r u := dropped ok _ _ _
      have hu : u.pending i = some t ∧ u.tx i = s.tx i := by
        unfold u drop
        split
        · exact ⟨p, rfl⟩
        · simp [account, settle]; split <;> simp [ne, p]
      dsimp only
      split
      · exact enqueued old hu.1 n (by rw [hu.2]; exact budget) pos
      · exact loss old hu.1 _ _ _ none
    · exact loss ok p _ _ _ none

private theorem transfer_faithful_of_limits (r : Route) (f : Frame) (ok : limits r f = none) :
    faithfulUnder r.semantics r f (transfer r f) = true := transfer_faithful r f ok

private theorem takenCore (ok : Balanced r s) (x : Ingress) (c : Capacity) (w : Option Nat)
    (who : CounterOwner) (v : Reverse) : Balanced r (receiveCore r s x c w who v) := by
  unfold receiveCore
  split
  · exact ok
  · rename_i room
    simp at room
    cases x with
    | malformed =>
      obtain ⟨a,b,d,e,g⟩ := fresh ok
      apply account_at (takeSlot s none) r s.next none .malformed who v none a
        (Nat.lt_succ_self _)
      · simp [takeSlot]
      · exact b
      · exact d
      · simp [takeSlot, e]
      · exact g
      · exact ledger_take ok none
      · exact fun j ne => other_take r _ _ _ ne (ok.atIndex j)
      · simp [takeSlot]; omega
    | message f =>
      dsimp only
      cases href : routeRefusal r s.gate.isSome w f with
      | some why =>
        obtain ⟨a,b,d,e,g⟩ := fresh ok
        apply account_at (takeSlot s (some f)) r s.next (some f) why who v none a
          (Nat.lt_succ_self _)
        · simp [takeSlot]
        · exact b
        · exact d
        · simp [takeSlot, e]
        · exact g
        · exact ledger_take ok (some f)
        · exact fun j ne => other_take r _ _ _ ne (ok.atIndex j)
        · simp [takeSlot]; omega
      | none =>
        have href0 : refusal r s.gate.isSome w f = none :=
          routeRefusal_refines r s.gate.isSome w f href
        have hlim : limits r f = none := by
          unfold refusal at href0
          cases he : expiry f w with
          | some _ => simp [he] at href0
          | none =>
            simp only [he] at href0
            cases hg : s.gate.isSome <;> simp [hg] at href0
            exact href0
        have hf : faithfulUnder r.semantics r f (transfer r f) = true :=
          transfer_faithful_of_limits r f hlim
        let u : Ticket := ⟨f, r.retries, .preparing, transfer r f⟩
        let a := hold (takeSlot s (some f)) s.next u
        have good : Balanced r a := charge_slot ok room.2 f hf
        have held : a.pending s.next = some u := by simp [a, hold]
        dsimp only
        split
        · apply parked good held _ _ _
          · change (s.tx s.next).length + _ = _
            simp [(vacant ok).2.1]
          · exact Nat.zero_lt_succ _
        · exact good

private theorem taken (ok : Balanced r s) (x : Ingress) (c : Capacity) (w : Option Nat)
    (who : CounterOwner) (v : Reverse) : Balanced r (receiveFrame r s x c w who v) := by
  unfold receiveFrame
  split
  · exact ok
  · exact takenCore ok x c w who v

private theorem failure (ok : Balanced r s) (p : s.pending i = some t)
    (inv : t.stage = .invoked)
    (w : Option Nat) (c : UCode) (v : Reverse) : Balanced r (onFailure r s i t w c v) := by
  unfold onFailure
  dsimp only
  split
  · exact dropped ok _ _ _ _
  · rename_i h
    have ctrl := (ok.ledger i).2
    simp only [p, stageFits, inv] at ctrl
    apply parked ok p t.fuel w v ctrl.2.1
    unfold postFailure at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact ((retain_iff ..).mp h).2.2.2

private theorem finished (ok : Balanced r s) (p : s.pending i = some t)
    (w : Option Nat) (a : Return) (v : Reverse) :
    Balanced r (returned r s i t w a v) := by
  have sent : Balanced r { s with physical := s.physical ++ [i] } :=
    ⟨ok.atIndex, ok.fits, ok.ledger⟩
  unfold returned
  dsimp only
  split
  · exact ok
  · rename_i inv
    simp at inv
    cases a with
    | success =>
      dsimp only
      split
      · rename_i hfu
        have hfr : t.carrier.frame = t.frame := by
          simp [faithfulUnder] at hfu; exact hfu.1.1.1.1.1.1.1.1.1
        exact moved sent p t.carrier hfr (by simpa [hfr] using hfu)
      · exact dropped sent _ _ _
    | failure => exact failure ok p inv _ _ _
    | ackLost => exact failure sent p inv _ _ _

private theorem released (ok : Balanced r s) (d : Loss)
    (lost : s.journal i = some (.discarded d)) :
    Balanced r { s with released := s.released.insert i, occupied := s.occupied.erase i } := by
  refine ⟨fun j => ?_, Nat.le_trans List.length_erase_le ok.fits, ok.ledger⟩
  have h := ok.atIndex j
  by_cases eq : j = i
  · subst j
    by_cases old : i ∈ s.released <;> simp [aligned, lost, old, List.insert] at h ⊢ <;>
      simp [h] <;> exact h.2.2.2.2.2.2
  · simpa [aligned, eq, List.count_erase_of_ne eq] using h

private theorem invoked (ok : Balanced r s) (p : s.pending i = some t)
    (ready : ¬(t.stage != .preparing && t.stage != .parked) = true) :
    Balanced r (invoke r s i t) := by
  refine ⟨fun j => ?_, ok.fits, fun j => ?_⟩
  · have h := ok.atIndex j
    by_cases eq : j = i
    · subst j
      simpa [aligned, invoke, hold, p] using h
    · simpa [aligned, invoke, hold, eq] using h
  · by_cases eq : j = i
    · subst j
      have h := ok.ledger i
      have taken := (live ok p).2.2.1
      have ctrl := h.2
      have log := h.1
      simp only [logFits, taken] at log
      simp only [stageFits, p] at ctrl
      simp only [recorded, invoke, hold, beq_self_eq_true, ↓reduceIte, logFits, taken,
        List.length_append, List.length_cons, List.length_nil, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, stageFits]
      refine ⟨⟨?_, by rw [← log.2]⟩, ?_⟩ <;>
        cases a : t.stage <;> simp only [a] at ctrl <;> simp [a] at ready ⊢ <;> omega
    · simpa [recorded, invoke, hold, eq] using ok.ledger j

private theorem balance_step (ok : Balanced r s) (a : Input) :
    Balanced r (applyInput r s a) := by
  rcases a with ⟨e, w, v⟩
  cases e with
  | receiveFrame => exact taken ok ..
  | close => simp only [applyInput, step]; split <;> exact ⟨ok.atIndex, ok.fits, ok.ledger⟩
  | reverseDone =>
    simp only [applyInput, step]
    split <;> exact ⟨ok.atIndex, ok.fits, ok.ledger⟩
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
        · exact invoked ok p (by assumption)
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

/-- Both capacities, the journal, and every attempt history survive a worker action. -/
theorem conserve_step (ok : Conserved r s) (a : Input) :
    Conserved r (applyInput r s a) :=
  ⟨balance_step ok.toBalanced a,
    (step_invariant r s a.wall a.reverse a.event).capacity ok.retention⟩

private theorem initial (r : Route) : Conserved r {} :=
  ⟨⟨by simp [aligned], Nat.zero_le _, by simp [recorded, logFits, stageFits]⟩, Nat.zero_le _⟩

/-- From activation, total capacity and coverage hold even with arbitrary release delays. -/
theorem conservation (r : Route) (xs : List Input) : Conserved r (run r xs) := by
  suffices ∀ s, Conserved r s → Conserved r (xs.foldl (applyInput r) s) from this {} (initial r)
  induction xs with
  | nil => exact fun _ ok => ok
  | cons a _ ih => exact fun _ ok => ih _ (conserve_step ok a)

/-- Every reachable forwarded entry satisfies `faithfulUnder r.semantics r` for the same route,
preserving egress metadata meaning and protection context and suppressing any protection claim
when a covered input changed. -/
theorem reachable_forwarded_faithfulUnder (r : Route) (xs : List Input) (j : Nat)
    (x : Transfer) (fwd : (run r xs).journal j = some (.forwarded x)) :
    faithfulUnder r.semantics r x.frame x = true ∧
    r.semantics.decodeEgress r.outputLayout x.metadata =
      some (x.frame.meaning, x.frame.protection) ∧
    (r.semantics.coveredInputChanged x.frame.layout x.frame.metadata.raw
        r.outputLayout x.metadata = true → x.claimed = false) := by
  have h := (conservation r xs).atIndex j
  unfold aligned at h
  rw [fwd] at h
  have hfu : faithfulUnder r.semantics r x.frame x = true := h.2.2.2.2.2.2
  refine ⟨hfu, ?_, ?_⟩
  · have hw : witnessedUnder r.semantics r x = true := by
      simp [faithfulUnder] at hfu; exact hfu.1.1.1.1.2
    simp only [witnessedUnder, Bool.and_eq_true, conversionSound, beq_iff_eq] at hw
    exact hw.2
  · intro hchg
    simp [faithfulUnder, hchg] at hfu
    exact hfu.1.1.2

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
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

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

/-! ## Issuer-local generation history (`dsn~up-attributes-id~3`)

This is the allocation-key abstraction for a single preserved issuer history. Sending and
generation are separate. The proof includes failed and skipped reverse handoffs. -/

/-- Actual reserved keys extracted from the original journal, irrespective of outcome. -/
def reservedKeys (s : State) : List ReplyKey :=
  (List.range s.next).filterMap fun i =>
    match s.journal i with
    | some (.discarded d) => (d.rpc.bind Report.generated).map ErrorReply.fresh
    | _ => none

/-- An unreserved request can generate a reply even without a route to send it on. -/
def unreservedKey (e : UnreservedEvent) : Option ReplyKey :=
  match e.generation with
  | some (.generated a) => some a.fresh
  | _ => none

/-- All successful generations, without deduplication or filtering on handoff success. -/
def generatedKeys (st : Streamer) : List ReplyKey :=
  st.unreservedLog.filterMap unreservedKey ++ st.routes.flatMap fun x => reservedKeys x.2

/-- Inductive issuer invariant. Missing generations may leave gaps in either namespace. -/
structure Issuer (st : Streamer) : Prop where
  /-- One journal per locked identity. -/
  ids : (routeIds st).Nodup
  /-- Route conservation binds every reserved generation to its own occurrence. -/
  routes : ∀ x ∈ st.routes, Conserved x.1 x.2
  /-- The global log uses the exact ordinal, including after counter saturation. -/
  globalKeys : (st.unreservedLog.filterMap unreservedKey).Sublist
    ((List.range st.unreservedOrdinal).map ReplyKey.unreserved)

private theorem subkeys {f : Nat → Option ReplyKey} {g : Nat → ReplyKey}
    (key : ∀ i a, f i = some a → a = g i) (xs : List Nat) :
    (xs.filterMap f).Sublist (xs.map g) := by
  induction xs with
  | nil => exact .slnil
  | cons i xs ih =>
    cases h : f i with
    | none => simpa [h] using List.Sublist.cons (g i) ih
    | some a => simpa [h, key i a h] using List.Sublist.cons_cons (g i) ih

private theorem reserved_sublist (ok : Conserved r s) :
    (reservedKeys s).Sublist ((List.range s.next).map (.reserved r.id)) := by
  apply subkeys
  intro i a h
  have align := ok.atIndex i
  unfold aligned at align
  cases e : s.journal i with
  | none => simp [e] at h
  | some x =>
    cases x with
    | forwarded => simp [e] at h
    | discarded d =>
      rw [e] at align
      simp only [e] at h
      cases hb : d.rpc.bind Report.generated with
      | none => rw [hb] at h; contradiction
      | some b =>
        rw [hb] at h
        cases h
        exact align.2.2.2.2.2.2 b hb

private theorem in_reserved (ok : Conserved r s) (k : ReplyKey) (h : k ∈ reservedKeys s) :
    ∃ i, k = .reserved r.id i := by
  obtain ⟨i, _, e⟩ := List.mem_map.mp ((reserved_sublist ok).subset h)
  exact ⟨i, e.symm⟩

/-- Distinct generated replies have distinct keys across all routes and the unreserved log. -/
theorem generated_keys_unique {st : Streamer} (ok : Issuer st) :
    (generatedKeys st).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Nodup.sublist ok.globalKeys ?_, ?_, ?_⟩
  · simpa [List.Nodup, List.pairwise_map] using
      (List.nodup_range (n := st.unreservedOrdinal))
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro x hx
      apply List.Nodup.sublist (reserved_sublist (ok.routes x hx))
      simpa [List.Nodup, List.pairwise_map] using (List.nodup_range (n := x.2.next))
    · have ids := List.pairwise_map.mp ok.ids
      refine ids.imp_of_mem ?_
      intro x y hx hy ne k hk j hj
      obtain ⟨_, rfl⟩ := in_reserved (ok.routes x hx) k hk
      obtain ⟨_, rfl⟩ := in_reserved (ok.routes y hy) j hj
      simp [ne]
  · intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (ok.globalKeys.subset ha)
    obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, rfl⟩ := in_reserved (ok.routes x hx) b hb
    simp

/-- Successful activation establishes an empty, unique issuer history. -/
theorem issuer_activation {routes : List Route} {st : Streamer} (h : activate routes = some st) :
    Issuer st := by
  unfold activate at h
  split at h
  · rename_i unique
    cases h
    constructor
    · simpa [routeIds, Function.comp_def] using unique
    · intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact initial a
    · exact .slnil
  · contradiction

private theorem issuer_map {st : Streamer} (ok : Issuer st)
    (next : Route × State → Route × State)
    (same : ∀ x, (next x).1 = x.1)
    (preserved : ∀ x, Conserved x.1 x.2 → Conserved (next x).1 (next x).2) :
    Issuer { st with routes := st.routes.map next } := by
  refine ⟨?_, ?_, ok.globalKeys⟩
  · simpa [routeIds, Function.comp_def, same] using ok.ids
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact preserved a (ok.routes a ha)

/-- Arbitrary worker actions on a locked route preserve issuer separation. -/
theorem issuer_worker {st : Streamer} (ok : Issuer st) (id : Nat) (a : Input) :
    Issuer { st with routes := st.routes.map fun x =>
      if x.1.id == id then (x.1, applyInput x.1 x.2 a) else x } := by
  apply issuer_map ok
  · intro x; split <;> rfl
  · intro x h; split
    · exact conserve_step h a
    · exact h

/-- Every ingress action preserves issuer history, including unsuccessful generation. -/
theorem issuer_ingest {st : Streamer} (ok : Issuer st) (f : Frame) (c : Capacity)
    (w : Option Nat) (who : CounterOwner) (v : Reverse) :
    Issuer (ingest st f c w who v) := by
  unfold ingest
  split
  · simp only [ok.ids, ↓reduceIte]
    apply issuer_map ok
    · intro x; split <;> rfl
    · intro x h; split
      · exact conserve_step h ⟨.receiveFrame (.message f) c who, w, v⟩
      · exact h
  · refine ⟨ok.ids, ok.routes, ?_⟩
    simp only [List.filterMap_append, List.range_succ, List.map_append]
    apply ok.globalKeys.append
    unfold unreservedEvent
    split
    · unfold attemptUnreservedError
      split
      · cases f.sink <;> simp [unreservedKey]
      · simp [unreservedKey]
    · simp [unreservedKey]

/-! ## Ownership and attempt effects (`req~up-streamer-carrier-one-payload-copy~2`) -/

/-- Parked tickets and outstanding retries each own exactly one charged reservation.
This applies after arbitrary interleavings with other occurrences. -/
theorem retry_charged (ok : Conserved r s) (p : s.pending i = some t)
    (held : t.stage = .parked ∨ t.stage = .invoked ∧ 1 < (s.tx i).length) :
    s.owners.count i = 1 ∧ s.owners.length ≤ r.slots ∧ hasRoom r s i = true := by
  have h := (ok.ledger i).2
  have counted : s.owners.count i = 1 := by
    rcases held with hp | ⟨hi, enough⟩
    · simp only [stageFits, p, hp] at h
      exact h.1
    · simp only [stageFits, p, hi] at h
      exact h.2.2.2 enough
  have mem : i ∈ s.owners := List.count_pos_iff.mp (by omega)
  exact ⟨counted, ok.retention, by simp [hasRoom, mem]⟩

/-- Terminal owners release the retention reservation even before discard storage release. -/
theorem terminal_frees (ok : Conserved r s) {x : Final} (done : s.journal i = some x) :
    i ∉ s.owners ∧ s.activeSlot i = none := by
  have a := ok.atIndex i
  have p : s.pending i = none := by
    cases x <;> simp [aligned, done] at a <;> exact a.2.1
  have h := (ok.ledger i).2
  simp [stageFits, p] at h
  exact ⟨List.count_eq_zero.mp h, by simp [State.activeSlot, p]⟩

/-- Remaining fuel exactly budgets the remaining start-return pairs on a reachable parked
ticket, including one deferred first send when there is no retry allowance. -/
theorem parked_drain (ok : Conserved r s) (p : s.pending i = some t)
    (park : t.stage = .parked) (xs : List (Option Nat × Return)) (enough : t.fuel ≤ xs.length) :
    (service r i s xs).pending i = none := by
  have h := (ok.ledger i).2
  simp only [stageFits, p, park] at h
  exact drain_with_fuel r i s xs (live ok.toBalanced p).1 t.frame t.fuel t.carrier
    (by rw [p, ← park]) h.2.2 enough

private theorem sum_cost (r : Route) (i : Nat) (f : Frame) (ns : List Nat) :
    ((ns.map (attempt r i f)).map Attempt.copies).sum =
      if r.egress == .slot && f.payload != .absent then ns.length else 0 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    cases a : r.egress <;> by_cases b : f.payload = .absent <;> simp [a, b, attempt, Nat.add_comm]

/-- The actual accumulated cost is zero before submit and on byte egress, and never exceeds
the finite hop bound, even after terminal settlement or loss of acknowledgments. -/
theorem actual_copy_bound (ok : Conserved r s) (i : Nat) :
    (s.tx i).length ≤ r.retries + 1 ∧ s.copies i ≤ (s.tx i).length ∧
    s.copies i ≤ 1 + r.retries ∧
    (s.tx i = [] → s.copies i = 0) ∧ (r.egress = .bytes → s.copies i = 0) := by
  have h := (ok.ledger i).1
  unfold logFits at h
  have bound := h.1
  cases hf : s.taken i with
  | none =>
    rw [hf] at h
    have empty : s.tx i = [] := h.2
    simp [State.copies, empty]
  | some f =>
    rw [hf] at h
    have cost : s.copies i =
        if r.egress == .slot && f.payload != .absent then (s.tx i).length else 0 := by
      unfold State.copies
      conv => lhs; rw [h.2]
      rw [sum_cost, List.length_range]
    refine ⟨bound, ?_, ?_, ?_, ?_⟩
    · rw [cost]; split <;> omega
    · rw [cost]; split <;> omega
    · intro e; simp [State.copies, e]
    · intro e; simp [cost, e]

/-- Every actual slot submit uses the original frame and the fresh attempt index. No two
different attempts of the occurrence can refill the same transmit loan. -/
theorem exact_slot_attempt (ok : Conserved r s) {f : Frame} (input : s.taken i = some f)
    (slot : r.egress = .slot) (n : Nat) (hn : n < (s.tx i).length) :
    (s.tx i)[n] = ⟨some (r.id, i, n), if f.payload == .absent then 0 else 1⟩ := by
  have h := (ok.ledger i).1
  simp only [logFits, input] at h
  have he := congrArg (fun xs => xs[n]?) h.2
  simpa [List.getElem?_eq_getElem hn, hn, attempt, slot] using he

/-- A start appends exactly one observed attempt after the gate and wall sample both pass.
No invocation is inferred from a planned transfer descriptor. -/
theorem submit_effect (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (rev : Reverse) (p : s.pending i = some t) (idle : t.stage ≠ .invoked) :
    let u := step r s w rev (.start i)
    match routeRefusal r s.gate.isSome w t.frame with
    | some _ => u.tx i = s.tx i
    | none =>
      u.tx i = s.tx i ++ [attempt r i t.frame (s.tx i).length] ∧
      u.activeSlot i = (attempt r i t.frame (s.tx i).length).slot ∧
      s.gate = none ∧ expiry t.frame w = none := by
  have start : (t.stage != .preparing && t.stage != .parked) = false := by
    cases e : t.stage <;> simp [e] at idle ⊢
  simp only [step, p, Option.elim, submit, start, Bool.false_eq_true, ↓reduceIte]
  cases e : routeRefusal r s.gate.isSome w t.frame with
  | some why =>
    cases j : s.journal i <;> simp [drop, p, account, settle, j]
  | none =>
    have e0 : refusal r s.gate.isSome w t.frame = none :=
      routeRefusal_refines r s.gate.isSome w t.frame e
    have facts : s.gate = none ∧ expiry t.frame w = none := by
      cases h : expiry t.frame w <;> cases g : s.gate <;> simp [refusal, h, g] at e0 ⊢
    simp [invoke, hold, State.activeSlot, facts, List.getLast?_append]


private theorem failed_consumes (ok : Conserved r s) (p : s.pending i = some t)
    (w : Option Nat) (c : UCode) (rev : Reverse) :
    let u := onFailure r s i t w c rev
    u.activeSlot i = none ∧ u.tx i = s.tx i := by
  have fresh := (live ok.toBalanced p).1
  unfold onFailure
  dsimp only
  split
  · simp [drop, p, account, settle, fresh, State.activeSlot]
  · rename_i h
    unfold postFailure at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    have room := ((retain_iff ..).mp h).2.1
    simp [park, room, enqueue, hold, State.activeSlot]

/-- Every completion consumes its loan without charging another payload copy. Even a lost
acknowledgment keeps the observed attempt history for subsequent refills. -/
theorem return_consumes (ok : Conserved r s) (p : s.pending i = some t)
    (inv : t.stage = .invoked) (w : Option Nat) (result : Return) (rev : Reverse) :
    let u := step r s w rev (.finish i result)
    u.activeSlot i = none ∧ u.tx i = s.tx i := by
  have fresh := (live ok.toBalanced p).1
  simp only [step, p, Option.elim, returned, inv, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  cases result with
  | success =>
    dsimp only
    split <;> simp [State.activeSlot, drop, p, account, settle, fresh]
  | failure c => exact failed_consumes ok p w c rev
  | ackLost =>
    have sent : Conserved r { s with physical := s.physical ++ [i] } :=
      ⟨⟨ok.atIndex, ok.fits, ok.ledger⟩, ok.retention⟩
    exact failed_consumes sent p w .unknown rev

/-- The exact first stock of fuel rules out even one copy before a deferred first send. -/
theorem deferred_zero (ok : Conserved r s) (p : s.pending i = some t)
    (park : t.stage = .parked) (initialFuel : t.fuel = r.retries + 1) :
    s.tx i = [] ∧ s.copies i = 0 ∧ s.activeSlot i = none := by
  have h := (ok.ledger i).2
  simp only [stageFits, p, park, initialFuel] at h
  have empty : s.tx i = [] := List.length_eq_zero_iff.mp (by omega)
  simp [empty, State.copies, State.activeSlot, p, park]

end UPProtocol.Execution.Streamer
