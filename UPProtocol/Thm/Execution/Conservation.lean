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
    s.attemptsLog.count i = calls d.rpc

/-- Resource capacity covers live work and unreleased discards together. -/
structure Conserved (r : Route) (s : State) : Prop where
  /-- Every index agrees with the observations. -/
  atIndex : ∀ i, aligned r s i
  /-- Total occupancy is bounded independently of the parked FIFO. -/
  fits : s.occupied.length ≤ r.capacity

variable {r : Route} {s : State} {i : Nat} {t : Ticket}

private theorem live (ok : Conserved r s) (p : s.pending i = some t) :
    s.journal i = none ∧ i < s.next ∧ s.taken i = some t.frame ∧
    faithfulUnder r.semantics r t.frame t.carrier = true := by
  have h := ok.atIndex i
  unfold aligned at h
  cases e : s.journal i with
  | none => simp [e, p] at h; exact ⟨rfl, h.1, h.2.1.symm, h.2.2.1⟩
  | some x => cases x <;> simp [e, p] at h

private theorem fresh (ok : Conserved r s) :
    s.journal s.next = none ∧ s.primitive.count s.next = 0 ∧
    s.attemptsLog.count s.next = 0 ∧ s.occupied.count s.next = 0 ∧ s.next ∉ s.released := by
  have h := ok.atIndex s.next
  unfold aligned at h
  cases e : s.journal s.next with
  | none => simp [e] at h; exact ⟨rfl, h.2.2.2⟩
  | some x => cases x <;> simp [e] at h

private theorem replace (ok : Conserved r s) (p : s.pending i = some t)
    (u : Ticket) (same : u.frame = t.frame) (sameC : u.carrier = t.carrier) :
    Conserved r (hold s i u) := by
  refine ⟨fun j => ?_, ok.fits⟩
  have h := ok.atIndex j
  by_cases eq : j = i
  · subst j
    obtain ⟨free, lt, input, hf⟩ := live ok p
    simp [aligned, hold, free, lt, input, same, sameC, hf, p] at h ⊢
    exact h
  · simpa [aligned, hold, eq] using h

private theorem other_take (r : Route) (s : State) (f : Option Frame) (j : Nat) (ne : j ≠ s.next)
    (h : aligned r s j) : aligned r (takeSlot s f) j := by
  have eq : j < s.next + 1 ↔ j < s.next := by omega
  simpa [aligned, takeSlot, eq, ne, List.count_cons, Ne.symm ne] using h

private theorem charge_slot (ok : Conserved r s) (room : s.occupied.length < r.capacity)
    (u : Ticket) (hf : faithfulUnder r.semantics r u.frame u.carrier = true) :
    Conserved r (hold (takeSlot s (some u.frame)) s.next u) := by
  refine ⟨fun j => ?_, by simp [hold, takeSlot]; omega⟩
  by_cases eq : j = s.next
  · subst j
    obtain ⟨a,b,c,d,e⟩ := fresh ok
    simp [aligned, hold, takeSlot, a,b,c,d,e,hf]
  · simpa [aligned, hold, eq] using other_take r s (some u.frame) j eq (ok.atIndex j)

private theorem increment (xs : List Nat) (flag : Bool) {j : Nat} (ne : j ≠ i) :
    (if flag then i :: xs else xs).count j = xs.count j := by
  cases flag <;> simp [Ne.symm ne]

private theorem account_at (s : State) (r : Route) (i : Nat) (f : Option Frame)
    (why : Cause) (who : CounterOwner) (v : Reverse)
    (free : s.journal i = none) (lt : i < s.next) (input : s.taken i = f)
    (prim : s.primitive.count i = 0) (sent : s.attemptsLog.count i = 0)
    (paid : s.occupied.count i = 1) (held : i ∉ s.released)
    (rest : ∀ j, j ≠ i → aligned r s j) (fits : s.occupied.length ≤ r.capacity) :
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
  obtain ⟨free, lt, input, _⟩ := live ok p
  have h := ok.atIndex i
  simp [aligned, free, lt, p, input] at h
  exact account_at s r i _ c who v free lt input h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    (fun j _ => ok.atIndex j) ok.fits

private theorem dropped (ok : Conserved r s) (n : Nat) (c : Cause) (v : Reverse) :
    Conserved r (drop r s n c v) := by
  unfold drop
  split
  · exact ok
  · exact loss ok (by assumption) c .worker v

private theorem moved (ok : Conserved r s) (p : s.pending i = some t) (x : Transfer)
    (same : x.frame = t.frame) (wit : faithfulUnder r.semantics r x.frame x = true) :
    Conserved r (settle s i (.forwarded x)) := by
  obtain ⟨free, lt, input, _⟩ := live ok p
  refine ⟨fun j => ?_, ?_⟩
  · have h := ok.atIndex j
    by_cases eq : j = i
    · subst j
      have wit' : faithfulUnder r.semantics r t.frame x = true := same ▸ wit
      simp [aligned, settle, free, lt, p, input, same, wit'] at h ⊢
      simp [h]
    · simpa [aligned, settle, free, eq, List.count_erase_of_ne eq] using h
  · simp [settle, free]
    exact Nat.le_trans List.length_erase_le ok.fits

private theorem parked (ok : Conserved r s) (p : s.pending i = some t) (n : Nat)
    (w : Option Nat) (v : Reverse) :
    Conserved r (park r s i { t with fuel := n } w v) := by
  have kept := replace ok p ⟨t.frame, n, .parked, t.carrier⟩ rfl rfl
  unfold park
  split
  · exact ⟨kept.atIndex, kept.fits⟩
  · split
    · rename_i x _ _ _
      have old := dropped kept x (victimCause (hold s i ⟨t.frame, n, .parked, t.carrier⟩) x w) v
      exact ⟨old.atIndex, old.fits⟩
    · exact loss ok p _ _ _

private theorem transfer_faithful_of_limits (r : Route) (f : Frame) (ok : limits r f = none) :
    faithfulUnder r.semantics r f (transfer r f) = true := by
  have hmeta :
      (f.metadata.reusable = true → reuseSound r.semantics r f = true) ∧
      (f.metadata.reusable = false →
        ∃ out, f.metadata.conversion = some out ∧ conversionSound r.semantics r f out = true) := by
    unfold limits limitsUnder at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · split at ok
        · rename_i hsrc henv hreu
          split at ok
          · cases ok
          · rename_i hs
            exact ⟨fun _ => by simpa using hs, fun h => by simp [h] at hreu⟩
        · rename_i hsrc henv hreu
          cases hc : f.metadata.conversion with
          | none => simp [hc] at ok
          | some out =>
            simp only [hc] at ok
            split at ok
            · cases ok
            · rename_i hs
              exact ⟨fun h => by simp [h] at hreu, fun _ => ⟨out, rfl, by simpa using hs⟩⟩
  cases hr : f.metadata.reusable with
  | true =>
    have hs := hmeta.1 hr
    have hnot : r.semantics.coveredInputChanged f.layout f.metadata.raw
        r.outputLayout f.metadata.raw = false := by
      simp [reuseSound] at hs; exact hs.2
    simp [faithfulUnder, witnessedUnder, transfer, transferUnder, hr, hs, hnot]
  | false =>
    obtain ⟨out, hc, hs⟩ := hmeta.2 hr
    by_cases hchg :
        r.semantics.coveredInputChanged f.layout f.metadata.raw r.outputLayout out = true
    · simp [faithfulUnder, witnessedUnder, transfer, transferUnder, hr, hc, hs, hchg]
    · have hchgF :
          r.semantics.coveredInputChanged f.layout f.metadata.raw r.outputLayout out = false :=
        Bool.eq_false_iff.mpr hchg
      simp [faithfulUnder, witnessedUnder, transfer, transferUnder, hr, hc, hs, hchgF]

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
      · exact fun j ne => other_take r _ _ _ ne (ok.atIndex j)
      · simp [takeSlot]; omega
    | message f =>
      dsimp only
      cases href : refusal r s.gate.isSome w f with
      | some why =>
        obtain ⟨a,b,d,e,g⟩ := fresh ok
        apply account_at (takeSlot s (some f)) r s.next (some f) why who v a (Nat.lt_succ_self _)
        · simp [takeSlot]
        · exact b
        · exact d
        · simp [takeSlot, e]
        · exact g
        · exact fun j ne => other_take r _ _ _ ne (ok.atIndex j)
        · simp [takeSlot]; omega
      | none =>
        have hlim : limits r f = none := by
          unfold refusal at href
          cases he : expiry f w with
          | some _ => simp [he] at href
          | none =>
            simp only [he] at href
            cases hg : s.gate.isSome <;> simp [hg] at href
            exact href
        have hf : faithfulUnder r.semantics r f (transfer r f) = true :=
          transfer_faithful_of_limits r f hlim
        let u : Ticket := ⟨f, r.retries, .preparing, transfer r f⟩
        let a := hold (takeSlot s (some f)) s.next u
        have good : Conserved r a := charge_slot ok room.2 u hf
        have held : a.pending s.next = some u := by simp [a, hold]
        dsimp only
        split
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
      · rename_i hfu
        have hfr : t.carrier.frame = t.frame := by
          simp [faithfulUnder] at hfu; exact hfu.1.1.1.1.1.1.1.1.1.1
        exact moved sent p t.carrier hfr (by simpa [hfr] using hfu)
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
              else t.fuel, .invoked, t.carrier⟩ rfl rfl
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

/-- Every reachable forwarded entry satisfies `faithfulUnder r.semantics r` for the same route,
preserving egress metadata meaning and protection context and suppressing any protection claim
when a covered input changed (`E04` / `B10` / `ODD-B-B02`). -/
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
    unfold witnessedUnder at hw
    cases hreu : x.frame.metadata.reusable with
    | true =>
      simp only [hreu, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hw
      rw [hw.1]
      have hrs := hw.2
      simp [reuseSound] at hrs
      exact hrs.1
    | false =>
      simp only [hreu, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw
      have hcs := hw.2
      simp [conversionSound] at hcs
      exact hcs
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
