import UPProtocol.Spec.Execution.Streamer

/-!
# Bounded scheduled retry and route containment

## Main theorems
 `scheduled_drain` uses actual start and return transitions. A shared pass reserves each route's
work even when the other route has exhausted its allowance.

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

/-- Eligible transient failure with room and fuel requires retention. -/
theorem retain_required (r : Route) (c : UCode) (n : Nat)
    (transient : c ∈ r.transient) (eligible : c ∈ r.eligible) :
    failed r c true (n + 1) = .retain := by
  simp [failed]
  grind

/-- Only an eligible transient failure with fuel and space can be reparked. -/
theorem retain_iff (r : Route) (c : UCode) (room : Bool) (n : Nat) :
    failed r c room n = .retain ↔
    c ∈ r.transient ∧ room = true ∧ c ∈ r.eligible ∧ 0 < n := by
  cases room <;> simp [failed, and_assoc] <;> grind

/-- Exhaustion and ineligibility both release to send-failure accounting. -/
theorem retry_stop (r : Route) (c : UCode) (n : Nat) (room : Bool) :
    failed r c room 0 = .refuse (.failed c) ∧
    (c ∉ r.eligible → failed r c room n = .refuse (.failed c)) := by
  simp [failed]
  grind

/-- Retention alone ended retry. The underlying failure survives for diagnostics. -/
theorem retention_only (r : Route) (c : UCode) (n : Nat) (room : Bool) :
    failed r c room n = .refuse (.retentionFull c) ↔
      c ∈ r.transient ∧ c ∈ r.eligible ∧ 0 < n ∧ room = false := by
  cases room <;> simp [failed, and_assoc] <;> grind

/-- Only actual message expiry can yield the deadline code. In particular,
`UCode.deadlineExceeded` reported by a transport is an operation timeout. -/
theorem deadline_iff_expired (why : Cause) :
    code why = .deadlineExceeded ↔ why = .expired := by
  cases why <;> simp [code]
  case failed status => cases status <;> decide

/-- On every terminal failed return, the deadline code is equivalent to the actual expiry
test at disposition, independently of the operation status, gate or retention policy. -/
theorem failure_deadline_iff (r : Route) (closed : Bool) (t : Ticket) (wall : Option Nat)
    (status : UCode) (room : Bool) (why : Cause)
    (stop : postFailure r closed t wall status room = .refuse why) :
    code why = .deadlineExceeded ↔ expiry t.frame wall = some .expired := by
  rw [deadline_iff_expired]
  unfold postFailure failed at stop
  split at stop <;> simp_all <;> grind

/-- The actual failed return binds every concurrent reason to the same worker loss.
The journal retains the observations even when another cause determines the RPC code
(`dsn~dispatcher-selected-cause~2`, `dsn~dispatcher-loss-cause-reported~2`). -/
theorem failure_reasons_recorded (r : Route) (s : State) (i : Nat) (t : Ticket)
    (wall : Option Nat) (v : Reverse) (status : UCode) (why : Cause)
    (pending : s.pending i = some t) (invoked : t.stage = .invoked)
    (free : s.journal i = none)
    (stop : postFailure r s.gate.isSome t wall status (hasRoom r s i) = .refuse why) :
    let u := step r s wall v (.finish i (.failure status))
    ∃ loss d, u.journal i = some (.discarded loss) ∧ loss.cause = why ∧
      loss.counted = .worker ∧ loss.failure = some d ∧ d.status = status ∧
      (d.terminal = true ↔ status ∉ r.transient) ∧
      (d.ineligible = true ↔ status ∉ r.eligible) ∧
      (d.boundReached = true ↔ t.fuel = 0) ∧
      (d.noRoom = true ↔ hasRoom r s i = false) ∧ d.gateClosed = s.gate.isSome := by
  simp [step, pending, returned, invoked, onFailure, stop, drop, account, free, settle]
  grind

/-- `Return.failureStatus` aligns `.ackLost` with `UPProtocol.Transport.Signal.code .ackLost`
(`.unknown`, never `.unavailable`), preserves `.failure c`, and returns `none` for `.success`. -/
theorem return_failureStatus_spec (a : Return) :
    (a = .ackLost → a.failureStatus = some .unknown ∧ a.failureStatus ≠ some .unavailable) ∧
    (∀ c, a = .failure c → a.failureStatus = some c) ∧
    (a = .success → a.failureStatus = none) := by
  cases a <;> simp [Return.failureStatus]

/-- Without explicit duplicate-tolerant opt-in (`.unknown` listed in both `r.transient` and
`r.eligible`), a lost acknowledgment never retains for blind retry: it records the possible
physical exposure once, terminates the ticket with `FailureDetail.status = .unknown` (never
`.unavailable`), and renders any subsequent start/finish retry attempt on that ordinal inert. -/
theorem ackLost_not_retried_without_opt_in (r : Route) (s : State) (i : Nat) (t : Ticket)
    (wall : Option Nat) (v : Reverse)
    (pending : s.pending i = some t) (invoked : t.stage = .invoked) (free : s.journal i = none)
    (noOptIn : UCode.unknown ∉ r.transient ∨ UCode.unknown ∉ r.eligible) :
    let u := step r s wall v (.finish i .ackLost)
    u.pending i = none ∧ u.physical = s.physical ++ [i] ∧
      (∃ loss d, u.journal i = some (.discarded loss) ∧ loss.counted = .worker ∧
        loss.failure = some d ∧ d.status = .unknown ∧ d.status ≠ .unavailable ∧
        (d.terminal = true ∨ d.ineligible = true)) ∧
      (∀ w2 v2 w3 v3 a2,
        step r (step r u w2 v2 (.start i)) w3 v3 (.finish i a2) = u) := by
  have hFail : failed r .unknown (hasRoom r s i) t.fuel = .refuse (.failed .unknown) := by
    have hnot : (r.transient.any (fun x => decide (x = .unknown)) &&
        r.eligible.any (fun x => decide (x = .unknown))) = false := by
      rcases noOptIn with hnt | hne
      · have : r.transient.any (fun x => decide (x = .unknown)) = false := by
          simp [List.any_eq_false]
          intro x hx hEq
          exact hnt (hEq ▸ hx)
        simp [this]
      · have : r.eligible.any (fun x => decide (x = .unknown)) = false := by
          simp [List.any_eq_false]
          intro x hx hEq
          exact hne (hEq ▸ hx)
        simp [this]
    simp [failed, hnot]
  have hStop : ∃ why, postFailure r s.gate.isSome t wall .unknown (hasRoom r s i) = .refuse why := by
    unfold postFailure
    cases hExp : expiry t.frame wall with
    | some why => exact ⟨why, rfl⟩
    | none =>
      cases hGate : s.gate.isSome with
      | true => exact ⟨.gatedFailed .unknown, rfl⟩
      | false => exact ⟨.failed .unknown, hFail⟩
  obtain ⟨why, hWhy⟩ := hStop
  have hRoomEq : hasRoom r { s with physical := s.physical ++ [i] } i = hasRoom r s i := rfl
  have hStep : step r s wall v (.finish i .ackLost) =
      drop r { s with physical := s.physical ++ [i] } i why v
        (some { status := .unknown
                terminal := !r.transient.any (fun x => decide (x = .unknown))
                ineligible := !r.eligible.any (fun x => decide (x = .unknown))
                boundReached := t.fuel == 0
                noRoom := !hasRoom r s i
                gateClosed := s.gate.isSome }) := by
    simp [step, pending, returned, invoked, onFailure, hRoomEq, hWhy]
  have hPending : (step r s wall v (.finish i .ackLost)).pending i = none := by
    rw [hStep]
    simp [drop, pending, account, settle, free]
  have hPhys : (step r s wall v (.finish i .ackLost)).physical = s.physical ++ [i] := by
    rw [hStep]
    simp [drop, pending, account, settle, free]
  refine ⟨hPending, hPhys, ?_, ?_⟩
  · rw [hStep]
    simp only [drop, pending, account, settle, free, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, Option.some.injEq, Final.discarded.injEq]
    refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro h
      cases h
    · rcases noOptIn with hnt | hne
      · left
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        intro x hx hEq
        exact hnt (hEq ▸ hx)
      · right
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        intro x hx hEq
        exact hne (hEq ▸ hx)
  · intro w2 v2 w3 v3 a2
    have hStart : ∀ x : State, x.pending i = none → step r x w2 v2 (.start i) = x :=
      fun x hx => by simp [step, hx]
    have hFin : ∀ x : State, x.pending i = none → step r x w3 v3 (.finish i a2) = x :=
      fun x hx => by simp [step, hx]
    rw [hStart _ hPending, hFin _ hPending]

/-- On an open, unexpired route without explicit `.unknown` opt-in, `.ackLost` discards as
`.failed .unknown` with RPC status `.unknown` (never `.unavailable`), `pending i = none`,
and exactly one recorded physical send for `i`. -/
theorem ackLost_open_discards_unknown (r : Route) (s : State) (i : Nat) (t : Ticket)
    (wall : Option Nat) (v : Reverse)
    (pending : s.pending i = some t) (invoked : t.stage = .invoked) (free : s.journal i = none)
    (valid : expiry t.frame wall = none) (enabled : s.gate = none)
    (noOptIn : UCode.unknown ∉ r.transient ∨ UCode.unknown ∉ r.eligible) :
    let u := step r s wall v (.finish i .ackLost)
    u.pending i = none ∧ u.physical = s.physical ++ [i] ∧
      ∃ loss d, u.journal i = some (.discarded loss) ∧ loss.cause = .failed .unknown ∧
        code loss.cause = .unknown ∧ loss.failure = some d ∧ d.status = .unknown := by
  have hnot : (r.transient.any (fun x => decide (x = .unknown)) &&
      r.eligible.any (fun x => decide (x = .unknown))) = false := by
    rcases noOptIn with hnt | hne
    · have : r.transient.any (fun x => decide (x = .unknown)) = false := by
        simp [List.any_eq_false]
        intro x hx hEq
        exact hnt (hEq ▸ hx)
      simp [this]
    · have : r.eligible.any (fun x => decide (x = .unknown)) = false := by
        simp [List.any_eq_false]
        intro x hx hEq
        exact hne (hEq ▸ hx)
      simp [this]
  have hPost : postFailure r s.gate.isSome t wall .unknown (hasRoom r s i) =
      .refuse (.failed .unknown) := by
    simp [postFailure, valid, enabled, failed, hnot]
  have hRoomEq : hasRoom r { s with physical := s.physical ++ [i] } i = hasRoom r s i := rfl
  simp [step, pending, returned, invoked, onFailure, hRoomEq, hPost, drop, account, settle, free,
    code]

/-- Under the default route policy (`transient = [.unavailable]`, `eligible = [.unavailable]`),
a lost acknowledgment never default-retries and never maps to `.unavailable`, even on an open
route with spare retention and positive retry fuel. -/
theorem ackLost_default_route_never_retries (rid : Nat) (src : Uri) (s : State) (i : Nat)
    (t : Ticket) (wall : Option Nat) (v : Reverse)
    (pending : s.pending i = some t) (invoked : t.stage = .invoked) (free : s.journal i = none) :
    let r : Route := { id := rid, source := src }
    let u := step r s wall v (.finish i .ackLost)
    u.pending i = none ∧ u.physical = s.physical ++ [i] ∧
      (∃ loss d, u.journal i = some (.discarded loss) ∧ loss.counted = .worker ∧
        loss.failure = some d ∧ d.status = .unknown ∧ d.status ≠ .unavailable ∧
        (d.terminal = true ∨ d.ineligible = true)) ∧
      (∀ w2 v2 w3 v3 a2,
        step r (step r u w2 v2 (.start i)) w3 v3 (.finish i a2) = u) := by
  apply ackLost_not_retried_without_opt_in { id := rid, source := src } s i t wall v pending
    invoked free
  left
  simp

/-- Retaining a ticket after `.ackLost` requires explicit duplicate-tolerant opt-in on both
`r.transient` and `r.eligible`, along with positive fuel, retention room, valid clock/TTL,
and an open route gate. -/
theorem ackLost_retains_only_with_explicit_opt_in (r : Route) (s : State) (i : Nat) (t : Ticket)
    (wall : Option Nat) (v : Reverse)
    (pending : s.pending i = some t) (invoked : t.stage = .invoked) (free : s.journal i = none)
    (kept : (step r s wall v (.finish i .ackLost)).pending i ≠ none) :
    UCode.unknown ∈ r.transient ∧ UCode.unknown ∈ r.eligible ∧ 0 < t.fuel ∧
      hasRoom r s i = true ∧ expiry t.frame wall = none ∧ s.gate = none := by
  have hStep : step r s wall v (.finish i .ackLost) =
      onFailure r { s with physical := s.physical ++ [i] } i t wall .unknown v := by
    simp [step, pending, returned, invoked]
  rw [hStep] at kept
  unfold onFailure at kept
  dsimp only at kept
  have hRoomEq : hasRoom r { s with physical := s.physical ++ [i] } i = hasRoom r s i := rfl
  rw [hRoomEq] at kept
  cases hp : postFailure r s.gate.isSome t wall .unknown (hasRoom r s i) with
  | refuse why =>
    rw [hp] at kept
    simp [drop, pending, account, settle, free] at kept
  | retain =>
    unfold postFailure at hp
    cases hExp : expiry t.frame wall with
    | some _ => simp [hExp] at hp
    | none =>
      simp only [hExp] at hp
      cases hGate : s.gate with
      | some _ => simp [hGate] at hp
      | none =>
        simp only [hGate, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨ht, hr, he, hf⟩ := (retain_iff r .unknown (hasRoom r s i) t.fuel).mp hp
        exact ⟨ht, he, hf, hr, rfl, rfl⟩

/-- An existing owner has capacity regardless of other activity. -/
theorem owner_reparks (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat)
    (c : UCode) (v : Reverse) (owner : i ∈ s.owners) (valid : expiry t.frame w = none)
    (enabled : s.gate = none) (transient : c ∈ r.transient) (eligible : c ∈ r.eligible)
    (fuel : 0 < t.fuel) :
    onFailure r s i t w c v = enqueue s i t := by
  have room : hasRoom r s i = true := by simp [hasRoom, owner]
  have keep := (retain_iff r c true _).mpr ⟨transient, rfl, eligible, fuel⟩
  simp only [onFailure, postFailure, valid, enabled, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, keep, park, room]

/-- Each reservation survives arbitrary interleavings on one worker. -/
theorem containment (r q : Route) (l k : Nat) (xs : List (Bool × Input)) (p : Pool)
    (left : p.spentLeft ≤ l) (right : p.spentRight ≤ k) :
    let t := xs.foldl (dispatch r q l k) p
    t.spentLeft ≤ l ∧ t.spentRight ≤ k ∧ t.spentLeft + t.spentRight ≤ l + k := by
  induction xs generalizing p with
  | nil => exact ⟨left, right, Nat.add_le_add left right⟩
  | cons a _ ih =>
    apply ih <;> unfold dispatch <;> (repeat' split) <;> (try dsimp only) <;> omega

/-- An enabled right action always runs even under maximal left contention. -/
theorem right_turn (r q : Route) (l k : Nat) (p : Pool) (x : Input)
    (left : p.spentLeft ≤ l) (room : p.spentRight < k) :
    let t := dispatch r q l k p (false, x)
    t.right = applyInput q p.right x ∧ t.spentRight = p.spentRight + 1 ∧ t.left = p.left := by
  simp [dispatch, show ¬p.spentLeft + p.spentRight ≥ l + k by omega, Nat.not_le.mpr room]

/-- One retry opportunity corresponds to one worker pass of two nonwaiting actions. -/
theorem pass_cost (r : Route) (s : State) (i : Nat) (w : Option Nat) (a : Return) :
    worker r s 2 [⟨.start i, w, {}⟩, ⟨.finish i a, w, {}⟩] =
      opportunity r s i w a := by rfl

/-- A new loss removes the open ticket. -/
private theorem account_empty (r : Route) (s : State) (i : Nat) (f : Option Frame)
    (why : Cause) (who : CounterOwner) (v : Reverse) (detail : Option FailureDetail)
    (h : s.journal i = none) :
    (account r s i f why who v detail).pending i = none := by
  simp [account, settle, h]

/-- A drop of an unsettled ordinal leaves it with no pending work. -/
private theorem drop_empty (r : Route) (s : State) (i : Nat) (why : Cause)
    (v : Reverse) (detail : Option FailureDetail) (h : s.journal i = none) :
    (drop r s i why v detail).pending i = none := by
  unfold drop
  split
  · assumption
  · exact account_empty _ _ _ _ _ _ _ _ h

/-- A service opportunity either finishes or leaves a strictly cheaper retained ticket. -/
def cheaper (s : State) (i n : Nat) : Prop :=
  s.pending i = none ∨
    ∃ f k c, s.pending i = some ⟨f, k, .parked, c⟩ ∧ k < n ∧ s.journal i = none ∧ 0 < k

/-- A refused ticket satisfies the terminal branch of the decrease measure. -/
private theorem refused (r : Route) (s : State) (i n : Nat) (why : Cause) (v : Reverse)
    (detail : Option FailureDetail) (free : s.journal i = none) :
    cheaper (drop r s i why v detail) i n :=
  Or.inl (drop_empty r s i why v detail free)

/-- Every failed retry ends or retains strictly less fuel. -/
private theorem failure_cheaper (r : Route) (s : State) (i n : Nat) (f : Frame) (x : Transfer)
    (w : Option Nat) (c : UCode) (free : s.journal i = none) :
    cheaper (onFailure r s i ⟨f, n - 1, .invoked, x⟩ w c {}) i n := by
  unfold onFailure
  dsimp only
  cases hp : postFailure r s.gate.isSome ⟨f, n - 1, .invoked, x⟩ w c
      (hasRoom r s i) with
  | refuse why => exact refused _ _ _ _ _ _ _ free
  | retain =>
    unfold postFailure at hp
    cases he : expiry f w with
    | some _ => simp [he] at hp
    | none =>
      simp only [he] at hp
      cases hg : s.gate.isSome with
      | true => simp [hg] at hp
      | false =>
        simp only [hg, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨_, room, _, positive⟩ := (retain_iff ..).mp hp
        right
        refine ⟨f, n - 1, x, ?_, ?_, ?_, positive⟩
        · simp [park, room, enqueue, hold]
        · omega
        · simp [park, room, enqueue, hold, free]

/-- A retained ticket advances on the deployed two-action schedule even if the leg fails. -/
theorem retry_decreases (r : Route) (s : State) (i n : Nat) (f : Frame) (x : Transfer)
    (w : Option Nat) (a : Return) (free : s.journal i = none)
    (held : s.pending i = some ⟨f, n, .parked, x⟩) :
    cheaper (opportunity r s i w a) i n := by
  simp only [opportunity, step, held, Option.elim, submit]
  cases h : routeRefusal r s.gate.isSome w f with
  | some why =>
    have removed := drop_empty r s i why {} none free
    simp [removed, cheaper]
  | none =>
    let u := invoke r s i ⟨f, n, .parked, x⟩
    have current : u.pending i = some ⟨f, n - 1, .invoked, x⟩ := by simp [u, invoke, hold]
    have hj : u.journal i = none := free
    change cheaper ((u.pending i).elim u (fun t => returned r u i t w a {})) i n
    rw [current]
    simp only [Option.elim, returned]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    cases a with
    | success =>
      dsimp only
      split
      · left; simp [settle, hj]
      · exact refused _ _ _ _ _ _ none hj
    | failure c => exact failure_cheaper _ _ _ _ _ _ _ _ hj
    | ackLost => exact failure_cheaper _ _ _ _ _ _ _ _ hj

/-- Finished tickets stay absent under any further dedicated retry opportunities. -/
theorem service_empty (r : Route) (i : Nat) (s : State) (xs : List (Option Nat × Return))
    (done : s.pending i = none) : service r i s xs = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [service, opportunity, step, done] using ih

/-- On a parked occurrence the fuel itself bounds the remaining start-return pairs.
A deferred first attempt is included exactly once. -/
theorem drain_with_fuel (r : Route) (i : Nat) (s : State) (xs : List (Option Nat × Return))
    (free : s.journal i = none) (f : Frame) (n : Nat) (x : Transfer)
    (held : s.pending i = some ⟨f, n, .parked, x⟩) (positive : 0 < n) (enough : n ≤ xs.length) :
    (service r i s xs).pending i = none := by
  induction xs generalizing s n f x with
  | nil => simp at enough; omega
  | cons p xs ih =>
    let u := opportunity r s i p.1 p.2
    change (service r i u xs).pending i = none
    rcases retry_decreases r s i n f x p.1 p.2 free held with done | ⟨g, k, c, hk, lt, hj, pos⟩
    · rw [service_empty _ _ _ _ done]
      exact done
    · exact ih u hj g k c hk pos (by simp at enough; omega)

/-- Sufficient scheduled opportunities drain a retained ticket without a fairness assumption. -/
theorem scheduled_drain (r : Route) (i : Nat) (s : State) (xs : List (Option Nat × Return))
    (free : s.journal i = none) (f : Frame) (n : Nat) (x : Transfer)
    (held : s.pending i = some ⟨f, n, .parked, x⟩) (enough : n < xs.length) :
    (service r i s xs).pending i = none := by
  induction xs generalizing s n f x with
  | nil => simp at enough
  | cons p xs ih =>
    let t := opportunity r s i p.1 p.2
    change (service r i t xs).pending i = none
    rcases retry_decreases r s i n f x p.1 p.2 free held with done | ⟨g, k, c, hk, lt, hj, _⟩
    · rw [service_empty _ _ _ _ done]
      exact done
    · exact ih t hj g k c hk (by simp at enough; omega)

end UPProtocol.Execution.Streamer
