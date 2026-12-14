import UPProtocol.Spec.Execution.Rpc

/-!
# Caller decisions, registrations and per-owner conservation

## Main theorems
`terminal_trace` proves decision stability. `strict_past_deadline_always_expires` proves first-event
expiry over EVERY action (including abandonment and handle loss). `owner_once` counts
actual releases by identity. `cumulative_cleanup` spans arbitrarily many disjoint opportunities.
Explicit regression theorems defeat all counterexample witnesses.

## up-spec References
* up-l2/api.adoc:303-538,733,821 (`dsn~communication-layer-rpc-client-terminal-event~2`,
  `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`)
* basics/error_model.adoc:112-214
* basics/uattributes.adoc:511-582,644-792
* up-l1/utransport.adoc:491,675
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc:734-742,832-848
* up-l2/execution/notifications-abandonment-and-timers.adoc:49-128,269-390,521-587,660-682
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:469-484
-/

namespace UPProtocol.Execution.Rpc

/-- Any prepared request preserves the body and has a valid rounded TTL and two endpoints. -/
theorem prepared (id now : Nat) (i : Invocation) (r : Request)
    (ok : prepare id now i = .ok r) :
    0 < r.ttl ∧ r.ttl ≤ 0xffffffff ∧ r.payload = i.payload ∧
    r.method.method = true ∧ r.source.reply = true ∧ r.priority.isRpcEligible = true := by
  simp [prepare] at ok
  split at ok <;> simp_all
  grind

/-- A nonpositive duration is refused independently of the other options. -/
theorem nonpositive (id t : Nat) (i : Invocation) (h : i.micros ≤ 0) :
    prepare id t i = .error .invalidArgument := by
  have he : i.micros.toNat = 0 := by omega
  simp [prepare, he]

/-- Every provider success has a fresh response id, correlation and present result. -/
theorem provider_result (r : Request) (k : ResultType) (b : Bytes) :
    ∃ a, answer r k (.success b) = some a ∧ a.id ≠ r.id ∧ a.reqid = r.id ∧
      a.source = r.method ∧ a.sink = r.source ∧ a.ttl = r.ttl ∧ a.priority = r.priority ∧
      a.body = some (if k == .empty then [] else b) := by
  simp [answer]
  omega

/-- Optional provider diagnostics agree with the error code and survive consumer extraction. -/
theorem diagnostics (r : Request) (k : ResultType) (d : Status) (bad : d.code ≠ .ok) :
    (answer r k (.failure d true)).map consume =
      some ⟨RawCode.ofUCode d.code, some (Proto.status d), some d.toReceived, none, none⟩ := by
  have hnz : RawCode.ofUCode d.code ≠ 0 := by
    cases h : d.code <;> simp [h] at bad <;> decide
  have hbeq : (RawCode.ofUCode d.code == 0) = false := beq_false_of_ne hnz
  simp [answer, bad, consume, hbeq, Status.toReceived]

/-- Absent commstatus is normalized to OK (`0`), retaining optional bytes. -/
theorem absent_status (a : Response) (h : a.code = none) :
    consume a = ⟨0, a.body, none, none, none⟩ := by simp [consume, h]

/-- Timely correlated and admitted terminal responses complete an active submitted request. -/
theorem timely (s : Slot) (r : Request) (a : Response)
    (sent : s.sent = true) (tie : s.now ≤ r.start + r.ttl)
    (matchId : correlated r a = true) (admitted : a.arrival = .terminal) :
    (progress s r (some a)).outcome = some (.delivered (consume a)) := by
  simp [progress, sent, matchId, Nat.not_lt.mpr tie, admitted, finish]

/-- Decoded non-OK diagnostics survive any legal protobuf field order, including unknown codes. -/
theorem decoded_error (a : Response) (d : ReceivedStatus) (b : Bytes) (parsed : a.parsed = some d)
    (body : a.body = some b) (code : a.code = some d.code) (bad : d.code ≠ 0) :
    consume a = ⟨d.code, some b, some d, none, none⟩ := by
  have hbeq : (d.code == 0) = false := beq_false_of_ne bad
  simp [consume, parsed, body, code, hbeq]

@[simp] theorem wakeRetired_outcome (b a : Slot) : (wakeRetired b a).outcome = a.outcome := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_sent (b a : Slot) : (wakeRetired b a).sent = a.sent := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_reg (b a : Slot) : (wakeRetired b a).reg = a.reg := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_request (b a : Slot) : (wakeRetired b a).request = a.request := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_tenure (b a : Slot) : (wakeRetired b a).tenure = a.tenure := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_owned (b a : Slot) : (wakeRetired b a).owned = a.owned := by
  unfold wakeRetired; split <;> (try split) <;> rfl

@[simp] theorem wakeRetired_released (b a : Slot) : (wakeRetired b a).released = a.released := by
  unfold wakeRetired; split <;> (try split) <;> rfl

private theorem recheck_time (s : Slot) : (recheck s).now = s.now := by
  unfold recheck
  split <;> first | rfl | split <;> rfl

private theorem retired_outcome (s : Slot) (e : End) (a : Action) :
    (retired s e a).outcome = s.outcome := by
  cases e <;> cases a <;> simp [retired, release] <;> split <;> rfl

/-- Strictly past logical deadline `D = r.start + r.ttl`, EVERY action on a pending
tenure — including `.abandon`, `.lose`, `.poll`, `.fire`, and `.response` — commits
`DeadlineExceeded` first; handle disposal cannot override logical expiry. -/
theorem strict_past_deadline_always_expires (s : Slot) (r : Request) (t : Nat) (a : Action)
    (pending : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (late : r.start + r.ttl < t) :
    (drive s s.tenure t a).outcome =
      some (.delivered (Delivery.ofUCode .deadlineExceeded)) := by
  have hnotlt : ¬ t < s.now := Nat.not_lt.mpr clock
  have hclose : (closeIfExpired s t).outcome =
      some (.delivered (Delivery.ofUCode .deadlineExceeded)) := by
    simp [closeIfExpired, pending, req, late, finish]
  simp only [drive, bne_self_eq_false, Bool.false_or, decide_eq_true_eq, hnotlt, ↓reduceIte]
  rw [hclose]
  simpa [hclose] using
    retired_outcome (closeIfExpired s t) (.delivered (Delivery.ofUCode .deadlineExceeded)) a

/-- Backward-compatible alias: all deciding progress paths share timeout priority. -/
theorem next_progress_timeout (s : Slot) (r : Request) (t : Nat) (a : Action)
    (pending : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (late : r.start + r.ttl < t) :
    (drive s s.tenure t a).outcome =
      some (.delivered (Delivery.ofUCode .deadlineExceeded)) :=
  strict_past_deadline_always_expires s r t a pending req clock late

/-- Both public wait paths, including any replacement, have a live callback and timer
whenever they return pending. The same step consumes any pre-existing ready event. -/
theorem pending_covered (s : Slot) (r : Request) (t target : Nat)
    (live : s.outcome = none) (req : s.request = some r) (clock : s.now ≤ t)
    (a : Action) (wait : a = .poll ∨ a = .register target)
    (pending : (drive s s.tenure t a).outcome = none) :
    ∃ g, (drive s s.tenure t a).reg = some g ∧ g.armed = true ∧ g.serial = s.serial + 1 ∧
      (s.ready = true → (drive s s.tenure t a).wakes = s.wakes ++ [g.target]) := by
  have hnotexp : ¬ r.start + r.ttl < t := by
    intro hlate
    have hexp := strict_past_deadline_always_expires s r t a live req clock hlate
    rw [hexp] at pending
    cases pending
  rcases wait with rfl | rfl <;> cases ready : s.ready <;>
    simp [drive, closeIfExpired, live, req, Nat.not_lt.mpr clock, hnotexp, active, activeCore,
      Action.async, waitStep, recheck, ready, progress,
      Nat.max_eq_right clock] at pending ⊢ <;> grind

/-- Stale tenures cannot wake or complete a reused slot. -/
theorem stale_inert (s : Slot) (n t : Nat) (a : Action) (stale : n ≠ s.tenure) :
    drive s n t a = s := by simp [drive, stale]

/-- Neither an old response nor a regressing timer can move the clock backwards. -/
theorem old_sample (s : Slot) (n t : Nat) (a : Action) (old : t < s.now) :
    drive s n t a = s := by simp [drive, old]

/-- Terminal events may observe or clean up, never alter the accepted outcome. -/
theorem terminal (s : Slot) (n t : Nat) (a : Action) (e : End) (h : s.outcome = some e) :
    (drive s n t a).outcome = some e := by
  unfold drive
  split
  · exact h
  · simp only [closeIfExpired, h]
    simpa [h] using retired_outcome { s with now := max s.now t } e a

/-- Finite extensions cannot report a different result after a terminal decision. -/
theorem terminal_trace (s : Slot) (e : End) (h : s.outcome = some e)
    (es : List (Nat × Nat × Action)) :
    (es.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s).outcome = some e := by
  induction es generalizing s with
  | nil => exact h
  | cons a _ ih => exact ih _ (terminal _ _ _ _ e h)

/-- A failed handoff ends the call locally and cannot be overwritten by a timer or response. -/
theorem failed_send (s : Slot) (r : Request) (code : UCode) (bad : code ≠ .ok)
    (first : s.sent = false) (live : s.now ≤ r.start + r.ttl)
    (es : List (Nat × Nat × Action)) :
    let t := active s r (.submit code)
    t.sent = false ∧ (es.foldl (fun x a => drive x a.1 a.2.1 a.2.2) t).outcome =
      some (.delivered (Delivery.ofUCode code)) := by
  constructor
  · simp [active, activeCore, Action.async, first, Nat.not_lt.mpr live, bad, finish]
  · apply terminal_trace
    simp [active, activeCore, Action.async, first, Nat.not_lt.mpr live, bad, finish]

/-- Registration rechecks an event latched before the callback was installed. -/
theorem no_lost_wake (s : Slot) (r : Request) (id : Nat) (event : s.ready = true) :
    (active s r (.register id)).wakes = s.wakes ++ [id] := by
  simp [active, activeCore, Action.async, waitStep, recheck, event, progress]
  split <;> rfl

/-- A replaced timer cannot advance the current operation. -/
theorem old_timer (s : Slot) (r : Request) (g : Registration) (n : Nat)
    (current : s.reg = some g) (stale : n ≠ g.serial) :
    active s r (.fire n) = s := by
  simp [active, activeCore, Action.async, current, Ne.symm stale, wakeRetired]

/-- Arming or replacing one registration cannot displace the other slot. -/
theorem isolation (m : System) (i : Bool) (n : Nat) (a : Action) :
    (act m i n a).slots (!i) = m.slots (!i) := by
  cases i <;> unfold act <;> split <;> rfl

/-- Lost handles retain charges and block reuse even if cleanup events arrive. -/
theorem lost_charged (s : Slot) (h : s.outcome = some .lost) (p : Pass)
    (held : s.owned ≠ []) (n t : Nat) :
    available (drive s n t (.cleanup p)) = false := by
  unfold drive
  split <;> simp [h, closeIfExpired, retired, available, held]

/-- The cleanup transition partitions each identity's multiplicity exactly. -/
theorem release_balance (s : Slot) (p : Pass) (o : Owner) :
    (release s p).owned.count o + (release s p).released.count o =
      s.owned.count o + s.released.count o := by
  simp only [release, clean, List.count_append]
  cases e : p.canFree o
  · rw [List.count_filter (by simp [e])]
    have no : (s.owned.filter p.canFree).count o = 0 := by simp [List.count_eq_zero, e]
    omega
  · have no : (s.owned.filter (fun x => !p.canFree x)).count o = 0 := by
      simp [List.count_eq_zero, e]
    rw [List.count_filter e]
    omega

/-- From one charge per identity every cleanup prefix leaves it held or released once. -/
theorem owner_once (s : Slot) (ps : List Pass) (o : Owner)
    (start : s.owned.count o + s.released.count o = 1) :
    let t := ps.foldl release s
    t.owned.count o + t.released.count o = 1 := by
  induction ps generalizing s with
  | nil => exact start
  | cons p _ ih => exact ih _ ((release_balance s p o).trans start)

/-- An owner remains charged exactly while every pass has lacked eligibility. -/
theorem cumulative_cleanup (s : Slot) (ps : List Pass) (o : Owner) :
    o ∈ (ps.foldl release s).owned ↔ o ∈ s.owned ∧ ∀ p ∈ ps, p.canFree o = false := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    simp [release, clean, and_assoc]

/-- If each owner can complete on some pass, the entire tenure drains. -/
theorem drain (s : Slot) (ps : List Pass) (ready : ∀ o ∈ s.owned, ∃ p ∈ ps, p.canFree o) :
    (ps.foldl release s).owned = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro o h
  obtain ⟨mem, blocked⟩ := (cumulative_cleanup s ps o).mp h
  obtain ⟨p, hp, ok⟩ := ready o mem
  exact Bool.noConfusion (ok.symm.trans (blocked p hp))

/-- Abandonment never retracts traffic or changes recorded peer dispatch. -/
theorem peer_effects (m : System) (i : Bool) (n : Nat) (p : Pass) :
    (act m i n (.abandon p)).traffic = m.traffic ∧
    (act m i n (.abandon p)).dispatched = m.dispatched := by
  unfold act
  split
  · exact ⟨rfl, rfl⟩
  · rename_i s _
    have same : (drive s n m.now (.abandon p)).sent = s.sent := by
      unfold drive
      split
      · rfl
      · cases ho : s.outcome with
        | some e =>
          simp only [closeIfExpired, ho]
          cases e <;> rfl
        | none =>
          cases hr : s.request with
          | none => simp [closeIfExpired, ho, hr]
          | some r =>
            by_cases hexp : m.now > r.start + r.ttl
            · simp [closeIfExpired, ho, hr, hexp, finish, retired, release]
            · simp [closeIfExpired, ho, hr, hexp, active, activeCore, Action.async, finish,
                release]
    simp [put, same]

/-- Both successful and rejected calls begin with one charge per owner, never two. -/
theorem fresh_owner_once (n id now : Nat) (i : Invocation) (ps : List Pass) (o : Owner) :
    let t := ps.foldl release (beginCall n id now i)
    t.owned.count o + t.released.count o = 1 := by
  apply owner_once
  unfold beginCall
  split <;> cases o <;> rfl

/-- An abandoned tenure can release only once per owner across actual runtime events. -/
theorem abandoned_once (s : Slot) (o : Owner) (ended : s.outcome = some .abandoned)
    (charge : s.owned.count o + s.released.count o = 1)
    (events : List (Nat × Nat × Action)) :
    let t := events.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s
    t.owned.count o + t.released.count o = 1 := by
  induction events generalizing s with
  | nil => exact charge
  | cons a _ ih =>
    apply ih _ (terminal _ _ _ _ _ ended)
    unfold drive
    split
    · exact charge
    · simp only [closeIfExpired, ended]
      cases a.2.2 <;> first | exact charge | exact (release_balance _ _ _).trans charge

/-- A rejected invocation has no submission edge, even if explicitly handed a send event. -/
theorem invalid_no_send (n id now : Nat) (i : Invocation)
    (bad : prepare id now i = .error .invalidArgument) :
    let s := beginCall n id now i
    (drive s n now (.submit .ok)).sent = false ∧ s.request = none := by
  simp [beginCall, bad, drive, closeIfExpired, retired]

/-- Explicit abandonment before submission leaves neither a pending call nor an outgoing send. -/
theorem pre_submit (s : Slot) (r : Request) (p : Pass) (unsent : s.sent = false) :
    let t := active s r (.abandon p)
    t.outcome = some .abandoned ∧ t.sent = false ∧ t.reg = none := by
  simp [active, activeCore, Action.async, finish, release, unsent]

/-- Timer delivery is an interface equation for ordinary progress on the same request. -/
theorem timer_progress (s : Slot) (r : Request) (g : Registration)
    (current : s.reg = some g) (armed : g.armed = true) :
    (active s r (.fire g.serial)).outcome = (active s r .poll).outcome := by
  cases ready : s.ready <;>
    simp [active, activeCore, Action.async, current, armed, waitStep, progress, recheck,
      ready] <;> split <;> rfl

/-- Successive cleanup events in the current tenure use the real retirement guard. -/
theorem drive_drain (s : Slot) (d : Delivery) (ps : List Pass)
    (accepted : s.outcome = some (.delivered d)) (disposed : s.dropped = true)
    (ready : ∀ o ∈ s.owned, ∃ p ∈ ps, p.canFree o) :
    (ps.foldl (fun x p => drive x x.tenure x.now (.cleanup p)) s).owned = [] := by
  have eq : ps.foldl (fun x p => drive x x.tenure x.now (.cleanup p)) s =
      ps.foldl release s := by
    clear ready
    induction ps generalizing s with
    | nil => rfl
    | cons p _ ih =>
      have step : drive s s.tenure s.now (.cleanup p) = release s p := by
        simp [drive, closeIfExpired, accepted, retired, disposed, release]
      rw [List.foldl_cons, step, List.foldl_cons]
      exact ih _ accepted disposed
  rw [eq]
  exact drain s ps ready

/-- Dropping a committed but unread value makes observation impossible and enables cleanup. -/
theorem drop_committed (s : Slot) (d : Delivery) (p : Pass)
    (accepted : s.outcome = some (.delivered d)) (unread : s.observed = none) :
    let t := drive s s.tenure s.now (.abandon p)
    t.dropped = true ∧ t.outcome = s.outcome ∧ t.owned = clean s.owned p ∧
      (drive t t.tenure t.now .observe).observed = none := by
  simp [drive, closeIfExpired, accepted, retired, release, unread]

/-- A submitted, correlated arrival wakes the installed target on this step. -/
theorem response_wakes (s : Slot) (r : Request) (a : Response) (g : Registration)
    (sent : s.sent = true) (matchId : correlated r a) (installed : s.reg = some g) :
    (active s r (.response a)).wakes = s.wakes ++ [g.target] := by
  simp only [active, Action.async, ↓reduceIte]
  have core : (activeCore s r (.response a)).wakes = s.wakes ++ [g.target] := by
    simp [activeCore, progress, recheck, sent, matchId, installed, finish]
    repeat' first | rfl | split
  unfold wakeRetired
  rw [installed]
  simp only []
  split
  · rename_i h
    simp [core] at h
  · exact core

/-- A drop on a committed result is irreversible even through arbitrary later events. -/
theorem disposed_trace (s : Slot) (d : Delivery) (accepted : s.outcome = some (.delivered d))
    (gone : s.dropped) (unread : s.observed = none) (es : List (Nat × Nat × Action)) :
    let t := es.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s
    t.observed = none ∧ t.dropped := by
  induction es generalizing s with
  | nil => exact ⟨unread, gone⟩
  | cons a _ ih =>
    apply ih _ (terminal _ _ _ _ _ accepted)
    all_goals
      unfold drive
      split
      · assumption
      · cases a.2.2 <;> simp [closeIfExpired, accepted, retired, gone, unread, release]

/-- Every post-acceptance release path conserves the original per-owner charge. -/
theorem delivered_balance (s : Slot) (d : Delivery) (o : Owner)
    (ended : s.outcome = some (.delivered d)) (events : List (Nat × Nat × Action)) :
    let t := events.foldl (fun x a => drive x a.1 a.2.1 a.2.2) s
    t.owned.count o + t.released.count o = s.owned.count o + s.released.count o := by
  induction events generalizing s with
  | nil => rfl
  | cons a _ ih =>
    dsimp only [List.foldl_cons]
    rw [ih _ (terminal _ _ _ _ _ ended)]
    unfold drive
    split
    · rfl
    · simp only [closeIfExpired, ended]
      cases a.2.2 <;> simp only [retired] <;>
        first
        | rfl
        | exact release_balance _ _ o
        | split <;> first | rfl | exact release_balance _ _ o

private theorem progress_wakes (s : Slot) (r : Request) (a : Option Response) :
    (progress s r a).wakes = s.wakes := by
  unfold progress
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

private theorem recheck_wakes (s : Slot) : s.wakes.length ≤ (recheck s).wakes.length := by
  unfold recheck
  split
  · exact Nat.le_refl _
  · split <;> simp

private theorem recheck_wakes' (t : Slot) (w : List Nat) (h : t.wakes = w) :
    w.length ≤ (recheck t).wakes.length := h ▸ recheck_wakes t

private theorem core_wakes (s : Slot) (r : Request) (a : Action) :
    s.wakes.length ≤ (activeCore s r a).wakes.length := by
  cases a <;> simp only [activeCore, waitStep, release, finish]
  all_goals (repeat' split)
  all_goals (try rw [progress_wakes])
  all_goals first | exact Nat.le_refl _ | exact recheck_wakes' _ _ rfl

/-- Every asynchronous terminal edge wakes the registered waiter in that same step:
whatever runtime event (submit failure, response, notification, timer, peer death, clock failure)
retires a registration, the waiter's own target is among the wakes delivered by that step. -/
theorem async_terminal_wakes (s : Slot) (r : Request) (a : Action) (g : Registration)
    (async : a.async = true) (installed : s.reg = some g) (retired : (active s r a).reg = none) :
    g.target ∈ (active s r a).wakes.drop s.wakes.length := by
  simp only [active, async, ↓reduceIte] at retired ⊢
  rw [wakeRetired_reg] at retired
  have ge := core_wakes s r a
  unfold wakeRetired
  rw [installed]
  simp only [retired, Option.isNone_none, Bool.true_and]
  split
  · rename_i h
    rw [List.drop_append_of_le_length ge]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · rename_i h
    simpa using h

/-! ## Boundary Theorems -/

private def w4Src : Uri := ⟨"a", 5, 1, 1, 0⟩
private def w4Meth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def w4Inv : Invocation := { method := w4Meth, source := w4Src, micros := 10000 }
private def w4Ans : Response :=
  ⟨1, 0, w4Meth, w4Src, 10, .cs4, some (RawCode.ofUCode .ok), some [1], none, .terminal⟩

/--  (`lateCancel`, `latePoll`, `otherSlot`):
for a call created at 100 with TTL 10, abandoning at 111 commits `DeadlineExceeded` (with
`dropped = true` recorded independently), polling at 111 commits `DeadlineExceeded`, and
invoking in the other slot at 111 closes slot `false` with `DeadlineExceeded`. -/
theorem defeats_late_cancel_and_other_slot :
    let started := drive (beginCall 0 0 100 w4Inv) 0 100 (.submit .ok)
    let afterAbandon := drive started 0 111 (.abandon {})
    let afterPoll := drive started 0 111 .poll
    let sys := run [(100, .invoke false w4Inv), (111, .invoke true w4Inv)]
    afterAbandon.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    afterAbandon.dropped = true ∧
    afterPoll.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    ((sys.slots false).map Slot.outcome) =
      some (some (.delivered (Delivery.ofUCode .deadlineExceeded))) := by decide

/--  (`unknownCode`):
received unrecognized signed 32-bit statuses `17` and `-1` propagate intact through `consume`
and `drive` without collapsing to `Ok` or `Unknown`, while mismatched decoded details are exposed
separately in `mismatchedDetails`. -/
theorem unknown_signed_codes_reach_caller :
    let started := drive (beginCall 0 0 100 w4Inv) 0 100 (.submit .ok)
    let r17 : Response := { w4Ans with code := some 17 }
    let rNeg : Response :=
      { w4Ans with
        code := some (-1)
        parsed := some { code := 14, message := some "mismatch" } }
    RawCode.toUCode? (17 : RawCode) = none ∧
    RawCode.toUCode? (-1 : RawCode) = none ∧
    (drive started 0 101 (.response r17)).outcome =
      some (.delivered ⟨17, some [1], none, none, none⟩) ∧
    (drive started 0 101 (.response rNeg)).outcome =
      some (.delivered ⟨-1, some [1], none, some { code := 14, message := some "mismatch" },
        none⟩) := by decide

/--  (`fakeAdvisory`, `noAdvisoryTag`):
a refused/unprotected arrival NEVER populates `advisory`; an admitted non-terminal `.advisory k`
keeps the call pending and wins `timeoutReason`; and an admitted `.finalRefusal k` terminates
with `Aborted` AND `finalRefusalKind = some k`, distinct from an ordinary `.terminal` `Aborted`. -/
theorem advisory_refusal_and_final_tag_distinct :
    let pinv := { w4Inv with protectedRoute := true }
    let ps := drive (beginCall 0 0 100 pinv) 0 100 (.submit .ok)
    let unprot : Response :=
      { w4Ans with code := some (RawCode.ofUCode .aborted), arrival := .refused .unauthenticated }
    let advResp : Response :=
      { w4Ans with code := some (RawCode.ofUCode .aborted), arrival := .advisory 7 }
    let finalResp : Response :=
      { w4Ans with code := some (RawCode.ofUCode .aborted), arrival := .finalRefusal 2 }
    let ordAborted : Response :=
      { w4Ans with code := some (RawCode.ofUCode .aborted), arrival := .terminal }
    (drive ps 0 101 (.response unprot)).advisory = none ∧
    (drive ps 0 101 (.response unprot)).outcome = none ∧
    (drive ps 0 101 (.response unprot)).refused = 1 ∧
    (drive ps 0 101 (.response advResp)).advisory = some 7 ∧
    (drive ps 0 101 (.response advResp)).outcome = none ∧
    timeoutReason (drive ps 0 101 (.response advResp)) = .advisory 7 ∧
    (drive ps 0 101 (.response finalResp)).outcome =
      some (.delivered { code := RawCode.ofUCode .aborted, finalRefusalKind := some 2 }) ∧
    (drive ps 0 101 (.response ordAborted)).outcome =
      some (.delivered
        { code := RawCode.ofUCode .aborted
          bytes := some [1]
          finalRefusalKind := none }) := by decide

/--  (`lateHandler`):
transport receipt is explicit and checks request TTL; a request created at 100 with TTL 10
cannot be admitted at 112 (refused with `DeadlineExceeded`) nor dispatched without prior timely
receipt, whereas timely receipt at 105 admits dispatch. -/
theorem explicit_transport_receipt_blocks_late_dispatch :
    let lateNoRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (112, .dispatch 0)]
    let lateRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (112, .receive 0), (112, .dispatch 0)]
    let timelyRecv := run [(100, .register w4Meth .record), (100, .invoke false w4Inv),
      (100, .act false 0 (.submit .ok)), (105, .receive 0), (108, .dispatch 0)]
    lateNoRecv.dispatched = [] ∧
    lateRecv.dispatched = [] ∧
    lateRecv.refusals = [.deadlineExceeded, .notFound] ∧
    timelyRecv.dispatched = [0] := by decide

/-- Clock-read failure is recorded separately in `Slot.clockFailed` and never overwrites
the expiry refusal diagnostic (`timeoutReason`). -/
theorem timeoutReason_clockFailed_independent (s : Slot) (b : Bool) :
    timeoutReason { s with clockFailed := b } = timeoutReason s := rfl

/-- An admitted advisory kind always wins `timeoutReason`, ahead of any later ordinary refusal
and regardless of whether expiry occurred by deadline or by failed deadline-clock read. -/
theorem timeoutReason_advisory_precedence (s : Slot) (k : Nat) (h : s.advisory = some k) :
    timeoutReason s = .advisory k := by
  simp [timeoutReason, h]

/-- Ending a pending call via `.clockFailed` records `clockFailed = true` and `DeadlineExceeded`
while preserving the exact same `timeoutReason` (advisory, else last refusal, else deadline). -/
theorem clockFailed_preserves_timeoutReason (s : Slot) (r : Request) :
    let t := active s r .clockFailed
    t.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    t.clockFailed = true ∧
    timeoutReason t = timeoutReason s := by
  unfold active activeCore Action.async wakeRetired finish
  cases s.reg <;> simp [timeoutReason] <;> split <;> simp [timeoutReason]

/-- An admitted advisory followed by an ordinary refusal and then a failed deadline-clock read
still names the advisory in `timeoutReason` while recording `clockFailed = true`; without an
advisory, a prior ordinary refusal survives `.clockFailed` intact. -/
theorem clockFailed_advisory_and_refusal_trace :
    let pinv := { w4Inv with protectedRoute := true }
    let ps := drive (beginCall 0 0 100 pinv) 0 100 (.submit .ok)
    let advResp : Response :=
      { w4Ans with code := some (RawCode.ofUCode .aborted), arrival := .advisory 5 }
    let ordRef : Response :=
      { w4Ans with code := some (RawCode.ofUCode .aborted), arrival := .refused .unauthenticated }
    let sAdv := drive (drive (drive ps 0 101 (.response advResp)) 0 102 (.response ordRef))
      0 103 .clockFailed
    let sRef := drive (drive ps 0 101 (.response ordRef)) 0 102 .clockFailed
    sAdv.clockFailed = true ∧
    sAdv.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    timeoutReason sAdv = .advisory 5 ∧
    sRef.clockFailed = true ∧
    sRef.outcome = some (.delivered (Delivery.ofUCode .deadlineExceeded)) ∧
    timeoutReason sRef = .refused .unauthenticated := by decide

end UPProtocol.Execution.Rpc
