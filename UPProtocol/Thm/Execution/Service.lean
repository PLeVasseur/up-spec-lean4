import UPProtocol.Thm.Execution.Subscription

/-!
# Conditional retry service for indefinite demand

The scheduler advances to the v4 decision time or just past the v3 minimum, runs the timer,
queues the work and grants a retry turn. No reply or cancellation intervenes.

## up-spec References
* up-l3/usubscription/v3/README.adoc:1062-1105
* req~usubscription-v3-remote-max-timeout~1
* req~usubscription-v3-remote-unsubscribe-max-timeout~1
* req~usubscription-v3-remote-retry-indefinitely~1
* req~usubscription-v3-pending-cancel-stop-required-with-survivor~1
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:221-253,339
* req~usubscription-v4-remote-max-timeout~3
* req~usubscription-v4-remote-unsubscribe-timeout~2
* def~usubscription-v4-remote-command-required~3
* req~usubscription-v4-remote-retry-indefinitely~3
-/

namespace UPProtocol.Execution.Subscription

/-- A live head command whose business need persists in the absence of other actions. -/
def continuing (p : Policy) (s : State) : Prop :=
  (∀ h ∈ s.holders, h.options.expiry = none) ∧
    ∃ c cs, s.calls = c :: cs ∧ c.phase = .live ∧ c.episode = s.episode ∧
      required p s c ∧ (c.kind = .stop → p.version = .v3 ∨ s.demand p = [])

/-- Scheduled service includes the clock, timeout recognition, queue and dispatch. -/
def roundEvents (p : Policy) (s : State) : List Event :=
  match s.calls with
  | [] => []
  | c :: _ => [.tick (decisionTime p c), .timer c.id, .queue c.id, .retry c.id]

private theorem keep (s : State) (n : Nat) (h : ∀ x ∈ s.holders, x.options.expiry = none) :
    s.holders.filter (alive n ·.options) = s.holders := by
  apply List.filter_eq_self.mpr
  intro x mem
  simp [alive, h x mem]

private theorem no_expiry_stop (p : Policy) (s : State) (n : Nat)
    (h : ∀ x ∈ s.holders, x.options.expiry = none) : expiryStopDue p s n = false := by
  unfold expiryStopDue
  rw [keep s n h]
  cases s.holders.isEmpty <;> simp

private theorem timeless (p : Policy) (rows : List Holder)
    (h : ∀ x ∈ rows, x.options.expiry = none) :
    (aggregate p rows).validFor .start := by
  have fold (hs : List Holder) (o : Options) (ho : o.expiry = none) :
      (hs.foldl mergeOptions o).expiry = none := by
    induction hs generalizing o with
    | nil => exact ho
    | cons x xs ih => exact ih _ (by simp [mergeOptions, ho])
  cases rows with
  | nil => rfl
  | cons a xs =>
    have e := fold xs a.options (h a (by simp))
    simp [aggregate, Options.validFor]
    split <;> simp [e]

private theorem issue_again (p : Policy) (ok : p.endpointsValid) (s : State) (k : Kind)
    (o : Options) (holders : ∀ h ∈ s.holders, h.options.expiry = none)
    (valid : o.validFor k)
    (needed : if k = .start then s.demand p ≠ [] else p.version = .v3 ∨ s.demand p = []) :
    (issue p s k o).next = s.next + 1 ∧ continuing p (issue p s k o) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (encode_total p ok (newCall p s k o) valid)
  simp only [newCall] at hr
  cases k <;>
    simp [issue, newCall, hr, continuing, required, setAll, persist, State.demand,
      List.filter_map, Function.comp_def] at needed ⊢ <;>
    simp_all

/-- A serviced timeout sends one replacement, retaining all nonexpiring holders.
A silent v3 survivor cannot cancel the unsuperseded stop. -/
theorem next_attempt (p : Policy) (ok : p.endpointsValid) (s : State) (due : continuing p s) :
    let t := (roundEvents p s).foldl (step p) s
    t.next = s.next + 1 ∧ continuing p t := by
  obtain ⟨lease, c, cs, head, live, ep, need, stop⟩ := due
  have atTime : decisionTime p c ≤ max (decisionTime p c) s.now := Nat.le_max_left ..
  cases k : c.kind <;> simp [k, required, live, ep] at need stop
  · have hne : (s.demand p).isEmpty = false := by simp [need]
    have valid := timeless p (s.demand p) (fun x hx => lease x (List.mem_filter.mp hx).1)
    unfold State.demand at hne
    simp [roundEvents, head, step, advance, no_expiry_stop p s _ lease, ageAll,
      keep s _ lease, hne, retire, persist, live, k,
      timeout, atTime, retry, required, ep, State.demand]
    exact issue_again p ok _ .start _ lease valid need
  · have finish (u : State) (same : u.holders = s.holders) :
        (issue p u .stop c.options).next = u.next + 1 ∧
        continuing p (issue p u .stop c.options) := by
      apply issue_again p ok
      · rw [same]; exact lease
      · simp [Options.validFor]
      · simpa [State.demand, same] using stop
    cases he : (s.demand p).isEmpty <;> unfold State.demand at he <;>
      simp [roundEvents, head, step, advance, no_expiry_stop p s _ lease, ageAll,
      keep s _ lease, he, retire, persist, live, k,
        timeout, atTime, retry, required, ep, State.demand] <;>
      exact finish _ rfl

private theorem stop_survives (p : Policy) (ok : p.endpointsValid) (s : State)
    (due : continuing p s) (kind : s.calls.head?.map Call.kind = some .stop) :
    let t := (roundEvents p s).foldl (step p) s
    t.calls.head?.map Call.kind = some .stop ∧ t.holders = s.holders := by
  obtain ⟨lease, c, cs, head, live, ep, need, stop⟩ := due
  have atTime : decisionTime p c ≤ max (decisionTime p c) s.now := Nat.le_max_left ..
  have k : c.kind = .stop := by simpa [head] using kind
  have keepStop (u : State) : (issue p u .stop c.options).calls.head?.map Call.kind =
      some .stop ∧ (issue p u .stop c.options).holders = u.holders := by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (encode_total p ok (newCall p u .stop c.options) (by simp [newCall, Options.validFor]))
    simp only [newCall] at hr
    simp [issue, hr, newCall]
  cases he : (s.demand p).isEmpty <;> unfold State.demand at he <;>
    simp [roundEvents, head, step, advance, no_expiry_stop p s _ lease, ageAll,
      keep s _ lease, he, retire, persist, live, k,
      timeout, atTime, retry, required, State.demand, -Option.map_eq_some_iff] <;>
    exact keepStop _

/-- Generate an ordinary input trace, recomputing the selected attempt after each round. -/
def schedule (p : Policy) : Nat → State → List Event
  | 0, _ => []
  | n + 1, s =>
    let es := roundEvents p s
    es ++ schedule p n (es.foldl (step p) s)

/-- No fixed retry cap under persistent need and the specified service assumption. -/
theorem scheduled_attempts (p : Policy) (ok : p.endpointsValid) (s : State) (n : Nat)
    (due : continuing p s) :
    ((schedule p n s).foldl (step p) s).next = s.next + n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨sent, again⟩ := next_attempt p ok s due
    rw [schedule, List.foldl_append, ih _ again, sent]
    omega

/-- Any number of read-only turns can instead leave a due retry waiting. -/
theorem idle_reads (p : Policy) (s : State) (n id : Nat) (due : retryDue p s id) :
    let t := (List.replicate n Event.fetch).foldl (step p) s
    t.next = s.next ∧ retryDue p t id := by
  induction n generalizing s with
  | zero => exact ⟨rfl, due⟩
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih (step p s .fetch) due

/-- Both v4 start and stop premises arise from real directory traces. -/
theorem service_reachable :
    continuing {} (run {} [.join 1 {}]) ∧
    continuing {} (run {} [.join 1 {}, .leave 1]) := by
  constructor
  · refine ⟨by decide, ⟨0, 1, .start, 300000, {}, .live, 0, 300000⟩, [], ?_, rfl,
      ?_, ?_, ?_⟩ <;> decide
  · refine ⟨by decide, ⟨1, 1, .stop, 300000, {}, .live, 1, 300000⟩, [], ?_, rfl,
      ?_, ?_, ?_⟩ <;> decide

private def legacy : Policy := { version := .v3 }
private def survivor := run legacy [.join 1 {}, .join 2 {}, .leave 1]

/-- The surviving pending holder leaves a required stop at the head. -/
theorem survivor_reachable :
    continuing legacy survivor ∧ survivor.read 2 = .pending ∧
      survivor.calls.map Call.kind = [.stop] := by
  refine ⟨⟨by decide, ⟨1, 1, .stop, 300000, {}, .live, 1, 300000⟩, [], ?_, rfl,
    ?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide

/-- No finite retry cap after two pending v3 joins and one cancellation. -/
theorem survivor_attempts (n : Nat) :
    let p : Policy := { version := .v3 }
    let s := run p [.join 1 {}, .join 2 {}, .leave 1]
    ((schedule p n s).foldl (step p) s).next = 2 + n :=
  scheduled_attempts legacy (by decide) survivor n survivor_reachable.1

private theorem scheduled_stops (p : Policy) (ok : p.endpointsValid) (n : Nat) (s : State)
    (due : continuing p s) (kind : s.calls.head?.map Call.kind = some .stop) :
    let t := (schedule p n s).foldl (step p) s
    t.holders = s.holders ∧ t.calls.head?.map Call.kind = some .stop := by
  induction n generalizing s with
  | zero => exact ⟨rfl, kind⟩
  | succ n ih =>
    obtain ⟨k, h⟩ := stop_survives p ok s due kind
    obtain ⟨eq, hk⟩ := ih _ (next_attempt _ ok s due).2 k
    simp only [schedule, List.foldl_append]
    exact ⟨eq.trans h, hk⟩

/-- All scheduled attempts are stops. The silent survivor remains unchanged for arbitrary n. -/
theorem survivor_preserved (n : Nat) :
    let p : Policy := { version := .v3 }
    let s := run p [.join 1 {}, .join 2 {}, .leave 1]
    let t := (schedule p n s).foldl (step p) s
    t.holders = s.holders ∧ t.calls.head?.map Call.kind = some .stop := by
  exact scheduled_stops legacy (by decide) n survivor survivor_reachable.1 (by decide)

private def timed : Policy := { rpcTimeout := some 360000 }
private def ticks (e : Event) : Option Nat :=
  match e with
  | .tick n => some n
  | _ => none

/-- Both v4 operations schedule exactly five minutes apart despite a six-minute RPC.
V3 still honors a longer requested minimum. -/
theorem exact_schedule :
    let a := run timed [.join 1 {}]
    let b := run timed [.join 1 {}, .leave 1]
    let v : Policy := { version := .v3, v3Timeout := 400000 }
    (schedule timed 2 a).filterMap ticks = [300000, 600000] ∧
    (schedule timed 2 b).filterMap ticks = [300000, 600000] ∧
    (schedule v 1 (run v [.join 1 {}])).filterMap ticks = [400001] ∧
    (run v [.join 1 {}, .tick 400000, .timer 0]).calls.map Call.phase = [.live] := by decide

#guard (schedule timed 2 (run timed [.join 1 {}])).filterMap ticks = [300000, 600000]
#guard ((schedule legacy 5 survivor).foldl (step legacy) survivor).next = 7

/-- In either version a terminal RPC failure preserves timed-out and queued work. -/
theorem stop_work_survives (p : Policy) (s : State) (rec : StopRecord)
    (a : Call) (member : a ∈ s.calls) (work : a.phase = .timedOut ∨ a.phase = .queued) :
    a ∈ (settleStop p s rec .failure).calls := by
  unfold settleStop
  split
  · exact member
  · rcases work with h | h <;> simp [member, h]

private def stopClock : List Event := [.join 1 {}, .leave 1, .tick 300000]
private def afterQueue := stopClock ++ [.timer 1, .queue 1, .tick 300001]
private def failedQueue := run timed (afterQueue ++ [.reply 1 .failure])

/-- Timer first preserves work both before and after queueing. Reply first creates no
timeout obligation. A failed RPC cannot settle later, but the replacement can. -/
theorem late_stop_failure :
    let before := run timed (stopClock ++ [.reply 1 .failure, .timer 1, .queue 1, .retry 1])
    let between := run timed (stopClock ++ [.timer 1, .reply 1 .failure, .queue 1, .retry 1])
    let r := step timed failedQueue (.retry 1)
    let done := step timed r (.reply 2 .confirmed)
    before.next = 2 ∧ before.debt ∧ before.calls = [] ∧
    between.stopCmdOf 2 = some 0 ∧ between.calls.map Call.due = [600000] ∧
    failedQueue.now = 300001 ∧ failedQueue.stopRecords.map StopRecord.terminal = [true] ∧
    failedQueue.pendingStops = [0] ∧ failedQueue.calls.map Call.phase = [.queued] ∧
    sends r = [(.start, 0), (.stop, 1), (.stop, 2)] ∧ r.stopCmdOf 2 = some 0 ∧
    r.debt ∧ r.calls.map Call.due = [600001] ∧ done.settledStops = [0] ∧ !done.debt ∧
    (step timed r (.reply 1 .confirmed)).pendingStops = [0] ∧
    (step timed r (.retry 1)).next = 3 := by decide

/-- Confirmation at D, supersession and Reset still cancel queued work. -/
theorem stop_retry_cancellation :
    let confirmed := run timed (afterQueue ++ [.tick 360000, .reply 1 .confirmed, .retry 1])
    let fresh := step timed (step timed failedQueue (.join 2 {})) (.retry 1)
    let cleared := step timed (step timed failedQueue (.reset 0)) (.retry 1)
    confirmed.next = 2 ∧ confirmed.lastStopConfirmed ∧ !confirmed.debt ∧
    fresh.next = 3 ∧ fresh.calls.map Call.kind = [.start] ∧ fresh.pendingStops = [0] ∧
    cleared.next = 2 ∧ cleared.calls = [] ∧ !cleared.debt := by decide

#guard (step timed failedQueue (.retry 1)).stopCmdOf 2 == some 0

private def longRpc : Policy := { timed with version := .v3 }
private def stopWithSurvivor : List Event := [.join 1 {}, .join 2 {}, .leave 1]
private def unanswered := stopWithSurvivor ++ [.tick 300001, .timer 1]
private def failedSurvivor := run longRpc
  (unanswered ++ [.queue 1, .tick 300002, .reply 1 .failure])

/-- A failure between timer and queue reaches exactly the same queued state as one
after queueing. Only the RPC is terminal. Both orders retry command 0 for the same holder. -/
theorem survivor_late_failure :
    let between := run longRpc (unanswered ++ [.tick 300002, .reply 1 .failure])
    let q := failedSurvivor
    let r := step longRpc q (.retry 1)
    step longRpc between (.queue 1) = q ∧
    between.calls.map Call.phase = [.timedOut] ∧ between.next = 2 ∧
    q.calls.map Call.phase = [.queued] ∧ q.calls.map (required longRpc q) = [true] ∧
    q.stopRecords.map StopRecord.terminal = [true] ∧ q.pendingStops = [0] ∧
    q.settledStops = [] ∧ q.stopCmdOf 1 = some 0 ∧ q.next = 2 ∧
    wireSends r = [0, 1, 2] ∧ sends r = [(.start, 0), (.stop, 1), (.stop, 2)] ∧
    r.stopCmdOf 2 = some 0 ∧ r.calls.map Call.due = [600002] ∧
    r.holders = q.holders ∧ r.read 2 = .pending ∧ r.debt := by
  exact ⟨rfl, by decide⟩

/-- After the late failure and dispatch, the survivor persists through any number
of further unanswered rounds with no fresh Subscribe. -/
theorem survivor_rounds_after_failure (n : Nat) :
    let s := step longRpc failedSurvivor (.retry 1)
    let t := (schedule longRpc n s).foldl (step longRpc) s
    t.next = 3 + n ∧ t.holders = s.holders ∧ t.calls.head?.map Call.kind = some .stop := by
  let s := step longRpc failedSurvivor (.retry 1)
  have ok : longRpc.endpointsValid := by decide
  have due : continuing longRpc s := by
    refine ⟨by decide, ⟨2, 1, .stop, 600002, {}, .live, 2, 660002⟩, [], ?_, rfl,
      ?_, ?_, ?_⟩ <;> decide
  exact ⟨scheduled_attempts longRpc ok s n due, scheduled_stops longRpc ok n s due (by decide)⟩

/-- An early failure earns no retry. An eligible OK cancels the retry, but a duplicate
OK on a failed RPC cannot. Supersession and authorized reset still end retry work. -/
theorem survivor_retry_exits :
    let early := run longRpc (stopWithSurvivor ++ [.tick 300000, .reply 1 .failure,
      .tick 300001, .timer 1, .queue 1, .retry 1])
    let ok := run longRpc (unanswered ++ [.queue 1, .tick 360000, .reply 1 .confirmed, .retry 1])
    let retryAfter := fun e => step longRpc (step longRpc failedSurvivor e) (.retry 1)
    let r := retryAfter (.reply 1 .confirmed)
    let done := step longRpc r (.reply 2 .confirmed)
    let fresh := retryAfter (.join 2 {})
    let cleared := retryAfter (.reset 0)
    early.next = 2 ∧ early.calls = [] ∧ early.debt ∧ early.read 2 = .pending ∧
    ok.next = 2 ∧ ok.settledStops = [0] ∧ !ok.debt ∧ ok.read 2 = .pending ∧
    r.stopCmdOf 2 = some 0 ∧ r.debt ∧ (step longRpc r (.retry 1)).next = 3 ∧
    done.settledStops = [0] ∧ !done.debt ∧ done.read 2 = .pending ∧
    fresh.stopRecords.map StopRecord.superseded = [true] ∧
    sends fresh = [(.start, 0), (.stop, 1), (.start, 2)] ∧
    cleared.next = 2 ∧ cleared.calls = [] ∧ !cleared.debt ∧ cleared.holders = [] := by decide

#guard wireSends (step longRpc failedSurvivor (.retry 1)) = [0, 1, 2]
#guard wireSends (run longRpc (unanswered ++
  [.tick 300002, .reply 1 .failure, .queue 1, .retry 1])) = [0, 1, 2]

end UPProtocol.Execution.Subscription
