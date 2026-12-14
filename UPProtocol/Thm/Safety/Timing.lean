import UPProtocol.Spec.Safety.Timing

/-!
# Gap invariants and reaction time

## Main definitions
`silent_invariant` relates competing checks to a single gap credit.

## Main theorems
`silence_progress` covers every scheduled winning path, including early credit.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc
  `req~ssr-qos-invalid-below-arrival-latency~1`, `req~ssr-qos-invalid-short-deadline~1`
* safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc
  `req~ssr-qos-deadline-resolution~1`, `req~ssr-qos-gap-counted-once~1`
* safety/requirements/up-rust/up-l1/route-observation/servicing-period-and-ttl-admission.adoc
  `req~ssr-qos-detection-bound-stated~3`, `req~ssr-qos-unestablished-j-counting-operates~1`
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-iterations~4`, `req~ssr-wait-returns~5`,
  `req~ssr-wait-returns-on-wake~4`, `req~ssr-wait-wake-pass-limit-time-only~1`,
  `req~ssr-wait-time-only-unsupported-refused~3`, `req~ssr-wait-returns-on-peer-death~4`
-/

namespace UPProtocol.Safety

/-- Mandatory checks cannot be bypassed even by an apparently sufficient budget. -/
theorem below_latency (t : Timing) (h : t.deadline < t.latency) :
    deadlineError t = some .belowLatency := by
  simp [deadlineError, h]

/-- Every admitted monitor uses a positive representable resolution within the band. -/
theorem valid_clock (t : Timing) (h : deadlineError t = none) :
    t.latency ≤ t.deadline ∧ 1024 ≤ t.deadline * t.clock.nsPerTick ∧
    0 < t.resolution ∧ t.bandEnd ≤ t.clock.maxDuration ∧
    512 * t.resolution ≤ t.deadline + t.latency := by
  unfold deadlineError at h
  repeat split at h <;> try contradiction
  omega

/-- Under the reporting contract, true periodic traffic cannot trigger an early miss. -/
theorem periodic_no_miss (t : Timing) (a b : Arrival) (g : Nat) (early : Bool)
    (order : recordedGap a b = some g) (onTime : b.actual ≤ a.actual + t.deadline)
    (report : lateReport t b = false) : missed t g early = false := by
  unfold recordedGap at order
  split at order <;> simp [lateReport] at order report
  have h : g ≤ t.deadline + t.latency := by omega
  have h' : g ≤ t.bandEnd := by unfold Timing.bandEnd; omega
  simp [missed, Nat.not_lt.mpr h, Nat.not_lt.mpr h']

/-- A true gap strictly above D + 2L + r forces a miss for consecutive reports. -/
theorem true_gap_detected (t : Timing) (a b : Arrival) (g : Nat) (early : Bool)
    (order : recordedGap a b = some g) (report : lateReport t a = false)
    (long : a.actual + t.latency + t.bandEnd < b.actual) : missed t g early = true := by
  unfold recordedGap at order
  split at order <;> simp_all [lateReport, missed]
  left
  omega

/-- A resumed checker with an old serial can never credit a later gap. -/
theorem stale_check (t : Timing) (s : Monitor) (n id stamp : Nat) (early : Bool)
    (old : id ≠ s.serial) : checkGap t n s id stamp early = s := by
  simp [checkGap, old]

/-- At the reporting ceiling no further credit can wrap the count or hide saturation. -/
theorem saturates (c : Count) (n : Nat) (full : c.value = n) :
    c.bump n = ⟨n, true⟩ := by
  simp [Count.bump, full]

/-- Each gap may add at most one credit over any interleaving of checks. -/
theorem silent_invariant (t : Timing) (n : Nat) (s : Monitor) (xs : List Probe) :
    let m := silent t n s xs
    m.origin = s.origin ∧ m.serial = s.serial ∧
      ((m.credited = s.credited ∧ m.count = s.count) ∨
       (s.credited = false ∧ m.credited = true ∧ m.count = s.count.bump n)) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    let next := monitorStep t n s x.stamp (.check x.serial x.early)
    rw [show silent t n s (x :: xs) = silent t n next xs from rfl]
    have step : next.origin = s.origin ∧ next.serial = s.serial ∧
        ((next.credited = s.credited ∧ next.count = s.count) ∨
        (s.credited = false ∧ next.credited = true ∧ next.count = s.count.bump n)) := by
      simp only [next, monitorStep, checkGap]
      split
      · simp
      · split <;> simp_all
    have rest := ih next
    dsimp only at rest
    grind

/-- Beyond the band a fresh gap is counted even without a finite publication bound. -/
theorem beyond_band (t : Timing) (n : Nat) (s : Monitor) (stamp : Nat)
    (fresh : s.credited = false) (late : s.origin + t.bandEnd < stamp) :
    (checkGap t n s s.serial stamp false).count = s.count.bump n := by
  have h : t.bandEnd < stamp - s.origin := by omega
  simp [checkGap, fresh, missed, h]

/-- Limit of a weaker assumption, not a spec gap: the band-edge rule includes
the residual wait from the band end in J. Measuring J from dispatch alone would admit a zero at
the boundary plus nine ticks after dispatch, exceeding J = 9. -/
theorem dispatch_counterexample (t : Timing) :
    missed t t.bandEnd false = false ∧
    (t.bandEnd + 1 + 9) - (t.bandEnd + 1) ≤ 9 ∧ t.bandEnd + 9 < t.bandEnd + 1 + 9 := by
  simp [missed]

/-- A winning check and the subsequent read expose exactly one miss for this gap. -/
theorem visible_miss (t : Timing) (n : Nat) (s : Monitor) (xs : List Probe) (p : Service)
    (fresh : s.credited = false) (late : s.origin + t.bandEnd < p.check)
    (ordered : (silent t n s xs).now ≤ p.check)
    (times : p.check ≤ p.publish ∧ p.publish ≤ p.read ∧ p.read ≤ p.react) :
    let out := serve t n (silent t n s xs) p
    out.visible = s.count.bump n ∧ out.readout = some out.visible ∧
    out.reacted = some p.react := by
  let m := silent t n s xs
  have inv := silent_invariant t n s xs
  have gap : t.bandEnd < p.check - m.origin := by
    rw [show m.origin = s.origin from inv.1]
    omega
  have signal : (decide (0 < (s.count.bump n).value) || (s.count.bump n).saturated) = true := by
    by_cases h : n ≤ s.count.value + 1
    · simp [Count.bump, h]
    · simp [Count.bump, h, Nat.min_eq_right (by omega : s.count.value + 1 ≤ n)]
  have alarm : 0 < (s.count.bump n).value ∨ (s.count.bump n).saturated = true := by
    simpa using signal
  change m.now ≤ p.check at ordered
  dsimp only at inv ⊢
  unfold m at gap ordered
  rcases inv with ⟨_, _, (⟨latch, count⟩ | ⟨_, latch, count⟩)⟩ <;>
    simp [serve, monitorStep, checkGap, missed, gap, Nat.not_lt.mpr ordered,
      Nat.not_lt.mpr times.1, Nat.not_lt.mpr times.2.1, Nat.not_lt.mpr times.2.2,
      latch, fresh, count, alarm]

/-- Every winning service path reacts by the FTTI, measured from true arrival. -/
theorem silence_progress (t : Timing) (b : Budget) (n j actual : Nat) (s : Monitor)
    (xs : List Probe) (paths : Service → Prop) (p : Service)
    (finite : t.publication = some j) (fit : reactionFits t b = true)
    (report : s.origin ≤ actual + t.latency) (fresh : s.credited = false)
    (contract : ∀ q, paths q → scheduled t b s.origin j q)
    (winner : paths p) (ordered : (silent t n s xs).now ≤ p.check) :
    ∃ whenDone, (serve t n (silent t n s xs) p).reacted = some whenDone ∧
      whenDone ≤ actual + b.ftti := by
  have sched := contract p winner
  unfold scheduled at sched
  simp [reactionFits, finite] at fit
  have result := visible_miss t n s xs p fresh sched.1 ordered (by omega)
  exact ⟨p.react, result.2.2, by omega⟩

/-- An ordered service point (a completed receive, wait or service pass) at a stamp past
the band checks the open gap and publishes the determined count in the same step; it records no
arrival, so the gap identity is unchanged. -/
theorem service_point_publishes (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat)
    (ordered : s.now ≤ stamp) (open_ : s.credited = false)
    (miss : missed t (stamp - s.origin) false = true) :
    let m := monitorStep t limit (monitorStep t limit s stamp (.check s.serial false)) stamp
      .publish
    m.visible = s.count.bump limit ∧ m.serial = s.serial ∧ m.origin = s.origin := by
  simp [monitorStep, checkGap, Nat.not_lt.mpr ordered, open_, miss]

/-- Inductive accounting invariant for the blocking non-idle wait (`W + 3` recheck passes). -/
def waitLoopInv (s : WaitLoop) : Prop :=
  match s.stage with
  | .initial => s.passes = 0
  | .notifying r => r ≤ s.wakeLimit ∧ s.passes ≤ 1 + r
  | .timeOnly => s.passes ≤ s.wakeLimit + 2
  | .atDeadline => s.passes ≤ s.wakeLimit + 3
  | .done _ => s.passes ≤ s.wakeLimit + 3

private theorem stepWait_preserves_inv (s : WaitLoop) (e : WaitEvent) (h : waitLoopInv s) :
    waitLoopInv (stepWait s e) := by
  unfold waitLoopInv at h
  cases hs : s.stage <;> rw [hs] at h <;> dsimp only at h <;> cases e <;>
    simp only [stepWait, stepTimeOnly, hs] <;> (repeat' split) <;>
    (try simp only [waitLoopInv, hs]) <;> omega

private theorem runWait_preserves_inv (s : WaitLoop) (es : List WaitEvent) (h : waitLoopInv s) :
    waitLoopInv (runWait s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (stepWait_preserves_inv s e h)

private theorem runWait_wakeLimit (s : WaitLoop) (es : List WaitEvent) :
    (runWait s es).wakeLimit = s.wakeLimit := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hst : (stepWait s e).wakeLimit = s.wakeLimit := by
      cases hs : s.stage <;> cases e <;> simp only [stepWait, stepTimeOnly, hs] <;> grind
    exact (ih (stepWait s e)).trans hst

/-- (`req~ssr-bound-work-iterations~4`, `req~ssr-wait-wake-pass-limit-time-only~1`):
for ANY event trace of arbitrary length (including unbounded spurious wake floods, non-terminal
OS interruptions and early false resumptions of the time-only continuation), total recheck passes
of a blocking non-idle wait never exceed the whole-call bound `W + 3`. -/
theorem wait_passes_bounded (deadline wakeLimit : Nat) (es : List WaitEvent) :
    (runWait { deadline, wakeLimit } es).passes ≤ wakeLimit + 3 := by
  have h := runWait_preserves_inv { deadline, wakeLimit } es rfl
  have hLim := runWait_wakeLimit { deadline, wakeLimit } es
  unfold waitLoopInv at h
  rw [hLim] at h
  cases hst : (runWait { deadline, wakeLimit } es).stage <;>
    rw [hst] at h <;> dsimp only at h <;> omega

/-- (`req~ssr-wait-wake-pass-limit-time-only~1`): a non-terminal OS interruption of
the time-only continuation is absorbed internally: it changes no state and consumes no pass. -/
theorem time_only_absorbs_interruptions (s : WaitLoop) (t : Nat) (hStage : s.stage = .timeOnly) :
    stepWait s (.timerInterrupt t) = s := by
  simp [stepWait, stepTimeOnly, hStage]

/-- (`req~ssr-wait-wake-pass-limit-time-only~1`, `req~ssr-wait-returns~5`, LRC-81):
an early false timer resumption strictly before `D` in the time-only continuation is absorbed
internally: it neither commits premature expiry nor consumes the final resumption pass. -/
theorem early_false_timer_resume_absorbed (s : WaitLoop) (t : Nat)
    (hStage : s.stage = .timeOnly) (hEarly : t < s.deadline) :
    stepWait s (.timerResume t false) = s := by
  simp [stepWait, stepTimeOnly, hStage, hEarly]

/-- (`req~ssr-wait-returns-on-peer-death~4`, `req~ssr-wait-returns~5`, LRC-81):
an early false resumption strictly before `D` in `timeOnly` cannot suppress a subsequent timely
peer death (or terminal send failure). -/
theorem early_resume_preserves_peer_death (s : WaitLoop) (t1 t2 : Nat)
    (hStage : s.stage = .timeOnly) (hEarly : t1 < s.deadline) (hTimely : t2 ≤ s.deadline) :
    let mid := stepWait s (.timerResume t1 false)
    mid = s ∧
    (stepWait mid (.peerDeath t2)).stage = .done .peerDead ∧
    (stepWait mid (.sendFail t2)).stage = .done .sendFailed := by
  simp [stepWait, stepTimeOnly, hStage, hEarly, Nat.not_lt.mpr hTimely]

/-- (`req~ssr-wait-time-only-unsupported-refused~3`): setup refuses any configuration whose
backend lacks either interruption-absorbing time-only continuation OR bounded non-spinning
deadline finalization at equality; every admitted configuration yields a fresh wait loop. -/
theorem wait_setup_refuses_unsupported (c : WaitSetup) (deadline : Nat) :
    (admitWait c deadline = none ↔
      c.absorbsInterruptions = false ∨ c.boundedFinalization = false) ∧
    ∀ w, admitWait c deadline = some w →
      w.wakeLimit = c.wakeLimit ∧ w.stage = .initial ∧ w.passes = 0 := by
  cases h1 : c.absorbsInterruptions <;> cases h2 : c.boundedFinalization <;>
    simp [admitWait, h1, h2]

/-- Independent finalization-step invariant: `0` before `.done`, at most `1` at `.done`,
proved completely independently of `passes ≤ W + 3` (`req~ssr-wait-returns~5`). -/
def finalizationInv (s : WaitLoop) : Prop :=
  match s.stage with
  | .done _ => s.finalizationSteps ≤ 1
  | _ => s.finalizationSteps = 0

private theorem stepWait_preserves_finalizationInv (s : WaitLoop) (e : WaitEvent)
    (h : finalizationInv s) : finalizationInv (stepWait s e) := by
  unfold finalizationInv at h
  cases hs : s.stage <;> rw [hs] at h <;> dsimp only at h <;> cases e <;>
    simp only [stepWait, stepTimeOnly, hs] <;> (repeat' split) <;>
    (try simp only [finalizationInv, hs]) <;> omega

private theorem runWait_preserves_finalizationInv (s : WaitLoop) (es : List WaitEvent)
    (h : finalizationInv s) : finalizationInv (runWait s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (stepWait_preserves_finalizationInv s e h)

/-- (`req~ssr-wait-returns~5`): independently of `passes ≤ W + 3`, every wait trace executes at
most one bounded finalization transition out of `.atDeadline`. -/
theorem finalization_steps_le_one (deadline wakeLimit : Nat) (es : List WaitEvent) :
    (runWait { deadline, wakeLimit } es).finalizationSteps ≤ 1 := by
  have h := runWait_preserves_finalizationInv { deadline, wakeLimit } es rfl
  unfold finalizationInv at h
  cases hst : (runWait { deadline, wakeLimit } es).stage <;>
    rw [hst] at h <;> dsimp only at h <;> omega

/-- Every admitted step from `.atDeadline` terminates immediately to `.done _` in one bounded
finalization transition, adding zero passes. -/
theorem atDeadline_admitted_step_terminates (s : WaitLoop) (e : WaitEvent)
    (hAt : s.stage = .atDeadline) (hAdm : admittedWaitStep s e = true) :
    (∃ o, (stepWait s e).stage = .done o) ∧
    (stepWait s e).passes = s.passes ∧
    (stepWait s e).finalizationSteps = s.finalizationSteps + 1 := by
  cases e <;> simp only [admittedWaitStep, hAt] at hAdm
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hAdm
    simp only [stepWait, hAt]
    split
    · exact ⟨⟨.expired, rfl⟩, rfl, rfl⟩
    · split
      · exact ⟨⟨.ready, rfl⟩, rfl, rfl⟩
      · rcases hAdm with hGt | hR <;> simp_all
  · cases hAdm
  · simp [stepWait, hAt]
  · simp [stepWait, hAt]
  · simp [stepWait, hAt]
  · cases hAdm
  · cases hAdm
  · simp [stepWait, hAt]

/-- Repeated active equality checks (`.check t false` with `t ≤ D`) and extra backend waits or
sleeps are excluded once `.atDeadline` is reached (`req~ssr-wait-returns~5`). -/
theorem repeated_equality_check_rejected (s : WaitLoop) (t : Nat) (ready : Bool)
    (hAt : s.stage = .atDeadline) (hLe : t ≤ s.deadline) :
    admittedWaitStep s (.check t false) = false ∧
    admittedWaitStep s (.wake t ready) = false ∧
    admittedWaitStep s (.timerInterrupt t) = false ∧
    admittedWaitStep s (.timerResume t ready) = false := by
  simp [admittedWaitStep, hAt, Nat.not_lt.mpr hLe]

/-- (`req~ssr-wait-returns-on-wake~4`, `req~ssr-wait-wake-pass-limit-time-only~1`,
`req~ssr-wait-returns-on-peer-death~4`): while in the time-only continuation, spurious false wakes
are filtered with zero pass increment, timely observed readiness (`wake t true`, `t ≤ D`) commits
`.ready`, late observed readiness (`t > D`) expires, and peer death or send failure at `t ≤ D`
commits promptly. -/
theorem time_only_filters_wakes_preserves_peer_death (s : WaitLoop) (t : Nat)
    (hStage : s.stage = .timeOnly) (hTimely : t ≤ s.deadline) :
    stepWait s (.wake t false) = s ∧
    (stepWait s (.wake t true)).stage = .done .ready ∧
    (stepWait s (.wake (s.deadline + 1) true)).stage = .done .expired ∧
    (stepWait s (.peerDeath t)).stage = .done .peerDead ∧
    (stepWait s (.sendFail t)).stage = .done .sendFailed := by
  simp [stepWait, stepTimeOnly, hStage, Nat.not_lt.mpr hTimely]

/-- (`req~ssr-wait-returns~5`): a still-false check at `t = D` enters `.atDeadline`
without committing expiry, rejects repeated active equality checks, and allows a single bounded
finalization step for timely readiness, cancellation, peer death, terminal send failure, clock
failure or post-`D` expiry without adding extra passes. -/
theorem exact_deadline_commits_nothing (s : WaitLoop) (hInit : s.stage = .initial) :
    let mid := stepWait s (.check s.deadline false)
    mid.stage = .atDeadline ∧
    admittedWaitStep mid (.check s.deadline false) = false ∧
    (stepWait mid (.check s.deadline true)).stage = .done .ready ∧
    (stepWait mid (.cancel s.deadline)).stage = .done .cancelled ∧
    (stepWait mid (.peerDeath s.deadline)).stage = .done .peerDead ∧
    (stepWait mid (.sendFail s.deadline)).stage = .done .sendFailed ∧
    (stepWait mid .clockFail).stage = .done .expired ∧
    (stepWait mid (.check (s.deadline + 1) true)).stage = .done .expired := by
  simp [stepWait, admittedWaitStep, hInit]

/-- (`req~ssr-wait-returns~5`, `req~ssr-wait-returns-on-peer-death~4`): once a terminal
outcome is committed, any subsequent events preserve that commitment immutably. -/
theorem done_immutable (s : WaitLoop) (o : WaitOutcome) (es : List WaitEvent)
    (hDone : s.stage = .done o) : (runWait s es).stage = .done o := by
  induction es generalizing s with
  | nil => exact hDone
  | cons e es ih =>
    have hStep : stepWait s e = s := by simp [stepWait, hDone]
    exact ih (stepWait s e) (by rw [hStep]; exact hDone)

/-- Event-timeliness predicate: no failed clock read and every timestamp is at or before `D`. -/
def WaitEvent.timely (deadline : Nat) : WaitEvent → Prop
  | .check t _ | .wake t _ | .peerDeath t | .sendFail t | .cancel t
  | .timerInterrupt t | .timerResume t _ => t ≤ deadline
  | .clockFail => False

private theorem stepWait_deadline (s : WaitLoop) (e : WaitEvent) :
    (stepWait s e).deadline = s.deadline := by
  cases hs : s.stage <;> cases e <;> simp only [stepWait, stepTimeOnly, hs] <;> grind

private theorem stepWait_no_early_expiry (s : WaitLoop) (e : WaitEvent)
    (hNotExp : s.stage ≠ .done .expired) (hTimely : e.timely s.deadline) :
    (stepWait s e).stage ≠ .done .expired := by
  cases hs : s.stage <;> cases e <;>
    simp only [WaitEvent.timely] at hTimely <;>
    simp only [stepWait, stepTimeOnly, hs] <;>
    try (exfalso; exact hTimely)
  all_goals
    try (intro h; exact hNotExp (hs.trans h))
  all_goals
    repeat' split
    all_goals first | omega | (intro h; cases h) | (intro h; exact hNotExp (hs.trans h))

/-- (`req~ssr-wait-returns~5`, LRC-81): temporal outcome correctness — no sequence of
timely events (`t ≤ D`, no `clockFail`) can ever commit `.expired`. -/
theorem no_early_expiry (deadline wakeLimit : Nat) (es : List WaitEvent)
    (hAll : ∀ e ∈ es, e.timely deadline) :
    (runWait { deadline, wakeLimit } es).stage ≠ .done .expired := by
  suffices h : ∀ (s : WaitLoop) (ys : List WaitEvent),
      s.deadline = deadline → s.stage ≠ .done .expired →
      (∀ e ∈ ys, e.timely deadline) → (runWait s ys).stage ≠ .done .expired by
    exact h { deadline, wakeLimit } es rfl (by simp) hAll
  intro s ys hD hNE hYs
  induction ys generalizing s with
  | nil => exact hNE
  | cons e ys ih =>
    have he : e.timely s.deadline := hD ▸ hYs e (by simp)
    exact ih (stepWait s e) ((stepWait_deadline s e).trans hD)
      (stepWait_no_early_expiry s e hNE he) (fun x hx => hYs x (by simp [hx]))

/-- (`req~ssr-wait-returns~5`, `req~ssr-wait-returns-on-peer-death~4`): any terminal peer
death or send failure observed strictly after `D` while uncommitted commits `.expired`. -/
theorem late_terminal_expires (s : WaitLoop) (t : Nat)
    (hPending : ∀ o, s.stage ≠ .done o) (hLate : s.deadline < t) :
    (stepWait s (.peerDeath t)).stage = .done .expired ∧
    (stepWait s (.sendFail t)).stage = .done .expired ∧
    (stepWait s (.cancel t)).stage = .done .expired := by
  cases hs : s.stage with
  | done o => exact absurd hs (hPending o)
  | initial | notifying _ | timeOnly | atDeadline =>
    simp [stepWait, stepTimeOnly, hs, hLate]

-- Concrete Stage 5 SID, LRC-81 & S08 regression guards:
-- LRC-81 (`req~ssr-wait-returns~5`, `req~ssr-wait-returns-on-peer-death~4`):
-- W=0, D=10, early false timerResume at t=2 is absorbed and peerDeath at t=3 commits peerDead.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let tr := [ .check 0 false, .wake 1 false, .timerResume 2 false, .peerDeath 3 ]
  let r := runWait init tr
  admittedWaitTrace init tr && r.stage == .done .peerDead && r.passes == 2 &&
    r.finalizationSteps == 0
-- S08 original counterexample: W=0, D=10, check 0 false, wake 1 false, wake 9 true,
-- timerResume 11 false -> commits ready without a second timely observation.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let tr := [ .check 0 false, .wake 1 false, .wake 9 true, .timerResume 11 false ]
  let r := runWait init tr
  admittedWaitTrace init tr && r.stage == .done .ready && r.passes == 3 &&
    r.finalizationSteps == 0
-- S08 readiness at equality (10) succeeds; late first observation at 11 expires.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let r10 := runWait init [ .check 0 false, .wake 1 false, .wake 10 true, .timerResume 11 false ]
  let r11 := runWait init [ .check 0 false, .wake 1 false, .wake 11 true ]
  r10.stage == .done .ready && r11.stage == .done .expired
-- S08 repeated active equality trace is rejected by `admittedWaitTrace`.
#guard !admittedWaitTrace { deadline := 10, wakeLimit := 0 }
  [ .check 10 false, .check 10 false, .sendFail 10 ]
-- `req~ssr-wait-returns~5`: single bounded finalization at equality for sendFail, peerDeath,
-- cancel and clockFail (with 0 extra passes and finalizationSteps = 1).
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let trSend := [ .check 10 false, .sendFail 10, .check 11 true ]
  let trPeer := [ .check 10 false, .peerDeath 10 ]
  let trCanc := [ .check 10 false, .cancel 10 ]
  let trClk := [ .check 10 false, .clockFail ]
  admittedWaitTrace init trSend && (runWait init trSend).stage == .done .sendFailed &&
  (runWait init trSend).passes == 1 && (runWait init trSend).finalizationSteps == 1 &&
  admittedWaitTrace init trPeer && (runWait init trPeer).stage == .done .peerDead &&
  admittedWaitTrace init trCanc && (runWait init trCanc).stage == .done .cancelled &&
  admittedWaitTrace init trClk && (runWait init trClk).stage == .done .expired
-- `req~ssr-wait-returns-on-wake~4` & `req~ssr-bound-work-iterations~4`:
-- W=1 allows 1 re-entry, switching wake enters timeOnly, early false timerResume absorbed,
-- resumption at D enters atDeadline with total passes = W + 3 = 4, and post-D check finalizes once.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 1 }
  let tr := [ .check 1 false, .wake 2 false, .wake 3 false, .timerResume 4 false,
              .timerResume 10 false, .check 11 false ]
  let r := runWait init tr
  admittedWaitTrace init tr && r.stage == .done .expired && r.passes == 4 &&
    r.finalizationSteps == 1
-- `req~ssr-wait-time-only-unsupported-refused~3`: absent or false capability refused at setup.
#guard (admitWait { wakeLimit := 2, absorbsInterruptions := true } 10).isNone
#guard (admitWait { wakeLimit := 2, boundedFinalization := true } 10).isNone
#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := true, boundedFinalization := false } 10).isNone
#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := false, boundedFinalization := true } 10).isNone
#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := true, boundedFinalization := true } 10).isSome

end UPProtocol.Safety
