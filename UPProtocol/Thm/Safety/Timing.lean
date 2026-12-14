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

/-- (`req~ssr-qos-arrival-pull~2`, CA-14-B04 interface): a fresh, stamp-valid pull report
advances the monitor exactly once at its emitted report tick, with no latency or actual-time
order premise. -/
theorem report_recorded_at_emission (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp : a.actual ≤ a.recorded) (ordered : s.now ≤ a.recorded) :
    let m := recordReport t limit s a early
    m.serial = s.serial + 1 ∧ m.origin = a.recorded ∧ m.now = a.recorded ∧
      m.credited = false := by
  simp [recordReport, monitorStep, checkGap, Nat.not_lt.mpr ordered, Nat.not_lt.mpr stamp]
  split <;> simp

@[simp] private theorem stepWait_stage (s : WaitLoop) (e : WaitEvent) :
    (stepWait s e).stage = (decideWait s (s.normalize e)).stage := rfl

@[simp] private theorem stepWait_passes (s : WaitLoop) (e : WaitEvent) :
    (stepWait s e).passes = (decideWait s (s.normalize e)).passes := rfl

@[simp] private theorem stepWait_finalizationSteps (s : WaitLoop) (e : WaitEvent) :
    (stepWait s e).finalizationSteps = (decideWait s (s.normalize e)).finalizationSteps := rfl

@[simp] private theorem stepWait_clock (s : WaitLoop) (e : WaitEvent) :
    (stepWait s e).clock = s.clock.observe (s.normalize e) := rfl

private theorem decideWait_fixed (s : WaitLoop) (e : WaitEvent) :
    (decideWait s e).deadline = s.deadline ∧ (decideWait s e).wakeLimit = s.wakeLimit := by
  cases hs : s.stage <;> cases e <;>
    simp only [decideWait, stepTimeOnly, resumeTimeOnly, hs] <;> grind

@[simp] private theorem stepWait_deadline (s : WaitLoop) (e : WaitEvent) :
    (stepWait s e).deadline = s.deadline := (decideWait_fixed s _).1

@[simp] private theorem stepWait_wakeLimit (s : WaitLoop) (e : WaitEvent) :
    (stepWait s e).wakeLimit = s.wakeLimit := (decideWait_fixed s _).2

/-- A reading that is not a rollback passes the boundary unchanged. -/
private theorem normalize_ok (s : WaitLoop) (e : WaitEvent)
    (ok : e.reading.any s.clock.rollback = false) : s.normalize e = e := by
  unfold WaitLoop.normalize
  cases h : e.reading <;> simp_all

/-- A non-rollback step is the decision on the raw event with its reading held. -/
private theorem stepWait_ok (s : WaitLoop) (e : WaitEvent)
    (ok : e.reading.any s.clock.rollback = false) :
    stepWait s e = { decideWait s e with clock := s.clock.observe e } := by
  unfold stepWait
  rw [normalize_ok s e ok]

/-- Readings with no clock observation leave the loop unchanged when the decision does. -/
private theorem stepWait_eq_self (s : WaitLoop) (e : WaitEvent) (hr : e.reading = none)
    (hd : decideWait s e = s) : stepWait s e = s := by
  rw [stepWait_ok s e (by simp [hr]), hd]
  simp [DeadlineClock.observe, hr]

/-- Inductive accounting invariant for the blocking non-idle wait (`W + 3` recheck passes). -/
def waitLoopInv (s : WaitLoop) : Prop :=
  match s.stage with
  | .initial => s.passes = 0
  | .notifying r => r ≤ s.wakeLimit ∧ s.passes ≤ 1 + r
  | .timeOnly => s.passes ≤ s.wakeLimit + 2
  | .atDeadline => s.passes ≤ s.wakeLimit + 3
  | .done _ => s.passes ≤ s.wakeLimit + 3

private theorem decideWait_preserves_inv (s : WaitLoop) (e : WaitEvent) (h : waitLoopInv s) :
    waitLoopInv (decideWait s e) := by
  unfold waitLoopInv at h
  cases hs : s.stage <;> rw [hs] at h <;> dsimp only at h <;> cases e <;>
    simp only [decideWait, stepTimeOnly, resumeTimeOnly, hs] <;> (repeat' split) <;>
    (try simp only [waitLoopInv, hs]) <;> omega

private theorem stepWait_preserves_inv (s : WaitLoop) (e : WaitEvent) (h : waitLoopInv s) :
    waitLoopInv (stepWait s e) := by
  have hd := decideWait_preserves_inv s (s.normalize e) h
  unfold waitLoopInv at hd ⊢
  rw [stepWait_stage, stepWait_passes, stepWait_wakeLimit]
  rw [(decideWait_fixed s _).2] at hd
  exact hd

private theorem runWait_preserves_inv (s : WaitLoop) (es : List WaitEvent) (h : waitLoopInv s) :
    waitLoopInv (runWait s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (stepWait_preserves_inv s e h)

private theorem runWait_wakeLimit (s : WaitLoop) (es : List WaitEvent) :
    (runWait s es).wakeLimit = s.wakeLimit := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact (ih (stepWait s e)).trans (stepWait_wakeLimit s e)

/-- (`req~ssr-bound-work-iterations~4`, `req~ssr-wait-wake-pass-limit-time-only~1`):
for ANY event trace of arbitrary length, the pass counter of a blocking non-idle wait never
exceeds the whole-call bound `W + 3`. `passes_count_rechecks` ties it to actual rechecks. -/
theorem wait_passes_bounded (deadline wakeLimit : Nat) (es : List WaitEvent) :
    (runWait { deadline, wakeLimit } es).passes ≤ wakeLimit + 3 := by
  have h := runWait_preserves_inv { deadline, wakeLimit } es rfl
  have hLim := runWait_wakeLimit { deadline, wakeLimit } es
  unfold waitLoopInv at h
  rw [hLim] at h
  cases hst : (runWait { deadline, wakeLimit } es).stage <;>
    rw [hst] at h <;> dsimp only at h <;> omega

/-- Stages whose state-and-time rechecks are wait-loop passes. -/
def WaitStage.passStage : WaitStage → Bool
  | .initial | .notifying _ | .timeOnly => true
  | .atDeadline | .done _ => false

/-- Actual element rechecks (normalized `check`, `wake` and non-internal `timerResume`
observations) performed in pass stages along a trace. Filtered signals and interruptions
observe nothing. -/
def passRechecks (s : WaitLoop) : List WaitEvent → Nat
  | [] => 0
  | e :: es =>
    (if s.stage.passStage && (s.normalize e).recheck s.deadline then 1 else 0) +
      passRechecks (stepWait s e) es

private theorem decideWait_charges (s : WaitLoop) (e : WaitEvent)
    (h : admittedDecision s e = true) :
    (decideWait s e).passes =
      s.passes + (if s.stage.passStage && e.recheck s.deadline then 1 else 0) := by
  cases hs : s.stage <;> cases e <;>
    simp only [admittedDecision, hs] at h <;>
    simp only [decideWait, stepTimeOnly, resumeTimeOnly, WaitStage.passStage,
      WaitEvent.recheck, hs] <;>
    (repeat' split) <;> simp_all <;> omega

/-- (`req~ssr-bound-work-iterations~4`, CA-14-B02): on every admitted trace the pass counter
charges exactly the actual rechecks, so no recheck can be treated as an unobserved signal. -/
theorem passes_count_rechecks (s : WaitLoop) (es : List WaitEvent)
    (h : admittedWaitTrace s es = true) :
    (runWait s es).passes = s.passes + passRechecks s es := by
  induction es generalizing s with
  | nil => simp [runWait, passRechecks]
  | cons e es ih =>
    simp only [admittedWaitTrace, Bool.and_eq_true] at h
    have step := decideWait_charges s (s.normalize e) h.1
    have rest := ih (stepWait s e) h.2
    change (runWait (stepWait s e) es).passes = _ at rest
    show (runWait (stepWait s e) es).passes = _
    rw [rest, stepWait_passes, step, passRechecks]
    omega

/-- (`req~ssr-bound-work-iterations~4`, `req~ssr-wait-wake-pass-limit-time-only~1`): the actual
rechecks of every admitted trace, however many filtered signals or interruptions it carries,
stay within `W + 3`. -/
theorem admitted_rechecks_bounded (deadline wakeLimit : Nat) (es : List WaitEvent)
    (h : admittedWaitTrace { deadline, wakeLimit } es = true) :
    passRechecks { deadline, wakeLimit } es ≤ wakeLimit + 3 := by
  have hc := passes_count_rechecks { deadline, wakeLimit } es h
  have hb := wait_passes_bounded deadline wakeLimit es
  simp only at hc
  omega

/-- (`req~ssr-wait-wake-pass-limit-time-only~1`): in the time-only continuation a filtered
signal and an OS interruption change nothing, while a still-false wake or check strictly before
`D` is an actual recheck and is not admitted. -/
theorem time_only_filters_signals_rejects_rechecks (s : WaitLoop) (t : Nat)
    (hStage : s.stage = .timeOnly) (hEarly : t < s.deadline) (hRead : s.clock.rollback t = false) :
    stepWait s .signal = s ∧ stepWait s (.timerInterrupt t) = s ∧
    admittedWaitStep s .signal = true ∧
    admittedWaitStep s (.wake t false) = false ∧
    admittedWaitStep s (.check t false) = false := by
  refine ⟨stepWait_eq_self s _ rfl (by simp [decideWait, stepTimeOnly, hStage]),
    stepWait_eq_self s _ rfl (by simp [decideWait, stepTimeOnly, hStage]), ?_⟩
  simp [admittedWaitStep, admittedDecision, WaitLoop.normalize, WaitEvent.reading, hStage,
    hEarly, hRead]

/-- (`req~ssr-wait-returns-on-wake~4`, `req~ssr-wait-wake-pass-limit-time-only~1`,
`req~ssr-wait-returns-on-peer-death~4`): while in the time-only continuation, filtered signals
cost zero passes, timely observed readiness (`wake t true`, `t ≤ D`) commits `.ready`, late
observed readiness (`t > D`) expires, and peer death or send failure at `t ≤ D` commits promptly,
for successful readings that do not roll back the held one. -/
theorem time_only_filters_wakes_preserves_peer_death (s : WaitLoop) (t : Nat)
    (hStage : s.stage = .timeOnly) (hTimely : t ≤ s.deadline)
    (hRead : s.clock.held.all (· ≤ t) = true) :
    stepWait s .signal = s ∧
    (stepWait s (.wake t true)).stage = .done .ready ∧
    (stepWait s (.wake (s.deadline + 1) true)).stage = .done .expired ∧
    (stepWait s (.peerDeath t)).stage = .done .peerDead ∧
    (stepWait s (.sendFail t)).stage = .done .sendFailed := by
  have h1 : s.clock.rollback t = false := by
    cases hh : s.clock.held <;> simp_all [DeadlineClock.rollback]
  have h2 : s.clock.rollback (s.deadline + 1) = false := by
    cases hh : s.clock.held <;> simp_all [DeadlineClock.rollback] <;> omega
  have h3 : ¬ s.deadline + 1 < s.deadline := by omega
  refine ⟨stepWait_eq_self s _ rfl (by simp [decideWait, stepTimeOnly, hStage]), ?_⟩
  simp [WaitLoop.normalize, WaitEvent.reading, decideWait, stepTimeOnly, resumeTimeOnly,
    hStage, h1, h2, h3, Nat.not_lt.mpr hTimely]

/-- (`req~ssr-wait-returns~5`, CA-14-B02): every spelling of the time-only recheck (`check`,
`wake`, `timerResume`) takes the same charged decision: still false at `D` enters
`.atDeadline`, at `D + 1` expires. -/
theorem time_only_resumption_spellings (s : WaitLoop) (ready : Bool)
    (hStage : s.stage = .timeOnly) (hRead : s.clock.held.all (· ≤ s.deadline) = true) :
    (∀ e ∈ [WaitEvent.check s.deadline false, .wake s.deadline false,
        .timerResume s.deadline false],
      (stepWait s e).stage = .atDeadline ∧ (stepWait s e).passes = s.passes + 1 ∧
      admittedWaitStep s e = true) ∧
    (∀ e ∈ [WaitEvent.check (s.deadline + 1) ready, .wake (s.deadline + 1) ready,
        .timerResume (s.deadline + 1) ready],
      (stepWait s e).stage = .done .expired ∧ (stepWait s e).passes = s.passes + 1 ∧
      admittedWaitStep s e = true) := by
  have h1 : s.clock.rollback s.deadline = false := by
    cases hh : s.clock.held <;> simp_all [DeadlineClock.rollback]
  have h2 : s.clock.rollback (s.deadline + 1) = false := by
    cases hh : s.clock.held <;> simp_all [DeadlineClock.rollback] <;> omega
  have h3 : ¬ s.deadline + 1 < s.deadline := by omega
  refine ⟨?_, ?_⟩ <;> intro e he <;> simp only [List.mem_cons, List.not_mem_nil] at he <;>
    rcases he with rfl | rfl | rfl | h <;> (try exact absurd h id) <;>
    simp [admittedWaitStep, admittedDecision, decideWait, stepTimeOnly, resumeTimeOnly,
      WaitLoop.normalize, WaitEvent.reading, hStage, h1, h2, h3]

/-- (`req~ssr-wait-wake-pass-limit-time-only~1`): a non-terminal OS interruption of
the time-only continuation is absorbed internally: it changes no state and consumes no pass. -/
theorem time_only_absorbs_interruptions (s : WaitLoop) (t : Nat) (hStage : s.stage = .timeOnly) :
    stepWait s (.timerInterrupt t) = s :=
  stepWait_eq_self s _ rfl (by simp [decideWait, stepTimeOnly, hStage])

/-- (`req~ssr-wait-wake-pass-limit-time-only~1`, `req~ssr-wait-returns~5`, LRC-81):
an early false timer resumption strictly before `D` in the time-only continuation is absorbed
internally: it neither commits premature expiry nor consumes the final resumption pass; only its
successful reading is held. -/
theorem early_false_timer_resume_absorbed (s : WaitLoop) (t : Nat)
    (hStage : s.stage = .timeOnly) (hEarly : t < s.deadline) (hRead : s.clock.rollback t = false) :
    stepWait s (.timerResume t false) = { s with clock := s.clock.hold t } := by
  rw [stepWait_ok s _ (by simp [WaitEvent.reading, hRead])]
  simp [decideWait, stepTimeOnly, resumeTimeOnly, DeadlineClock.observe, WaitEvent.reading,
    hStage, hEarly]

/-- (`req~ssr-wait-returns-on-peer-death~4`, `req~ssr-wait-returns~5`, LRC-81):
an early false resumption strictly before `D` in `timeOnly` cannot suppress a subsequent timely
peer death (or terminal send failure) read on the same clock without rollback. -/
theorem early_resume_preserves_peer_death (s : WaitLoop) (t1 t2 : Nat)
    (hStage : s.stage = .timeOnly) (hEarly : t1 < s.deadline) (hTimely : t2 ≤ s.deadline)
    (hRead : s.clock.rollback t1 = false) (hOrder : t1 ≤ t2) :
    let mid := stepWait s (.timerResume t1 false)
    mid.stage = .timeOnly ∧ mid.passes = s.passes ∧
    (stepWait mid (.peerDeath t2)).stage = .done .peerDead ∧
    (stepWait mid (.sendFail t2)).stage = .done .sendFailed := by
  intro mid
  have hm : mid = { s with clock := s.clock.hold t1 } :=
    early_false_timer_resume_absorbed s t1 hStage hEarly hRead
  have h2 : (s.clock.hold t1).rollback t2 = false := by
    simp [DeadlineClock.rollback, DeadlineClock.hold]; omega
  rw [hm, stepWait_ok _ (.peerDeath t2) (by simp [WaitEvent.reading, h2]),
    stepWait_ok _ (.sendFail t2) (by simp [WaitEvent.reading, h2])]
  simp [decideWait, stepTimeOnly, hStage, Nat.not_lt.mpr hTimely]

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

private theorem decideWait_preserves_finalizationInv (s : WaitLoop) (e : WaitEvent)
    (h : finalizationInv s) : finalizationInv (decideWait s e) := by
  unfold finalizationInv at h
  cases hs : s.stage <;> rw [hs] at h <;> dsimp only at h <;> cases e <;>
    simp only [decideWait, stepTimeOnly, resumeTimeOnly, hs] <;> (repeat' split) <;>
    (try simp only [finalizationInv, hs]) <;> omega

private theorem runWait_preserves_finalizationInv (s : WaitLoop) (es : List WaitEvent)
    (h : finalizationInv s) : finalizationInv (runWait s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    have hd := decideWait_preserves_finalizationInv s (s.normalize e) h
    unfold finalizationInv at hd ⊢
    rw [stepWait_stage, stepWait_finalizationSteps]
    exact hd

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
  rw [stepWait_stage, stepWait_passes, stepWait_finalizationSteps]
  unfold admittedWaitStep at hAdm
  generalize s.normalize e = e' at hAdm ⊢
  cases e' <;> simp only [admittedDecision, hAt] at hAdm <;>
    simp only [decideWait, hAt] <;> (repeat' split) <;> simp_all

/-- Repeated active equality checks (`.check t false` with `t ≤ D`) and extra backend waits or
sleeps are excluded once `.atDeadline` is reached (`req~ssr-wait-returns~5`); a rollback
reading instead fails the read. -/
theorem repeated_equality_check_rejected (s : WaitLoop) (t : Nat) (ready : Bool)
    (hAt : s.stage = .atDeadline) (hLe : t ≤ s.deadline) (hRead : s.clock.rollback t = false) :
    admittedWaitStep s (.check t false) = false ∧
    admittedWaitStep s (.wake t ready) = false ∧
    admittedWaitStep s (.timerInterrupt t) = false ∧
    admittedWaitStep s (.timerResume t ready) = false ∧
    admittedWaitStep s .signal = false := by
  simp [admittedWaitStep, admittedDecision, WaitLoop.normalize, WaitEvent.reading, hAt, hRead,
    Nat.not_lt.mpr hLe]

/-- (`req~ssr-wait-returns~5`): a still-false check at `t = D` enters `.atDeadline`
without committing expiry, rejects repeated active equality checks, and allows a single bounded
finalization step for timely readiness, cancellation, peer death, terminal send failure, clock
failure or post-`D` expiry without adding extra passes. -/
theorem exact_deadline_commits_nothing (s : WaitLoop) (hInit : s.stage = .initial)
    (hFresh : s.clock.held = none) :
    let mid := stepWait s (.check s.deadline false)
    mid.stage = .atDeadline ∧
    admittedWaitStep mid (.check s.deadline false) = false ∧
    (stepWait mid (.check s.deadline true)).stage = .done .ready ∧
    (stepWait mid (.cancel s.deadline)).stage = .done .cancelled ∧
    (stepWait mid (.peerDeath s.deadline)).stage = .done .peerDead ∧
    (stepWait mid (.sendFail s.deadline)).stage = .done .sendFailed ∧
    (stepWait mid .clockFail).stage = .done .expired ∧
    (stepWait mid (.check (s.deadline + 1) true)).stage = .done .expired := by
  simp [stepWait, decideWait, admittedWaitStep, admittedDecision, WaitLoop.normalize,
    WaitEvent.reading, DeadlineClock.observe, DeadlineClock.hold, DeadlineClock.rollback,
    hInit, hFresh, Nat.not_lt.mpr (Nat.le_succ s.deadline)]

/-- (`req~ssr-wait-returns~5`, `req~ssr-wait-returns-on-peer-death~4`): once a terminal
outcome is committed, any subsequent events, including rollback readings, preserve that
commitment immutably. -/
theorem done_immutable (s : WaitLoop) (o : WaitOutcome) (es : List WaitEvent)
    (hDone : s.stage = .done o) : (runWait s es).stage = .done o := by
  induction es generalizing s with
  | nil => exact hDone
  | cons e es ih =>
    apply ih (stepWait s e)
    rw [stepWait_stage]
    simp [decideWait, hDone]

/-- (`req~ssr-platform-monotonic-rollback~1`, `req~ssr-clock-failure-expired~1`, CA-14-B03):
in every pending stage a monotonic reading earlier than the held one of the same instance is a
failed read. The wait expires before any readiness or terminal event is considered, and the
rollback reading is not held. -/
theorem monotonic_rollback_expires (s : WaitLoop) (e : WaitEvent) (t h : Nat)
    (hPending : ∀ o, s.stage ≠ .done o) (hKind : s.clock.kind = .monotonic)
    (hHeld : s.clock.held = some h) (hRead : e.reading = some t) (hBack : t < h) :
    (stepWait s e).stage = .done .expired ∧ (stepWait s e).clock = s.clock := by
  have hr : s.clock.rollback t = true := by simp [DeadlineClock.rollback, hKind, hHeld, hBack]
  have hn : s.normalize e = .clockFail := by simp [WaitLoop.normalize, hRead, hr]
  rw [stepWait_stage, stepWait_clock, hn]
  refine ⟨?_, by simp [DeadlineClock.observe, WaitEvent.reading]⟩
  cases hs : s.stage with
  | done o => exact absurd hs (hPending o)
  | initial | notifying _ | timeOnly | atDeadline => simp [decideWait, stepTimeOnly, hs]

/-- (`req~ssr-clock-wall-adjustment-not-rollback~1`): a backward wall-clock reading is an
ordinary adjustment, never a rollback, so the boundary passes it unchanged. -/
theorem wall_adjustment_not_rollback (s : WaitLoop) (e : WaitEvent)
    (hKind : s.clock.kind = .wall) : s.normalize e = e := by
  apply normalize_ok
  cases e <;> simp [WaitEvent.reading, DeadlineClock.rollback, hKind]

/-- Event-timeliness predicate: no failed clock read and every timestamp is at or before `D`. -/
def WaitEvent.timely (deadline : Nat) : WaitEvent → Prop
  | .check t _ | .wake t _ | .peerDeath t | .sendFail t | .cancel t
  | .timerInterrupt t | .timerResume t _ => t ≤ deadline
  | .clockFail => False
  | .signal => True

/-- Every reading of the trace is a successful comparable read: no monotonic rollback against
the readings held so far. -/
def successfulReads (c : DeadlineClock) : List WaitEvent → Bool
  | [] => true
  | e :: es => !(e.reading.any c.rollback) && successfulReads (c.observe e) es

private theorem decideWait_no_early_expiry (s : WaitLoop) (e : WaitEvent)
    (hNotExp : s.stage ≠ .done .expired) (hTimely : e.timely s.deadline) :
    (decideWait s e).stage ≠ .done .expired := by
  cases hs : s.stage <;> cases e <;>
    simp only [WaitEvent.timely] at hTimely <;>
    simp only [decideWait, stepTimeOnly, resumeTimeOnly, hs] <;>
    try (exfalso; exact hTimely)
  all_goals
    try (intro h; exact hNotExp (hs.trans h))
  all_goals
    repeat' split
    all_goals first | omega | (intro h; cases h) | (intro h; exact hNotExp (hs.trans h))

/-- (`req~ssr-wait-returns~5`, LRC-81, CA-14-B03): temporal outcome correctness over
normalized successful reads — no sequence of timely events (`t ≤ D`, no `clockFail`) whose
readings never roll back the held monotonic reading can commit `.expired`. -/
theorem no_early_expiry (deadline wakeLimit : Nat) (es : List WaitEvent)
    (hAll : ∀ e ∈ es, e.timely deadline) (hReads : successfulReads {} es = true) :
    (runWait { deadline, wakeLimit } es).stage ≠ .done .expired := by
  suffices h : ∀ (s : WaitLoop) (ys : List WaitEvent),
      s.deadline = deadline → s.stage ≠ .done .expired →
      (∀ e ∈ ys, e.timely deadline) → successfulReads s.clock ys = true →
      (runWait s ys).stage ≠ .done .expired by
    exact h { deadline, wakeLimit } es rfl (by simp) hAll hReads
  intro s ys hD hNE hYs hR
  induction ys generalizing s with
  | nil => exact hNE
  | cons e ys ih =>
    simp only [successfulReads, Bool.and_eq_true, Bool.not_eq_true'] at hR
    have he : e.timely s.deadline := hD ▸ hYs e (by simp)
    have hn := normalize_ok s e hR.1
    apply ih (stepWait s e) ((stepWait_deadline s e).trans hD)
    · rw [stepWait_stage, hn]; exact decideWait_no_early_expiry s e hNE he
    · exact fun x hx => hYs x (by simp [hx])
    · rw [stepWait_clock, hn]; exact hR.2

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
    simp only [stepWait_stage, WaitLoop.normalize, WaitEvent.reading]
    by_cases hr : s.clock.rollback t = true <;>
      simp [hr, decideWait, stepTimeOnly, hs, hLate]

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

-- CA-14-B02 (P03): a wake recheck at `D + 1` in timeOnly now expires with one charged pass.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let tr := [ .check 0 false, .wake 1 false, .wake 11 false ]
  let r := runWait init tr
  admittedWaitTrace init tr && r.stage == .done .expired && r.passes == 3 &&
    passRechecks init tr == 3
-- CA-14-B02 (P04, P53): both spellings of a still-false recheck at `D` enter `.atDeadline`
-- with one charged pass; any further wake, interruption or resumption is rejected.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let pre : List WaitEvent := [ .check 0 false, .wake 1 false ]
  let rw := runWait init (pre ++ [ .wake 10 false ])
  let rr := runWait init (pre ++ [ .timerResume 10 false ])
  let rc := runWait init (pre ++ [ .check 10 false ])
  rw.stage == .atDeadline && rr.stage == .atDeadline && rc.stage == .atDeadline &&
  rw.passes == 3 && rr.passes == 3 && rc.passes == 3 &&
  !admittedWaitTrace init (pre ++ [ .wake 10 false, .wake 10 false ]) &&
  !admittedWaitTrace init (pre ++ [ .wake 10 false, .timerInterrupt 10 ]) &&
  !admittedWaitTrace init (pre ++ [ .wake 10 false, .wake 10 true ]) &&
  !admittedWaitTrace init (pre ++ [ .timerResume 10 false, .wake 10 true ]) &&
  admittedWaitTrace init (pre ++ [ .wake 10 false, .check 10 true ])
-- CA-14-B02 (P60): 100 still-false wake rechecks before `D` are not admitted, whereas 100
-- filtered signals are admitted and cost zero passes and zero rechecks.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let pre : List WaitEvent := [ .check 0 false, .wake 1 false ]
  let post : List WaitEvent := [ .timerResume 10 false, .check 11 false ]
  let flood := pre ++ List.replicate 100 (WaitEvent.wake 2 false) ++ post
  let quiet := pre ++ List.replicate 100 WaitEvent.signal ++ post
  let r := runWait init quiet
  !admittedWaitTrace init flood && admittedWaitTrace init quiet &&
    r.stage == .done .expired && r.passes == 3 && passRechecks init quiet == 3 &&
    r.finalizationSteps == 1
-- CA-14-B02: a still-false check strictly before `D` in timeOnly is a rejected recheck.
#guard !admittedWaitTrace { deadline := 10, wakeLimit := 0 }
  [ .check 0 false, .wake 1 false, .check 5 false ]
-- CA-14-B03 (P06, P52): a comparable monotonic rollback is a failed read before readiness, in
-- the notifying and the `.atDeadline` stage; the outcome stays expired on later readiness.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let a := runWait init [ .check 8 false, .wake 7 true ]
  let b := runWait init [ .check 10 false, .check 9 true ]
  let c := runWait init [ .check 0 false, .wake 5 false, .timerResume 4 true ]
  let d := runWait init [ .check 8 false, .wake 7 true, .wake 9 true ]
  a.stage == .done .expired && b.stage == .done .expired && c.stage == .done .expired &&
  d.stage == .done .expired && a.clock.held == some 8 &&
  admittedWaitTrace init [ .check 8 false, .wake 7 true ] &&
  admittedWaitTrace init [ .check 10 false, .check 9 true ]
-- CA-14-B03 controls: an explicit clockFail expires; equal readings are not rollback; a prior
-- commitment survives a later rollback; a wall-clock backward adjustment is processed normally.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let wall : WaitLoop := { init with clock := { kind := .wall } }
  (runWait init [ .check 8 false, .clockFail, .wake 9 true ]).stage == .done .expired &&
  (runWait init [ .check 8 false, .wake 8 true ]).stage == .done .ready &&
  (runWait init [ .check 5 true, .check 3 true ]).stage == .done .ready &&
  (runWait wall [ .check 8 false, .wake 7 true ]).stage == .done .ready &&
  (runWait wall [ .check 10 false, .check 9 true ]).stage == .done .ready
-- CA-14-B03 identity: only a held reading of the same clock instance is comparable.
#guard
  let base : DeadlineClock := { source := 1 }
  let same : WaitLoop := { deadline := 10, wakeLimit := 0, clock := base.adopt 1 8 }
  let other : WaitLoop := { deadline := 10, wakeLimit := 0, clock := base.adopt 2 8 }
  (runWait same [ .check 7 true ]).stage == .done .expired &&
  (runWait other [ .check 7 true ]).stage == .done .ready &&
  ((base.adopt 1 8).adopt 1 3).held == some 8
-- CA-14-B03: internal interruptions and filtered signals carry no clock reading.
#guard
  let s : WaitLoop := runWait { deadline := 10, wakeLimit := 0 } [ .check 0 false, .wake 6 false ]
  (stepWait s (.timerInterrupt 2)).clock == s.clock && (stepWait s .signal).clock == s.clock &&
  (stepWait s (.timerInterrupt 2)).stage == .timeOnly
-- CA-14-B04 interface (P31, P32, P56, P65): a fresh report recorded one tick after its latency
-- promise still advances the monitor at emission; the late report is a separate claim, and the
-- later service at 1051 finds no false miss. Reversed actual times advance twice.
private def reportTiming : Timing :=
  { clock := { nsPerTick := 1, maxDuration := 4096 }, binding := .pull true,
    deadline := 1024, latency := 24, resolution := 2, publication := none }
#guard
  let t := reportTiming
  let m := recordReport t 10 (enterMonitor 0) { actual := 1, recorded := 26 } false
  let served := monitorStep t 10 m 1051 (.check m.serial false)
  let r := recordReport t 10 (recordReport t 10 (enterMonitor 0)
    { actual := 5, recorded := 5 } false) { actual := 4, recorded := 6 } false
  deadlineError t == none && m.serial == 1 && m.origin == 26 &&
    lateReport t { actual := 1, recorded := 26 } && served.count.value == 0 && r.serial == 2

end UPProtocol.Safety
