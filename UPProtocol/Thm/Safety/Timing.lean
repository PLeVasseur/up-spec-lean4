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
  obtain ⟨v, sat⟩ := c
  cases full
  cases sat <;> simp [Count.bump]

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
    by_cases hs : s.count.saturated = true
    · simp [Count.bump, hs]
    by_cases h : n ≤ s.count.value + 1
    · simp [Count.bump, hs, h]
    · simp [Count.bump, hs, h, Nat.min_eq_right (by omega : s.count.value + 1 ≤ n)]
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
    (stepWait s e).clock =
      if admittedDecision s (s.normalize e) then s.clock.observe (s.normalize e) else s.clock :=
  rfl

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
    stepWait s e = { decideWait s e with
      clock := if admittedDecision s e then s.clock.observe e else s.clock } := by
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
    admittedDecision, hStage, hEarly]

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

/-- Repeated active still-false rechecks (`.check t false`, `.wake t false` with `t ≤ D`) and
extra backend waits or sleeps are excluded once `.atDeadline` is reached
(`req~ssr-wait-returns~5`); a rollback reading instead fails the read. -/
theorem repeated_equality_check_rejected (s : WaitLoop) (t : Nat) (ready : Bool)
    (hAt : s.stage = .atDeadline) (hLe : t ≤ s.deadline) (hRead : s.clock.rollback t = false) :
    admittedWaitStep s (.check t false) = false ∧
    admittedWaitStep s (.wake t false) = false ∧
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

/-- `c'` holds no monotonic reading later than `c` does, on the same clock kind. -/
private def clockBelow (c' c : DeadlineClock) : Prop :=
  c'.kind = c.kind ∧ (c.kind = .monotonic → ∀ h', c'.held = some h' → ∃ h, c.held = some h ∧ h' ≤ h)

private theorem clockBelow_refl (c : DeadlineClock) : clockBelow c c :=
  ⟨rfl, fun _ h' hh => ⟨h', hh, Nat.le_refl _⟩⟩

private theorem clockBelow_rollback {c' c : DeadlineClock} (hb : clockBelow c' c) (t : Nat)
    (hr : c'.rollback t = true) : c.rollback t = true := by
  obtain ⟨hk, hh⟩ := hb
  simp only [DeadlineClock.rollback, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true,
    decide_eq_true_eq] at hr ⊢
  obtain ⟨hm, h', held', lt⟩ := hr
  obtain ⟨h, held, le⟩ := hh (hk ▸ hm) h' held'
  exact ⟨hk ▸ hm, h, held, by omega⟩

private theorem clockBelow_observe {c' c : DeadlineClock} (hb : clockBelow c' c)
    (e : WaitEvent) : clockBelow (c'.observe e) (c.observe e) := by
  unfold DeadlineClock.observe
  cases e.reading with
  | none => exact hb
  | some t =>
    exact ⟨hb.1, fun _ h' hh => ⟨t, rfl, by simp [DeadlineClock.hold] at hh; omega⟩⟩

private theorem successfulReads_below {c' c : DeadlineClock} (hb : clockBelow c' c)
    (es : List WaitEvent) (h : successfulReads c es = true) : successfulReads c' es = true := by
  induction es generalizing c' c with
  | nil => rfl
  | cons e es ih =>
    simp only [successfulReads, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨?_, ih (clockBelow_observe hb e) h.2⟩
    cases hr : e.reading with
    | none => simp
    | some t =>
      have h1 := h.1
      rw [hr] at h1
      simp only [Option.any_some] at h1 ⊢
      cases hc : c'.rollback t
      · rfl
      · exact absurd (clockBelow_rollback hb t hc) (by simp [h1])

/-- A non-rollback reading never lowers the held monotonic reading. -/
private theorem clockBelow_held (c : DeadlineClock) (e : WaitEvent)
    (ok : e.reading.any c.rollback = false) : clockBelow c (c.observe e) := by
  unfold DeadlineClock.observe
  cases hr : e.reading with
  | none => exact clockBelow_refl c
  | some t =>
    refine ⟨rfl, fun hm h' hh => ⟨t, rfl, ?_⟩⟩
    rw [hr] at ok
    have hk : c.kind = .monotonic := by simpa [DeadlineClock.hold] using hm
    simp [DeadlineClock.rollback, hk, hh] at ok
    omega

/-- Successful reads survive one step, whether or not the step adopts its reading. -/
private theorem successfulReads_step (s : WaitLoop) (e : WaitEvent) (ys : List WaitEvent)
    (ok : e.reading.any s.clock.rollback = false)
    (rest : successfulReads (s.clock.observe e) ys = true) :
    successfulReads (stepWait s e).clock ys = true := by
  rw [stepWait_clock, normalize_ok s e ok]
  split
  · exact rest
  · exact successfulReads_below (clockBelow_held s.clock e ok) ys rest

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
    · exact successfulReads_step s e ys hR.1 hR.2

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
-- with one charged pass; any further still-false wake, interruption or resumption is rejected,
-- while a timely ready wake is the acceptance event (`req~ssr-wait-acceptance-event~1`).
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
  admittedWaitTrace init (pre ++ [ .wake 10 false, .wake 10 true ]) &&
  admittedWaitTrace init (pre ++ [ .timerResume 10 false, .wake 10 true ]) &&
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

/-! ## `HAMMER-FIX-B` `H2-11a`: sticky fault-counter saturation -/

/-- (`H2-11a`, `req~ssr-fault-counter-stays-saturated~1`): a saturated count stays exactly where
it saturated under every further credit and every ceiling. -/
theorem bump_saturated_fixed (c : Count) (limit : Nat) (sat : c.saturated = true) :
    c.bump limit = c := by
  simp [Count.bump, sat]

/-- (`H2-11a`, `req~ssr-qos-miss-count-saturates~1`): the saturation flag is the monotone
disjunction of the prior flag and reaching the ceiling, so no credit can ever clear it. -/
theorem bump_saturated_flag (c : Count) (limit : Nat) :
    (c.bump limit).saturated = (c.saturated || decide (limit ≤ c.value + 1)) := by
  cases h : c.saturated <;> simp [Count.bump, h]

/-- (`H2-11a`): an unsaturated count increments up to the ceiling exactly as before. -/
theorem bump_unsaturated (c : Count) (limit : Nat) (fresh : c.saturated = false) :
    c.bump limit = ⟨min limit (c.value + 1), decide (limit ≤ c.value + 1)⟩ := by
  simp [Count.bump, fresh]

/-- (`H2-11a`): any number of further credits leaves a saturated count unchanged. -/
theorem bump_iterate_saturated (c : Count) (limit n : Nat) (sat : c.saturated = true) :
    Nat.repeat (fun x : Count => x.bump limit) n c = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih, bump_saturated_fixed c limit sat]

/-- (`H2-11a` flipped, non-vacuous): the probe's saturated `⟨0, true⟩` stays saturated, and a
ceiling-`0` counter reports saturation on its first credit (the end of its range). -/
theorem hammer_b_h2_11a_blocked :
    Count.bump ⟨0, true⟩ 10 = ⟨0, true⟩ ∧ (Count.bump ⟨0, true⟩ 10).saturated = true ∧
    Count.bump ⟨0, false⟩ 0 = ⟨0, true⟩ ∧ Count.bump ⟨3, false⟩ 10 = ⟨4, false⟩ := by
  refine ⟨bump_saturated_fixed _ _ rfl, by rw [bump_saturated_fixed _ _ rfl], ?_, ?_⟩ <;>
    simp [Count.bump]

/-! ## `HAMMER-FIX-B` `H3-02`: rejected wait events are inert; ready observations at `D` -/

/-- (`H3-02`, `req~ssr-wait-acceptance-event~1`, `req~ssr-clock-failure-expired~1`): an
unadmitted step is completely inert. Neither its stage, its pass and finalization counters nor
its held clock reading change, so no rejected event can poison a later decision. -/
theorem unadmitted_step_inert (s : WaitLoop) (e : WaitEvent)
    (rejected : admittedWaitStep s e = false) : stepWait s e = s := by
  unfold admittedWaitStep at rejected
  unfold stepWait
  simp only [rejected, Bool.false_eq_true, ite_false]
  generalize s.normalize e = e' at rejected ⊢
  have hd : decideWait s e' = s := by
    cases hs : s.stage <;> cases e' <;> simp only [admittedDecision, hs] at rejected <;>
      simp only [decideWait, stepTimeOnly, resumeTimeOnly, hs] <;> (repeat' split) <;>
      simp_all
  rw [hd]

/-- (`H3-02` prongs A1/A2): a trace with any rejected event behaves exactly as the trace without
it, so a rejected out-of-phase reading can never turn a timely reading into a rollback. -/
theorem unadmitted_event_erased (s : WaitLoop) (e : WaitEvent) (es : List WaitEvent)
    (rejected : admittedWaitStep s e = false) : runWait s (e :: es) = runWait s es := by
  show runWait (stepWait s e) es = runWait s es
  rw [unadmitted_step_inert s e rejected]

/-- (`H3-02` prong B, `req~ssr-wait-acceptance-event~1`, `req~ssr-wait-returns~5`): at
`.atDeadline` a ready observation at or before `D`, whether a check or a wake recheck, is
admitted and commits `.ready` in the single bounded finalization step with zero extra passes. -/
theorem atDeadline_ready_observation_accepted (s : WaitLoop) (t : Nat)
    (hAt : s.stage = .atDeadline) (hLe : t ≤ s.deadline) (hRead : s.clock.rollback t = false) :
    ∀ e ∈ [WaitEvent.check t true, .wake t true],
      admittedWaitStep s e = true ∧ (stepWait s e).stage = .done .ready ∧
      (stepWait s e).passes = s.passes ∧
      (stepWait s e).finalizationSteps = s.finalizationSteps + 1 := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    simp [admittedWaitStep, admittedDecision, stepWait, decideWait, WaitLoop.normalize,
      WaitEvent.reading, hAt, hRead, Nat.not_lt.mpr hLe]

/-- (`H3-02` prong B, `req~ssr-clock-wall-adjustment-not-rollback~1`): on a wall-clock wait at
`.atDeadline`, an ordinary backward adjustment to any `t ≤ D` neither fails the read nor traps
the wait. A still-false reading is inert (no re-entry, no pass, no held reading); a ready
observation at that reading commits `.ready`; any reading past `D` commits `.expired`. -/
theorem wall_backward_adjustment_at_deadline (s : WaitLoop) (t u : Nat)
    (hAt : s.stage = .atDeadline) (hWall : s.clock.kind = .wall) (hLe : t ≤ s.deadline)
    (hLate : s.deadline < u) :
    stepWait s (.check t false) = s ∧ stepWait s (.wake t false) = s ∧
    (stepWait (stepWait s (.check t false)) (.wake t true)).stage = .done .ready ∧
    (stepWait (stepWait s (.check t false)) (.check u false)).stage = .done .expired := by
  have hr : ∀ x, s.clock.rollback x = false := by simp [DeadlineClock.rollback, hWall]
  have inert : ∀ e ∈ [WaitEvent.check t false, .wake t false], stepWait s e = s := by
    intro e he
    apply unadmitted_step_inert
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      simp [admittedWaitStep, admittedDecision, WaitLoop.normalize, WaitEvent.reading, hAt, hr,
        Nat.not_lt.mpr hLe]
  rw [inert _ (by simp)]
  refine ⟨rfl, inert _ (by simp), ?_, ?_⟩
  · exact ((atDeadline_ready_observation_accepted s t hAt hLe (hr t)) _ (by simp)).2.1
  · simp [stepWait, decideWait, WaitLoop.normalize, WaitEvent.reading, hAt, hr, hLate]

/-- (`H3-02` flipped, non-vacuous): the three probe traces now end `.ready`; the rejected
readings are never held. -/
theorem hammer_b_h3_02_blocked :
    let mono : WaitLoop := { deadline := 100, wakeLimit := 2 }
    let wall : WaitLoop := { deadline := 100, wakeLimit := 2, clock := { kind := .wall } }
    let a1 := stepWait mono (.wake 90 false)
    let a2 := stepWait (stepWait mono (.check 40 false)) (.check 90 false)
    let b1 := stepWait wall (.check 100 false)
    let b2 := stepWait b1 (.check 95 false)
    a1 = mono ∧ (stepWait a1 (.check 50 true)).stage = .done .ready ∧
    a2.clock.held = some 40 ∧ (stepWait a2 (.wake 50 true)).stage = .done .ready ∧
    b1.stage = .atDeadline ∧ b2 = b1 ∧ admittedWaitStep b2 (.wake 95 true) = true ∧
    (stepWait b2 (.wake 95 true)).stage = .done .ready := by
  decide

/-! ## `HAMMER-FIX-B` `H3-01` monitor side: delayed pull reports -/

/-- (`H3-01` monitor side): a delayed report that is not behind the monitor is recorded exactly
as the governed `recordReport` records it. -/
theorem recordDelayedReport_eq_recordReport (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (ordered : s.now ≤ a.recorded) :
    recordDelayedReport t limit s a early = recordReport t limit s a early := by
  simp only [recordDelayedReport, recordReport, monitorStep, creditCarried, decide_false,
    Bool.and_false, Bool.false_and, Nat.not_lt.mpr ordered, ite_false, Nat.max_eq_right ordered]

/-- (`H3-01` monitor side, `req~ssr-qos-arrival-pull~2`, Wave 0D `P4-X10` R2): a stamp-valid
report, however far behind the monitor's linearization time, advances the gap serial exactly
once and never moves the monitor clock backward. The next gap is always anchored at the report's
own emission tick, so the last real emission stays the ordering key, and an already published
miss is attributed by `creditCarried`. -/
theorem recordDelayedReport_spec (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp : a.actual ≤ a.recorded) :
    let m := recordDelayedReport t limit s a early
    m.serial = s.serial + 1 ∧ m.origin = a.recorded ∧
      m.now = max s.now a.recorded ∧ m.credited = creditCarried t s a := by
  simp only [recordDelayedReport, Nat.not_lt.mpr stamp, ite_false, checkGap]
  split <;> simp

/-! ## `SPW-4-SAFETY`: universal laws for `Timing.detection` and `DeadlineClock.adopt` -/

/-- `Timing.detection` is absent exactly when no publication bound `J` is declared. -/
theorem timing_detection_none (t : Timing) (h : t.publication = none) :
    Timing.detection t = none := by
  simp [Timing.detection, h]

/-- `Timing.detection` is `none` if and only if `t.publication` is `none`. -/
theorem timing_detection_eq_none_iff (t : Timing) :
    Timing.detection t = none ↔ t.publication = none := by
  cases h : t.publication <;> simp [Timing.detection, h]

/-- With publication bound `J`, `Timing.detection` equals `D + 2L + r + J`. -/
theorem timing_detection_some (t : Timing) (j : Nat) (h : t.publication = some j) :
    Timing.detection t = some (t.deadline + 2 * t.latency + t.resolution + j) := by
  simp only [Timing.detection, Timing.bandEnd, h, Option.map_some, Option.some.injEq]
  omega

/-- Exact characterization of `Timing.detection t = some d`. -/
theorem timing_detection_eq_some_iff (t : Timing) (d : Nat) :
    Timing.detection t = some d ↔
      ∃ j, t.publication = some j ∧ d = t.latency + t.bandEnd + j := by
  cases h : t.publication with
  | none => simp [Timing.detection, h]
  | some j => simp [Timing.detection, h, eq_comm]

/-- Increasing the publication bound by `1` increases `Timing.detection` by exactly `1`. -/
theorem timing_detection_succ_publication (t : Timing) (j : Nat) :
    Timing.detection { t with publication := some (j + 1) } =
      some (t.latency + t.bandEnd + j + 1) := by
  simp only [Timing.detection, Timing.bandEnd, Option.map_some, Option.some.injEq]
  omega

/-- `Timing.detection` is monotone in the publication bound `J`. -/
theorem timing_detection_mono (t : Timing) (j₁ j₂ d₁ d₂ : Nat)
    (h₁ : Timing.detection { t with publication := some j₁ } = some d₁)
    (h₂ : Timing.detection { t with publication := some j₂ } = some d₂)
    (hle : j₁ ≤ j₂) :
    d₁ ≤ d₂ := by
  simp only [Timing.detection, Timing.bandEnd, Option.map_some, Option.some.injEq] at h₁ h₂
  omega

/-- `DeadlineClock.adopt` ignores readings from any different clock instance. -/
theorem deadlineClock_adopt_wrong_source (c : DeadlineClock) (src t : Nat)
    (hne : src ≠ c.source) :
    DeadlineClock.adopt c src t = c := by
  simp [DeadlineClock.adopt, hne]

/-- On a monotonic clock, `DeadlineClock.adopt` rejects any reading strictly before the held one. -/
theorem deadlineClock_adopt_monotonic_rollback_rejected (c : DeadlineClock) (h t : Nat)
    (hk : c.kind = .monotonic) (hheld : c.held = some h) (hlt : t < h) :
    DeadlineClock.adopt c c.source t = c := by
  simp [DeadlineClock.adopt, DeadlineClock.rollback, hk, hheld, hlt]

/-- Exact monotonic adoption boundary: reading `t = h` is accepted while `h - 1` (for `0 < h`)
is rejected as a rollback. -/
theorem deadlineClock_adopt_monotonic_exact_boundary (c : DeadlineClock) (h : Nat)
    (hk : c.kind = .monotonic) (hheld : c.held = some h) :
    DeadlineClock.adopt c c.source h = c.hold h ∧
      (0 < h → DeadlineClock.adopt c c.source (h - 1) = c) := by
  refine ⟨?_, ?_⟩
  · simp [DeadlineClock.adopt, DeadlineClock.rollback, hk, hheld]
  · intro hpos
    have hlt : h - 1 < h := Nat.sub_lt hpos (by omega)
    simp [DeadlineClock.adopt, DeadlineClock.rollback, hk, hheld, hlt]

/-- On a monotonic clock, any same-source reading `t ≥ h` is held. -/
theorem deadlineClock_adopt_monotonic_advance (c : DeadlineClock) (h t : Nat)
    (hk : c.kind = .monotonic) (hheld : c.held = some h) (hle : h ≤ t) :
    DeadlineClock.adopt c c.source t = { c with held := some t } := by
  simp [DeadlineClock.adopt, DeadlineClock.rollback, DeadlineClock.hold, hk, hheld,
    Nat.not_lt.mpr hle]

/-- Before any reading is held, a monotonic clock adopts any same-source reading. -/
theorem deadlineClock_adopt_monotonic_initial (c : DeadlineClock) (t : Nat)
    (hk : c.kind = .monotonic) (hnone : c.held = none) :
    DeadlineClock.adopt c c.source t = { c with held := some t } := by
  simp [DeadlineClock.adopt, DeadlineClock.rollback, DeadlineClock.hold, hk, hnone]

/-- A wall clock adopts every same-source reading regardless of prior held value. -/
theorem deadlineClock_adopt_wall_any_reading (c : DeadlineClock) (t : Nat)
    (hk : c.kind = .wall) :
    DeadlineClock.adopt c c.source t = { c with held := some t } := by
  simp [DeadlineClock.adopt, DeadlineClock.rollback, DeadlineClock.hold, hk]

/-- `DeadlineClock.adopt` always preserves the clock's `source` and `kind`. -/
theorem deadlineClock_adopt_preserves_identity (c : DeadlineClock) (src t : Nat) :
    (DeadlineClock.adopt c src t).source = c.source ∧
      (DeadlineClock.adopt c src t).kind = c.kind := by
  unfold DeadlineClock.adopt
  split <;> simp [DeadlineClock.hold]

/-! ## Wave 0D `P4-X10`: report/service race and reports after a published miss

Two defects of the delayed-report path are closed without ever lowering a published count. A
service pass that checks before recording an already emitted report charged a timely arrival
(`undrained_service_false_miss`); `serveDraining` records such reports first
(`drained_timely_no_false_miss`). A report recorded after a credited miss keeps its own emission
tick as the next gap origin and ordering key, and the published miss is attributed to the gap
that earned it (`creditCarried`): one uninterrupted silence is charged once
(`late_report_carried_counted_once`), a chargeable closed gap and an overdue next gap are each
charged once (`late_report_back_to_back_charged`), and the result is in-order accounting
(`late_report_in_order`). -/

/-- A report whose stamps are inverted is ignored. -/
theorem recordDelayedReport_inverted (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (bad : a.recorded < a.actual) : recordDelayedReport t limit s a early = s := by
  simp [recordDelayedReport, bad]

/-- A bump never lowers a count that is within its ceiling. -/
theorem bump_never_lowers (c : Count) (limit : Nat) (within : c.value ≤ limit) :
    c.value ≤ (c.bump limit).value := by
  unfold Count.bump
  split
  · exact Nat.le_refl _
  · exact Nat.le_min.mpr ⟨within, Nat.le_succ _⟩

/-- A check never lowers the count. -/
theorem checkGap_never_lowers (t : Timing) (limit : Nat) (s : Monitor) (serial stamp : Nat)
    (early : Bool) (within : s.count.value ≤ limit) :
    s.count.value ≤ (checkGap t limit s serial stamp early).count.value := by
  unfold checkGap
  split
  · exact bump_never_lowers _ _ within
  · exact Nat.le_refl _

/-- A check keeps a count that is within its ceiling within that ceiling. -/
theorem checkGap_within_limit (t : Timing) (limit : Nat) (s : Monitor) (serial stamp : Nat)
    (early : Bool) (within : s.count.value ≤ limit) :
    (checkGap t limit s serial stamp early).count.value ≤ limit := by
  unfold checkGap
  split
  · unfold Count.bump
    split
    · exact within
    · exact Nat.min_le_left _ _
  · exact within

/-- A check on an already credited gap changes nothing. -/
theorem checkGap_credited (t : Timing) (limit : Nat) (s : Monitor) (serial stamp : Nat)
    (early : Bool) (charged : s.credited = true) : checkGap t limit s serial stamp early = s := by
  simp [checkGap, charged]

/-- A check of a gap that is not a miss changes nothing. -/
theorem checkGap_in_band (t : Timing) (limit : Nat) (s : Monitor) (serial stamp : Nat)
    (early : Bool) (ok : missed t (stamp - s.origin) early = false) :
    checkGap t limit s serial stamp early = s := by
  simp [checkGap, ok]

/-- A non-early check of a gap within the band is never a miss. -/
theorem missed_within_band (t : Timing) (gap : Nat) (within : gap ≤ t.bandEnd) :
    missed t gap false = false := by
  simp [missed, Nat.not_lt.mpr within]

/-- (`P4-X10`, never retract): a delayed report never lowers the count and always publishes the
count it leaves, so no published miss is taken back. -/
theorem recordDelayedReport_never_lowers (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp : a.actual ≤ a.recorded) (within : s.count.value ≤ limit) :
    let m := recordDelayedReport t limit s a early
    s.count.value ≤ m.count.value ∧ m.visible = m.count := by
  simp only [recordDelayedReport, Nat.not_lt.mpr stamp, ite_false]
  exact ⟨checkGap_never_lowers t limit { s with now := max s.now a.recorded } s.serial
    a.recorded early within, trivial⟩

/-- (`P4-X10`, never retract): whatever its stamps, a delayed report neither lowers the count
nor takes it above the ceiling. -/
theorem recordDelayedReport_bounds (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (within : s.count.value ≤ limit) :
    s.count.value ≤ (recordDelayedReport t limit s a early).count.value ∧
      (recordDelayedReport t limit s a early).count.value ≤ limit := by
  unfold recordDelayedReport
  split
  · exact ⟨Nat.le_refl _, within⟩
  · exact ⟨checkGap_never_lowers t limit { s with now := max s.now a.recorded } s.serial
      a.recorded early within,
      checkGap_within_limit t limit { s with now := max s.now a.recorded } s.serial
        a.recorded early within⟩

/-- (`P4-X10`, never retract): a saturated count is left exactly as it is by a delayed report. -/
theorem recordDelayedReport_saturated (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (sat : s.count.saturated = true) :
    (recordDelayedReport t limit s a early).count = s.count := by
  unfold recordDelayedReport
  split
  · rfl
  · simp only [checkGap]
    split
    · exact bump_saturated_fixed _ _ sat
    · rfl

/-- (`P4-X10` R2, anchor): a report recorded after a credited miss charges nothing further,
keeps the published count, advances the serial once, anchors the next gap at its own emission
tick and moves the credit to that gap exactly when the report is behind the monitor clock and
the closed gap was not chargeable. -/
theorem recordDelayedReport_after_miss (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp : a.actual ≤ a.recorded) (charged : s.credited = true) :
    let m := recordDelayedReport t limit s a early
    m.count = s.count ∧ m.visible = s.count ∧ m.origin = a.recorded ∧
      m.now = max s.now a.recorded ∧ m.serial = s.serial + 1 ∧
      m.credited = (decide (a.recorded < s.now) && !missed t (a.recorded - s.origin) true) := by
  simp [recordDelayedReport, Nat.not_lt.mpr stamp, checkGap, charged, creditCarried]

/-- (`P4-X10` R2): when the closed gap was itself chargeable, the published miss belongs to it
and the next gap starts uncredited, to be charged at its own check. -/
theorem recordDelayedReport_credit_attributed (t : Timing) (limit : Nat) (s : Monitor)
    (a : Arrival) (early : Bool) (stamp : a.actual ≤ a.recorded)
    (chargeable : missed t (a.recorded - s.origin) true = true) :
    (recordDelayedReport t limit s a early).credited = false := by
  simp [recordDelayedReport, Nat.not_lt.mpr stamp, checkGap, creditCarried, chargeable]

/-- (`P4-X10` R2): a credited miss revealed by a report behind the monitor clock to lie after a
closed gap that was not chargeable stays credited to the next gap. -/
theorem recordDelayedReport_credit_carried (t : Timing) (limit : Nat) (s : Monitor)
    (a : Arrival) (early : Bool) (stamp : a.actual ≤ a.recorded) (charged : s.credited = true)
    (behind : a.recorded < s.now) (quiet : missed t (a.recorded - s.origin) true = false) :
    (recordDelayedReport t limit s a early).credited = true := by
  simp [recordDelayedReport, Nat.not_lt.mpr stamp, checkGap, creditCarried, charged, behind,
    quiet]

/-- (`P4-X10`): on a gap not yet credited, the report anchors the next gap at its own emission
tick, exactly as before. -/
theorem recordDelayedReport_open_gap (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp : a.actual ≤ a.recorded) (open_ : s.credited = false) :
    (recordDelayedReport t limit s a early).origin = a.recorded := by
  have spec := recordDelayedReport_spec t limit s a early stamp
  have _unused := open_
  exact spec.2.1

/-- (`P4-X10`, the theorem requested by the Council): a report of a timely arrival, recorded
within the binding's latency on a gap not yet credited, leaves the count unchanged whatever the
monitor clock already reads. -/
theorem delayed_report_no_false_miss (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp : a.actual ≤ a.recorded) (open_ : s.credited = false)
    (timely : a.actual ≤ s.origin + t.deadline) (prompt : lateReport t a = false) :
    let m := recordDelayedReport t limit s a early
    m.count = s.count ∧ m.visible = s.count ∧ m.origin = a.recorded := by
  simp only [lateReport, decide_eq_false_iff_not, Nat.not_lt] at prompt
  have gap : a.recorded - s.origin ≤ t.deadline + t.latency := by omega
  have band : a.recorded - s.origin ≤ t.bandEnd := by unfold Timing.bandEnd; omega
  have ok : missed t (a.recorded - s.origin) early = false := by
    simp [missed, Nat.not_lt.mpr gap, Nat.not_lt.mpr band]
  simp [recordDelayedReport, Nat.not_lt.mpr stamp, checkGap, ok, open_]

/-- Draining nothing leaves the monitor as it is. -/
theorem drainReports_nil (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat) :
    drainReports t limit s stamp [] = s := rfl

/-- Draining records the first eligible report and continues with the rest. -/
theorem drainReports_cons (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat) (a : Arrival)
    (rest : List Arrival) :
    drainReports t limit s stamp (a :: rest) =
      drainReports t limit
        (if s.origin ≤ a.recorded ∧ a.recorded ≤ stamp then recordDelayedReport t limit s a false
         else s) stamp rest := rfl

/-- A report emitted after the check tick is not drained ahead of that check. -/
theorem drainReports_future (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat) (a : Arrival)
    (later : stamp < a.recorded) : drainReports t limit s stamp [a] = s := by
  simp [drainReports, Nat.not_le.mpr later]

/-- A report older than the open gap is not drained: it cannot move the gap origin back. -/
theorem drainReports_stale (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat) (a : Arrival)
    (old : a.recorded < s.origin) : drainReports t limit s stamp [a] = s := by
  simp [drainReports, Nat.not_le.mpr old]

/-- An eligible report is drained exactly by `recordDelayedReport`. -/
theorem drainReports_eligible (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat)
    (a : Arrival) (ordered : s.origin ≤ a.recorded) (emitted : a.recorded ≤ stamp) :
    drainReports t limit s stamp [a] = recordDelayedReport t limit s a false := by
  simp [drainReports, ordered, emitted]

/-- Draining never lowers the count. -/
theorem drainReports_never_lowers (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat)
    (emitted : List Arrival) (within : s.count.value ≤ limit) :
    s.count.value ≤ (drainReports t limit s stamp emitted).count.value ∧
      (drainReports t limit s stamp emitted).count.value ≤ limit := by
  induction emitted generalizing s with
  | nil => exact ⟨Nat.le_refl _, within⟩
  | cons a rest ih =>
    rw [drainReports_cons]
    have step : s.count.value ≤
        (if s.origin ≤ a.recorded ∧ a.recorded ≤ stamp then recordDelayedReport t limit s a false
         else s).count.value ∧
        (if s.origin ≤ a.recorded ∧ a.recorded ≤ stamp then recordDelayedReport t limit s a false
         else s).count.value ≤ limit := by
      split
      · exact recordDelayedReport_bounds t limit s a false within
      · exact ⟨Nat.le_refl _, within⟩
    have tail := ih _ step.2
    exact ⟨Nat.le_trans step.1 tail.1, tail.2⟩

/-- With nothing to drain, a draining service pass is the plain service pass. -/
theorem serveDraining_nil (t : Timing) (limit : Nat) (s : Monitor) (p : Service) :
    serveDraining t limit s [] p = serve t limit s p := rfl

/-- A draining service pass is the plain pass on the drained monitor. -/
theorem serveDraining_eq (t : Timing) (limit : Nat) (s : Monitor) (emitted : List Arrival)
    (p : Service) :
    serveDraining t limit s emitted p = serve t limit (drainReports t limit s p.check emitted) p :=
  rfl

/-- Publication, read, reaction and hint steps never change the count. -/
theorem monitorStep_count_fixed (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat)
    (e : Event) (quiet : e = .publish ∨ e = .read ∨ e = .react ∨ e = .hint) :
    (monitorStep t limit s stamp e).count = s.count := by
  unfold monitorStep
  split
  · rfl
  · rcases quiet with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · dsimp only
      split <;> rfl
    · rfl

/-- The count after a service pass is the count after its check step. -/
theorem serve_count (t : Timing) (limit : Nat) (s : Monitor) (p : Service) :
    (serve t limit s p).count =
      (monitorStep t limit s p.check (.check s.serial false)).count := by
  simp only [serve]
  rw [monitorStep_count_fixed _ _ _ _ _ (.inr (.inr (.inl rfl))),
    monitorStep_count_fixed _ _ _ _ _ (.inr (.inl rfl)),
    monitorStep_count_fixed _ _ _ _ _ (.inl rfl)]

/-- A check step whose gap is within the band leaves the count unchanged. -/
theorem check_within_band (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat)
    (within : stamp - s.origin ≤ t.bandEnd) :
    (monitorStep t limit s stamp (.check s.serial false)).count = s.count := by
  unfold monitorStep
  split
  · rfl
  · dsimp only
    rw [checkGap_in_band]
    exact missed_within_band t _ within

/-- A check step never lowers the count. -/
theorem check_never_lowers (t : Timing) (limit : Nat) (s : Monitor) (stamp serial : Nat)
    (early : Bool) (within : s.count.value ≤ limit) :
    s.count.value ≤ (monitorStep t limit s stamp (.check serial early)).count.value := by
  unfold monitorStep
  split
  · exact Nat.le_refl _
  · exact checkGap_never_lowers t limit { s with now := stamp } serial stamp early within

/-- (`P4-X10`, never retract): a draining service pass never lowers the count, whatever
reports it records first. -/
theorem serveDraining_never_lowers (t : Timing) (limit : Nat) (s : Monitor)
    (emitted : List Arrival) (p : Service) (within : s.count.value ≤ limit) :
    s.count.value ≤ (serveDraining t limit s emitted p).count.value := by
  have drained := drainReports_never_lowers t limit s p.check emitted within
  rw [serveDraining_eq, serve_count]
  exact Nat.le_trans drained.1 (check_never_lowers t limit _ p.check _ false drained.2)

/-- (`P4-X10`, drained): a service pass that first records the already emitted report of a
timely arrival charges nothing. The report closes its gap inside the band, and the check then
measures only the short gap since that report. -/
theorem drained_timely_no_false_miss (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (p : Service) (stamp : a.actual ≤ a.recorded) (open_ : s.credited = false)
    (ordered : s.origin ≤ a.recorded) (emitted : a.recorded ≤ p.check)
    (timely : a.actual ≤ s.origin + t.deadline) (prompt : lateReport t a = false)
    (soon : p.check ≤ a.recorded + t.bandEnd) :
    (serveDraining t limit s [a] p).count = s.count := by
  have closed := delayed_report_no_false_miss t limit s a false stamp open_ timely prompt
  simp only at closed
  rw [serveDraining_eq, drainReports_eligible t limit s p.check a ordered emitted, serve_count,
    check_within_band, closed.1]
  rw [closed.2.2]
  omega

/-- (`P4-X10`, the race): the same pass without draining charges a miss for that timely arrival
whenever the check falls past the band of the still open gap, and the later report cannot take
the published miss back. This is the defect that `serveDraining` closes. -/
theorem undrained_service_false_miss (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (stamp : Nat) (valid : a.actual ≤ a.recorded) (open_ : s.credited = false)
    (clock : s.now ≤ stamp) (past : s.origin + t.bandEnd < stamp) :
    let checked := monitorStep t limit s stamp (.check s.serial false)
    checked.count = s.count.bump limit ∧
      (recordDelayedReport t limit checked a false).count = s.count.bump limit := by
  have gap : t.bandEnd < stamp - s.origin := by omega
  have miss : missed t (stamp - s.origin) false = true := by simp [missed, gap]
  have first : monitorStep t limit s stamp (.check s.serial false) =
      { s with now := stamp, credited := true, count := s.count.bump limit } := by
    simp [monitorStep, checkGap, Nat.not_lt.mpr clock, open_, miss]
  intro checked
  have known : checked = { s with now := stamp, credited := true, count := s.count.bump limit } :=
    first
  rw [known]
  exact ⟨rfl, (recordDelayedReport_after_miss t limit
    { s with now := stamp, credited := true, count := s.count.bump limit } a false valid rfl).1⟩

/-- (`P4-X10` R2, no double count): after a report recorded behind a credited miss, a check up
to one full band past the report's own emission tick charges nothing. The published count is
never lowered. -/
theorem late_report_no_double_count (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp : Nat) (valid : a.actual ≤ a.recorded) (charged : s.credited = true)
    (soon : stamp ≤ a.recorded + t.bandEnd) :
    let m := recordDelayedReport t limit s a early
    (monitorStep t limit m stamp (.check m.serial false)).count = s.count ∧
      (monitorStep t limit (monitorStep t limit m stamp (.check m.serial false)) stamp
        .publish).visible = s.count := by
  have after := recordDelayedReport_after_miss t limit s a early valid charged
  simp only at after
  obtain ⟨count, visible, origin, _, _, _⟩ := after
  have within : stamp - (recordDelayedReport t limit s a early).origin ≤ t.bandEnd := by
    rw [origin]
    omega
  have same := check_within_band t limit (recordDelayedReport t limit s a early) stamp within
  refine ⟨same.trans count, ?_⟩
  by_cases back : stamp < (recordDelayedReport t limit s a early).now
  · have ignored : monitorStep t limit (recordDelayedReport t limit s a early) stamp
        (.check (recordDelayedReport t limit s a early).serial false) =
        recordDelayedReport t limit s a early := by
      simp [monitorStep, back]
    rw [ignored]
    simp [monitorStep, back, visible]
  · have step : monitorStep t limit (recordDelayedReport t limit s a early) stamp
        (.check (recordDelayedReport t limit s a early).serial false) =
        { recordDelayedReport t limit s a early with now := stamp } := by
      simp only [monitorStep, back, ite_false]
      rw [checkGap_in_band]
      exact missed_within_band t _ within
    rw [step]
    simp [monitorStep, count]

/-- (`P4-X10` R2, service form): the same bound for a whole service pass. -/
theorem late_report_serve_no_double_count (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (p : Service) (valid : a.actual ≤ a.recorded) (charged : s.credited = true)
    (soon : p.check ≤ a.recorded + t.bandEnd) :
    (serve t limit (recordDelayedReport t limit s a early) p).count = s.count := by
  rw [serve_count]
  exact (late_report_no_double_count t limit s a early p.check valid charged soon).1

/-- (`P4-X10` R2, single gap counted once, `req~ssr-qos-gap-counted-once~1`): when a report
behind the monitor reveals that a credited silence continued past a closed gap that was not
chargeable, no later check of any serial, stamp or band flag charges that silence again, until
an arrival closes it. -/
theorem late_report_carried_counted_once (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp serial : Nat) (probeEarly : Bool) (valid : a.actual ≤ a.recorded)
    (charged : s.credited = true) (behind : a.recorded < s.now)
    (quiet : missed t (a.recorded - s.origin) true = false) :
    let m := recordDelayedReport t limit s a early
    (monitorStep t limit m stamp (.check serial probeEarly)).count = s.count ∧
      (monitorStep t limit m stamp (.check serial probeEarly)).credited = true := by
  have carried := recordDelayedReport_credit_carried t limit s a early valid charged behind quiet
  have count := (recordDelayedReport_after_miss t limit s a early valid charged).1
  intro m
  unfold monitorStep
  split
  · exact ⟨count, carried⟩
  · dsimp only
    rw [checkGap_credited _ _ _ _ _ _ (by simpa using carried)]
    exact ⟨count, carried⟩

/-- (`P4-X10` R2, back to back, `req~ssr-qos-detection-bound-stated~3`): when the closed gap was
chargeable, its published miss is not reused for the next gap. The first check of the next gap
more than one band after the report's own emission tick charges that gap once more, so the next
gap is detected on time from its true origin. -/
theorem late_report_back_to_back_charged (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival)
    (early : Bool) (stamp : Nat) (valid : a.actual ≤ a.recorded) (charged : s.credited = true)
    (chargeable : missed t (a.recorded - s.origin) true = true)
    (clock : max s.now a.recorded ≤ stamp) (overdue : a.recorded + t.bandEnd < stamp) :
    let m := recordDelayedReport t limit s a early
    (monitorStep t limit m stamp (.check m.serial false)).count = s.count.bump limit ∧
      (monitorStep t limit m stamp (.check m.serial false)).credited = true := by
  have after := recordDelayedReport_after_miss t limit s a early valid charged
  simp only at after
  obtain ⟨count, _, origin, now, _, _⟩ := after
  have open_ := recordDelayedReport_credit_attributed t limit s a early valid chargeable
  have gap : t.bandEnd < stamp - a.recorded := by omega
  have miss : missed t (stamp - a.recorded) false = true := by simp [missed, gap]
  intro m
  have notBack : ¬ stamp < m.now := by
    show ¬ stamp < (recordDelayedReport t limit s a early).now
    rw [now]
    omega
  simp [monitorStep, notBack, checkGap, open_, m, origin, miss, count]

/-- (`P4-X10` R2, in-order accounting): a report emitted at `a.recorded` and recorded only after
the check at `c` that credited the open gap leaves the same count, serial, origin, credit and
clock after the next check at `c` as processing the report before that check, whenever the
closed gap's charge does not depend on the band flag and the published miss is attributable
(the closed gap was a miss, or the next gap is one at `c`). Otherwise the published miss was a
false miss that only draining prevents (`undrained_service_false_miss`); it is never lowered. -/
theorem late_report_in_order (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival) (c : Nat)
    (valid : a.actual ≤ a.recorded) (open_ : s.credited = false) (clock : s.now ≤ a.recorded)
    (behind : a.recorded < c) (charged : missed t (c - s.origin) false = true)
    (sharp : missed t (a.recorded - s.origin) true = missed t (a.recorded - s.origin) false)
    (attributable : missed t (a.recorded - s.origin) false = true ∨
      missed t (c - a.recorded) false = true) :
    let late := monitorStep t limit
      (recordDelayedReport t limit (monitorStep t limit s c (.check s.serial false)) a false) c
      (.check (s.serial + 1) false)
    let inOrder := monitorStep t limit (recordReport t limit s a false) c
      (.check (s.serial + 1) false)
    late.count = inOrder.count ∧ late.serial = inOrder.serial ∧ late.origin = inOrder.origin ∧
      late.credited = inOrder.credited ∧ late.now = inOrder.now := by
  have notBack : ¬ c < s.now := by omega
  have notBack' : ¬ a.recorded < s.now := by omega
  have notLate : ¬ a.actual > a.recorded := by omega
  have notBackC : ¬ c < a.recorded := by omega
  have maxc : max c a.recorded = c := by omega
  have behindDec : decide (a.recorded < c) = true := by simp [behind]
  rcases attributable with closedMiss | nextMiss
  · have chargeable : missed t (a.recorded - s.origin) true = true := by rw [sharp, closedMiss]
    cases hn : missed t (c - a.recorded) false <;>
      simp [monitorStep, recordDelayedReport, recordReport, checkGap, creditCarried, notBack,
        notBack', notLate, notBackC, maxc, open_, charged, closedMiss, chargeable, hn]
  · cases hc : missed t (a.recorded - s.origin) false
    · have quiet : missed t (a.recorded - s.origin) true = false := by rw [sharp, hc]
      simp [monitorStep, recordDelayedReport, recordReport, checkGap, creditCarried, notBack,
        notBack', notLate, notBackC, maxc, open_, charged, hc, quiet, nextMiss, behindDec]
    · have chargeable : missed t (a.recorded - s.origin) true = true := by rw [sharp, hc]
      simp [monitorStep, recordDelayedReport, recordReport, checkGap, creditCarried, notBack,
        notBack', notLate, notBackC, maxc, open_, charged, hc, chargeable, nextMiss]

private def raceTiming : Timing :=
  { clock := ⟨1000000, 100000⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 9 }
private def passAt (tick : Nat) : Service := ⟨tick, tick, tick, tick⟩

/-- `P4-X10` witness A (`D = 1024`, `L = 24`, band end `1050`): the timely arrival
`(actual = 1020, recorded = 1031)` is charged a miss when the service pass at `1051` runs before
its report is recorded, and is charged nothing when the pass drains that report first. -/
theorem p4x10_drained_timely_no_false_miss :
    let timely : Arrival := ⟨1020, 1031⟩
    deadlineError raceTiming = none ∧ raceTiming.bandEnd = 1050 ∧
      lateReport raceTiming timely = false ∧
      (recordDelayedReport raceTiming 9 (serve raceTiming 9 (enterMonitor 0) (passAt 1051))
        timely false).count.value = 1 ∧
      (serveDraining raceTiming 9 (enterMonitor 0) [timely] (passAt 1051)).count.value = 0 ∧
      (serveDraining raceTiming 9 (enterMonitor 0) [timely] (passAt 1051)).visible.value = 0 ∧
      (serveDraining raceTiming 9 (enterMonitor 0) [timely] (passAt 1051)).origin = 1031 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `P4-X10` witness B (R2): the report `(10, 10)` recorded after the service pass at `2000` has
charged the silent interval does not let the pass at `2001` charge it again. The count stays
`1`, the published count is never lowered and the next gap is anchored at the report's own
emission tick `10`. -/
theorem p4x10_late_report_no_double_count :
    let charged := serve raceTiming 9 (enterMonitor 0) (passAt 2000)
    let reported := recordDelayedReport raceTiming 9 charged ⟨10, 10⟩ false
    let again := serve raceTiming 9 reported (passAt 2001)
    charged.count.value = 1 ∧ charged.visible.value = 1 ∧
      reported.count.value = 1 ∧ reported.visible.value = 1 ∧ reported.origin = 10 ∧
      reported.serial = 1 ∧ again.count.value = 1 ∧ again.visible.value = 1 ∧
      again.count.value ≠ 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- `P4-X10` witness C (R2): continued silence after a credited report is still detected once a
new gap opens. After the late report `(10, 10)` the single uninterrupted silence from `10` is
charged once however long it lasts (the pass at `3051` reads `1`, as in-order processing of the
same events does); a fresh arrival at `3100` closes it, and the next silence is charged at the
first check past `3100 + 1050`. -/
theorem p4x10_continued_silence_detected :
    let charged := serve raceTiming 9 (enterMonitor 0) (passAt 2000)
    let reported := recordDelayedReport raceTiming 9 charged ⟨10, 10⟩ false
    let arrived := monitorStep raceTiming 9 reported 3100 (.arrival 3100 false)
    (serve raceTiming 9 reported (passAt 3050)).count.value = 1 ∧
      (serve raceTiming 9 reported (passAt 3051)).count.value = 1 ∧
      (serve raceTiming 9 (recordReport raceTiming 9 (enterMonitor 0) ⟨10, 10⟩ false)
        (passAt 3051)).count.value = 1 ∧
      arrived.count.value = 1 ∧ arrived.origin = 3100 ∧
      (serve raceTiming 9 arrived (passAt 4150)).count.value = 1 ∧
      (serve raceTiming 9 arrived (passAt 4151)).count.value = 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `P4-X10` R2, Seat 1's two-report trace: after the service pass at `2000`, the reports
`(10, 10)` and `(20, 20)` are both recorded at their own emission ticks, in order, the gap serial
reaches `2`, the single published miss is carried to the open gap from `20` and continued
silence charges it once. In-order processing of the same events also reads `1`. -/
theorem p4x10_two_reports_in_order :
    let charged := serve raceTiming 9 (enterMonitor 0) (passAt 2000)
    let first := recordDelayedReport raceTiming 9 charged ⟨10, 10⟩ false
    let second := recordDelayedReport raceTiming 9 first ⟨20, 20⟩ false
    let inOrder := serve raceTiming 9 (recordReport raceTiming 9
      (recordReport raceTiming 9 (enterMonitor 0) ⟨10, 10⟩ false) ⟨20, 20⟩ false) (passAt 2000)
    first.origin = 10 ∧ first.origin ≤ 20 ∧ second.origin = 20 ∧ second.serial = 2 ∧
      second.now = 2000 ∧ second.count.value = 1 ∧ second.credited = true ∧
      (serve raceTiming 9 second (passAt 5000)).count.value = 1 ∧ inOrder.count.value = 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- `P4-X10` R2, back to back (Seat 1 row `1100`, Seat 4 scenarios B2 and B3, Seat 3's
`serve 4000` case): a report of a closed gap that was itself a miss keeps the published miss for
that gap, and the next gap is charged from its true origin. Report `1100` after `serve 2000`:
the pass at `2150` reads `1` and the pass at `2151` reads `2`. Report `1500` after `serve 2000`:
the next silence is detected at `2551`, and a fresh arrival at `2600` is charged as the second
miss. Report `1500` after `serve 3000` or `serve 4000`: the next check reads `2`, exactly as
in-order processing does, and further checks do not charge that gap again. -/
theorem p4x10_back_to_back_counted :
    let at2000 := serve raceTiming 9 (enterMonitor 0) (passAt 2000)
    let r1100 := recordDelayedReport raceTiming 9 at2000 ⟨1100, 1100⟩ false
    let r1500 := recordDelayedReport raceTiming 9 at2000 ⟨1500, 1500⟩ false
    let at3000 := recordDelayedReport raceTiming 9
      (serve raceTiming 9 (enterMonitor 0) (passAt 3000)) ⟨1500, 1500⟩ false
    let at4000 := recordDelayedReport raceTiming 9
      (serve raceTiming 9 (enterMonitor 0) (passAt 4000)) ⟨1500, 1500⟩ false
    let inOrder := serve raceTiming 9
      (recordReport raceTiming 9 (enterMonitor 0) ⟨1500, 1500⟩ false) (passAt 4000)
    r1100.count.value = 1 ∧ r1100.origin = 1100 ∧
      (serve raceTiming 9 r1100 (passAt 2150)).count.value = 1 ∧
      (serve raceTiming 9 r1100 (passAt 2151)).count.value = 2 ∧
      (serve raceTiming 9 r1500 (passAt 2550)).count.value = 1 ∧
      (serve raceTiming 9 r1500 (passAt 2551)).count.value = 2 ∧
      (monitorStep raceTiming 9 r1500 2600 (.arrival 2600 false)).count.value = 2 ∧
      (serve raceTiming 9 at3000 (passAt 3000)).count.value = 2 ∧
      (serve raceTiming 9 (serve raceTiming 9 at3000 (passAt 3000)) (passAt 9000)).count.value =
        2 ∧
      (serve raceTiming 9 at4000 (passAt 4000)).count.value = 2 ∧ inOrder.count.value = 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- (`P4-X10` R3, scope of `late_report_in_order`; Seat 2 `B1-C`, Seat 3 `N5`) The uncertain band
lies outside the in-order theorem, whose `sharp` premise fails there. A report emitted at `1049`
(closed gap inside the band `(1048, 1050]`) and recorded behind a charging check at `2100` reads
`2` after the same-tick recheck, while processing it before that check with the band flag false
reads `1`. The late order attributes the published miss to the in-band closed gap, as the early
in-band decision permits, and never under-counts. -/
theorem p4x10_in_band_outside_in_order :
    let late := serve raceTiming 9
      (recordDelayedReport raceTiming 9 (serve raceTiming 9 (enterMonitor 0) (passAt 2100))
        ⟨1049, 1049⟩ false) (passAt 2100)
    let inOrder := serve raceTiming 9
      (recordReport raceTiming 9 (enterMonitor 0) ⟨1049, 1049⟩ false) (passAt 2100)
    late.count.value = 2 ∧ inOrder.count.value = 1 :=
  ⟨by decide, by decide⟩

/-- `P4-X10` R2, saturation and stale probes: with ceiling `1` the back-to-back gap leaves the
saturated count exactly where it saturated, and after a late report a check carrying the
superseded serial `0` charges nothing however late it runs. -/
theorem p4x10_saturation_and_stale_probe :
    let sat := recordDelayedReport raceTiming 1
      (serve raceTiming 1 (enterMonitor 0) (passAt 2000)) ⟨1100, 1100⟩ false
    let r1100 := recordDelayedReport raceTiming 9
      (serve raceTiming 9 (enterMonitor 0) (passAt 2000)) ⟨1100, 1100⟩ false
    sat.count = ⟨1, true⟩ ∧ (serve raceTiming 1 sat (passAt 2151)).count = ⟨1, true⟩ ∧
      r1100.serial = 1 ∧
      (monitorStep raceTiming 9 r1100 9000 (.check 0 false)).count.value = 1 ∧
      (monitorStep raceTiming 9 r1100 9000 (.check 0 true)).count.value = 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end UPProtocol.Safety
