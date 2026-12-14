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
  `req~ssr-bound-work-iterations~2`, `req~ssr-wait-returns~3`,
  `req~ssr-wait-returns-on-wake~2`, `req~ssr-wait-wake-pass-limit-time-only~1`,
  `req~ssr-wait-time-only-unsupported-refused~1`, `req~ssr-wait-returns-on-peer-death~2`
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

/--  (`req~ssr-bound-work-iterations~2`, `req~ssr-wait-wake-pass-limit-time-only~1`):
for ANY event trace of arbitrary length (including unbounded spurious wake floods and unbounded
non-terminal OS interruptions of the time-only continuation), total recheck passes of a blocking
non-idle wait never exceed the whole-call bound `W + 3`. -/
theorem wait_passes_bounded (deadline wakeLimit : Nat) (es : List WaitEvent) :
    (runWait { deadline, wakeLimit } es).passes ≤ wakeLimit + 3 := by
  have h := runWait_preserves_inv { deadline, wakeLimit } es rfl
  have hLim := runWait_wakeLimit { deadline, wakeLimit } es
  unfold waitLoopInv at h
  rw [hLim] at h
  cases hst : (runWait { deadline, wakeLimit } es).stage <;>
    rw [hst] at h <;> dsimp only at h <;> omega

/--  (`req~ssr-wait-wake-pass-limit-time-only~1`): a non-terminal OS interruption of
the time-only continuation is absorbed internally: it changes no state and consumes no pass. -/
theorem time_only_absorbs_interruptions (s : WaitLoop) (t : Nat) (hStage : s.stage = .timeOnly) :
    stepWait s (.timerInterrupt t) = s := by
  simp [stepWait, stepTimeOnly, hStage]

/--  (`req~ssr-wait-time-only-unsupported-refused~1`): setup refuses exactly the
configurations whose backend cannot absorb interruptions in the time-only continuation; every
admitted configuration yields a fresh wait loop with the setup-data `W`. -/
theorem wait_setup_refuses_unsupported (c : WaitSetup) (deadline : Nat) :
    (admitWait c deadline = none ↔ c.absorbsInterruptions = false) ∧
    ∀ w, admitWait c deadline = some w →
      w.wakeLimit = c.wakeLimit ∧ w.stage = .initial ∧ w.passes = 0 := by
  cases h : c.absorbsInterruptions <;> simp [admitWait, h]

/--  (`req~ssr-wait-returns-on-wake~2`, `req~ssr-wait-wake-pass-limit-time-only~1`,
`req~ssr-wait-returns-on-peer-death~2`): while in the time-only continuation, spurious wakes are
filtered with zero pass increment, while locally detected peer death at `t ≤ D` returns promptly
as `.peerDead`. -/
theorem time_only_filters_wakes_preserves_peer_death (s : WaitLoop) (t : Nat)
    (hStage : s.stage = .timeOnly) (hTimely : t ≤ s.deadline) (ready : Bool) :
    stepWait s (.wake t ready) = s ∧
    (stepWait s (.peerDeath t)).stage = .done .peerDead := by
  simp [stepWait, stepTimeOnly, hStage, Nat.not_lt.mpr hTimely]

/--  (`req~ssr-wait-returns~3`): a still-false check at `t = D` enters `.atDeadline`
without committing expiry, so a same-instant timely readiness or cancellation still commits. -/
theorem exact_deadline_commits_nothing (s : WaitLoop) (hInit : s.stage = .initial) :
    let mid := stepWait s (.check s.deadline false)
    mid.stage = .atDeadline ∧
    (stepWait mid (.check s.deadline true)).stage = .done .ready ∧
    (stepWait mid (.cancel s.deadline)).stage = .done .cancelled := by
  simp [stepWait, hInit]

end UPProtocol.Safety
