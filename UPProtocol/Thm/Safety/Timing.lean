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
  `req~ssr-qos-detection-bound-stated~1`, `req~ssr-qos-unestablished-j-counting-operates~1`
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

-- SPEC-GAP [A05-S02]: Measuring only execution and publication misses dispatch time.
/-- A permitted zero at the boundary plus nine ticks after dispatch exceeds J = 9. -/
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

end UPProtocol.Safety
