import UPProtocol.Safety.StrictMode

/-!
# ASIL binary gates, a periodic detector and external supervision

* safety/elements/up-rust/assumptions-of-use/build-configuration.adoc —
  aou~seooc-asil-profile~1, aou~seooc-asil-profile-overflow-checks~1, aou~seooc-no-test-hook~1
* safety/elements/up-rust/build/build-checks-and-classic-routes.adoc —
  req~ssr-asil-build-check-refuses-unwind~1
* safety/languages/rust-assurance/element-and-wire-inventories.adoc —
  req~ssr-unsafe-no-failing-release~1, req~ssr-wire-unsafe-change-detection-release~1
* safety/languages/rust-assurance/binding-inventories-and-methods.adoc —
  req~ssr-binding-unsafe-change-detection-release~1
* safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc —
  aou~seooc-timing-bounds-fit-ftti~1, aou~seooc-route-semantic-traffic-declared~1
* safety/elements/up-rust/assumptions-of-use/timing-watchdogs-and-monitors.adoc —
  aou~seooc-allow-deadline-detection~1, aou~seooc-narrowed-watchdog-detects-stall~1
* safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc —
  req~ssr-qos-deadline~1, req~ssr-qos-miss-beyond-band-counted~1
* safety/requirements/up-rust/up-l1/route-observation/servicing-period-and-ttl-admission.adoc —
  req~ssr-qos-detection-bound-stated~1, req~ssr-qos-detection-bound-unestablished~1

All durations use the same monotonic tick. This profile uses a full-width monitor
on a periodic receive route. The thread watchdog is a separate, conditional AoU.
-/

namespace UPProtocol.Safety.AssumptionsOfUse

/-- A build or release review accounts for changes including removed sites. -/
structure Inventory where
  addedReviewed : Bool
  changedReviewed : Bool
  removedReviewed : Bool
  deriving DecidableEq

/-- The producer's gate rejects any unreviewed difference. -/
def Inventory.passes (i : Inventory) : Bool :=
  i.addedReviewed && i.changedReviewed && i.removedReviewed

/-- Binary facts and review results. No inventory result follows from a Cargo profile. -/
structure Binary where
  abortOnPanic : Bool
  overflowChecks : Bool
  testHookConfigured : Bool
  testHookInImage : Bool
  imageMatchesDeclaration : Bool
  element : Inventory
  wire : Inventory
  binding : Inventory
  deriving DecidableEq

/-- The embeddable check rejects unwinding when present in the application. -/
def buildGuard (embedded : Bool) (b : Binary) : Bool := !embedded || b.abortOnPanic

/-- The claimed ASIL release needs both profile flags and all three reviews. -/
def releaseGate (b : Binary) : Bool :=
  b.abortOnPanic && b.overflowChecks && !b.testHookConfigured && !b.testHookInImage &&
  b.imageMatchesDeclaration && b.element.passes && b.wire.passes && b.binding.passes

/-- A release passing the modelled gates satisfies the embedded check and every inventory. -/
theorem released_reviewed (b : Binary) (ok : releaseGate b = true) :
    buildGuard true b = true ∧ b.overflowChecks = true ∧ b.testHookInImage = false ∧
    b.element.passes = true ∧ b.wire.passes = true ∧ b.binding.passes = true := by
  simp [releaseGate] at ok
  simp [buildGuard, ok]

/-- The integrator supplies package bounds. Missing J means no finite detection claim. -/
structure Timing where
  producerPeriod : Nat
  jitter : Nat
  deadline : Nat
  latency : Nat
  resolution : Nat
  publication : Option Nat
  readDelay : Nat
  reaction : Nat
  routeBudget : Nat
  faultTolerantTimeInterval : Nat
  deriving DecidableEq

/-- Recorded inter-arrival gaps use D + L. Push bindings set L to zero. -/
def threshold (t : Timing) : Nat := t.deadline + t.latency

/-- The two allowed decisions inside the resolution band are explicit. -/
def missed (t : Timing) (gap : Nat) (countInBand : Bool) : Bool :=
  decide (threshold t < gap) && (countInBand || decide (threshold t + t.resolution < gap))

/-- No resolution choice can raise a miss through the threshold, including equality. -/
theorem no_early_miss (t : Timing) (gap : Nat) (band : Bool) (h : gap ≤ threshold t) :
    missed t gap band = false := by
  simp [missed, Nat.not_lt.mpr h]

/-- Every check strictly past the resolution band detects the gap. -/
theorem beyond_band (t : Timing) (gap : Nat) (band : Bool)
    (h : threshold t + t.resolution < gap) : missed t gap band = true := by
  have late : threshold t < gap := by omega
  simp [missed, late, h]

/-- Per-gap latch. Closing the gap resets the latch for the next gap. -/
def newMiss (t : Timing) (gap : Nat) (band counted : Bool) : Bool :=
  !counted && missed t gap band

/-- A previously credited gap cannot generate a second credit. -/
theorem once_per_gap (t : Timing) (gap : Nat) (band : Bool) :
    newMiss t gap band true = false := by rfl

/-- The gap between two recordings with independent reporting delays. -/
def recordedGap (trueGap firstDelay secondDelay : Nat) : Nat :=
  trueGap + secondDelay - firstDelay

/-- On-time periodic traffic cannot cause a false alarm under the declared arrival bound. -/
theorem periodic_no_miss (t : Timing) (gap first second : Nat) (band : Bool)
    (producer : gap ≤ t.producerPeriod + t.jitter)
    (fits : t.producerPeriod + t.jitter ≤ t.deadline) (reported : second ≤ t.latency) :
    missed t (recordedGap gap first second) band = false := by
  apply no_early_miss
  unfold recordedGap threshold
  omega

/-- A large enough true gap is detected even if the first report consumed its full L. -/
theorem true_gap_detected (t : Timing) (gap first second : Nat) (band : Bool)
    (reported : first ≤ t.latency)
    (late : t.deadline + 2 * t.latency + t.resolution < gap) :
    missed t (recordedGap gap first second) band = true := by
  apply beyond_band
  unfold recordedGap threshold
  omega

-- SPEC-GAP [L05-GAP-02]: Assume independent timestamps for the external latency watchdog.
/-- An external observer can check actual queue-to-record latency as well as the gap. -/
def watchdog (t : Timing) (observedLatency gap : Nat) (band : Bool) : Bool :=
  decide (observedLatency > t.latency) || missed t gap band

/-- The external observer catches a latency overrun or a certain deadline miss. -/
theorem watchdog_detects (t : Timing) (delay gap : Nat) (band : Bool)
    (fault : delay > t.latency ∨ threshold t + t.resolution < gap) :
    watchdog t delay gap band = true := by
  rcases fault with h | h
  · simp [watchdog, h]
  · simp [watchdog, beyond_band t gap band h]

/-- Every such alarm has a cause, including the optional part of the gap band. -/
theorem watchdog_sound (t : Timing) (delay gap : Nat) (band : Bool)
    (alarm : watchdog t delay gap band = true) : delay > t.latency ∨ threshold t < gap := by
  simp [watchdog, missed] at alarm
  exact alarm.imp_right And.left

/-- Detection ends at publication. The application has yet to read and react. -/
def detection (t : Timing) : Option Nat :=
  t.publication.map fun j => t.deadline + 2 * t.latency + t.resolution + j

/-- Input for strict-mode classification on a route declaring both D and a budget. -/
def budgetEvidence (t : Timing) (route : Nat) : List StrictMode.Evidence :=
  match detection t with
  | some d => if d ≤ t.routeBudget then [] else [.violation (.routeScoped route)]
  | none => [.violation (.routeScoped route)]

/-- A missing or excessive detection bound refuses this declared-budget route in Locked. -/
theorem unfit_refused (t : Timing) (r : StrictMode.Route)
    (unfit : ∀ bound, detection t = some bound → t.routeBudget < bound) :
    StrictMode.admit .locked (budgetEvidence t r.key) r = none := by
  have flag : budgetEvidence t r.key = [.violation (.routeScoped r.key)] := by
    cases h : detection t with
    | none => simp [budgetEvidence, h]
    | some bound => simp [budgetEvidence, h, Nat.not_le.mpr (unfit bound h)]
  simp [flag, StrictMode.admit, StrictMode.clear, StrictMode.check,
    StrictMode.refuse, StrictMode.Mode.enforcing]

/-- The periodic detector profile requires an evidenced J and a complete reaction budget. -/
def fits (t : Timing) (j : Nat) : Bool :=
  decide (0 < j ∧ 0 < t.producerPeriod ∧ t.producerPeriod + t.jitter ≤ t.deadline ∧
    512 * t.resolution ≤ threshold t ∧ t.publication = some j ∧
    t.deadline + 2 * t.latency + t.resolution + j + t.readDelay + t.reaction ≤ t.routeBudget ∧
    t.routeBudget ≤ t.faultTolerantTimeInterval)

/-- Without J, monitoring still operates but this profile admits no timed reliance. -/
theorem no_finite_claim (t : Timing) (j : Nat) (unknown : t.publication = none) :
    detection t = none ∧ fits t j = false := by
  simp [detection, fits, unknown]

/-- A fitting profile clears the strict detection-budget test for this route. -/
theorem timely_route (t : Timing) (j route : Nat) (ok : fits t j = true) :
    budgetEvidence t route = [] := by
  simp [fits] at ok
  obtain ⟨_, _, _, _, pub, budget, _⟩ := ok
  have h : t.deadline + 2 * t.latency + t.resolution + j ≤ t.routeBudget := by omega
  simp [budgetEvidence, detection, pub, h]

/-- Both arrival allowances, detection, read and reaction fit the allocated FTTI. -/
theorem dual_arrival_fit (t : Timing) (j arrival1 processing arrival2 : Nat)
    (fit : fits t j = true) (first : arrival1 ≤ t.latency) (second : arrival2 ≤ t.latency)
    (work : processing ≤ t.deadline + t.resolution + j + t.readDelay + t.reaction) :
    arrival1 + processing + arrival2 ≤ t.faultTolerantTimeInterval := by
  simp [fits] at fit
  omega

-- SPEC-GAP [L05-GAP-03]: Charge the first strictly-late check and scheduling delay to J.
/-- Time from the last true arrival through observation and completed item reaction. -/
structure Service where
  arrival1 : Nat
  checkDelay : Nat
  publishDelay : Nat
  read : Nat
  react : Nat
  deriving DecidableEq

/-- A supported service opportunity after the band, including scheduling in J. -/
def scheduled (t : Timing) (j : Nat) (s : Service) : Bool :=
  decide (s.arrival1 ≤ t.latency ∧ 0 < s.checkDelay ∧ s.checkDelay + s.publishDelay ≤ j ∧
    s.read ≤ t.readDelay ∧ s.react ≤ t.reaction)

/-- Physical time of the winning check relative to the recorded arrival. -/
def checkGap (t : Timing) (s : Service) : Nat :=
  threshold t + t.resolution + s.checkDelay

/-- The completion instant includes observation and reaction outside the monitor. -/
def completion (t : Timing) (s : Service) : Nat :=
  s.arrival1 + checkGap t s + s.publishDelay + s.read + s.react

/-- Under actual silence the scheduled check detects it and reaction ends within FTTI. -/
theorem silence_progress (t : Timing) (s : Service) (j : Nat) (band : Bool)
    (budget : fits t j = true) (service : scheduled t j s = true) :
    missed t (checkGap t s) band = true ∧ completion t s ≤ t.faultTolerantTimeInterval := by
  simp [scheduled] at service
  constructor
  · apply beyond_band
    unfold checkGap
    omega
  · have bound := dual_arrival_fit t j s.arrival1
      (t.deadline + t.resolution + s.checkDelay + s.publishDelay + s.read + s.react)
      t.latency budget service.1 (Nat.le_refl _) (by omega)
    unfold completion checkGap threshold
    omega

/-- Narrowed generations need a watchdog on every calling thread and a domain reset. -/
structure ThreadWatchdog where
  period : Nat
  callSlotRate : Nat
  peerEntryRate : Nat
  coversAllThreads : Bool
  resetBeforeResume : Bool
  deriving DecidableEq

/-- Both reuse limits are strict. The rates are per watchdog time unit. -/
def protectedReuse (w : ThreadWatchdog) : Bool :=
  w.coversAllThreads && w.resetBeforeResume &&
  decide (0 < w.period ∧ w.period * w.callSlotRate < 2^28 ∧ w.period * w.peerEntryRate < 2^22)

/-- Detect a stalled calling thread only after its no-progress period. -/
def stallAlarm (w : ThreadWatchdog) (idle : Nat) : Bool :=
  w.coversAllThreads && decide (w.period < idle)

/-- An undetected stall cannot hide a wrap while the watchdog contract holds. -/
theorem no_alarm_within_windows (w : ThreadWatchdog) (idle : Nat)
    (safe : protectedReuse w = true) (quiet : stallAlarm w idle = false) :
    idle * w.callSlotRate < 2^28 ∧ idle * w.peerEntryRate < 2^22 := by
  simp [protectedReuse] at safe
  simp [stallAlarm, safe.1.1] at quiet
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ quiet) safe.2.2.1,
         Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ quiet) safe.2.2.2⟩

/-- An example set of completed inventory reviews. -/
def reviewed : Inventory := ⟨true, true, true⟩

/-- A release with panic abort, overflow checks and no test hooks. -/
def exampleBinary : Binary := ⟨true, true, false, false, true, reviewed, reviewed, reviewed⟩

/-- D = 1000, L = 24, r = 2, J = 10. Detection takes at most 1060 ticks. -/
def exampleTiming : Timing := ⟨980, 20, 1000, 24, 2, some 10, 20, 30, 1110, 1110⟩

/-- An execution reaching the FTTI exactly. -/
def exampleService : Service := ⟨24, 1, 9, 20, 30⟩

#guard releaseGate exampleBinary
#guard !buildGuard true { exampleBinary with abortOnPanic := false }
#guard !releaseGate { exampleBinary with overflowChecks := false }
#guard !releaseGate { exampleBinary with testHookInImage := true }
#guard !releaseGate { exampleBinary with wire := { reviewed with removedReviewed := false } }
#guard fits exampleTiming 10
#guard !fits { exampleTiming with routeBudget := 1109 } 10
#guard !fits { exampleTiming with publication := some 0 } 0
#guard detection exampleTiming = some 1060
#guard detection { exampleTiming with publication := none } = none
#guard StrictMode.admit .locked
  (budgetEvidence { exampleTiming with publication := none } 7) StrictMode.exampleRoute = none
#guard StrictMode.admit .report
  (budgetEvidence { exampleTiming with routeBudget := 1059 } 7) StrictMode.exampleRoute = some .asilB
#guard !missed exampleTiming 1024 true
#guard !missed exampleTiming 1026 false
#guard missed exampleTiming 1026 true
#guard missed { exampleTiming with publication := none } 1027 false
#guard !watchdog exampleTiming 24 1024 false
#guard watchdog exampleTiming 25 1024 false
#guard !missed exampleTiming (recordedGap 1001 24 0) false
#guard scheduled exampleTiming 10 exampleService
#guard completion exampleTiming exampleService = 1110
#guard !scheduled exampleTiming 10 { exampleService with checkDelay := 2 }
#guard protectedReuse ⟨1, 2^28 - 1, 2^22 - 1, true, true⟩
#guard !protectedReuse ⟨1, 2^28, 2^22 - 1, true, true⟩
#guard !stallAlarm ⟨10, 1, 1, true, true⟩ 10
#guard stallAlarm ⟨10, 1, 1, true, true⟩ 11

end UPProtocol.Safety.AssumptionsOfUse
