import UPProtocol.Spec.Prelude

/-!
# Deadline admission and full-width monitoring

## Main definitions
`Timing`, `deadlineError`, `monitorStep`, `serve` and `reactionFits`. `recordDelayedReport`
records a pull report behind the monitor clock, and `serveDraining` records every report already
emitted before it checks the open gap.

## Main theorems
See `Thm.Safety.Timing` for admission, suspension and silence bounds.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc
  `req~ssr-qos-invalid-below-arrival-latency~1`, `req~ssr-qos-invalid-short-deadline~1`
* safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc
  `req~ssr-qos-deadline-resolution~1`, `req~ssr-qos-gap-counted-once~1`,
  `req~ssr-qos-no-miss-under-threshold~1`, `req~ssr-qos-arrival-pull~2`
* safety/requirements/up-rust/up-l1/bindings/interface/arrivals-failures-and-responses.adoc
  `req~ssr-binding-arrival-reports~1`
* safety/requirements/up-rust/up-l1/route-observation/servicing-period-and-ttl-admission.adoc
  `req~ssr-qos-detection-bound-stated~3`, `req~ssr-qos-unestablished-j-counting-operates~1`
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-iterations~4`, `req~ssr-wait-returns~5`,
  `req~ssr-wait-returns-on-wake~4`, `req~ssr-wait-wake-pass-limit-time-only~1`,
  `req~ssr-wait-time-only-unsupported-refused~3`, `req~ssr-wait-returns-on-peer-death~4`
-/

namespace UPProtocol.Safety

/-- All durations are integral ticks of this monotonic clock. -/
structure ClockScale where
  /-- Nanoseconds in one clock tick. -/
  nsPerTick : Nat
  /-- Largest duration representable in ticks. -/
  maxDuration : Nat
  deriving DecidableEq

/-- Delivery records push arrivals immediately. A pull binding must support reporting. -/
inductive Binding where
  /-- Record at delivery. -/
  | push
  /-- Use explicit reports from the binding. -/
  | pull (canReport : Bool)
  deriving DecidableEq

/-- J runs from the band end to publication. No J means no finite detection claim. -/
structure Timing where
  /-- Common unit and range. -/
  clock : ClockScale
  /-- Arrival mechanism. -/
  binding : Binding
  /-- Requested deadline D. -/
  deadline : Nat
  /-- Declared reporting latency L. -/
  latency : Nat
  /-- Measurement step r. -/
  resolution : Nat
  /-- Optional bound J. -/
  publication : Option Nat
  deriving DecidableEq

/-- End of the gap band, relative to the preceding recorded arrival. -/
def Timing.bandEnd (t : Timing) : Nat := t.deadline + t.latency + t.resolution

/-- Maximum interval from a true arrival to detection, including both latency allowances. -/
def Timing.detection (t : Timing) : Option Nat :=
  t.publication.map fun j => t.latency + t.bandEnd + j

/-- Ordinary setup errors identify the affected setting even in Off. -/
inductive DeadlineError where
  /-- Deadline shorter than arrival latency. -/
  | belowLatency
  /-- Fewer than 1,024 ns. -/
  | tooShort
  /-- No pull arrival capability. -/
  | noReports
  /-- Push latency is nonzero. -/
  | pushLatency
  /-- Invalid scale or duration range. -/
  | clock
  /-- Invalid measurement step. -/
  | resolution
  deriving DecidableEq

/-- The mandatory setting checks precede any reaction budget or policy evaluation. -/
def deadlineError (t : Timing) : Option DeadlineError :=
  if t.deadline < t.latency then some .belowLatency
  else if t.clock.nsPerTick = 0 ∨ t.clock.maxDuration < t.bandEnd then some .clock
  else if t.deadline * t.clock.nsPerTick < 1024 then some .tooShort
  else if t.binding = .pull false then some .noReports
  else if t.binding = .push ∧ t.latency ≠ 0 then some .pushLatency
  else if t.resolution = 0 ∨ t.deadline + t.latency < 512 * t.resolution then
    some .resolution
  else none

/-- Sufficient local periodic profile. Read and application reaction lie outside J. -/
structure Budget where
  /-- Nominal inter-arrival time. -/
  period : Nat
  /-- Upper variation in the period. -/
  jitter : Nat
  /-- Time from publication to application read. -/
  readDelay : Nat
  /-- Time from read to completed action. -/
  reaction : Nat
  /-- Allocated route time. -/
  routeLimit : Nat
  /-- Fault tolerant time interval. -/
  ftti : Nat
  deriving DecidableEq

/-- Stronger deployment check, distinct from mandatory setup and the strict budget finding. -/
def reactionFits (t : Timing) (b : Budget) : Bool :=
  match t.publication with
  | none => false
  | some j =>
    decide (0 < j ∧ 0 < b.period ∧ b.period + b.jitter ≤ t.deadline ∧
      t.latency + t.bandEnd + j + b.readDelay + b.reaction ≤ b.routeLimit ∧
      b.routeLimit ≤ b.ftti)

/-- Each selected queue arrival has an independently observed report timestamp. -/
structure Arrival where
  /-- True arrival tick. -/
  actual : Nat
  /-- Report tick. -/
  recorded : Nat

/-- Consecutive selected reports only. Reject inverted stamps before taking differences. -/
def recordedGap (a b : Arrival) : Option Nat :=
  if a.actual ≤ a.recorded ∧ b.actual ≤ b.recorded ∧
      a.actual ≤ b.actual ∧ a.recorded ≤ b.recorded then
    some (b.recorded - a.recorded)
  else none

/-- An independent latency witness catches equal delays invisible in a gap comparison. -/
def lateReport (t : Timing) (a : Arrival) : Bool :=
  decide (a.actual + t.latency < a.recorded)

/-- A saturating, atomically published count and its saturation flag. -/
structure Count where
  /-- Current total. -/
  value : Nat := 0
  /-- The reporting ceiling has been reached. -/
  saturated : Bool := false
  deriving DecidableEq

/-- Increment with a configurable reporting ceiling. A saturated count stays exactly where it
saturated, value and flag (`req~ssr-fault-counter-stays-saturated~1`,
`req~ssr-qos-miss-count-saturates~1`). -/
def Count.bump (c : Count) (limit : Nat) : Count :=
  if c.saturated then c
  else { value := min limit (c.value + 1), saturated := decide (limit ≤ c.value + 1) }

/-- The gap serial and origin are captured together. Entry creates gap zero. -/
structure Monitor where
  /-- Recorded start of the current gap. -/
  origin : Nat
  /-- Most recent linearization time. -/
  now : Nat
  /-- Gap identity across suspension. -/
  serial : Nat := 0
  /-- Sticky miss latch. -/
  credited : Bool := false
  /-- Current counter. -/
  count : Count := {}
  /-- Published snapshot. -/
  visible : Count := {}
  /-- Last application observation. -/
  readout : Option Count := none
  /-- Last reaction time. -/
  reacted : Option Nat := none
  deriving DecidableEq

/-- Runtime entry opens the first gap without recording an arrival. -/
def enterMonitor (atTick : Nat) : Monitor := { origin := atTick, now := atTick }

/-- An early in-band decision is permitted. The upper boundary still permits zero. -/
def missed (t : Timing) (gap : Nat) (early : Bool) : Bool :=
  decide (t.bandEnd < gap) || (early && decide (t.deadline + t.latency < gap))

/-- A stale resumed checker cannot apply a result to a new gap. -/
def checkGap (t : Timing) (limit : Nat) (s : Monitor) (serial stamp : Nat)
    (early : Bool) : Monitor :=
  if serial = s.serial ∧ ¬s.credited ∧ missed t (stamp - s.origin) early then
    { s with credited := true, count := s.count.bump limit }
  else s

/-- Timestamped linearization events. Hints never reset a gap. -/
inductive Event where
  /-- Queue arrival reported at this step. -/
  | arrival (actual : Nat) (early : Bool)
  /-- Attempt a check for the specified gap. -/
  | check (serial : Nat) (early : Bool)
  /-- Publish the latest counter. -/
  | publish
  /-- Take a current snapshot. -/
  | read
  /-- Respond to a positive reading. -/
  | react
  /-- Wake without evidence of arrival. -/
  | hint

/-- Ignore backwards operations. A read flushes the current count as a single snapshot. -/
def monitorStep (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat) (e : Event) :
    Monitor :=
  if stamp < s.now then s else
  let current := { s with now := stamp }
  match e with
  | .check id early => checkGap t limit current id stamp early
  | .arrival actual early =>
    if actual > stamp then s else
    let closed := checkGap t limit current s.serial stamp early
    { closed with serial := s.serial + 1, origin := stamp, credited := false,
                  visible := closed.count }
  | .publish => { current with visible := s.count }
  | .read => { current with visible := s.count, readout := some s.count }
  | .react =>
    if s.readout.any (fun c => c.value > 0 || c.saturated) then
      { current with reacted := some stamp }
    else current
  | .hint => current

/-- Arbitrary competing checks on an interval with no arrival, including stale tokens. -/
structure Probe where
  /-- Time of attempt. -/
  stamp : Nat
  /-- Observed gap identity. -/
  serial : Nat
  /-- Count within the uncertain band. -/
  early : Bool

/-- No arrival event occurs during this silent interval. -/
def silent (t : Timing) (limit : Nat) (s : Monitor) (xs : List Probe) : Monitor :=
  xs.foldl (fun m p => monitorStep t limit m p.stamp (.check p.serial p.early)) s

/-- Times for one winning path, after arbitrary competing checks and no further arrivals. -/
structure Service where
  /-- Winning check time. -/
  check : Nat
  /-- Publication time. -/
  publish : Nat
  /-- Observation time. -/
  read : Nat
  /-- Action completion time. -/
  react : Nat

/-- End-to-end schedule contract for a silent interval. Quantify over all possible winners. -/
def scheduled (t : Timing) (b : Budget) (origin j : Nat) (p : Service) : Prop :=
  origin + t.bandEnd < p.check ∧ p.check ≤ p.publish ∧
  p.publish ≤ origin + t.bandEnd + j ∧ p.publish ≤ p.read ∧
  p.read ≤ p.publish + b.readDelay ∧ p.read ≤ p.react ∧ p.react ≤ p.read + b.reaction

/-- The scheduled check, publication and application operations run on the actual monitor. -/
def serve (t : Timing) (limit : Nat) (s : Monitor) (p : Service) : Monitor :=
  let checked := monitorStep t limit s p.check (.check s.serial false)
  let published := monitorStep t limit checked p.publish .publish
  let observed := monitorStep t limit published p.read .read
  monitorStep t limit observed p.react .react

/-- Record a fresh pull report at emission (`req~ssr-qos-arrival-pull~2`): one monitor advance
at its recorded tick, including an overflowing report. Only stamp validity gates recording; the
binding's latency promise (`lateReport`) and actual-time order are separate binding claims. -/
def recordReport (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival) (early : Bool) :
    Monitor :=
  monitorStep t limit s a.recorded (.arrival a.actual early)

/-- Whether a miss already credited to the open gap stays credited to the gap that a delayed
report opens (`req~ssr-qos-gap-counted-once~1`). A credited miss was charged by a check at some
instant `c ≤ s.now`. A report behind the monitor clock (`a.recorded < s.now`) reveals that the
silence the check charged was in fact split at `a.recorded`. The credit belongs to the closed gap
when that gap was itself chargeable when it closed (even in the uncertain band): a check before
`a.recorded` could only have charged that gap, and otherwise its own closure charges it. Then the
next gap starts uncredited and is charged at its own check. When the closed gap was not chargeable
the published miss can only belong to the silence after `a.recorded`, so the credit moves to the
next gap and the same uninterrupted silence is never charged twice. A report not behind the
monitor closes a gap whose every check already ran, so the credit stays with the closed gap. -/
def creditCarried (t : Timing) (s : Monitor) (a : Arrival) : Bool :=
  s.credited && decide (a.recorded < s.now) && !missed t (a.recorded - s.origin) true

/-- Record a fresh pull report whose emission tick `a.recorded` may precede the monitor's latest
linearization time (`req~ssr-binding-arrival-reports~1`, `req~ssr-qos-arrival-pull~2`). The
binding stamps the report independently and may emit it after an interleaved service point or a
later queue boundary. The report closes the current gap at its own emission tick, charging it
once if it is a miss not yet credited, advances the gap serial exactly once and anchors the next
gap at that emission tick: the last real emission stays the ordering key and the gap origin
(OQ-84). A miss already published for the open gap is attributed by `creditCarried`, never
charged twice and never taken back (`req~ssr-qos-gap-counted-once~1`). The linearization time
never moves backward. This is exactly `recordReport` whenever the report is not behind the
monitor (`recordDelayedReport_eq_recordReport`). -/
def recordDelayedReport (t : Timing) (limit : Nat) (s : Monitor) (a : Arrival) (early : Bool) :
    Monitor :=
  if a.actual > a.recorded then s else
  let closed := checkGap t limit { s with now := max s.now a.recorded } s.serial a.recorded early
  { closed with serial := s.serial + 1, origin := a.recorded, credited := creditCarried t s a,
                visible := closed.count }

/-- Record, in the order given, every listed pull report that the binding emitted at or before
`stamp` and not before the open gap began. A report emitted after `stamp` waits for a later
pass; a report older than the open gap is left to the receiver's refusal
(`req~ssr-qos-arrival-pull~2`, `req~ssr-binding-arrival-reports~1`). -/
def drainReports (t : Timing) (limit : Nat) (s : Monitor) (stamp : Nat)
    (emitted : List Arrival) : Monitor :=
  emitted.foldl (fun m a =>
    if m.origin ≤ a.recorded ∧ a.recorded ≤ stamp then recordDelayedReport t limit m a false
    else m) s

/-- A service pass that first records every report already emitted by its check tick, then runs
the scheduled check, publication and application operations. A timely arrival whose report was
emitted before the check therefore closes its gap before that gap can be charged
(`req~ssr-qos-no-miss-under-threshold~1`, `req~ssr-qos-arrival-pull~2`). -/
def serveDraining (t : Timing) (limit : Nat) (s : Monitor) (emitted : List Arrival)
    (p : Service) : Monitor :=
  serve t limit (drainReports t limit s p.check emitted) p

/-- Committed terminal outcome of a blocking non-idle wait (
`req~ssr-bound-work-iterations~4`, `req~ssr-wait-returns~5`). -/
inductive WaitOutcome where
  /-- Awaited readiness observed at `t ≤ D`. -/
  | ready
  /-- Awaited peer death detected locally at `t ≤ D`. -/
  | peerDead
  /-- Committed terminal send failure observed at `t ≤ D` (`req~ssr-wait-returns~5`). -/
  | sendFailed
  /-- Explicit cancellation recorded at `t ≤ D`. -/
  | cancelled
  /-- Still pending strictly after `D` or on a failed required clock read. -/
  | expired
  deriving DecidableEq, Repr

/-- Control phase of a blocking non-idle wait enforcing the whole-call `W + 3` recheck-pass bound
(`req~ssr-bound-work-iterations~4`, `req~ssr-wait-wake-pass-limit-time-only~1`). -/
inductive WaitStage where
  /-- Before the initial check. -/
  | initial
  /-- Waiting on notifications after `reentries` (`≤ W`) wake-driven re-entries. -/
  | notifying (reentries : Nat)
  /-- Bounded interruption-absorbing time-only continuation after `W` re-entries and the
  switching pass. Non-terminal OS interruptions are absorbed internally and consume no pass. -/
  | timeOnly
  /-- Still-false check observed at `t = D`: commits nothing and does not re-enter wait. -/
  | atDeadline
  /-- Committed terminal outcome (immutable). -/
  | done (outcome : WaitOutcome)
  deriving DecidableEq, Repr

/-- Kind of the clock that governs a wait's logical deadline. -/
inductive ClockKind where
  /-- Monotonic clock (waits and setup bounds). -/
  | monotonic
  /-- Wall clock (positive-TTL RPC call waits). -/
  | wall
  deriving DecidableEq, Repr

/-- Checked observation boundary of a wait's deadline clock
(`req~ssr-platform-monotonic-rollback~1`): instance identity, kind and latest held successful
reading. A failed read, including a detected rollback, never becomes held. -/
structure DeadlineClock where
  /-- Clock instance. Readings compare only within one instance. -/
  source : Nat := 0
  /-- Clock kind. -/
  kind : ClockKind := .monotonic
  /-- Latest held successful reading. -/
  held : Option Nat := none
  deriving DecidableEq, Repr

/-- A monotonic reading earlier than the held one is a failed read. A wall reading never is
(`req~ssr-clock-wall-adjustment-not-rollback~1`). -/
def DeadlineClock.rollback (c : DeadlineClock) (t : Nat) : Bool :=
  c.kind == .monotonic && c.held.any (t < ·)

/-- Hold a successful reading. -/
def DeadlineClock.hold (c : DeadlineClock) (t : Nat) : DeadlineClock := { c with held := some t }

/-- Adopt a reading the element already holds. Only one of the same instance is comparable. -/
def DeadlineClock.adopt (c : DeadlineClock) (source t : Nat) : DeadlineClock :=
  if source == c.source && !c.rollback t then c.hold t else c

/-- Whole-call state of one blocking non-idle wait. -/
structure WaitLoop where
  /-- Logical deadline `D`. -/
  deadline : Nat
  /-- Setup-data wake-pass re-entry limit `W`. -/
  wakeLimit : Nat
  /-- Current control phase. -/
  stage : WaitStage := .initial
  /-- Recheck passes executed so far across the whole call. -/
  passes : Nat := 0
  /-- Bounded finalization transitions taken out of `.atDeadline` (`≤ 1`). -/
  finalizationSteps : Nat := 0
  /-- Deadline clock observation boundary. -/
  clock : DeadlineClock := {}
  deriving DecidableEq, Repr

/-- Events observed by a blocking non-idle wait. -/
inductive WaitEvent where
  /-- Initial or post-`t = D` state/time check. -/
  | check (t : Nat) (ready : Bool)
  /-- Backend notification return followed by an element state and clock recheck. -/
  | wake (t : Nat) (ready : Bool)
  /-- Locally detected peer death (`req~ssr-wait-returns-on-peer-death~4`). -/
  | peerDeath (t : Nat)
  /-- Committed terminal send failure (`req~ssr-wait-returns~5`). -/
  | sendFail (t : Nat)
  /-- Explicit cancellation. -/
  | cancel (t : Nat)
  /-- Non-terminal OS interruption of the time-only backend timer; absorbed internally. -/
  | timerInterrupt (t : Nat)
  /-- Resumption check of the time-only continuation. -/
  | timerResume (t : Nat) (ready : Bool)
  /-- Failed required read of the deadline clock. -/
  | clockFail
  /-- Irrelevant notification filtered inside the time-only backend: no state or clock read. -/
  | signal
  deriving DecidableEq, Repr

/-- Deadline-clock reading an event depends on. Interruptions and filtered signals read none. -/
def WaitEvent.reading : WaitEvent → Option Nat
  | .check t _ | .wake t _ | .timerResume t _ | .peerDeath t | .sendFail t | .cancel t => some t
  | .timerInterrupt _ | .clockFail | .signal => none

/-- Element state-and-time recheck. An early false timer return stays inside the backend. -/
def WaitEvent.recheck (deadline : Nat) : WaitEvent → Bool
  | .check _ _ | .wake _ _ => true
  | .timerResume t ready => !(decide (t < deadline) && !ready)
  | _ => false

/-- Checked boundary (`req~ssr-clock-failure-expired~1`): a rollback read becomes `.clockFail`. -/
def WaitLoop.normalize (s : WaitLoop) (e : WaitEvent) : WaitEvent :=
  match e.reading with
  | some t => if s.clock.rollback t then .clockFail else e
  | none => e

/-- Hold the reading of a normalized event. -/
def DeadlineClock.observe (c : DeadlineClock) (e : WaitEvent) : DeadlineClock :=
  match e.reading with
  | some t => c.hold t
  | none => c

/-- Bounded resumption decision of the time-only continuation, charged one pass. A still-false
recheck strictly before `D` changes nothing; such a wake or check is never admitted. -/
def resumeTimeOnly (s : WaitLoop) (t : Nat) (ready : Bool) : WaitLoop :=
  if t < s.deadline && !ready then s
  else
    let p := s.passes + 1
    if t > s.deadline then { s with stage := .done .expired, passes := p }
    else if ready then { s with stage := .done .ready, passes := p }
    else { s with stage := .atDeadline, passes := p }

/-- One step of the interruption-absorbing time-only continuation
(`req~ssr-wait-wake-pass-limit-time-only~1`, `req~ssr-wait-returns~5`): filtered signals,
non-terminal OS interruptions and early false timer returns are absorbed without a pass. Every
check, wake or resumption at or after `D`, or finding readiness, takes the same charged
resumption decision. Qualifying terminal events are preserved. -/
def stepTimeOnly (s : WaitLoop) (e : WaitEvent) : WaitLoop :=
  match e with
  | .timerInterrupt _ | .signal => s
  | .wake t ready | .check t ready | .timerResume t ready => resumeTimeOnly s t ready
  | .peerDeath t =>
    { s with stage := .done (if t > s.deadline then .expired else .peerDead) }
  | .sendFail t =>
    { s with stage := .done (if t > s.deadline then .expired else .sendFailed) }
  | .cancel t =>
    { s with stage := .done (if t > s.deadline then .expired else .cancelled) }
  | .clockFail => { s with stage := .done .expired }

/-- Serialized decision of the blocking non-idle wait on a normalized event
(`req~ssr-bound-work-iterations~4`, `req~ssr-wait-returns~5`, `req~ssr-wait-returns-on-wake~4`,
`req~ssr-wait-wake-pass-limit-time-only~1`, `req~ssr-wait-returns-on-peer-death~4`). -/
def decideWait (s : WaitLoop) (e : WaitEvent) : WaitLoop :=
  match s.stage with
  | .done _ => s
  | .initial =>
    match e with
    | .check t ready =>
      let p := s.passes + 1
      if t > s.deadline then { s with stage := .done .expired, passes := p }
      else if ready then { s with stage := .done .ready, passes := p }
      else if t == s.deadline then { s with stage := .atDeadline, passes := p }
      else { s with stage := .notifying 0, passes := p }
    | .peerDeath t =>
      { s with stage := .done (if t > s.deadline then .expired else .peerDead) }
    | .sendFail t =>
      { s with stage := .done (if t > s.deadline then .expired else .sendFailed) }
    | .cancel t =>
      { s with stage := .done (if t > s.deadline then .expired else .cancelled) }
    | .clockFail => { s with stage := .done .expired }
    | _ => s
  | .notifying r =>
    match e with
    | .wake t ready =>
      let p := s.passes + 1
      if t > s.deadline then { s with stage := .done .expired, passes := p }
      else if ready then { s with stage := .done .ready, passes := p }
      else if t == s.deadline then { s with stage := .atDeadline, passes := p }
      else if r < s.wakeLimit then { s with stage := .notifying (r + 1), passes := p }
      else { s with stage := .timeOnly, passes := p }
    | .peerDeath t =>
      { s with stage := .done (if t > s.deadline then .expired else .peerDead) }
    | .sendFail t =>
      { s with stage := .done (if t > s.deadline then .expired else .sendFailed) }
    | .cancel t =>
      { s with stage := .done (if t > s.deadline then .expired else .cancelled) }
    | .clockFail => { s with stage := .done .expired }
    | _ => s
  | .timeOnly => stepTimeOnly s e
  | .atDeadline =>
    let f := s.finalizationSteps + 1
    match e with
    | .check t ready | .wake t ready =>
      if t > s.deadline then { s with stage := .done .expired, finalizationSteps := f }
      else if ready then { s with stage := .done .ready, finalizationSteps := f }
      else s
    | .peerDeath t =>
      { s with stage := .done (if t > s.deadline then .expired else .peerDead),
               finalizationSteps := f }
    | .sendFail t =>
      { s with stage := .done (if t > s.deadline then .expired else .sendFailed),
               finalizationSteps := f }
    | .cancel t =>
      { s with stage := .done (if t > s.deadline then .expired else .cancelled),
               finalizationSteps := f }
    | .clockFail => { s with stage := .done .expired, finalizationSteps := f }
    | _ => s


/-- Admission of a normalized event (`req~ssr-wait-returns~5`,
`req~ssr-wait-wake-pass-limit-time-only~1`). The time-only continuation admits filtered signals,
interruptions, terminal events and the bounded resumption, never a still-false recheck before
`D`. Once `.atDeadline` is reached only a single bounded finalization transition is admitted. -/
def admittedDecision (s : WaitLoop) (e : WaitEvent) : Bool :=
  match s.stage, e with
  | .done _, _ => true
  | .initial, .check _ _ | .initial, .peerDeath _ | .initial, .sendFail _
  | .initial, .cancel _ | .initial, .clockFail => true
  | .initial, .wake _ _ | .initial, .timerInterrupt _ | .initial, .timerResume _ _
  | .initial, .signal => false
  | .notifying _, .wake _ _ | .notifying _, .peerDeath _ | .notifying _, .sendFail _
  | .notifying _, .cancel _ | .notifying _, .clockFail => true
  | .notifying _, .check _ _ | .notifying _, .timerInterrupt _
  | .notifying _, .timerResume _ _ | .notifying _, .signal => false
  | .timeOnly, .timerInterrupt _ | .timeOnly, .signal | .timeOnly, .timerResume _ _
  | .timeOnly, .peerDeath _ | .timeOnly, .sendFail _ | .timeOnly, .cancel _
  | .timeOnly, .clockFail => true
  | .timeOnly, .check t ready | .timeOnly, .wake t ready =>
    !(decide (t < s.deadline) && !ready)
  | .atDeadline, .check t ready | .atDeadline, .wake t ready => decide (t > s.deadline) || ready
  | .atDeadline, .peerDeath _ | .atDeadline, .sendFail _ | .atDeadline, .cancel _
  | .atDeadline, .clockFail => true
  | .atDeadline, .timerInterrupt _
  | .atDeadline, .timerResume _ _ | .atDeadline, .signal => false

/-- One serialized step: normalize the reading at the checked clock boundary, decide, then hold
the successful reading of an admitted decision only (`req~ssr-wait-acceptance-event~1`,
`req~ssr-clock-failure-expired~1`). A reading carried by an out-of-phase or otherwise unadmitted
event is never adopted, so it cannot turn a later timely reading into a spurious rollback.
Committed outcomes are never changed. -/
def stepWait (s : WaitLoop) (e : WaitEvent) : WaitLoop :=
  let e' := s.normalize e
  { decideWait s e' with
    clock := if admittedDecision s e' then s.clock.observe e' else s.clock }

/-- Admitted single step of a wait trace, judged on the normalized event. -/
def admittedWaitStep (s : WaitLoop) (e : WaitEvent) : Bool :=
  admittedDecision s (s.normalize e)

/-- Whether every step of `es` from `s` obeys the bounded wait and finalization discipline. -/
def admittedWaitTrace (s : WaitLoop) : List WaitEvent → Bool
  | [] => true
  | e :: es => admittedWaitStep s e && admittedWaitTrace (stepWait s e) es

/-- Execute a finite sequence of wait events. -/
def runWait (s : WaitLoop) (es : List WaitEvent) : WaitLoop :=
  es.foldl stepWait s

/-- Setup data for a blocking non-idle wait together with the platform backend capabilities
(`req~ssr-wait-time-only-unsupported-refused~3`). Omitted capabilities default to `false`. -/
structure WaitSetup where
  /-- Setup-data wake-pass re-entry limit `W`. -/
  wakeLimit : Nat
  /-- The backend provides a bounded time-only continuation that absorbs non-terminal OS
  interruptions internally against unchanged `D` while preserving qualifying terminal events. -/
  absorbsInterruptions : Bool := false
  /-- The backend provides bounded non-spinning deadline finalization at `t = D` without another
  deliberate wait while preserving qualifying terminal events. -/
  boundedFinalization : Bool := false
  deriving DecidableEq, Repr

/-- Setup admission of a wait configuration (`req~ssr-wait-time-only-unsupported-refused~3`):
a backend lacking either an interruption-absorbing time-only continuation against unchanged `D`
or bounded non-spinning deadline finalization at equality is refused at setup before runtime
entry, so no wait loop is ever created for it. -/
def admitWait (c : WaitSetup) (deadline : Nat) : Option WaitLoop :=
  if c.absorbsInterruptions && c.boundedFinalization then
    some { deadline, wakeLimit := c.wakeLimit }
  else none

end UPProtocol.Safety
