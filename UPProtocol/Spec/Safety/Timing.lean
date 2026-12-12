import UPProtocol.Spec.Prelude

/-!
# Deadline admission and full-width monitoring

## Main definitions
`Timing`, `deadlineError`, `monitorStep`, `serve` and `reactionFits`.

## Main theorems
See `Thm.Safety.Timing` for admission, suspension and silence bounds.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc
  `req~ssr-qos-invalid-below-arrival-latency~1`, `req~ssr-qos-invalid-short-deadline~1`
* safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc
  `req~ssr-qos-deadline-resolution~1`, `req~ssr-qos-gap-counted-once~1`
* safety/requirements/up-rust/up-l1/route-observation/servicing-period-and-ttl-admission.adoc
  `req~ssr-qos-detection-bound-stated~1`, `req~ssr-qos-unestablished-j-counting-operates~1`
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

/-- J covers dispatch through visible publication. No J means no finite detection claim. -/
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

/-- Increment with a configurable reporting ceiling. -/
def Count.bump (c : Count) (limit : Nat) : Count :=
  { value := min limit (c.value + 1), saturated := decide (limit ≤ c.value + 1) }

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

end UPProtocol.Safety
