import UPProtocol.Spec.Safety.Timing

/-! # Clock observations at the installation boundary -/
namespace UPProtocol.Platform

/-- Coordinates are distinct even when the readings coincide. -/
inductive ClockDomain where
  /-- Unix milliseconds. -/
  | unixMs
  /-- Suspend-inclusive elapsed milliseconds from the current boot. -/
  | bootMs
  /-- Awake elapsed milliseconds. -/
  | monoMs
  /-- Monitor-specific scale. -/
  | monitorTicks
  deriving DecidableEq

/-- One provider incarnation and its checked range. -/
structure ClockSource where
  /-- Provider identity. -/
  source : Nat
  /-- Incarnation. -/
  generation : Nat
  /-- Rate and maximum duration. -/
  scale : Safety.ClockScale
  /-- Inclusive range limit. -/
  maxReading : Nat
  deriving DecidableEq

/-- A failed sample carries no scalar. -/
structure Reading where
  /-- Observed coordinate. -/
  domain : ClockDomain
  /-- Provider. -/
  source : Nat
  /-- Observed incarnation. -/
  generation : Nat
  /-- Converted value, if available. -/
  value : Option Nat
  deriving DecidableEq

/-- Validate source, units and range before applying any caller-specific policy. -/
def sample? (d : ClockDomain) (c : ClockSource) (r : Reading) : Option Nat :=
  if r.domain = d ∧ r.source = c.source ∧ r.generation = c.generation ∧
      0 < c.scale.nsPerTick ∧ (d = .monitorTicks ∨ c.scale.nsPerTick = 1000000) then
    r.value.bind fun n => if n ≤ c.maxReading then some n else none
  else none

/-- A pair is captured in one event and never assembled from two service iterations. -/
structure ClockEvent where
  /-- Active installation. -/
  installation : Nat
  /-- Capture ordinal. -/
  event : Nat
  /-- Elapsed clock read. -/
  mono : Reading
  /-- Unix clock read. -/
  wall : Reading
  deriving DecidableEq

/-- Failed service checks retain time and count the failed decision. -/
structure ServiceClock where
  /-- Effective service coordinate. -/
  now : Nat
  /-- Missing required samples. -/
  failures : Nat
  deriving DecidableEq

/-- Use one effective Unix reading for aging and stop evaluation. -/
def serviceTime (s : ServiceClock) (c : ClockSource) (r : Reading) :
    ServiceClock × Option Nat :=
  match sample? .unixMs c r with
  | some n => let t := max s.now n
              ({ s with now := t }, some t)
  | none => ({ s with failures := s.failures + 1 }, none)

/-- Positive wire TTL uses strict-past expiry. Missing required wall time refuses admission. -/
def ttlAdmitted (c : ClockSource) (r : Reading) (created ttl : Nat) : Bool :=
  ttl == 0 || (sample? .unixMs c r).any (· ≤ created + ttl)

/-- Only admission creates a wait. Its descriptor travels with every successor. -/
structure AdmittedWait where
  private mk ::
  /-- Full source contract at admission, including its scale, range and incarnation. -/
  admitted : ClockSource
  /-- In particular, suspend-inclusive and awake milliseconds never interchange. -/
  domain : ClockDomain
  /-- The original bounded wait machine, including the last held reading. -/
  loop : Safety.WaitLoop

/-- Start a new history on each admission. Monitor ticks cannot stand in for milliseconds. -/
def openWait (s : Safety.WaitSetup) (c : ClockSource) (d : ClockDomain)
    (now duration : Nat) : Option AdmittedWait :=
  if d ≠ .monitorTicks ∧ c.scale.nsPerTick = 1000000 ∧
      duration ≤ c.scale.maxDuration ∧ now + duration ≤ c.maxReading then
    let kind := if d = .unixMs then Safety.ClockKind.wall else .monotonic
    (Safety.admitWait s (now + duration)).map fun loop =>
      ⟨c, d, { loop with clock := ⟨c.source, kind, some now⟩ }⟩
  else none

/-- Compare against admission before sampling. Feed the event to the existing wait machine. -/
def recheck (w : AdmittedWait) (current : ClockSource) (r : Reading) (ready : Bool) :
    AdmittedWait × Safety.WaitEvent :=
  let clock := w.loop.clock
  let event : Safety.WaitEvent :=
    if w.admitted = current ∧ clock.source = current.source then
      let d := w.domain
      match sample? d current r with
      | none => .clockFail
      | some t =>
        if clock.rollback t then .clockFail
        else match w.loop.stage with
          | .notifying _ => .wake t ready
          | .timeOnly => .timerResume t ready
          | .done _ => .signal
          | _ => .check t ready
    else .clockFail
  (⟨w.admitted, w.domain, Safety.stepWait w.loop event⟩, event)

end UPProtocol.Platform
