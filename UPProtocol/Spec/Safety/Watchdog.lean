import UPProtocol.Spec.Prelude

/-!
# Narrowed generation watchdog

## Main definitions
`rateContract` and `supervise` model narrowed generations separately from deadline ticks.

## Main theorems
See `Thm.Safety.Watchdog` for per-entry bounds and restart exclusion.

## up-spec References
* safety/elements/up-rust/assumptions-of-use/timing-watchdogs-and-monitors.adoc
  `aou~seooc-narrowed-watchdog-call-slot-bound~1`, `aou~seooc-watchdog-reaction~1`
  `aou~seooc-narrowed-watchdog-peer-entry-bound~1`
-/

namespace UPProtocol.Safety

/-- Scope reuse to exactly one call slot or peer entry. -/
inductive Entry where
  /-- One call slot. -/
  | call (slot : Nat)
  /-- One peer entry. -/
  | peer (index : Nat)
  deriving DecidableEq

/-- Generation modulus of an individual monitored entry. -/
def Entry.window : Entry → Nat
  | .call _ => 2^28
  | .peer _ => 2^22

/-- Count actual reuses in the half-open interval (start, stop]. -/
def reuses (events : List (Nat × Entry)) (key : Entry) (start stop : Nat) : Nat :=
  (events.filter fun (stamp, k) => decide (key = k ∧ start < stamp ∧ stamp ≤ stop)).length

/-- Integrator contract over every interval, including an interrupted observation. -/
def rateContract (events : List (Nat × Entry)) (rate : Entry → Nat) : Prop :=
  ∀ key start stop, reuses events key start stop ≤ (stop - start) * rate key

/-- State of one supervised thread in the current memory domain. -/
structure ThreadState where
  /-- Domain generation. -/
  epoch : Nat
  /-- Last heartbeat. -/
  last : Nat
  /-- Restart required. -/
  stalled : Bool

/-- A domain reset invalidates old handles. Observation alone never renews a heartbeat. -/
inductive Supervision where
  /-- Observe progress. -/
  | observe
  /-- Attempt memory access. -/
  | access (epoch : Nat)
  /-- Restart the memory domain. -/
  | restart

/-- Second component records permission for that access alone, including on resume. -/
def supervise (period stamp : Nat) (s : ThreadState) (op : Supervision) : ThreadState × Bool :=
  if stamp < s.last then (s, false)
  else if op matches .restart then (⟨s.epoch + 1, stamp, false⟩, false)
  else if s.stalled || s.last + period < stamp then ({ s with stalled := true }, false)
  else match op with
    | .access epoch =>
      if epoch = s.epoch then ({ s with last := stamp }, true) else (s, false)
    | _ => (s, false)

/-- Maximum per-entry rates over all call slots and peer entries, per clock tick. -/
structure Rates where
  /-- Highest reuse of any one call slot. -/
  call : Nat
  /-- Highest reuse of any one peer-table entry. -/
  peer : Nat

/-- Choose the correct bound independently for every monitored object. -/
def rateFor (rates : Rates) : Entry → Nat
  | .call _ => rates.call
  | .peer _ => rates.peer

/-- Strict products prevent generation aliasing during bounded observations. -/
def watchdogReady (period : Nat) (rates : Rates) : Bool :=
  decide (0 < period ∧ period * rates.call < 2^28 ∧ period * rates.peer < 2^22)

end UPProtocol.Safety
