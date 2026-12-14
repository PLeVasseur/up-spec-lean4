import UPProtocol.Spec.Prelude

/-!
# Profile 1 replay and diagnostic accounting

## Main definitions
`judgeWindow`, `replay`, `remember` and `observeRun` implement a Publish sender slot.

## Main theorems
See `Thm.Safety.Replay` for reference continuity and conditional recovery.

## up-spec References
* safety/requirements/up-rust/up-l1/wires/e2e/arrival-history.adoc
  `req~ssr-e2e-saturation-not-exact~1`, `req~ssr-e2e-lost-history-safe~1`
* up-l1/wires/e2e/replay-window.adoc `req~wire-e2e-window-judges-frame~1`
  `req~wire-e2e-window-late-bit-set~1`, `req~wire-e2e-reference-change-lost~1`
* up-l1/wires/e2e/incarnations-and-resync.adoc `req~wire-e2e-run-extended~1`
  `req~wire-e2e-other-restart-cost~2`, `req~wire-e2e-receiver-at-most-one-retired~1`
* safety/requirements/up-rust/up-l1/wires/e2e/diagnostic-figures.adoc
  `req~ssr-e2e-figures-saturating~1`, `req~ssr-e2e-gap-counted-at-once~1`,
  `req~ssr-e2e-adoption-not-delivered~2`, `req~ssr-e2e-never-arrived-reported-at-adoption~2`
-/

namespace UPProtocol.Safety

/-- One admitted sender stamp. Incarnation is the unsigned 80-bit Start/Entropy pair. -/
structure Stamp where
  /-- Combined start and entropy. -/
  incarnation : Nat
  /-- Unsigned frame number. -/
  counter : Nat
  deriving DecidableEq

/-- Clear bits represented as at most 63 missing counters, never an unbounded history. -/
structure Window where
  /-- First observed counter of this reference. -/
  floor : Nat
  /-- Highest accepted counter. -/
  high : Nat
  /-- Missing eligible counters. -/
  holes : List Nat := []
  deriving DecidableEq

/-- Fixed diagnostic causes for the protected topic pipeline. -/
inductive Fault where
  /-- Bad envelope. -/
  | metadata
  /-- No matching outer protection selector. -/
  | unprotected
  /-- TTL exceeded. -/
  | expired
  /-- Unreadable wall time. -/
  | clock
  /-- Extent over limit. -/
  | oversized
  /-- Broken framing or CRC. -/
  | corrupt
  /-- Unknown header identifier. -/
  | undeclaredId
  /-- Source missing from declaration. -/
  | undeclaredSource
  /-- Wrong expected identifier. -/
  | mismatch
  /-- Slot try-lock unavailable. -/
  | busy
  /-- Before reference start. -/
  | belowFloor
  /-- Outside 64-counter window. -/
  | outside
  /-- Already seen. -/
  | duplicate
  /-- Clear topic bit. -/
  | late
  /-- Unadopted or retired incarnation. -/
  | stale
  /-- Inner decoder failed. -/
  | inner
  /-- No further wire counters. -/
  | exhausted
  /-- Failure after consumption. -/
  | encode
  /-- Capacity exhausted. -/
  | pressure
  /-- Invalid binding evidence for a report. -/
  | arrivalReport
  /-- Unauthorized writer. -/
  | excluded
  deriving DecidableEq

/-- Receiver state after a reference-window decision. -/
structure Judgment where
  /-- Updated counter state. -/
  window : Window
  /-- Named failure if any. -/
  refusal : Option Fault := none
  /-- Newly evicted holes. -/
  lost : Nat := 0
  /-- A run was skipped. -/
  gap : Bool := false
  deriving DecidableEq

/-- Slide at most 64 positions. Large skips account for excess loss arithmetically. -/
def judgeWindow (w : Window) (c : Nat) : Judgment :=
  if w.high < c then
    let d := c - w.high
    let kept := w.holes.filter fun x => c - x < 64
    let width := min 63 (d - 1)
    let added := List.range' (c - width) width
    { window := ⟨w.floor, c, added ++ kept⟩,
      lost := w.holes.length - kept.length + (d - 64), gap := decide (1 < d) }
  else if c < w.floor then { window := w, refusal := some .belowFloor }
  else if 64 ≤ w.high - c then { window := w, refusal := some .outside }
  else if c ∈ w.holes then
    { window := { w with holes := w.holes.erase c }, refusal := some .late }
  else { window := w, refusal := some .duplicate }

/-- Run length counts increases after the initial observation. -/
structure Run where
  /-- Incarnation under evaluation. -/
  candidate : Nat
  /-- Last record high. -/
  last : Nat
  /-- Number of strict advances. -/
  increases : Nat
  deriving DecidableEq

/-- One current reference, one retired register and one competing run. -/
structure Reference where
  /-- Reference incarnation. -/
  active : Nat
  /-- Newest adopted for increasing senders. -/
  newest : Nat
  /-- Counter state. -/
  window : Window
  /-- Last retired incarnation. -/
  retired : Option Nat := none
  /-- Current recovery attempt. -/
  run : Option Run := none
  deriving DecidableEq

/-- A fresh reference begins at the observed counter, with no pre-join holes. -/
def joinAt (s : Stamp) : Reference :=
  { active := s.incarnation, newest := s.incarnation, window := ⟨s.counter, s.counter, []⟩ }

/-- A non-increase in the same candidate neither advances nor restarts the run. -/
def extendRun (prior : Option Run) (s : Stamp) : Run :=
  match prior with
  | some r =>
    if r.candidate ≠ s.incarnation then ⟨s.incarnation, s.counter, 0⟩
    else if s.counter ≤ r.last then r
    else { r with last := s.counter, increases := r.increases + 1 }
  | none => ⟨s.incarnation, s.counter, 0⟩

/-- Replacement events are distinguishable from delivery within a retained reference. -/
inductive Change where
  /-- No adoption. -/
  | same
  /-- First reference. -/
  | joined
  /-- Newer increasing start. -/
  | restart
  /-- Candidate run completed. -/
  | resync
  deriving DecidableEq

/-- A decision is retained even when an inner decoder subsequently refuses a value. -/
structure Decision where
  /-- Committed reference. -/
  next : Option Reference
  /-- Optional replay refusal. -/
  refusal : Option Fault := none
  /-- Reference event. -/
  change : Change := .same
  /-- Newly lost counters. -/
  lost : Nat := 0
  /-- New gap. -/
  gap : Bool := false
  deriving DecidableEq

/-- Topic run handling preserves newest and retired on adoption. -/
def candidate (limit : Nat) (r : Reference) (s : Stamp) : Decision :=
  let run := extendRun r.run s
  if run.increases = limit then
    { next := some { r with active := s.incarnation, run := none,
                            window := ⟨s.counter, s.counter, []⟩ },
      change := .resync, lost := r.window.holes.length }
  else { next := some { r with run := some run }, refusal := some .stale }

/-- Topic rules have no strict older-incarnation RPC option. -/
def replay (increasing : Bool) (limit : Nat) (state : Option Reference) (s : Stamp) :
    Decision :=
  match state with
  | none => { next := some (joinAt s), change := .joined }
  | some r =>
    if s.incarnation = r.active then
      let j := judgeWindow r.window s.counter
      let next := { r with window := j.window, run := if j.refusal.isSome then r.run else none }
      { next := some next, refusal := j.refusal, gap := j.gap, lost := j.lost }
    else if increasing && r.newest < s.incarnation then
      { next := some { joinAt s with retired := some r.active },
        change := .restart, lost := r.window.holes.length }
    else if increasing && r.retired = some s.incarnation then
      { next := some r, refusal := some .stale }
    else candidate limit r s

/-- Increment a diagnostic figure without wrapping. -/
def saturating (n add : Nat) : Nat := min (2^32 - 1) (n + add)

/-- The maximum itself can be exact. An attempted increment beyond it is visible. -/
inductive Figure where
  /-- Proven, representable count. -/
  | exact (value : Nat)
  /-- A known contribution exceeded the arithmetic ceiling. -/
  | saturated
  /-- Necessary distinct-arrival evidence was lost. -/
  | unknown
  deriving DecidableEq

/-- Apply the 32-bit arithmetic ceiling after addition. -/
def figure (n : Nat) : Figure :=
  if n < 2^32 then .exact n else .saturated

/-- Incompleteness is sticky, even if a different contribution saturated. -/
def Figure.add : Figure → Figure → Figure
  | .unknown, _ | _, .unknown => .unknown
  | .saturated, _ | _, .saturated => .saturated
  | .exact a, .exact b => figure (a + b)

/-- The last adoption's publication is separate from both cumulative figures. -/
structure Adoption where
  /-- Incarnation and counter at the change. -/
  stamp : Stamp
  /-- Number of counters before adoption, irrespective of observed arrivals. -/
  undelivered : Figure
  /-- Number in that prefix with no distinct arrival. -/
  missing : Figure
  deriving DecidableEq

/-- Per-sender diagnostic projection. Pending is derived from the current holes. -/
structure History where
  /-- Current sender slot. -/
  ref : Option Reference := none
  /-- Evicted or flushed holes. -/
  lost : Figure := .exact 0
  /-- Skipped runs. -/
  gaps : Figure := .exact 0
  /-- First late arrivals. -/
  late : Figure := .exact 0
  /-- Immediate replacements. -/
  restarts : Figure := .exact 0
  /-- Completed candidate runs. -/
  resyncs : Figure := .exact 0
  /-- Counters before adoption. -/
  undelivered : Figure := .exact 0
  /-- First accepted stamp, never replaced on restart. -/
  joinedAt : Option Stamp := none
  /-- Up to 64 distinct observed stamps for pre-adoption diagnostics. -/
  observed : List Stamp := []
  /-- Once lost, history completeness is never inferred again in this instance. -/
  complete : Bool := true
  /-- Unknown differs from a proven zero, including after contention. -/
  neverArrived : Figure := .exact 0
  /-- Publication retained until the next reference change. -/
  adoption : Option Adoption := none
  /-- Saturating totals per refusal kind. -/
  refused : Fault → Figure := fun _ => .exact 0

/-- Credit one named diagnostic without changing replay state. -/
def refuse (h : History) (why : Fault) : History :=
  { h with refused := fun k => if k = why then (h.refused k).add (.exact 1) else h.refused k }

/-- Current missing bits, separate from finalized loss. -/
def pending (h : History) : Nat :=
  (h.ref.map fun r => r.window.holes.length).getD 0

/-- Count distinct observations before this adoption. An empty prefix needs no history. -/
def missingPrefix (h : History) (s : Stamp) : Figure :=
  if s.counter = 0 then .exact 0
  else if !h.complete then .unknown
  else
    let seen := h.observed.countP fun x =>
      decide (x.incarnation = s.incarnation ∧ x.counter < s.counter)
    figure (s.counter - seen)

/-- Commit diagnostics once, including refused late frames. Capture history before insertion.
Only a run adoption (`.resync`, re-adoption included) publishes an adoption and contributes to
the two adoption figures. A join and an immediate restart are not adoptions and add nothing to
either figure (`req~ssr-e2e-adoption-not-delivered~2`,
`req~ssr-e2e-never-arrived-reported-at-adoption~2`). -/
def remember (h : History) (s : Stamp) (d : Decision) : History :=
  let stamps := if s ∈ h.observed then h.observed else s :: h.observed
  let event := if d.change = .resync
               then some (Adoption.mk s (figure s.counter) (missingPrefix h s)) else none
  let updated := { h with
    joinedAt := if d.change = .joined then some s else h.joinedAt,
    observed := stamps.take 64, complete := h.complete && stamps.length ≤ 64,
    adoption := event.orElse fun _ => h.adoption,
    neverArrived := h.neverArrived.add ((event.map Adoption.missing).getD (.exact 0)),
    undelivered := h.undelivered.add ((event.map Adoption.undelivered).getD (.exact 0)),
    ref := d.next, lost := h.lost.add (figure d.lost),
    gaps := h.gaps.add (.exact d.gap.toNat),
    late := h.late.add (.exact (decide (d.refusal = some .late)).toNat),
    restarts := h.restarts.add (.exact (decide (d.change = .restart)).toNat),
    resyncs := h.resyncs.add (.exact (decide (d.change = .resync)).toNat) }
  match d.refusal with
  | none => updated
  | some why => refuse updated why

/-- Run eligible, lock-admitted arrivals in order, retaining every decision. -/
def observeRun (inc : Bool) (limit : Nat) (state : Option Reference) (source : Nat) :
    List Nat → List Decision
  | [] => []
  | c :: cs =>
    let d := replay inc limit state ⟨source, c⟩
    d :: observeRun inc limit d.next source cs

/-- Default two-increase oracle for a different, non-increasing declared sender epoch. -/
def recovery (cs : List Nat) : List (Option Fault) :=
  (observeRun false 2 (some (joinAt ⟨1, 4⟩)) 2 cs).map Decision.refusal

/-- A trace can contain other incarnations but no join, restart or adoption. -/
def continuous (inc : Bool) (limit : Nat) (state : Option Reference) : List Stamp → Prop
  | [] => True
  | x :: xs =>
    let d := replay inc limit state x
    d.change = .same ∧ continuous inc limit d.next xs

end UPProtocol.Safety
