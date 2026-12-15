import UPProtocol.Spec.Wires.Slots

/-!
# Profile 1 replay and diagnostic accounting

## Main definitions
`judgeWindow`, `replay`, `pending`, `remember` and `observeRun` implement a Publish sender slot
by delegating replay-window judgment, epoch classification, retirement, resynchronization runs
and eviction accounting to the canonical Layer 2 `UPProtocol.Wires.Replay` definitions.

## Main theorems
See `Thm.Safety.Replay` for reference continuity, Layer 2 equivalence and conditional recovery.

## up-spec References
* safety/requirements/up-rust/up-l1/wires/e2e/arrival-history.adoc
  `req~ssr-e2e-saturation-not-exact~1`, `req~ssr-e2e-lost-history-safe~1`
* up-l1/wires/e2e/replay-window.adoc `req~wire-e2e-window-judges-frame~1`
  `req~wire-e2e-window-late-bit-set~1`, `req~wire-e2e-reference-change-lost~1`
* up-l1/wires/e2e/incarnations-and-resync.adoc `req~wire-e2e-run-extended~1`
  `req~wire-e2e-other-restart-cost~2`, `req~wire-e2e-receiver-at-most-one-retired~1`
* safety/requirements/up-rust/up-l1/wires/e2e/diagnostic-figures.adoc
  `req~ssr-e2e-figures-saturating~1`, `req~ssr-e2e-gap-counted-at-once~1`,
  `req~ssr-e2e-adoption-not-delivered~2`, `req~ssr-e2e-never-arrived-reported~2`,
  `req~ssr-e2e-never-arrived-reported-at-adoption~2`, `req~ssr-e2e-never-arrived-unknown~2`,
  `req~ssr-e2e-cumulative-incomplete~2`
-/

namespace UPProtocol.Safety

/-- One admitted sender stamp. Incarnation is the unsigned 80-bit Start/Entropy pair. -/
structure Stamp where
  /-- Combined start and entropy. -/
  incarnation : Nat
  /-- Unsigned frame number. -/
  counter : Nat
  deriving DecidableEq

/-- Convert a Safety stamp to the canonical Layer 2 `Wires.E2E.Stamp`. -/
def Stamp.toWires (s : Stamp) : Wires.E2E.Stamp :=
  ⟨s.counter, s.incarnation⟩

/-- Clear bits represented as at most 63 missing counters, never an unbounded history. -/
structure Window where
  /-- First observed counter of this reference. -/
  floor : Nat
  /-- Highest accepted counter. -/
  high : Nat
  /-- Missing eligible counters. -/
  holes : List Nat := []
  deriving DecidableEq

/-- Embed a sparse Safety window into the canonical Layer 2 64-bit `Wires.Replay.Window`. -/
def Window.toWires (w : Window) : Wires.Replay.Window :=
  { floor := w.floor, high := w.high,
    seenBitmap := Vector.ofFn fun i =>
      decide (i.val = 0 ∨ w.high < w.floor + i.val ∨ (w.high - i.val) ∉ w.holes) }

/-- Project a canonical Layer 2 `Wires.Replay.Window` to its ordered sparse missing-hole list. -/
def Window.ofWires (w : Wires.Replay.Window) : Window :=
  { floor := w.floor, high := w.high,
    holes := ((List.finRange 64).filterMap fun i =>
      if decide (0 < i.val ∧ w.floor + i.val ≤ w.high) && !w.seenBitmap[i.val] then
        some (w.high - i.val)
      else none).reverse }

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
  /-- The binding supplied no new acquisition credit for this installation. -/
  | staleReport
  /-- Unauthorized writer. -/
  | excluded
  deriving DecidableEq

/-- Map a canonical Layer 2 `Wires.Replay.Cause` into the Safety `Fault` taxonomy. -/
def causeToFault : Wires.Replay.Cause → Fault
  | .belowFloor => .belowFloor
  | .outOfWindow => .outside
  | .duplicate => .duplicate
  | .lateTopic => .late
  | .stale | .retired | .older => .stale
  | .contended => .busy
  | .undeclaredSource => .undeclaredSource
  | .early .corrupt => .corrupt
  | .early .undeclaredID => .undeclaredId
  | .early .identityMismatch => .mismatch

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

/-- Slide or mark via canonical Layer 2 `Wires.Replay.judge .topic`. -/
def judgeWindow (w : Window) (c : Nat) : Judgment :=
  let ww := w.toWires
  let j := Wires.Replay.judge .topic ww c
  let nextWin := if j.window == ww then w else Window.ofWires j.window
  { window := nextWin, refusal := j.refusal.map causeToFault, lost := j.lost, gap := j.gap }

/-- Run length counts increases after the initial observation. -/
structure Run where
  /-- Incarnation under evaluation. -/
  candidate : Nat
  /-- Last record high. -/
  last : Nat
  /-- Number of strict advances. -/
  increases : Nat
  deriving DecidableEq

/-- Convert a Safety candidate run to the canonical Layer 2 `Wires.Replay.Run`. -/
def Run.toWires (r : Run) : Wires.Replay.Run :=
  ⟨r.candidate, r.increases, r.last⟩

/-- Project a canonical Layer 2 `Wires.Replay.Run` back to a Safety `Run`. -/
def Run.ofWires (r : Wires.Replay.Run) : Run :=
  ⟨r.candidate, r.last, r.count⟩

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

/-- Convert a Safety reference (without candidate run) to Layer 2 `Wires.Replay.Reference`. -/
def Reference.toWires (r : Reference) : Wires.Replay.Reference :=
  ⟨r.active, r.window.toWires, r.newest, r.retired⟩

/-- Convert an optional Safety reference to canonical Layer 2 `Wires.Replay.State`. -/
def stateToWires : Option Reference → Wires.Replay.State
  | none => .init
  | some r =>
    match r.run with
    | none => .synced r.toWires
    | some run => .resyncing r.toWires run.toWires

/-- Project a Layer 2 `Wires.Replay.State` back to `Option Reference`, preserving an unchanged
prior window object when the canonical window did not change. -/
def stateOfWires (prior : Option Reference) : Wires.Replay.State → Option Reference
  | .init => none
  | .synced r =>
    let win := match prior with
      | some p => if r.window == p.window.toWires then p.window else Window.ofWires r.window
      | none => Window.ofWires r.window
    some ⟨r.incarnation, r.newest, win, r.retired, none⟩
  | .resyncing r run =>
    let win := match prior with
      | some p => if r.window == p.window.toWires then p.window else Window.ofWires r.window
      | none => Window.ofWires r.window
    some ⟨r.incarnation, r.newest, win, r.retired, some (Run.ofWires run)⟩

/-- A fresh reference begins at the observed counter using canonical `Wires.Replay.start`. -/
def joinAt (s : Stamp) : Reference :=
  { active := s.incarnation, newest := s.incarnation,
    window := Window.ofWires (Wires.Replay.start s.counter) }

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

/-- Map canonical Layer 2 `Wires.Replay.Event` to Safety `Change`. -/
def eventToChange : Wires.Replay.Event → Change
  | .ordinary => .same
  | .join => .joined
  | .restart => .restart
  | .resync => .resync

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

/-- Project a canonical Layer 2 `Wires.Replay.Result` to a Safety `Decision`. -/
def resultOfWires (prior : Option Reference) (res : Wires.Replay.Result) : Decision :=
  let keep := if res.event = .ordinary then prior else none
  { next := stateOfWires keep res.next,
    refusal := res.refusal.map causeToFault,
    change := eventToChange res.event,
    lost := res.lost,
    gap := res.gap }

/-- Build the canonical Layer 2 non-strict topic replay policy for a valid limit. -/
def topicPolicy (increasing : Bool) (lim : Wires.Replay.Limit) : Wires.Replay.Policy :=
  { route := .topic, increasing, strict := false, limit := lim }

/-- Topic run handling delegates to canonical `Wires.Replay.track` on admitted limits `[1, 255]`
and preserves newest and retired registers on adoption. -/
def candidate (limit : Nat) (r : Reference) (s : Stamp) : Decision :=
  match Wires.Replay.configure (some limit) with
  | some lim =>
    resultOfWires (some r) (Wires.Replay.track lim r.toWires (r.run.map Run.toWires) s.toWires)
  | none =>
    let run := extendRun r.run s
    if run.increases = limit then
      { next := some { r with active := s.incarnation, run := none,
                              window := Window.ofWires (Wires.Replay.start s.counter) },
        change := .resync, lost := Wires.Replay.evicted r.window.toWires 64 }
    else { next := some { r with run := some run }, refusal := some .stale }

/-- Topic replay dispatcher delegating to canonical Layer 2 `Wires.Replay.dispatch` on every
admitted limit `[1, 255]` (and reusing `judgeWindow`/`Wires.Replay.evicted` outside it). -/
def replay (increasing : Bool) (limit : Nat) (state : Option Reference) (s : Stamp) :
    Decision :=
  match Wires.Replay.configure (some limit) with
  | some lim =>
    resultOfWires state
      (Wires.Replay.dispatch (topicPolicy increasing lim) (stateToWires state) s.toWires)
  | none =>
    match state with
    | none => { next := some (joinAt s), change := .joined }
    | some r =>
      if s.incarnation = r.active then
        let j := judgeWindow r.window s.counter
        let next := { r with window := j.window, run := if j.refusal.isSome then r.run else none }
        { next := some next, refusal := j.refusal, gap := j.gap, lost := j.lost }
      else if increasing && r.newest < s.incarnation then
        { next := some { joinAt s with retired := some r.active },
          change := .restart, lost := Wires.Replay.evicted r.window.toWires 64 }
      else if increasing && r.retired = some s.incarnation then
        { next := some r, refusal := some .stale }
      else candidate limit r s

/-- Increment a diagnostic figure without wrapping. -/
def saturating (n add : Nat) : Nat := min (2^32 - 1) (n + add)

/-- Saturated figures stop at `M = 2^32 - 1` and are never reported as exact; only strict
`n < 2^32 - 1` is exact (`req~ssr-e2e-saturation-not-exact~1`,
`req~ssr-e2e-figures-saturating~1`). -/
inductive Figure where
  /-- Proven, representable count strictly below `2^32 - 1`. -/
  | exact (value : Nat)
  /-- Count reached or exceeded the arithmetic ceiling `2^32 - 1` (never exact). -/
  | saturated
  /-- Necessary distinct-arrival evidence was lost. -/
  | unknown
  deriving DecidableEq, Repr

/-- Apply the 32-bit saturation boundary `M = 2^32 - 1`: strict `n < M` is exact, while
landing on or crossing `M` is saturated (`req~ssr-e2e-saturation-not-exact~1`). -/
def figure (n : Nat) : Figure :=
  if n < 2^32 - 1 then .exact n else .saturated

/-- Add two per-event/per-adoption figures. -/
def Figure.add : Figure → Figure → Figure
  | .unknown, _ | _, .unknown => .unknown
  | .saturated, _ | _, .saturated => .saturated
  | .exact a, .exact b => figure (a + b)

/-- Cumulative `neverArrived` figure keeping the saturating capped count (at `M = 2^32 - 1`)
separate from sticky incompleteness, so a cumulative figure can be both saturated and
incomplete simultaneously (`req~ssr-e2e-saturation-not-exact~1`,
`req~ssr-e2e-cumulative-incomplete~2`). -/
structure CumulativeFigure where
  /-- Proven known mass capped at `2^32 - 1`. -/
  value : Nat := 0
  /-- Whether the cumulative count reached or crossed `2^32 - 1` (never exact). -/
  saturated : Bool := false
  /-- Sticky flag set once any run adoption contributed `unknown` (never cleared). -/
  incomplete : Bool := false
  deriving DecidableEq, Repr

/-- Exactness indication: exact only when neither saturated nor incomplete. -/
def CumulativeFigure.isExact (c : CumulativeFigure) : Bool :=
  !c.saturated && !c.incomplete

/-- Accumulate a per-adoption `Figure` into the cumulative `neverArrived` figure:
proven contributions add to the capped count (landing on `2^32 - 1` saturates); `unknown`
preserves the known count and saturation flag while stickily setting `incomplete := true`. -/
def CumulativeFigure.add (c : CumulativeFigure) : Figure → CumulativeFigure
  | .exact n =>
    let total := c.value + n
    if c.saturated || 2^32 - 1 ≤ total then
      { c with value := 2^32 - 1, saturated := true }
    else
      { c with value := total }
  | .saturated => { c with value := 2^32 - 1, saturated := true }
  | .unknown => { c with incomplete := true }

/-- The last adoption's publication is separate from both cumulative figures. -/
structure Adoption where
  /-- Incarnation and counter at the change. -/
  stamp : Stamp
  /-- Number of counters before adoption, irrespective of observed arrivals. -/
  undelivered : Figure
  /-- Number in that prefix with no distinct arrival. -/
  missing : Figure
  deriving DecidableEq

/-- Per-sender diagnostic projection. Pending is derived from canonical `Wires.Replay.pending`. -/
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
  /-- Two bounded lists of distinct observations and potential losses, initially 64 each. -/
  evidence : Wires.Replay.Evidence := {}
  /-- Cumulative never-arrived count with independent saturation and sticky incompleteness. -/
  neverArrived : CumulativeFigure := {}
  /-- Last stamped run publication, retained on immediate restart. Only a decision with
  `change = .resync` publishes anew, even when the stored values would compare equal. -/
  adoption : Option Adoption := none
  /-- Saturating totals per refusal kind. -/
  refused : Fault → Figure := fun _ => .exact 0

/-- Credit one named diagnostic without changing replay state. -/
def refuse (h : History) (why : Fault) : History :=
  { h with refused := fun k => if k = why then (h.refused k).add (.exact 1) else h.refused k }

/-- Current missing bits, delegated directly to canonical Layer 2 `Wires.Replay.pending`. -/
def pending (h : History) : Nat :=
  Wires.Replay.pending (stateToWires h.ref)

/-- A contended valid frame cannot change the reference or run. Mark only a potential
loss of its stamp, without invalidating a retained duplicate. -/
def contend (h : History) (s : Stamp) : History :=
  refuse { h with evidence := Wires.Replay.missed h.evidence s.toWires } .busy

/-- The retained list is distinct and bounded. Filtering it for this incarnation and
prefix counts each counter once, without iterating up to the wire counter. Full coverage
proves zero even when there are too many losses to localize. -/
def missingPrefix (h : History) (s : Stamp) : Figure :=
  let prior := Wires.Replay.before s.toWires
  let count := (h.evidence.seen.filter prior).length
  if count = s.counter then .exact 0
  else if h.evidence.overflow || h.evidence.uncertain.any prior then .unknown
  else figure (s.counter - count)

/-- Commit diagnostics once, including refused late frames. Capture history before insertion.
Only a run adoption (`.resync`, re-adoption included) publishes an adoption and contributes to
the two adoption figures. A join or immediate restart retains the last stamped publication
and contributes zero (`req~ssr-e2e-adoption-not-delivered~2`,
`req~ssr-e2e-never-arrived-reported-at-adoption~2`). -/
def remember (h : History) (s : Stamp) (d : Decision) : History :=
  let event := if d.change = .resync
               then some (Adoption.mk s (figure s.counter) (missingPrefix h s)) else none
  let updated := { h with
    joinedAt := if d.change = .joined then some s else h.joinedAt,
    evidence := Wires.Replay.remember h.evidence s.toWires,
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
