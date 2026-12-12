import UPProtocol.Spec.Wires.Epoch
import UPProtocol.Spec.Wires.Identity

/-!
# One fixed sender table and serialized receive order

## Main definitions
acquire, commit and receive model try-lock contention and one committed transition.

## Main theorems
contention_preserves and epoch_replay distinguish acquisition from counter judgment.

## up-spec References
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-first-frame-delivered~1)
* up-l1/wires/e2e/replay-window.adoc (req~wire-e2e-replay-window~1)
* safety/requirements/up-rust/up-l1/wires/e2e/receiving-slots-and-refusals.adoc
  (req~ssr-e2e-slot-under-lock~1, req~ssr-e2e-contended-refused~1)
-/

namespace UPProtocol.Wires.Replay

open E2E

/-- Separate saturating figures. The pending figure is a gauge, not a running sum. -/
structure Figures where
  /-- Posted losses. -/
  lost : Nat := 0
  /-- Late arrivals including delivered requests. -/
  late : Nat := 0
  /-- Currently unresolved counters. -/
  pending : Nat := 0
  /-- Forward jumps skipping at least one counter. -/
  gaps : Nat := 0
  /-- Immediate restarts. -/
  restarts : Nat := 0
  /-- Completed tracking runs. -/
  resyncs : Nat := 0
  /-- Counts indexed by local cause. -/
  refused : Cause → Nat := fun _ => 0

/-- The logical u32 diagnostic ceiling is independent of 48-bit counters. -/
def sat (n : Nat) : Nat := min n (2^32 - 1)

/-- A held stamp belongs to the winner only. History supports Rust refusal classification. -/
structure Slot where
  /-- Replay and run registers. -/
  state : State := .init
  /-- Winner awaiting commit. -/
  held : Option Stamp := none
  /-- Initial incarnation. -/
  first : Option Nat := none
  /-- Maximum delivered by the retired incarnation. -/
  retiredHigh : Option Nat := none
  /-- Current per-sender diagnostic cells. -/
  figures : Figures := {}

/-- Update one refusal count, leaving other causes alone. -/
def charge (f : Figures) (why : Option Cause) : Figures :=
  {f with refused := fun c => if why = some c then sat (f.refused c + 1) else f.refused c}

/-- A filled hole counts late on both topics and requests, even on request delivery. -/
def lateArrival (st : State) (s : Stamp) : Bool :=
  (reference st).any fun r =>
    decide (s.incarnation = r.incarnation) && missing r.window s.counter

/-- Apply all increments once in the same logical transaction as the replay decision. -/
def account (x : Slot) (s : Stamp) (j : Result) : Slot :=
  let f := charge x.figures j.refusal
  { state := j.next
    first := if j.event = .join then some s.incarnation else x.first
    retiredHigh := if j.event = .restart then (reference x.state).map (·.window.high)
      else x.retiredHigh
    figures := { f with
      pending := pending j.next
      lost := sat (f.lost + j.lost)
      late := sat (f.late + (lateArrival x.state s).toNat)
      gaps := sat (f.gaps + j.gap.toNat)
      restarts := sat (f.restarts + (decide (j.event = .restart)).toNat)
      resyncs := sat (f.resyncs + (decide (j.event = .resync)).toNat) } }

/-- One route with fixed policies and one addressable slot per configured number. -/
structure Table where
  /-- Fixed route declaration. -/
  plan : Plan
  /-- Policy indexed by sender ID. -/
  policy : Nat → Policy
  /-- Logical slot lookup. -/
  cells : Nat → Slot := fun _ => {}

/-- Replace just the selected cell of the logical table. -/
def put (t : Table) (id : Nat) (x : Slot) : Table :=
  {t with cells := fun i => if i = id then x else t.cells i}

/-- Admission stage. Distinguish rejection before locking from a losing try-lock. -/
inductive Stage where
  /-- Route setup failed. -/
  | setup
  /-- Raw membership failed. -/
  | membership
  /-- Invalid source metadata. -/
  | metadata
  /-- Expired arrival. -/
  | ttl
  /-- Outer format rejected. -/
  | encoding
  /-- Common wire fault. -/
  | integrity (fault : Fault)
  /-- Another attempt owns the slot. -/
  | contended
  /-- Stamp held for judgment. -/
  | acquired
  /-- Judgment and diagnostics committed. -/
  | committed (verdict : Result)
  deriving DecidableEq, Repr

/-- Refusal or success with the resulting table, including pending-run changes on stale. -/
structure Receipt where
  /-- Resulting sender table. -/
  table : Table
  /-- Last executed stage. -/
  stage : Stage

/-- This raw metadata determines the route kind. Responses never enter the replay table. -/
def onRoute (k : RouteKey) (r : Route) : Bool :=
  match k.kind, r with
  | .publish, .topic | .notification, .topic | .request, .request => true
  | _, _ => false

/-- A linearization point after admission. A loser increments only contention. -/
def acquire (t : Table) (id : Nat) (s : Stamp) : Receipt :=
  let x := t.cells id
  if x.held.isSome then
    ⟨put t id {x with figures := charge x.figures (some .contended)}, .contended⟩
  else ⟨put t id {x with held := some s}, .acquired⟩

/-- Consume the held stamp exactly once and publish the new judgment state before decoding. -/
def commit (t : Table) (id : Nat) : Option Receipt := do
  let x := t.cells id
  let s ← x.held
  let j := dispatch (t.policy id) x.state s
  return ⟨put t id (account x s j), .committed j⟩

/-- Acquire and finish this attempt. A loser cannot finish the winner's judgment. -/
def transact (t : Table) (id : Nat) (s : Stamp) : Receipt :=
  let r := acquire t id s
  match r.stage with
  | .acquired => (commit r.table id).getD r
  | _ => r

/-- Physical serialized frame plus prior route admission observations. -/
structure Arrival where
  /-- Raw metadata source. -/
  sender : RawSource
  /-- Contiguous protected octets. -/
  payload : Bytes
  /-- Applicable TTL check passed. -/
  onTime : Bool := true
  /-- Declared outer format and storage accepted. -/
  formatOK : Bool := true

/-- Checked identity, frame and slot selection in wire order. -/
def preflight (t : Table) (a : Arrival) : Except Stage Nat := do
  if !member t.plan a.sender then throw .membership
  if !a.onTime then throw .ttl
  if !a.formatOK then throw .encoding
  match bindSource t.plan a.sender with
  | .setup => throw .setup
  | .undeclaredSource => throw .membership
  | .invalidMetadata => throw .metadata
  | .bound n =>
    let p := t.policy n.expected
    if !eligible p || !onRoute t.plan.key p.route then throw .setup
    if let some why := verifySerialized p.route.kind n a.payload then throw (.integrity why)
    return n.expected

/-- All preflight failures bypass acquisition and all replay effects. -/
def receive (t : Table) (a : Arrival) : Receipt :=
  match preflight t a with
  | .error why => ⟨t,why⟩
  | .ok id => transact t id (stamp a.payload)

end UPProtocol.Wires.Replay
