import UPProtocol.Spec.Wires.Epoch
import UPProtocol.Spec.Wires.Identity

/-!
# One fixed sender table and serialized receive order

## Main definitions
acquire, commit and receive model try-lock contention and one committed transition.

## Main theorems
contention_preserves and epoch_replay distinguish acquisition from counter judgment.

## up-spec References
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-first-frame-delivered~2)
* up-l1/wires/e2e/incarnations-and-resync.adoc (req~wire-e2e-run-adopted~2)
* up-l1/wires/e2e/replay-window.adoc (req~wire-e2e-replay-window~1)
* The cumulative never-arrived figure keeps a numeric floor with separate sticky saturation and
  completeness indications, under the deploying profile's optional ceiling.
-/

namespace UPProtocol.Wires.Replay

open E2E

/-- A single publication includes the precision of its count. -/
inductive Count where
  /-- Complete evidence below the ceiling. -/
  | exact (n : Nat)
  /-- At or beyond the u32 ceiling. -/
  | saturated
  /-- An arrival may be missing from the evidence. -/
  | unknown
  deriving Repr, DecidableEq

/-- Publication of a count under an optional ceiling. The neutral wire fixes no ceiling
(`none` keeps exact counts); a deploying profile supplies its own publication width
A saturated count is never labelled exact. -/
def readingAt : Option Nat → Nat → Count
  | none, n => .exact n
  | some c, n => if n < c then .exact n else .saturated

/-- An unknown contribution makes the cumulative result incomplete permanently. -/
def accumulateAt (c : Option Nat) : Count → Count → Count
  | .unknown, _ | _, .unknown => .unknown
  | .exact n, .exact m => readingAt c (n + m)
  | _, _ => .saturated

/-- Saturate at an optional publication ceiling; `none` keeps the exact value. -/
def satAt : Option Nat → Nat → Nat
  | none, n => n
  | some c, n => min n c

/-- The cumulative never-arrived figure under an optional publication ceiling: the saturating sum
of every proven contribution (its numeric floor, never decreasing), a sticky saturation
indication set once a proven sum reaches the ceiling, and a sticky incompleteness indication set
by any unknown contribution. The two indications are independent: neither hides the other and
neither loses the floor. With no ceiling the sum is exact neutral arithmetic. -/
structure Cumulative where
  /-- Saturating sum of proven contributions. -/
  value : Nat := 0
  /-- A proven sum reached the ceiling. -/
  saturated : Bool := false
  /-- Some contribution was unknown. -/
  incomplete : Bool := false
  deriving Repr, DecidableEq

/-- Fold one adoption's contribution into the cumulative figure under ceiling `c`. An exact
contribution adds with saturation at `c`; a saturated contribution is a proven count at or
beyond `c`; an unknown contribution only marks the figure incomplete, keeping the floor. -/
def Cumulative.add (c : Option Nat) (x : Cumulative) : Count → Cumulative
  | .exact n =>
    let total := x.value + n
    { x with value := satAt c total, saturated := x.saturated || c.any (· ≤ total) }
  | .saturated => { x with value := c.getD x.value, saturated := true }
  | .unknown => { x with incomplete := true }

/-- Publication of the cumulative figure as one count: exact only when complete and
unsaturated. -/
def Cumulative.reading (x : Cumulative) : Count :=
  if x.incomplete then .unknown else if x.saturated then .saturated else .exact x.value

/-- Fixed budgets for distinct stamps and loss markers.
If even the marker budget is exhausted, conservatively distrust every nonempty prefix. -/
structure Evidence where
  /-- Per-list bound chosen at initialization. -/
  budget : Nat := 64
  /-- Distinct arrivals, newest first. -/
  seen : List Stamp := []
  /-- Stamps for which the sole evidence may have been lost. -/
  uncertain : List Stamp := []
  /-- Some lost evidence cannot be localized. -/
  overflow : Bool := false
  deriving Repr, DecidableEq

/-- Losing a redundant copy cannot invalidate the retained observation. -/
def missed (e : Evidence) (s : Stamp) : Evidence :=
  if s ∈ e.seen ∨ s ∈ e.uncertain then e
  else if e.uncertain.length < e.budget then {e with uncertain := s :: e.uncertain}
  else {e with overflow := true}

/-- Record even refused stamps. A fresh copy can restore evidence for that one stamp. -/
def remember (e : Evidence) (s : Stamp) : Evidence :=
  if s ∈ e.seen then e
  else
    let updated := s :: e.seen
    let kept := {e with seen := updated.take e.budget, uncertain := e.uncertain.erase s}
    match updated[e.budget]? with
    | some evicted => missed kept evicted
    | none => kept

/-- Prefix membership excludes the adopting counter, other incarnations and higher arrivals. -/
def before (s x : Stamp) : Bool :=
  decide (x.incarnation = s.incarnation ∧ x.counter < s.counter)

/-- Subtract each evidenced prefix arrival once. Full prefix coverage proves zero even when
earlier evidence overflowed (parity with `Safety.missingPrefix` / `full_prefix_zero`). -/
def absent (c : Option Nat) (e : Evidence) (s : Stamp) : Count :=
  let count := (e.seen.filter (before s)).length
  if count = s.counter then .exact 0
  else if e.overflow || e.uncertain.any (before s) then .unknown
  else readingAt c (s.counter - count)

/-- Separate saturating figures. The pending figure is a gauge. The publication ceiling is a
deployment parameter, absent in the neutral wire. -/
structure Figures where
  /-- Publication ceiling for every figure, or `none` for exact neutral counts. -/
  ceiling : Option Nat := none
  /-- Original join stamp, including the counter. -/
  join : Option Stamp := none
  /-- Sum of adoption counters. Re-adoption can overcount actual nondelivery. -/
  notDelivered : Count := .exact 0
  /-- Latest adoption, distinct from having had no adoption. -/
  neverArrived : Option Count := none
  /-- Cumulative never-arrived figure with its own saturation and completeness indications. -/
  cumulative : Cumulative := {}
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

/-- The route-counter u32 ceiling is independent of 48-bit counters. -/
def sat (n : Nat) : Nat := min n (2^32 - 1)

/-- A held stamp belongs to the winner only. History supports refusal classification. -/
structure Slot where
  /-- Replay and run registers. -/
  state : State := .init
  /-- Winner awaiting commit. -/
  held : Option Stamp := none
  /-- Initial incarnation. -/
  first : Option Nat := none
  /-- Displaced reference window's high (`window.high`) captured by `account` on the last
  immediate restart (`Event.restart`). Under a strict increasing policy (`p.strict = true`),
  where run re-adoption cannot occur (`req~wire-e2e-run-adopted~2`,
  `req~wire-e2e-replay-window~1`), that displaced window is the retired incarnation's sole
  delivered epoch, so `retiredHigh` also bounds its lifetime delivered counters; on a non-strict
  route where an incarnation can be re-adopted with a fresh epoch window, `retiredHigh` reflects
  only the last displaced window high rather than an earlier epoch's maximum. -/
  retiredHigh : Option Nat := none
  /-- Evidence never controls replay. -/
  evidence : Evidence := {}
  /-- Current per-sender diagnostic cells. -/
  figures : Figures := {}

/-- Update one refusal count, leaving other causes alone. -/
def charge (f : Figures) (why : Option Cause) : Figures :=
  {f with refused := fun c =>
    if why = some c then satAt f.ceiling (f.refused c + 1) else f.refused c}

/-- A filled hole counts late on both topics and requests, even on request delivery. -/
def lateArrival (st : State) (s : Stamp) : Bool :=
  (reference st).any fun r =>
    decide (s.incarnation = r.incarnation) && missing r.window s.counter

/-- The join records its coordinates independently. Only a run adoption (`.resync`, re-adoption
included) contributes to the two adoption figures; a join and an immediate restart change neither
figure. -/
def observe (x : Slot) (s : Stamp) (j : Result) : Figures :=
  let f := charge x.figures j.refusal
  match j.event with
  | .join => {f with join := some s}
  | .resync =>
    let n := absent f.ceiling x.evidence s
    {f with
      notDelivered := accumulateAt f.ceiling f.notDelivered (readingAt f.ceiling s.counter)
      neverArrived := some n
      cumulative := f.cumulative.add f.ceiling n}
  | _ => f

/-- Apply all increments once in the same logical transaction as the replay decision. On
`Event.restart`, `retiredHigh` records the displaced reference window's `window.high`; all other
events (including `Event.resync`) leave `retiredHigh` unchanged. -/
def account (x : Slot) (s : Stamp) (j : Result) : Slot :=
  let f := observe x s j
  { state := j.next
    evidence := remember x.evidence s
    first := if j.event = .join then some s.incarnation else x.first
    retiredHigh := if j.event = .restart then (reference x.state).map (·.window.high)
      else x.retiredHigh
    figures := { f with
      pending := pending j.next
      lost := satAt f.ceiling (f.lost + j.lost)
      late := satAt f.ceiling (f.late + (lateArrival x.state s).toNat)
      gaps := satAt f.ceiling (f.gaps + j.gap.toNat)
      restarts := satAt f.ceiling (f.restarts + (decide (j.event = .restart)).toNat)
      resyncs := satAt f.ceiling (f.resyncs + (decide (j.event = .resync)).toNat) } }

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
  /-- No protected payload bearing this encoding. -/
  | unprotected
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

/-- A loser cannot judge the stamp. Preserve any resulting diagnostic uncertainty. -/
def contend (x : Slot) (s : Stamp) : Slot :=
  {x with figures := charge x.figures (some .contended), evidence := missed x.evidence s}

/-- A linearization point after admission. A loser leaves the winner in place. -/
def acquire (t : Table) (id : Nat) (s : Stamp) : Receipt :=
  let x := t.cells id
  if x.held.isSome then
    ⟨put t id (contend x s), .contended⟩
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

/-- Route metadata alone fixes the incoming header, even for undeclared numbers. -/
def incoming (k : RouteKey) : Kind :=
  if k.kind = .request then .request else .topic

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
    if let some why := verifySerialized (incoming t.plan.key) n a.payload then
      throw (.integrity why)
    let p := t.policy n.expected
    if !eligible p || !onRoute t.plan.key p.route then throw .setup
    return n.expected

/-- All preflight failures bypass acquisition and all replay effects. -/
def receive (t : Table) (a : Arrival) : Receipt :=
  match preflight t a with
  | .error why => ⟨t,why⟩
  | .ok id => transact t id (stamp a.payload)

end UPProtocol.Wires.Replay

namespace UPProtocol.Wires.Replay.Checked

open E2E

/-- Installed protection facts. CRC provides no writer authentication. -/
structure AdmissionPolicy where
  /-- Only profile one is defined. -/
  profile : Nat
  /-- Deployment evidence of exclusive writers. -/
  isolated : Bool
  /-- Local binding domain. -/
  bus : Nat
  /-- Agreed enclosing encoding. -/
  encoding : Nat
  /-- Fixed sender capacity. -/
  slots : Nat
  /-- Physical ceiling including the header. -/
  maxFrame : Nat
  /-- Largest admitted increase. -/
  maxJump : Nat
  /-- Strict resynchronization threshold. -/
  confirmations : Nat
  deriving DecidableEq

/-- Exact-width guard for direct callers as well as byte-driven callers. -/
def stampWF (s : Stamp) : Bool := s.counter < 2^48 && s.incarnation < 2^80

/-- The topic header must fit the physical ceiling. -/
def extentOK (p : AdmissionPolicy) (n : Nat) : Bool :=
  32 ≤ n && n ≤ p.maxFrame

/-- Impossible deployments are setup errors independent of the packet length. -/
def policyOK (p : AdmissionPolicy) : Bool :=
  32 ≤ p.maxFrame && p.maxFrame < 2^32 && 0 < p.slots &&
    2 ≤ p.confirmations && p.confirmations ≤ 255 && 0 < p.maxJump && p.maxJump < 2^48

/-- Check the complete accepted window, including below-floor mask sentinels. -/
def historyOK (p : Policy) (r : Reference) : Bool :=
  let w := r.window
  w.floor ≤ w.high && w.high < 2^48 && bit w 0 &&
    (List.range 64).all (fun i => w.floor + i ≤ w.high || bit w i) &&
    r.incarnation < 2^80 && r.newest < 2^80 &&
    (!p.increasing || r.incarnation ≤ r.newest) && (!p.strict || r.incarnation == r.newest) &&
    r.retired.all (fun i => i < r.newest && i != r.incarnation && p.increasing)

/-- Direct callers must provide a reachable-width run and admissible reference history. -/
def stateOK (p : Policy) : State → Bool
  | .init => true
  | .synced r => historyOK p r
  | .resyncing r u =>
    historyOK p r && classify p r u.candidate == .candidate && u.count < p.limit.value &&
    u.count ≤ u.last && u.last < 2^48 && u.candidate < 2^80

/-- Validate the installed route before considering encoding or enclosed data. -/
def topicInstalled (p : AdmissionPolicy) (t : Table) : Bool :=
  policyOK p && t.plan.senders.length ≤ p.slots && incoming t.plan.key == .topic &&
    (configureRoute t.plan).any fun ids => ids.all fun id =>
      let rules := t.policy id
      eligible rules && onRoute t.plan.key rules.route && rules.limit.value == p.confirmations &&
        stateOK rules (t.cells id).state

/-- The first applicable outer refusal precedes all inner wire judgments. -/
def screenTopic (p : AdmissionPolicy) (bus encoding : Nat) (t : Table) (a : Arrival) :
    Option Stage :=
  if !member t.plan a.sender then some .membership
  else if !a.onTime then some .ttl
  else if !p.isolated || p.profile != 1 || bus != p.bus || encoding != p.encoding then
    some .unprotected
  else if !topicInstalled p t then some .setup
  else if !a.formatOK || a.payload.length > p.maxFrame then some .encoding
  else none

/-- No refusal before replay changes the table. Candidates are judged only after integrity. -/
def topicEntry (p : AdmissionPolicy) (bus encoding : Nat) (t : Table) (a : Arrival) : Receipt :=
  if let some why := screenTopic p bus encoding t a then ⟨t,why⟩
  else if !extentOK p a.payload.length then ⟨t, .integrity .corrupt⟩
  else match preflight t a with
    | .error why => ⟨t,why⟩
    | .ok id =>
      let s := stamp a.payload
      let prior := reference (t.cells id).state
      if !stampWF s || !((configureRoute t.plan).any (·.contains id)) then ⟨t,.setup⟩
      else if prior.any (fun x => x.incarnation == s.incarnation &&
          x.window.high + p.maxJump < s.counter) then ⟨t,.integrity .corrupt⟩
      else transact t id s

/-- The receiver's durable floor is advanced atomically with verification. -/
structure Ledger where
  /-- Durable epoch. -/
  floor : Nat
  /-- Maximum counter on this lane. -/
  high : Option Nat
  /-- Exclusive uncommitted join. -/
  held : Option Stamp
  /-- Finite audit history. -/
  retired : List Nat
  deriving DecidableEq

/-- Commit requires the actual held stamp. Abort never consumes replay space. -/
def finishJoin (s : Ledger) (x : Stamp) (commitOK : Bool) (keep : Nat) : Ledger :=
  if s.held != some x then s
  else if !commitOK || !stampWF x || keep > 64 || x.incarnation < s.floor ||
      (x.incarnation == s.floor && s.high.any (x.counter ≤ ·)) then { s with held := none }
  else
    let hist := if x.incarnation == s.floor then s.retired else s.floor :: s.retired
    ⟨x.incarnation, some x.counter, none, hist.take keep⟩

/-- Independent local-time silence and bounded rolling invalidity alarms. -/
structure Watch where
  /-- Last conservative tick. -/
  recorded : Nat
  /-- Last accepted sample. -/
  lastGood : Nat
  /-- Most recent bounded history. -/
  errors : List Bool
  /-- Latched before processing a late sample. -/
  stalled : Bool
  /-- Hysteretic invalidity alarm. -/
  alarm : Bool
  deriving DecidableEq

/-- A missing tick input cannot suppress a timeout. Invalid and absent are distinct. -/
def observeSample (s : Watch) (actual tick timeout width raiseAt clearAt : Nat)
    (sample : Option Bool) : Option Watch := do
  guard (s.recorded ≤ tick && actual ≤ tick && s.lastGood ≤ s.recorded &&
    0 < timeout && clearAt < raiseAt && raiseAt ≤ width && width ≤ 255)
  let errors := (match sample with
    | none => s.errors
    | some valid => (!valid) :: s.errors).take width
  let count := errors.count true
  return ⟨tick,if sample == some true then tick else s.lastGood,errors,
    s.stalled || tick > s.lastGood + timeout, count ≥ raiseAt || (s.alarm && count > clearAt)⟩

-- Reply inspection lives in Wires.Lease, downstream of both RPC and native acquisition.

/-- The durable floor must be consulted before granting exclusive ownership. -/
def beginJoin (s : Ledger) (x : Stamp) : Option Ledger := do
  guard (s.held.isNone && stampWF x && s.floor ≤ x.incarnation &&
    (s.floor < x.incarnation || s.high.all (· < x.counter)))
  return {s with held := some x}

/-- The transaction ends either in commit or in a release of the same claim. -/
def recordJoin (s : Ledger) (x : Stamp) (verified : Bool) (cap : Nat) : Ledger :=
  match beginJoin s x with
  | none => s
  | some a => finishJoin a x verified cap

end UPProtocol.Wires.Replay.Checked
