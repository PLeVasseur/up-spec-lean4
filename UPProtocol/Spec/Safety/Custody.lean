import UPProtocol.Spec.Platform.Faults
import UPProtocol.Spec.Platform.Entropy
import UPProtocol.Spec.Transport.ZeroCopy

/-! # Durable identity and physical sample ownership across a common transport route -/
namespace UPProtocol.Platform

/-- The raw interface accepts a natural so an oversized value cannot narrow to a valid origin. -/
structure TransportOrigin where
  private mk ::
  /-- Checked, opaque issuer namespace. -/
  value : UInt64
  deriving DecidableEq

/-- Zero is never issued. -/
def transportOrigin (n : Nat) : Option TransportOrigin :=
  if 0 < n ∧ n < 2^64 then some ⟨UInt64.ofNat n⟩ else none

/-- The durable allocator owns the namespace, last issued generation and UUID high water. -/
structure Bank where
  /-- Nonzero publisher incarnation. -/
  origin : TransportOrigin
  /-- Persistent allocator within that incarnation. -/
  bank : UInt64
  /-- Last issued route lease, never reset during recovery. -/
  high : Nat
  /-- Single, newest-first issuer history. -/
  history : Basics.History
  deriving DecidableEq

/-- Frozen authority for one open route. -/
structure Binding where
  /-- Checked transport identity. -/
  origin : TransportOrigin
  /-- Allocating bank. -/
  bank : UInt64
  /-- Admitted route number. -/
  route : Nat
  /-- Unique lease within the bank. -/
  generation : Nat
  deriving DecidableEq

/-- A stale allocator snapshot or ambiguous restart cannot issue a new route lease. -/
def bindRoute (b : Bank) (saved : Option Bank) (route : Nat) : Option (Bank × Binding) :=
  if saved = some b ∧ b.high + 1 < 2^64 ∧ route < 2^32 then
    some ({ b with high := b.high + 1 }, ⟨b.origin, b.bank, route, b.high + 1⟩)
  else none

/-- Commit a fresh draw against the same durable issuer and revision in one transition. -/
def issueDurable (b : Bank) (saved : Option Bank) (rev id gen : Nat)
    (wall : Option Nat) (r : Draw) : Bank × Option Basics.UUID :=
  if saved ≠ some b then (b, none)
  else match issueBasic b.history rev wall id gen r with
    | none => (b, none)
    | some x => ({ b with history := x :: b.history }, some x.pack)

/-- Every lost sample remains charged to its original receiver until actual return. -/
structure ChannelState where
  /-- Installation identity. -/
  binding : Binding
  /-- Frozen settings, including receiver identities and capability facts. -/
  contract : Transport.Route × Transport.Capability
  /-- Mapping bound to this lease, independent of the bank identifier. -/
  mapping : Nat
  /-- Registry row and complete receive grant captured together at installation. -/
  native : Option (NativeAbiDescriptor × Region)
  /-- The actual delivery queue, held loans, callbacks and pending cleanup. -/
  port : Transport.Port
  /-- Per-connection history of lost tickets, independent of cleanup. -/
  loss : List Transport.Ticket
  /-- Last admitted sample generation. -/
  serial : Nat
  /-- Total outstanding receiver permits. -/
  permits : Nat
  deriving DecidableEq

/-- Atomic fan-out and eviction use the same pre-state. Eviction moves a ticket to return
debt. It cannot fund another delivery until the external owner acknowledges cleanup. -/
def offerSample (s : ChannelState) (owner : Binding) (h : Transport.Handle)
    (index : Nat) (signal : Transport.Signal) : UCode × ChannelState :=
  if owner ≠ s.binding ∨ h.route.number ≠ owner.route ∨
      s.contract ≠ (h.route, h.capability) then (.failedPrecondition, s)
  else if s.port.closed then (.notFound, s)
  else if index ≥ h.route.slots ∨ index ≥ 2^32 then (.invalidArgument, s)
  else if s.port.tickets.any (·.key.index == index) then (.failedPrecondition, s)
  else if s.serial + 1 ≥ 2^64 then (.resourceExhausted, s)
  else
    let key := Transport.Key.mk owner.route index (s.serial + 1)
    let out := Transport.publish h.route s.port key signal
    let lost := Transport.droppedOnEnqueue h.route s.port out.exposed
    if out.exposed.isEmpty then (out.code, s)
    else if s.port.tickets.length + out.exposed.length > s.permits then (.resourceExhausted, s)
    else (out.code, { s with
      serial := key.generation, loss := s.loss ++ lost
      port := { out.port with pending := out.port.pending ++ lost } })

/-- Block stale listener operations. Preserve canceled tickets across detach and close. -/
def controlRoute (s : ChannelState) (owner : Binding) (h : Transport.Handle)
    (op : Transport.Control) (caller : Option Transport.Callback) : Option UCode × ChannelState :=
  if owner ≠ s.binding ∨ h.route.number ≠ owner.route ∨
      s.contract ≠ (h.route, h.capability) then (some .failedPrecondition, s)
  else
    let (status, p) := Transport.controlChecked h s.port .library op caller
    let canceled := s.port.queued.filter (!p.queued.contains ·)
    (status, { s with port := { p with pending := p.pending ++ canceled } })

/-- Pull and callback dispatch share the same checked transition. An error preserves state. -/
def takeOwnedSample (s : ChannelState) (owner : Binding) (h : Transport.Handle)
    (receiver : Nat) (push : Bool) : UCode × Option Transport.Ticket × ChannelState :=
  if owner ≠ s.binding ∨ h.route.number ≠ owner.route ∨
      s.contract ≠ (h.route, h.capability) then (.failedPrecondition, none, s)
  else match Transport.takeNextChecked h s.port receiver push with
    | .error code => (code, none, s)
    | .ok (ticket, p) => (.ok, ticket, { s with port := p })

/-- A held or quarantined sample cannot discharge a pending ticket by name alone. -/
def returnSample (s : ChannelState) (owner : Binding) (t : Transport.Ticket)
    (confirmed : Bool) : Option ChannelState :=
  if owner = s.binding ∧ t.key.route = owner.route ∧ confirmed = true then
    (Transport.cleanup s.port t).map fun p => { s with port := p }
  else none

/-- Fixed and bounded paths both preserve presence. A short write never extends a grant. -/
def extentAllowed (fixed : Bool) (requested actual : Option Nat) : Bool :=
  match requested, actual with
  | none, none => true
  | some n, some m => m ≤ n && (!fixed || m == n)
  | _, _ => false

/-- The ordered mask describes meaningful bytes after flattening all nested fields.
Padding, stale contents and shortened tails are never copied from the source. -/
def clearedImage (meaningful : List Bool) (source : List UInt8) : List UInt8 :=
  meaningful.zipIdx.map fun (keep, i) => if keep then source[i]?.getD 0 else 0

/-- A view is reborrowed only while the original mapping, route, ABI and tenure all agree. -/
def typedRead (site : TargetParams) (registry : List NativeAbiDescriptor)
    (layout : NativeAbiDescriptor) (region : Region) (lease : LeaseFacts)
    (s : ChannelState) (owner : Binding) (t : Transport.Ticket) : Bool :=
  decide (owner = s.binding ∧ owner.route = t.key.route ∧ t ∈ s.port.held ∧
    s.contract.1.number = owner.route ∧ s.native = some (layout, region) ∧
    s.contract.1.encoding = layout.encoding ∧
    s.contract.1.wire = .native layout.layoutId layout.extent layout.alignment ∧
    region.mapping = s.mapping ∧ region.generation = owner.generation ∧
    region.stride = s.contract.1.stride ∧ region.slots = s.contract.1.slots ∧
    region.alignment = s.contract.1.alignment ∧ region.alignment = layout.alignment ∧
    region.bytes ≤ s.contract.2.backingBytes) &&
    nativeAbi site registry layout && placed site region layout.extent
      (site.cacheLineBytes.getD 1) region.alignment &&
    stableView region lease t.key.index layout.extent

/-- A wipe observation names the complete physical slot, including padding and unused tail. -/
structure SlotWipe where
  /-- Mapping observed on return. -/
  region : Region
  /-- Physical slot within that mapping. -/
  slot : Nat
  /-- Bytes observed after clearing. -/
  bytes : List UInt8

/-- Compare the observation against the original grant retained by the owner. The initialized
prefix describes readable data and cannot shorten the physical slot. -/
def recycle (grant : Region) (l : LeaseFacts) (f : RevokeFence) (wipe : SlotWipe) : Bool :=
  reclaimable l && decide (f.quiescent ∧ f.generation = l.generation ∧
    grant.backing = l.backing ∧ grant.mapping = l.mapping ∧ grant.generation = l.generation ∧
    l.slot < grant.slots ∧ 0 < grant.stride ∧ grant.slots * grant.stride ≤ grant.bytes ∧
    l.initialized ≤ grant.bytes ∧ wipe.region = grant ∧ wipe.slot = l.slot ∧
    wipe.bytes.length = grant.stride ∧ ∀ b ∈ wipe.bytes, b = 0)

/-- A drain is independently scoped to a physical direction and the exact lease. -/
inductive Direction where
  /-- Library to binding. -/
  | send
  /-- Binding to Library. -/
  | receive
  deriving DecidableEq, BEq

/-- Credit remains spent for the lifetime of the bank. A returned item is still issued. -/
structure Drain where
  /-- Physical issuer, bank, route and generation. -/
  owner : Binding
  /-- Independent credit and cut per direction. -/
  side : Direction
  /-- Monotone lifetime budget. -/
  limit : Nat
  /-- Last issued ordinal. -/
  high : Nat := 0
  /-- Outstanding physical ordinals. -/
  owed : List Nat := []
  /-- Cut ordinal captured on the first close. -/
  cut : Option Nat := none
  deriving DecidableEq

/-- The mark is created by sealing and cannot be forged by a later owner. -/
structure Mark where
  private mk ::
  /-- Complete route identity. -/
  owner : Binding
  /-- Direction being drained. -/
  side : Direction
  /-- Inclusive last issuance. -/
  last : Nat
  deriving DecidableEq

/-- Check queue credit and lifetime credit before issuance. -/
def reserveCredit (d : Drain) (owner : Binding) (side : Direction) (depth : Nat) :
    Option Drain :=
  if owner = d.owner ∧ side = d.side ∧ d.cut = none ∧ d.owed.length < depth ∧
      d.high < d.limit ∧ d.high + 1 < 2^64 then
    some { d with high := d.high + 1, owed := (d.high + 1) :: d.owed }
  else none

/-- Concurrent callers join the same cut. Completion never removes the mark. -/
def sealDrain (d : Drain) : Mark × Drain :=
  let n := d.cut.getD d.high
  (⟨d.owner, d.side, n⟩, { d with cut := some n })

/-- A confirmation discharges one existing ordinal. Replays cannot mint credit. -/
def confirm (d : Drain) (owner : Binding) (side : Direction) (ordinal : Nat)
    (returned : Bool) : Drain :=
  if owner = d.owner ∧ side = d.side ∧ returned = true then
    { d with owed := d.owed.erase ordinal }
  else d

/-- The exact sealed lease must remain observable after the final confirmation. -/
def drained (d : Drain) (m : Mark) : Bool :=
  decide (d.owner = m.owner ∧ d.side = m.side ∧ d.cut = some m.last ∧
    d.high = m.last ∧ d.owed = [])

/-- Freeze new traffic and transfer every waiting ticket to physical return debt. -/
def closePort (p : Transport.Port) : Transport.Port :=
  { p.close with pending := p.pending ++ p.queued }

/-- Service shutdown coalesces with independently requested route closures. -/
def shutdown (ports : List Transport.Port) : List Transport.Port := ports.map closePort

/-- A callback or an outstanding physical return keeps the barrier observable. -/
def joined (p : Transport.Port) : Bool :=
  p.closed && p.running.isNone && p.tickets.isEmpty

/-- One receiver ledger partitions the pending queue. Quarantine is a subset, never
an extra credit. Retired listeners may still hold loans. -/
structure PoolObservation where
  /-- Available receiver permits. -/
  free : Nat
  /-- Undelivered samples. -/
  queued : Nat
  /-- Live loans, including executing callbacks. -/
  held : Nat
  /-- Ready for owner-thread return. -/
  cleanup : Nat
  /-- Awaiting investigation before physical return. -/
  quarantine : Nat
  /-- Admission stopped while cleanup continues. -/
  retired : Bool
  deriving DecidableEq

/-- Reject malformed custody snapshots without using saturating subtraction as evidence. -/
def observePool (s : ChannelState) (quarantine : List Transport.Ticket) : Option PoolObservation :=
  let p := s.port
  if p.tickets.Nodup ∧ p.tickets.length ≤ s.permits ∧ quarantine.Nodup ∧
      quarantine ⊆ p.pending ∧ quarantine.length ≤ p.pending.length then
    some ⟨s.permits - p.tickets.length, p.queued.length, p.held.length,
      p.pending.length - quarantine.length, quarantine.length, p.closed⟩
  else none

/-- A bounded listener mailbox. Failure of user code records a fault before the next turn. -/
structure Listener where
  /-- Current listener lifetime. -/
  generation : Nat
  /-- Committed invocation identities. -/
  work : List Nat := []
  /-- Cumulative skips, independent of reclamation. -/
  lag : Nat := 0
  /-- Recorded callback failures. -/
  faults : Nat := 0
  /-- Unacknowledged wake. -/
  wake : Bool := false
  /-- Registration fenced against new events. -/
  retiring : Bool := false
  /-- Reserved join waiter. -/
  waiter : Bool := false
  deriving DecidableEq

/-- Keep the newest k events and account for each evicted entry. -/
def notify (l : Listener) (k value : Nat) : Listener :=
  if l.retiring then l
  else
    let xs := l.work ++ [value]
    let lost := xs.length - k
    { l with work := xs.drop lost, lag := l.lag + lost, wake := l.wake || k != 0 }

/-- Finish at most one callback. Retiring wake debt survives both success and fault. -/
def Listener.poll (l : Listener) (failed : Bool) : Listener :=
  match l.work with
  | [] => l
  | _ :: more =>
    { l with work := more, faults := l.faults + (if failed then 1 else 0)
             wake := !more.isEmpty || l.waiter || (l.retiring && l.wake) }

/-- One turn visits one mailbox. Rotation makes the extent of a fair round explicit. -/
def pollOne (xs : List Listener) (failed : Bool) : List Listener :=
  match xs with
  | [] => []
  | l :: rest => rest ++ [l.poll failed]

/-- Canceling a join releases only the waiter. Generation and wake debt remain intact. -/
def retireListener (l : Listener) (g : Nat) (wait : Bool) : Listener :=
  if g ≠ l.generation then l
  else { l with retiring := true, waiter := wait, wake := l.wake || wait }

/-- Final wake publication and destruction must be separate observations. -/
def retireReady (l : Listener) : Bool := l.retiring && !l.wake && l.work.isEmpty

/-- A single owner records final delivery only after every callback has finished. -/
def acknowledge (l : Listener) (g : Nat) : Listener :=
  if g = l.generation ∧ l.work = [] then { l with wake := false, waiter := false }
  else l

/-- One region holds the entire header. Private endings are mandatory for native slots. -/
structure Reservation where
  /-- Route-local permit. -/
  owner : Binding
  /-- Contiguous start and byte count. -/
  first : Nat × Nat
  /-- Provider alignment. -/
  alignment : Nat
  /-- Maximum outstanding offers on the sending side. -/
  senders : Nat
  /-- Additional retained samples per listener. -/
  retained : Nat
  /-- Independent return positions. -/
  returns : Nat
  /-- Private release method installed. -/
  privateEnd : Bool
  deriving DecidableEq

/-- First route-aligned byte after the complete contiguous header, including any gap. -/
def slotOrigin (r : Transport.Route) (q : Reservation) : Nat :=
  let stop := q.first.1 + q.first.2
  stop + (r.alignment - stop % r.alignment) % r.alignment

/-- Physical start of slot i in the reserved arena. -/
def slotAddr (r : Transport.Route) (q : Reservation) (i : Nat) : Nat :=
  Transport.ZeroCopy.physicalByte (slotOrigin r q) r i 0

/-- Provider alignment must satisfy the route. Charge padding before the first slot
and the entire stride of every selectable slot, independently of concurrent credit. -/
def reserveRoute (r : Transport.Route) (q : Reservation) (b : Binding) (capacity : Nat) : Bool :=
  let rx := r.receivers.length * (r.depth + q.retained)
  decide (q.owner = b ∧ b.route = r.number ∧ 0 < q.alignment ∧
    q.first.1 % q.alignment = 0 ∧ 72 ≤ q.first.2 ∧ 0 < r.alignment ∧
    r.alignment ≤ q.alignment ∧ q.alignment % r.alignment = 0 ∧
    rx ≤ q.returns ∧ q.senders + rx ≤ r.slots ∧
    slotOrigin r q + r.slots * r.stride ≤ capacity) &&
    isPow2 q.alignment && match r.wire with
      | .serialized => true
      | .native .. => r.storage == .zeroCopy && q.privateEnd

/-- Writes to a second slot require separate backing or nonintersecting physical lines. -/
def disjointWriter (t : TargetParams) (src dst : Region) (size : Nat) : Bool :=
  let line := t.cacheLineBytes.getD 1
  placed t src size line src.alignment && placed t dst size line dst.alignment &&
    decide (src.permission = .rx ∧ dst.permission = .tx ∧ lineDisjoint src dst line ∧
      (src.base + src.bytes ≤ dst.base ∨ dst.base + dst.bytes ≤ src.base))

/-- Clear the full grant on refusal, teardown or expiry. A private retry retains
custody only on the original binding. No partial output survives. -/
def finishGrant (owner caller : Binding) (grant : List UInt8) (value : Option (List UInt8))
    (retry : Bool) : List UInt8 :=
  if owner ≠ caller then grant
  else match value with
    | none => if retry then grant else List.replicate grant.length 0
    | some bs => if bs.length ≤ grant.length then bs ++ List.replicate (grant.length - bs.length) 0
      else List.replicate grant.length 0

end UPProtocol.Platform
