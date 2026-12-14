import UPProtocol.Spec.Wires.Native

/-!
# Lease-limited interpretation, transmission and deadlines

## Main definitions
readField checks live generation and field identity. advance judges acceptance events.

## Main theorems
released_unreadable and exact_tie cover release and clock boundaries.

## up-spec References
* up-l1/wires/native/frame-return-and-examples.adoc (req~wire-native-view-lifetime~2)
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~3)
-/

namespace UPProtocol.Wires.Native

open E2E

/-- Separate clock domains prevent accidental comparison of wall and monotonic times. -/
inductive Clock where
  /-- Operation clock. -/
  | monotonic
  /-- RPC TTL clock. -/
  | wall
  deriving DecidableEq, Repr

/-- A deadline and the corresponding clock read at the observed event. -/
structure Bound (_clock : Clock) where
  /-- Last accepted instant. -/
  limit : Nat
  /-- Event time or failed read. -/
  observed : Option Nat
  deriving DecidableEq, Repr

/-- Equality succeeds. Failure to observe an applicable clock expires that bound. -/
def timely {clock : Clock} (b : Bound clock) : Bool :=
  b.observed.any (fun t => isWithinDeadline t b.limit)

/-- A bounded operation may also have an RPC TTL. Idle waits have no timer. -/
inductive Wait where
  /-- Wake-safe idle wait. -/
  | idle
  /-- Non-idle operation with optional RPC bound. -/
  | bounded (operation : Bound .monotonic) (ttl : Option (Bound .wall))
  deriving DecidableEq, Repr

/-- A wake alone is never the designated acceptance event. -/
inductive Signal where
  /-- Designated acceptance event. -/
  | accepted
  /-- Terminal send failure ending the operation while pending and timely. -/
  | sendFailure
  /-- Explicit cancellation. -/
  | cancel
  /-- Unrelated wakeup. -/
  | wake
  /-- Peer failure notification (such as awaited peer death). -/
  | peerLoss
  /-- Shutdown notification. -/
  | shutdown
  deriving DecidableEq, Repr

/-- Terminal results and nonterminal observations for one wait. fixes four committed
outcomes: `success`, `failed` (terminal send failure or `reportedLoss` peer failure), `cancelled`,
and `expired` (`req~wire-native-deadline-acceptance-events~3`). -/
inductive Progress where
  /-- Continue waiting. -/
  | pending
  /-- Accepted within bounds. -/
  | success
  /-- Terminal send failure committed while pending and timely (`t ≤ D`). -/
  | failed
  /-- Bound missed or clock unavailable. -/
  | expired
  /-- Cancelled operation. -/
  | cancelled
  /-- Isolated peer failure committed while pending and timely (`t ≤ D`). -/
  | reportedLoss
  deriving DecidableEq, Repr

/-- Both terminal send failure and peer failure commit the `failed` outcome class
(`req~wire-native-deadline-acceptance-events~3`). -/
def Progress.isFailed : Progress → Bool
  | .failed | .reportedLoss => true
  | _ => false

/-- Every applicable bound was read and still holds at the event (`t ≤ D`, equality timely). -/
def Wait.live : Wait → Bool
  | .idle => true
  | .bounded op ttl => timely op && ttl.all timely

/-- One serialized event judged against a still-pending operation. Acceptance, terminal send/peer
failure, or cancellation/shutdown commits only while pending and timely (`t ≤ D`); an operation
still pending at `t > D`, or whose deadline clock read failed, commits `expired` whatever the
event (`req~wire-native-deadline-acceptance-events~3`). An observation at
`t = D` with no terminating event commits nothing. -/
def advance (w : Wait) (s : Signal) : Progress :=
  if !w.live then .expired
  else match s with
    | .accepted => .success
    | .sendFailure => .failed
    | .cancel | .shutdown => .cancelled
    | .peerLoss => .reportedLoss
    | .wake => .pending

/-- Fold one event into the committed outcome: the first terminating event stands and no later
event, cancellation included, changes it. -/
def settle (p : Progress) (w : Wait) (s : Signal) : Progress :=
  if p = .pending then advance w s else p

/-- The owner cell is keyed by the source allocation, generation and reserved destination.
The address space here is one shared address space. -/
structure Key where
  /-- Identity of the whole source allocation. -/
  base : Nat
  /-- Storage tenure, independent of call generation. -/
  generation : Nat
  /-- Actual backing store of the view. -/
  backing : Nat
  deriving Repr, DecidableEq

/-- Identify both allocations on the copy path. -/
def key (f : Frame) (path : Path) : Key :=
  ⟨f.base,f.generation,match path with
    | .direct _ => f.base
    | .copy dest _ _ _ => dest⟩

/-- Current state of one keyed owner. Thread the returned cell through subsequent operations. -/
structure Lease where
  private mk ::
  /-- Storage identity and generation. -/
  identity : Key
  /-- Acquisition mode fixed in the agreement. -/
  path : Path
  /-- Original or private snapshot. -/
  bytes : Bytes
  /-- Live, transferred or returned. -/
  owner : Rpc.Owner
  deriving DecidableEq, Repr

/-- An idle wait has no wall reading. For a reply ignore the supplied wall limit,
using this reading and the live call deadline. -/
def wallReading : Wait → Option Nat
  | .idle => none
  | .bounded _ ttl => ttl.bind Bound.observed

/-- Bound the operation separately. For replies the wall limit comes only from the call. -/
def eventOK (m : Mode) (w : Wait) : Bool :=
  match m,w with
  | .reply _ _, .bounded op (some _) => timely op
  | .reply _ _, _ => false
  | _, _ => decide (advance w .accepted = .success)

/-- Only the actual timed transaction can certify this value and owner. -/
structure View (m : Mode) (a : Agreement) (f : Frame) where
  /-- Observed acceptance event. -/
  wait : Wait
  /-- Verified shape. -/
  shape : Shape
  /-- Result of the timed transaction, including the table or call update. -/
  report : Report
  /-- Same transaction as the one granting this view. -/
  issued : assess m a f (wallReading wait) (fun _ => eventOK m wait) = report
  /-- Wire acceptance. -/
  checked : report.outcome = .ok shape
  /-- No field reads on control or failed responses. -/
  value : shape.value = true
  /-- Access is through the path selected by the agreement. -/
  allowed : permitted a.path a f = true

/-- Return the transaction even on failure. Only a Value gets a live lease. -/
structure Acquisition (m : Mode) (a : Agreement) (f : Frame) where
  /-- Updated call or table and any charge. -/
  report : Report
  /-- Optional view with its initial live owner. -/
  loan : Option (View m a f × Lease)

/-- Issue the view from exactly one call to the timed receiver, with no per-frame path choice. -/
def borrow (m : Mode) (a : Agreement) (f : Frame) (w : Wait) : Acquisition m a f :=
  let r := assess m a f (wallReading w) (fun _ => eventOK m w)
  let loan := match h : r.outcome with
    | .error _ => none
    | .ok shape =>
      if ok : shape.value = true ∧ permitted a.path a f = true then
        let bytes := match a.path with
          | .direct _ => f.packet.bytes
          | .copy _ _ _ _ => f.packet.bytes.map id
        some (View.mk w shape r rfl h ok.1 ok.2,
          Lease.mk (key f a.path) a.path bytes .held)
      else none
  ⟨r,loan⟩

variable {m : Mode} {a : Agreement} {f : Frame}

/-- Release revokes all reads of the current cell even when return is deferred. -/
def release (l : Lease) (immediate : Bool) : Lease :=
  {l with owner := Rpc.returnOwner l.owner immediate}

/-- The declared scalar kind accompanies the exact signed, unsigned or IEEE word. -/
structure Word where
  /-- Declared interpretation. -/
  kind : Atom
  /-- Exact scalar bit pattern. -/
  bits : Nat
  deriving DecidableEq, Repr

/-- Read one element by complete path. No lookup exists for padding or a released generation. -/
def readField (_v : View m a f) (l : Lease) (name : List String) (i : Nat) :
    Option Word := do
  guard (l.owner = .held ∧ l.identity = key f a.path ∧ l.path = a.path ∧
    l.bytes = f.packet.bytes)
  let fields ← flatten [] 0 a.expected.size a.expected.layout
  let leaf ← fields.find? (fun x => decide (x.path = name))
  let n := width leaf.kind
  guard ((i + 1) * n ≤ leaf.range.size)
  let pos := offset a (header m) + leaf.range.offset + i * n
  guard (pos + n ≤ l.bytes.length)
  let bs := (l.bytes.drop pos).take n
  return ⟨leaf.kind,if a.expected.littleEndian then readLE bs else readBE bs⟩

/-- The transmit path is fixed before a grant and determines the permitted copy count. -/
inductive Transport where
  /-- Binding loan. -/
  | zeroCopy
  /-- Single owned boundary transfer. -/
  | owned
  /-- One race-free aligned egress copy. -/
  | forwarding (address alignment : Nat) (raceFree : Bool)
  deriving DecidableEq, Repr

/-- Disjoint attribution of every byte of one native frame write. -/
structure Partition where
  /-- Header (wire) byte positions. -/
  wire : List Nat
  /-- Readable field byte positions of the agreed layout. -/
  fields : List Nat
  /-- Internal and external padding positions. -/
  padding : List Nat
  deriving DecidableEq, Repr

/-- Explicit storage phases. No pending or terminal phase contains a writable slot. -/
inductive Tx where
  /-- Writable uninitialized slot. -/
  | granted (path : Transport) (size : Nat)
  /-- Complete write ready for transfer, with the observed layout write partition. -/
  | initialized (path : Transport) (bytes : Bytes) (layout : Partition)
  /-- Access consumed with boundary copy count. -/
  | sent (copies : Nat)
  /-- Unused grant relinquished. -/
  | returned
  /-- No grant held. -/
  | pending
  deriving DecidableEq, Repr

/-- The layout-determined write partition of an `extent a h` frame: the header span `[0,h)`,
the readable field bytes of the agreed layout placed at the value offset, and every other byte
as padding. The three sets must be disjoint and cover the frame exactly; no caller chooses the
attribution. -/
def layoutPartition (a : Agreement) (h : Nat) : Option Partition := do
  let fs ← flatten [] 0 a.expected.size a.expected.layout
  let n := extent a h
  let wire := List.range h
  let fields := (readable fs).map (offset a h + ·)
  let padding := (List.range n).filter fun i => !(wire.contains i || fields.contains i)
  guard ((wire ++ fields ++ padding).mergeSort = List.range n)
  return ⟨wire, fields, padding⟩

/-- One in-place write of a granted `extent a h` slot initializes exactly the layout partition,
which the initialized state retains as its write witness. -/
def writeOnce (tx : Tx) (a : Agreement) (h : Nat) (bs : Bytes) : Option Tx := do
  let .granted path n := tx | none
  let part ← layoutPartition a h
  guard (bs.length = n ∧ n = extent a h)
  return .initialized path bs part

/-- Consume only initialized storage. Forwarding goes directly to aligned egress. -/
def transmit : Tx → Option Tx
  | .initialized .zeroCopy _ _ => some (.sent 0)
  | .initialized .owned _ _ => some (.sent 1)
  | .initialized (.forwarding addr align raceFree) _ _ =>
    if raceFree ∧ align > 0 ∧ addr % align = 0 then some (.sent 1) else none
  | _ => none

/-- End access on a failed or cancelled send, independently of pending cleanup. -/
def abandon : Tx → Option Tx
  | .granted _ _ | .initialized _ _ _ => some .returned
  | _ => none

/-- Linear store of leases keyed by storage identity, so releasing a key invalidates every
subsequent read using even a stale copy of the handle. -/
abbrev LeaseStore := Key → Option Lease

/-- Install a newly borrowed lease in the store at its identity key. A key that has
ever held a lease keeps it as a revocation tombstone: reinstalling a stale handle at an occupied
key is refused, so a release persists against every later install. -/
def installLease (store : LeaseStore) (l : Lease) : LeaseStore :=
  match store l.identity with
  | none => fun k => if k = l.identity then some l else store k
  | some _ => store

/-- Release a lease in the store by key; any subsequent lookup sees the released owner
-/
def releaseInStore (store : LeaseStore) (k : Key) (immediate : Bool) : LeaseStore :=
  fun q => if q = k then (store q).map (release · immediate) else store q

/-- Read a field through the linear store, ensuring a released key cannot be read via a
stale immutable copy. -/
def readInStore (store : LeaseStore) (v : View m a f) (k : Key) (name : List String)
    (i : Nat) : Option Word := do
  let l ← store k
  readField v l name i

/-- Single-use transmit transitions starting from a granted slot. -/
inductive TxStep : Tx → Tx → Prop where
  /-- Grant a fresh uninitialized slot from pending. -/
  | grant (path : Transport) (n : Nat) : TxStep .pending (.granted path n)
  /-- Complete in-place initialization of exactly the layout partition. -/
  | init {tx tx' : Tx} {a : Agreement} {h : Nat} {bs : Bytes}
      (ok : writeOnce tx a h bs = some tx') : TxStep tx tx'
  /-- Consume initialized storage for transmission. -/
  | send {tx tx' : Tx} (ok : transmit tx = some tx') : TxStep tx tx'
  /-- Abandon a granted or initialized slot. -/
  | cancel {tx tx' : Tx} (ok : abandon tx = some tx') : TxStep tx tx'

/-- Reachable transmit states from `.pending` via `TxStep`. -/
inductive TxReachable : Tx → Prop where
  /-- Initial pending state. -/
  | start : TxReachable .pending
  /-- One single-use step from a reachable state. -/
  | step {a b : Tx} : TxReachable a → TxStep a b → TxReachable b

end UPProtocol.Wires.Native
