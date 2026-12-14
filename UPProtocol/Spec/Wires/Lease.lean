import UPProtocol.Spec.Wires.Native

/-!
# Lease-limited interpretation, transmission and deadlines

## Main definitions
`readField` checks live generation, backing layout identity, and field identity without comparing
padding bytes. `advance` and `settleNested` judge acceptance events and distinct nested waits.
`borrow` threads response age inputs (`created`, `ttl`) into reply assessment and judges the
arrival frame itself: a direct view reads the arrival, and on a copy route a `CopyWitness`
(issued only after the neutral pre-copy admission passed on the original storage) is the only
source of the private image, bound to that source's generation and admitted extent.
`forwardingOK`, `prepareRoute`, `ProducerWitness`, `PreparedTxStep`, and `PreparedTxReachable`
bind transmit slots to setup-checked prepared routes and producer witnesses.

## Main theorems
`released_unreadable`, `exact_tie`, `aged_reply_no_view_call_pending`,
`read_field_padding_invariant`, `rejected_setup_no_write`, and
`prepared_reachable_sent_from_producer` cover release, clock boundaries, response age,
padding independence, and route-prepared transmission.

## up-spec References
* up-l1/wires/native/frame-return-and-examples.adoc
  (req~wire-native-view-lifetime~2, req~wire-native-extent-initialized~1)
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~4, req~wire-native-rpc-ttl-wall-clock~2)
* up-l1/wires/native/payload-types.adoc
  (req~wire-native-padding-meaningless~1, req~wire-native-padding-view-independent~1,
  req~wire-native-padding-comparison-independent~1,
  req~wire-native-padding-equality-independent~1)
* up-l1/wires/native/layout-and-abi.adoc
  (req~wire-native-prepare-agreed-only~1, req~wire-native-prepare-agreed-layout-identity~1,
  req~wire-native-checks-own~1, req~wire-native-agreement-fixed~1)
* up-l1/wires/native/in-place-and-bounds.adoc
  (req~wire-native-copy-route-identity-validation-before-exposure~3,
  req~wire-native-carrier-crossing-alignment-preserved~1)
* up-l1/wires/native/frame-return-and-examples.adoc (req~wire-native-receive-view~1)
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

/-- Terminal results and nonterminal observations for one wait. Fixes four committed
outcomes: `success`, `failed` (terminal send failure or `reportedLoss` peer failure), `cancelled`,
and `expired` (`req~wire-native-deadline-acceptance-events~4`). -/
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
(`req~wire-native-deadline-acceptance-events~4`). -/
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
event (`req~wire-native-deadline-acceptance-events~4`). An observation at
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

/-- Propagate the outcome of a distinct nested capacity/overflow wait (with its own monotonic
deadline and commitment point) into an enclosing operation
(`req~wire-native-deadline-acceptance-events~4`):
* If the enclosing operation already committed, the nested wait cannot alter or reopen it.
* If the nested wait is pending or succeeded (capacity granted), the enclosing operation remains
  pending for its own acceptance event.
* If the nested wait ended in `expired`, `failed`, or `reportedLoss`, the enclosing operation
  receives a `sendFailure` judged against `enclosingWait`.
* If the nested wait ended in `cancelled`, the enclosing operation receives `cancel` judged
  against `enclosingWait`. -/
def settleNested (enclosing : Progress) (enclosingWait : Wait) (nested : Progress) : Progress :=
  match nested with
  | .pending | .success => enclosing
  | .expired | .failed | .reportedLoss => settle enclosing enclosingWait .sendFailure
  | .cancelled => settle enclosing enclosingWait .cancel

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

/-- Current state of one keyed owner bound to its validated backing layout and route header size.
Thread the returned cell through subsequent operations. -/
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
  /-- Validated backing layout and ABI bound to this live generation. -/
  layout : Identity
  /-- Fixed wire header size of the validated route that issued this live generation. -/
  headerLen : Nat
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

/-- Ordered native processing threading optional response creation timestamp and matched
request TTL into reply arrivals (`req~wire-native-rpc-ttl-wall-clock~2`,
`req~wire-native-deadline-acceptance-events~4`). When `created = none` and `ttl = none`,
this agrees with `assess`. -/
def assessWithAge (m : Mode) (a : Agreement) (f : Frame) (now : Option Nat)
    (operation : Unit → Bool) (created ttl : Option Nat := none) : Report :=
  match m with
  | .reply c tie => timedReply c tie a f now operation created ttl
  | m => assess m a f now operation

/-- Only the actual timed transaction (including applicable response-age inputs) can certify
this value and owner. -/
structure View (m : Mode) (a : Agreement) (f : Frame) where
  /-- Observed acceptance event. -/
  wait : Wait
  /-- Validated response creation time (message ID timestamp), when checked on a reply. -/
  created : Option Nat := none
  /-- Matched request TTL for response-age validation, when checked on a reply. -/
  ttl : Option Nat := none
  /-- Verified shape. -/
  shape : Shape
  /-- Result of the timed transaction, including the table or call update. -/
  report : Report
  /-- Same transaction as the one granting this view. -/
  issued : assessWithAge m a f (wallReading wait) (fun _ => eventOK m wait) created ttl = report
  /-- Wire acceptance. -/
  checked : report.outcome = .ok shape
  /-- No field reads on control or failed responses. -/
  value : shape.value = true
  /-- Access is through the path selected by the agreement. -/
  allowed : permitted a.path a f = true

/-- Copy-route acquisition witness for the arrival `f`. It exists only after the neutral
pre-copy admission (`precopy`: setup, storage, generation-bound path, initialized extent, one
admitted-extent comparison, and the definite-Value identity rule) passed on the ORIGINAL
storage, and only on a copy route. The private image is made once, inside this witness, from
that source and its admitted extent; no caller supplies replacement bytes and a direct route
never has one (`req~wire-native-copy-route-identity-validation-before-exposure~3`). -/
structure CopyWitness (m : Mode) (a : Agreement) (f : Frame) where
  private mk ::
  /-- The admitted extent carried past the pre-copy admission. -/
  extent : AdmittedExtent
  /-- The pre-copy admission passed on the original storage with this classification. -/
  admitted : precopy m a f = .ok extent
  /-- Setup-reserved private destination. -/
  destination : Nat
  /-- Reserved capacity of the destination. -/
  capacity : Nat
  /-- The agreement fixes a copy route to that destination. -/
  route : ∃ priv raceFree, a.path = .copy destination capacity priv raceFree
  /-- Private image, made once from the source. -/
  image : Bytes
  /-- Provenance: the image is the admitted extent of the source at acquisition. -/
  origin : image = f.packet.bytes

/-- Make the single private image of an admitted copy-route arrival, or nothing: no image on a
direct route or after a pre-copy refusal. -/
def acquirePrivate (m : Mode) (a : Agreement) (f : Frame) : Option (CopyWitness m a f) :=
  match hx : precopy m a f with
  | .error _ => none
  | .ok x =>
    match hp : a.path with
    | .direct _ => none
    | .copy dest cap priv raceFree =>
      some ⟨x, hx, dest, cap, ⟨priv, raceFree, hp⟩, f.packet.bytes, rfl⟩

/-- Return the transaction even on failure. Only a Value gets a live lease. The view is indexed
by the judged arrival frame itself. `staging` logs private header reads that select the
equal-extent (`E = H`) branch, kept apart from `copies`, the post-admission payload copy
passes; both are empty on a direct route and on every pre-copy refusal. -/
structure Acquisition (m : Mode) (a : Agreement) (f : Frame) where
  /-- Updated call or table and any charge. -/
  report : Report
  /-- Optional view with its initial live owner. -/
  loan : Option (View m a f × Lease)
  /-- The copy-route witness, when the arrival passed every gate and the pre-copy admission. -/
  image : Option (CopyWitness m a f) := none
  /-- Private header staging reads (bytes per read) on the equal-extent response branch. -/
  staging : List Nat := []
  /-- Post-admission payload copy passes (bytes per pass). -/
  copies : List Nat := []

/-- Split the single private pass of a staged copy-route arrival: an equal-extent response
stages only its private header (it carries no Value payload beyond `H`), every other admitted
extent is one post-admission copy of the admitted bytes. -/
def copyTrace {m : Mode} {a : Agreement} {f : Frame} (r : Report)
    (img : Option (CopyWitness m a f)) : List Nat × List Nat :=
  match r.staged, img with
  | some .tie, some w => ([w.image.length], [])
  | some _, some w => ([], [w.image.length])
  | _, _ => ([], [])

/-- Issue the view from exactly one call to the timed receiver on the arrival frame, with no
per-frame path choice, threading optional response creation time (`created`) and matched
request TTL (`ttl`) so an aged reply receives no loan while leaving the call pending. A direct
lease reads the arrival; a copy lease reads only the witness image, made only when the report
shows the arrival passed every common gate and the pre-copy admission. -/
def borrow (m : Mode) (a : Agreement) (f : Frame) (w : Wait)
    (created ttl : Option Nat := none) : Acquisition m a f :=
  let r := assessWithAge m a f (wallReading w) (fun _ => eventOK m w) created ttl
  let img := if r.staged.isSome then acquirePrivate m a f else none
  let bytes := (img.map CopyWitness.image).getD f.packet.bytes
  let loan := match h : r.outcome with
    | .error _ => none
    | .ok shape =>
      if ok : shape.value = true ∧ permitted a.path a f = true then
        some (View.mk w created ttl shape r rfl h ok.1 ok.2,
          Lease.mk (key f a.path) a.path bytes .held a.expected (header m))
      else none
  { report := r, loan, image := img, staging := (copyTrace r img).1,
    copies := (copyTrace r img).2 }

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

/-- Two frame byte images agree on every readable field span of `a`'s layout at
`offset a (header m)`, regardless of internal, external, or alignment-gap padding bytes
(`req~wire-native-padding-meaningless~1`, `req~wire-native-padding-equality-independent~1`). -/
def SameFields (m : Mode) (a : Agreement) (bs₁ bs₂ : Bytes) : Prop :=
  bs₁.length = bs₂.length ∧
  ∀ fields leaf,
    flatten [] 0 a.expected.size a.expected.layout = some fields →
    leaf ∈ fields →
    let pos := offset a (header m) + leaf.range.offset
    (bs₁.drop pos).take leaf.range.size = (bs₂.drop pos).take leaf.range.size

/-- Read one element by complete path. No lookup exists for padding or a released generation.
Identity is checked by live lease ownership, storage key (`base`, `generation`, `backing`),
acquisition path, and validated layout/header identity—never by comparing raw or padding bytes
(`req~wire-native-padding-meaningless~1`, `req~wire-native-padding-view-independent~1`,
`req~wire-native-padding-comparison-independent~1`,
`req~wire-native-padding-equality-independent~1`). -/
def readField (_v : View m a f) (l : Lease) (name : List String) (i : Nat) :
    Option Word := do
  guard (l.owner = .held ∧ l.identity = key f a.path ∧ l.path = a.path ∧
    l.layout = a.expected ∧ l.headerLen = header m)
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

/-- Forwarding eligibility of a transmit path under an agreement and route header length.
Forwarding needs a positive transport alignment, a race-free transfer and an address divisible
by the transport alignment; on a protected route (`h ≠ 0`) the landing address must also be
divisible by the agreed native alignment `A`
(`req~wire-native-carrier-crossing-alignment-preserved~1`). Other transports are unaffected. -/
def forwardingOK (a : Agreement) (h : Nat) : Transport → Bool
  | .forwarding addr align raceFree =>
    raceFree && decide (align > 0 ∧ addr % align = 0) &&
      (h == 0 || decide (addr % a.expected.alignment = 0))
  | _ => true

/-- One in-place write of a granted `extent a h` slot requires a valid setup (`setup a h = none`)
and an eligible forwarding path (`forwardingOK`), and initializes exactly the layout partition,
which the initialized state retains as its write witness (`req~wire-native-prepare-agreed-only~1`,
`req~wire-native-prepare-agreed-layout-identity~1`, `req~wire-native-checks-own~1`,
`req~wire-native-extent-initialized~1`). -/
def writeOnce (tx : Tx) (a : Agreement) (h : Nat) (bs : Bytes) : Option Tx := do
  let .granted path n := tx | none
  guard (setup a h = none)
  guard (forwardingOK a h path = true)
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

/-- Release a lease in the store by key; any subsequent lookup sees the released owner. -/
def releaseInStore (store : LeaseStore) (k : Key) (immediate : Bool) : LeaseStore :=
  fun q => if q = k then (store q).map (release · immediate) else store q

/-- Read a field through the linear store, ensuring a released key cannot be read via a
stale immutable copy. -/
def readInStore (store : LeaseStore) (v : View m a f) (k : Key) (name : List String)
    (i : Nat) : Option Word := do
  let l ← store k
  readField v l name i

/-- A well-formed binding of a key `k` in `store` to frame `f` under `(m, a)`: any installed
lease at `k` carries the validated layout/header identity and agrees on all readable field
bytes of `f` (up to padding). -/
def StoreBound (m : Mode) (a : Agreement) (store : LeaseStore) (f : Frame) (k : Key) : Prop :=
  ∀ l, store k = some l →
    l.identity = key f a.path ∧ l.path = a.path ∧
    l.layout = a.expected ∧ l.headerLen = header m ∧
    SameFields m a l.bytes f.packet.bytes

/-- Single-use initialized-storage bookkeeping transitions starting from a granted slot.
Every initialization requires a setup-checked agreement (`setup a h = none`). For the full
integrated route-prepared lifecycle with producer provenance, see `PreparedTxStep` and
`PreparedTxReachable`. -/
inductive TxStep : Tx → Tx → Prop where
  /-- Grant a fresh uninitialized slot from pending. -/
  | grant (path : Transport) (n : Nat) : TxStep .pending (.granted path n)
  /-- Complete in-place initialization of exactly the layout partition for a valid setup. -/
  | init {tx tx' : Tx} {a : Agreement} {h : Nat} {bs : Bytes}
      (ok : writeOnce tx a h bs = some tx') : TxStep tx tx'
  /-- Consume initialized storage for transmission. -/
  | send {tx tx' : Tx} (ok : transmit tx = some tx') : TxStep tx tx'
  /-- Abandon a granted or initialized slot. -/
  | cancel {tx tx' : Tx} (ok : abandon tx = some tx') : TxStep tx tx'

/-- Reachable initialized-storage transmit states from `.pending` via `TxStep`. -/
inductive TxReachable : Tx → Prop where
  /-- Initial pending state. -/
  | start : TxReachable .pending
  /-- One single-use step from a reachable state. -/
  | step {a b : Tx} : TxReachable a → TxStep a b → TxReachable b

/-- A prepared native transmit route fixing the route's agreement, header length, and
transport path at setup (`req~wire-native-prepare-agreed-only~1`,
`req~wire-native-prepare-agreed-layout-identity~1`, `req~wire-native-checks-own~1`,
`req~wire-native-agreement-fixed~1`). Can only exist when `setup` and `layoutPartition` pass. -/
structure PreparedRoute where
  /-- Fixed native agreement for this route. -/
  agreement : Agreement
  /-- Fixed wire header size (`0` plain, `32` topic/notification, `48` RPC). -/
  headerLen : Nat
  /-- Fixed transmit transport path. -/
  transport : Transport
  /-- Setup validation witness (`setup agreement headerLen = none`). -/
  setupOK : setup agreement headerLen = none
  /-- Layout-determined write partition fixed by the agreement. -/
  partition : Partition
  /-- Partition validation witness. -/
  partOK : layoutPartition agreement headerLen = some partition
  /-- Forwarding eligibility witness, including agreed `A`-alignment on a protected route. -/
  forwardOK : forwardingOK agreement headerLen transport = true

/-- Prepare a native transmit route at setup; refuses any agreement failing `setup`, whose
layout partition is ill-formed, or whose forwarding path is ineligible (`.path`). -/
def prepareRoute (a : Agreement) (h : Nat) (transport : Transport) :
    Except SetupIssue PreparedRoute :=
  match hSetup : setup a h with
  | some issue => .error issue
  | none =>
    match hPart : layoutPartition a h with
    | none => .error ⟨a.route, a.expected.typeID, .layout⟩
    | some part =>
      if hFwd : forwardingOK a h transport = true then
        .ok ⟨a, h, transport, hSetup, part, hPart, hFwd⟩
      else .error ⟨a.route, a.expected.typeID, .path⟩

/-- Wire-level provenance witness certifying how frame bytes `bs` were produced for a prepared
route `pr`. -/
inductive ProducerWitness (pr : PreparedRoute) : Bytes → Prop where
  /-- Plain unprotected native value write of exact agreed size. -/
  | plain (bs : Bytes) (hPlain : pr.headerLen = 0)
      (hLen : bs.length = pr.agreement.expected.size) :
      ProducerWitness pr bs
  /-- Protected origin frame emitted by `emitValue`. -/
  | origin (s : Sender) (rpc : Bool) (body bs : Bytes)
      (hHeader : pr.headerLen = if rpc then 48 else 32)
      (hEmit : (emitValue pr.agreement s rpc body).2 = .ok bs) :
      ProducerWitness pr bs
  /-- Protected reply frame emitted by `emitReply` carrying a native value body. -/
  | reply (r : Reply) (body bs : Bytes)
      (hHeader : pr.headerLen = 48)
      (hEmit : emitReply pr.agreement r (some body) = .ok bs) :
      ProducerWitness pr bs

/-- Integrated single-use transmit transitions indexed by a setup-prepared route `pr`:
grants are fixed to `pr.transport` and `extent pr.agreement pr.headerLen`, and every
initialization carries a `ProducerWitness pr bs`. -/
inductive PreparedTxStep (pr : PreparedRoute) : Tx → Tx → Prop where
  /-- Grant a fresh uninitialized slot sized and transported per the prepared route. -/
  | grant : PreparedTxStep pr .pending
      (.granted pr.transport (extent pr.agreement pr.headerLen))
  /-- Complete in-place initialization using the prepared route and a producer witness. -/
  | init {tx tx' : Tx} {bs : Bytes}
      (witness : ProducerWitness pr bs)
      (ok : writeOnce tx pr.agreement pr.headerLen bs = some tx') :
      PreparedTxStep pr tx tx'
  /-- Consume initialized storage for transmission. -/
  | send {tx tx' : Tx} (ok : transmit tx = some tx') : PreparedTxStep pr tx tx'
  /-- Abandon a granted or initialized slot. -/
  | cancel {tx tx' : Tx} (ok : abandon tx = some tx') : PreparedTxStep pr tx tx'

/-- Reachable integrated transmit states for a prepared route `pr`. -/
inductive PreparedTxReachable (pr : PreparedRoute) : Tx → Prop where
  /-- Initial pending state. -/
  | start : PreparedTxReachable pr .pending
  /-- One prepared-route single-use step. -/
  | step {a b : Tx} :
      PreparedTxReachable pr a → PreparedTxStep pr a b → PreparedTxReachable pr b

end UPProtocol.Wires.Native
