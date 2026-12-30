import UPProtocol.Spec.Wires.Native

/-!
# Lease-limited interpretation, transmission and deadlines

## Main definitions
`readField` checks live generation, backing layout identity, and field identity without comparing
padding bytes. `advance` and `settleNested` judge acceptance events and distinct nested waits.
`borrow` threads response age inputs (`created`, `ttl`) into reply assessment and judges the
arrival frame itself. A direct view reads the arrival. On a copy route the screened transaction
supplies one image to verification, the lease and its `CopyWitness`. The witness binds the image
to the original source, generation, encoding and admitted extent. Outside `borrow`, a held copy
lease is issued only by `issueJudged`, after the neutral Value judgement `privateValue` of the
private image; no public operation turns unjudged bytes into a held lease.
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
  /-- Shutdown notification. An idle wait observes it; for a non-idle wait it is a
  notification, not a terminating event. -/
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
failure, or explicit cancellation commits only while pending and timely (`t ≤ D`); an operation
still pending at `t > D`, or whose deadline clock read failed, commits `expired` whatever the
event (`req~wire-native-deadline-acceptance-events~4`). An observation at
`t = D` with no terminating event commits nothing. A shutdown notice is a notification, not a
terminating event: a timely bounded wait stays pending, while an idle wait observes it
(`req~wire-native-idle-waits-wake-safe~1`). -/
def advance (w : Wait) (s : Signal) : Progress :=
  if !w.live then .expired
  else match s with
    | .accepted => .success
    | .sendFailure => .failed
    | .cancel => .cancelled
    | .shutdown =>
      match w with
      | .idle => .cancelled
      | .bounded _ _ => .pending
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
* If the nested wait is pending or succeeded (capacity granted), the enclosing operation checks
  its own bounds on wake and remains pending only while live.
* If the nested wait ended in `expired`, `failed`, or `reportedLoss`, the enclosing operation
  receives a `sendFailure` judged against `enclosingWait`.
* If the nested wait ended in `cancelled`, the enclosing operation receives `cancel` judged
  against `enclosingWait`. -/
def settleNested (enclosing : Progress) (enclosingWait : Wait) (nested : Progress) : Progress :=
  match nested with
  | .pending | .success => settle enclosing enclosingWait .wake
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

/-- The image of a copy route is indexed by the actual arrival and the original screened
transaction. Its bytes and extent are the ones recorded at admission, even on a later refusal.
The report alone cannot authorize a caller-supplied substitution. -/
structure CopyWitness (m : Mode) (a : Agreement) (f : Frame) where
  private mk ::
  /-- The classification carried across the private pass. -/
  extent : AdmittedExtent
  /-- Private image consumed by the selector and the wire. -/
  image : Bytes
  /-- Admission includes presence and encoding on both protected and plain routes. -/
  issued : ∃ now op created ttl,
    (assessWithAge m a f now op created ttl).admission = some (extent, image)
  /-- Setup-reserved private destination. -/
  destination : Nat
  /-- Reserved capacity of the destination. -/
  capacity : Nat
  /-- The agreement fixes a copy route to that destination. -/
  route : ∃ priv raceFree, a.path = .copy destination capacity priv raceFree

/-- Extract the original image from a screened transaction, without another source read,
identifier comparison or pre-copy admission. -/
def acquirePrivate (m : Mode) (a : Agreement) (f : Frame) (r : Report)
    {now created ttl : Option Nat} {op : Unit → Bool}
    (issued : assessWithAge m a f now op created ttl = r) :
    Option (CopyWitness m a f) :=
  match hp : a.path, hx : r.admission with
  | .copy dest cap priv safe, some (x, image) =>
    some ⟨x, image, ⟨now, op, created, ttl, (congrArg Report.admission issued).trans hx⟩,
      dest, cap, ⟨priv, safe, hp⟩⟩
  | _, _ => none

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
  let img := acquirePrivate m a f r (now := wallReading w) (op := fun _ => eventOK m w)
    (created := created) (ttl := ttl) rfl
  let loan := match h : r.outcome, r.admission with
    | .ok shape, some (_, bytes) =>
      if ok : shape.value = true then
        some (View.mk w created ttl shape r rfl h ok,
          Lease.mk (key f a.path) a.path bytes .held a.expected (header m))
      else none
    | _, _ => none
  { report := r, loan, image := img, staging := (copyTrace r img).1,
    copies := (copyTrace r img).2 }

variable {m : Mode} {a : Agreement} {f : Frame}

/-- Release revokes all reads of the current cell even when return is deferred. -/
def release (l : Lease) (immediate : Bool) : Lease :=
  {l with owner := Rpc.returnOwner l.owner immediate}

/-- The neutral Value judgement of a private copy-route image, the gate of every lease issued
outside `borrow`. It reads only its arguments, never a source, and accepts only when all of these
hold:
* the route is a copy route `.copy dest cap _ _` whose agreement passes the full neutral setup
  (`setup a (header m) = none`): a supported header, `expected = built` with a nonzero alignment
  `A`, the identifier and extent ceiling, and path eligibility, so the destination is reserved,
  race-free, non-null and `A`-aligned, the copy service matches, and `cap` holds the full extent
  `E`; then flattening and, on a protected route, the released spans;
* on the unprotected route (`header m = 0`) the control data carries a present payload with the
  agreed identifier, as `precopy` requires;
* the storage identity `k` is backed by that destination (`k.backing = dest`);
* the image fits the destination (`image.length ≤ cap`), so no held image extends past the
  writable interval `(dest, cap)` that custody records for the lease;
* the image length is an admitted extent whose carried classification selects the Value branch on
  this image, the writer evidence matches the agreement and the inner offset is `A`-aligned;
* the neutral wire stage accepts the packet `{control with bytes := image}` as a Value shape.

Anything else (a direct route, a failed setup, an absent or mismatched plain payload, a foreign or
undersized destination, a non-admitted extent, a header-only image, a refused writer or alignment,
or a wire refusal or non-Value shape) yields `none`. -/
def privateValue (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) : Option Shape :=
  match a.path with
  | .direct _ => none
  | .copy dest cap _ _ =>
    if (setup a (header m)).isNone ∧
        (header m ≠ 0 ∨ (control.present = true ∧ control.encoding = a.encoding)) ∧
        k.backing = dest ∧ image.length ≤ cap ∧
        (admittedExtent m a image.length).any (fun x => decide (x.branch image = .value)) ∧
        writer.any (matchesWriter a) ∧ (dest + offset a (header m)) % a.expected.alignment = 0
    then
      match (wireCheck m a {control with bytes := image}).outcome with
      | .ok s => if s.value then some s else none
      | .error _ => none
    else none

/-- Issue the held copy lease of a private image only through its neutral Value judgement
(`privateValue`). As in `borrow`, the private `Lease` constructor is reached only inside the
issuing function, after its own judgement accepted the image as a Value under the identity `k`,
so unjudged caller bytes never become a held lease, and a destination that fails neutral setup or
cannot hold the image never receives one.

Scope compared with `borrow`. Shared with `borrow`'s `precopy` and wire stage, on the arguments
alone: neutral setup (including path eligibility), plain presence and identifier, the destination's
capacity for the image, the admitted extent and its Value branch, writer identity, inner
`A`-alignment and the neutral wire stage. Not repeated here, and carried instead by the acquiring
transition whose accepted Value verdict a profile caller (`acquiredLease`) checks first:
* the timed common gates (tie, membership, clocks and response age, protection screen);
* the checks that need the arrival frame itself (`storageOK`: a present source at a non-null base
  inside its capacity and initialized bytes; and from `permitted` / profile `legalAccessOK`: a
  destination distinct from, and disjoint with, the source allocation, within the address limit);
* the profile checks (`setupNativeProfile` record, port and path checks, check 1
  `privateAccessOK` on copy stability, the peer ABI comparison and the inner-address limit);
* destination-ledger exclusion, which the custody step `CustodyStep.install` enforces.

Issuance reads no source and makes no copy pass: the single copy pass belongs to the acquiring
transition and is recorded in that transition's own trace. The wire check inside the judgement is a
pure re-evaluation against the table or client carried in the mode, as before the acquiring
transition; it updates no state. An implementation gates on that transition's carried verdict
instead, because re-running a replay check against committed state would refuse the same frame as
a duplicate. A direct route, a non-admitted extent and every refusal issue nothing. -/
def issueJudged (m : Mode) (a : Agreement) (k : Key) (control : Rpc.Packet)
    (writer : Option Writer) (image : Bytes) : Option Lease :=
  (privateValue m a k control writer image).map fun _ =>
    ⟨k, a.path, image, .held, a.expected, header m⟩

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
  /-- Selected branch, retained even when the two possible extents coincide. -/
  branch : Branch
  /-- Header (wire) byte positions. -/
  wire : List Nat
  /-- Readable field byte positions of the agreed layout. -/
  fields : List Nat
  /-- Internal and external padding positions. -/
  padding : List Nat
  deriving DecidableEq, Repr

/-- Explicit storage phases. No pending or terminal phase contains a writable slot. -/
inductive Tx where
  /-- Writable uninitialized slot with maximum capacity E. -/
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

/-- A non-Value response uses H even if the Value would have the very same length. Only
response rows can select this branch. Origin and plain writes always initialize a Value. -/
def writeBranch (h : Nat) (bs : Bytes) : Branch :=
  if h = 48 ∧ field bs 28 1 = 3 ∧ field bs 29 1 ≠ 0 then .headerOnly else .value

/-- The size initialized and handed off in a grant of capacity E. -/
def writeExtent (a : Agreement) (h : Nat) : Branch → Nat
  | .value => extent a h
  | .headerOnly => h

/-- The exact layout partition of a Value, or the header alone for a bodyless RPC reply. -/
def layoutPartition (a : Agreement) (h : Nat) (br : Branch := .value) : Option Partition :=
  match br with
  | .headerOnly =>
    if h = 48 then some ⟨.headerOnly, List.range h, [], []⟩ else none
  | .value => do
    let fs ← flatten [] 0 a.expected.size a.expected.layout
    let n := extent a h
    let wire := List.range h
    let fields := (readable fs).map (offset a h + ·)
    let padding := (List.range n).filter fun i => !(wire.contains i || fields.contains i)
    guard ((wire ++ fields ++ padding).mergeSort = List.range n)
    return ⟨.value, wire, fields, padding⟩

/-- Forwarding eligibility of a transmit path under an agreement and route header length.
Forwarding needs a positive transport alignment, a race-free transfer and a non-null address
(`addr > 0`: a divisibility test alone admits the null address `0`) divisible by the transport
alignment; on a protected route (`h ≠ 0`) the landing address must also be divisible by the agreed
native alignment `A` (`req~wire-native-carrier-crossing-alignment-preserved~1`, which scopes `A`
to protected crossings only). Other transports are unaffected. -/
def forwardingOK (a : Agreement) (h : Nat) : Transport → Bool
  | .forwarding addr align raceFree =>
    raceFree && decide (addr > 0 ∧ align > 0 ∧ addr % align = 0) &&
      (h == 0 || decide (addr % a.expected.alignment = 0))
  | _ => true

/-- One in-place write of a granted `extent a h` slot requires a valid setup (`setup a h = none`)
and an eligible forwarding path (`forwardingOK`), and initializes exactly the selected extent.
The initialized state retains its write partition (`req~wire-native-prepare-agreed-only~1`,
`req~wire-native-prepare-agreed-layout-identity~1`, `req~wire-native-checks-own~1`,
`req~wire-native-extent-initialized~1`). -/
def writeOnce (tx : Tx) (a : Agreement) (h : Nat) (bs : Bytes) : Option Tx := do
  let .granted path n := tx | none
  guard (setup a h = none)
  guard (forwardingOK a h path = true)
  let br := writeBranch h bs
  let part ← layoutPartition a h br
  guard (n = extent a h ∧ bs.length = writeExtent a h br ∧ bs.length ≤ n)
  guard (br = .headerOnly → methodOK .response bs = true ∧ field bs 4 4 = 48)
  return .initialized path bs part

/-- Consume only initialized storage. Forwarding goes directly to aligned, non-null egress. -/
def transmit : Tx → Option Tx
  | .initialized .zeroCopy _ _ => some (.sent 0)
  | .initialized .owned _ _ => some (.sent 1)
  | .initialized (.forwarding addr align raceFree) _ _ =>
    if raceFree ∧ addr > 0 ∧ align > 0 ∧ addr % align = 0 then some (.sent 1) else none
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

/-- Decidable readable-image comparison (`req~wire-native-padding-comparison-independent~1`,
`req~wire-native-padding-equality-independent~1`): equal length, the exact wire header bytes
`[0, header m)` and every flattened readable field span at `offset a (header m)`. Header-to-payload
alignment gaps and every other padding byte are never compared. An unflattenable layout compares
unequal, so the check fails closed. -/
def sameReadable (m : Mode) (a : Agreement) (bs₁ bs₂ : Bytes) : Bool :=
  bs₁.length == bs₂.length && bs₁.take (header m) == bs₂.take (header m) &&
    match flatten [] 0 a.expected.size a.expected.layout with
    | none => false
    | some fields => fields.all fun leaf =>
      let pos := offset a (header m) + leaf.range.offset
      (bs₁.drop pos).take leaf.range.size == (bs₂.drop pos).take leaf.range.size

/-! ### Exclusive custody of writable copy destinations

The lease key names the source allocation, its generation and the destination address, so two
leases on one copy route (consecutive source generations, or distinct source keys) have distinct
keys over the same reserved destination. Exact-key tombstones cannot see that alias. The
destination ledger records the writable interval of every live (held or deferred) copy lease, and
an exclusive installation refuses a lease whose destination overlaps a live one
(`req~sdk-owned-frame-held-not-reused~3`, `req~wire-native-unpreparable-not-admitted~2`).
Direct leases read shared storage in place, reserve no writable destination and are unaffected. -/

/-- The writable private destination interval `(start, capacity)` a lease occupies, if any. -/
def Lease.destination (l : Lease) : Option (Nat × Nat) :=
  match l.path with
  | .direct _ => none
  | .copy dest cap _ _ => some (dest, cap)

/-- A held or deferred lease still owns its storage; only a returned one has released it. -/
def Lease.live (l : Lease) : Bool := l.owner != .returned

/-- Two intervals share at least one address, treating a zero-capacity destination `(d, 0)` as
occupying its single point address `d` so zero-size copy leases cannot alias. -/
def rangesOverlap (x y : Nat × Nat) : Bool :=
  decide (x.1 < y.1 + max y.2 1 ∧ y.1 < x.1 + max x.2 1)

/-- Writable destination intervals of every live copy lease, keyed by the lease identity. -/
abbrev DestinationLedger := List (Key × (Nat × Nat))

/-- No live destination overlaps the interval `r`. -/
def destinationFree (live : DestinationLedger) (r : Nat × Nat) : Bool :=
  live.all fun e => !rangesOverlap e.2 r

/-- A lease may be installed when it reserves no writable destination or its destination is
free of every live one. -/
def admitsDestination (live : DestinationLedger) (l : Lease) : Bool :=
  match l.destination with
  | none => true
  | some r => destinationFree live r

/-- Record a newly installed live copy lease. An occupied key (a tombstone or a live lease) is
not reinstalled by `installLease`, so it records nothing. -/
def addLive (store : LeaseStore) (live : DestinationLedger) (l : Lease) : DestinationLedger :=
  match store l.identity, l.destination with
  | none, some r => if l.live then (l.identity, r) :: live else live
  | _, _ => live

/-- Remove the destination of a released key once its owner is returned (an immediate
completion); a deferred return keeps the destination reserved. -/
def dropLive (live : DestinationLedger) (k : Key) (immediate : Bool) : DestinationLedger :=
  if immediate then live.filter (fun e => e.1 != k) else live

/-- Exclusive installation: refuse a lease whose writable destination overlaps a live one;
otherwise install it and record its destination. -/
def installExclusive (store : LeaseStore) (live : DestinationLedger) (l : Lease) :
    Option (LeaseStore × DestinationLedger) :=
  if admitsDestination live l && (store l.identity).isNone then
    some (installLease store l, addLive store live l)
  else none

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
  /-- Layout-determined Value partition fixed by the agreement. -/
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
inductive ProducerWitness (pr : PreparedRoute) : Bytes → Branch → Prop where
  /-- Plain unprotected native value write of exact agreed size. -/
  | plain (bs : Bytes) (hPlain : pr.headerLen = 0)
      (hLen : bs.length = pr.agreement.expected.size) :
      ProducerWitness pr bs .value
  /-- Protected origin frame emitted by `emitValue`. -/
  | origin (s : Sender) (rpc : Bool) (body bs : Bytes)
      (hHeader : pr.headerLen = if rpc then 48 else 32)
      (hEmit : (emitValue pr.agreement s rpc body).2 = .ok bs) :
      ProducerWitness pr bs .value
  /-- A checked response. Only an absent body can witness the header-only branch. -/
  | reply (r : Reply) (body : Option Bytes) (bs : Bytes)
      (hHeader : pr.headerLen = 48)
      (hEmit : emitReply pr.agreement r body = .ok bs) :
      ProducerWitness pr bs (if body.isSome then .value else .headerOnly)

/-- Integrated single-use transmit transitions indexed by a setup-prepared route `pr`:
grants are fixed to `pr.transport` and `extent pr.agreement pr.headerLen`, and every
initialization carries a producer witness for the selected branch and bytes. -/
inductive PreparedTxStep (pr : PreparedRoute) : Tx → Tx → Prop where
  /-- Grant a fresh uninitialized slot sized and transported per the prepared route. -/
  | grant : PreparedTxStep pr .pending
      (.granted pr.transport (extent pr.agreement pr.headerLen))
  /-- Initialize exactly the branch produced for this route. The bytes carry the actual P. -/
  | init {tx tx' : Tx} {bs : Bytes}
      (witness : ProducerWitness pr bs (writeBranch pr.headerLen bs))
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

namespace UPProtocol.Wires.Native.Checked

open E2E

/-- Typed flat-record member retaining its resolved primitive and field declaration. -/
structure Member where
  /-- Source identifier, including a possible raw prefix. -/
  name : String
  /-- Resolved primitive type. -/
  atom : Atom
  /-- Scalar or fixed array extent. -/
  count : Nat
  deriving DecidableEq

/-- Interpret the admitted ASCII grammar on character boundaries, with raw names normalized. -/
def memberName (raw : String) : Option String := do
  let n := if raw.startsWith "r#" then (raw.drop 2).toString else raw
  guard (n != "_" && n.utf8ByteSize ≤ 128 && n.toList.all
    (fun c => c.isAlphanum || c == '_') && n.toList.head?.any (fun c => c.isAlpha || c == '_'))
  return n

/-- Compute C field placement from primitives. The target supplies the scalar alignment cap. -/
def expandFields (wordMax alignCap : Nat) :
    List Member → Nat → List String → Option (List Leaf × Nat)
  | [], off, _ => some ([],off)
  | m :: ms, off, seen => do
    let name ← memberName m.name
    let a := min alignCap (width m.atom)
    let pos := off + (a - off % a) % a
    let n := width m.atom * m.count
    guard (a > 0 && m.count > 0 && pos + n ≤ wordMax && !seen.contains name)
    let (tail,last) ← expandFields wordMax alignCap ms (pos+n) (name :: seen)
    return (⟨[name],m.atom,⟨pos,n⟩⟩ :: tail,last)

/-- Admit flat C fields with scalar or fixed-array contents. Validate intervals
without expanding a potentially very large array into individual byte positions. -/
def structuredWith (room align alignCap : Nat) : Layout → Option (List Leaf)
  | .field name off size a (.scalar k count bytes) => do
    guard (!name.isEmpty && count > 0 && size == bytes && bytes == width k * count &&
      a == min alignCap (width k) && 0 < a && a ≤ align && (a &&& (a - 1)) == 0 &&
      off % a == 0 && size % a == 0 && off + size ≤ room)
    return [⟨[name],k,⟨off,size⟩⟩]
  | .pair l r => do
    let xs ← structuredWith room align alignCap l
    let ys ← structuredWith room align alignCap r
    let left ← xs.getLast?
    let right ← ys.head?
    guard (left.range.offset + left.range.size ≤ right.range.offset)
    return xs ++ ys
  | _ => none

/-- Both expansion paths must match actual fields, rounded target size and full identity. -/
def layoutAgrees (source emitted : List Member) (localABI peer : Identity)
    (wordBits alignCap : Nat) : Bool :=
  localABI == peer && source == emitted && !source.isEmpty && source.length ≤ 64 &&
  (wordBits == 32 || wordBits == 64) && (alignCap == 4 || alignCap == 8) &&
  localABI.size ≤ 2^(wordBits-1)-1 &&
  match expandFields (2^(wordBits-1)-1) alignCap source 0 [] with
  | some (fs,last) =>
    let a := source.foldl (fun acc m => max acc (min alignCap (width m.atom))) 1
    a == localABI.alignment && last + (a - last % a) % a == localABI.size &&
      structuredWith localABI.size a alignCap localABI.layout == some fs
  | none => false

/-- Empty spans still require representable non-null starts. -/
def rangeOK (top base capacity n : Nat) : Bool :=
  0 < base && base ≤ top && n ≤ capacity && capacity ≤ top / 2 && base + capacity ≤ top + 1

/-- Check both actual mappings before deciding whether the copy is permitted. -/
def copyOK (top src dst room available n alignment : Nat) : Bool :=
  rangeOK top src available n && rangeOK top dst room n && 0 < alignment &&
    dst % alignment == 0 && (n == 0 || src + n ≤ dst || dst + n ≤ src)

/-- A protected role fixes the header grammar even at equal extent. -/
def branchFor (role : Option Kind) (extentBytes : Nat) (bs : Bytes) : Option Branch := do
  match role with
  | none =>
    guard (bs.length == extentBytes)
    return .value
  | some kind =>
    guard (headerSize kind ≤ bs.length && bs.length < 2^32 && field bs 4 4 == bs.length &&
      methodOK kind bs)
    if kind == .response && field bs 29 1 != 0 then
      guard (bs.length == 48)
      return .headerOnly
    guard (bs.length == extentBytes)
    return .value

/-- Screened, role-bound transmission uses the same partition after the deadline check. -/
def issueChecked (pr : PreparedRoute) (role : Option Kind) (bs : Bytes)
    (senderId now created ttl : Nat) : Option Tx := do
  let a := pr.agreement
  let h := (role.map headerSize).getD 0
  guard (h == pr.headerLen && created ≤ now && now ≤ created + ttl && ttl > 0)
  let b ← branchFor role (extent a h) bs
  let part ← layoutPartition a h b
  guard (part.padding.all fun i => bs[i]? == some 0)
  if let some k := role then
    let body := if b == .headerOnly then [] else meaningful a h bs
    guard (field bs 0 4 == senderId && integrity k bs body true)
  let tx ← writeOnce (.granted pr.transport (extent a h)) a h bs
  guard (tx == .initialized pr.transport bs part)
  return tx

/-- A live arrival, deployment and key are required to reuse a screened view. -/
def readChecked (m : Mode) (a : Agreement) (f : Frame) (wait : Wait)
    (created ttl : Option Nat) (store : LeaseStore) (k : Key) (name : List String)
    (i : Nat) : Option Word := do
  let (v,l) ← (borrow m a f wait created ttl).loan
  guard (k == l.identity && store k == some l && sameReadable m a l.bytes f.packet.bytes)
  readInStore store v k name i

end UPProtocol.Wires.Native.Checked

namespace UPProtocol.Wires.Replay.Checked

open E2E

/-- The actual native route, acquired frame and call. Storage tenure and RPC tenure
are independent. The operation clock is sampled separately from the call clock. -/
structure NativeReply where
  /-- Installed layout and meaningful spans. -/
  agreement : Native.Agreement
  /-- Pending client with its admitted source plan. -/
  client : Rpc.Client
  /-- Correlation observed on arrival. -/
  tie : Rpc.Tenure
  /-- Acquired storage and writer metadata. -/
  frame : Native.Frame
  /-- Independent bounded operation. -/
  operation : Native.Bound .monotonic

/-- Installed whole-body decoders. A missing detail grammar selects header-only.
Native routes never carry detail bytes in any nonzero row. -/
inductive ReplyGrammar where
  /-- Native success requires the full screened acquisition. -/
  | native (spec : NativeReply)
  /-- A declared grammar must consume and validate the complete suffix, even if empty. -/
  | serialized (value : Bytes → Bool) (error control : Option (Bytes → Bool))

/-- A validated control detail does not turn a refusal into an ordinary response. -/
def checkedReplyBody (grammar : ReplyGrammar) (row : Nat) (body : Bytes) :
    Option (Option Bytes) := do
  match grammar with
  | .native spec =>
    if row == 0 then
      let i := spec.agreement.expected
      guard (body.length == i.size)
      return some (Native.emitNative i (some body))
    guard body.isEmpty
    return none
  | .serialized value error control =>
    if row == 0 then
      guard (value body)
      return some body
    let some valid := (if row == 1 then error else control) |
      if body.isEmpty then some none else none
    guard (valid body)
    return if row == 1 then some body else none

/-- Select and verify the response via the native receiver. It binds the actual caller,
checks the row-dependent extent and hashes only meaningful spans. Read a Value only
from the resulting held lease, clearing padding in the returned private image. -/
def inspectNative (x : NativeReply) (numbers : Numbers) (wire : Bytes) (owner now : Nat) :
    Option (Option Bytes) := do
  let f := x.frame
  guard (owner == f.generation && wire == f.packet.bytes &&
    bindSource x.client.plan f.packet.sender == .bound numbers)
  let w := Native.Wait.bounded x.operation (some ⟨x.client.deadline,some now⟩)
  let acq := Native.borrow (.reply x.client x.tie) x.agreement f w
  let .ok shape := acq.report.outcome | none
  let row := field wire 29 1
  if shape == .responseValue then
    let (_,loan) ← acq.loan
    guard (loan.identity == Native.key f x.agreement.path && loan.owner == .held && row == 0)
    checkedReplyBody (.native x) row (loan.bytes.drop (Native.offset x.agreement 48))
  else
    guard (row != 0 && acq.loan.isNone)
    checkedReplyBody (.native x) row (wire.drop 48)

/-- A consumed, expired or mismatched owner cannot expose either kind of reply. -/
def inspectReply (grammar : ReplyGrammar) (numbers : Numbers) (call : Call) (wire : Bytes)
    (owner live expiry now : Nat) (consumed : Bool) : Option (Nat × Option Bytes) := do
  guard (owner == live && !consumed && now ≤ expiry)
  let result := field wire 29 1
  let body ← match grammar with
    | .native spec => inspectNative spec numbers wire owner now
    | .serialized .. => do
      guard (verifySerialized .response numbers wire == none)
      checkedReplyBody grammar result (wire.drop 48)
  guard (echoes call wire)
  return (result,body)

end UPProtocol.Wires.Replay.Checked
