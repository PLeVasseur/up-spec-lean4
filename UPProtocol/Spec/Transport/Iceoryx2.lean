import UPProtocol.Spec.Transport.Routes

/-!
# iceoryx2 neutral native header and ordered layout checks

## Main definitions

`Endian`, `Layout`, `Limits`, `Limits.coherent`, `Limits.withAddressMax`, `Limits.validated`,
`header`, `checkLayout`, `check`, `checkedLayout`, `checkedCheck`, `extract`, `write`,
`checkedWrite`, `AccessClass`, `SourceCopyOutcome`, `SourceAccessRefusal`, `directBorrow`,
`copyOutPayload`, `ReleaseOutcome`, `iceoryx2ReleaseOutcome`, `drainEpochMax`, `DrainProfile`,
`DrainMark`, `DrainWindow`, `DrainState`, `DrainPollInput`, `DrainPollOutcome`, `strictRange`,
`strictMapped`, `ShmSample`, `ProjectedSample`, `checkSample`, `projectSample`.

## Main theorems

See `UPProtocol.Thm.Transport.Iceoryx2` for proofs of the following results.
`header_size`, `checked_end`, `version_first`, `SourceCopyOutcome.torn_refused_integrity`,
`directBorrow_sourceAccess_refused`, `projectSample_sound`, `projectSample_sourceAccess_refused`,
`projectSample_rejects_one_past_overflow`, `DrainState.retireAll_rejects_u64Max`,
`DrainState.issueMark_saturated_exhausted`, `DrainState.poll_empty_preserves_budget`,
`DrainState.poll_malformed_charges_budget`.

Note: this neutral L1 transport module carries no concrete wire imports; the profile lift from
`ShmSample` (`projectSample`) to `UPProtocol.Wires.Native.Frame` lives at
`UPProtocol.Spec.Profile.Transport.Iceoryx2.sampleToNativeFrame`.

## up-spec References

* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-header-version~1`
  * `def~up-transport-iceoryx2-receive-envelope~2`
-/

namespace UPProtocol.Transport.Iceoryx2

/-- Configured processor byte order, shared by participants in a deployment. -/
inductive Endian where
  /-- Least significant byte first. -/
  | littleEndian
  /-- Most significant byte first. -/
  | bigEndian
  deriving DecidableEq

/-- Exactly the four numerical fields of the native header. -/
structure Layout where
  /-- Metadata bytes. -/
  metadata : UInt64
  /-- Payload offset relative to the byte region. -/
  offset : UInt64
  /-- Logical payload bytes. -/
  payload : UInt64
  /-- Alignment stated by the writer. -/
  alignment : UInt64
  deriving DecidableEq

/-- Encode one native 64-bit word. -/
def word (order : Endian) (x : UInt64) : Bytes :=
  let bs := little 8 x.toNat
  if order == .littleEndian then bs else bs.reverse

/-- Version and seven reserved bytes precede four native-order unsigned words. -/
def header (order : Endian) (h : Layout) : Bytes :=
  List.replicate 8 0 ++ word order h.metadata ++ word order h.offset ++
    word order h.payload ++ word order h.alignment

/-- Read a word from an already bounded header. -/
def field (order : Endian) (bs : Bytes) (offset : Nat) : UInt64 :=
  let part := (bs.drop offset).take 8
  let digits := if order == .littleEndian then part.reverse else part
  digits.foldl (fun acc b => acc * 256 + b.toUInt64) 0

/-- Decode after checking size. Reserved fields are checked separately in order. -/
def layout (order : Endian) (bs : Bytes) : Layout :=
  ⟨field order bs 8, field order bs 16, field order bs 24, field order bs 32⟩

/-- Limits belong to the receiver and are independent of the claimed frame size. Neutral
policies separate the target unsigned address ceiling, the single-object byte-offset ceiling,
the implementation alignment ceiling, any enclosing byte-region ceiling, and nonzero-metadata
enforcement (`def~up-transport-iceoryx2-receive-envelope~2`). The single-object and alignment
ceilings stay independent fields, but their defaults follow `addressMax`, so narrowing the
target width alone cannot leave a wider object ceiling behind. `Limits.coherent` states the
sealed width caps for values that set the ceilings explicitly. -/
structure Limits where
  /-- Maximum metadata length. -/
  metadata : Nat
  /-- Maximum payload length. -/
  payload : Nat
  /-- Required route alignment in bytes. -/
  alignment : Nat
  /-- Largest addressable target unsigned size (`2^W - 1` on a `W`-bit target). -/
  addressMax : Nat := 2^64 - 1
  /-- Whether the target's pointer arithmetic uses signed displacements. A target lifts the
  `2^(W - 1) - 1` single-object cap only by declaring `false` here. -/
  signedDisplacements : Bool := true
  /-- Maximum single-object byte offset and extent within the byte region
  (at most `2^(W - 1) - 1` where pointer arithmetic uses signed displacements). The default is
  that cap for `addressMax`, or `addressMax` itself under declared unsigned displacements. -/
  objectMax : Nat := if signedDisplacements then addressMax / 2 else addressMax
  /-- Maximum payload alignment supported by the receiving implementation
  (at most `2^(W - 1)` on a `W`-bit target). The default is that cap for `addressMax`. -/
  alignmentMax : Nat := (addressMax + 1) / 2
  /-- Native processor order. -/
  order : Endian := .littleEndian
  /-- Optional enclosing byte-region ceiling (`none` allows arbitrarily long aligned gaps). -/
  enclosingMax : Option Nat := none
  /-- Whether the route's contract requires nonzero metadata (`m > 0`). -/
  metadataRequired : Bool := false
  deriving DecidableEq

/-- Width coherence of the receive envelope's addressable-fields condition
(`def~up-transport-iceoryx2-receive-envelope~2`): the single-object ceiling never exceeds the
address ceiling and stays within `addressMax / 2` (`2^(W - 1) - 1`) unless the target declares
unsigned displacements, and the alignment ceiling stays within `(addressMax + 1) / 2`
(`2^(W - 1)`). Narrower declared ceilings remain coherent. -/
def Limits.coherent (r : Limits) : Bool :=
  decide (r.objectMax ≤ (if r.signedDisplacements then r.addressMax / 2 else r.addressMax) ∧
    r.alignmentMax ≤ (r.addressMax + 1) / 2)

/-- Rebuild limits for target width `addressMax`, recomputing the dependent single-object and
alignment ceilings from it. A plain structure update (`{ r with addressMax := w }`) keeps the
old ceilings, so narrowing the width that way can leave the signed `2^(W - 1) - 1` cap behind
(`def~up-transport-iceoryx2-receive-envelope~2`). This constructor cannot. -/
def Limits.withAddressMax (r : Limits) (addressMax : Nat) : Limits :=
  { metadata := r.metadata, payload := r.payload, alignment := r.alignment, addressMax
    signedDisplacements := r.signedDisplacements, order := r.order
    enclosingMax := r.enclosingMax, metadataRequired := r.metadataRequired }

/-- Admit a receive envelope only when its ceilings are coherent with its width. -/
def Limits.validated (r : Limits) : Option Limits :=
  if r.coherent then some r else none

/-- An aligned user header is separate from the byte region. -/
structure Frame where
  /-- Mapped address of the user header. -/
  headerBase : Nat
  /-- Raw user header including reserved bytes. -/
  headerBytes : Bytes
  /-- Mapped start of the byte region. -/
  base : Nat
  /-- Metadata, gap, payload and optional tail. -/
  region : Bytes
  deriving DecidableEq

/-- The first failure determines the refusal, including a malformed header extent. -/
inductive Failure where
  /-- Invalid header storage. -/
  | header
  /-- Check 1, bad version. -/
  | version
  /-- Check 2, reserved bits set. -/
  | reserved
  /-- Check 3, target width exceeded. -/
  | width
  /-- Check 4, invalid or insufficient alignment. -/
  | alignment
  /-- Check 5, payload overlaps metadata. -/
  | overlap
  /-- Check 6, invalid extent or overflow. -/
  | extent
  /-- Check 7, misaligned payload address. -/
  | mappedAddress
  deriving DecidableEq

/-- Mathematical addition guards target-size, single-object offset/extent, implementation
alignment, explicit enclosing ceiling, optional nonzero metadata policy, and actual extent
before any slicing. -/
def bounded (r : Limits) (base size : Nat) (h : Layout) : Bool :=
  let last := h.offset.toNat + h.payload.toNat
  decide (h.metadata.toNat ≤ r.metadata ∧
    (!r.metadataRequired || 0 < h.metadata.toNat) ∧
    h.payload.toNat ≤ r.payload ∧
    h.metadata.toNat ≤ r.objectMax ∧
    h.offset.toNat ≤ r.objectMax ∧
    h.payload.toNat ≤ r.objectMax ∧
    last ≤ r.objectMax ∧
    h.alignment.toNat ≤ r.alignmentMax ∧
    last < 2^64 ∧
    r.enclosingMax.all (size ≤ ·) ∧
    last ≤ r.addressMax ∧
    last ≤ size ∧
    base + last ≤ r.addressMax)

/-- Checks three through seven, independent of any padding contents. -/
def checkLayout (r : Limits) (base size : Nat) (h : Layout) : Option Failure :=
  let m := h.metadata.toNat
  let o := h.offset.toNat
  let n := h.payload.toNat
  let a := h.alignment.toNat
  if [h.metadata,h.offset,h.payload,h.alignment].any (·.toNat > r.addressMax) ||
      m > r.objectMax || o > r.objectMax || n > r.objectMax || o + n > r.objectMax ||
      a > r.alignmentMax then
    some .width
  else if !alignmentOk a || a < r.alignment then some .alignment
  else if h.offset < h.metadata then some .overlap
  else if !bounded r base size h then some .extent
  else if base == 0 || base + o == 0 || (base + o) % a != 0 then
    some .mappedAddress
  else none

/-- Seven checks run in order. The gap need not be minimal on receive. -/
def check (r : Limits) (f : Frame) : Option Failure :=
  let bs := f.headerBytes
  if bs.length != 40 || f.headerBase == 0 || f.headerBase % 8 != 0 ||
      f.headerBase + 39 > r.addressMax then
    some .header
  else if bs.head? != some 0 then some .version
  else if (bs.drop 1 |>.take 7).any (· != 0) then some .reserved
  else checkLayout r f.base f.region.length (layout r.order bs)

/-- Coherence-checked layout entry: incoherent limits (a width narrowed by structure update,
or a declared ceiling above the width's signed cap) are a target-width refusal before any
field is judged. Otherwise exactly `checkLayout`. -/
def checkedLayout (r : Limits) (base size : Nat) (h : Layout) : Option Failure :=
  if !r.coherent then some .width else checkLayout r base size h

/-- Coherence-checked frame entry: `.width` on incoherent limits, otherwise exactly `check`. -/
def checkedCheck (r : Limits) (f : Frame) : Option Failure :=
  if !r.coherent then some .width else check r f

/-- Neutral physical extraction returns the metadata bytes and declared payload length. Limits
whose ceilings are incoherent with their width are refused with `.width` before any check, so
a structure-updated width cannot widen the signed single-object cap. -/
def extract (r : Limits) (f : Frame) : Except Failure (Bytes × Nat) :=
  match checkedCheck r f with
  | some reason => .error reason
  | none =>
    let h := layout r.order f.headerBytes
    .ok (f.region.take h.metadata.toNat, h.payload.toNat)

/-- Writer chooses a short gap, emits zero padding and checks width before narrowing. -/
def write (r : Limits) (headerBase base : Nat) (metadata payload : Bytes)
    (tail := 0) : Option Frame := do
  let a := r.alignment
  guard (alignmentOk a && a < 2^64 && 0 < headerBase && 0 < base &&
    headerBase % 8 == 0 && headerBase + 39 ≤ r.addressMax)
  let gap := (a - (base + metadata.length) % a) % a
  let offset := metadata.length + gap
  guard (offset < 2^64 && payload.length < 2^64 && gap < a)
  let h : Layout := ⟨UInt64.ofNat metadata.length, UInt64.ofNat offset,
    UInt64.ofNat payload.length, UInt64.ofNat a⟩
  guard ((checkLayout r base (offset + payload.length + tail) h).isNone)
  return { headerBase, headerBytes := header r.order h, base
           region := metadata ++ List.replicate gap 0 ++ payload ++ List.replicate tail 0 }

/-- Coherence-checked writer: no frame under incoherent limits, otherwise exactly `write`. -/
def checkedWrite (r : Limits) (headerBase base : Nat) (metadata payload : Bytes)
    (tail := 0) : Option Frame :=
  if r.coherent then write r headerBase base metadata payload tail else none

/-! ### `SourceAccess` copy-out, honest release outcomes, finite drain, and strict SHM sample
projection -/

/-- Setup-configured access class governing how a receiver may read a live loaned payload.
Fixed at route preparation and never relaxed at run time. -/
inductive AccessClass where
  /-- Trusted, sealed writer: direct slice borrow is permitted. -/
  | held
  /-- Untrusted or concurrently-writable producer: direct slice borrow is refused; callers
  perform a single volatile/atomic copy-out into private storage. -/
  | sourceAccess
  deriving DecidableEq, Repr

/-- Whether `AccessClass` permits a direct zero-copy payload slice borrow. -/
def AccessClass.directBorrowAllowed : AccessClass → Bool
  | .held => true
  | .sourceAccess => false

/-- Outcome of a single volatile/atomic copy-out pass from a `SourceAccess` shared-memory
source into private receiver storage. -/
inductive SourceCopyOutcome where
  /-- Single copy-out completed without concurrent mutation; `bytes` is the private snapshot. -/
  | copied (bytes : Bytes)
  /-- Concurrent writer mutation occurred during copy-out (torn snapshot); must never be
  accepted as a valid protected delivery and resolves with `invalidE2eIntegrity`. -/
  | torn
  deriving DecidableEq, Repr

/-- Receiver refusal cause for `SourceAccess` payload borrow, copy-out, or protected delivery. -/
inductive SourceAccessRefusal where
  /-- Direct slice borrow attempted on a `SourceAccess` route (`FAILED_PRECONDITION`). -/
  | directBorrowRefused
  /-- Destination buffer smaller than the committed payload length (`RESOURCE_EXHAUSTED`). -/
  | destinationTooSmall
  /-- Torn/concurrently-mutated copy-out or failed E2E integrity check (`DATA_LOSS`). -/
  | invalidE2eIntegrity
  /-- Protected delivery entry invoked on an unprotected route (`FAILED_PRECONDITION`). -/
  | unprotectedRoute
  /-- Non-integrity wire/replay/echo refusal preserved from the wire stage (`DATA_LOSS`). -/
  | wireRefused
  deriving DecidableEq, Repr

/-- Canonical uProtocol status code for each `SourceAccessRefusal`. -/
def SourceAccessRefusal.status : SourceAccessRefusal → UCode
  | .directBorrowRefused | .unprotectedRoute => .failedPrecondition
  | .destinationTooSmall => .resourceExhausted
  | .invalidE2eIntegrity | .wireRefused => .dataLoss

/-- Direct slice borrow on a live receive lease: permitted on `.held` routes, always refused
with `.directBorrowRefused` (`FAILED_PRECONDITION`) on `.sourceAccess` routes. -/
def directBorrow (access : AccessClass) (payload : Option Bytes) :
    Except SourceAccessRefusal (Option Bytes) :=
  if access.directBorrowAllowed then .ok payload else .error .directBorrowRefused

/-- Admit a single `SourceAccess` copy-out snapshot into protected delivery.
A torn copy-out is never accepted (zero delivery) and always resolves with
`SourceAccessRefusal.invalidE2eIntegrity`, regardless of any integrity predicate. An intact
copy-out is accepted only when `integrityOk` passes; otherwise it also resolves with
`SourceAccessRefusal.invalidE2eIntegrity`. -/
def SourceCopyOutcome.admitProtected (copy : SourceCopyOutcome) (integrityOk : Bytes → Bool) :
    Except SourceAccessRefusal Bytes :=
  match copy with
  | .torn => .error .invalidE2eIntegrity
  | .copied bs => if integrityOk bs then .ok bs else .error .invalidE2eIntegrity

/-- Single-pass `SourceAccess` copy-out into a destination buffer of capacity `dstCap`:
an absent payload copies zero bytes and returns `.ok none`; a present payload checks
`bs.length ≤ dstCap`, refuses `.torn` or mismatched snapshot length with
`.invalidE2eIntegrity`, and returns `.ok (some snapped)` on an intact complete snapshot. -/
def copyOutPayload (payload : Option Bytes) (dstCap : Nat) (outcome : SourceCopyOutcome) :
    Except SourceAccessRefusal (Option Bytes) :=
  match payload with
  | none => .ok none
  | some bs =>
    if dstCap < bs.length then .error .destinationTooSmall
    else
      match outcome.admitProtected (fun snapped => snapped.length == bs.length) with
      | .ok snapped => .ok (some snapped)
      | .error why => .error why

/-- Honest per-route release disposition returned by `Rx::release`.
Shared-memory subscribers with read-only sample handles relinquish their handle without
claiming exclusive scrub or physical return (`sharedRelinquished`). Only exclusively-owned
backends that wipe and recycle a slot report `exclusiveScrubbed`, and only backends with
positive confirmation of physical return-queue reclamation report `physicallyReturned`. -/
inductive ReleaseOutcome where
  /-- Read-only SHM subscriber handle relinquished without claiming wipe or physical return. -/
  | sharedRelinquished
  /-- Exclusively owned slot was wiped and recycled for reuse. -/
  | exclusiveScrubbed
  /-- Backend positively confirmed physical return of the slot to its producer pool. -/
  | physicallyReturned
  deriving DecidableEq, Repr

/-- Whether a `ReleaseOutcome` asserts an exclusive slot wipe. -/
def ReleaseOutcome.claimsExclusiveScrub : ReleaseOutcome → Bool
  | .exclusiveScrubbed => true
  | .sharedRelinquished | .physicallyReturned => false

/-- Whether a `ReleaseOutcome` asserts positive confirmation of physical pool return. -/
def ReleaseOutcome.claimsPhysicalReturn : ReleaseOutcome → Bool
  | .physicallyReturned => true
  | .sharedRelinquished | .exclusiveScrubbed => false

/-- The honest release disposition reported by a read-only `iceoryx2` subscriber. -/
def iceoryx2ReleaseOutcome : ReleaseOutcome := .sharedRelinquished

/-- Largest 64-bit unsigned drain epoch (`u64::MAX = 2^64 - 1`). -/
def drainEpochMax : Nat := 2^64 - 1

/-- Finite-drain guarantee advertised by an `Rx` route for a fixed `DrainMark`. -/
inductive DrainProfile where
  /-- Deliver only frames committed strictly before the captured `DrainMark`. -/
  | commitOrdered
  /-- Deliver at most `maxFrames` dequeued frames under one fixed `DrainMark` (each dequeued
  frame is charged, malformed included; an empty poll is not charged). -/
  | boundedCount (maxFrames : Nat)
  deriving DecidableEq, Repr

/-- Monotonic token bounding a finite receive drain loop. `DrainMark.exhausted` (`0`) is
permanently rejected and is returned fail-closed once `drainEpochMax` has been issued. -/
structure DrainMark where
  /-- Monotonic epoch identifier (`1..drainEpochMax`, or `0` for the exhausted sentinel). -/
  value : Nat
  deriving DecidableEq, Repr

/-- Permanently rejected sentinel returned once drain-mark issuance saturates at
`drainEpochMax`. -/
def DrainMark.exhausted : DrainMark := ⟨0⟩

/-- Remaining dequeue budget for one tracked `DrainMark`. -/
structure DrainWindow where
  /-- Issued drain mark. -/
  mark : DrainMark
  /-- Remaining dequeued frames permitted under `mark`. -/
  remaining : Nat
  deriving DecidableEq, Repr

/-- Minimum mark epoch among a list of tracked drain windows, or `none` when empty. -/
def minWindowMark : List DrainWindow → Option Nat
  | [] => none
  | w :: ws => some (ws.foldl (fun acc x => min acc x.mark.value) w.mark.value)

/-- Finite-drain budget state for a bounded-count subscriber.
Issuance advances strictly from `1` through `drainEpochMax` (`2^64 - 1`) and fails closed with
`DrainMark.exhausted` (`0`) once saturated. Retirement and oldest-window eviction advance
`retiredThrough` monotonically using an **inclusive** retirement cutoff: every mark with
`mark.value ≤ retiredThrough` (including `drainEpochMax` after retirement at saturation) is
permanently refused. -/
structure DrainState where
  /-- Last issued drain epoch (`0..drainEpochMax`). -/
  issued : Nat := 0
  /-- Inclusive retirement cutoff (`0` initially so `DrainMark(0)` is always refused). -/
  retiredThrough : Nat := 0
  /-- Maximum number of simultaneously tracked drain windows. -/
  trackCap : Nat := 8
  /-- Maximum dequeued frames allowed per fixed `DrainMark`. -/
  maxFrames : Nat := 1
  /-- Currently tracked active drain windows. -/
  windows : List DrainWindow := []
  deriving DecidableEq, Repr

/-- Issue the next strictly monotonic `DrainMark` in `1..drainEpochMax`, or fail closed with
`DrainMark.exhausted` (`0`) without wrapping or re-issuing once `issued ≥ drainEpochMax`. -/
def DrainState.issueMark (s : DrainState) : DrainMark × DrainState :=
  if s.issued < drainEpochMax then
    let next := s.issued + 1
    (⟨next⟩, { s with issued := next })
  else
    (.exhausted, s)

/-- Permanently retire every previously issued `DrainMark` inclusively through `s.issued`
(including `drainEpochMax` at saturation) and clear active drain windows. -/
def DrainState.retireAll (s : DrainState) : DrainState :=
  { s with retiredThrough := max s.retiredThrough s.issued, windows := [] }

/-- Whether `mark` is currently admissible under `s`: non-zero, issued (`mark.value ≤ issued`),
and strictly above the inclusive retirement cutoff (`¬(mark.value ≤ retiredThrough)`). -/
def DrainState.admitsMark (s : DrainState) (mark : DrainMark) : Bool :=
  decide (0 < mark.value ∧ mark.value ≤ s.issued ∧ ¬(mark.value ≤ s.retiredThrough))

/-- Resolve or install the bounded drain window for `mark` without resetting previously
decremented, evicted, or retired marks. When the fixed table is full, evicts the oldest
tracked mark and advances `retiredThrough` inclusively through it. -/
def DrainState.resolveWindow (s : DrainState) (mark : DrainMark) : Option DrainState :=
  if !s.admitsMark mark then none
  else match s.windows.find? (·.mark == mark) with
    | some win => if 0 < win.remaining then some s else none
    | none =>
      if s.maxFrames == 0 || s.trackCap == 0 then none
      else if s.windows.length < s.trackCap then
        some { s with windows := ⟨mark, s.maxFrames⟩ :: s.windows }
      else
        match minWindowMark s.windows with
        | none => none
        | some minVal =>
          if mark.value ≤ minVal then none
          else
            let kept := s.windows.filter (·.mark.value != minVal)
            some { s with
              retiredThrough := max s.retiredThrough minVal
              windows := ⟨mark, s.maxFrames⟩ :: kept }

/-- Remaining budget recorded for `mark`, if tracked. -/
def DrainState.remainingFor (s : DrainState) (mark : DrainMark) : Option Nat :=
  (s.windows.find? (·.mark == mark)).map DrainWindow.remaining

/-- Decrement the remaining dequeue budget for `mark` by one. -/
def DrainState.decrementWindow (s : DrainState) (mark : DrainMark) : DrainState :=
  { s with windows := s.windows.map fun w =>
      if w.mark == mark then { w with remaining := w.remaining - 1 } else w }

/-- Underlying subscriber queue observation on one finite-drain poll attempt. -/
inductive DrainPollInput where
  /-- Queue had no unread sample; does not consume drain budget. -/
  | empty
  /-- Valid sample dequeued; consumes one unit of drain budget. -/
  | dequeuedValid
  /-- Malformed sample dequeued and discarded; consumes one unit of drain budget. -/
  | dequeuedMalformed
  deriving DecidableEq, Repr

/-- Observable result of one finite-drain poll step. -/
inductive DrainPollOutcome where
  /-- Mark rejected (unissued, exhausted `DrainMark(0)`, retired, or budget spent). -/
  | refused
  /-- Queue was empty; remaining drain budget unchanged. -/
  | empty
  /-- One valid sample delivered; remaining drain budget decremented by one. -/
  | delivered
  /-- One malformed sample discarded; remaining drain budget decremented by one. -/
  | malformedDiscarded
  deriving DecidableEq, Repr

/-- Execute one bounded-count finite-drain poll step: resolve the window first (failing closed
without dequeuing on any rejected mark), leave budget unchanged on `.empty`, and charge one
unit on every dequeued frame (`.dequeuedValid` and `.dequeuedMalformed` alike). -/
def DrainState.poll (s : DrainState) (mark : DrainMark) (input : DrainPollInput) :
    DrainPollOutcome × DrainState :=
  match s.resolveWindow mark with
  | none => (.refused, s)
  | some s1 =>
    match input with
    | .empty => (.empty, s1)
    | .dequeuedValid => (.delivered, s1.decrementWindow mark)
    | .dequeuedMalformed => (.malformedDiscarded, s1.decrementWindow mark)

/-- Strict non-overflowing one-past-MAX range condition (`0 < base` and
`base + size ≤ addressMax`, matching Rust `checked_add` allocation bounds). -/
def strictRange (addressMax base size : Nat) : Bool :=
  decide (0 < base ∧ base + size ≤ addressMax)

/-- Strict non-overflowing one-past-MAX placement of the 40-byte user header and the
enclosing byte region: non-zero aligned header with `headerBase + 40 ≤ r.addressMax`,
non-zero region with `base + size ≤ r.addressMax` and `size ≤ r.objectMax`, and disjoint
header/region half-open intervals. -/
def strictMapped (r : Limits) (headerBase base size : Nat) : Bool :=
  decide (0 < headerBase ∧ headerBase % 8 = 0 ∧ headerBase + 40 ≤ r.addressMax ∧
    0 < base ∧ base + size ≤ r.addressMax ∧ size ≤ r.objectMax ∧
    (headerBase + 40 ≤ base ∨ base + size ≤ headerBase))

/-- An `iceoryx2` shared-memory sample carrying its user header and byte region (`frame`),
loaned payload extent, initialized payload prefix length, alignment, pool generation,
payload presence, and setup-fixed access class. -/
structure ShmSample where
  /-- Underlying 40-byte user header and backing byte region. -/
  frame : Frame
  /-- Total loaned payload extent in bytes (`≥ initialized`). -/
  extent : Nat
  /-- Contiguous initialized payload prefix length in bytes. -/
  initialized : Nat
  /-- Payload alignment in bytes. -/
  alignment : Nat
  /-- Backend pool / loan generation. -/
  generation : Nat
  /-- Setup-configured access class (`held` or `sourceAccess`). -/
  access : AccessClass
  /-- Distinguishes an absent payload from a present (possibly zero-length) payload. -/
  present : Bool := true
  deriving DecidableEq

/-- Neutral checked projection of an `iceoryx2` SHM sample, carrying all validated fields
needed to construct a `UPProtocol.Wires.Native.Frame` at the profile boundary without
introducing concrete wire dependencies into L1 transport. -/
structure ProjectedSample where
  /-- Raw metadata prefix bytes extracted from `[0, metadataLen)`. -/
  metadataBytes : Bytes
  /-- Payload bytes extracted from `[payloadOffset, payloadOffset + payloadLen)` when present. -/
  payloadBytes : Bytes
  /-- Validated non-zero aligned payload base address (`frame.base + payloadOffset`). -/
  payloadBase : Nat
  /-- Validated payload offset within the enclosing byte region. -/
  payloadOffset : Nat
  /-- Validated loaned payload extent (`capacity`). -/
  capacity : Nat
  /-- Validated initialized prefix length (`payloadBytes.length ≤ initialized ≤ capacity`). -/
  initialized : Nat
  /-- Validated power-of-two payload alignment (`payloadBase % alignment = 0`). -/
  alignment : Nat
  /-- Backend pool / loan generation. -/
  generation : Nat
  /-- Setup-configured access class (`held` or `sourceAccess`). -/
  access : AccessClass
  /-- Writer exclusion flag (`true` iff `access = .held`; always `false` on `.sourceAccess`). -/
  exclusive : Bool
  /-- Payload presence flag. -/
  present : Bool
  /-- Enclosing byte-region length (`frame.region.length`). -/
  enclosing : Nat
  /-- Metadata byte length (`metadataBytes.length`). -/
  metadataLen : Nat
  deriving DecidableEq

/-- Validate an `iceoryx2` SHM sample under coherent limits, ordered Checks 0..7, strict
non-overflowing one-past-MAX header and region bounds (`headerBase + 40 ≤ addressMax`,
`base + size ≤ addressMax`), header/region disjointness, matching alignment, and valid
initialized prefix (`payloadLen ≤ initialized ≤ extent`, `offset + extent ≤ region.length`,
and `base + offset + extent ≤ addressMax`). -/
def checkSample (r : Limits) (s : ShmSample) : Option Failure :=
  match checkedCheck r s.frame with
  | some why => some why
  | none =>
    if !strictMapped r s.frame.headerBase s.frame.base s.frame.region.length then
      some .extent
    else
      let h := layout r.order s.frame.headerBytes
      if s.alignment != h.alignment.toNat then
        some .alignment
      else if !(decide (h.payload.toNat ≤ s.initialized ∧ s.initialized ≤ s.extent ∧
          h.offset.toNat + s.extent ≤ s.frame.region.length ∧
          s.frame.base + h.offset.toNat + s.extent ≤ r.addressMax) &&
          (s.present || h.payload.toNat == 0)) then
        some .extent
      else none

/-- Total checked projection from an `iceoryx2` SHM sample to its validated neutral
`ProjectedSample`. Refuses invalid headers, incoherent limits, one-past-MAX address overflow,
overlapping header/region storage, mismatched alignment, or invalid initialized prefix. -/
def projectSample (r : Limits) (s : ShmSample) : Except Failure ProjectedSample :=
  match checkSample r s with
  | some why => .error why
  | none =>
    let h := layout r.order s.frame.headerBytes
    let metaLen := h.metadata.toNat
    let off := h.offset.toNat
    let payLen := h.payload.toNat
    let payBytes := if s.present then (s.frame.region.drop off).take payLen else []
    .ok {
      metadataBytes := s.frame.region.take metaLen
      payloadBytes := payBytes
      payloadBase := s.frame.base + off
      payloadOffset := off
      capacity := s.extent
      initialized := s.initialized
      alignment := s.alignment
      generation := s.generation
      access := s.access
      exclusive := s.access.directBorrowAllowed
      present := s.present
      enclosing := s.frame.region.length
      metadataLen := metaLen
    }

/-- Attempt a direct zero-copy payload slice borrow from a projected sample: succeeds on
`.held` routes and refuses with `.directBorrowRefused` (`FAILED_PRECONDITION`) on
`.sourceAccess` routes. -/
def ProjectedSample.borrowSlice (p : ProjectedSample) :
    Except SourceAccessRefusal (Option Bytes) :=
  directBorrow p.access (if p.present then some p.payloadBytes else none)

end UPProtocol.Transport.Iceoryx2

namespace UPProtocol.Transport.Iceoryx2.Shared

/-- Distinct user-header and byte-region mappings at one participant. -/
structure Mapping where
  /-- Address of the 40-byte native header. -/
  user : Nat
  /-- Address of byte zero. -/
  region : Nat
  deriving DecidableEq

/-- Address arithmetic stays wide. Even an empty payload needs a representable start.
Region and user header endpoints both use inclusive last-byte bounds (matching `Profile.mapped`),
while payload end satisfies `m.region + offset + payload ≤ addressMax` (matching `bounded`). -/
def mappedAt (r : Limits) (h : Layout) (size : Nat) (m : Mapping) : Bool :=
  let top := r.addressMax
  let a := h.alignment.toNat
  let pos := m.region + h.offset.toNat
  let last := h.offset.toNat + h.payload.toNat
  0 < m.user && m.user % 8 == 0 && m.user + 39 ≤ top && 0 < m.region &&
    (m.user + 40 ≤ m.region || m.region + size ≤ m.user) &&
    pos ≤ top && pos % a == 0 && m.region + last ≤ top &&
    (size == 0 || m.region + (size - 1) ≤ top) &&
    last ≤ size

/-- All participants see the same released, native-order user header and payload extent.
The inclusive limit applies to occupied bytes. The object limit is independent. -/
def sharedLayout (r : Limits) (f : Frame) (peers : List (Mapping × Endian)) : Bool :=
  let h := layout r.order f.headerBytes
  let n := f.region.length
  let a := h.alignment.toNat
  r.coherent && f.headerBytes == header r.order h && alignmentOk a && r.alignment ≤ a &&
    a ≤ r.alignmentMax && h.metadata ≤ h.offset && h.metadata.toNat ≤ r.metadata &&
    (!r.metadataRequired || h.metadata > 0) && h.payload.toNat ≤ r.payload &&
    n ≤ r.objectMax && n < 2^64 && r.enclosingMax.all (n ≤ ·) &&
    mappedAt r h n ⟨f.headerBase,f.base⟩ &&
    peers.all fun p => p.2 == r.order && p.1.region % a == f.base % a && mappedAt r h n p.1

/-- Distinguish queue, borrow, history, TX and asynchronous return charges. -/
inductive Charge where
  /-- Subscriber queue. -/
  | queued
  /-- Held by a consumer. -/
  | borrowed
  /-- Replay history. -/
  | history
  /-- Transmit loan. -/
  | tx
  /-- Physical release pending. -/
  | returning
  deriving DecidableEq

/-- A token is meaningful only within the pool and subscriber that issued it. -/
structure Token where
  /-- Pool generation. -/
  pool : Nat
  /-- Per-subscriber accounting. -/
  peer : Nat
  /-- Unique issuance. -/
  ordinal : Nat
  deriving DecidableEq

/-- Each live sample also reserves one distinct eventual return credit. -/
structure Bank where
  /-- Pool generation. -/
  pool : Nat
  /-- Next token ordinal. -/
  next : Nat
  /-- One row per outstanding physical credit. -/
  rows : List (Token × Charge)
  /-- Observable missed recipients. -/
  lost : Nat
  deriving DecidableEq

/-- Fanout admits only actual recipients for which both capacities remain. -/
def offerCredit (s : Bank) (peer total perPeer : Nat) (q : Charge) : Bank :=
  if s.rows.length ≥ total ||
      (s.rows.filter (fun x => x.1.peer == peer && x.2 == q)).length ≥ perPeer then
    if q == .queued then { s with lost := s.lost + 1 } else s
  else { s with next := s.next + 1, rows := (⟨s.pool,peer,s.next⟩,q) :: s.rows }

/-- A crash changes custody without returning a single physical credit. -/
def peerDied (s : Bank) (peer : Nat) : Bank :=
  { s with rows := s.rows.map fun (k,q) => (k,if k.peer == peer then .returning else q) }

/-- Only a matching completion can discharge a return debt. -/
def physicalReturn (s : Bank) (k : Token) : Bank :=
  if k.pool == s.pool && s.rows.lookup k == some .returning then
    { s with rows := s.rows.erase (k,.returning) }
  else s

/-- A publisher owns one bank. Per-subscriber queue and borrow limits are independent. -/
structure Pool where
  /-- Publisher identity. -/
  producer : Nat
  /-- Pool-scoped physical ownership. -/
  bank : Bank
  /-- Distinct eventual returns. -/
  capacity : Nat
  /-- Per-subscriber depth. -/
  queue : Nat
  /-- Per-subscriber outstanding samples. -/
  borrow : Nat
  /-- Per-publisher history slots. -/
  history : Nat
  /-- No further publications. -/
  frozen : Bool
  deriving DecidableEq

/-- Pool-level participant death: converts all credits held by `peer` to `.returning` without
freeing physical slots, and freezes further publications when `peer == pool.producer`. -/
def Pool.peerDied (pool : Pool) (peer : Nat) : Pool :=
  { pool with
    bank := Shared.peerDied pool.bank peer
    frozen := pool.frozen || peer == pool.producer }

/-- Reserve a fresh history credit before rotating the oldest retained sample.
A full bank preserves the old history. Eviction still owes a physical return. -/
def rotateHistory (s : Bank) (producer capacity depth : Nat) : Bank :=
  if depth == 0 || s.rows.length ≥ capacity then s else
  let history := s.rows.filter (fun x => x.1.peer == producer && x.2 == .history)
  let rows := if history.length < depth then s.rows else
    match history.getLast? with
    | none => s.rows
    | some row => s.rows.replace row (row.1,.returning)
  offerCredit {s with rows} producer capacity depth .history

/-- Admission occurs at the real mapped frame. Recipients are charged once per connection and
must be distinct from `pool.producer`. When `pool.history > 0`, `pool.history < pool.capacity`
and a free history slot are required before fanout so replay history never wedges or silently
stales; any active producer `.tx` transmit loan is transitioned to `.returning`. -/
def broadcast (pool : Pool) (producer : Nat) (r : Limits) (f : Frame)
    (peers : List (Nat × Mapping × Endian)) : Option Pool := do
  guard (!pool.frozen && producer == pool.producer && decide (peers.map Prod.fst).Nodup &&
    !peers.any (·.1 == pool.producer) &&
    (pool.history == 0 || (pool.history < pool.capacity && pool.bank.rows.length < pool.capacity)) &&
    sharedLayout r f (peers.map Prod.snd) && (checkedCheck r f).isNone &&
    peers.all fun (_,m,_) =>
      (checkedCheck r {f with headerBase := m.user, base := m.region}).isNone)
  let b0 := match pool.bank.rows.find? (fun x => x.1.peer == pool.producer && x.2 == .tx) with
    | some row => { pool.bank with rows := pool.bank.rows.replace row (row.1, .returning) }
    | none => pool.bank
  let b1 := rotateHistory b0 pool.producer pool.capacity pool.history
  let b2 := peers.foldl (fun b x => offerCredit b x.1 pool.capacity pool.queue .queued) b1
  return { pool with bank := b2 }

/-- Borrow and asynchronous release change state without returning a physical credit.
Freezing blocks new publications while allowing subscribers to borrow already-queued samples. -/
def transferCredit (pool : Pool) (owner : Nat) (k : Token) (release : Bool) : Option Pool := do
  let b := pool.bank
  let q ← b.rows.lookup k
  guard (k.pool == b.pool && owner == k.peer && q != .returning)
  if !release then
    guard (q == .queued &&
      (b.rows.filter (fun x => x.1.peer == owner && x.2 == .borrowed)).length < pool.borrow)
  let next := if release then Charge.returning else Charge.borrowed
  return {pool with bank := {b with rows := b.rows.replace (k,q) (k,next)}}

/-- A blocked waiter wakes only on actual progress or unregister. -/
def reserveStatus (pool : Pool) (size align grant : Nat) (waiting : Bool) :
    Option (Bool × Bool) :=
  if pool.frozen || size > grant || !alignmentOk align then none
  else if pool.bank.rows.length < pool.capacity then some (true,false)
  else some (false,waiting)

end UPProtocol.Transport.Iceoryx2.Shared
