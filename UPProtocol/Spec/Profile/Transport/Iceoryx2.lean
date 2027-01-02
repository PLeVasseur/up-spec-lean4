import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Transport.Iceoryx2
import UPProtocol.Spec.Transport.ZeroCopy
import UPProtocol.Spec.Wires.Native

/-!
# Profile iceoryx2 receive admission and linked transmit wipe-before-return

Owns the profile-layer iceoryx2 limits derivation (`profileLimits`), shared handle-to-limits
pairing (`checkLimitsForHandle`, `BoundChannel`), metadata admission (`physical`, `library`,
`receive`), codec-indexed metadata/token encoding witnesses (`tokenBytesValid`,
`MetadataEncodingWitness`), and the profile/codec-indexed linked transmit state with
grant-fixed layout geometry, direction and sender-minimum enforcement, mandatory bound
codec round-trip, full `L`-byte region retention, lossless atomic pool writer submission
(`publishTransmit`), and wipe-before-return on every unsent path (`returnUnsent`,
`PhysicalObservation`).

## Main definitions

`MetadataDecoder`, `profileLimits`, `minLayoutEnd`, `checkLimitsForHandle`, `BoundChannel`,
`physical`,
`library`, `Refusal`, `CheckedPull`, `receive`, `selfAdmission`, `TransmitPhase`,
`Tenure`, `MappedPool`, `authorized`, `TransmitState`, `PhysicalObservation`, `shortenTransmit`,
`linked`, `wipeUnsent`, `MappedPool.step`, `MappedPool.advance`,
`tokenBytesValid`, `MetadataEncodingWitness`, `SubmitPreflightError`, `SubmitOutcome`,
`grantTransmit`, `writeTransmit`, `writeTransmitWithWitness`, `publishTransmit`,
`returnUnsent`, `e03CheckedHandle`, `e03PrefixedDecoder`,
`ReleaseEvidence`, `nonBlank`, `ReleaseEvidence.recorded`, `profileClaim`,
`sampleToNativeFrame`, `ProtectedDeliveryOutcome`, `ProtectedReceiveResult`,
`classifyProtectedReport`, `admitSourceAccessProtected`, `receiveSourceAccessSample`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.Iceoryx2` for proofs of `uninitialized_cannot_publish`,
`published_consumes_writer`, `publish_linkDown_returns_slot_without_wipe`,
`publish_ackLost_withholds_until_drained`, `writeTransmit_rejects_wrong_format`,
`published_frame_self_admits`, `writeTransmit_rejects_bad_token_span`,
`grantTransmit_rejects_non_sender`, `writeTransmit_rejects_short_payload_under_floor`,
`writeTransmit_rejects_bad_codec_roundtrip`, `e03_r03_direction_floor_and_codec_regressions`,
`receive_rejects_mismatched_alignment`, `grant_fixes_layout_in_write`,
`unsent_return_wipes_region`, `tokens_indistinguishable_after_return`, `original_token_erased`,
`grant_excludes_occupied`, `write_reserves`, `publish_reserves`, `step_reserves`,
`profileClaim_requires_64bit`, `no_32bit_profile_claim`, `no_label_only_profile_claim` and
`limits_pass_not_profile_claim`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-checks.adoc`
  * `req~ssr-binding-iceoryx2-frame-checks~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc`
  * `req~ssr-binding-iceoryx2-checked-arithmetic~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/profile-pinning-and-exclusions.adoc`
  * `req~ssr-binding-iceoryx2-release-64-bit-abi~1`
  * `req~ssr-binding-iceoryx2-lockfile-recorded~1`
  * `req~ssr-binding-iceoryx2-patch-order-recorded~1`
  * `req~ssr-binding-iceoryx2-target-abi-recorded~1`
  * `req~ssr-binding-iceoryx2-no-32bit-claim~1`
  * `req~ssr-binding-iceoryx2-no-stock-label-claim~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-slots.adoc`
  * `req~ssr-binding-iceoryx2-metadata-record-exact~1`
  * `req~ssr-binding-iceoryx2-metadata-record-token-inside~1`
  * `req~ssr-binding-iceoryx2-frame-wipe~1`
  * `req~ssr-binding-iceoryx2-layout-fixed-at-loan~1`
  * `req~ssr-binding-iceoryx2-loan-nothing-else-writable~2`
  * `req~ssr-binding-iceoryx2-extents-stable~1`
  * `req~ssr-binding-iceoryx2-payload-length-fixed-at-loan~2`
  * `req~ssr-binding-iceoryx2-new-length-written~3`
  * `req~ssr-binding-iceoryx2-payload-shrink~1`
  * `req~ssr-binding-iceoryx2-required-extent-all~2`
  * `req~ssr-binding-iceoryx2-sent-untouched~1`
* `safety/requirements/up-rust/up-l1/wires/frame-metadata-contract.adoc`
  * `req~ssr-wire-metadata-format~1`
  * `req~ssr-wire-metadata-element-writes-format~1`
  * `req~ssr-wire-metadata-decode-format-only~1`
* `safety/requirements/up-rust/up-l1/wires/serialized/format-and-encoding.adoc`
  * `req~ssr-wire-smallest-encoding~2`
* `up-l1/bindings/iceoryx2.adoc`
  * `dsn~up-transport-iceoryx2-header-byte-order~1`
  * `dsn~up-transport-iceoryx2-frame-header-in-user-header~1`
  * `dsn~up-transport-iceoryx2-frame-metadata-in-byte-region~1`
  * `req~binding-iceoryx2-setup-infeasible~1`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-send-failure-slot-back~2`
  * `req~utransport-zerocopy-send-failure-no-early-regrant~1`
  * `req~utransport-zerocopy-loan-too-large~2`
  * `req~utransport-zerocopy-loan-no-free-slot~2`
* `up-l1/utransport-zerocopy/receive-and-teardown.adoc`
  * `req~utransport-zerocopy-unknown-route-grant-not-found~1`
  * `req~utransport-zerocopy-not-found-unknown-only~1`
* `up-l1/utransport-zerocopy/wire-formats-and-library-duties.adoc`
  * `req~sdk-lending-unknown-route-loan~1`
-/

namespace UPProtocol.Profile.Transport.Iceoryx2

open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes

/-- Selected wire metadata decoder bound to a route channel
(`req~ssr-wire-metadata-element-writes-format~1`,
`req~ssr-wire-metadata-decode-format-only~1`). -/
abbrev MetadataDecoder := Bytes → Option Metadata.Decoded

/-- Derive the mandatory profile receive/transmit limits: enclosing byte-region ceiling
`M + P + A - 1` and nonzero metadata length required (`m > 0`). -/
def profileLimits (r : Limits) : Limits :=
  { r with
    enclosingMax := some (r.metadata + r.payload + r.alignment - 1)
    metadataRequired := true }

/-- Check every setup sum before subtraction or narrowing. The address width, single
object displacement and implementation alignment limit describe different constraints. -/
def representable (r : Limits) : Bool :=
  let fits := fun n => decide (n < 2^64 ∧ n ≤ r.addressMax)
  let sum := r.metadata + r.payload
  fits r.metadata && fits r.payload && fits r.alignment && fits sum &&
    fits (sum + r.alignment) && fits (sum + r.alignment - 1) &&
    r.alignment ≤ r.alignmentMax && r.metadata ≤ r.objectMax && r.payload ≤ r.objectMax &&
    sum + r.alignment - 1 ≤ r.objectMax && 40 ≤ r.objectMax && fits 40

/-- Check non-null bases and strict non-overflowing one-past-MAX endpoints (`base + size ≤
addressMax`, matching Rust `checked_add` allocation bounds) for the 40-byte user header and
the entire byte region, including gap and tail. Header and region may be adjacent in either
order. -/
def mapped (r : Limits) (headerBase base len : Nat) : Bool :=
  0 < headerBase && headerBase % 8 == 0 && headerBase + 40 ≤ r.addressMax &&
    0 < base && len > 0 && len ≤ r.objectMax && base + len ≤ r.addressMax &&
    (headerBase + 40 ≤ base || base + len ≤ headerBase)

/-- Minimum one-past top address admitting both a non-null 8-byte-aligned 40-byte user header
and a non-null disjoint `len`-byte region in either order under strict `base + size ≤
addressMax`: header at `8` followed by region at `48` (`48 + len`), or region at `1` followed
by header at the next multiple of `8` at or above `1 + len` (`(len / 8 + 1) * 8 + 40`). -/
def minLayoutEnd (len : Nat) : Nat :=
  min (48 + len) ((len / 8 + 1) * 8 + 40)

/-- Shared setup pairing check tying iceoryx2 physical limits to an admitted route handle:
alignment must match `h.route.alignment` (and be a valid power of two `< 2^64`), payload
bound must match `h.route.maxBytes`, and metadata limit must be positive. Limits whose object
or alignment ceiling exceeds what their width allows (`Limits.coherent`, for example a width
narrowed by structure update) are refused with `.width` before representability, so no bound
channel can run `checkLayout` above the signed single-object cap. -/
def checkLimitsForHandle (r : Limits) (h : Handle) :
    Option UPProtocol.Transport.Iceoryx2.Failure :=
  if r.alignment != h.route.alignment || !alignmentOk r.alignment || r.alignment ≥ 2^64 then
    some .alignment
  else if r.payload != h.route.maxBytes || r.metadata == 0 then
    some .extent
  else if h.route.storage != .zeroCopy then some .extent
  else if !r.coherent || !representable r then some .width
  else if minLayoutEnd (r.metadata + r.payload + r.alignment - 1) > r.addressMax then some .extent
  else none

/-- Physical admission exports only metadata and a length under mandatory profile limits. -/
def physical (r : Limits) (f : Frame) :
    Except UPProtocol.Transport.Iceoryx2.Failure Metadata.Transfer :=
  match Iceoryx2.check (profileLimits r) f with
  | some why => .error why
  | none =>
    if !mapped r f.headerBase f.base f.region.length then .error .extent
    else
      let hdr := layout r.order f.headerBytes
      .ok ⟨f.region.take hdr.metadata.toNat, hdr.payload.toNat⟩

/-- The Library returns the first cause or admitted facts without seeing the payload. -/
def library (h : Handle) (decode : MetadataDecoder) (t : Metadata.Transfer) :=
  Metadata.admission h.route decode t

/-- Exactly one actor owns the first refusal. -/
inductive Refusal where
  /-- Delivery unavailable or not selected. No sample was inspected. -/
  | entry (code : UCode)
  /-- Binding's physical check (including limits-to-handle pairing mismatch). -/
  | binding (why : UPProtocol.Transport.Iceoryx2.Failure)
  /-- Element's metadata check. -/
  | element (why : Metadata.Failure)
  deriving DecidableEq

/-- Physical self-admission diagnostic for a writer. This does not obtain a sample,
check delivery selection or confer operational receiver authority. -/
def selfAdmission (r : Limits) (h : Handle) (decode : MetadataDecoder)
    (f : Frame) : Except Refusal Message :=
  match checkLimitsForHandle r h with
  | some why => .error (.binding why)
  | none =>
    match physical r f with
    | .error why => .error (.binding why)
    | .ok t =>
      let slice := fun _ : Unit =>
        (f.region.drop (layout r.order f.headerBytes).offset.toNat).take t.length
      (Metadata.view (library h decode t) slice).mapError Refusal.element

/-- Checked iceoryx2 channel binding an admitted `ProfileHandle` (carrying direction,
sender minimum, and neutral extents), matching physical limits, and the route's selected
metadata decoder `decode`. -/
structure BoundChannel where
  /-- Admitted profile route handle. -/
  profile : ProfileHandle
  /-- Receiver/transmitter physical limits. -/
  limits : Limits
  /-- Selected wire metadata decoder bound to this channel. -/
  decode : MetadataDecoder
  /-- Evidence that `limits` matches `profile.core`'s alignment, payload bound, and
  metadata rule. -/
  limitsMatched : checkLimitsForHandle limits profile.core = none

/-- Underlying neutral route handle of a `BoundChannel`. -/
def BoundChannel.handle (ch : BoundChannel) : Handle := ch.profile.core

/-- Construct a `BoundChannel` only when `limits` satisfies `checkLimitsForHandle` for the
admitted `ProfileHandle`. -/
def BoundChannel.bind (ph : ProfileHandle) (r : Limits) (decode : MetadataDecoder) :
    Except UPProtocol.Transport.Iceoryx2.Failure BoundChannel :=
  match hm : checkLimitsForHandle r ph.core with
  | some why => .error why
  | none => .ok ⟨ph, r, decode, hm⟩

/-- Evidence to acquire before pinning a cell or fetching a sample in ReturnBank.
The decoder, limits and admitted route are all projections of the very same channel. -/
structure CheckedPull where
  /-- Channel checked at setup. -/
  channel : BoundChannel
  /-- Storage, receiver direction, offered pull and selected pull all agree. -/
  allowed : channel.profile.receiveStatus .zeroCopy .pull = .ok

/-- Resolve the call-level error before inspecting any candidate. -/
def BoundChannel.checkPull (ch : BoundChannel) : Except UCode CheckedPull :=
  if ok : ch.profile.receiveStatus .zeroCopy .pull = .ok then .ok ⟨ch, ok⟩
  else .error (ch.profile.receiveStatus .zeroCopy .pull)

/-- A direct receive uses the evidence obtained before the pop. -/
def receive (entry : CheckedPull) (f : Frame) : Except Refusal Message :=
  let ch := entry.channel
  selfAdmission ch.limits ch.handle ch.decode f

/-- One-shot operational pull. Method denial precedes envelope or metadata inspection. -/
def BoundChannel.receive (ch : BoundChannel) (f : Frame) : Except Refusal Message :=
  match ch.checkPull with
  | .error code => .error (.entry code)
  | .ok entry => Iceoryx2.receive entry f

/-- Lifecycle phase of a linked iceoryx2 transmit grant. -/
inductive TransmitPhase where
  /-- Grant acquired with layout fixed; backing region not yet written by element. -/
  | granted
  /-- Header, exact metadata, optional token span, zero gap/tail and payload initialized. -/
  | initialized
  /-- Published into the shared pool with `.ok` and writer authority atomically consumed. -/
  | published
  /-- Submitted to `ZeroCopy.submit` which returned a non-`.ok` `UCode` (e.g. `.unavailable`
  on `linkDown`, `.unknown` on `ackLost`); writer authority is consumed and frame bytes
  remain untouched (`req~ssr-binding-iceoryx2-sent-untouched~1`). -/
  | submitFailed (code : UCode) (exposed : Bool)
  /-- Cleared while the writer still holds the slot. -/
  | wiped
  /-- Wiped to zero and returned unsent to the pool while write authority still held. -/
  | returnedWiped
  deriving DecidableEq, Repr

/-- Binding-owned geometry for a single physical tenure. The normalized limits include
the header byte order. Only the binding records the token span at initialization. -/
structure Tenure where
  private mk ::
  /-- Route, index and unbounded generation. -/
  key : Key
  /-- Normalized channel, including all ceilings. -/
  limits : Limits
  /-- First of the 40 header bytes. -/
  headerBase : Nat
  /-- First byte of the complete region. -/
  base : Nat
  /-- Includes the alignment gap and tail, even after shortening. -/
  regionLen : Nat
  /-- Metadata extent fixed at loan. -/
  metaLen : Nat
  /-- Initial payload displacement. -/
  payloadOffset : Nat
  /-- Original logical request. -/
  requested : Nat
  /-- Original writable capacity. -/
  capacity : Nat
  /-- Whether the element has initialized the frame. -/
  initialized : Bool
  /-- Offset and length of the recorded token, relative to the region. -/
  tokenSpan : Option (Nat × Nat)
  deriving DecidableEq

/-- Two half-open intervals may meet at an endpoint. -/
def apart (x n y m : Nat) : Bool := x + n ≤ y || y + m ≤ x

/-- Both complete intervals must be separate in every pairing. -/
def Tenure.separate (a b : Tenure) : Bool :=
  apart a.headerBase 40 b.headerBase 40 &&
    apart a.headerBase 40 b.base b.regionLen &&
    apart a.base a.regionLen b.headerBase 40 &&
    apart a.base a.regionLen b.base b.regionLen

/-- Only binding transitions construct a reservation table. -/
structure Reservations where
  private mk ::
  /-- At most one entry per cell. No token contents are copied here. -/
  entries : List Tenure

/-- The neutral ledger remains the authority for custody. The profile additionally
retains the backing of each live writer and publication through physical return. -/
structure MappedPool extends ZeroCopy.Pool where
  /-- Protected from public geometry updates on a transmit state. -/
  private reservations : Reservations

/-- A neutral projection suffices for custody observations. Re-entry from a neutral
pool has no reservations and therefore fails closed with any occupied cells. -/
instance : Coe MappedPool ZeroCopy.Pool := ⟨MappedPool.toPool⟩

instance : Coe ZeroCopy.Pool MappedPool := ⟨fun p => ⟨p, ⟨[]⟩⟩⟩

/-- Read the binding ledger independently of caller-editable cell fields. -/
def MappedPool.live (p : MappedPool) : List Tenure := p.reservations.entries

/-- A reservation remains occupied for either a writer or a shared publication. -/
def Tenure.occupied (a : Tenure) (q : ZeroCopy.Pool) : Bool :=
  a.key.route == q.bound.1.number && q.cells[a.key.index]?.any fun c =>
    c.generation == a.key.generation && c.owner != .free

private def MappedPool.retain (p : MappedPool) (q : ZeroCopy.Pool) : MappedPool :=
  ⟨q, ⟨p.live.filter (·.occupied q)⟩⟩

/-- Resolve the full key, never a bare slot number. -/
def MappedPool.record (p : MappedPool) (k : Key) : Option Tenure :=
  p.live.find? (·.key == k)

/-- Require coverage in the reverse direction as well. A live neutral cell without
a profile reservation cannot be assumed to occupy some other address. -/
def MappedPool.covered (p : MappedPool) : Bool :=
  p.live.all (·.occupied p.toPool) && p.cells.zipIdx.all fun (c, i) =>
    c.owner == .free || (p.record ⟨p.bound.1.number, i, c.generation⟩).isSome

/-- Recheck the entire active set before using an externally supplied pool. -/
def MappedPool.separated (p : MappedPool) : Bool :=
  let xs := p.live
  xs.all fun a => xs.all fun b => a.key.index == b.key.index || a.separate b

private def MappedPool.install (p : MappedPool) (q : ZeroCopy.Pool) (a : Tenure) :
    MappedPool :=
  ⟨q, ⟨a :: p.live.filter (·.key.index != a.key.index)⟩⟩

/-- Linked iceoryx2 transmit state indexed by the admitted `ProfileHandle` and selected
`MetadataDecoder`, fixing layout geometry at grant time, retaining the full `L`-byte region
through publication, and carrying codec round-trip proof evidence for `.initialized` states.
`grantAttrs` is proof-only grant provenance; accessible physical shared-memory state is
projected via `physicalObservation`. -/
structure TransmitState (ph : ProfileHandle) (decode : MetadataDecoder) where
  /-- Custody and original backing of every occupied cell. -/
  pool : MappedPool
  /-- Granted slot key. -/
  grantKey : Key
  /-- Proof-only attributes bound at grant time (with payload cleared; token cleared on
  unsent return). Not part of accessible physical storage (`physicalObservation`). -/
  grantAttrs : Message
  /-- Receiver-matching profile physical limits. -/
  limits : Limits
  /-- Mapped user header base. -/
  headerBase : Nat
  /-- Mapped byte region base. -/
  base : Nat
  /-- Fixed physical region length `L = M + P + A - 1`. -/
  regionLen : Nat
  /-- Metadata length fixed at grant time. -/
  metaLen : Nat
  /-- Aligned payload offset fixed at grant time. -/
  payloadOffset : Nat
  /-- Logical request made by the invoking Library. -/
  requested : Nat
  /-- Original physical capacity supplied by the actual writer. -/
  initialPayloadLen : Nat
  /-- Current physical capacity. Only a successful physical shortening can shrink it. -/
  currentPayloadLen : Nat
  /-- Recorded logical length. Absence and a present empty payload are different. -/
  recorded : Option Nat := none
  /-- Payload alignment fixed at grant time. -/
  alignment : Nat
  /-- Binding-written 40-byte header. -/
  headerBytes : Bytes
  /-- Exact metadata record bound to this transmit state. -/
  metadata : Option Metadata.Decoded := none
  /-- Optional byte span `[start, start + len)` of a sensitive request token in metadata. -/
  tokenSpan : Option (Nat × Nat) := none
  /-- Element initialized-extent fact (metadata + payload). -/
  elementInitialized : Bool := false
  /-- Binding initialized-extent fact (gap + tail). -/
  complementInitialized : Bool := false
  /-- Full `L`-byte physical contents of the granted region. -/
  region : Bytes
  /-- Constructed iceoryx2 frame covering all `L` bytes once fully initialized. -/
  frame : Option Frame := none
  /-- Current transmit phase. -/
  phase : TransmitPhase := .granted
  /-- Proof that any `.initialized` state carries metadata bytes decoding to `metadata`
  under the channel's bound `decode`. -/
  codecVerified : phase = .initialized →
    ∃ dec, metadata = some dec ∧ decode (region.take metaLen) = some dec

/-- Public fields are claims about the private record, never a source of authority. -/
def TransmitState.claim {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) : Tenure :=
  ⟨st.grantKey, st.limits, st.headerBase, st.base, st.regionLen, st.metaLen,
    st.payloadOffset, st.requested, st.initialPayloadLen, st.phase == .initialized,
    st.tokenSpan⟩

/-- Validate all public layout fields and the recorded span against this tenure. -/
def authorized {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) : Bool :=
  st.pool.covered && st.pool.separated && st.pool.record st.grantKey == some st.claim &&
    st.alignment == st.limits.alignment && st.region.length == st.regionLen &&
    st.metaLen ≤ st.regionLen && st.tokenSpan.all (fun s => s.1 + s.2 ≤ st.metaLen)

/-- Accessible physical storage observation of a transmit state, strictly excluding
proof-only logical attributes (`grantAttrs`). -/
structure PhysicalObservation where
  /-- Observable physical byte region in shared memory. -/
  region : Bytes
  /-- Recorded token byte span still exposed, if any. -/
  tokenSpan : Option (Nat × Nat)
  /-- Current lifecycle phase. -/
  phase : TransmitPhase
  deriving DecidableEq

/-- Project the accessible physical storage observation from a `TransmitState`. -/
def TransmitState.physicalObservation {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) : PhysicalObservation :=
  ⟨st.region, st.tokenSpan, st.phase⟩

/-- Pure RFC 3629 UTF-8 encoding of one Unicode scalar value (kernel-computable). -/
def charToUtf8 (c : Char) : Bytes :=
  let n := c.toNat
  if n < 0x80 then
    [UInt8.ofNat n]
  else if n < 0x800 then
    [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]
  else if n < 0x10000 then
    [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + (n / 64) % 64),
     UInt8.ofNat (0x80 + n % 64)]
  else
    [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + (n / 4096) % 64),
     UInt8.ofNat (0x80 + (n / 64) % 64), UInt8.ofNat (0x80 + n % 64)]

/-- Pure UTF-8 byte sequence of a request token string (kernel-computable). -/
def tokenUtf8 (s : String) : Bytes :=
  s.toList.flatMap charToUtf8

/-- Verify that `tokenSpan` genuinely locates the UTF-8 bytes of `decoded.attributes.token`
inside `metaBytes` (`req~ssr-binding-iceoryx2-metadata-record-token-inside~1`): when a
token string `tok` is present, `tokenSpan` must be `some (off, len)` with
`off + len ≤ metaBytes.length`, `len = (tokenUtf8 tok).length`, and the byte slice
`(metaBytes.drop off).take len` equal to `tokenUtf8 tok`. -/
def tokenBytesValid (decoded : Metadata.Decoded) (metaBytes : Bytes)
    (tokenSpan : Option (Nat × Nat)) : Bool :=
  match decoded.attributes.token, tokenSpan with
  | some tok, some (off, len) =>
    let tokBytes := tokenUtf8 tok
    off + len ≤ metaBytes.length &&
    len == tokBytes.length &&
    (metaBytes.drop off).take len == tokBytes
  | some _, none => false
  | none, some (off, len) => off + len ≤ metaBytes.length
  | none, none => true

/-- Codec-indexed metadata encoding witness tying a decoded metadata record, its encoded
byte extent, its optional sensitive token span, the route `r`, and the route's bound
metadata decoder `decode` together. Swapping codecs is rejected statically by the type. -/
structure MetadataEncodingWitness (r : Route) (decode : MetadataDecoder) where
  /-- Decoded metadata record. -/
  decoded : Metadata.Decoded
  /-- Encoded metadata bytes occupying `[0, metaLen)`. -/
  metaBytes : Bytes
  /-- Optional token byte span `[off, off + len)` inside `metaBytes`. -/
  tokenSpan : Option (Nat × Nat)
  /-- Decoder round-trip agreement under the bound `decode`:
  `decode metaBytes = some decoded`. -/
  decodesTo : decode metaBytes = some decoded
  /-- Fixed metadata format matches route (`req~ssr-wire-metadata-format~1`). -/
  formatOk : Metadata.formatMatches r decoded = true
  /-- Token byte-span content agreement inside `metaBytes`. -/
  tokenOk : tokenBytesValid decoded metaBytes tokenSpan = true

/-- Preflight failure preventing `publishTransmit` from invoking `ZeroCopy.submit`
(writer authority remains unchanged and unsent return/wipe remains possible). -/
inductive SubmitPreflightError where
  /-- Transmit state has not reached `.initialized` with both initialization facts. -/
  | notInitialized
  /-- Metadata, bound codec round-trip, send policy, or `L`-byte frame invalid, or the frame
  can no longer be linked to a live route because the pool was closed locally before hand-off
  (`linked`). -/
  | frameInvalid
  /-- Handle route, direction, or pool binding does not match this transmit grant. -/
  | routeMismatch
  deriving DecidableEq, Repr

/-- Complete lossless outcome of an executed iceoryx2 transmit submission, preserving the
exact `UCode`, exposure/pinning status, emitted `L`-byte frame, and successor state across
`.ok`, `.unavailable` (`linkDown`), `.unknown` (`ackLost`), and every other `UCode`. -/
structure SubmitOutcome (ph : ProfileHandle) (decode : MetadataDecoder) where
  /-- Status code returned by `ZeroCopy.submit`. -/
  code : UCode
  /-- Whether receiver tickets remain pinning this grant in `state.pool` (e.g. `.ok` with
  receivers or `.unknown` on `ackLost`), withholding re-grant until all leases and returns
  complete. -/
  exposed : Bool
  /-- Full `L`-byte frame handed to the binding (never wiped or written after submission). -/
  frame : Frame
  /-- Successor transmit state carrying the updated `ZeroCopy.Pool` and terminal phase. -/
  state : TransmitState ph decode

/-- Acquire a linked iceoryx2 transmit grant bound to an admitted `ProfileHandle` and
selected `decode`. The route is resolved first: a closed, unbound or non-Zero-Copy pool
fails with `.notFound` before every other check, whatever `requested` is
(`req~utransport-zerocopy-unknown-route-grant-not-found~1`,
`req~utransport-zerocopy-loan-too-large~2`, `req~sdk-lending-unknown-route-loan~1`).
Then rejects any non-sender route (`!ph.direction.hasSender`) with `.failedPrecondition`
before touching the pool, and fixes metadata length, payload offset, initial physical
extent, alignment, and the initial 40-byte header at grant time. A receive-only handle holds
no transmit authority, so its request never reaches the binding's slot contract: on a known
route it is this direction preflight whatever `requested` is, and only a sender-capable handle
meets the size rule (`INVALID_ARGUMENT` above the slot maximum), exactly as the neutral
`ZeroCopy.grant` does. -/
def grantTransmit (ph : ProfileHandle) (decode : MetadataDecoder) (p : MappedPool)
    (r : Limits) (headerBase base metaLen requested : Nat) (attrs : Message) :
    Except UCode (TransmitState ph decode) :=
  let h := ph.core
  let pr := profileLimits r
  if !ZeroCopy.routeKnown h p.toPool then
    .error .notFound
  else if !ph.direction.hasSender then
    .error .failedPrecondition
  else if (checkLimitsForHandle pr h).isSome then
    .error .invalidArgument
  else if !mapped pr headerBase base (pr.metadata + pr.payload + pr.alignment - 1) then
    .error .invalidArgument
  else if metaLen == 0 || metaLen > pr.metadata || requested > pr.payload ||
      (h.route.fixed && (attrs.encoding.isNone || attrs.payload == some []) && requested != 0) then
    .error .invalidArgument
  else
    let a := pr.alignment
    let gap := (a - (base + metaLen) % a) % a
    let payloadOffset := metaLen + gap
    let regionLen := pr.metadata + pr.payload + a - 1
    if payloadOffset ≥ 2^64 || requested ≥ 2^64 || payloadOffset + pr.payload > regionLen then
      .error .invalidArgument
    else
      let hdrLayout : Layout :=
        ⟨UInt64.ofNat metaLen, UInt64.ofNat payloadOffset,
         UInt64.ofNat requested, UInt64.ofNat a⟩
      if (checkLayout pr base regionLen hdrLayout).isSome then
        .error .invalidArgument
      else if p.bound == (h.route, h.capability) && !ZeroCopy.consistent h p.toPool then
        .error .failedPrecondition
      else if !p.covered then .error .failedPrecondition
      else match ZeroCopy.grant h p.toPool requested attrs with
        | .error e => .error e
        | .ok (k, p') =>
          match ZeroCopy.lookup h p' k with
          | some (.writer w) =>
            let a₀ : Tenure := ⟨k, pr, headerBase, base, regionLen, metaLen,
              payloadOffset, requested, w.extent, false, none⟩
            let next := p.install p' a₀
            if !next.separated || !next.covered then .error .failedPrecondition
            else .ok {
              pool := next
              grantKey := k
              grantAttrs := { attrs with payload := none }
              limits := pr
              headerBase := headerBase
              base := base
              regionLen := regionLen
              metaLen := metaLen
              payloadOffset := payloadOffset
              requested := requested
              initialPayloadLen := w.extent
              currentPayloadLen := w.extent
              alignment := a
              headerBytes := Iceoryx2.header pr.order hdrLayout
              region := List.replicate regionLen 0
              phase := .granted
              codecVerified := fun hc => by cases hc }
          | _ => .error .failedPrecondition

/-- Acquire a linked iceoryx2 transmit grant from a checked `BoundChannel`. -/
def BoundChannel.grantTransmit (ch : BoundChannel) (p : MappedPool)
    (headerBase base metaLen requested : Nat) (attrs : Message) :
    Except UCode (TransmitState ch.profile ch.decode) :=
  Iceoryx2.grantTransmit ch.profile ch.decode p ch.limits headerBase base metaLen
    requested attrs

/-- Check the ledger before using a writer. Consistency requires a shared cell at the
matching generation for every queued, held or pending ticket, excluding the writer index. -/
def grantMatches {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (w : ZeroCopy.Slot) : Bool :=
  ZeroCopy.consistent ph.core st.pool.toPool && authorized st &&
    mapped st.limits st.headerBase st.base st.regionLen &&
    st.requested == w.requested && st.initialPayloadLen == ph.core.route.maxBytes &&
    st.currentPayloadLen == w.extent && ZeroCopy.exactSize ph.core.route w &&
    (!ph.core.route.fixed || st.currentPayloadLen == st.initialPayloadLen) &&
    w.sample.consumed.isEmpty && w.sample.owned == some w.extent

/-- Element-directed physical shortening of a live grant, before initialization.
The neutral writer zeroes surrendered bytes. Neither layout nor request changes. -/
def shortenTransmit {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (n : Nat) : Option (TransmitState ph decode) := do
  guard (st.phase == .granted && ph.direction.hasSender)
  let some (.writer w) := ZeroCopy.lookup ph.core st.pool.toPool st.grantKey | none
  guard (grantMatches st w && ph.core.route.effectiveExtents.admits ph.core.route.maxBytes n)
  let p ← ZeroCopy.edit ph.core st.pool.toPool st.grantKey (.shortenTo n)
  return { st with pool := { st.pool with toPool := p }, currentPayloadLen := n }

/-- Shortening is available only on a matching channel. -/
def BoundChannel.shortenTransmit (ch : BoundChannel) (st : TransmitState ch.profile ch.decode)
    (n : Nat) : Option (TransmitState ch.profile ch.decode) :=
  if st.limits = profileLimits ch.limits then Iceoryx2.shortenTransmit st n else none

/-- Presence and payload-length guard shared by `writeTransmit` across present and absent
payload frames. -/
def payloadPresentOk (r : Route) (requested curLen : Nat) (present : Option Bool)
    (payloadBytes : Bytes) : Bool :=
  match present with
  | some false => payloadBytes.isEmpty && (!r.fixed || requested == 0)
  | some true =>
    decide (payloadBytes.length ≤ curLen) &&
    (!r.fixed || payloadBytes.length == requested)
  | none => false

/-- Write the exact metadata record into the granted `L`-byte region, mandatorily verifying:
* `ph.direction.hasSender`,
* fixed `decoded.format` and bound `ph.senderMin` via `Metadata.checkDecodedFor`,
* exact token byte-span content via `tokenBytesValid`,
* an actual round-trip under the state's bound metadata decoder (`decode metaBytes = some decoded`),
* materialized send-side acceptance via `ph.acceptsSend`,
* zero gap, payload, zero tail, iceoryx2 layout checks, and `ZeroCopy.edit` provenance.
Unchecked or swapped codec evidence cannot produce an `.initialized` state. -/
def writeTransmit {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (decoded : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tokenSpan : Option (Nat × Nat)) :
    Option (TransmitState ph decode) :=
  let h := ph.core
  if !ph.direction.hasSender then none
  else if st.phase != .granted then none
  else if !(st.grantKey.route == h.route.number &&
      st.pool.bound == (h.route, h.capability)) then none
  else if hML : metaBytes.length = st.metaLen then
    if decoded.attributes != st.grantAttrs then none
    else if !tokenBytesValid decoded metaBytes tokenSpan then none
    else if hDec : decode metaBytes = some decoded then
      if !(Metadata.checkDecodedFor .sendOnly h.route decoded payloadBytes.length
            ph.senderMin).isOk then none
      else
        let materialized : Message :=
          { decoded.attributes with
            payload := if decoded.present == some true then some payloadBytes else none }
        if !ph.acceptsSend materialized then none
        else if !payloadPresentOk h.route st.requested st.currentPayloadLen
            decoded.present payloadBytes then none
        else if !(ZeroCopy.lookup h st.pool.toPool st.grantKey).any (fun
            | .writer w => grantMatches st w
            | _ => false) then none
        else
            let gapLen := st.payloadOffset - st.metaLen
            let tailLen := st.regionLen - (st.payloadOffset + payloadBytes.length)
            let hdrLayout : Layout :=
              ⟨UInt64.ofNat st.metaLen, UInt64.ofNat st.payloadOffset,
               UInt64.ofNat payloadBytes.length, UInt64.ofNat st.alignment⟩
            let hdrBytes := Iceoryx2.header st.limits.order hdrLayout
            let fullRegion :=
              metaBytes ++ List.replicate gapLen 0 ++ payloadBytes ++
                List.replicate tailLen 0
            if fullRegion.length != st.regionLen then none
            else
              let f : Frame :=
                { headerBase := st.headerBase, headerBytes := hdrBytes,
                  base := st.base, region := fullRegion }
              if (Iceoryx2.check st.limits f).isSome then none
              else
                let edited : Option ZeroCopy.Pool :=
                  match decoded.present with
                  | some true => do
                    let p1 ← ZeroCopy.edit h st.pool.toPool st.grantKey (.write payloadBytes)
                    let p2 ← ZeroCopy.edit h p1 st.grantKey .initializeTail
                    let p3 ← ZeroCopy.edit h p2 st.grantKey (.length (some payloadBytes.length))
                    ZeroCopy.edit h p3 st.grantKey (.fill h.capability.complement)
                  | some false => do
                    let p1 ← ZeroCopy.edit h st.pool.toPool st.grantKey .initializeTail
                    let p2 ← ZeroCopy.edit h p1 st.grantKey (.length none)
                    ZeroCopy.edit h p2 st.grantKey (.fill h.capability.complement)
                  | none => none
                match edited with
                | none => none
                | some p4 =>
                  some { st with
                    pool := st.pool.install p4 { st.claim with initialized := true, tokenSpan }
                    metadata := some decoded
                    tokenSpan := tokenSpan
                    recorded := decoded.present.bind fun b =>
                      if b then some payloadBytes.length else none
                    headerBytes := hdrBytes
                    elementInitialized := true
                    complementInitialized := true
                    region := fullRegion
                    frame := some f
                    phase := .initialized
                    codecVerified := fun _ => by
                      refine ⟨decoded, rfl, ?_⟩
                      have hTake : fullRegion.take st.metaLen = metaBytes := by
                        dsimp only [fullRegion]
                        rw [List.append_assoc, List.append_assoc, List.take_left' hML]
                      rw [hTake]
                      exact hDec }
    else none
  else none

/-- Write transmit storage using a codec-indexed `MetadataEncodingWitness` proving decoder
round-trip under the state's exact bound `decode`, fixed route format, and token byte-span
agreement. -/
def writeTransmitWithWitness {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (w : MetadataEncodingWitness ph.core.route decode)
    (payloadBytes : Bytes) : Option (TransmitState ph decode) :=
  writeTransmit st w.decoded w.metaBytes payloadBytes w.tokenSpan

/-- Write through a checked `BoundChannel`. -/
def BoundChannel.writeTransmit (ch : BoundChannel)
    (st : TransmitState ch.profile ch.decode) (decoded : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tokenSpan : Option (Nat × Nat)) :
    Option (TransmitState ch.profile ch.decode) :=
  if st.limits = profileLimits ch.limits then
    Iceoryx2.writeTransmit st decoded metaBytes payloadBytes tokenSpan
  else none

/-- Write through a checked `BoundChannel` using its codec-indexed encoding witness. -/
def BoundChannel.writeTransmitWithWitness (ch : BoundChannel)
    (st : TransmitState ch.profile ch.decode)
    (w : MetadataEncodingWitness ch.profile.core.route ch.decode)
    (payloadBytes : Bytes) : Option (TransmitState ch.profile ch.decode) :=
  if st.limits = profileLimits ch.limits then
    Iceoryx2.writeTransmitWithWitness st w payloadBytes
  else none

/-- The message that the submitted frame would expose after metadata admission. -/
def frameMessage {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (d : Metadata.Decoded) : Message :=
  { d.attributes with payload := d.attributes.encoding.map fun _ =>
      (st.region.drop st.payloadOffset).take (st.recorded.getD 0) }

/-- The actual writer must be ready at the same generation and materialize exactly the
message in the physical frame. An absent target also has a fixed request of zero. -/
def writerAgreement {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (msg : Message) : Bool :=
  match ZeroCopy.lookup ph.core st.pool.toPool st.grantKey with
  | some (.writer w) =>
    grantMatches st w && w.length == st.recorded &&
      st.recorded == msg.payload.map List.length &&
      (!ph.core.route.fixed || st.requested == st.recorded.getD 0) &&
      (ph.core.route.wire == .serialized || msg.payload.isNone || w.nativeWritten) &&
      ready ph.core.route (ZeroCopy.physical w) .send && ZeroCopy.materialize w == msg
  | _ => false

/-- Validate the complete grant geometry independently of the logical payload slice.
Reconstruct the exact header, padding and tail so public record edits cannot substitute
a different header or leak unused bytes. -/
def layoutAgreement {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (f : Frame) : Bool :=
  let a := st.limits.alignment
  let gap := (a - (st.base + st.metaLen) % a) % a
  let n := st.recorded.getD 0
  let hdr : Layout := ⟨UInt64.ofNat st.metaLen, UInt64.ofNat st.payloadOffset,
    UInt64.ofNat n, UInt64.ofNat a⟩
  st.limits == profileLimits st.limits && st.alignment == a &&
    st.regionLen == st.limits.metadata + st.limits.payload + a - 1 &&
    st.metaLen ≤ st.limits.metadata && st.payloadOffset == st.metaLen + gap &&
    st.payloadOffset + st.initialPayloadLen ≤ st.regionLen &&
    f.headerBase == st.headerBase && f.base == st.base &&
    f.headerBytes == st.headerBytes && st.headerBytes == Iceoryx2.header st.limits.order hdr &&
    ((st.region.drop st.metaLen).take gap).all (· == 0) &&
    (st.region.drop (st.payloadOffset + n)).all (· == 0)

/-- Executable preflight for arbitrary public states. The route is still live: a pool closed
locally before hand-off links nothing, because the binding would return the slot unwiped
(`req~ssr-binding-iceoryx2-frame-wipe~1`). The physical transfer, actual writer, recorded
length, and sender validation all refer to the same bytes. -/
abbrev linked {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (d : Metadata.Decoded) (f : Frame) : Prop :=
  st.pool.toPool.port.closed = false ∧
  checkLimitsForHandle st.limits ph.core = none ∧
  layoutAgreement st f = true ∧
  (physical st.limits f).toOption = some ⟨st.region.take st.metaLen, st.recorded.getD 0⟩ ∧
  (layout st.limits.order f.headerBytes).offset.toNat = st.payloadOffset ∧
  d.attributes = st.grantAttrs ∧
  tokenBytesValid d (st.region.take st.metaLen) st.tokenSpan = true ∧
  (Metadata.checkDecodedFor .sendOnly ph.core.route d (st.recorded.getD 0)
    ph.senderMin).isOk = true ∧
  ph.acceptsSend (frameMessage st d) = true ∧
  writerAgreement st (frameMessage st d) = true

/-- Publish from a fully initialized profile/codec-indexed transmit state, strictly
separating preflight failure (`.error SubmitPreflightError`) from every executed
`ZeroCopy.submit` outcome (`.ok SubmitOutcome`). Enforces `ph.direction.hasSender`, bound
codec round-trip on `st.region.take st.metaLen`, `Metadata.checkDecodedFor` with
`ph.senderMin`, and `ph.acceptsSend` on the materialized message. Atomically consumes the
pool writer slot and preserves `code`, `exposed` pinning state, full `L`-byte `frame`
(never wiped after submission per `req~ssr-binding-iceoryx2-sent-untouched~1`), and
successor `pool` across `.ok`, `.unavailable` (`linkDown`), `.unknown` (`ackLost`), and
any other `UCode`. A locally closed pool fails `linked` and is the preflight refusal
`.frameInvalid`: the neutral `ZeroCopy.submit` would give the slot back without any wipe, so it
is never invoked there and the still-held writer leaves only through the wiping `returnUnsent`
(`req~ssr-binding-iceoryx2-frame-wipe~1`). -/
def publishTransmit {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (event := Signal.normal) :
    Except SubmitPreflightError (SubmitOutcome ph decode) :=
  let h := ph.core
  if !(st.phase == .initialized && st.elementInitialized && st.complementInitialized) then
    .error .notInitialized
  else if !ph.direction.hasSender then
    .error .routeMismatch
  else if !(st.grantKey.route == h.route.number &&
      st.pool.bound == (h.route, h.capability)) then
    .error .routeMismatch
  else match st.metadata, st.frame with
    | some dec, some f =>
      if !(f.region == st.region && f.region.length == st.regionLen) then
        .error .frameInvalid
      else if decode (st.region.take st.metaLen) != some dec then
        .error .frameInvalid
      else if ¬ linked st dec f then .error .frameInvalid
      else
        let (code, p') := ZeroCopy.submit h st.pool.toPool st.grantKey h.route.number event
        let exposed := p'.port.tickets.any (·.key == st.grantKey)
        let nextPhase := if code == .ok then .published else .submitFailed code exposed
        have hNotInit : nextPhase ≠ TransmitPhase.initialized := by
          dsimp only [nextPhase]
          split <;> intro hc <;> cases hc
        .ok {
          code := code
          exposed := exposed
          frame := f
          state := { st with
            pool := st.pool.retain p'
            phase := nextPhase
            codecVerified := fun hc => absurd hc hNotInit }
        }
    | _, _ => .error .frameInvalid

/-- Publish through a checked `BoundChannel`. -/
def BoundChannel.publishTransmit (ch : BoundChannel)
    (st : TransmitState ch.profile ch.decode) (event := Signal.normal) :
    Except SubmitPreflightError (SubmitOutcome ch.profile ch.decode) :=
  if st.limits = profileLimits ch.limits then Iceoryx2.publishTransmit st event
  else .error .routeMismatch

/-- Custody check for a state that was already wiped and still holds its slot. The wipe cleared
initialization and the token span from the public claim, so every other layout field is compared
with the binding's private record, the public region must already be the zeroed original backing,
and the writer facts are those `grantMatches` requires. The record's own token range stays inside
its metadata extent. -/
def wipedMatches {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) (a : Tenure) (w : ZeroCopy.Slot) : Bool :=
  ZeroCopy.consistent ph.core st.pool.toPool && st.pool.covered && st.pool.separated &&
    { st.claim with initialized := a.initialized, tokenSpan := a.tokenSpan } == a &&
    st.alignment == st.limits.alignment && a.metaLen ≤ a.regionLen &&
    a.tokenSpan.all (fun s => s.1 + s.2 ≤ a.metaLen) &&
    st.region == List.replicate a.regionLen 0 && st.tokenSpan.isNone &&
    st.grantAttrs.token.isNone &&
    mapped st.limits st.headerBase st.base st.regionLen &&
    st.requested == w.requested && st.initialPayloadLen == ph.core.route.maxBytes &&
    st.currentPayloadLen == w.extent && ZeroCopy.exactSize ph.core.route w &&
    (!ph.core.route.fixed || st.currentPayloadLen == st.initialPayloadLen) &&
    w.sample.consumed.isEmpty && w.sample.owned == some w.extent

/-- Clear the entire original backing under exclusive custody. This intermediate
state still owns the slot and cannot be used to write or submit. The wipe is idempotent: a
`.wiped` state whose slot is still held passes `wipedMatches` and is wiped again from the
binding's own record, so `returnUnsent` always has a way out of `.wiped` and a wiped slot is
never stranded (`req~ssr-binding-iceoryx2-frame-wipe~1`,
`req~sdk-lending-encode-failure-loan-released~1`). -/
def wipeUnsent {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) : Option (TransmitState ph decode) :=
  if !(st.phase == .granted || st.phase == .initialized || st.phase == .wiped) then none
  else match st.pool.record st.grantKey, ZeroCopy.lookup ph.core st.pool.toPool st.grantKey with
    | some a, some (.writer w) =>
      if !(if st.phase == .wiped then wipedMatches st a w else grantMatches st w) then none
      else some { st with
        base := a.base
        grantAttrs := { st.grantAttrs with token := none }
        metadata := none
        tokenSpan := none
        elementInitialized := false
        complementInitialized := false
        region := List.replicate a.regionLen 0
        frame := none
        phase := .wiped
        codecVerified := fun hc => nomatch hc }
    | _, _ => none

/-- Only a successful full wipe can feed the physical return. No submitted state
can take this path, including a failed send or lost acknowledgement. A state that was already
wiped is wiped again and returned, so the public `wipeUnsent` leaves no unreturnable slot. -/
def returnUnsent {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) : Option (TransmitState ph decode) :=
  match wipeUnsent st with
  | none => none
  | some clean =>
    match ZeroCopy.giveBack ph.core clean.pool.toPool clean.grantKey with
    | none => none
    | some q => some { clean with
        pool := clean.pool.retain q
        phase := .returnedWiped
        codecVerified := fun hc => by cases hc }

/-- Return an unsent grant through a checked `BoundChannel`. -/
def BoundChannel.returnUnsent (ch : BoundChannel)
    (st : TransmitState ch.profile ch.decode) : Option (TransmitState ch.profile ch.decode) :=
  if st.limits = profileLimits ch.limits then Iceoryx2.returnUnsent st else none

/-- Checked E03 Zero-Copy serialized request route fixture (`number = 11`, `maxBytes = 32`,
`alignment = 8`, `fixed = true`) supplied for downstream examples and regression tests. -/
def e03Route : Route :=
  { number := 11
    source := ⟨"ecu1", 0x100, 1, 1, 0⟩
    sink := some ⟨"ecu2", 0x200, 1, 1, 1⟩
    storage := .zeroCopy
    wire := .serialized
    encoding := 1
    maxBytes := 32
    alignment := 8
    fixed := true
    zeroLength := true }

/-- Checked E03 Zero-Copy capability fixture. -/
def e03Cap : Capability :=
  { storage := .zeroCopy
    maxBytes := 64
    alignment := 16
    zeroLength := true
    backingBytes := 1024 }

/-- Checked E03 iceoryx2 limits matching `e03Route`. -/
def e03Limits : Limits :=
  { order := .littleEndian, alignment := 8, metadata := 16, payload := 32 }

/-- Checked E03 request message carrying sensitive token `"abc"` and 2-byte payload. -/
def e03RequestMsg : Message :=
  { id := ⟨0x03E87000, 0x8000000000000001⟩
    source := e03Route.source
    sink := e03Route.sink
    kind := .request
    ttl := some 1000
    priority := .cs4
    token := some "abc"
    encoding := some 1
    payload := some [9, 8] }

/-- Checked E03 decoded metadata record matching `e03RequestMsg`. -/
def e03Decoded : Metadata.Decoded :=
  { format := 0, attributes := { e03RequestMsg with payload := none }, present := some true }

/-- Checked E03 `ProfileHandle` constructor parameterized by direction and optional
`senderMin`. -/
def e03CheckedHandle (dir : Direction) (senderMin : Option Nat := none) :
    Option ProfileHandle :=
  admitProfileRoute dir e03Route e03Cap senderMin

/-- Checked E03 prefix-framed metadata decoder requiring format tag `0x00` followed by
UTF-8 `"abc"` (`[0, 97, 98, 99]`), rejecting unprefixed `[97, 98, 99]`. -/
def e03PrefixedDecoder : MetadataDecoder :=
  fun bs => if bs == [0, 0x61, 0x62, 0x63] then some e03Decoded else none

/-- Evidence for an iceoryx2 profile claim. The caller copies the target pointer width
from the installation's `TargetLayout` into `abiBits`. Agreement with that layout is an
external premise. `profileClaim` checks the supplied width and limits. -/
structure ReleaseEvidence where
  /-- Pointer width in bits of the target ABI on which every iceoryx2 crate is built
  (`req~ssr-binding-iceoryx2-target-abi-recorded~1`). -/
  abiBits : Nat
  /-- Release label the build carries, such as `0.11.0`. A label is never evidence by
  itself. -/
  label : String
  /-- Exact lockfile recorded in the qualification record, if any
  (`req~ssr-binding-iceoryx2-lockfile-recorded~1`). -/
  lockfile : Option String := none
  /-- Exact patch application order recorded in the qualification record, if any. An
  unpatched build records `some []` (`req~ssr-binding-iceoryx2-patch-order-recorded~1`). -/
  patchOrder : Option (List String) := none
  deriving DecidableEq, Repr

/-- A recorded identifier names something: it has at least one non-whitespace character.
Stated over the character list so that the kernel can evaluate it. -/
def nonBlank (s : String) : Bool := s.toList.any (fun c => !c.isWhitespace)

/-- The qualification record names its build: a non-blank release label, a recorded non-blank
lockfile identity (`req~ssr-binding-iceoryx2-lockfile-recorded~1`), and a recorded patch order
whose every entry is a non-blank patch name (`req~ssr-binding-iceoryx2-patch-order-recorded~1`).
An unpatched build records the empty order `some []`. -/
def ReleaseEvidence.recorded (e : ReleaseEvidence) : Bool :=
  nonBlank e.label && e.lockfile.any nonBlank && e.patchOrder.any (·.all nonBlank)

/-- The iceoryx2 profile can be claimed for a build only on a 64-bit target ABI, with its
exact lockfile and patch order recorded under non-blank names (`ReleaseEvidence.recorded`), and
with physical limits whose address ceiling is that ABI's, whose pointer arithmetic is signed
(the Rust `isize::MAX = 2^63 - 1` single-object cap), whose ceilings are coherent with that
width, and which pass `checkLimitsForHandle` (`req~ssr-binding-iceoryx2-release-64-bit-abi~1`,
`req~ssr-binding-iceoryx2-no-32bit-claim~1`,
`req~ssr-binding-iceoryx2-no-stock-label-claim~1`). The pairing check stays pure
arithmetic: a layout that passes it at any address width does not by itself stand for the
claim. -/
def profileClaim (e : ReleaseEvidence) (r : Limits) (h : Handle) : Bool :=
  e.abiBits == 64 && e.label == "0.11.0" && e.recorded &&
    r.addressMax == 2^64 - 1 && r.signedDisplacements &&
    r.coherent && (checkLimitsForHandle r h).isNone

/-- Transfer the exact neutral receiver transition on a covered pool. Profile writers use the
checked transmit operations, so a raw writer event (`grant`, `edit`, `send`, `giveBack`) is inert
here and cannot bypass a wipe or admission (`req~ssr-binding-iceoryx2-frame-wipe~1`). An empty
placement ledger gets no shortcut: it obeys the same coverage gate and the same event allowlist
as a populated one, so a pool with an occupied cell and no reservation fails closed. -/
def MappedPool.step (h : Handle) (p : MappedPool) (e : ZeroCopy.Event) : MappedPool :=
  if !p.covered then p
  else match e with
    | .receive .. | .drop .. | .complete .. | .control .. | .returned =>
      p.retain (ZeroCopy.step h p.toPool e)
    | _ => p

/-- Receiver transition with the neutral ledger commit checks. -/
def MappedPool.advance (h : Handle) (p : MappedPool) (e : ZeroCopy.Event) : MappedPool :=
  let q := MappedPool.step h p e
  if ZeroCopy.consistent h q.toPool && ZeroCopy.evolves p.toPool q.toPool then q else p

/-- In this profile, receiver steps keep the placement ledger. -/
scoped notation "ZeroCopy.step" => MappedPool.step

/-- In this profile, committed receiver steps keep the placement ledger. -/
scoped notation "ZeroCopy.advance" => MappedPool.advance

/-! ### Checked `iceoryx2` SHM sample projection to `UPProtocol.Wires.Native.Frame` and
protected `SourceAccess` admission -/

/-- Convert transport `List UInt8` bytes to `UPProtocol.Wires.Bytes` (`List (BitVec 8)`),
preserving byte count and bit values verbatim. -/
def toWireBytes (bs : Bytes) : UPProtocol.Wires.Bytes :=
  bs.map UInt8.toBitVec

/-- Total checked projection from an `iceoryx2` shared-memory sample (`ShmSample`) to a
`UPProtocol.Wires.Native.Frame`. Validates the sample through neutral `projectSample` under
mandatory `profileLimits r` (Checks 0..7, coherent limits, nonzero metadata `m > 0`, enclosing
region ceiling `M + P + A - 1`, strict non-overflowing one-past-MAX header and region bounds
`headerBase + 40 ≤ addressMax` and `base + size ≤ addressMax`, header/region disjointness,
matching alignment, and `payloadLen ≤ initialized ≤ extent`), constructs the checked
`MetadataSource.acquired` witness over the enclosing region, and sets
`exclusive := s.access.directBorrowAllowed` (always `false` on `.sourceAccess` so direct
views are refused). -/
def sampleToNativeFrame (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer) :
    Except UPProtocol.Transport.Iceoryx2.Failure UPProtocol.Wires.Native.Frame :=
  match projectSample (profileLimits r) s with
  | .error why => .error why
  | .ok proj =>
    let ctrlSpan : UPProtocol.Wires.Native.Span := ⟨0, 0⟩
    let metaSpan : UPProtocol.Wires.Native.Span := ⟨0, proj.metadataLen⟩
    match UPProtocol.Wires.Native.acquireRecords proj.enclosing ctrlSpan metaSpan true true with
    | none => .error .extent
    | some records =>
      .ok {
        packet := ⟨toWireBytes proj.payloadBytes, sender, status, encoding, proj.present⟩
        base := proj.payloadBase
        capacity := proj.capacity
        writer := writer
        generation := proj.generation
        initialized := proj.initialized
        exclusive := proj.exclusive
        records := records
      }

/-- Observable result of protected `SourceAccess` copy-out admission on a projected
`Native.Frame`: either a verified protected Value delivery carrying its private copied image,
a verified header-only protected reply carrying no Value image, or a refusal with zero delivery
naming its `SourceAccessRefusal` cause. -/
inductive ProtectedDeliveryOutcome where
  /-- Verified protected Value delivery (`shape.value = true`) carrying the single private
  copied snapshot. -/
  | delivered (shape : UPProtocol.Wires.Native.Shape) (image : Bytes)
  /-- Verified header-only protected reply (`shape.value = false`, e.g., `failed`,
  `finalControl`, or `advisoryControl`) carrying no Value image. -/
  | headerOnly (shape : UPProtocol.Wires.Native.Shape)
  /-- Refused before delivery (zero delivery), naming the `SourceAccessRefusal` cause and any
  underlying `Native.Refusal`. -/
  | refused (cause : SourceAccessRefusal) (wireRefusal : Option UPProtocol.Wires.Native.Refusal)
  deriving DecidableEq, Repr

/-- Complete result of protected `SourceAccess` admission: the observable delivery outcome
paired with the canonical `UPProtocol.Wires.Native.Report` when canonical admission produced
one, preserving replay receipts (`report.update`), client state updates (`report.client`),
refusal charges (`report.charge`), and gate traces (`report.gates`). -/
structure ProtectedReceiveResult where
  /-- Observable Value delivery, header-only reply, or zero-delivery refusal. -/
  outcome : ProtectedDeliveryOutcome
  /-- Canonical `Native.Report` carrying replay receipts, client updates, and charges
  (`none` on `.plain` routes or when a torn/mismatched copy prevented wire judgment). -/
  report : Option UPProtocol.Wires.Native.Report

/-- Classify a `Native.Report` returned by canonical `UPProtocol.Wires.Native.assess` on a
copied private snapshot: only a verified Value shape (`shape.value = true`) delivers
`snapshot`; a verified header-only reply (`shape.value = false`) resolves as `.headerOnly shape`
with no image; E2E corruption (`.wire .corrupt`) maps to `.invalidE2eIntegrity`; all other
canonical refusals preserve their underlying `Native.Refusal`. -/
def classifyProtectedReport (snapshot : Bytes) (rep : UPProtocol.Wires.Native.Report) :
    ProtectedDeliveryOutcome :=
  match rep.outcome with
  | .ok shape => if shape.value then .delivered shape snapshot else .headerOnly shape
  | .error (.wire .corrupt) => .refused .invalidE2eIntegrity (some (.wire .corrupt))
  | .error why => .refused .wireRefused (some why)

/-- Protected `SourceAccess` delivery admission on a projected `Native.Frame`.
Admission order:
1. Plain (`.plain`) routes are refused first with `.unprotectedRoute` (`none`) regardless of
   copy outcome, before inspecting the copy snapshot.
2. Protected routes delegate all admission authority to canonical `UPProtocol.Wires.Native.assess`
   with `(now, operation)` and the call tie in `Mode.reply` preserved.
3. On a `.torn` copy-out or a missing/length-mismatched snapshot (`!nf.packet.present` or
   `snapshot.length ≠ nf.packet.bytes.length`), no valid private image exists: if canonical
   pre-copy admission (`correlate`, `screen`, `precopy`) already refused the frame
   (`pre.admission.isNone`), that canonical pre-copy refusal and report are preserved; if
   pre-copy admission passed (`pre.admission.isSome`), the arrival resolves with
   `.invalidE2eIntegrity` (`.wire .corrupt`) and zero delivery without consulting payload bytes.
4. On an intact `.copied snapshot` matching the present projected extent, canonical
   `Native.assess` judges `{ nf with packet := { nf.packet with bytes := toWireBytes snapshot } }`,
   delivering `snapshot` only for Value shapes (`shape.value = true`), returning
   `.headerOnly shape` with no image for header-only replies, and returning the full
   `Native.Report` (replay receipts, client state updates, charges) to the caller. -/
def admitSourceAccessProtected (m : UPProtocol.Wires.Native.Mode)
    (a : UPProtocol.Wires.Native.Agreement) (nf : UPProtocol.Wires.Native.Frame)
    (copy : SourceCopyOutcome) (now : Option Nat) (operation : Unit → Bool) :
    ProtectedReceiveResult :=
  match m with
  | .plain => ⟨.refused .unprotectedRoute none, none⟩
  | _ =>
    let judge (image : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Native.Report :=
      UPProtocol.Wires.Native.assess m a
        { nf with packet := { nf.packet with bytes := image } } now operation
    let noValidSnapshot : ProtectedReceiveResult :=
      let pre := judge nf.packet.bytes
      if pre.admission.isSome then
        ⟨.refused .invalidE2eIntegrity (some (.wire .corrupt)), none⟩
      else
        match pre.outcome with
        | .error why => ⟨.refused .wireRefused (some why), some pre⟩
        | .ok _ => ⟨.refused .invalidE2eIntegrity (some (.wire .corrupt)), none⟩
    match copy with
    | .torn => noValidSnapshot
    | .copied snapshot =>
      if !nf.packet.present || snapshot.length != nf.packet.bytes.length then
        noValidSnapshot
      else
        let rep := judge (toWireBytes snapshot)
        ⟨classifyProtectedReport snapshot rep, some rep⟩

/-- End-to-end `SourceAccess` receive pipeline projecting an `iceoryx2` SHM sample via
`sampleToNativeFrame` (under mandatory `profileLimits r`) and judging its single copy-out
outcome through canonical `UPProtocol.Wires.Native.assess` via `admitSourceAccessProtected`. -/
def receiveSourceAccessSample (r : Limits) (s : ShmSample)
    (sender : UPProtocol.Wires.E2E.RawSource) (status : Option Int32) (encoding : Nat)
    (writer : Option UPProtocol.Wires.Native.Writer)
    (m : UPProtocol.Wires.Native.Mode) (a : UPProtocol.Wires.Native.Agreement)
    (copy : SourceCopyOutcome) (now : Option Nat) (operation : Unit → Bool) :
    Except UPProtocol.Transport.Iceoryx2.Failure ProtectedReceiveResult :=
  match sampleToNativeFrame r s sender status encoding writer with
  | .error why => .error why
  | .ok nf => .ok (admitSourceAccessProtected m a nf copy now operation)

end UPProtocol.Profile.Transport.Iceoryx2
