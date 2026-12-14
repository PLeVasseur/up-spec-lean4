import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Transport.Iceoryx2
import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Profile iceoryx2 receive admission and linked transmit wipe-before-return

Owns the profile-layer iceoryx2 limits derivation (`profileLimits`), metadata
admission (`physical`, `library`, `receive`), and the linked transmit state with grant-fixed
layout geometry, full `L`-byte region retention, atomic pool writer consumption on publish
and wipe-before-return on every unsent path.

## Main definitions

`profileLimits`, `physical`, `library`, `Refusal`, `receive`, `TransmitPhase`,
`TransmitState`, `grantTransmit`, `writeTransmit`, `publishTransmit`, `returnUnsent`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.Iceoryx2` for proofs of `uninitialized_cannot_publish`,
`published_consumes_writer`, `grant_fixes_layout_in_write`, `unsent_return_wipes_region`,
and `tokens_indistinguishable_after_return`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-checks.adoc`
  * `req~ssr-binding-iceoryx2-frame-checks~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-slots.adoc`
-/

namespace UPProtocol.Profile.Transport.Iceoryx2

open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Metadata

/-- Derive the mandatory profile receive/transmit limits: enclosing byte-region ceiling
`M + P + A - 1` and nonzero metadata length required (`m > 0`). -/
def profileLimits (r : Limits) : Limits :=
  { r with
    enclosingMax := some (r.metadata + r.payload + r.alignment - 1)
    metadataRequired := true }

/-- Physical admission exports only metadata and a length under mandatory profile limits. -/
def physical (r : Limits) (f : Frame) :
    Except UPProtocol.Transport.Iceoryx2.Failure Metadata.Transfer :=
  match extract (profileLimits r) f with
  | .error reason => .error reason
  | .ok (metaBytes, len) => .ok ⟨metaBytes, len⟩

/-- The Library returns the first cause or admitted facts without seeing the payload. -/
def library (h : Handle) (decode : Bytes → Option Metadata.Decoded) (t : Metadata.Transfer) :=
  Metadata.admission h.route decode t

/-- Exactly one actor owns the first refusal. -/
inductive Refusal where
  /-- Binding's physical check. -/
  | binding (why : UPProtocol.Transport.Iceoryx2.Failure)
  /-- Element's metadata check. -/
  | element (why : Metadata.Failure)
  deriving DecidableEq

/-- The same checked frame supplies both transfer facts and the later bounded view. -/
def receive (r : Limits) (h : Handle) (decode : Bytes → Option Metadata.Decoded)
    (f : Frame) : Except Refusal Message :=
  match physical r f with
  | .error why => .error (.binding why)
  | .ok t =>
    let slice := fun _ : Unit =>
      (f.region.drop (layout r.order f.headerBytes).offset.toNat).take t.length
    (Metadata.view (library h decode t) slice).mapError Refusal.element

/-- Lifecycle phase of a linked iceoryx2 transmit grant. -/
inductive TransmitPhase where
  /-- Grant acquired with layout fixed; backing region not yet written by element. -/
  | granted
  /-- Header, exact metadata, optional token span, zero gap/tail and payload initialized. -/
  | initialized
  /-- Published into the shared pool with writer authority atomically consumed. -/
  | published
  /-- Wiped to zero and returned unsent to the pool. -/
  | returnedWiped
  deriving DecidableEq, Repr

/-- Linked iceoryx2 transmit state fixing layout geometry at grant time and retaining the
full `L`-byte region through publication. -/
structure TransmitState where
  /-- Underlying Zero-Copy pool. -/
  pool : ZeroCopy.Pool
  /-- Granted slot key. -/
  grantKey : Key
  /-- Attributes bound at grant time (with payload cleared). -/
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
  /-- Initial requested payload length fixed at grant time. -/
  initialPayloadLen : Nat
  /-- Current payload length (may only shrink on non-fixed routes). -/
  currentPayloadLen : Nat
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
  deriving DecidableEq

/-- Acquire a linked iceoryx2 transmit grant, fixing metadata length, payload offset,
initial payload length, alignment, and the initial 40-byte header at grant time
-/
def grantTransmit (h : Handle) (p : ZeroCopy.Pool) (r : Limits)
    (headerBase base metaLen requested : Nat) (attrs : Message) :
    Except UCode TransmitState := do
  let pr := profileLimits r
  if pr.alignment != h.route.alignment || pr.payload != h.route.maxBytes then
    throw .invalidArgument
  if !alignmentOk pr.alignment || pr.alignment ≥ 2^64 ||
      headerBase % 8 != 0 || headerBase + 39 > pr.addressMax then
    throw .invalidArgument
  if metaLen == 0 || metaLen > pr.metadata || requested > pr.payload then
    throw .invalidArgument
  let a := pr.alignment
  let gap := (a - (base + metaLen) % a) % a
  let payloadOffset := metaLen + gap
  let regionLen := pr.metadata + pr.payload + a - 1
  if payloadOffset ≥ 2^64 || requested ≥ 2^64 || payloadOffset + requested > regionLen then
    throw .invalidArgument
  let hdrLayout : Layout :=
    ⟨UInt64.ofNat metaLen, UInt64.ofNat payloadOffset,
     UInt64.ofNat requested, UInt64.ofNat a⟩
  if (checkLayout pr base regionLen hdrLayout).isSome then
    throw .invalidArgument
  let (k, p') ← ZeroCopy.grant h p requested attrs
  return {
    pool := p'
    grantKey := k
    grantAttrs := { attrs with payload := none }
    limits := pr
    headerBase := headerBase
    base := base
    regionLen := regionLen
    metaLen := metaLen
    payloadOffset := payloadOffset
    initialPayloadLen := requested
    currentPayloadLen := requested
    alignment := a
    headerBytes := Iceoryx2.header pr.order hdrLayout
    region := List.replicate regionLen 0
    phase := .granted }

/-- Write the exact metadata record (with token span inside it), zero gap, payload, and
zero tail into the full `L`-byte region, updating the underlying Zero-Copy writer slot
and validating both initialization facts. -/
def writeTransmit (h : Handle) (st : TransmitState) (decoded : Metadata.Decoded)
    (metaBytes payloadBytes : Bytes) (tokenSpan : Option (Nat × Nat)) :
    Option TransmitState := do
  guard (st.phase == .granted)
  guard (st.grantKey.route == h.route.number && st.pool.bound == (h.route, h.capability))
  guard (metaBytes.length == st.metaLen)
  guard (decoded.attributes == st.grantAttrs)
  guard (decoded.attributes.token.isNone || tokenSpan.isSome)
  guard (tokenSpan.all fun (off, len) => off + len ≤ st.metaLen)
  guard (Metadata.fields decoded)
  guard (Metadata.compatibleFor .sendOnly h.route decoded payloadBytes.length)
  match decoded.present with
  | some false => guard payloadBytes.isEmpty
  | some true =>
    guard (payloadBytes.length ≤ st.currentPayloadLen)
    guard (!h.route.fixed || payloadBytes.length == st.initialPayloadLen)
  | none => none
  let gapLen := st.payloadOffset - st.metaLen
  let tailLen := st.regionLen - (st.payloadOffset + payloadBytes.length)
  let hdrLayout : Layout :=
    ⟨UInt64.ofNat st.metaLen, UInt64.ofNat st.payloadOffset,
     UInt64.ofNat payloadBytes.length, UInt64.ofNat st.alignment⟩
  let hdrBytes := Iceoryx2.header st.limits.order hdrLayout
  let fullRegion :=
    metaBytes ++ List.replicate gapLen 0 ++ payloadBytes ++ List.replicate tailLen 0
  guard (fullRegion.length == st.regionLen)
  let f : Frame :=
    { headerBase := st.headerBase, headerBytes := hdrBytes,
      base := st.base, region := fullRegion }
  guard ((Iceoryx2.check st.limits f).isNone)
  let p4 ← match decoded.present with
    | some true => do
      let p1 ← ZeroCopy.edit h st.pool st.grantKey (.write payloadBytes)
      let p2 ← ZeroCopy.edit h p1 st.grantKey .initializeTail
      let p3 ← ZeroCopy.edit h p2 st.grantKey (.length (some payloadBytes.length))
      ZeroCopy.edit h p3 st.grantKey (.fill h.capability.complement)
    | some false => do
      let p1 ← ZeroCopy.edit h st.pool st.grantKey .initializeTail
      let p2 ← ZeroCopy.edit h p1 st.grantKey (.length none)
      ZeroCopy.edit h p2 st.grantKey (.fill h.capability.complement)
    | none => none
  return { st with
    pool := p4
    metadata := some decoded
    tokenSpan := tokenSpan
    currentPayloadLen := payloadBytes.length
    headerBytes := hdrBytes
    elementInitialized := true
    complementInitialized := true
    region := fullRegion
    frame := some f
    phase := .initialized }

/-- Publish only from a fully initialized transmit state, atomically consuming the pool
writer slot via `ZeroCopy.submit` and returning the full `L`-byte frame (
). -/
def publishTransmit (h : Handle) (st : TransmitState) (event := Signal.normal) :
    Option (Frame × TransmitState) := do
  guard (st.phase == .initialized && st.elementInitialized && st.complementInitialized)
  guard (st.metadata.isSome)
  guard (st.grantKey.route == h.route.number && st.pool.bound == (h.route, h.capability))
  let f ← st.frame
  guard (f.region == st.region && f.region.length == st.regionLen)
  let (code, p') := ZeroCopy.submit h st.pool st.grantKey h.route.number event
  guard (code == .ok)
  return (f, { st with pool := p', phase := .published })

/-- Wipe the recorded token span and entire fixed region to zero BEFORE returning the
unsent grant to the Zero-Copy pool. Works from both `granted` and `initialized`. -/
def returnUnsent (h : Handle) (st : TransmitState) : Option TransmitState := do
  guard (st.phase == .granted || st.phase == .initialized)
  let wipedRegion := List.replicate st.regionLen 0
  let p' ← ZeroCopy.giveBack h st.pool st.grantKey
  return { st with
    pool := p'
    metadata := none
    tokenSpan := none
    elementInitialized := false
    complementInitialized := false
    region := wipedRegion
    frame := none
    phase := .returnedWiped }

end UPProtocol.Profile.Transport.Iceoryx2
