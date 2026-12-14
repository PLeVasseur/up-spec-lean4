import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Transport.Iceoryx2
import UPProtocol.Spec.Transport.ZeroCopy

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

`MetadataDecoder`, `profileLimits`, `checkLimitsForHandle`, `BoundChannel`, `physical`,
`library`, `Refusal`, `receive`, `TransmitPhase`, `TransmitState`, `PhysicalObservation`,
`tokenBytesValid`, `MetadataEncodingWitness`, `SubmitPreflightError`, `SubmitOutcome`,
`grantTransmit`, `writeTransmit`, `writeTransmitWithWitness`, `publishTransmit`,
`returnUnsent`, `e03CheckedHandle`, `e03PrefixedDecoder`, `e03PrefixedWitness`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.Iceoryx2` for proofs of `uninitialized_cannot_publish`,
`published_consumes_writer`, `publish_linkDown_returns_slot_without_wipe`,
`publish_ackLost_withholds_until_drained`, `writeTransmit_rejects_wrong_format`,
`published_frame_self_admits`, `writeTransmit_rejects_bad_token_span`,
`grantTransmit_rejects_non_sender`, `writeTransmit_rejects_short_payload_under_floor`,
`writeTransmit_rejects_bad_codec_roundtrip`, `e03_r03_direction_floor_and_codec_regressions`,
`receive_rejects_mismatched_alignment`, `grant_fixes_layout_in_write`,
`unsent_return_wipes_region`, and `tokens_indistinguishable_after_return`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-checks.adoc`
  * `req~ssr-binding-iceoryx2-frame-checks~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-slots.adoc`
  * `req~ssr-binding-iceoryx2-metadata-record-exact~1`
  * `req~ssr-binding-iceoryx2-metadata-record-token-inside~1`
  * `req~ssr-binding-iceoryx2-frame-wipe~1`
  * `req~ssr-binding-iceoryx2-sent-untouched~1`
* `safety/requirements/up-rust/up-l1/wires/frame-metadata-contract.adoc`
  * `req~ssr-wire-metadata-format~1`
  * `req~ssr-wire-metadata-element-writes-format~1`
  * `req~ssr-wire-metadata-decode-format-only~1`
* `safety/requirements/up-rust/up-l1/wires/serialized/format-and-encoding.adoc`
  * `req~ssr-wire-smallest-encoding~2`
* `up-l1/utransport-zerocopy/overview-slots-and-send.adoc`
  * `req~utransport-zerocopy-send-failure-slot-back~2`
  * `req~utransport-zerocopy-send-failure-no-early-regrant~1`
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

/-- Shared setup pairing check tying iceoryx2 physical limits to an admitted route handle:
alignment must match `h.route.alignment` (and be a valid power of two `< 2^64`), payload
bound must match `h.route.maxBytes`, and metadata limit must be positive. -/
def checkLimitsForHandle (r : Limits) (h : Handle) :
    Option UPProtocol.Transport.Iceoryx2.Failure :=
  if r.alignment != h.route.alignment || !alignmentOk r.alignment || r.alignment ≥ 2^64 then
    some .alignment
  else if r.payload != h.route.maxBytes || r.metadata == 0 then
    some .extent
  else
    none

/-- Physical admission exports only metadata and a length under mandatory profile limits. -/
def physical (r : Limits) (f : Frame) :
    Except UPProtocol.Transport.Iceoryx2.Failure Metadata.Transfer :=
  match extract (profileLimits r) f with
  | .error reason => .error reason
  | .ok (metaBytes, len) => .ok ⟨metaBytes, len⟩

/-- The Library returns the first cause or admitted facts without seeing the payload. -/
def library (h : Handle) (decode : MetadataDecoder) (t : Metadata.Transfer) :=
  Metadata.admission h.route decode t

/-- Exactly one actor owns the first refusal. -/
inductive Refusal where
  /-- Binding's physical check (including limits-to-handle pairing mismatch). -/
  | binding (why : UPProtocol.Transport.Iceoryx2.Failure)
  /-- Element's metadata check. -/
  | element (why : Metadata.Failure)
  deriving DecidableEq

/-- The same checked frame supplies both transfer facts and the later bounded view.
Applies the shared `checkLimitsForHandle` guard so direct `receive` cannot bypass the
handle's declared alignment, payload bound, or nonzero metadata limit. -/
def receive (r : Limits) (h : Handle) (decode : MetadataDecoder)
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

/-- Checked iceoryx2 channel binding an admitted R02 `ProfileHandle` (carrying direction,
sender minimum, and neutral extents), matching physical limits, and the route's selected
metadata decoder `decode`. -/
structure BoundChannel where
  /-- Admitted R02 profile route handle. -/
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

/-- Receive through a checked `BoundChannel` using its bound handle, limits, and selected
metadata decoder. -/
def BoundChannel.receive (ch : BoundChannel) (f : Frame) : Except Refusal Message :=
  Iceoryx2.receive ch.limits ch.profile.core ch.decode f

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
  /-- Wiped to zero and returned unsent to the pool while write authority still held. -/
  | returnedWiped
  deriving DecidableEq, Repr

/-- Linked iceoryx2 transmit state indexed by the admitted R02 `ProfileHandle` and selected
`MetadataDecoder`, fixing layout geometry at grant time, retaining the full `L`-byte region
through publication, and carrying codec round-trip proof evidence for `.initialized` states.
`grantAttrs` is proof-only grant provenance; accessible physical shared-memory state is
projected via `physicalObservation`. -/
structure TransmitState (ph : ProfileHandle) (decode : MetadataDecoder) where
  /-- Underlying Zero-Copy pool. -/
  pool : ZeroCopy.Pool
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
  /-- Proof that any `.initialized` state carries metadata bytes decoding to `metadata`
  under the channel's bound `decode`. -/
  codecVerified : phase = .initialized →
    ∃ dec, metadata = some dec ∧ decode (region.take metaLen) = some dec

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
  /-- Metadata, bound codec round-trip, send policy, or `L`-byte frame invalid. -/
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

/-- Acquire a linked iceoryx2 transmit grant bound to an admitted R02 `ProfileHandle` and
selected `decode`. Rejects any non-sender route (`!ph.direction.hasSender`) with
`.failedPrecondition` before touching the pool, and fixes metadata length, payload offset,
initial payload length, alignment, and the initial 40-byte header at grant time. -/
def grantTransmit (ph : ProfileHandle) (decode : MetadataDecoder) (p : ZeroCopy.Pool)
    (r : Limits) (headerBase base metaLen requested : Nat) (attrs : Message) :
    Except UCode (TransmitState ph decode) :=
  let h := ph.core
  let pr := profileLimits r
  if !ph.direction.hasSender then
    .error .failedPrecondition
  else if (checkLimitsForHandle pr h).isSome then
    .error .invalidArgument
  else if headerBase % 8 != 0 || headerBase + 39 > pr.addressMax then
    .error .invalidArgument
  else if metaLen == 0 || metaLen > pr.metadata || requested > pr.payload then
    .error .invalidArgument
  else
    let a := pr.alignment
    let gap := (a - (base + metaLen) % a) % a
    let payloadOffset := metaLen + gap
    let regionLen := pr.metadata + pr.payload + a - 1
    if payloadOffset ≥ 2^64 || requested ≥ 2^64 || payloadOffset + requested > regionLen then
      .error .invalidArgument
    else
      let hdrLayout : Layout :=
        ⟨UInt64.ofNat metaLen, UInt64.ofNat payloadOffset,
         UInt64.ofNat requested, UInt64.ofNat a⟩
      if (checkLayout pr base regionLen hdrLayout).isSome then
        .error .invalidArgument
      else match ZeroCopy.grant h p requested attrs with
        | .error e => .error e
        | .ok (k, p') =>
          .ok {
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
            phase := .granted
            codecVerified := fun hc => by cases hc }

/-- Acquire a linked iceoryx2 transmit grant from a checked `BoundChannel`. -/
def BoundChannel.grantTransmit (ch : BoundChannel) (p : ZeroCopy.Pool)
    (headerBase base metaLen requested : Nat) (attrs : Message) :
    Except UCode (TransmitState ch.profile ch.decode) :=
  Iceoryx2.grantTransmit ch.profile ch.decode p ch.limits headerBase base metaLen
    requested attrs

/-- Presence and payload-length guard shared by `writeTransmit` across present and absent
payload frames. -/
def payloadPresentOk (r : Route) (initLen curLen : Nat) (present : Option Bool)
    (payloadBytes : Bytes) : Bool :=
  match present with
  | some false => payloadBytes.isEmpty
  | some true =>
    decide (payloadBytes.length ≤ curLen) &&
    (!r.fixed || payloadBytes.length == initLen)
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
        else if !payloadPresentOk h.route st.initialPayloadLen st.currentPayloadLen
            decoded.present payloadBytes then none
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
                    let p1 ← ZeroCopy.edit h st.pool st.grantKey (.write payloadBytes)
                    let p2 ← ZeroCopy.edit h p1 st.grantKey .initializeTail
                    let p3 ← ZeroCopy.edit h p2 st.grantKey (.length (some payloadBytes.length))
                    ZeroCopy.edit h p3 st.grantKey (.fill h.capability.complement)
                  | some false => do
                    let p1 ← ZeroCopy.edit h st.pool st.grantKey .initializeTail
                    let p2 ← ZeroCopy.edit h p1 st.grantKey (.length none)
                    ZeroCopy.edit h p2 st.grantKey (.fill h.capability.complement)
                  | none => none
                match edited with
                | none => none
                | some p4 =>
                  some { st with
                    pool := p4
                    metadata := some decoded
                    tokenSpan := tokenSpan
                    currentPayloadLen := payloadBytes.length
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
  Iceoryx2.writeTransmit st decoded metaBytes payloadBytes tokenSpan

/-- Write through a checked `BoundChannel` using its codec-indexed encoding witness. -/
def BoundChannel.writeTransmitWithWitness (ch : BoundChannel)
    (st : TransmitState ch.profile ch.decode)
    (w : MetadataEncodingWitness ch.profile.core.route ch.decode)
    (payloadBytes : Bytes) : Option (TransmitState ch.profile ch.decode) :=
  Iceoryx2.writeTransmitWithWitness st w payloadBytes

/-- Publish from a fully initialized profile/codec-indexed transmit state, strictly
separating preflight failure (`.error SubmitPreflightError`) from every executed
`ZeroCopy.submit` outcome (`.ok SubmitOutcome`). Enforces `ph.direction.hasSender`, bound
codec round-trip on `st.region.take st.metaLen`, `Metadata.checkDecodedFor` with
`ph.senderMin`, and `ph.acceptsSend` on the materialized message. Atomically consumes the
pool writer slot and preserves `code`, `exposed` pinning state, full `L`-byte `frame`
(never wiped after submission per `req~ssr-binding-iceoryx2-sent-untouched~1`), and
successor `pool` across `.ok`, `.unavailable` (`linkDown`), `.unknown` (`ackLost`), and
any other `UCode`. -/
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
      let paySlice := (st.region.drop st.payloadOffset).take st.currentPayloadLen
      let materialized : Message :=
        { dec.attributes with
          payload := if dec.present == some true then some paySlice else none }
      if !(f.region == st.region && f.region.length == st.regionLen) then
        .error .frameInvalid
      else if decode (st.region.take st.metaLen) != some dec then
        .error .frameInvalid
      else if !(Metadata.checkDecodedFor .sendOnly h.route dec st.currentPayloadLen
            ph.senderMin).isOk || !ph.acceptsSend materialized then
        .error .frameInvalid
      else
        let (code, p') := ZeroCopy.submit h st.pool st.grantKey h.route.number event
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
            pool := p'
            phase := nextPhase
            codecVerified := fun hc => absurd hc hNotInit }
        }
    | _, _ => .error .frameInvalid

/-- Publish through a checked `BoundChannel`. -/
def BoundChannel.publishTransmit (ch : BoundChannel)
    (st : TransmitState ch.profile ch.decode) (event := Signal.normal) :
    Except SubmitPreflightError (SubmitOutcome ch.profile ch.decode) :=
  Iceoryx2.publishTransmit st event

/-- Wipe the recorded token span and entire fixed region to zero BEFORE returning the
unsent grant to the Zero-Copy pool (`req~ssr-binding-iceoryx2-frame-wipe~1`). Succeeds
only while write authority still holds (`granted` or `initialized`), never after
submission (`published` or `submitFailed`). -/
def returnUnsent {ph : ProfileHandle} {decode : MetadataDecoder}
    (st : TransmitState ph decode) : Option (TransmitState ph decode) :=
  if !(st.phase == .granted || st.phase == .initialized) then none
  else
    let wipedRegion := List.replicate st.regionLen 0
    match ZeroCopy.giveBack ph.core st.pool st.grantKey with
    | none => none
    | some p' =>
      some { st with
        pool := p'
        grantAttrs := { st.grantAttrs with token := none }
        metadata := none
        tokenSpan := none
        elementInitialized := false
        complementInitialized := false
        region := wipedRegion
        frame := none
        phase := .returnedWiped
        codecVerified := fun hc => by cases hc }

/-- Return an unsent grant through a checked `BoundChannel`. -/
def BoundChannel.returnUnsent (ch : BoundChannel)
    (st : TransmitState ch.profile ch.decode) : Option (TransmitState ch.profile ch.decode) :=
  Iceoryx2.returnUnsent st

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

/-- Checked E03 `MetadataEncodingWitness` for `e03PrefixedDecoder` on `e03Route`
(token `"abc"` located at byte span `(1, 3)` inside `[0, 97, 98, 99]`). -/
def e03PrefixedWitness : MetadataEncodingWitness e03Route e03PrefixedDecoder :=
  { decoded := e03Decoded
    metaBytes := [0, 0x61, 0x62, 0x63]
    tokenSpan := some (1, 3)
    decodesTo := rfl
    formatOk := rfl
    tokenOk := by decide }

/-- Checked send-only E03 `ProfileHandle` with `core.route = e03Route` definitionally,
supplied for downstream examples and regression tests. -/
def e03SendHandle : ProfileHandle :=
  { direction := .sendOnly
    declared := e03Route
    core := ⟨e03Route, e03Cap, by decide⟩
    routeEq := rfl
    admitted := by decide }

/-- Checked E03 `BoundChannel` pairing `e03SendHandle`, `e03Limits`, and
`e03PrefixedDecoder`. -/
def e03CheckedChannel : BoundChannel :=
  { profile := e03SendHandle
    limits := e03Limits
    decode := e03PrefixedDecoder
    limitsMatched := rfl }

end UPProtocol.Profile.Transport.Iceoryx2
