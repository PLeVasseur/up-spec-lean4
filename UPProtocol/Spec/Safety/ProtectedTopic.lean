import UPProtocol.Spec.Basics.UAttributes
import UPProtocol.Spec.Profile.Wires.Identity
import UPProtocol.Spec.Safety.Checksum
import UPProtocol.Spec.Safety.Replay
import UPProtocol.Spec.Wires.Identity

/-!
# Serialized protected Publish from metadata to application value

## Main definitions
`encode`, `preflight`, `parseBlock`, `checkBlock`, `receive` and `OctetTransit`.

## Main theorems
See `Thm.Safety.ProtectedTopic` for corruption, membership, decode and exhaustion.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-peer-independent~1`
* basics/uattributes.adoc, basics/payload_encoding_registry.adoc
  `req~payload-encoding-range-private-use~1`
* up-l1/wires/e2e/headers-and-records.adoc `req~wire-e2e-serialized-distinct-encoding-id~1`
* safety/requirements/up-rust/up-l1/wires/e2e/serialized-inner-wire.adoc
  `req~ssr-e2e-serialized-format-id-originatable~1`
* safety/requirements/up-rust/up-l1/wires/e2e/expected-data-id-and-setup.adoc
  `req~ssr-e2e-undeclared-id-refused~1`
* safety/requirements/up-rust/up-l1/wires/e2e/data-id-derivation.adoc
  `req~ssr-e2e-authority-context-checked~1`, `req~ssr-e2e-locality-agreement-checked~1`
* safety/requirements/up-rust/up-l1/wires/e2e/receiving-declarations.adoc
  `req~ssr-e2e-receiving-contexts-compared~1`, `req~ssr-e2e-receiving-role-refusal-sender-named~2`
* safety/requirements/up-rust/up-l1/wires/e2e/refusals-and-unprotected.adoc
  `req~ssr-e2e-unprotected-refusal-named~1`
* up-l1/wires/e2e/frame-checks-and-refusals.adoc `req~wire-e2e-decode-failure-advances~1`
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc `req~wire-e2e-data-id-profile-v1~2`
* safety/requirements/up-rust/up-l1/wires/e2e/sender-membership-checks.adoc
  `req~ssr-e2e-membership-check-order~1`
* safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc
  `req~ssr-e2e-counter-limit-refused~1`, `req~ssr-e2e-counter-per-encode~1`
-/

namespace UPProtocol.Safety

/-- In this private deployment one agreement names the inner, native and other formats. -/
structure Formats where
  /-- Originated serialized protected format. -/
  outer : Basics.Id16
  /-- Wrapped serialized format. -/
  inner : Basics.Id16
  /-- Native counterpart reserved by the agreement. -/
  native : Basics.Id16
  /-- All other serialized protection formats in this scope. -/
  others : List Basics.Id16
  /-- Deployment explicitly agreed to the assignments. -/
  agreed : Bool
  deriving DecidableEq

/-- Check before narrowing descriptor or configuration input. Carrying needs no agreement. -/
def carriedId (n : Nat) : Option Basics.Id16 :=
  if h : n < 65536 then some ⟨n, h⟩ else none

/-- Local origination policy for the private example schema and its protected wrapper. -/
def originatable (f : Formats) : Bool :=
  f.agreed && decide (0xf000 ≤ f.outer.val ∧ f.outer.val ≤ 0xfffe ∧
    0xf000 ≤ f.inner.val ∧ f.inner.val ≤ 0xfffe ∧
    0xf000 ≤ f.native.val ∧ f.native.val ≤ 0xfffe ∧
    (f.outer :: f.inner :: f.native :: f.others).Nodup)

/-- Single publisher. The optional Publish routing sink never enters this identity. -/
structure Channel where
  /-- Declared raw sender. -/
  source : Basics.UUri
  /-- Receiver's fixed route resource. -/
  resource : Nat
  /-- Receiver's explicit locality. -/
  locality : Wires.E2E.Locality
  /-- Locality declared for this exact publisher and tuple. -/
  peer : Wires.E2E.Locality
  /-- Installation rederives this identifier before admitting it. -/
  dataId : UInt32
  /-- Largest admitted serialized payload. -/
  maxInner : Nat
  /-- Configured formats. -/
  formats : Formats
  /-- Increasing-start declaration. -/
  increasing : Bool
  /-- Required strict increases. -/
  limit : Nat
  /-- Setup bound on raw metadata/text bytes inspected before traversal. -/
  maxMetadataBytes : Nat := 128
  /-- Independently configured receiver local authority, kept separate from `locality`
  (`req~ssr-e2e-authority-context-checked~1`). -/
  receiverConfigured : Wires.E2E.Configured := .unconfigured
  /-- Independently configured publisher local authority, kept separate from `peer`
  (`req~ssr-e2e-authority-context-checked~1`). -/
  peerConfigured : Wires.E2E.Configured := .unconfigured
  /-- Other declared relations presented at setup. Validate all before rejecting excess
  publishers on this single-slot endpoint, preserving shared receiver diagnostics. -/
  additionalSenders : List Wires.E2E.Relation := []
  deriving DecidableEq

/-- Structural translation before substitution, preserving every raw authority octet. -/
def rawSource (u : Basics.UUri) : Wires.E2E.RawSource :=
  ⟨u.authorityName, u.typeId.val, u.instanceId.val, u.major.val, u.resourceId.val⟩

/-- The receiver fixes kind and resource. Publish has no fixed sink. -/
def routeKey (c : Channel) : Wires.E2E.RouteKey := ⟨.publish, c.resource, none, c.locality⟩

/-- The single relationship binds the sender's declaration and its independently configured
authority to the configured tuple (`req~ssr-e2e-authority-context-checked~1`). -/
def publisherRelation (c : Channel) : Wires.E2E.Relation :=
  ⟨"publisher", rawSource c.source, { routeKey c with locality := c.peer }, c.peerConfigured⟩

/-- Setup route plan pairing the receiver declaration and its independently
configured authority with the sender relation. -/
def channelPlan (c : Channel) : Wires.E2E.Plan :=
  ⟨routeKey c, publisherRelation c :: c.additionalSenders, c.receiverConfigured⟩

/-- Profile receiving plan binding an explicit receiving role to `channelPlan`. -/
def channelReceivingPlan (c : Channel) : Profile.Wires.Identity.ReceivingPlan :=
  ⟨"protected-topic-receiver", channelPlan c⟩

/-- Typed channel validation error preserving role, sender and context diagnostics from
the lower Profile Wires layer instead of erasing them to `Bool`/`Option`. -/
inductive ChannelError where
  /-- Outer/inner format assignment is not originatable. -/
  | formatsNotOriginatable
  /-- Source URI is not a valid concrete Publish topic endpoint. -/
  | invalidSourceEndpoint
  /-- Lower-layer receiving plan validation failed (carries role, sender and cause). -/
  | receivingPlanRefused (issue : Profile.Wires.Identity.ReceivingIssue)
  /-- This dedicated receiver has exactly one replay slot. -/
  | extraPublishers
  /-- Derived numerical Data-ID disagrees with declared `dataId`. -/
  | dataIdMismatch (expected : Nat) (derived : List Nat)
  /-- Resync limit outside `[1, 255]`. -/
  | invalidLimit (limit : Nat)
  /-- `32 + maxInner` overflows 32-bit wire extent. -/
  | extentOverflow (maxInner : Nat)
  deriving DecidableEq, Repr

/-- Typed channel admission rebuilt on `Profile.Wires.Identity.validateReceiving`
Preserves every refusal field rather than collapsing to `Bool`. -/
def checkChannel (c : Channel) :
    Except ChannelError (Profile.Wires.Identity.ValidatedPlan (channelReceivingPlan c)) :=
  if !originatable c.formats then .error .formatsNotOriginatable
  else if !Basics.endpoint (some c.source) Basics.UUri.topic then .error .invalidSourceEndpoint
  else match Profile.Wires.Identity.validateReceiving (channelReceivingPlan c) with
    | .error iss => .error (.receivingPlanRefused iss)
    | .ok vp =>
      if c.additionalSenders ≠ [] then .error .extraPublishers
      else if vp.ids ≠ [c.dataId.toNat] then .error (.dataIdMismatch c.dataId.toNat vp.ids)
      else if !(1 ≤ c.limit ∧ c.limit ≤ 255) then .error (.invalidLimit c.limit)
      else if !(32 + c.maxInner < 2^32) then .error (.extentOverflow c.maxInner)
      else .ok vp

/-- Boolean projection of `checkChannel` preserving existing predicate compatibility
-/
def channelReady (c : Channel) : Bool := (checkChannel c).isOk

/-- Publish is the only sending role. All calls use the original channel and incarnation. -/
structure Sender where
  /-- Immutable role configuration, including the declared numerical ID. -/
  channel : Channel
  /-- One 48-bit start and 32-bit entropy sample, packed in network order. -/
  epoch : Fin (2^80)
  /-- First unused counter. The one-past value is a persistent exhaustion sentinel. -/
  next : Nat
  deriving DecidableEq

/-- The public construction path checks the sample before conversion and starts at zero. -/
def openPublisher (c : Channel) (epoch : Nat) : Option Sender :=
  if h : epoch < 2^80 then
    if channelReady c then some ⟨c, ⟨epoch, h⟩, 0⟩ else none
  else none

/-- Result of a sequence-originating encode, including the consumed counter on failure. -/
structure Emission where
  /-- Post-encode state. -/
  sender : Sender
  /-- Successfully sealed frame if any. -/
  block : Option Block
  /-- Named sender refusal. -/
  error : Option Fault

/-- A 24-byte prefix contains the big-endian data ID, extent, counter and incarnation. -/
def header (c : Channel) (s : Stamp) (len : Nat) : List UInt8 :=
  bigEndian 4 c.dataId.toNat ++ bigEndian 4 (32 + len) ++
    bigEndian 6 s.counter ++ bigEndian 10 s.incarnation

/-- Consumption precedes inner failure or transmission loss. Contention consumes nothing. -/
def encode (s : Sender) (payload : List UInt8) (busy fail : Bool) : Emission :=
  if busy then ⟨s, none, some .busy⟩
  else if 2^48 ≤ s.next then ⟨s, none, some .exhausted⟩
  else
    let next := { s with next := s.next + 1 }
    if fail || s.channel.maxInner < payload.length then ⟨next, none, some .encode⟩
    else
      let hdr := header s.channel ⟨s.epoch.val, s.next⟩ payload.length
      ⟨next, some (sealBlock hdr payload), none⟩

/-- One attempted encode in a serialized trace. -/
structure SendAttempt where
  /-- Inner encoding. -/
  bytes : List UInt8
  /-- Lock unavailable before consumption. -/
  busy : Bool
  /-- Failure after consumption. -/
  fail : Bool

/-- Callers thread the unique post-state. There is no per-call identity input. -/
def sendTrace (s : Sender) (xs : List SendAttempt) : Sender :=
  xs.foldl (fun state x => (encode state x.bytes x.busy x.fail).sender) s

/-- Typed descriptor fields and independent payload presence at the acquisition boundary. -/
structure Envelope where
  /-- Extracted header, before message-specific validation. -/
  attributes : Basics.UAttributes
  /-- Declared payload length. -/
  metadataBytes : Nat
  /-- Absent, present empty, and present nonempty are distinct. -/
  payload : Option (Array UInt8)
  deriving DecidableEq

/-- Raw outer bytes. Admission checks presence separately. -/
def Envelope.outer (e : Envelope) : Array UInt8 := e.payload.getD #[]

/-- Milliseconds extracted from the checked UUIDv7, never supplied as an independent time. -/
def Envelope.idTimeMs (e : Envelope) : Nat :=
  (e.attributes.id.map Basics.UUID.timestamp).getD 0

/-- Raw metadata and text byte count inspected during structural validation.
Checked against `Channel.maxMetadataBytes` BEFORE traversing or splitting strings. Every text
field is charged by its acquired UTF-8 encoded length, never its character count, so a
multi-byte string cannot pass the byte limit by a smaller character count. -/
def Envelope.metadataWorkBytes (e : Envelope) : Nat :=
  (e.attributes.traceparent.map String.utf8ByteSize).getD 0 +
  (e.attributes.token.map String.utf8ByteSize).getD 0 +
  (e.attributes.source.map fun u => u.authorityName.utf8ByteSize).getD 0 +
  (e.attributes.sink.map fun u => u.authorityName.utf8ByteSize).getD 0

/-- Structural validation includes UUID, source, legal optional sink and paired presence. -/
def metadataOK (e : Envelope) : Bool :=
  e.attributes.kind == .publish && Basics.valid e.attributes e.payload.isSome &&
    e.metadataBytes == e.outer.size

/-- Physical payload and raw metadata bounds precede string traversal and membership
checks. -/
def preflight (c : Channel) (e : Envelope) : Option Fault :=
  if 32 + c.maxInner < e.outer.size || c.maxMetadataBytes < e.metadataWorkBytes then
    some .oversized
  else if !metadataOK e then some .metadata
  else match e.attributes.source with
    | none => some .metadata
    | some u =>
      if Wires.E2E.member (channelPlan { c with additionalSenders := [] }) (rawSource u) then
        none
      else some .undeclaredSource

/-- A positive TTL expires strictly past the ID-based deadline and fails closed on absent or
non-UUIDv7 identifiers (matching `Basics.UUID.expired`, `dsn~up-attributes-ttl-timeout~3`). -/
def expiry (e : Envelope) (wall : Option Nat) : Option Fault :=
  let ttl := e.attributes.ttl.val
  if ttl = 0 then none else
  match wall with
  | none => some .clock
  | some now =>
    match e.attributes.id with
    | none => some .expired
    | some id => if Basics.UUID.expired id (some e.attributes.ttl) now then some .expired else none

/-- Test the protection selector only after time checks. Zero bytes still select framing. -/
def protection (c : Channel) (e : Envelope) : Option Fault :=
  if e.payload.isSome ∧ e.attributes.encoding = some c.formats.outer then none
  else some .unprotected

/-- The source authority that Data-ID derivation normalizes at decode, in UTF-8 bytes. -/
def Envelope.idBytes (e : Envelope) : Nat :=
  (e.attributes.source.map fun u => u.authorityName.utf8ByteSize).getD 0

/-- The element derives the expected number exactly once, after preflight. -/
def expectedId (c : Channel) (e : Envelope) : Option UInt32 := do
  let u ← e.attributes.source
  let id ← Wires.E2E.deriveID (routeKey c) (rawSource u)
  if id < 2^32 then some id.toUInt32 else none

/-- Split raw bytes only after the constant-time extent check. Empty inner data is present. -/
def parseBlock (raw : Array UInt8) : Option Block :=
  if raw.size < 32 then none else
  let bytes := raw.toList
  some ⟨bytes.take 24, UInt64.ofNat (number ((bytes.drop 24).take 8)), bytes.drop 32⟩

/-- Wire entry uses two numbers and the acquired bytes. A URI never crosses this boundary. -/
def checkBlock (declared expected : UInt32) (size : Nat) (b : Block) : Option Fault :=
  if number ((b.header.drop 4).take 4) ≠ size ∨ crc (covered b) ≠ b.tag then some .corrupt
  else if number (b.header.take 4) ≠ declared.toNat then some .undeclaredId
  else if declared ≠ expected then some .mismatch
  else none

/-- Decode the stamp from a fixed-size header. -/
def stampOf (b : Block) : Stamp :=
  ⟨number (b.header.drop 14), number ((b.header.drop 8).take 6)⟩

/-- Example inner schema. Empty means default zero, otherwise one tagged octet. -/
def decode : List UInt8 → Option UInt8
  | [] => some 0
  | [1, x] => some x
  | _ => none

/-- One cached verdict, retaining the state and the decoded application value separately. -/
structure Receipt where
  /-- Updated sender state. -/
  history : History
  /-- First named refusal. -/
  error : Option Fault
  /-- Application value only on success. -/
  value : Option UInt8
  /-- Checked wire block if judgment was reached. -/
  checked : Option Block := none

/-- Counter judgment commits before decoding the inner bytes, even on decoder failure. -/
def deliver (c : Channel) (h : History) (b : Block) : Receipt :=
  let stamp := stampOf b
  let d := replay c.increasing c.limit h.ref stamp
  let updated := remember h stamp d
  match d.refusal with
  | some why => ⟨updated, some why, none, some b⟩
  | none =>
    match decode b.payload with
    | none => ⟨refuse updated .inner, some .inner, none, some b⟩
    | some x => ⟨updated, none, some x, some b⟩

/-- Execute the E2E identity, framing, checksum, lock and delivery tail after TTL and
protection checks have already succeeded once. -/
def decodeSample (c : Channel) (h : History) (e : Envelope) (busy : Bool) : Receipt :=
  match expectedId c e with
  | none => ⟨h, some .metadata, none, none⟩
  | some expected =>
    match parseBlock e.outer with
    | none => ⟨h, some .corrupt, none, none⟩
    | some b =>
      match checkBlock c.dataId expected e.outer.size b with
      | some why => ⟨h, some why, none, none⟩
      | none =>
        if busy then
          ⟨contend h (stampOf b), some .busy, none, none⟩
        else deliver c h b

/-- Exact per-stage execution counter threaded through a single take or receive transition,
proving each admission stage executes at most once and refusals short-circuit cleanly. -/
structure StageCounts where
  /-- Number of `preflight` (metadata/size/membership) checks executed. -/
  preflight : Nat := 0
  /-- Number of wall-clock TTL (`expiry`) checks executed. -/
  ttl : Nat := 0
  /-- Number of outer protection-selector (`protection`) checks executed. -/
  protection : Nat := 0
  /-- Number of E2E decode tails (`decodeSample`) executed. -/
  decode : Nat := 0
  deriving DecidableEq, Repr

/-- Single-execution instrumented push-take core: runs `expiry`, then `protection`, then
`decodeSample`, counting only the stages actually executed. -/
def takeSampleCore (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) (counts : StageCounts := {}) : Receipt × StageCounts :=
  let c1 := { counts with ttl := counts.ttl + 1 }
  match expiry e wall with
  | some why => (⟨h, some why, none, none⟩, c1)
  | none =>
    let c2 := { c1 with protection := c1.protection + 1 }
    match protection c e with
    | some why => (⟨h, some why, none, none⟩, c2)
    | none =>
      let c3 := { c2 with decode := c2.decode + 1 }
      (decodeSample c h e busy, c3)

/-- Single-execution instrumented pull-receive core: runs `preflight` once, then delegates to
`takeSampleCore` with the threaded `StageCounts`. -/
def receiveCore (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) (counts : StageCounts := {}) : Receipt × StageCounts :=
  let c1 := { counts with preflight := counts.preflight + 1 }
  match preflight c e with
  | some why => (⟨h, some why, none, none⟩, c1)
  | none => takeSampleCore c h e wall busy c1

/-- Take a pre-admitted sample. Recheck TTL at take without repeating metadata admission. -/
def takeSample (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) : Receipt :=
  (takeSampleCore c h e wall busy).1

/-- Immediate delivery opportunity, composing preflight with take. -/
def receive (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) : Receipt :=
  (receiveCore c h e wall busy).1

/-- Independent send event before a raw frame observation. -/
structure Transit where
  /-- Encode timestamp. -/
  sentAt : Nat
  /-- Later observation timestamp. -/
  receivedAt : Nat
  /-- State before consumption. -/
  sender : Sender
  /-- Application encoding before transmission. -/
  original : List UInt8
  /-- Observed envelope. -/
  received : Envelope

/-- Fault model on the parsed bytes of a prior successful encode, with unchanged tag. -/
def OctetTransit (c : Channel) (x : Transit) : Prop :=
  x.sentAt < x.receivedAt ∧ x.sender.channel = c ∧ ∃ sent observed,
    (encode x.sender x.original false false).block = some sent ∧
    parseBlock x.received.outer = some observed ∧ observed.tag = sent.tag ∧
    OctetFault (covered sent) (covered observed)

end UPProtocol.Safety
