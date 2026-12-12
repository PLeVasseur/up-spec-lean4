import UPProtocol.Spec.Safety.Checksum
import UPProtocol.Spec.Safety.Replay

/-!
# Serialized protected Publish from metadata to application value

## Main definitions
`encode`, `preflight`, `parseBlock`, `checkBlock`, `receive` and `OctetTransit`.

## Main theorems
See `Thm.Safety.ProtectedTopic` for corruption, membership, decode and exhaustion.

## up-spec References
* up-l1/wires/e2e/frame-checks-and-refusals.adoc `req~wire-e2e-decode-failure-advances~1`
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc `req~wire-e2e-data-id-profile-v1~1`
* safety/requirements/up-rust/up-l1/wires/e2e/sender-membership-checks.adoc
  `req~ssr-e2e-membership-check-order~1`
* safety/requirements/up-rust/up-l1/wires/e2e/sending-state-and-counters.adoc
  `req~ssr-e2e-counter-limit-refused~1`, `req~ssr-e2e-counter-per-encode~1`
-/

namespace UPProtocol.Safety

/-- Raw pre-substitution address. Explicit authorities arrive in canonical spelling. -/
structure Uri where
  /-- Uncompleted authority. -/
  authority : String
  /-- Entity type. -/
  typeId : Nat
  /-- Entity instance. -/
  instanceId : Nat
  /-- Major version. -/
  major : Nat
  /-- Topic resource. -/
  resource : Nat
  deriving DecidableEq

/-- One configured SHA-256 prefix for a canonical Publish input, verified externally. -/
structure Derivation where
  /-- Canonical tuple. -/
  input : List UInt8
  /-- First four SHA-256 octets in network order. -/
  dataId : UInt32
  deriving DecidableEq

/-- Single-sender, contiguous, protected serialized Publish configuration. -/
structure Channel where
  /-- Declared raw sender. -/
  source : Uri
  /-- Publish topic. -/
  resource : Nat
  /-- Explicit locality substitution. -/
  locality : Option String
  /-- Language Library hash witness. -/
  derivation : Derivation
  /-- Largest admitted serialized payload. -/
  maxInner : Nat
  /-- Configured payload format. -/
  encoding : Nat
  /-- Increasing-start declaration. -/
  increasing : Bool
  /-- Required strict increases. -/
  limit : Nat
  deriving DecidableEq

/-- Publish tuple for Data-ID derivation 1, without a sink. -/
def tuple (c : Channel) (u : Uri) : List UInt8 :=
  let text := if u.authority.isEmpty then c.locality.getD "" else u.authority
  let name := text.toUTF8.data.toList
  "UP-E2E-DATA-ID".toUTF8.data.toList ++ [0, 1, 1, UInt8.ofNat name.length] ++ name ++
    bigEndian 2 u.typeId ++ bigEndian 2 u.instanceId ++ bigEndian 1 u.major ++
    bigEndian 2 u.resource ++ bigEndian 2 c.resource ++ [0]

/-- Concrete widths and resource range for a canonical, already validated address. -/
def validSource (u : Uri) : Bool :=
  decide (u.authority.utf8ByteSize ≤ 128 ∧ u.typeId < 65535 ∧
    0 < u.instanceId ∧ u.instanceId < 65535 ∧ u.major < 255 ∧
    32768 ≤ u.resource ∧ u.resource < 65535)

/-- Bind the hash row to this sender, and prove the full outer extent fits before traffic. -/
def channelReady (c : Channel) : Bool :=
  validSource c.source && c.locality.all (fun s => !s.isEmpty && s.utf8ByteSize ≤ 128) &&
    decide (c.source.resource = c.resource ∧ c.derivation.input = tuple c c.source ∧
      1 ≤ c.limit ∧ c.limit ≤ 255 ∧ 32 + c.maxInner < 2^32)

/-- A distinct out-of-band state prevents counter wrap. -/
inductive Sender where
  /-- Next counter value. -/
  | ready (next : Nat)
  /-- No further sends before restart. -/
  | exhausted
  deriving DecidableEq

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
  bigEndian 4 c.derivation.dataId.toNat ++ bigEndian 4 (32 + len) ++
    bigEndian 6 s.counter ++ bigEndian 10 s.incarnation

/-- Consumption precedes inner failure or transmission loss. Contention consumes nothing. -/
def encode (c : Channel) (epoch : Nat) (sender : Sender) (payload : List UInt8)
    (busy fail : Bool) : Emission :=
  if busy then ⟨sender, none, some .busy⟩ else
  match sender with
  | .exhausted => ⟨.exhausted, none, some .exhausted⟩
  | .ready n =>
    if 2^48 ≤ n then ⟨.exhausted, none, some .exhausted⟩ else
    let next := if n + 1 = 2^48 then Sender.exhausted else .ready (n + 1)
    if fail || c.maxInner < payload.length || 2^80 ≤ epoch then
      ⟨next, none, some .encode⟩
    else ⟨next, some (sealBlock (header c ⟨epoch, n⟩ payload.length) payload), none⟩

/-- Metadata and outer UMessage payload, with extent obtained from the acquired array. -/
structure Envelope where
  /-- Message kind. -/
  kind : UMessageType
  /-- Admitted address before substitution. -/
  source : Uri
  /-- Absent on Publish. -/
  sink : Option Uri
  /-- Payload format. -/
  encoding : Nat
  /-- Creation time from message ID. -/
  idTimeMs : Nat
  /-- Lifetime in milliseconds. -/
  ttlMs : Nat
  /-- Declared payload length. -/
  metadataBytes : Nat
  /-- Complete protected bytes. -/
  outer : Array UInt8
  deriving DecidableEq

/-- Pre-queue physical and metadata validation, then raw empty-authority membership. -/
def preflight (c : Channel) (e : Envelope) : Option Fault :=
  if 32 + c.maxInner < e.outer.size then some .oversized
  else if e.kind ≠ .publish ∨ e.sink ≠ none ∨ e.source.resource ≠ c.resource ∨
      e.metadataBytes ≠ e.outer.size ∨ ¬validSource e.source then some .metadata
  else if e.source.authority.isEmpty ∧ e.source ≠ c.source then some .undeclaredSource
  else none

/-- A positive whole-millisecond TTL expires strictly past the ID-based deadline. -/
def expiry (e : Envelope) (wall : Option Nat) : Option Fault :=
  if e.ttlMs = 0 then none else
  match wall with
  | none => some .clock
  | some now => if e.idTimeMs + e.ttlMs < now then some .expired else none

/-- Split raw bytes only after the constant-time extent check. Empty inner data is present. -/
def parseBlock (raw : Array UInt8) : Option Block :=
  if raw.size < 32 then none else
  let bytes := raw.toList
  some ⟨bytes.take 24, UInt64.ofNat (number ((bytes.drop 24).take 8)), bytes.drop 32⟩

/-- Corruption precedes undeclared ID and then identity mismatch. -/
def checkBlock (c : Channel) (e : Envelope) (b : Block) : Option Fault :=
  if number ((b.header.drop 4).take 4) ≠ e.outer.size ∨ crc (covered b) ≠ b.tag then
    some .corrupt
  else if number (b.header.take 4) ≠ c.derivation.dataId.toNat then some .undeclaredId
  else if tuple c e.source ≠ c.derivation.input then some .mismatch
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
    | none => ⟨updated, some .inner, none, some b⟩
    | some x => ⟨updated, none, some x, some b⟩

/-- Take a pre-admitted sample. Recheck TTL at take without repeating metadata admission. -/
def takeSample (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) : Receipt :=
  match expiry e wall with
  | some why => ⟨h, some why, none, none⟩
  | none =>
    if e.encoding ≠ c.encoding then ⟨h, some .metadata, none, none⟩ else
    match parseBlock e.outer with
    | none => ⟨h, some .corrupt, none, none⟩
    | some b =>
      match checkBlock c e b with
      | some why => ⟨h, some why, none, none⟩
      | none =>
        if busy then
          ⟨refuse { h with complete := false } .busy, some .busy, none, none⟩
        else deliver c h b

/-- Immediate delivery opportunity, composing preflight with take. -/
def receive (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) : Receipt :=
  match preflight c e with
  | some why => ⟨h, some why, none, none⟩
  | none => takeSample c h e wall busy

/-- Independent send event before a raw frame observation. -/
structure Transit where
  /-- Encode timestamp. -/
  sentAt : Nat
  /-- Later observation timestamp. -/
  receivedAt : Nat
  /-- Sending incarnation. -/
  epoch : Nat
  /-- State before consumption. -/
  sender : Sender
  /-- Application encoding before transmission. -/
  original : List UInt8
  /-- Observed envelope. -/
  received : Envelope

/-- Fault model on the parsed bytes of a prior successful encode, with unchanged tag. -/
def OctetTransit (c : Channel) (x : Transit) : Prop :=
  x.sentAt < x.receivedAt ∧ ∃ sent observed,
    (encode c x.epoch x.sender x.original false false).block = some sent ∧
    parseBlock x.received.outer = some observed ∧ observed.tag = sent.tag ∧
    OctetFault (covered sent) (covered observed)

end UPProtocol.Safety
