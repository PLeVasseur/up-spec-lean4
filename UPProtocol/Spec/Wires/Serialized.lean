import UPProtocol.Spec.Wires.Rpc
import UPProtocol.Spec.Wires.Slots
import UPProtocol.Spec.Wires.Xcdr

/-!
# Checked formats, storage and protected delivery

## Main definitions
send and read use fixed formats. receiveValue commits replay before inner decode.

## Main theorems
read_counted and committed_on_failure separate complete input from storage and replay.

## up-spec References
* up-l1/wires/serialized/format-and-encoding.adoc (req~wire-serialized-one-format~1)
* up-l1/wires/serialized/decoding-refusals-and-examples.adoc
  (req~wire-serialized-decode-input-only~1)
-/

namespace UPProtocol.Wires.Serialized

open E2E

/-- The four portable serialized-wire refusal causes. -/
inductive Failure where
  /-- Value outside the format. -/
  | unrepresentable
  /-- Insufficient route or write storage size. -/
  | tooLarge
  /-- Not a complete encoding. -/
  | invalidInput
  /-- Declared allocation failed. -/
  | allocationFailed
  deriving DecidableEq, Repr

/-- Status mapping at the Language Library boundary. -/
def Failure.status : Failure → UCode
  | .unrepresentable | .invalidInput => .invalidArgument
  | .tooLarge => .outOfRange
  | .allocationFailed => .resourceExhausted

/-- Protected send failures at the serialized boundary. Setup and sequence errors stay distinct. -/
def sendRefusal : SendError → Option Failure
  | .allocationFailed => some .allocationFailed
  | .unrepresentable => some .unrepresentable
  | .extent => some .tooLarge
  | _ => none

/-- Only inner decoding failures enter the serialized status mapping. -/
def readRefusal : Rpc.Failure → Option Failure
  | .allocationFailed => some .allocationFailed
  | .invalidInput => some .invalidInput
  | _ => none

/-- Two explicit example contracts. A raw string can encode a present empty value. -/
inductive Codec where
  /-- Four-byte LE length and exact body. -/
  | counted
  /-- All supplied bytes. -/
  | raw
  deriving DecidableEq, Repr

/-- A private agreement fixes the inner format, version and declared allocation sites. -/
structure Format where
  /-- Fixed wire grammar. -/
  codec : Codec
  /-- Deployment identifier. -/
  encoding : Nat
  /-- Declared format revision. -/
  version : Nat
  /-- Write allocation point exists. -/
  allocateWrite : Bool
  /-- Read allocation point exists. -/
  allocateRead : Bool
  deriving DecidableEq, Repr

/-- This deployment models version 1, with 0xF001 reserved locally for counted strings. -/
def approved (f : Format) : Bool :=
  decide (f.version = 1 ∧
    f.encoding = (if f.codec = .counted then 0xf001 else 0xf002))

/-- Four-byte LE byte count, checked before narrowing. -/
def render (k : Codec) (value : Bytes) : Option Bytes :=
  match k with
  | .raw => some value
  | .counted =>
    if value.length < 2^32 then some (writeLE 4 value.length ++ value) else none

/-- A complete parser checks the entire remaining slice before reserving a result. -/
def parse (k : Codec) (bs : Bytes) : Option Bytes :=
  match k with
  | .raw => some bs
  | .counted =>
    if 4 ≤ bs.length ∧ readLE (bs.take 4) = bs.length - 4 then some (bs.drop 4) else none

/-- Write grant with prior contents and an independent route size bound. -/
structure Grant where
  /-- Writable extent. -/
  capacity : Nat
  /-- Route payload ceiling. -/
  bound : Nat
  /-- Prior carrier contents. -/
  storage : Bytes
  deriving DecidableEq, Repr

/-- A send returns the entire grant. Only a committed prefix may be transmitted. -/
structure Write where
  /-- Carrier after finishing. -/
  storage : Bytes
  /-- Published prefix length on success. -/
  sent : Option Nat := none
  /-- Codec refusal if any. -/
  failure : Option Failure := none
  /-- Outstanding temporary allocation. -/
  held : Bool := false
  deriving Repr, DecidableEq

/-- Setup failure is outside the four codec statuses. Every failed write releases the grant. -/
def send (f : Format) (g : Grant) (value : Bytes) (available : Bool) : Option Write :=
  if !approved f then none
  else
    let bad := fun why => some (Write.mk g.storage none (some why) false)
    match render f.codec value with
    | none => bad .unrepresentable
    | some bs =>
      if bs.length > g.bound ∨ bs.length > g.capacity then bad .tooLarge
      else if f.allocateWrite && !available then bad .allocationFailed
      else some {storage := bs ++ g.storage.drop bs.length, sent := some bs.length}

/-- An owned value or a typed read refusal with cleanup and prior value preserved. -/
structure Read where
  /-- New owned bytes or preserved prior value. -/
  value : Bytes
  /-- Decode refusal if any. -/
  failure : Option Failure := none
  /-- Outstanding temporary allocation. -/
  held : Bool := false
  deriving Repr, DecidableEq

/-- Input admission is separate from parsing. Write capacity never constrains reads. -/
def read (f : Format) (enc : Nat) (input : Option Bytes) (prior : Bytes)
    (available : Bool) : Option Read := do
  guard (approved f ∧ f.encoding = enc)
  let bs ← input
  match parse f.codec bs with
  | none => return {value := prior, failure := some .invalidInput}
  | some value =>
    if f.allocateRead && !available then
      return {value := prior, failure := some .allocationFailed}
    return {value}

/-- An explicit resource boundary after XCDR2 byte acceptance. -/
def readXcdr (e : XCDR2.Endpoint) (bs : Bytes) (allocationAvailable : Bool) :
    Except Failure XCDR2.Value :=
  match XCDR2.decode e bs with
  | none => .error .invalidInput
  | some v => if allocationAvailable then .ok v else .error .allocationFailed

/-- A same-type inner wire. Functions and size claims are supplied by its format contract.
The two adapters below reuse the complete checked decoders, including XCDR2 evolution. -/
structure Contract (α : Type) where
  /-- Setup validation for the supplied grammar and version. -/
  valid : Bool
  /-- Agreed inner identifier. -/
  encoding : Nat
  /-- Minimum complete output extent, without the E2E header. -/
  minimum : Nat
  /-- Exact maximum if the inner format declares one. -/
  maximum : Option Nat
  /-- Checked encoder. -/
  encode : α → Option Bytes
  /-- Whole-input decoder. -/
  decode : Bytes → Option α
  /-- Declared fallible encoding site. -/
  allocateWrite : Bool
  /-- Declared fallible decoding site. -/
  allocateRead : Bool

/-- Both string grammars accept an empty value. Only counted strings need a length word. -/
def bytesContract (f : Format) : Contract Bytes :=
  ⟨approved f,f.encoding,if f.codec = .raw then 0 else 4,none,
    render f.codec,parse f.codec,f.allocateWrite,f.allocateRead⟩

/-- An XCDR2 writer has one exact extent. Reader alternatives are checked separately. -/
def xcdrContract (e : XCDR2.Endpoint) (id : Nat) (writeAlloc readAlloc : Bool) :
    Contract XCDR2.Value :=
  let size := XCDR2.extent e.reader
  ⟨XCDR2.ready e && decide (0xf000 ≤ id ∧ id ≤ 0xfffe),id,size,some size,
    XCDR2.encode e.maxSize e.reader,XCDR2.decode e,writeAlloc,readAlloc⟩

/-- The same deployment binds native and serialized assignments. Error and control grammar
absence means header only, distinct from a present empty raw string. -/
structure Composition (α : Type) where
  /-- Success contract. -/
  inner : Contract α
  /-- Deployment scope. -/
  deployment : Rpc.Deployment
  /-- Distinct protected identifier. -/
  outer : Nat
  /-- Selected header at setup. -/
  kind : Kind
  /-- Format ceiling including header. -/
  maxExtent : Nat
  /-- Separate operational sending limit, possibly smaller. -/
  routeBound : Nat
  /-- Ordinary error body policy. -/
  errorDetail : Option Format := none
  /-- Advisory and final refusal body policy. -/
  controlDetail : Option Format := none

variable {α : Type}

/-- Reject unusable extents before reservation (req~ssr-e2e-max-length-stated~1).
An exact-size success contract with optional details has a separate maximum per row. -/
def setup (d : Composition α) : Bool :=
  let h := headerSize d.kind
  let fits := fun n => decide (h + n ≤ d.maxExtent ∧ h + n ≤ d.routeBound)
  let valid := fun f : Format => approved f && fits (bytesContract f).minimum
  d.inner.valid && d.deployment.valid && decide (d.outer ∈ d.deployment.serialized ∧
    d.outer ≠ d.inner.encoding ∧ d.maxExtent < 2^32) && fits d.inner.minimum &&
    d.inner.maximum.all (fun n => decide (h + n = d.maxExtent)) &&
    (d.kind != .response || (d.errorDetail.all valid && d.controlDetail.all valid))

/-- Checked body construction. A declared write failure produces no bytes. -/
def encodeBody (k : Contract α) (value : α) (available : Bool) : Except SendError Bytes := do
  let some bs := k.encode value | throw .unrepresentable
  if bs.length < k.minimum || k.maximum.any (fun n => bs.length > n) then throw .extent
  if k.allocateWrite && !available then throw .allocationFailed
  return bs

/-- Validation precedes publication. An exhausted declared site is not malformed input. -/
def decodeBody (k : Contract α) (bs : Bytes) (available : Bool) : Except Rpc.Failure α :=
  match k.decode bs with
  | none => .error .invalidInput
  | some v =>
    if k.allocateRead && !available then .error .allocationFailed else .ok v

/-- A response carries a success value or the applicable optional error/control detail. -/
inductive Body (α : Type) where
  /-- Ordinary successful value. -/
  | value (v : α)
  /-- Body of an error or refusal answer. -/
  | detail (bytes : Option Bytes)

/-- A valid tuple chooses its own grammar independently of the inner success type. -/
def details (d : Composition α) (result : Nat) : Option Format :=
  if result = 1 then d.errorDetail else d.controlDetail

/-- Response creation has no counter. A failed allocation yields no partial payload. -/
def emitReply (d : Composition α) (r : Reply) (input : Body α) (available : Bool) :
    Except SendError Bytes := do
  if !setup d || d.kind != .response then throw .encoding
  let bs ← match r.result, input with
    | 0, .value v => encodeBody d.inner v available
    | 0, .detail _ | _, .value _ => throw .response
    | _, .detail v =>
      match details d r.result, v with
      | none, none => pure []
      | some f, some bytes => encodeBody (bytesContract f) bytes available
      | _, _ => throw .response
  if 48 + bs.length > d.maxExtent ∨ 48 + bs.length > d.routeBound then throw .extent
  let front ← replyHeader r (48 + bs.length)
  return front ++ writeBE 8 (crc (front ++ bs)).toNat ++ bs

/-- Select composition shape before identity, then parse the complete inner encoding only
after ID, echo and status checks (req~wire-e2e-common-corrupt-excluded-combinations~1).
A forbidden body is corrupt. Malformed contents under an admitted grammar are inner failure. -/
def checkReply (c : Rpc.Client) (d : Composition α) (p : Rpc.Packet) (available : Bool) :
    Except Rpc.Failure (Rpc.Outcome α) := do
  if !setup d || d.kind != .response then throw .setup
  let .bound n := bindSource c.plan p.sender | throw .invalidMetadata
  let body := p.bytes.drop 48
  let row := field p.bytes 29 1
  let detail := details d row
  let allowed := row == 0 || detail.isSome || body.isEmpty
  if !integrity .response p.bytes body allowed then throw (.wire .corrupt)
  if let some why := classifyID n (field p.bytes 0 4) then throw (.wire why)
  if let some why := Rpc.checkEcho ⟨c.clientID,c.sent,p.status⟩ p.bytes then throw why
  if row = 0 then return .value (← decodeBody d.inner body available)
  let decoded ← detail.mapM (fun f => decodeBody (bytesContract f) body available)
  if row = 1 then return .ordinary p.status decoded
  let kind := field p.bytes 32 1
  return if row = 2 then .finalRejection kind else .advisory kind

/-- Post-judgment result. A failed inner read publishes no value and preserves replay. -/
structure Delivery (α : Type) where
  /-- Committed table and wire decision. -/
  receipt : Replay.Receipt
  /-- Inner read only on successful E2E delivery. -/
  readback : Option (Except Rpc.Failure α)
  /-- One route debit and disposition on refusal. -/
  charge : Option Rpc.Charge
  /-- Common gates actually entered. -/
  gates : List Rpc.Gate

/-- Inner processing is reachable only from the successful commit branch. -/
def ingress (d : Composition α) (t : Replay.Table) (a : Replay.Arrival) (outer : Nat)
    (present : Bool) : Rpc.Screen Replay.Receipt :=
  Rpc.screen t.plan a.sender (fun _ => a.onTime) (fun _ => present && outer == d.outer)
    (fun _ =>
      if !setup d || d.kind != Replay.incoming t.plan.key then ⟨t,.setup⟩
      else Replay.receive t a)

/-- Preserve the original table on every early failure. -/
def receiptOf (t : Replay.Table) : Rpc.Screen Replay.Receipt → Replay.Receipt
  | .missing => ⟨t,.membership⟩
  | .expired => ⟨t,.ttl⟩
  | .unprotected => ⟨t,.unprotected⟩
  | .checked r => r

/-- Single route refusal name. Lock contention has no counter judgment. -/
def stopped : Replay.Stage → Option Rpc.Failure
  | .setup => some .setup
  | .membership => some .membership
  | .metadata => some .invalidMetadata
  | .ttl => some .ttl
  | .encoding => some .encoding
  | .unprotected => some .unprotected
  | .integrity why => some (.wire why)
  | .contended => some (.replay .contended)
  | .committed j => j.refusal.map Rpc.Failure.replay
  | .acquired => none

/-- A decode error is charged to the element, never a second wire judgment. -/
def receiveValue (d : Composition α) (t : Replay.Table) (a : Replay.Arrival)
    (outer : Nat) (present available : Bool) : Delivery α :=
  let q := ingress d t a outer present
  let r := receiptOf t q
  let readback := match r.stage with
    | .committed j =>
      if j.refusal.isSome then none
      else some (decodeBody d.inner (a.payload.drop (headerSize d.kind)) available)
    | _ => none
  let cause := match readback with
    | some (.error why) => some why
    | _ => stopped r.stage
  ⟨r,readback,cause.map (Rpc.debit t.plan.key),q.trace⟩

/-- Invalid setup cannot reserve. Any later failure consumes the reserved counter. -/
def sendProtected (d : Composition α) (s : Sender) (v : α) (available : Bool) :
    Sender × Except SendError Bytes :=
  if !setup d || d.kind == .response then (s,.error .encoding)
  else match reserve s with
    | .error why => (s,.error why)
    | .ok locked =>
      let fail := fun why => ({locked with busy := false}, Except.error why)
      match encodeBody d.inner v available with
      | .error why => fail why
      | .ok bs =>
        let n := headerSize d.kind + bs.length
        if n > d.maxExtent ∨ n > d.routeBound then fail .extent
        else finish locked (d.kind == .request) (some bs)

/-- A failed tie cannot report an outcome or change the reused call. -/
structure Response (α : Type) where
  /-- Updated call including terminal timeout. -/
  update : Rpc.Update
  /-- Accepted result or a named refusal after correlation. -/
  result : Option (Except Rpc.Failure (Rpc.Outcome α))
  /-- One disposition for the entire refused frame. -/
  charge : Option Rpc.Charge
  /-- Ordered trace after a successful tie. -/
  gates : List Rpc.Gate

/-- Correlation and raw admission precede both the clock and all codec work. -/
def receiveReply (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition α)
    (pkt : Rpc.Packet) (now : Nat) (available : Bool) : Response α :=
  match Rpc.correlate c tie with
  | none => ⟨{call := c},none,none,[]⟩
  | some token =>
    let q := Rpc.screen c.plan pkt.sender (fun _ => isWithinDeadline now c.deadline)
      (fun _ => pkt.present && pkt.encoding == d.outer)
      (fun _ => checkReply c d pkt available)
    let result := match q with
      | .missing => .error .membership
      | .expired => .error .ttl
      | .unprotected => .error .unprotected
      | .checked result => result
    let charge := match result with
      | .error why => some (Rpc.debit c.plan.key why)
      | .ok _ => none
    ⟨Rpc.step c (some now) (.arrival token result),some result,charge,q.trace⟩

end UPProtocol.Wires.Serialized
