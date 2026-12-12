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

/-- Private composition agreement. Errors and controls have independently selected detail rules. -/
structure Composition where
  /-- Inner success format. -/
  inner : Format
  /-- Distinct protected identifier. -/
  outer : Nat
  /-- Whole serialized extent limit. -/
  maxExtent : Nat
  /-- Ordinary error grammar. -/
  errorDetail : Codec
  /-- Refusal answer grammar. -/
  controlDetail : Codec
  deriving DecidableEq, Repr

/-- A distinct protected identifier and explicit extent are required at setup. -/
def setup (d : Composition) : Bool :=
  approved d.inner && decide (0xf000 ≤ d.outer ∧ d.outer ≤ 0xfffe ∧
    d.outer ≠ d.inner.encoding ∧ d.outer ≠ 0xf0e2 ∧ d.maxExtent < 2^32)

/-- The enclosing response row determines the inner contract. -/
def details (d : Composition) (result : Nat) : Codec :=
  if result = 0 then d.inner.codec else if result = 1 then d.errorDetail else d.controlDetail

/-- Encode a response under the selected composition without native geometry assumptions. -/
def emitReply (d : Composition) (r : Reply) (value : Bytes) : Except SendError Bytes := do
  if !setup d then throw .encoding
  let some bs := render (details d r.result) value | throw .encoding
  if 48 + bs.length > d.maxExtent then throw .extent
  let front ← replyHeader r (48 + bs.length)
  return front ++ writeBE 8 (crc (front ++ bs)).toNat ++ bs

/-- Verify one correlated reply in its current tenure, including the selected detail policy. -/
def verifyReply {c : Rpc.Client} (_token : Rpc.Claim c) (d : Composition)
    (p : Rpc.Packet) (now : Nat) : Except Rpc.Failure Bytes := do
  if !member c.plan p.sender then throw .membership
  if now > c.deadline then throw .ttl
  if !setup d then throw .setup
  if !p.present || p.encoding != d.outer || p.bytes.length > d.maxExtent then throw .encoding
  let .bound n := bindSource c.plan p.sender | throw .invalidMetadata
  let body := p.bytes.drop 48
  let detail := parse (details d (field p.bytes 29 1)) body
  if !integrity .response p.bytes body detail.isSome then throw (.wire .corrupt)
  if let some why := classifyID n (field p.bytes 0 4) then throw (.wire why)
  if let some why := Rpc.checkEcho ⟨c.clientID,c.sent,p.status⟩ p.bytes then throw why
  let some value := detail | throw .detail
  return value

/-- Post-judgment result. Refusals can commit replay changes even without a value. -/
structure Delivery where
  /-- Committed table and wire decision. -/
  receipt : Replay.Receipt
  /-- Inner read when delivery was allowed. -/
  readback : Option Read
  /-- Source refusal debit and transfer. -/
  sourceCharge : Option Rpc.SourceRefusal

/-- Preserve the exact post-judgment table even across allocation or decoding failures. -/
def receiveValue (d : Composition) (t : Replay.Table) (a : Replay.Arrival)
    (outer : Nat) (present available : Bool) (prior : Bytes) : Delivery :=
  let admitted := {a with
    formatOK :=
      a.formatOK && setup d && present &&
        decide (outer = d.outer ∧ a.payload.length ≤ d.maxExtent)}
  let receipt := Replay.receive t admitted
  let h := if t.plan.key.kind = .request then 48 else 32
  match receipt.stage with
  | .membership => ⟨receipt,none,some (Rpc.rejectSource t.plan.key false)⟩
  | .committed j =>
    if j.refusal.isSome then ⟨receipt,none,none⟩
    else ⟨receipt,read d.inner d.inner.encoding (some (a.payload.drop h)) prior available,none⟩
  | _ => ⟨receipt,none,none⟩

/-- Contiguous send path. A failed reservation cannot advance the next unused number. -/
def sendProtected (d : Composition) (s : Sender) (rpc : Bool) (value : Bytes) :
    Sender × Except SendError Bytes :=
  if !setup d then (s,.error .encoding)
  else match reserve s with
    | .error why => (s,.error why)
    | .ok locked =>
      match render d.inner.codec value with
      | none => finish locked rpc none
      | some body =>
        if (if rpc then 48 else 32) + body.length > d.maxExtent then
          ({locked with busy := false},.error .extent)
        else finish locked rpc (some body)

/-- Reply result retains the call, the optional value and the exclusive source debit. -/
structure Response where
  /-- Same call tenure after releasing any arrival claim. -/
  call : Rpc.Client
  /-- Result of checking a correlated arrival, absent for a failed tie. -/
  result : Option (Except Rpc.Failure Bytes)
  /-- Route accounting and return for a membership refusal. -/
  charge : Option Rpc.SourceRefusal

/-- Linearized check and release. A failed tie cannot record a refusal in a reused call. -/
def receiveReply (c : Rpc.Client) (tie : Rpc.Tenure) (d : Composition)
    (pkt : Rpc.Packet) (now : Nat) : Response :=
  match Rpc.correlate c tie with
  | none => ⟨c,none,none⟩
  | some token =>
    match verifyReply token d pkt now with
    | .error why =>
      let charge := if why = .membership then some (Rpc.rejectSource c.plan.key false) else none
      ⟨Rpc.refuse token why,some (.error why),charge⟩
    | .ok bs => ⟨Rpc.accept token pkt.bytes,some (.ok bs),none⟩

end UPProtocol.Wires.Serialized
