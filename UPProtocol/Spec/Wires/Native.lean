import UPProtocol.Spec.Wires.Rpc

/-!
# Checked native layout and closed wire shapes

## Main definitions
setup validates the released layout. assess gates storage, selection, identity and protection.

## Main theorems
span_correspondence and selected_value connect meaningful bytes to protected shapes.

## up-spec References
* up-l1/wires/native/layout-and-abi.adoc (req~wire-native-agreement~1)
* up-l1/wires/e2e-profile-v1/native-profile-v1.adoc (req~wire-e2e-native-span-exact~1)
-/

namespace UPProtocol.Wires.Native

open E2E

/-- Scalar types with no forbidden bit patterns. Resource-bearing types have no constructor. -/
inductive Atom where
  /-- 8-bit unsigned integer. -/
  | u8
  /-- 8-bit signed integer. -/
  | i8
  /-- 16-bit unsigned integer. -/
  | u16
  /-- 16-bit signed integer. -/
  | i16
  /-- 32-bit unsigned integer. -/
  | u32
  /-- 32-bit signed integer. -/
  | i32
  /-- 32-bit IEEE bit pattern. -/
  | f32
  /-- 64-bit unsigned integer. -/
  | u64
  /-- 64-bit signed integer. -/
  | i64
  /-- 64-bit IEEE bit pattern. -/
  | f64
  deriving DecidableEq, Repr

/-- Required scalar widths, independent of supplied layout evidence. -/
def width : Atom → Nat
  | .u8 | .i8 => 1
  | .u16 | .i16 => 2
  | .u32 | .i32 | .f32 => 4
  | .u64 | .i64 | .f64 => 8

/-- Half-open meaningful interval, relative to the beginning of a native value. -/
structure Span where
  /-- First byte relative to the value. -/
  offset : Nat
  /-- Number of bytes. -/
  size : Nat
  deriving DecidableEq, Repr

/-- Recursive descriptors preserve aggregate placement and both alternatives of a union. -/
inductive Layout where
  /-- No readable fields. -/
  | empty
  /-- Scalar or fixed array with independently stated byte count. -/
  | scalar (atom : Atom) (count bytes : Nat)
  /-- Nested field with relative placement. -/
  | field (name : String) (offset size alignment : Nat) (child : Layout)
  /-- Disjoint sibling declarations. -/
  | pair (left right : Layout)
  /-- Equal-coverage alternatives with the first as read projection. -/
  | union (first second : Layout)
  deriving DecidableEq, Repr

/-- One leaf of a checked flattened declaration. -/
structure Leaf where
  /-- Complete nested name. -/
  path : List String
  /-- Type of each scalar. -/
  kind : Atom
  /-- Physical positions in the value. -/
  range : Span
  deriving DecidableEq, Repr

/-- Positions in a half-open span. -/
def positions (s : Span) : List Nat := List.range' s.offset s.size

/-- Ordered set of readable field bytes, independent of the released CRC record. -/
def readable (fs : List Leaf) : List Nat :=
  (fs.flatMap fun f => positions f.range).mergeSort

/-- Validate recursive sizes and field identities. Union alternatives must cover the same bytes. -/
def flatten (p : List String) (base room : Nat) : Layout → Option (List Leaf)
  | .empty => some []
  | .scalar k count n => do
    guard (n = width k * count ∧ 0 < count ∧ n = room)
    return [⟨p,k,⟨base,n⟩⟩]
  | .field name off n align child => do
    guard (off + n ≤ room ∧ align > 0 ∧ (base + off) % align = 0)
    flatten (p ++ [name]) (base + off) n child
  | .pair a b => do
    let fs := (← flatten p base room a) ++ (← flatten p base room b)
    guard (fs.map Leaf.path).Nodup
    guard ((readable fs).Pairwise (· < ·))
    return fs
  | .union a b => do
    let fs ← flatten p base room a
    let gs ← flatten p base room b
    guard (readable fs = readable gs)
    return fs

/-- The identity compares the original recursive declaration, including alternative layouts. -/
structure Identity where
  /-- Agreed type name. -/
  typeID : String
  /-- ABI size. -/
  size : Nat
  /-- Required alignment. -/
  alignment : Nat
  /-- Complete recursive descriptor. -/
  layout : Layout
  /-- ABI fingerprint. -/
  abi : String
  /-- Scalar byte order. -/
  littleEndian : Bool
  deriving DecidableEq, Repr

/-- Released profile evidence is bound to one layout, ABI and composition identifier. -/
structure Release where
  /-- Bound layout and ABI. -/
  identity : Identity
  /-- Bound composition ID. -/
  encoding : Nat
  /-- Released merged span map. -/
  spans : List Span
  deriving DecidableEq, Repr

/-- Agreement fixed at setup. A selector hash is checked only under a declared policy. -/
structure Agreement where
  /-- Deployment route name. -/
  route : String
  /-- Agreed descriptor. -/
  expected : Identity
  /-- Independent local build descriptor. -/
  built : Identity
  /-- Agreed outer identifier. -/
  encoding : Nat
  /-- Released protection record. -/
  release : Option Release
  /-- Current peer generation. -/
  peerGeneration : Nat
  /-- Optional deployment hash requirement. -/
  requiredHash : Option Nat := none
  deriving DecidableEq, Repr

/-- Every rejected setup identifies the affected route and type. -/
inductive SetupCause where
  /-- Built type or recursive placement rejected. -/
  | layout
  /-- Encoding not available for origin. -/
  | identifier
  /-- Possible Value exceeds 8192 bytes. -/
  | extent
  /-- Missing or inconsistent release. -/
  | spans
  deriving DecidableEq, Repr

/-- A named binding failure. -/
structure SetupIssue where
  /-- Affected route. -/
  route : String
  /-- Affected native type. -/
  typeID : String
  /-- Rejected condition. -/
  cause : SetupCause
  deriving DecidableEq, Repr

/-- Geometric alignment is computed using unbounded positive-size arithmetic. -/
def offset (a : Agreement) (h : Nat) : Nat :=
  let align := a.expected.alignment
  ((h + align - 1) / align) * align

/-- Outer extent E, checked for all possible Value shapes at setup. -/
def extent (a : Agreement) (h : Nat) : Nat := offset a h + a.expected.size

/-- Released spans are nonempty, contained, in order, disjoint and maximally merged. -/
def ordered (size next : Nat) : List Span → Bool
  | [] => true
  | s :: ss =>
    decide (next ≤ s.offset ∧ 0 < s.size ∧ s.offset + s.size ≤ size) &&
      ordered size (s.offset + s.size + 1) ss

/-- The released coverage agrees exactly with the checked leaves in increasing offset order. -/
def complete (a : Agreement) (r : Release) (fs : List Leaf) : Bool :=
  decide (r.identity = a.expected ∧ r.encoding = a.encoding) &&
    ordered a.expected.size 0 r.spans && decide (r.spans.flatMap positions = readable fs)

/-- Zero denotes a plain contract, with no E2E span requirement or 8192 ceiling. -/
def setup (a : Agreement) (h : Nat) : Option SetupIssue :=
  let bad := fun why => some (SetupIssue.mk a.route a.expected.typeID why)
  if a.expected ≠ a.built ∨ a.expected.alignment = 0 then bad .layout
  else if ¬(0xf000 ≤ a.encoding ∧ a.encoding ≤ 0xfffe ∨ (h = 0 ∧ a.encoding = 0)) then
    bad .identifier
  else if h ≠ 0 ∧ extent a h > 8192 then bad .extent
  else match flatten [] 0 a.expected.size a.expected.layout with
    | none => bad .layout
    | some fs =>
      if h = 0 then none
      else match a.release with
        | none => bad .spans
        | some r => if complete a r fs then none else bad .spans

/-- The observed peer identity must belong to this generation of the agreed writer. -/
structure Writer where
  /-- Observed layout and ABI. -/
  identity : Identity
  /-- Observed peer generation. -/
  generation : Nat
  /-- Optional lookup selector. -/
  hash : Option Nat := none
  deriving DecidableEq, Repr

/-- Physical and acquisition evidence before any header or field access. -/
structure Frame where
  /-- Physical payload and metadata. -/
  packet : Rpc.Packet
  /-- Acquired address. -/
  base : Nat
  /-- Available bytes. -/
  capacity : Nat
  /-- Writer evidence when applicable. -/
  writer : Option Writer
  /-- Storage lease generation. -/
  generation : Nat
  /-- Length of initialized prefix. -/
  initialized : Nat
  /-- Acquisition excludes racing writes. -/
  exclusive : Bool := true
  deriving DecidableEq, Repr

/-- An ingress checks replay. A response belongs to one current client tenure. -/
inductive Mode where
  /-- Unprotected native. -/
  | plain
  /-- Protected non-response ingress. -/
  | ingress (t : Replay.Table)
  /-- Protected response with observed call tie. -/
  | reply (call : Rpc.Client) (tie : Rpc.Tenure)

/-- H is fixed by the route, never inferred from payload bytes. -/
def header : Mode → Nat
  | .plain => 0
  | .ingress t => if t.plan.key.kind = .request then 48 else 32
  | .reply _ _ => 48

/-- Geometry selects an access branch, not the final verdict. -/
inductive Branch where
  /-- Check inner storage and writer. -/
  | value
  /-- No inner access. -/
  | headerOnly
  deriving DecidableEq, Repr

/-- Consult result and status only when P = E = H. Undefined rows still reach the wire. -/
def selectResponse (e : Nat) (bs : Bytes) : Option Branch :=
  if bs.length = 48 then
    if e = 48 ∧ field bs 29 1 = 0 ∧ field bs 30 2 = 0 then some .value
    else some .headerOnly
  else if bs.length = e then some .value else none

/-- Reject non-admitted P before touching the selector fields. -/
def select (m : Mode) (a : Agreement) (bs : Bytes) : Option Branch :=
  let e := extent a (header m)
  match m with
  | .reply _ _ => selectResponse e bs
  | _ => if bs.length = e then some .value else none

/-- Four value labels include plain native. The other three labels have no view. -/
inductive Shape where
  /-- Unprotected native payload. -/
  | plainValue
  /-- Protected topic or notification. -/
  | topicValue
  /-- Protected RPC request. -/
  | requestValue
  /-- Ordinary successful response. -/
  | responseValue
  /-- Ordinary error without value. -/
  | failed
  /-- Final wire refusal. -/
  | finalControl
  /-- Advisory wire refusal. -/
  | advisoryControl
  deriving DecidableEq, Repr

/-- Only a verified Value branch exposes native fields. -/
def Shape.value : Shape → Bool
  | .plainValue | .topicValue | .requestValue | .responseValue => true
  | _ => false

/-- Each preflight, integrity, echo, status and replay failure is distinguishable. -/
inductive Refusal where
  /-- Route setup issue. -/
  | setup (issue : SetupIssue)
  /-- Call tenure mismatch. -/
  | tie
  /-- Undeclared raw source. -/
  | membership
  /-- Invalid metadata or plan. -/
  | metadata
  /-- Missed acceptance event. -/
  | deadline
  /-- Incorrect payload identifier. -/
  | encoding
  /-- Storage check failed. -/
  | storage
  /-- Extent outside admitted set. -/
  | length
  /-- Writer check failed. -/
  | writer
  /-- E2E integrity or identity failure. -/
  | wire (fault : Fault)
  /-- Request echo mismatch. -/
  | echo
  /-- Status echo mismatch. -/
  | outerStatus
  /-- Sender slot refusal. -/
  | replay (cause : Replay.Cause)
  deriving DecidableEq, Repr

/-- Successful wire shape or a precise reason, with optional state change and owner transfer. -/
structure Report where
  /-- Exact failure or verified shape. -/
  outcome : Except Refusal Shape
  /-- Optional replay transaction. -/
  update : Option Replay.Receipt := none
  /-- Exclusive source debit and return. -/
  sourceCharge : Option Rpc.SourceRefusal := none

/-- A refusal has no replay update unless it follows an actual attempt. -/
def reject (why : Refusal) : Report := {outcome := .error why}

/-- The complete layout and ABI compare even when optional hash selectors agree. -/
def matchesWriter (a : Agreement) (w : Writer) : Bool :=
  decide (w.identity = a.expected ∧ w.generation = a.peerGeneration) &&
    a.requiredHash.all (fun n => decide (w.hash = some n))

/-- The original or copied storage is aligned. A zero-sized plain value needs no base address. -/
def storageOK (a : Agreement) (f : Frame) : Bool :=
  let n := f.packet.bytes.length
  f.packet.present && f.exclusive &&
    decide (n ≤ f.capacity ∧ n ≤ f.initialized ∧ f.base % a.expected.alignment = 0)

/-- Concatenate spans from the physical value, excluding internal and external padding. -/
def meaningful (a : Agreement) (h : Nat) (bs : Bytes) : Bytes :=
  let spans := (a.release.map Release.spans).getD []
  spans.flatMap fun s => (bs.drop (offset a h + s.offset)).take s.size

private def ingress (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet) : Report := Id.run do
  let .bound n := bindSource t.plan pkt.sender | return reject .metadata
  let p := t.policy n.expected
  if !Replay.eligible p || !Replay.onRoute t.plan.key p.route then return reject .metadata
  let k := p.route.kind
  let bs := pkt.bytes
  if !integrity k bs (meaningful a (headerSize k) bs) true then return reject (.wire .corrupt)
  if let some why := classifyID n (field bs 0 4) then return reject (.wire why)
  let receipt := Replay.transact t n.expected (stamp bs)
  let value := if p.route = .topic then Shape.topicValue else .requestValue
  let outcome := match receipt.stage with
    | .committed j => match j.refusal with
      | none => .ok value
      | some why => .error (.replay why)
    | _ => .error (.replay .contended)
  return ⟨outcome,some receipt,none⟩

private def reply (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet) (br : Branch) :
    Report := Id.run do
  let .bound n := bindSource c.plan pkt.sender | return reject .metadata
  let bs := pkt.bytes
  let result := field bs 29 1
  let inner := if br = .value then meaningful a 48 bs else []
  let row := decide (br = .value ↔ result = 0)
  if !integrity .response bs inner row then return reject (.wire .corrupt)
  if let some why := classifyID n (field bs 0 4) then return reject (.wire why)
  match Rpc.checkEcho ⟨c.clientID,c.sent,pkt.status⟩ bs with
  | some .echo => return reject .echo
  | some _ => return reject .outerStatus
  | none =>
    let shape := match result with
      | 0 => Shape.responseValue
      | 1 => .failed
      | 2 => .finalControl
      | _ => .advisoryControl
    return {outcome := .ok shape}

/-- No caller controls coverage. Writer evidence is unnecessary on the header-only branch. -/
def assess (m : Mode) (a : Agreement) (f : Frame) (onTime : Bool) : Report := Id.run do
  if let some issue := setup a (header m) then return reject (.setup issue)
  let pkt := f.packet
  let plan ← match m with
    | .plain => pure none
    | .ingress t => pure (some t.plan)
    | .reply c tie => do
      if (Rpc.correlate c tie).isNone then return reject .tie
      pure (some c.plan)
  if let some p := plan then
    if !member p pkt.sender then
      return ⟨.error .membership, none, some (Rpc.rejectSource p.key false)⟩
  if !onTime then return reject .deadline
  if pkt.encoding != a.encoding then return reject .encoding
  if !storageOK a f then return reject .storage
  let some br := select m a pkt.bytes | return reject .length
  if br = .value then
    if !f.writer.any (matchesWriter a) then return reject .writer
    if (f.base + offset a (header m)) % a.expected.alignment != 0 then return reject .storage
  match m with
  | .plain => return {outcome := .ok .plainValue}
  | .ingress t => return ingress t a pkt
  | .reply c _ => return reply c a pkt br

/-- Produce exactly the checked native reply shape. Empty Value and header only are distinct. -/
def emitReply (a : Agreement) (r : Reply) (body : Option Bytes) : Except SendError Bytes := do
  if (setup a 48).isSome then throw .encoding
  let inner ← match body with
    | none => do
      if r.result = 0 then throw .response
      pure []
    | some bs => do
      if r.result ≠ 0 ∨ bs.length ≠ a.expected.size then throw .response
      pure (List.replicate (offset a 48 - 48) 0 ++ bs)
  let front ← replyHeader r (48 + inner.length)
  let covered := if body.isSome then meaningful a 48 (List.replicate 48 0 ++ inner) else []
  return front ++ writeBE 8 (crc (front ++ covered)).toNat ++ inner

/-- Finish a reserved native origin encode. Failures never roll back counters. -/
def emitValue (a : Agreement) (s : Sender) (rpc : Bool) (body : Bytes) :
    Sender × Except SendError Bytes :=
  let h := if rpc then 48 else 32
  ({s with busy := false}, do
    let some o := reserved s | throw .idle
    if (setup a h).isSome || body.length != a.expected.size then throw .encoding
    let front := originHeader o (.ofNat 32 (extent a h)) rpc
    let inner := List.replicate (offset a h - h) 0 ++ body
    let data := meaningful a h (List.replicate h 0 ++ inner)
    return front ++ writeBE 8 (crc (front ++ data)).toNat ++ inner)

/-- Preserve the precise wire report when also updating the client's last-refusal record. -/
def callCause : Refusal → Rpc.Failure
  | .setup _ => .setup
  | .membership => .membership
  | .deadline => .ttl
  | .wire why => .wire why
  | .echo => .echo
  | .outerStatus => .outerStatus
  | .encoding | .length => .encoding
  | _ => .invalidMetadata

/-- Serialize a native response with the tenure tie. An unsuccessful tie writes no call. -/
def receiveReply (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Nat) : Rpc.Client × Report :=
  match Rpc.correlate c tie with
  | none => (c,reject .tie)
  | some token =>
    let result := assess (.reply c tie) a f (isWithinDeadline now c.deadline)
    let next := match result.outcome with
      | .error why => Rpc.refuse token (callCause why)
      | .ok _ => Rpc.accept token f.packet.bytes
    (next,result)

end UPProtocol.Wires.Native
