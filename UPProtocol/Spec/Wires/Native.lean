import UPProtocol.Spec.Wires.Rpc

/-!
# Checked native layout and closed wire shapes

## Main definitions
setup validates the released layout. `precopy` is the ordered pre-copy native admission on
acquired control data and metadata (encoding exits, legal access, one admitted-extent
comparison, then the definite-Value identity rule `valueIdentity`); `postcopy` consumes the
carried extent, selects the equal-extent (`E = H`) branch from the private header and applies the
identity rule to that Value only. `preflight` composes both. assess gates storage, selection,
identity and protection, and records the staged extent so a copy route copies only after
`precopy` passed.

## Main theorems
span_correspondence and selected_value connect meaningful bytes to protected shapes.
`preflight_header_only_unaligned_admitted` and `preflight_value_unaligned_refused` check the
header-only versus Value alignment boundary of `req~wire-native-agreement~3`.

## up-spec References
* up-l1/wires/native/layout-and-abi.adoc (req~wire-native-agreement~3)
* up-l1/wires/e2e-profile-v1/native-profile-v1.adoc (req~wire-e2e-native-span-exact~1)
* up-l1/wires/native/in-place-and-bounds.adoc
  (req~wire-native-copy-route-identity-validation-before-exposure~3)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc (req~wire-e2e-common-refusal-by-name~1)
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

/-- Half-open occupied storage, including inner padding. Pair order is declaration
order. An aggregate cannot borrow its sibling's padding. -/
def footprint (room align : Nat) : Layout → Option (Nat × Nat)
  | .empty => if room = 0 then some (0, 0) else none
  | .scalar k n bytes => do
    guard (0 < n ∧ bytes = room ∧ width k * n = bytes ∧ width k ≤ align)
    return (0, room)
  | .field name off n a child => do
    guard (!name.isEmpty && 0 < a && (a &&& (a - 1)) == 0)
    guard (a ≤ align ∧ off % a = 0 ∧ 0 < n ∧ n % a = 0 ∧ off + n ≤ room)
    guard (footprint n a child).isSome
    return (off, off + n)
  | .pair l r => do
    let x ← footprint room align l
    let y ← footprint room align r
    guard (x.2 ≤ y.1)
    return (x.1, y.2)
  | .union l r => do
    let x ← footprint room align l
    let y ← footprint room align r
    guard (x = y)
    return x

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

/-- Check placement independently of the declared meaningful-byte coverage. -/
def Identity.structured (i : Identity) : Bool :=
  0 < i.alignment && (i.alignment &&& (i.alignment - 1)) == 0 &&
    i.size % i.alignment == 0 && (footprint i.size i.alignment i.layout).isSome

/-- Emit a complete private image. Failure and all padding clear the destination. -/
def emitNative (i : Identity) (source : Option Bytes) : Bytes :=
  let clear := List.replicate i.size 0
  if !i.structured then clear
  else match flatten [] 0 i.size i.layout, source with
    | some fs, some xs =>
      if xs.length ≠ i.size then clear
      else (List.range i.size).map fun k =>
        if (readable fs).contains k then xs[k]?.getD 0 else 0
    | _, _ => clear

/-- Released profile evidence is bound to one layout, ABI and composition identifier. -/
structure Release where
  /-- Bound layout and ABI. -/
  identity : Identity
  /-- Bound composition ID. -/
  encoding : Nat
  /-- Released merged span map. -/
  spans : List Span
  /-- Normative profile name, independent of the fixture metadata label. -/
  profile : String
  deriving DecidableEq, Repr

/-- Direct sharing requires a known sufficient writer and bilateral service agreement. -/
structure Trust where
  /-- Known level or unknown writer. -/
  writerLevel : Option Nat
  /-- Receiving port integrity. -/
  readerLevel : Nat
  /-- Shared state written both ways. -/
  bilateral : Bool
  /-- Service's recorded integrity. -/
  serviceLevel : Nat
  deriving DecidableEq, Repr

/-- A receiver uses a setup-fixed direct path or private, aligned reserved storage. -/
inductive Path where
  /-- Shared loan with integrity evidence. -/
  | direct (trust : Trust)
  /-- Private destination and mechanism safe even with a racing writer. -/
  | copy (destination capacity : Nat) (privateReserved raceFree : Bool)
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
  /-- One shared identifier registry for this deployment. -/
  deployment : Rpc.Deployment
  /-- Setup selects either a direct route or one reserved private destination. -/
  path : Path
  /-- Optional deployment hash requirement. -/
  requiredHash : Option Nat := none
  /-- Copy port declaration. A one-way binding states none. A two-way binding supplies
  the reader and recorded service levels. Direct paths carry their own trust record. -/
  copyService : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- Every rejected setup identifies the affected route and type. -/
inductive SetupCause where
  /-- Built type or recursive placement rejected. -/
  | layout
  /-- Encoding not available for origin. -/
  | identifier
  /-- Unsupported wire header family. -/
  | header
  /-- Possible Value exceeds the profile ceiling (8192 bytes for `NativeProfile.v1`). -/
  | extent
  /-- Missing or inconsistent release. -/
  | spans
  /-- The access path (direct trust or private copy reservation) is not eligible. A deploying
  profile reports the exact path cause alongside this label. -/
  | path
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

/-- A native E2E profile names the released span format and caps the protected outer extent `E`.
The cap is data, so the setup predicate below is generic over every profile. A profile other than
`NativeProfile.v1` needs its own normative wire and residual-error record before deployment. -/
structure NativeProfile where
  /-- Normative profile name that a release must carry. -/
  name : String
  /-- Largest protected outer extent `E` in bytes that the profile admits. -/
  maxProtectedExtent : Nat
  deriving DecidableEq, Repr

/-- Largest value of the unsigned 32-bit native `Length` field, independent of any profile. -/
def wireU32Max : Nat := 2^32 - 1

/-- Stage-5 `e2e-native-v1`: the protected outer extent is at most 8192 bytes. -/
def NativeProfile.v1 : NativeProfile := ⟨"e2e-native-v1", 8192⟩

/-- Effective protected ceiling: the profile cap clamped to the 32-bit wire field, so no caller
profile can admit an extent that the native `Length` field cannot represent. -/
def NativeProfile.ceiling (p : NativeProfile) : Nat := min p.maxProtectedExtent wireU32Max

/-- The released coverage agrees exactly with the checked leaves in increasing offset order, and
the release names profile `p`. -/
def completeFor (p : NativeProfile) (a : Agreement) (r : Release) (fs : List Leaf) : Bool :=
  decide (r.identity = a.expected ∧ r.encoding = a.encoding ∧ r.profile = p.name) &&
    ordered a.expected.size 0 r.spans && decide (r.spans.flatMap positions = readable fs)

/-- `completeFor` at the Stage-5 profile `NativeProfile.v1`. -/
def complete (a : Agreement) (r : Release) (fs : List Leaf) : Bool :=
  completeFor NativeProfile.v1 a r fs

/-- The plain, protected topic and protected method header families. -/
def supportedHeader (h : Nat) : Bool := decide (h = 0 ∨ h = 32 ∨ h = 48)

/-- A stronger writer can serve a bilateral reader at the recorded service level. -/
def Trust.eligible (t : Trust) : Bool :=
  t.writerLevel.any (fun w => decide (t.readerLevel ≤ w)) &&
    (!t.bilateral || t.readerLevel == t.serviceLevel)

/-- Setup reserves the full Value extent even if a particular reply has no body. -/
def eligiblePath (a : Agreement) (h : Nat) : Bool :=
  match a.path with
  | .direct t => t.eligible
  | .copy addr cap reserved safe =>
    reserved && safe && a.copyService.all (fun p => p.1 == p.2) &&
      decide (addr ≠ 0 ∧ addr % a.expected.alignment = 0 ∧ extent a h ≤ cap)

/-- Setup under native profile `p`. Zero denotes a plain contract, with no E2E span requirement
and no profile ceiling. A protected extent above `p.ceiling` (the profile cap clamped to the
32-bit `Length` field) is refused. -/
def setupFor (p : NativeProfile) (a : Agreement) (h : Nat) : Option SetupIssue :=
  let bad := fun why => some (SetupIssue.mk a.route a.expected.typeID why)
  if !supportedHeader h then bad .header
  else if a.expected ≠ a.built ∨ a.expected.alignment = 0 then bad .layout
  else if (h = 0 ∧ ¬(0xf000 ≤ a.encoding ∧ a.encoding ≤ 0xfffe ∨ a.encoding = 0)) ∨
      (h ≠ 0 ∧ (¬a.deployment.valid ∨ a.deployment.native ≠ some a.encoding)) then
    bad .identifier
  else if h ≠ 0 ∧ extent a h > p.ceiling then bad .extent
  else if !eligiblePath a h then bad .path
  else if !a.expected.structured then bad .layout
  else match flatten [] 0 a.expected.size a.expected.layout with
    | none => bad .layout
    | some fs =>
      if h = 0 then none
      else match a.release with
        | none => bad .spans
        | some r => if completeFor p a r fs then none else bad .spans

/-- Stage-5 setup: `setupFor` at `NativeProfile.v1` (protected extent at most 8192 bytes). -/
def setup (a : Agreement) (h : Nat) : Option SetupIssue := setupFor NativeProfile.v1 a h

/-- The observed peer identity must belong to this generation of the agreed writer. -/
structure Writer where
  /-- Observed layout and ABI. -/
  identity : Identity
  /-- Observed peer generation. -/
  generation : Nat
  /-- Optional lookup selector. -/
  hash : Option Nat := none
  deriving DecidableEq, Repr

/-- Source of the control and metadata projections of an arrival. A binding that already
transferred both records privately needs no further reads. For shared records each range is
relative to the enclosing allocation, independently of payload capacity and writer exclusion. -/
inductive MetadataSource where
  /-- Complete records handed over in private storage. -/
  | owned
  /-- Complete bounded acquisition into reserved storage through a racing-safe mechanism. -/
  | acquired (enclosing : Nat) (control metadata : Span)
      (reserved raceSafe : Bool) (mechanism : reserved && raceSafe = true)
      (fits : control.offset + control.size ≤ enclosing ∧
        metadata.offset + metadata.size ≤ enclosing)
  deriving DecidableEq, Repr

/-- Acquire shared records before projecting a sender, identifier or length. Truncated ranges
and unsafe mechanisms cannot be used as the source of a frame. -/
def acquireRecords (enclosing : Nat) (control metadata : Span) (reserved raceSafe : Bool) :
    Option MetadataSource :=
  if ok : reserved && raceSafe then
    if fits : control.offset + control.size ≤ enclosing ∧
        metadata.offset + metadata.size ≤ enclosing then
      some (.acquired enclosing control metadata reserved raceSafe ok fits)
    else none
  else none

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
  /-- A direct view requires writer exclusion throughout the lease. -/
  exclusive : Bool
  /-- The packet and writer fields are projections of these acquired records. -/
  records : MetadataSource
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

/-- The admitted outer extent `P`, classified by its single comparison against the admitted
set, before any payload byte is read. -/
inductive AdmittedExtent where
  /-- `P = E` on a topic, request or unprotected route, or on a response route with `E ≠ H`:
  a definite Value. -/
  | value
  /-- `P = H` on a response route with `E ≠ H`: a provisional header-only response. -/
  | header
  /-- `P = E = H = 48` on a response route: the (private) header pair decides the branch. -/
  | tie
  deriving DecidableEq, Repr

/-- Compare the outer extent `P` once against the admitted set of the route. -/
def admittedExtent (m : Mode) (a : Agreement) (n : Nat) : Option AdmittedExtent :=
  let e := extent a (header m)
  match m with
  | .reply _ _ =>
    if n = e then (if e = 48 then some .tie else some .value)
    else if n = 48 then some .header else none
  | _ => if n = e then some .value else none

/-- Consume the carried extent classification: only the equal-extent response reads the
(privately staged) header pair. -/
def AdmittedExtent.branch : AdmittedExtent → Bytes → Branch
  | .value, _ => .value
  | .header, _ => .headerOnly
  | .tie, bs => if field bs 29 1 = 0 ∧ field bs 30 2 = 0 then .value else .headerOnly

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
  /-- A failed wall-clock read; the affected call deadline counts as expired. -/
  | clock
  /-- Response older than its matched TTL; frame-only. -/
  | responseAge
  /-- Native operation missed its monotonic deadline; frame-only. -/
  | operation
  /-- Missing payload or wrong identifier on a protected route. -/
  | unprotected
  /-- Incorrect payload identifier. -/
  | encoding
  /-- Storage check failed. -/
  | storage
  /-- Absent payload on an unprotected route: it leaves before any identifier comparison. -/
  | missingPayload
  /-- Extent outside admitted set. -/
  | length
  /-- Writer check failed. -/
  | writer
  /-- E2E integrity or identity failure. -/
  | wire (fault : Fault)
  /-- Mismatched echoed client. -/
  | misaddressed
  /-- Mismatched incarnation. -/
  | stale
  /-- Mismatched request counter. -/
  | wrongCall
  /-- Status echo mismatch. -/
  | outerStatus
  /-- Sender slot refusal. -/
  | replay (cause : Replay.Cause)
  deriving DecidableEq, Repr

/-- A plain route uses its deployment name and has no protected plan key. -/
structure WriterDebit where
  /-- Affected plain native route. -/
  route : String
  /-- Transfer of the refused frame. -/
  owner : Rpc.Owner
  deriving DecidableEq, Repr

/-- One posted refusal per plain Value, regardless of how many writer checks failed. -/
def WriterDebit.post (d : WriterDebit) (counts : String → Nat) (route : String) : Nat :=
  if route = d.route then counts route + 1 else counts route

/-- Successful wire shape or a precise reason, with optional state change and owner transfer. -/
structure Report where
  /-- Exact failure or verified shape. -/
  outcome : Except Refusal Shape
  /-- Optional replay transaction. -/
  update : Option Replay.Receipt := none
  /-- Exclusive refusal debit and whole-frame return. -/
  charge : Option Rpc.Charge := none
  /-- Plain writer refusal, mutually exclusive with protected charging. -/
  plainWriter : Option WriterDebit := none
  /-- Ordered admission gate observations. -/
  gates : List Rpc.Gate := []
  /-- State after a response, including terminal expiry. -/
  client : Option Rpc.Update := none
  /-- Accepted RPC outcome. The native success label alone grants no access. -/
  completion : Option (Rpc.Outcome Shape) := none
  /-- The original classification and the exact bytes judged. On a copy path these bytes
  constitute the single private image, including when a later wire check fails. -/
  admission : Option (AdmittedExtent × Bytes) := none

/-- Carried extent only, for consumers that do not need the image. -/
def Report.staged (r : Report) : Option AdmittedExtent := r.admission.map Prod.fst

/-- A refusal has no replay update unless it follows an actual attempt. -/
def reject (why : Refusal) : Report := {outcome := .error why}

/-- The complete layout and ABI compare even when optional hash selectors agree. -/
def matchesWriter (a : Agreement) (w : Writer) : Bool :=
  decide (w.identity = a.expected ∧ w.generation = a.peerGeneration) &&
    a.requiredHash.all (fun n => decide (w.hash = some n))

/-- Legal outer-extent access to the acquired source: a present payload at a non-null address,
inside the available and initialized bytes, even for a present zero-byte value (
`req~wire-native-zero-size-present-payload~1`, `req~binding-lending-empty-frame-non-null~1`).
It checks no alignment: the outer payload address is checked against `A` on the Value branch
only, and a copy route checks its own storage (`req~wire-native-agreement~3`). The agreement
argument is kept for call-site stability. -/
def storageOK (_a : Agreement) (f : Frame) : Bool :=
  let n := f.packet.bytes.length
  f.packet.present && decide (f.base ≠ 0 ∧ n ≤ f.capacity ∧ n ≤ f.initialized)

/-- Address of the storage judged by the Value branch: the arrival base on a direct route and the
setup-reserved private destination on a copy route. -/
def judgedAddress (a : Agreement) (f : Frame) : Nat :=
  match a.path with
  | .direct _ => f.base
  | .copy dest _ _ _ => dest

/-- Direct loans require writer exclusion and eligible trust. The reserved copy area
must be non-null, aligned, disjoint from the source allocation and large enough for this frame:
divisibility alone cannot exclude a copy backed at address zero. -/
def permitted (path : Path) (a : Agreement) (f : Frame) : Bool :=
  match path with
  | .direct t => f.exclusive && t.eligible
  | .copy address n reserved stable =>
    reserved && stable && a.copyService.all (fun p => p.1 == p.2) &&
      decide (address ≠ 0 ∧ address ≠ f.base ∧
      address % a.expected.alignment = 0 ∧
      f.packet.bytes.length ≤ n ∧ (address + n ≤ f.base ∨ f.base + f.capacity ≤ address))

/-- Concatenate spans from the physical value, excluding internal and external padding. -/
def meaningful (a : Agreement) (h : Nat) (bs : Bytes) : Bytes :=
  let spans := (a.release.map Release.spans).getD []
  spans.flatMap fun s => (bs.drop (offset a h + s.offset)).take s.size

/-- Protected non-response ingress wire checks on an already admitted packet. A sender outside
the declared-sender membership is refused first. Otherwise a corrupt frame is refused as
corrupt whatever data ID it names; only an intact frame binds its source, and an unbindable
source naming an undeclared Data-ID is refused as undeclared
(`req~wire-e2e-corrupt-first~1`, `req~wire-e2e-undeclared-before-mismatch~1`). -/
def ingress (t : Replay.Table) (a : Agreement) (pkt : Rpc.Packet) : Report := Id.run do
  if !member t.plan pkt.sender then return reject .metadata
  let k := Replay.incoming t.plan.key
  let bs := pkt.bytes
  if !integrity k bs (meaningful a (headerSize k) bs) true then return reject (.wire .corrupt)
  let .bound n := bindSource t.plan pkt.sender |
    return reject ((unboundFault t.plan (field bs 0 4)).elim .metadata .wire)
  if let some why := classifyID n (field bs 0 4) then return reject (.wire why)
  let p := t.policy n.expected
  if !Replay.eligible p || !Replay.onRoute t.plan.key p.route then return reject .metadata
  let receipt := Replay.transact t n.expected (stamp bs)
  let value := if p.route = .topic then Shape.topicValue else .requestValue
  let outcome := match receipt.stage with
    | .committed j => match j.refusal with
      | none => .ok value
      | some why => .error (.replay why)
    | _ => .error (.replay .contended)
  return {outcome, update := some receipt}

/-- Independently evaluate the wire response branch from acquired bytes and route constants
inside the wire rather than trusting a pre-CRC branch argument. After the declared-sender
membership, length and integrity precede source binding, matching the serialized reply order
(`req~wire-e2e-corrupt-first~1`, `req~wire-e2e-undeclared-before-mismatch~1`). -/
def verifyReplyWire (c : Rpc.Client) (a : Agreement) (pkt : Rpc.Packet) : Report := Id.run do
  if !member c.plan pkt.sender then return reject .metadata
  let bs := pkt.bytes
  let some br := selectResponse (extent a 48) bs | return reject .length
  let result := field bs 29 1
  let inner := if br = .value then meaningful a 48 bs else []
  let row := decide (br = .value ↔ result = 0)
  if !integrity .response bs inner row then return reject (.wire .corrupt)
  let .bound n := bindSource c.plan pkt.sender |
    return reject ((unboundFault c.plan (field bs 0 4)).elim .metadata .wire)
  if let some why := classifyID n (field bs 0 4) then return reject (.wire why)
  match Rpc.checkEcho ⟨c.clientID,c.sent,pkt.outer⟩ bs with
  | some .misaddressed => return reject .misaddressed
  | some .stale => return reject .stale
  | some .wrongCall => return reject .wrongCall
  | some _ => return reject .outerStatus
  | none =>
    let shape := match result with
      | 0 => Shape.responseValue
      | 1 => .failed
      | 2 => .finalControl
      | _ => .advisoryControl
    return {outcome := .ok shape}

/-- The identity rule of a Value, decided on acquired metadata alone and never on payload
bytes: the writer evidence matches the agreed layout, ABI and generation, and the judged storage
(arrival base on a direct route, reserved destination on a copy route) is outer-`A`-aligned.
On a definite Value it runs before any post-admission payload copy
(`req~wire-native-copy-route-identity-validation-before-exposure~3`); a header-only frame never
runs it (`req~wire-native-agreement~3`). -/
def valueIdentity (m : Mode) (a : Agreement) (f : Frame) : Except Refusal Unit := do
  if !f.writer.any (matchesWriter a) then throw .writer
  if (judgedAddress a f + offset a (header m)) % a.expected.alignment != 0 then throw .storage

/-- Ordered pre-copy native admission on acquired control data and metadata. On the
unprotected route an absent payload leaves before any identifier comparison and a present
payload is compared once; on a protected route the common protection gate has already compared
the identifier and its verdict is carried, not repeated. Legal access and ONE admitted-extent
comparison follow; a definite Value then passes `valueIdentity` before any copy. The carried
classification is returned. No payload byte is read. -/
def precopy (m : Mode) (a : Agreement) (f : Frame) : Except Refusal AdmittedExtent := do
  if let some issue := setup a (header m) then throw (.setup issue)
  let pkt := f.packet
  if header m = 0 then
    if !pkt.present then throw .missingPayload
    if pkt.encoding != a.encoding then throw .encoding
  if !storageOK a f || !permitted a.path a f then throw .storage
  let some x := admittedExtent m a pkt.bytes.length | throw .length
  if x = .value then valueIdentity m a f
  return x

/-- Post-copy native admission on the judged (private on a copy route) bytes: the carried
classification selects the branch, reading the header pair only when `P = E = H`; an
equal-extent Value then passes `valueIdentity` once. A definite Value is never re-compared. -/
def postcopy (m : Mode) (a : Agreement) (f : Frame) (x : AdmittedExtent) (image : Bytes) :
    Except Refusal Branch := do
  let br := x.branch image
  if x = .tie ∧ br = .value then valueIdentity m a f
  return br

/-- Ordered pre-E2E native admission returning the selected branch: `precopy`, then
`postcopy` on the frame's bytes. Writer agreement and outer `A`-alignment run on the Value
branch only, so a header-only frame is never refused for its outer address
(`req~wire-native-agreement~3`). -/
def preflight (m : Mode) (a : Agreement) (f : Frame) : Except Refusal Branch := do
  let x ← precopy m a f
  postcopy m a f x f.packet.bytes

/-- The independent wire stage on admitted bytes. -/
def wireCheck (m : Mode) (a : Agreement) (pkt : Rpc.Packet) : Report :=
  match m with
  | .plain => {outcome := .ok .plainValue}
  | .ingress t => ingress t a pkt
  | .reply c _ => verifyReplyWire c a pkt

/-- A protected arrival can only be inspected after the common screen has succeeded.
Plain admission checks presence and the identifier internally. -/
abbrev Screened (m : Mode) (a : Agreement) (f : Frame) : Prop :=
  m = .plain ∨ ∃ p time, Rpc.screen p f.packet.sender time
    (fun _ => f.packet.present && f.packet.encoding == a.encoding) (fun _ => ()) = .checked ()

/-- Native admission after the common gates: `precopy` on the arrival's metadata, then
`postcopy` and the wire stage. The staged extent is recorded exactly when `precopy` passed. -/
def inspectArrival (m : Mode) (a : Agreement) (f : Frame) (_ok : Screened m a f) : Report :=
  match precopy m a f with
  | .error why =>
    match m, why with
    | .plain, .writer =>
      {reject why with plainWriter := some ⟨a.route, Rpc.returnOwner .held false⟩}
    | _, _ => reject why
  | .ok x =>
    let image := f.packet.bytes
    let r := match postcopy m a f x image with
      | .error why => reject why
      | .ok _ => wireCheck m a {f.packet with bytes := image}
    {r with admission := some (x, image)}

/-- Produce exactly the checked native reply shape. Empty Value and header only are distinct.
The named tuple check runs after setup and before the body is dispatched
(`req~wire-e2e-common-refusal-by-name~1`). -/
def emitReply (a : Agreement) (r : Reply) (body : Option Bytes) : Except SendError Bytes := do
  if (setup a 48).isSome then throw .encoding
  r.checkFields
  let inner ← match body with
    | none => do
      if r.result = 0 then throw .response
      pure []
    | some bs => do
      if r.result ≠ 0 ∨ bs.length ≠ a.expected.size then throw .response
      pure (List.replicate (offset a 48 - 48) 0 ++ emitNative a.expected (some bs))
  let front ← replyHeader r (48 + inner.length)
  let covered := if body.isSome then meaningful a 48 (List.replicate 48 0 ++ inner) else []
  return front ++ writeBE 8 (crc (front ++ covered)).toNat ++ inner

/-- Finish a reserved native origin encode, zeroing alignment, internal, and tail padding bytes.
Failures never roll back counters. -/
def emitValue (a : Agreement) (s : Sender) (rpc : Bool) (body : Bytes) :
    Sender × Except SendError Bytes :=
  let h := if rpc then 48 else 32
  ({s with busy := false}, do
    let some o := reserved s | throw .idle
    if (setup a h).isSome || body.length != a.expected.size then throw .encoding
    let front := originHeader o (.ofNat 32 (extent a h)) rpc
    let inner := List.replicate (offset a h - h) 0 ++ emitNative a.expected (some body)
    let data := meaningful a h (List.replicate h 0 ++ inner)
    return front ++ writeBE 8 (crc (front ++ data)).toNat ++ inner)

/-- Preserve the precise wire report when also updating the client's last-refusal record. -/
def callCause : Refusal → Rpc.Failure
  | .setup _ => .setup
  | .membership => .membership
  | .deadline => .ttl
  | .clock => .clockFailure
  | .responseAge => .responseAge
  | .operation => .operation
  | .wire why => .wire why
  | .misaddressed => .misaddressed
  | .stale => .stale
  | .wrongCall => .wrongCall
  | .outerStatus => .outerStatus
  | .unprotected => .unprotected
  | .encoding => .encoding
  | .length => .nativeShape
  | .storage => .storage
  | .missingPayload => .encoding
  | .writer => .writer
  | .replay why => .replay why
  | .metadata | .tie => .invalidMetadata

/-- Move through the common gates before inspecting any native geometry or writer. A failed
call-clock read ends the call but is not a refusal of this frame, so it posts no debit
-/
def screened (m : Mode) (a : Agreement) (f : Frame) (p : Plan) (time : Unit → Bool)
    (late : Unit → Refusal := fun _ => .deadline) : Report :=
  let q := Rpc.screen p f.packet.sender time
    (fun _ => f.packet.present && f.packet.encoding == a.encoding)
    (fun _ => ())
  let r := match h : q with
    | .missing => reject .membership
    | .expired => reject (late ())
    | .unprotected => reject .unprotected
    | .checked () => inspectArrival m a f (.inr ⟨p, time, h⟩)
  let charge := match r.outcome with
    | .error why =>
      if (callCause why).chargesFrame then some (Rpc.debit p.key (callCause why)) else none
    | .ok _ => none
  {r with gates := q.trace, charge}

/-- Refusal for each time verdict. -/
def lateRefusal : Rpc.Verdict → Refusal
  | .onTime | .callExpired => .deadline
  | .clockFailed => .clock
  | .responseAged => .responseAge
  | .operationExpired => .operation

/-- One timed, tied transition returns the updated tenure and the verified response label.
The wall reading, call deadline, response age and operation bound are judged separately:
a missed operation bound or an aged response is a frame-only refusal that leaves the
call pending, while call expiry and a failed clock read end it. The time verdict is a delayed
computation consulted only after membership passes, so a nonmember never evaluates it. -/
def timedReply (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none) : Report :=
  match Rpc.correlate c tie with
  | none => {reject .tie with client := some {call := c}}
  | some token =>
    let v := fun (_ : Unit) => Rpc.timeVerdict c.deadline ⟨now, created, ttl, operation ()⟩
    let r := screened (.reply c tie) a f c.plan (fun _ => v () == .onTime)
      (fun _ => lateRefusal (v ()))
    let decision : Except Rpc.Failure (Rpc.Outcome Shape) := match r.outcome with
      | .error why => .error (callCause why)
      | .ok shape => match r.admission with
        | some (_, image) => .ok (Rpc.outcome {f.packet with bytes := image} shape none)
        | none => .error .storage
    {r with
      charge := if now.isNone then none else r.charge,
      client := some (Rpc.stepDueFirst c now (.arrival token decision)),
      completion := decision.toOption}

/-- The timed reply transition with the arrival claim taken atomically and threaded through:
`Rpc.acquireClaim` publishes the reservation (a concurrent arrival on the returned state is refused
as a failed tie), the frame is screened and judged under that held claim, and `Rpc.commitHeldDueFirst`
consumes the held token on the claimed state (expiring due or clock-failed calls by timer first
without letting late/clock-failed non-member arrivals clobber prior refusals or charge a clock-fail
debit), releasing the reservation on every exit. The screened mode names the observed call; the
claimed state differs from it only in the published reservation bit. -/
def timedReplyClaimed (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Option Nat) (operation : Unit → Bool) (created ttl : Option Nat := none) : Report :=
  match Rpc.acquireClaim c tie with
  | none => {reject .tie with client := some {call := c}}
  | some ⟨held, token⟩ =>
    let v := fun (_ : Unit) => Rpc.timeVerdict held.deadline ⟨now, created, ttl, operation ()⟩
    let r := screened (.reply c tie) a f held.plan (fun _ => v () == .onTime)
      (fun _ => lateRefusal (v ()))
    let decision : Except Rpc.Failure (Rpc.Outcome Shape) := match r.outcome with
      | .error why => .error (callCause why)
      | .ok shape => match r.admission with
        | some (_, image) => .ok (Rpc.outcome {f.packet with bytes := image} shape none)
        | none => .error .storage
    {r with
      charge := if now.isNone then none else r.charge,
      client := some (Rpc.commitHeldDueFirst held now (.arrival token decision)),
      completion := decision.toOption}

/-- Receive with only the wall bound, when no separate operation bound is applicable. -/
def receiveReply (c : Rpc.Client) (tie : Rpc.Tenure) (a : Agreement) (f : Frame)
    (now : Nat) : Report :=
  timedReply c tie a f (some now) (fun _ => true)

/-- Ordered native processing. A response requires a wall reading. -/
def assess (m : Mode) (a : Agreement) (f : Frame) (now : Option Nat)
    (operation : Unit → Bool) : Report :=
  match m with
  | .plain => if operation () then inspectArrival .plain a f (.inl rfl) else reject .deadline
  | .ingress t => screened m a f t.plan operation
  | .reply c tie => timedReply c tie a f now operation

end UPProtocol.Wires.Native
