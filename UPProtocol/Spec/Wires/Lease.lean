import UPProtocol.Spec.Wires.Native

/-!
# Lease-limited interpretation, transmission and deadlines

## Main definitions
readField checks live generation and field identity. advance judges acceptance events.

## Main theorems
released_unreadable and exact_tie cover release and clock boundaries.

## up-spec References
* up-l1/wires/native/frame-return-and-examples.adoc (req~wire-native-view-lifetime~1)
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~1)
-/

namespace UPProtocol.Wires.Native

open E2E

/-- Separate clock domains prevent accidental comparison of wall and monotonic times. -/
inductive Clock where
  /-- Operation clock. -/
  | monotonic
  /-- RPC TTL clock. -/
  | wall
  deriving DecidableEq, Repr

/-- A deadline and the corresponding clock read at the observed event. -/
structure Bound (_clock : Clock) where
  /-- Last accepted instant. -/
  limit : Nat
  /-- Event time or failed read. -/
  observed : Option Nat
  deriving DecidableEq, Repr

/-- Equality succeeds. Failure to observe an applicable clock expires that bound. -/
def timely {clock : Clock} (b : Bound clock) : Bool :=
  b.observed.any (fun t => isWithinDeadline t b.limit)

/-- A bounded operation may also have an RPC TTL. Idle waits have no timer. -/
inductive Wait where
  /-- Wake-safe idle wait. -/
  | idle
  /-- Non-idle operation with optional RPC bound. -/
  | bounded (operation : Bound .monotonic) (ttl : Option (Bound .wall))
  deriving DecidableEq, Repr

/-- A wake alone is never the designated acceptance event. -/
inductive Signal where
  /-- Designated acceptance event. -/
  | accepted
  /-- Explicit cancellation. -/
  | cancel
  /-- Unrelated wakeup. -/
  | wake
  /-- Peer failure notification. -/
  | peerLoss
  /-- Shutdown notification. -/
  | shutdown
  deriving DecidableEq, Repr

/-- Terminal results and nonterminal observations for one wait. -/
inductive Progress where
  /-- Continue waiting. -/
  | pending
  /-- Accepted within bounds. -/
  | success
  /-- Bound missed or clock unavailable. -/
  | expired
  /-- Cancelled operation. -/
  | cancelled
  /-- Isolated peer loss. -/
  | reportedLoss
  deriving DecidableEq, Repr

/-- One serialized event, with explicit cancellation and shutdown terminating the wait. -/
def advance (w : Wait) (s : Signal) : Progress :=
  let valid := match w with
    | .idle => true
    | .bounded op ttl => timely op && ttl.all timely
  if s = .cancel ∨ s = .shutdown then .cancelled
  else if !valid then .expired
  else match s with
    | .accepted => .success
    | .peerLoss => .reportedLoss
    | _ => .pending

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
  /-- Private destination and stable-copy observation. -/
  | copy (destination capacity : Nat) (raceFree : Bool)
  deriving DecidableEq, Repr

/-- Check integrity and copy preconditions separately from the checked writer identity. -/
def permitted (path : Path) (a : Agreement) (f : Frame) : Bool :=
  match path with
  | .direct t =>
    t.writerLevel.any (fun w => t.readerLevel ≤ w) &&
      (!t.bilateral || t.readerLevel == t.serviceLevel)
  | .copy address n stable =>
    stable && decide (address % a.expected.alignment = 0 ∧ f.packet.bytes.length ≤ n)

/-- Storage origin and publication state for this specific lease generation. -/
structure Lease where
  /-- Acquisition mode. -/
  path : Path
  /-- Storage tenure. -/
  generation : Nat
  /-- Original or private snapshot. -/
  bytes : Bytes
  /-- Live, transferred or returned. -/
  owner : Rpc.Owner
  deriving DecidableEq, Repr

/-- A capability is indexed by a fixed checked acquisition, not by arbitrary mutable inputs. -/
structure View (m : Mode) (a : Agreement) (f : Frame) (path : Path) where
  /-- Clocks at the actual acceptance event. -/
  wait : Wait
  /-- Event meets the applicable operation and TTL bounds. -/
  timelyEvent : advance wait .accepted = .success
  /-- Accepted label. -/
  shape : Shape
  /-- Successful assessment of the same bytes. -/
  checked : (assess m a f true).outcome = .ok shape
  /-- Value-bearing shape. -/
  value : shape.value = true
  /-- Access path is permitted. -/
  allowed : permitted path a f = true

/-- Reject Failed and Control before issuing a direct or private view. -/
def borrow (m : Mode) (a : Agreement) (f : Frame) (path : Path) (w : Wait) :
    Option (View m a f path) :=
  if time : advance w .accepted = .success then
    match h : (assess m a f true).outcome with
    | .error _ => none
    | .ok shape =>
      if valid : shape.value = true ∧ permitted path a f = true then
        some ⟨w,time,shape,h,valid.1,valid.2⟩
      else none
  else none

variable {m : Mode} {a : Agreement} {f : Frame} {path : Path}

/-- A single post-admission copy is distinguished from a direct loan. -/
def acquireLease (_v : View m a f path) : Lease :=
  match path with
  | .direct _ => ⟨path,f.generation,f.packet.bytes,.held⟩
  | .copy _ _ _ => ⟨path,f.generation,f.packet.bytes.map id,.held⟩

/-- Releasing revokes reads immediately, even while return is deferred. -/
def release (l : Lease) (immediate : Bool) : Lease :=
  {l with owner := Rpc.returnOwner l.owner immediate}

/-- The declared scalar kind accompanies the exact signed, unsigned or IEEE word. -/
structure Word where
  /-- Declared interpretation. -/
  kind : Atom
  /-- Exact scalar bit pattern. -/
  bits : Nat
  deriving DecidableEq, Repr

/-- Read one element by complete path. No lookup exists for padding or a released generation. -/
def readField (_v : View m a f path) (l : Lease) (name : List String) (i : Nat) :
    Option Word := do
  guard (l.owner = .held ∧ l.generation = f.generation ∧ l.path = path ∧
    l.bytes = f.packet.bytes)
  let fields ← flatten [] 0 a.expected.size a.expected.layout
  let leaf ← fields.find? (fun x => decide (x.path = name))
  let n := width leaf.kind
  guard ((i + 1) * n ≤ leaf.range.size)
  let pos := offset a (header m) + leaf.range.offset + i * n
  guard (pos + n ≤ l.bytes.length)
  let bs := (l.bytes.drop pos).take n
  return ⟨leaf.kind,if a.expected.littleEndian then readLE bs else readBE bs⟩

/-- The transmit path is fixed before a grant and determines the permitted copy count. -/
inductive Transport where
  /-- Binding loan. -/
  | zeroCopy
  /-- Single owned boundary transfer. -/
  | owned
  /-- One race-free aligned egress copy. -/
  | forwarding (address alignment : Nat) (raceFree : Bool)
  deriving DecidableEq, Repr

/-- Explicit storage phases. No pending or terminal phase contains a writable slot. -/
inductive Tx where
  /-- Writable uninitialized slot. -/
  | granted (path : Transport) (size : Nat)
  /-- Complete write ready for transfer. -/
  | initialized (path : Transport) (bytes : Bytes)
  /-- Access consumed with boundary copy count. -/
  | sent (copies : Nat)
  /-- Unused grant relinquished. -/
  | returned
  /-- No grant held. -/
  | pending
  deriving DecidableEq, Repr

/-- One in-place write initializes the disjoint sets of field, wire and padding bytes. -/
def writeOnce (tx : Tx) (bs : Bytes) (fields wire padding : List Nat) : Option Tx := do
  let .granted path n := tx | none
  guard (bs.length = n ∧ (fields ++ wire ++ padding).mergeSort = List.range n)
  return .initialized path bs

/-- Consume only initialized storage. Forwarding goes directly to aligned egress. -/
def transmit : Tx → Option Tx
  | .initialized .zeroCopy _ => some (.sent 0)
  | .initialized .owned _ => some (.sent 1)
  | .initialized (.forwarding addr align raceFree) _ =>
    if raceFree ∧ align > 0 ∧ addr % align = 0 then some (.sent 1) else none
  | _ => none

/-- End access on a failed or cancelled send, independently of pending cleanup. -/
def abandon : Tx → Option Tx
  | .granted _ _ | .initialized _ _ => some .returned
  | _ => none

end UPProtocol.Wires.Native
