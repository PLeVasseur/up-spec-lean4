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

/-- The owner cell is keyed by the source allocation, generation and reserved destination.
The address space here is one shared address space. -/
structure Key where
  /-- Identity of the whole source allocation. -/
  base : Nat
  /-- Storage tenure, independent of call generation. -/
  generation : Nat
  /-- Actual backing store of the view. -/
  backing : Nat
  deriving Repr, DecidableEq

/-- Identify both allocations on the copy path. -/
def key (f : Frame) (path : Path) : Key :=
  ⟨f.base,f.generation,match path with
    | .direct _ => f.base
    | .copy dest _ _ _ => dest⟩

/-- Current state of one keyed owner. Thread the returned cell through subsequent operations. -/
structure Lease where
  private mk ::
  /-- Storage identity and generation. -/
  identity : Key
  /-- Acquisition mode fixed in the agreement. -/
  path : Path
  /-- Original or private snapshot. -/
  bytes : Bytes
  /-- Live, transferred or returned. -/
  owner : Rpc.Owner
  deriving DecidableEq, Repr

/-- An idle wait has no wall reading. For a reply ignore the supplied wall limit,
using this reading and the live call deadline. -/
def wallReading : Wait → Option Nat
  | .idle => none
  | .bounded _ ttl => ttl.bind Bound.observed

/-- Bound the operation separately. For replies the wall limit comes only from the call. -/
def eventOK (m : Mode) (w : Wait) : Bool :=
  match m,w with
  | .reply _ _, .bounded op (some _) => timely op
  | .reply _ _, _ => false
  | _, _ => decide (advance w .accepted = .success)

/-- Only the actual timed transaction can certify this value and owner. -/
structure View (m : Mode) (a : Agreement) (f : Frame) where
  /-- Observed acceptance event. -/
  wait : Wait
  /-- Verified shape. -/
  shape : Shape
  /-- Result of the timed transaction, including the table or call update. -/
  report : Report
  /-- Same transaction as the one granting this view. -/
  issued : assess m a f (wallReading wait) (fun _ => eventOK m wait) = report
  /-- Wire acceptance. -/
  checked : report.outcome = .ok shape
  /-- No field reads on control or failed responses. -/
  value : shape.value = true
  /-- Access is through the path selected by the agreement. -/
  allowed : permitted a.path a f = true

/-- Return the transaction even on failure. Only a Value gets a live lease. -/
structure Acquisition (m : Mode) (a : Agreement) (f : Frame) where
  /-- Updated call or table and any charge. -/
  report : Report
  /-- Optional view with its initial live owner. -/
  loan : Option (View m a f × Lease)

/-- Issue the view from exactly one call to the timed receiver, with no per-frame path choice. -/
def borrow (m : Mode) (a : Agreement) (f : Frame) (w : Wait) : Acquisition m a f :=
  let r := assess m a f (wallReading w) (fun _ => eventOK m w)
  let loan := match h : r.outcome with
    | .error _ => none
    | .ok shape =>
      if ok : shape.value = true ∧ permitted a.path a f = true then
        let bytes := match a.path with
          | .direct _ => f.packet.bytes
          | .copy _ _ _ _ => f.packet.bytes.map id
        some (View.mk w shape r rfl h ok.1 ok.2,
          Lease.mk (key f a.path) a.path bytes .held)
      else none
  ⟨r,loan⟩

variable {m : Mode} {a : Agreement} {f : Frame}

/-- Release revokes all reads of the current cell even when return is deferred. -/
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
def readField (_v : View m a f) (l : Lease) (name : List String) (i : Nat) :
    Option Word := do
  guard (l.owner = .held ∧ l.identity = key f a.path ∧ l.path = a.path ∧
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
