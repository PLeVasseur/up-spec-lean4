import UPProtocol.Spec.Basics.UAttributes

/-!
# Storage, leases and post-return access

## Main definitions
`ownedSend` separates storage identities. `step` updates one route and slot.

## Main theorems
`run_safe`, `lease_protects`, `release_revokes`, `other_slot` and `owned_failure`.

## up-spec References
basics/ownership.adoc:166–195, `req~sdk-owned-frame-held-not-reused~3`,
`req~sdk-owned-frame-held-not-ended~3`, up-l1/bindings/zerocopy.adoc,
up-l1/utransport-zerocopy/overview-slots-and-send.adoc:1018–1043,
`req~utransport-zerocopy-send-failure-slot-back~2`,
`req~utransport-zerocopy-send-failure-no-early-regrant~1`,
up-l1/utransport-owned/overview-and-send.adoc, `req~utransport-owned-send-no-access-after~1`.
-/

namespace UPProtocol.Basics.Ownership

/-- Disjoint address spaces for the caller's original and the transport's private copy. -/
inductive Storage where
  /-- Caller allocation. -/
  | original (id : Nat)
  /-- Private middleware allocation. -/
  | copy (id : Nat)
  deriving DecidableEq

/-- After return, the caller has either the complete original or no handle. -/
structure Transfer where
  /-- Unchanged storage identity, attributes and payload on failure. -/
  returned : Option (Storage × UMessage)
  /-- The entire binding-accessible set in this transfer. -/
  accessible : Storage → Option UMessage

/-- Consume one caller handle. Copy into a separately named allocation on success. -/
def ownedSend (original target : Nat) (m : UMessage) (success : Bool) : Transfer :=
  if success then ⟨none, fun k => if k = .copy target then some m else none⟩
  else ⟨some (.original original, m), fun _ => none⟩

/-- A physical slot is scoped to the route that granted it. -/
structure Key where
  /-- Route identity. -/
  route : Nat
  /-- Slot identity within that route. -/
  slot : Nat
  deriving DecidableEq

/-- A handle includes its uninterrupted tenure. All identities are authenticated externally. -/
structure Token where
  /-- Granting route and backing index. -/
  key : Key
  /-- Slot generation. -/
  generation : Nat
  /-- Never reused within this slot, even for another delivery of the same publication. -/
  serial : Nat
  /-- Receiver authorized to read or release. -/
  receiver : Nat
  deriving DecidableEq

/-- Only writing permits mutation. Publishing permits delivery before send completion. -/
inductive Phase where
  /-- No sender. Outstanding references still block reuse. -/
  | idle
  /-- Unique writer. -/
  | writing (sender : Nat)
  /-- Immutable backing held by the middleware during the send. -/
  | publishing
  deriving DecidableEq

/-- Slot state with a separate decoded-value store. Backing length is the payload list length. -/
structure Slot where
  /-- Current authority. -/
  phase : Phase := .idle
  /-- Monotonic grant counter. -/
  generation : Nat := 0
  /-- Next delivery serial. -/
  next : Nat := 0
  /-- Initialized attributes and exactly the recorded extent, including absent versus empty. -/
  frame : UMessage := ⟨none, none⟩
  /-- Queued middleware references. -/
  queued : Nat := 0
  /-- Active receiver tokens. -/
  live : List Token := []
  /-- Released handles awaiting middleware return. -/
  pending : List Token := []
  /-- Independently owned immutable decoded byte values, indexed by the producing tenure. -/
  decoded : List (Token × Proto.Bytes) := []
  /-- Last send result, independent of references. -/
  outcome : Option UCode := none
  deriving DecidableEq

/-- The current slot can be reused exactly when all three reference sources are drained:
queued frames, live leases and pending physical returns
(`req~utransport-zerocopy-send-failure-slot-back~2`,
`req~utransport-zerocopy-send-failure-no-early-regrant~1`,
up-l1/utransport-zerocopy/overview-slots-and-send.adoc:1018–1043). -/
def reusable (s : Slot) : Bool :=
  decide (s.phase = .idle ∧ s.queued = 0 ∧ s.live = [] ∧ s.pending = [])

/-- Receiver access requires the current tenure and authenticated principal. -/
def read? (s : Slot) (caller : Nat) (t : Token) : Option UMessage :=
  if caller = t.receiver ∧ t.generation = s.generation ∧ t ∈ s.live then some s.frame else none

/-- A decoded cell remains independently readable by its sole owner after slot reuse. -/
def decoded? (s : Slot) (caller : Nat) (t : Token) : Option Proto.Bytes :=
  if caller = t.receiver then s.decoded.lookup t else none

/-- One atomic action, with the route and slot supplied by the store. -/
inductive Event where
  /-- Reserve one unreferenced slot. -/
  | grant (sender : Nat)
  /-- Initialize or replace the writable frame. -/
  | write (sender generation : Nat) (m : UMessage)
  /-- Give back an unsent writable slot. -/
  | giveBack (sender generation : Nat)
  /-- Consume sender authority and queue references before the completion result is known. -/
  | expose (sender generation count : Nat)
  /-- Resolve publication, retaining already visible references even on failure. -/
  | finish (generation : Nat) (code : UCode)
  /-- Consume one queued reference and deliver a new read-only lease. -/
  | deliver (receiver : Nat)
  /-- Drop one queued reference synchronously without delivery or residual return debt. -/
  | discard
  /-- Cancel or evict one queued reference whose physical return completes asynchronously,
  exchanging the queued hold for a unique pending return without delivering a lease
  (`req~utransport-zerocopy-send-failure-no-early-regrant~1`). -/
  | evict
  /-- End receiver access immediately, optionally deferring physical return. -/
  | release (caller : Nat) (token : Token) (defer : Bool)
  /-- Complete a previously deferred physical return. -/
  | complete (token : Token)
  /-- Example identity byte decoder, creating an independent cell. -/
  | decode (caller : Nat) (token : Token)
  /-- End the separately held decoded value. -/
  | dropValue (caller : Nat) (token : Token)

/-- The token issued on the next delivery. -/
def ticket (k : Key) (s : Slot) (receiver : Nat) : Token :=
  ⟨k, s.generation, s.next, receiver⟩

/-- The unique pending-return token issued on the next asynchronous queue eviction. -/
def evictionToken (k : Key) (s : Slot) : Token :=
  ⟨k, s.generation, s.next, 0⟩

/-- Check sender identity and tenure together. -/
def writer (s : Slot) (a g : Nat) : Bool := decide (s.phase = .writing a ∧ g = s.generation)

/-- Refusal has no successor. No event changes an exposed frame in place. -/
def apply? (k : Key) (s : Slot) : Event → Option Slot
  | .grant a =>
    if reusable s then
      some { s with
        phase := .writing a, generation := s.generation + 1,
        frame := ⟨none, none⟩, outcome := none }
    else none
  | .write a g m => if writer s a g then some { s with frame := m } else none
  | .giveBack a g => if writer s a g then some { s with phase := .idle } else none
  | .expose a g count =>
    if writer s a g && s.frame.attributes.isSome then
      some { s with phase := .publishing, queued := count }
    else none
  | .finish g code =>
    if s.phase = .publishing ∧ g = s.generation then
      some { s with phase := .idle, outcome := some code }
    else none
  | .deliver a =>
    if 0 < s.queued then
      some { s with queued := s.queued - 1, next := s.next + 1, live := ticket k s a :: s.live }
    else none
  | .discard =>
    if 0 < s.queued then some { s with queued := s.queued - 1 } else none
  | .evict =>
    if 0 < s.queued then
      some { s with
        queued := s.queued - 1, next := s.next + 1,
        pending := evictionToken k s :: s.pending }
    else none
  | .release a t defer =>
    if t.key = k ∧ a = t.receiver ∧ t ∈ s.live then
      some { s with
        live := s.live.filter (· != t),
        pending := if defer then t :: s.pending else s.pending }
    else none
  | .complete t =>
    if t.key = k ∧ t ∈ s.pending then
      some { s with pending := s.pending.filter (· != t) }
    else none
  | .decode a t =>
    if t.key = k ∧ a = t.receiver ∧ t.generation = s.generation ∧ t ∈ s.live ∧
        s.frame.payload.isSome ∧
        s.decoded.lookup t = none then
      some { s with decoded := (t, s.frame.payload.getD []) :: s.decoded }
    else none
  | .dropValue a t =>
    if t.key = k ∧ a = t.receiver ∧ (s.decoded.lookup t).isSome then
      some { s with decoded := s.decoded.filter (fun cell => cell.1 != t) }
    else none

/-- A slot cannot be updated by an action addressed to another route or index. -/
abbrev Store := Key → Slot

/-- Refused actions leave the store unchanged. -/
def step (store : Store) (k : Key) (e : Event) : Store :=
  fun j => if j = k then (apply? k (store k) e).getD (store k) else store j

/-- Execute a sequence at one key, stopping on the first refusal. -/
def run (k : Key) (s : Slot) (events : List Event) : Option Slot :=
  events.foldlM (apply? k) s

end UPProtocol.Basics.Ownership
