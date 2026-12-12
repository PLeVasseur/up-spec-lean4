import UPProtocol.Transport.PayloadPaths

/-!
# Private buffers and nonblocking calls

One attempt at the library boundary, including the direct binding precedence distinction.

* up-l1/utransport-owned/overview-and-send.adoc
  req~utransport-owned-send-copies~1, req~utransport-owned-send-one-copy~1
  req~utransport-owned-send-copies-length~1, req~utransport-owned-send-attributes-unchanged~1
  req~utransport-owned-send-payload-presence~1, req~utransport-owned-send-empty-payload-present~1
  req~utransport-owned-send-no-write~1, req~utransport-owned-send-no-access-after~1
  req~utransport-owned-send-handed-over~1, req~utransport-owned-send-failure-reported~1
  req~utransport-owned-send-error-cause~1, req~utransport-owned-send-full-refused~1
  req~utransport-owned-send-no-receivers-transferred~1
* up-l1/utransport-owned/receive-and-teardown.adoc
  req~utransport-owned-receive-copies~1, req~utransport-owned-receive-one-copy~1
  req~utransport-owned-receive-attributes-unchanged~1, req~utransport-owned-receive-payload-presence~1
  req~utransport-owned-release-storage-available~1, req~utransport-owned-release-at-most-once~1
  req~utransport-owned-release-nothing-else~1, req~utransport-owned-teardown-held-frames-valid~1
  req~utransport-owned-pull-one-of-three~1, req~utransport-owned-pull-least-recent~1
  req~utransport-owned-pull-empty-outcome~1, req~utransport-owned-pull-fault-not-empty~1
  req~utransport-owned-pull-fault-error~1, req~utransport-owned-pull-no-wait~1
  req~utransport-owned-pull-error-cause~1, req~utransport-owned-unknown-route-pull-not-found~1
  req~utransport-owned-pull-activate-refused~1, req~utransport-owned-pull-detach-refused~1
  req~utransport-owned-push-second-sink-refused~1, req~utransport-owned-push-activate-no-sink-refused~1
  req~utransport-owned-push-activate-repeat-refused~1, req~utransport-owned-push-detach-no-sink-refused~1
  req~utransport-owned-unknown-route-attach-not-found~1, req~utransport-owned-unknown-route-activate-not-found~1
  req~utransport-owned-unknown-route-detach-not-found~1
* up-l1/utransport-owned/wire-formats-and-library-duties.adoc
  req~utransport-owned-wire-bytes-unchanged~1, req~sdk-handoff-send-failure-frame-kept~1
  req~sdk-handoff-send-failure-frame-unchanged~1, req~sdk-owned-frame-unknown-route-send~1
  req~sdk-owned-frame-send-full~1, req~sdk-owned-frame-binding-code-kept~1
  req~sdk-owned-frame-pull-one-of-three~1, req~sdk-owned-frame-pull-empty~1
  req~sdk-owned-frame-unknown-route-pull~1, req~sdk-owned-frame-pull-unimplemented~1
  req~sdk-owned-frame-pull-failed-precondition~1, req~sdk-owned-frame-binding-pull-code-kept~1
  req~sdk-owned-frame-unknown-route-attach~1, req~sdk-owned-frame-unknown-route-activate~1
  req~sdk-owned-frame-unknown-route-detach~1, req~sdk-owned-frame-activate-pull-route~1
  req~sdk-owned-frame-detach-pull-route~1, req~sdk-owned-frame-attach-unimplemented~1
  req~sdk-owned-frame-attach-failed-precondition~1, req~sdk-owned-frame-attach-second-sink~1
-/

namespace UPProtocol.Transport.Owned

/-- A caller holds one private allocation. Its key includes the allocation tenure. -/
structure Buffer where
  key : Nat
  value : Message
  deriving DecidableEq

/-- A cause from a known route cannot masquerade as success or a missing route. -/
structure Fault where
  code : UCode
  error : code ≠ .ok
  known : code ≠ .notFound
  deriving DecidableEq

/-- The middleware gets content, never a key granting access to sender storage. -/
structure Copy where
  content : Message
  payloadCopies : Nat
  deriving DecidableEq

/-- One transfer copies even a present empty payload. Absence costs no copy. -/
def transfer (m : Message) : Copy := ⟨m, if m.payload.isSome then 1 else 0⟩

/-- At receipt, the allocator supplies a fresh key for the receiver's copy. -/
def take (c : Copy) (fresh : Nat) : Buffer × Nat :=
  let localCopy := transfer c.content
  (⟨fresh, localCopy.content⟩, localCopy.payloadCopies)

/-- Distinct allocations isolate the two owners while keeping all values equal. -/
theorem receivePrivate (b : Buffer) (fresh : Nat) (h : fresh ≠ b.key) :
    (take (transfer b.value) fresh).1 ≠ b ∧
    (take (transfer b.value) fresh).1.value = b.value := by
  exact ⟨fun eq => h (congrArg Buffer.key eq), rfl⟩

/-- Each leg counts exactly one payload copy whenever bytes are present. -/
theorem copyCounts (m : Message) (bs : List UInt8) (key : Nat) (h : m.payload = some bs) :
    (transfer m).payloadCopies = 1 ∧ (take (transfer m) key).2 = 1 := by
  simp [transfer, take, h]

/-- Success releases the original. Failure returns it, even on possible exposure. -/
inductive Result where
  | sent (copied : Copy)
  | returned (cause : UCode) (original : Buffer) (exposed : Option Copy)
  deriving DecidableEq

/-- Binding observations distinguish full-route refusal from a failure after exposure. -/
inductive Attempt where
  | full | transferred | fault (cause : Fault) (exposed : Bool)
  deriving DecidableEq

/-- The single caller token is moved into the attempt. Only failure restores it. -/
def send (known : Bool) (a : Attempt) (b : Buffer) : Result :=
  if !known then .returned .notFound b none
  else match a with
    | .full => .returned .resourceExhausted b none
    | .transferred => .sent (transfer b.value)
    | .fault f visible => .returned f.code b (if visible then some (transfer b.value) else none)

/-- Every failure returns exactly the same allocation and message. -/
theorem returnedIntact (k : Bool) (a : Attempt) (b other : Buffer) (code copy)
    (h : send k a b = .returned code other copy) : other = b := by
  cases k <;> cases a <;> simp [send] at h <;> exact h.2.1.symm

/-- Project the next caller state from a completed attempt. -/
def caller : Result → Option Buffer
  | .sent _ => none
  | .returned _ b _ => some b

/-- No second send is possible from an already consumed caller state. -/
def attempt (owner : Option Buffer) (k : Bool) (a : Attempt) : Option Result :=
  owner.map (send k a)

/-- A successful move rules out reusing the same token on the next attempt. -/
theorem moveOnce (b : Buffer) (a : Attempt) :
    attempt (caller (send true .transferred b)) true a = none := by rfl

private def frame : Buffer := ⟨3, ⟨[7], some 9, some []⟩⟩
private def lost : Fault := ⟨.dataLoss, by decide, by decide⟩
#guard send true .transferred frame = .sent ⟨frame.value, 1⟩
#guard send true .full frame = .returned .resourceExhausted frame none
#guard send true (.fault lost true) frame = .returned .dataLoss frame (some ⟨frame.value, 1⟩)
#guard (take (transfer frame.value) 5).1.key = 5
#guard (transfer ⟨[], none, none⟩).payloadCopies = 0
#guard attempt none true .transferred = none

/-- A live received allocation is indexed by its own handle. Absence means free. -/
abbrev Arena := Nat → Option Message

/-- Returning one held buffer leaves every other key alone. -/
def release (a : Arena) (key : Nat) : Option Arena :=
  if (a key).isSome then some (fun j => if j = key then none else a j) else none

/-- A second drop is rejected, and the released key is no longer readable. -/
theorem noDoubleDrop (a b : Arena) (i : Nat) (h : release a i = some b) :
    b i = none ∧ release b i = none := by
  unfold release at h
  split at h <;> simp at h
  subst b
  simp [release]

/-- Releasing a receiver cannot return another receiver's private storage. -/
theorem releaseIsolated (a b : Arena) (i j : Nat) (ne : j ≠ i)
    (h : release a i = some b) : b j = a j := by
  unfold release at h
  split at h <;> simp at h
  subst b
  simp [ne]

private def pair : Arena := fun i => if i < 2 then some frame.value else none
#guard ((release pair 0).bind (· 1)) = some frame.value
#guard ((release pair 0).bind (release · 0)).isNone
#guard (release pair 2).isNone

/-- Which public boundary receives the attempt matters for an unknown route. -/
inductive Boundary where
  | library | binding
  deriving DecidableEq

/-- The selected receive mode. Only push routes have a sink lifecycle. -/
inductive Mode where
  | pull | detached | attached | active
  deriving DecidableEq

/-- Capability and route existence are different facts. -/
structure Service where
  known : Bool
  pull : Bool
  push : Bool
  mode : Mode
  deriving DecidableEq

/-- At the library, lookup always comes first. A direct unsupported receive or
    attach does not consult the route. -/
def precheck (atLayer : Boundary) (known supported : Bool) : UCode :=
  if atLayer = .library && !known then .notFound
  else if !supported then .unimplemented
  else if !known then .notFound
  else .ok

/-- A frame takes just the FIFO head. Empty and failure are distinguishable. -/
inductive Pull where
  | frame (first : Message) (remaining : List Message)
  | empty
  | error (code : UCode)
  deriving DecidableEq

/-- A single nonblocking pull. No post-fault queue disposition is inferred. -/
def receive (atLayer : Boundary) (s : Service) (q : List Message) (fault : Option Fault) : Pull :=
  let code := precheck atLayer s.known s.pull
  if code ≠ .ok then .error code
  else if s.mode ≠ .pull then .error .failedPrecondition
  else match fault, q with
    | some f, _ => .error f.code
    | none, [] => .empty
    | none, m :: rest => .frame m rest

/-- A real pull fault wins over a queued frame and over emptiness alike. -/
theorem faultFirst (q : List Message) (f : Fault) (push : Bool) (layer : Boundary) :
    receive layer ⟨true, true, push, .pull⟩ q (some f) = .error f.code := by
  cases layer <;> rfl

/-- Successful pull consumes the oldest entry and preserves the suffix exactly. -/
theorem oldestFirst (m : Message) (rest : List Message) (p : Bool) :
    receive .library ⟨true, true, p, .pull⟩ (m :: rest) none = .frame m rest := by rfl

private def queue : Service := ⟨true, true, false, .pull⟩
#guard receive .library queue [] none = .empty
#guard receive .library queue [frame.value] none = .frame frame.value []
#guard receive .library queue [frame.value] (some lost) = .error .dataLoss
#guard receive .library queue [] (some lost) = .error .dataLoss
#guard receive .binding {queue with known := false, pull := false} [] none = .error .unimplemented

/-- Attach asks for push support. Activation and detach operate on a fixed mode. -/
inductive Command where
  | attach | activate | detach
  deriving DecidableEq

-- SPEC-GAP [L02-GAP-01]: Choose Unimplemented on a direct unknown activate/detach
-- when the binding lacks push. Known pull routes always use FailedPrecondition.
/-- One completed control call. Refusals preserve the current mode. -/
def control (layer : Boundary) (s : Service) (cmd : Command) : UCode × Mode :=
  let code := precheck layer s.known (s.push || (s.known && cmd != .attach))
  if code ≠ .ok then (code, s.mode)
  else match cmd, s.mode with
    | .attach, .detached => (.ok, .attached)
    | .attach, .attached | .attach, .active => (.alreadyExists, s.mode)
    | .activate, .attached => (.ok, .active)
    | .detach, .attached | .detach, .active => (.ok, .detached)
    | _, _ => (.failedPrecondition, s.mode)

/-- Even an unimplemented method cannot mask a missing route at the library. -/
theorem lookupFirst (s : Service) (cmd : Command) (q f) (h : s.known = false) :
    control .library s cmd = (.notFound, s.mode) ∧
    receive .library s q f = .error .notFound := by
  simp [control, receive, precheck, h]

/-- An erroneous push control call cannot make a new sink active. -/
theorem controlAtomic (s : Service) (cmd : Command) (layer : Boundary)
    (h : (control layer s cmd).1 ≠ .ok) : (control layer s cmd).2 = s.mode := by
  unfold control at *
  dsimp only at *
  split <;> simp_all
  split <;> simp_all

private def sink : Service := ⟨true, true, true, .detached⟩
#guard control .library sink .attach = (.ok, .attached)
#guard control .library {sink with mode := .attached} .activate = (.ok, .active)
#guard control .library {sink with mode := .active} .attach = (.alreadyExists, .active)
#guard control .library sink .detach = (.failedPrecondition, .detached)
#guard control .binding {queue with known := false} .activate = (.unimplemented, .pull)
#guard control .library queue .activate = (.failedPrecondition, .pull)
#guard control .library queue .attach = (.unimplemented, .pull)
#guard control .library {queue with known := false} .attach = (.notFound, .pull)
#guard receive .library sink [] none = .error .failedPrecondition

end UPProtocol.Transport.Owned
