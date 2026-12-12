import UPProtocol.Prelude

/-!
# uSubscription v3 and v4, one topic at a time

* up-l3/usubscription/v3/README.adoc — req~usubscription-v3-subscribe-remote~1,
  req~usubscription-v3-unsubscribe-subscribe-pending~1,
  dsn~usubscription-v3-subscribe-remote-subscriber-change~1,
  dsn~usubscription-v3-unsubscribe-remote-subscriber-change~1.
* up-l3/usubscription/v4/overview-and-subscriber.adoc —
  req~usubscription-v4-subscribe-remote-response~1,
  req~usubscription-v4-unsubscribe-last-remote~1,
  req~usubscription-v4-unsubscribe-subscribe-pending~1.
* up-l3/usubscription/v4/topics-states-and-notifications.adoc —
  dsn~usubscription-v4-state-machine-remote-subscribe-pending~1,
  dsn~usubscription-v4-state-machine-remote-unsubscribe~1.
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc —
  req~usubscription-v4-remote-retry-indefinitely~1.
* up-core-api/uprotocol/core/usubscription/v3/usubscription.proto and
  up-core-api/uprotocol/core/usubscription/v4/usubscription.proto.

Events concern one valid topic. A client relationship and an outstanding
remote Unsubscribe confirmation are different subjects, even on the wire.
-/

namespace UPProtocol.Execution.USubscription

/-- Unique local subscriber identity after URI resolution. -/
abbrev ClientId := Nat

-- SPEC-GAP [L04-GAP-05]: v3 line 274 lacks v4's remaining-client guard.
-- Keep the literal reading executable alongside the proposed guarded v3 rule.
/-- Select the literal contract or the explicitly repaired v3 interpretation. -/
inductive Profile where
  | v3Text
  | v3Guarded
  | v4
  deriving DecidableEq, Repr

/-- Only these states belong to clients. An absent client is unsubscribed. -/
inductive Status where
  | unsubscribed
  | subscribePending
  | subscribed
  deriving DecidableEq, Repr

/-- Outstanding cancellation is a separate remote command state. -/
inductive Confirmation where
  | clear
  | unsubscribePending
  deriving DecidableEq, Repr

/-- The client statuses have different numeric tags in the two schemas. -/
def wireStatus (v : Profile) (status : Status) : Nat :=
  let base := if v = .v4 then 1 else 0
  match status with
  | .unsubscribed => base
  | .subscribePending => base + 1
  | .subscribed => base + 2

/-- Command confirmation has its own tag. V4 reserves zero for unspecified. -/
def pendingTag (v : Profile) : Nat := if v = .v4 then 4 else 3

/-- No client relationship can leak the remote cancellation state onto the wire. -/
theorem status_subjects_separate (v : Profile) (status : Status) :
    wireStatus v status ≠ pendingTag v := by
  cases v <;> cases status <;> decide

/-- A logical command number survives timeout retries. It is not a protobuf field. -/
inductive Command where
  | subscribe (generation : Nat)
  | unsubscribe (generation : Nat)
  deriving DecidableEq, Repr

/-- Common status of the tracked set, plus outstanding remote work and fresh IDs.
A successful UNSUBSCRIBED reply does not erase membership. -/
structure State where
  subscribers : List ClientId := []
  status : Status := .unsubscribed
  awaiting : Option Nat := none
  unconfirmed : List Nat := []
  retryStop : Option Nat := none
  next : Nat := 0
  deriving DecidableEq, Repr

/-- A removed holder never inherits a reply intended for remaining holders. -/
def statusOf (s : State) (client : ClientId) : Status :=
  if client ∈ s.subscribers then s.status else .unsubscribed

/-- A superseded command may still lack positive confirmation. -/
def confirmation (s : State) : Confirmation :=
  if s.unconfirmed.isEmpty then .clear else .unsubscribePending

/-- Each event generates at most one remote command. None also covers local-only changes. -/
structure Change where
  state : State
  send : Option Command := none
  deriving DecidableEq, Repr

/-- Accepted joins, explicit leaves and the replies or timeouts of logical commands. -/
inductive Event where
  | join (client : ClientId)
  | leave (client : ClientId)
  | reply (generation : Nat) (result : Option Status)
  | confirmStop (generation : Nat)
  | timeout (command : Command)
  deriving DecidableEq, Repr

/-- Add each holder once, including when the same client repeats Subscribe. -/
def track (client : ClientId) (holders : List ClientId) : List ClientId :=
  if client ∈ holders then holders else client :: holders

-- SPEC-GAP [L04-GAP-06]: An unconfirmed earlier Unsubscribe can coexist
-- with a pending Subscribe. The explicit resend rule takes priority over fan-in.
/-- First remote join sends once. An unconfirmed stop requires renewal even after supersession. -/
def join (remote : Bool) (s : State) (client : ClientId) : Change :=
  let holders := track client s.subscribers
  if !remote then
    {state := {s with subscribers := holders, status := .subscribed}}
  else if confirmation s = .unsubscribePending ∨ s.status = .unsubscribed then
    let renewed := {s with
      subscribers := holders, status := .subscribePending, awaiting := some s.next,
      retryStop := none, next := s.next + 1}
    ⟨renewed, some (.subscribe s.next)⟩
  else {state := {s with subscribers := holders}}

-- SPEC-GAP [L04-GAP-16]: A refusal can leave an UNSUBSCRIBED client tracked.
-- Remove that record locally. It holds no remote subscription to cancel.
/-- Remove a real member. The guarded profiles keep the remote subscription for other clients. -/
def leave (v : Profile) (remote : Bool) (s : State) (client : ClientId) : Change :=
  if client ∉ s.subscribers then {state := s}
  else
    let rest := s.subscribers.erase client
    let last := rest.isEmpty
    let after := {s with
      subscribers := rest, status := if last then .unsubscribed else s.status,
      awaiting := if last then none else s.awaiting}
    let literal := v = .v3Text ∧ s.status = .subscribePending
    if remote ∧ s.status ≠ .unsubscribed ∧ (last ∨ literal) then
      let stopped := {after with
        unconfirmed := s.next :: s.unconfirmed, retryStop := some s.next, next := s.next + 1}
      ⟨stopped, some (.unsubscribe s.next)⟩
    else {state := after}

-- SPEC-GAP [L04-GAP-07]: Ignore superseded Subscribe generations to keep
-- an out-of-order old reply from overwriting a more recent renewal.
/-- Apply a corresponding reply to all remaining clients. On failure, choose no optional resend. -/
def reply (s : State) (number : Nat) (result : Option Status) : State :=
  if s.awaiting = some number ∧ s.subscribers ≠ [] then
    {s with status := result.getD s.status, awaiting := none}
  else s

/-- Acknowledge only this stop. A later subscription retains its own status. -/
def confirmStop (s : State) (n : Nat) : State :=
  {s with
    unconfirmed := s.unconfirmed.erase n,
    retryStop := if s.retryStop = some n then none else s.retryStop}

/-- Only commands still needed after the five-minute timer remain eligible.
Five minutes is exact for v4 and the selected minimum for v3. -/
def retry (s : State) : Command → Option Command
  | .subscribe n =>
    if s.awaiting = some n ∧ s.subscribers ≠ [] then some (.subscribe n) else none
  | .unsubscribe n =>
    if s.retryStop = some n ∧ s.subscribers = [] then some (.unsubscribe n) else none

/-- The topic's locality and service profile stay fixed across a trace. -/
def step (v : Profile) (remote : Bool) (s : State) : Event → Change
  | .join c => join remote s c
  | .leave c => leave v remote s c
  | .reply n result => {state := reply s n result}
  | .confirmStop n => {state := confirmStop s n}
  | .timeout cmd => ⟨s, if remote then retry s cmd else none⟩

/-- In a normal in-flight episode the joining client shares the pending request. -/
theorem pending_join_no_duplicate (v : Profile) (s : State) (client n : Nat)
    (pending : s.status = .subscribePending) (waiting : s.awaiting = some n)
    (clear : confirmation s = .clear) :
    let changed := step v true s (.join client)
    changed.send = none ∧ changed.state.awaiting = some n ∧
      statusOf changed.state client = .subscribePending := by
  simp [step, join, clear, pending, waiting, statusOf, track]
  split <;> simp_all

/-- The first two distinct clients share exactly one command starting from empty. -/
theorem two_clients_one_request (v : Profile) (a b : ClientId) (distinct : a ≠ b) :
    let first := step v true {} (.join a)
    let second := step v true first.state (.join b)
    first.send = some (.subscribe 0) ∧ second.send = none ∧
      second.state.subscribers = [b, a] ∧ second.state.awaiting = some 0 := by
  simp [step, join, track, confirmation, Ne.symm distinct]

/-- Even a confirmed subscription must renew if a prior stop is unconfirmed. -/
theorem unconfirmed_stop_renews (s : State) (c : ClientId)
    (pending : confirmation s = .unsubscribePending) :
    (join true s c).send = some (.subscribe s.next) ∧
    (join true s c).state.status = .subscribePending ∧
    (join true s c).state.retryStop = none := by
  simp [join, pending]

/-- A first remote Unsubscribe requires the departing client to be the final member. -/
theorem only_last_leaves (v : Profile) (remote : Bool) (s : State) (client n : Nat)
    (guarded : v ≠ .v3Text) (sent : (leave v remote s client).send = some (.unsubscribe n)) :
    remote = true ∧ client ∈ s.subscribers ∧ s.subscribers.erase client = [] ∧
      (leave v remote s client).state.subscribers = [] := by
  simp [leave, guarded] at sent ⊢
  split at sent <;> simp_all
  split at sent <;> simp_all

/-- In both guarded profiles the last remote pending client actually triggers cancellation. -/
theorem last_pending_sends (v : Profile) (s : State) (client : ClientId)
    (last : s.subscribers = [client]) (pending : s.status = .subscribePending) :
    let change := step v true s (.leave client)
    change.send = some (.unsubscribe s.next) ∧ change.state.subscribers = [] ∧
      change.state.status = .unsubscribed ∧ confirmation change.state = .unsubscribePending := by
  simp [step, leave, last, pending, confirmation]

/-- Any different tracked subscriber blocks a new remote stop on the guarded profiles. -/
theorem remaining_client_guard (v : Profile) (s : State) (client other : ClientId)
    (guarded : v ≠ .v3Text) (different : other ≠ client) (tracked : other ∈ s.subscribers) :
    (step v true s (.leave client)).send = none := by
  have remains : other ∈ s.subscribers.erase client := by simpa [different] using tracked
  have nonempty : s.subscribers.erase client ≠ [] := List.ne_nil_of_mem remains
  simp [step, leave, guarded, nonempty]
  split <;> rfl

/-- A stale timeout cannot resend a cancellation once any client is present. -/
theorem no_stop_retry_with_clients (s : State) (n : Nat) (tracked : s.subscribers ≠ []) :
    retry s (.unsubscribe n) = none := by
  simp [retry, tracked]

/-- A matching successful response applies to exactly the still-tracked relationships. -/
theorem reply_fanout (s : State) (n : Nat) (result : Status) (client : ClientId)
    (waiting : s.awaiting = some n) :
    statusOf (reply s n (some result)) client =
      if client ∈ s.subscribers then result else .unsubscribed := by
  by_cases empty : s.subscribers = []
  · simp [statusOf, reply, empty]
  · simp [statusOf, reply, empty, waiting]

/-- A stale success or refusal cannot affect a new episode. -/
theorem outdated_reply_inert (s : State) (n : Nat) (result : Option Status)
    (old : s.awaiting ≠ some n) : reply s n result = s := by
  simp [reply, old]

/-- Retries and replies cannot add clients. Repeated joins keep a unique holder set. -/
theorem unique_membership (v : Profile) (remote : Bool) (s : State) (e : Event)
    (unique : s.subscribers.Nodup) : (step v remote s e).state.subscribers.Nodup := by
  have tracked (c : ClientId) : (track c s.subscribers).Nodup := by
    unfold track
    split <;> simp_all
  cases e with
  | join c =>
    simp only [step, join]
    split
    · exact tracked c
    · split <;> exact tracked c
  | leave c =>
    simp only [step, leave]
    split
    · exact unique
    · split <;> exact unique.erase _
  | reply n result =>
    simp only [step, reply]
    split <;> exact unique
  | confirmStop _ | timeout _ => exact unique

/-- Observable command history and final state of an event sequence. -/
def run (v : Profile) (remote : Bool) (s : State) : List Event → State × List Command
  | [] => (s, [])
  | e :: es =>
    let change := step v remote s e
    let rest := run v remote change.state es
    (rest.1, change.send.toList ++ rest.2)

/-- Operational trace relation, with explicit intermediate states and emitted commands. -/
inductive Executes (v : Profile) (remote : Bool) :
    State → List Event → State → List Command → Prop where
  | done (s) : Executes v remote s [] s []
  | advance {s e es change final commands}
      (first : step v remote s e = change)
      (rest : Executes v remote change.state es final commands) :
      Executes v remote s (e :: es) final (change.send.toList ++ commands)

/-- Every legal transition sequence agrees with the executable interpreter. -/
theorem execution_agrees (v : Profile) (remote : Bool) (s final : State) (es : List Event)
    (commands : List Command) (trace : Executes v remote s es final commands) :
    run v remote s es = (final, commands) := by
  induction trace with
  | done => rfl
  | advance first _ ih => simp [run, first, ih]

/-- For fixed inputs and policy, both the resulting state and complete command trace are unique. -/
theorem transition_determinism (v : Profile) (remote : Bool) (s a b : State) (es : List Event)
    (xs ys : List Command) (left : Executes v remote s es a xs)
    (right : Executes v remote s es b ys) : a = b ∧ xs = ys := by
  have equal := (execution_agrees _ _ _ _ _ _ left).symm.trans (execution_agrees _ _ _ _ _ _ right)
  exact Prod.mk.inj equal

/-- Every input trace has a legal execution, including traces with stale replies. -/
theorem run_executes (v : Profile) (remote : Bool) (s : State) (es : List Event) :
    Executes v remote s es (run v remote s es).1 (run v remote s es).2 := by
  induction es generalizing s with
  | nil => exact .done s
  | cons e es ih =>
    exact .advance (change := step v remote s e) rfl (ih _)

/-- Relevant fields of the service UUri, keeping method and reply resources distinct. -/
structure ServiceUri where
  authority : Nat
  serviceType : Nat
  instanceId : Nat
  major : Nat
  resource : Nat
  deriving DecidableEq, Repr

/-- V3 request envelope plus the top-level protobuf field numbers and opaque values. -/
structure Relay where
  source : ServiceUri
  sink : ServiceUri
  fields : List (Nat × Nat)
  deriving DecidableEq, Repr

-- SPEC-GAP [L04-GAP-08]: v3 proto comments mention subscriber fields that
-- the actual request schemas reserve. The caller URI lives only in the envelope.
/-- Serialize the projection of a v3 remote command. The sending service owns the source URI. -/
def relayV3 (sender instanceId host remoteInstance topic : Nat) (attrs : Option Nat)
    (cmd : Command) : Relay :=
  let source : ServiceUri := ⟨sender, 0, instanceId, 3, 0⟩
  let target (method : Nat) : ServiceUri := ⟨host, 0, remoteInstance, 3, method⟩
  match cmd with
  | .subscribe _ =>
    ⟨source, target 1, (1, topic) :: attrs.toList.map (fun a => (3, a))⟩
  | .unsubscribe _ => ⟨source, target 2, [(1, topic)]⟩

/-- Both relays identify core.usubscription in UAttributes.source and never populate field 2. -/
theorem relay_identity (sender instanceId host remoteInstance topic : Nat) (attrs : Option Nat)
    (cmd : Command) :
    let wire := relayV3 sender instanceId host remoteInstance topic attrs cmd
    wire.source = ⟨sender, 0, instanceId, 3, 0⟩ ∧
      (1, topic) ∈ wire.fields ∧ 2 ∉ wire.fields.map Prod.fst := by
  cases cmd <;> cases attrs <;> simp [relayV3]

private def shared : List Event := [.join 7, .join 8, .leave 7]
private def stopping : List Event := [.join 7, .reply 0 (some .subscribed), .leave 7]
private def renewed : List Event := stopping ++ [.join 8, .reply 2 (some .subscribed), .join 9]

#guard (run .v4 false {} [.join 7, .join 7]) = ({subscribers := [7], status := .subscribed}, [])
#guard (run .v3Guarded true {} shared).2 = [.subscribe 0]
#guard (run .v4 true {} shared).2 = [.subscribe 0]
-- Literal v3 exposes the conflict with the remaining-client requirement.
#guard (run .v3Text true {} shared).2 = [.subscribe 0, .unsubscribe 1]
#guard (run .v4 true {} [.leave 7]) = ({}, [])
#guard statusOf (run .v4 true {} (shared ++ [.reply 0 (some .subscribed)])).1 7 = .unsubscribed
#guard statusOf (run .v4 true {} (shared ++ [.reply 0 (some .subscribed)])).1 8 = .subscribed
#guard (run .v4 true {} [.join 7, .reply 0 (some .unsubscribed)]).1.subscribers = [7]
#guard (run .v4 true {} [.join 7, .reply 0 (some .unsubscribed), .leave 7]).2 = [.subscribe 0]
#guard (run .v4 true {} [.join 7, .reply 0 none]).1.status = .subscribePending
#guard (run .v3Guarded true {} [.join 7, .timeout (.subscribe 0)]).2 = [.subscribe 0, .subscribe 0]
#guard (run .v4 true {} stopping).2 = [.subscribe 0, .unsubscribe 1]
#guard confirmation (run .v4 true {} stopping).1 = .unsubscribePending
#guard (run .v4 true {} renewed).2 = [.subscribe 0, .unsubscribe 1, .subscribe 2, .subscribe 3]
#guard (run .v4 true {} (renewed ++ [.timeout (.unsubscribe 1)])).2 = (run .v4 true {} renewed).2
#guard (run .v4 true {} (stopping ++ [.join 8, .join 9, .reply 2 (some .subscribed)])).1.status =
    .subscribePending
#guard confirmation (run .v4 true {} (renewed ++ [.confirmStop 1])).1 = .clear
#guard (relayV3 17 1 20 1 42 (some 91) (.subscribe 3)).fields = [(1, 42), (3, 91)]
#guard (relayV3 17 1 20 1 42 none (.unsubscribe 4)).source = ⟨17, 0, 1, 3, 0⟩
#guard (2, 7) ∉ (relayV3 17 1 20 1 42 (some 7) (.subscribe 3)).fields
#guard wireStatus .v4 .subscribed ≠ wireStatus .v3Text .subscribed

end UPProtocol.Execution.USubscription
