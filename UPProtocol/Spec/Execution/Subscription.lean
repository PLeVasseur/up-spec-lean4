import UPProtocol.Spec.Execution.SubscriptionWire

/-!
# One topic with multiple subscribers and independent attempts

## Main definitions
`step` consumes one serialized input. `issue` records a distinct command attempt.
`advance` expires holders before business actions and retires ended calls.

## up-spec References
* up-l3/usubscription/v3/README.adoc, req~usubscription-v3-subscribe-remote-response~1
* up-l3/usubscription/v4/overview-and-subscriber.adoc:323-383,451-549
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:59-94,149-178,302-312
* up-l3/usubscription/v4/topics-states-and-notifications.adoc:146-217,231-271
-/

namespace UPProtocol.Execution.Subscription

/-- Same-host cross-network handoff and shared demand are deployment decisions. -/
structure Policy where
  /-- Service rules. -/
  version : Version := .v4
  /-- Local authority. -/
  host : String := "a"
  /-- Topic indexing this machine. -/
  topic : Uri := ⟨"b", 1, 1, 1, 32768⟩
  /-- Subscriber and publisher share a transport. -/
  sameNetwork : Bool := true
  /-- Same pubsub stack. -/
  sameImplementation : Bool := true
  /-- Select a responsible bridge for a same-host relay. -/
  terminate : Bool := true
  /-- Apply the last-member amendment in v3. -/
  guarded : Bool := false
  /-- Alternative v3 reading for nonmembers. -/
  memberOnly : Bool := false
  /-- Proposed supersession of live starts. -/
  newestOnly : Bool := false
  /-- Restart idle pending work on fresh demand. -/
  recover : Bool := false
  /-- Ask upstream for indefinite, full-rate coverage. -/
  fullRate : Bool := true
  /-- Configured minimum in milliseconds. -/
  v3Timeout : Nat := 300000
  deriving Repr

/-- Host decides v3 locality. Network and implementation also matter in v4. -/
def Policy.remote (p : Policy) : Bool :=
  (p.topic.host != "" && p.topic.host != p.host) ||
    (p.version == .v4 && !(p.sameNetwork && p.sameImplementation))

/-- The v3 minimum and the exact v4 timeout use the same units. -/
def Policy.timeout (p : Policy) : Nat :=
  if p.version == .v3 then max 300000 p.v3Timeout else 300000

/-- Persistent row in the topic's directory. -/
structure Holder where
  /-- Subscriber identity. -/
  client : Nat
  /-- Independent lifetime and rate. -/
  options : Options := {}
  /-- Last sampled publication. -/
  last : Option Nat := none
  deriving DecidableEq, Repr

/-- Retry lifecycle, with a cancellation window between timeout and dispatch. -/
inductive Phase where
  /-- RPC can still accept a response. -/
  | live
  /-- Previous wire RPC has ended. -/
  | timedOut
  /-- Recheck need before dispatch. -/
  | queued
  /-- Accept confirmation only. -/
  | superseded
  deriving DecidableEq, Repr

/-- Logical command and current RPC attempt. -/
structure Call where
  /-- Fresh per transmission. -/
  id : Nat
  /-- Last empty-to-nonempty boundary. -/
  episode : Nat
  /-- Start or stop. -/
  kind : Kind
  /-- Inclusive reply deadline. -/
  due : Nat
  /-- Options sent on this command. -/
  options : Options
  /-- Current wait state. -/
  phase : Phase := .live
  deriving DecidableEq, Repr

/-- Materialize an outgoing logical command on this topic at concrete endpoints. -/
def encodeCall (p : Policy) (src dst : UInt16) (c : Call) : Option Relay :=
  relay p.version p.host src dst p.topic c.kind c.options

/-- A change snapshot survives erasure. -/
structure Change where
  /-- Topic key. -/
  topic : Uri
  /-- Subscriber and options. -/
  holder : Holder
  /-- New status. -/
  status : Relation
  deriving DecidableEq, Repr

/-- Observable outputs in order, including the dynamic sampling consumer. -/
inductive Output where
  /-- Subscribe response. -/
  | subscribed (topic : Uri) (r : Relation)
  /-- Present empty success. -/
  | ok
  /-- Local failure. -/
  | error (code : UCode)
  /-- Remote command in the outbox. -/
  | sent (call : Call)
  /-- Final or ordinary v3 Update. -/
  | update (c : Change)
  /-- Change on service resource 0x8000. -/
  | publish (c : Change)
  /-- Holder notification. -/
  | notify (c : Change)
  /-- Separate registered audience. -/
  | observe (client : Nat) (c : Change)
  /-- Unfiltered FetchSubscriptions. -/
  | fetched (rows : List Change)
  /-- Dynamic delivery opportunity. -/
  | sampled (client : Nat)
  /-- Malformed response. -/
  | protocolError
  /-- Unresolved same-service relay. -/
  | loop
  /-- Persistent and volatile tables have been cleared. -/
  | cleared
  deriving DecidableEq, Repr

/-- Durable rows, remote episode state and independent observation traces. -/
structure State where
  /-- Shared test clock in ms. -/
  now : Nat := 0
  /-- Durable per-client options. -/
  holders : List Holder := []
  /-- Fanout common to the tracked rows. -/
  status : Relation := .off
  /-- Local belief about the remote topic. -/
  remoteStatus : Relation := .off
  /-- Actual upstream coverage after peer actions. -/
  peer : Option Options := none
  /-- Persisted independently. -/
  observers : List Nat := []
  /-- Active membership generation. -/
  episode : Nat := 0
  /-- Fresh wire number. -/
  next : Nat := 0
  /-- Every actionable call, including retries. -/
  calls : List Call := []
  /-- Summarize unconfirmed ended stops. -/
  unresolved : Bool := false
  /-- Failure or malformed reply observed. -/
  failed : Bool := false
  /-- A success reported pending. -/
  remotePending : Bool := false
  /-- Packets still subject to peer scheduling. -/
  transit : List Call := []
  /-- Output history, outside service storage. -/
  log : List Output := []
  deriving Repr

/-- No record always reads unsubscribed. -/
def State.read (s : State) (id : Nat) : Relation :=
  if s.holders.any (·.client == id) then s.status else .off

/-- Confirmation debt includes superseded stops even though retries have ceased. -/
def State.debt (s : State) : Bool := s.unresolved || s.calls.any (·.kind == .stop)

/-- The actual upstream contract can expire while a longer-lived local holder remains. -/
def alive (now : Nat) (o : Options) : Bool := o.expiry.all (now ≤ ·)

/-- A shared contract covers a holder's lifetime and maximum tolerated interval. -/
def covers (shared localOpts : Options) : Bool :=
  shared.expiry.all (fun t => localOpts.expiry.any (· ≤ t)) &&
    (shared.period.getD 0 ≤ localOpts.period.getD 0)

-- SPEC-GAP [A04-S23]: Holder cancellation does not revoke observer rights.
/-- Snapshot fanout uses pre-removal roles. Reset also notifies former holders. -/
def notices (p : Policy) (s : State) (c : Change) (leaving reset : Bool) : List Output :=
  let audience := s.observers.map (Output.observe · c)
  if p.version == .v3 then [.update c] ++ audience
  else (if reset then [] else [.publish c]) ++
    (if leaving && !reset then [] else [.notify c]) ++ audience

/-- Record net changes to relationships and their options. -/
def persist (p : Policy) (s : State) (rows : List Holder) (r : Relation)
    (leaving := false) : State :=
  let before := s.holders.flatMap fun h =>
    if rows.any (·.client == h.client) || s.status == .off then []
    else notices p s ⟨p.topic, h, .off⟩ leaving false
  let after := rows.flatMap fun h =>
    if s.status == r && s.holders.contains h then []
    else notices p s ⟨p.topic, h, r⟩ false false
  { s with
    holders := rows, status := if rows.isEmpty then .off else r,
    log := s.log ++ before ++ after }

/-- End retry eligibility without fabricating a successful confirmation. -/
def supersede (c : Call) : Call :=
  if c.kind == .stop && c.phase == .live then { c with phase := .superseded } else c

/-- Every transmission receives a fresh id and the full command timeout. -/
def issue (p : Policy) (s : State) (k : Kind) (o : Options) : State :=
  let c : Call := ⟨s.next, s.episode, k, s.now + p.timeout, o, .live⟩
  let prior := if k == .start then s.calls.map supersede else s.calls
  let keep := prior.filter fun a =>
    if k == .stop then true else
      if a.kind == .stop then a.phase == .superseded else !p.newestOnly
  let debt := s.unresolved || prior.any (fun a => a.kind == .stop && !keep.contains a)
  let t := if k == .start then persist p s s.holders .pending else s
  { t with
    calls := c :: keep, unresolved := debt, next := s.next + 1,
    transit := c :: s.transit, log := t.log ++ [.sent c], failed := false,
    remotePending := false, remoteStatus := if k == .start then .pending else .off }

-- SPEC-GAP [A04-S06,A04-S15,A04-S25]: Debt overrides fan-in. Idle pending recovery is a policy.
/-- Evaluate demand before adding the new row. -/
def needsStart (p : Policy) (s : State) : Bool :=
  p.remote && (s.debt || s.holders.isEmpty ||
    (!s.calls.any (·.kind == .start) && (s.status == .off ||
      (p.recover && s.status == .pending))))

-- SPEC-GAP [A04-S16,A04-S17]: Full-rate upstream, per-holder sampling and bridge termination.
/-- Accept one join or renewal, changing options only after validation. -/
def join (p : Policy) (s : State) (id : Nat) (o : Options) : State :=
  if !validTopic p.version p.topic || (p.version == .v4 && !alive s.now o) then
    { s with log := s.log ++ [.error .invalidArgument] }
  else
    let rows := { client := id, options := o } :: s.holders.filter (·.client != id)
    let send := needsStart p s
    let r := if !p.remote then Relation.active else if send then .pending else s.status
    let base := persist p s rows r
    let t := { base with episode := s.episode + (if s.holders.isEmpty then 1 else 0) }
    let u := if send then issue p t .start (if p.fullRate then {} else o) else t
    { u with log := u.log ++ [.subscribed p.topic r] }

-- SPEC-GAP [A04-S05,A04-S13,A04-S14]: Topic-level v3, member-only v3, or last-member guard.
/-- A refusal is tracked but no longer established. -/
def stopDue (p : Policy) (r : Relation) (member last : Bool) : Bool :=
  p.remote && match r with
    | .active => member && last
    | .off => false
    | .pending =>
      if p.version == .v4 || p.guarded then member && last else !p.memberOnly || member

/-- Last removal retires all Subscribe attempts of this episode. -/
def retire (s : State) : State :=
  if s.holders.isEmpty then { s with calls := s.calls.filter (·.kind == .stop) } else s

/-- Idempotent empty response, including the no-record case. -/
def leave (p : Policy) (s : State) (id : Nat) : State :=
  if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
  else
    let rows := s.holders.filter (·.client != id)
    let due := stopDue p s.status (s.holders.any (·.client == id)) rows.isEmpty
    let t := retire (persist p s rows s.status true)
    let u := if due then issue p t .stop {} else t
    { u with log := u.log ++ [.ok] }

/-- Age all holders independently. Expiry alone sends no stop. -/
def advance (p : Policy) (s : State) (now : Nat) : State :=
  let t := retire (persist p s (s.holders.filter (alive now ·.options)) s.status)
  let ended := fun (c : Call) => c.phase == .superseded && now > c.due
  { t with
    now, unresolved := t.unresolved || t.calls.any ended,
    calls := t.calls.filter (fun c => !ended c),
    peer := t.peer.filter (alive now) }

/-- Peer application is independent of local RPC completion and can be reordered. -/
def applyPeer (p : Policy) (s : State) (id : Nat) : State :=
  match s.transit.find? (·.id == id) with
  | none => s
  | some c =>
    let t := { s with transit := s.transit.filter (·.id != id) }
    if p.topic.host == p.host && p.remote && !p.terminate then
      { t with log := t.log ++ [.loop], transit := s.transit }
    else if s.now > c.due then t
    else { t with peer := if c.kind == .start && alive s.now c.options then
                            some c.options else none }

/-- Result domain at the RPC boundary. Silence is modeled with a timer instead. -/
inductive Reply where
  /-- Decodable status object or defaulted scalar. -/
  | success (field : Option Nat)
  /-- Non-OK RPC. -/
  | failure
  /-- Missing body or unusable status object. -/
  | malformed
  /-- Successful stop. -/
  | confirmed
  deriving DecidableEq, Repr

/-- Apply an already correlated Subscribe reply, retaining every other attempt. -/
def fanout (p : Policy) (s : State) (r : Relation) : State :=
  { persist p s s.holders r with
    remoteStatus := r, failed := false,
    remotePending := r == .pending }

-- SPEC-GAP [A04-S07]: All timely replies in a live episode apply unless superseded by policy.
/-- Only the addressed attempt ends. A failed stop remains unconfirmed. -/
def reply (p : Policy) (s : State) (id : Nat) (result : Reply) : State :=
  match s.calls.find? (·.id == id) with
  | none => s
  | some c =>
    if s.now > c.due || (c.phase != .live && c.phase != .superseded) then s
    else
      let t := { s with calls := s.calls.filter (·.id != id) }
      if c.kind == .stop then { t with unresolved := s.unresolved || result != .confirmed }
      else if c.episode != s.episode || s.holders.isEmpty then t
      else
        let bad := { t with failed := true, log := t.log ++ [.protocolError] }
        match result with
        | .success field => (decode p.version field).elim bad (fanout p t)
        | .failure => { t with failed := true }
        | _ => bad

/-- A timeout only ends the wire attempt, with no synchronous resend. -/
def timeout (now id : Nat) (c : Call) : Call :=
  if c.id == id && c.phase == .live && now > c.due then { c with phase := .timedOut }
  else c

/-- Check current need at the actual retry point. -/
def required (s : State) (c : Call) : Bool :=
  if c.kind == .start then c.episode == s.episode && !s.holders.isEmpty
  else c.phase != .superseded && s.holders.isEmpty

/-- A retry replaces just this expired attempt, preserving independent subscriptions. -/
def retry (p : Policy) (s : State) (id : Nat) : State :=
  match s.calls.find? (·.id == id) with
  | none => s
  | some c =>
    if c.phase == .queued && required s c then
      issue p { s with calls := s.calls.filter (·.id != id) } c.kind c.options
    else s

/-- Dynamic consumer sampling. An omitted period allows every arrival. -/
def sample (p : Policy) (s : State) : State :=
  let due := fun (h : Holder) =>
    !p.remote || p.version == .v3 || h.last.all fun t => t + (h.options.period.getD 0).toNat ≤ s.now
  if s.status != .active then s else
    { s with
      log := s.log ++ (s.holders.filter due).map (fun h => .sampled h.client),
      holders := s.holders.map (fun h => if due h then { h with last := some s.now } else h) }

/-- Local and remote input alphabet. Clock advances are explicit. -/
inductive Event where
  /-- Add or update. -/
  | join (id : Nat) (o : Options)
  /-- Explicit cancellation. -/
  | leave (id : Nat)
  /-- Process expiry. -/
  | tick (now : Nat)
  /-- Apply an outbound packet. -/
  | peer (id : Nat)
  /-- Accept a wire reply. -/
  | reply (id : Nat) (r : Reply)
  /-- Timeout observation. -/
  | timer (id : Nat)
  /-- Schedule retry. -/
  | queue (id : Nat)
  /-- Attempt resend. -/
  | retry (id : Nat)
  /-- Optional v4 resend after a failure while demand survives. -/
  | recover
  /-- Register an observer. -/
  | watch (id : Nat)
  /-- Fetch this topic. -/
  | fetch
  /-- Publication arrival. -/
  | sample
  /-- Reload durable directory and command journal. -/
  | restart
  /-- Reset from an authenticated service source. -/
  | reset (callerType : UInt16)

/-- Clear storage before emitting reset notifications from a retained snapshot. -/
def reset (p : Policy) (s : State) : State :=
  let events := s.holders.flatMap fun h => notices p s ⟨p.topic, h, .off⟩ false true
  { next := s.next, now := s.now, episode := s.episode + 1, peer := s.peer,
    transit := s.transit, log := s.log ++ [.cleared] ++ events ++ [.ok] }

/-- Serialized processing. Restart only resets volatile sampling history. -/
def step (p : Policy) (s : State) : Event → State
  | .join id o => join p s id o
  | .leave id => leave p s id
  | .tick n => advance p s (max n s.now)
  | .peer id => applyPeer p s id
  | .reply id r => reply p s id r
  | .timer id => { s with calls := s.calls.map (timeout s.now id) }
  | .queue id => { s with calls := s.calls.map fun c =>
      if c.id == id && c.phase == .timedOut then { c with phase := .queued } else c }
  | .retry id => retry p s id
  | .recover =>
    if p.version == .v4 && s.failed && !s.holders.isEmpty then issue p s .start {} else s
  | .watch id => { s with observers := s.observers.insert id }
  | .fetch =>
    let rows := s.holders.map fun h => Change.mk p.topic h s.status
    { s with log := s.log ++ [.fetched rows] }
  | .sample => sample p s
  | .restart => { s with holders := s.holders.map fun h => { h with last := none } }
  | .reset caller =>
    if caller == 0 then reset p s else { s with log := s.log ++ [.error .permissionDenied] }

/-- Run from empty, with durable and transient output evidence. -/
def run (p : Policy) (events : List Event) : State := events.foldl (step p) {}

/-- Project command kinds and wire numbers in emission order. -/
def sends (s : State) : List (Kind × Nat) :=
  s.log.filterMap fun e => match e with
    | .sent c => some (c.kind, c.id)
    | _ => none

end UPProtocol.Execution.Subscription
