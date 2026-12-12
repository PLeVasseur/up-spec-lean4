import UPProtocol.Spec.Execution.SubscriptionWire

/-!
# One topic with multiple subscribers and independent attempts

## Main definitions
`step` consumes one serialized input. `issue` records a distinct command attempt.
`advance` expires holders before business actions and retires ended calls.

## up-spec References
* up-l3/usubscription/v3/README.adoc:189-204,281-291,687-710
* req~usubscription-v3-subscribe-remote-response~1
* up-l3/usubscription/v4/overview-and-subscriber.adoc:99-112,271-405,495-619
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:35-112,152-214,307-356
* up-l3/usubscription/v4/topics-states-and-notifications.adoc:166-258,274-315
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
  /-- Local and publisher-domain instances coincide for a shared service. -/
  localInstance : UInt16 := 1
  /-- Same host and distinct instances select a peer in v4. -/
  peerInstance : UInt16 := 1
  /-- Alternative v3 reading for nonmembers. -/
  memberOnly : Bool := false
  /-- Proposed supersession of live starts. -/
  newestOnly : Bool := false
  /-- Default to indefinite upstream coverage. False permits bounded relay leases. -/
  indefinite : Bool := true
  /-- Configured minimum in milliseconds. -/
  v3Timeout : Nat := 300000
  deriving Repr

/-- Host decides v3 locality. Network and implementation also matter in v4. -/
def Policy.remote (p : Policy) : Bool :=
  (p.topic.host != "" && p.topic.host != p.host) ||
    (p.version == .v4 && p.localInstance != p.peerInstance &&
      !(p.sameNetwork && p.sameImplementation))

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
def encodeCall (p : Policy) (c : Call) : Option Relay :=
  relay p.version p.host p.localInstance p.peerInstance p.topic c.kind c.options

/-- Visible holder fields exclude the sampling cursor. -/
structure Subscriber where
  /-- Caller identity. -/
  client : Nat
  /-- Public lease and period. -/
  options : Options := {}
  deriving DecidableEq, Repr

/-- Projection used for notification equality and fetching. -/
def Holder.visible (h : Holder) : Subscriber := ⟨h.client, h.options⟩

/-- A change snapshot survives erasure. -/
structure Change where
  /-- Topic key. -/
  topic : Uri
  /-- Subscriber and options. -/
  holder : Subscriber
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
  /-- Peer refused a past renewal. -/
  | rejected (id : Nat) (code : UCode)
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
  /-- Rejected wire IDs cannot later confirm establishment. -/
  rejected : List Nat := []
  /-- Last requested upstream coverage. -/
  promised : Options := {}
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
  /-- RPC failure permits the optional v4 resend. -/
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
    shared.period.all (fun n => localOpts.period.any (n ≤ ·))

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
    else notices p s ⟨p.topic, h.visible, .off⟩ leaving false
  let after := rows.flatMap fun h =>
    if s.status == r && s.holders.any (·.visible == h.visible) then []
    else notices p s ⟨p.topic, h.visible, r⟩ false false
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
    if k == .stop then a.kind == .stop else
      if a.kind == .stop then a.phase == .superseded else !p.newestOnly
  let debt := s.unresolved || prior.any (fun a => a.kind == .stop && !keep.contains a)
  let t := if k == .start then persist p s s.holders .pending else s
  { t with
    promised := o, calls := c :: keep, unresolved := debt, next := s.next + 1,
    transit := c :: s.transit, log := t.log ++ [.sent c], failed := false,
    remotePending := false, remoteStatus := if k == .start then .pending else .off }

/-- Start again on new demand after a completed but unestablished attempt. -/
def needsStart (p : Policy) (s : State) : Bool :=
  p.remote && (s.debt || s.holders.isEmpty ||
    (!s.calls.any (·.kind == .start) && s.status != .active))

/-- Combine the longest lifetime with the fastest period. Omission dominates both. -/
def aggregate (p : Policy) (rows : List Holder) : Options :=
  let merge := fun (o : Options) (h : Holder) =>
    Options.mk (do return max (← o.expiry) (← h.options.expiry))
      (do return min (← o.period) (← h.options.period))
  match rows with
  | [] => {}
  | h :: hs =>
    let o := hs.foldl merge h.options
    if p.indefinite then { o with expiry := none } else o

/-- Last removal retires all Subscribe attempts of this episode. -/
def retire (s : State) : State :=
  if s.holders.isEmpty then { s with calls := s.calls.filter (·.kind == .stop) } else s

/-- Accept one join or renewal, changing options only after validation. -/
def join (p : Policy) (s : State) (id : Nat) (o : Options) : State :=
  if !validTopic p.version p.topic || (p.version == .v4 && !alive s.now o) then
    { s with log := s.log ++ [.error .invalidArgument] }
  else
    let others := s.holders.filter (·.client != id)
    if !alive s.now o then
      let t := retire (persist p s others s.status)
      { t with log := t.log ++ [.subscribed p.topic .off] }
    else
      let last := (s.holders.find? (·.client == id)).bind Holder.last
      let rows := { client := id, options := o, last } :: others
      let send := needsStart p s || (p.remote && !covers s.promised o)
      let r := if !p.remote then Relation.active else if send then .pending else s.status
      let base := persist p s rows r
      let t := { base with episode := s.episode + (if s.holders.isEmpty then 1 else 0) }
      let u := if send then issue p t .start (aggregate p rows) else t
      { u with log := u.log ++ [.subscribed p.topic r] }

-- SPEC-GAP [A09-S05] V3 says a client calling on a pending topic. Membership is unstated.
/-- V3 cancels a pending topic even with survivors. V4 requires the last member. -/
def stopDue (p : Policy) (r : Relation) (member last : Bool) : Bool :=
  p.remote && match r with
    | .active => member && last
    | .off => false
    | .pending => if p.version == .v4 then member && last else !p.memberOnly || member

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
    if s.now > c.due then t
    else if c.kind == .stop then { t with peer := none }
    else if alive s.now c.options then { t with peer := some c.options }
    else if p.version == .v4 then
      { t with rejected := id :: s.rejected, log := t.log ++ [.rejected id .invalidArgument] }
    else { t with peer := none }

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

-- SPEC-GAP [A09-S07] Overlapping starts in one episode lack an explicit ordering rule.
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
        let bad := { t with failed := false, log := t.log ++ [.protocolError] }
        match (if s.rejected.contains id then Reply.failure else result) with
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
  /-- End the observer role without affecting holder rights. -/
  | unwatch (id : Nat)
  /-- Filter by topic pattern and optional authenticated client. -/
  | query (pattern : Uri) (client : Option Nat)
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
  let events := s.holders.flatMap fun h => notices p s ⟨p.topic, h.visible, .off⟩ false true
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
  | .unwatch id => { s with observers := s.observers.erase id }
  | .query pattern client =>
    let rows := s.holders.filter fun h => pattern.accepts p.topic && client.all (· == h.client)
    let xs := rows.map fun h => Change.mk p.topic h.visible s.status
    { s with log := s.log ++ [if pattern.valid then .fetched xs else .error .invalidArgument] }
  | .fetch =>
    let rows := s.holders.map fun h => Change.mk p.topic h.visible s.status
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
