import UPProtocol.Spec.Execution.SubscriptionWire

/-!
# One topic with multiple subscribers and independent attempts

## Main definitions
`step` consumes one serialized input. `issue` validates wire relay encoding before queuing any
logical attempt or transit packet and maintains a single current Subscribe attempt
per topic. `stopDue` requires membership in both v3 and v4. `advance`
expires holders, sends one v4 Unsubscribe when the last holder expires with residual peer
interest, and retires ended calls. `reset` preserves transport-level causal ordering
across resets, while `!p.orderedPeer` enables all three v4 unordered-peer repairs
using attributable echoed-topic replies. `Policy.remoteForwarding` is
separate from `Policy.remote` for cross-transport sampling.

## up-spec References
* up-l3/usubscription/v3/README.adoc:239-379,446-774,831-895,1065-1106
* req~usubscription-v3-subscribe-remote-response~2
* req~usubscription-v3-subscribe-remote-topic-mismatch-ignored~2
* req~usubscription-v3-malformed-remote-reply-no-retry-change~1
* req~usubscription-v3-subscribe-remote-no-duplicate~1
* dsn~usubscription-v3-state-machine-remote-subscribe-reused~2
* req~usubscription-v3-pending-cancel-stop-required-with-survivor~1
* req~usubscription-v3-fetch-subscribers~2
* dsn~usubscription-v3-fetch-subscriptions-unset-request~1
* def~usubscription-v3-wildcard-uri-predicate~1
* up-l3/usubscription/v4/overview-and-subscriber.adoc:376-420,551-998,1344-1466
* def~usubscription-v4-caller-identity~2
* req~usubscription-v4-caller-identity-source~2
* req~usubscription-v4-subscribe~3
* req~usubscription-v4-unsubscribe~3
* req~usubscription-v4-subscribe-remote~3
* req~usubscription-v4-subscribe-remote-no-duplicate-send~2
* req~usubscription-v4-remote-last-expiry-release~1
* def~usubscription-v4-remote-reply-correlation-retention~2
* req~usubscription-v4-remote-correlation-record-retained~1
* req~usubscription-v4-remote-unattributable-reply-ignored~1
* def~usubscription-v4-unsubscribe-positive-confirmation~3
* req~usubscription-v4-remote-stop-settled-once~1
* req~usubscription-v4-remote-stop-pending-marker~1
* req~usubscription-v4-remote-stale-stop-repair~2
* req~usubscription-v4-remote-stale-stop-duplicate-no-repair-send~1
* req~usubscription-v4-remote-stale-start-repair~3
* req~usubscription-v4-remote-stale-weaker-start-repair~2
* req~usubscription-v4-subscriber-filter-normalization~1
* req~usubscription-v4-fetch-subscriptions-subscriber-filter~2
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:221-340
* req~usubscription-v4-remote-unsubscribe-late-expired-no-settle~2
* up-l3/usubscription/v4/topics-states-and-notifications.adoc:192-315
-/

namespace UPProtocol.Execution.Subscription

/-- Same-host cross-network handoff, peer ordering and shared demand are deployment decisions. -/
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
  /-- Whether the transport/peer applies this service's requests in send order.
  When `false`, v4 unordered-peer repairs run on attributable superseded replies. -/
  orderedPeer : Bool := true
  /-- Default to indefinite upstream coverage. False permits bounded relay leases. -/
  indefinite : Bool := true
  /-- Configured minimum in milliseconds. -/
  v3Timeout : Nat := 300000
  /-- Optional RPC request deadline `D` in milliseconds (`none` uses `timeout`). -/
  rpcTimeout : Option Nat := none
  deriving Repr

/-- Cross-host or v4 cross-transport/cross-implementation forwarding.
Governs remote downsampling even on a shared-instance cross-transport topic. -/
def Policy.remoteForwarding (p : Policy) : Bool :=
  (p.topic.host != "" && p.topic.host != p.host) ||
    (p.version == .v4 && !(p.sameNetwork && p.sameImplementation))

/-- Distinct peer service requiring remote Subscribe/Unsubscribe RPCs. -/
def Policy.remote (p : Policy) : Bool :=
  (p.topic.host != "" && p.topic.host != p.host) ||
    (p.version == .v4 && p.localInstance != p.peerInstance &&
      !(p.sameNetwork && p.sameImplementation))

/-- The v3 minimum and the exact v4 timeout use the same units. -/
def Policy.timeout (p : Policy) : Nat :=
  if p.version == .v3 then max 300000 p.v3Timeout else 300000

/-- RPC request deadline duration `D`, independent of the 5-minute service retry timer. -/
def Policy.rpcDeadline (p : Policy) : Nat :=
  p.rpcTimeout.getD p.timeout

/-- Normalize an empty authority (`""`) to this service's concrete authority `p.host`, preserving
every other field and any named or wildcard (`"*"`) authority
(`req~usubscription-v4-subscriber-filter-normalization~1`,
`def~usubscription-v4-caller-identity~2`). -/
def Policy.normalizeUri (p : Policy) (u : Uri) : Uri :=
  if u.host == "" then { u with host := p.host } else u

/-- Canonical subscriber `UUri` for a local numeric client index on this service. -/
def Policy.subscriberUri (p : Policy) (client : Nat) : Uri :=
  ⟨p.host, client.toUInt16, 1, 1, 0⟩

/-- Persistent row in the topic's directory. -/
structure Holder where
  /-- Subscriber identity. -/
  client : Nat
  /-- Independent lifetime and rate. -/
  options : Options := {}
  /-- Last sampled publication. -/
  last : Option Nat := none
  /-- Optional explicit subscriber `UUri` (normalized at admission via `Policy.normalizeUri`). -/
  uri : Option Uri := none
  deriving DecidableEq, Repr

/-- Stored canonical subscriber `UUri` key (`def~usubscription-v4-caller-identity~2`). -/
def Holder.canonicalUri (p : Policy) (h : Holder) : Uri :=
  (h.uri.map p.normalizeUri).getD (p.subscriberUri h.client)

/-- Validate and normalize an incoming v4 caller `UUri` once to a concrete authority-qualified
key (`def~usubscription-v4-caller-identity~2`, `req~usubscription-v4-caller-identity-source~2`). -/
def Policy.canonicalCallerUri (p : Policy) (u : Uri) : Option Uri :=
  if u.concrete then some (p.normalizeUri u) else none

/-- Retry lifecycle, with a cancellation window between timeout and dispatch. -/
inductive Phase where
  /-- RPC can still accept a response. -/
  | live
  /-- Previous wire RPC has ended. -/
  | timedOut
  /-- Recheck need before dispatch. -/
  | queued
  /-- Superseded: accepts confirmation/repair evidence only, never decides status or retries. -/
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
  /-- Transport-level causal sequence number spanning resets. -/
  seq : Nat := 0
  deriving DecidableEq, Repr

/-- Retained attribution record for one remote Unsubscribe RPC attempt, binding retries to their
shared logical stop command `cmdId` through `rpcDue` (`D`) inclusive until `Reset()`
(`def~usubscription-v4-remote-reply-correlation-retention~2`). -/
structure StopRecord where
  /-- Wire attempt number (`Call.id`). -/
  id : Nat
  /-- Logical stop command identity shared across the initial send and all retries. -/
  cmdId : Nat
  /-- Inclusive RPC request deadline `D` (`t ≤ rpcDue`). -/
  rpcDue : Nat
  /-- True once a later command has superseded this logical stop. -/
  superseded : Bool := false
  /-- True once this RPC's `RpcClient` tenure committed its unique immutable terminal outcome. -/
  terminal : Bool := false
  deriving DecidableEq, Repr

/-- Materialize an outgoing logical command on this topic at concrete endpoints. The shared
directory relay transmits exactly the topic, the expiry and the period (`fields`). Producer
Any details are never relayed, and `aggregate` drops a finite expiry under `indefinite`. -/
def encodeCall (p : Policy) (c : Call) : Option Relay :=
  relay p.version p.host p.localInstance p.peerInstance p.topic c.kind c.options

/-- Endpoint policy checked at activation: both directory commands for this topic
can be materialized as wire relays, so no recorded remote attempt lacks a relay. -/
def Policy.endpointsValid (p : Policy) : Bool :=
  (relay p.version p.host p.localInstance p.peerInstance p.topic .start {}).isSome &&
    (relay p.version p.host p.localInstance p.peerInstance p.topic .stop {}).isSome

/-- Activate a policy only with valid endpoints when the topic is remote. -/
def Policy.activate (p : Policy) : Except UCode Policy :=
  if p.remote && !p.endpointsValid then .error .invalidArgument else .ok p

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
  /-- Logical remote command attempt in the outbox (only emitted with a valid wire relay). -/
  | sent (call : Call)
  /-- Wire transmission of that attempt. -/
  | transmitted (id : Nat) (relay : Relay)
  /-- Final or ordinary v3 Update. -/
  | update (c : Change)
  /-- Change on service resource 0x8000. -/
  | publish (c : Change)
  /-- Holder notification. -/
  | notify (c : Change)
  /-- Separate registered audience (numeric compatibility handle). -/
  | observe (client : Nat) (c : Change)
  /-- Separate registered audience keyed by canonical caller `UUri`. -/
  | observeUri (observer : Uri) (c : Change)
  /-- Unfiltered FetchSubscriptions. -/
  | fetched (rows : List Change)
  /-- V3 FetchSubscribers response: confirmed `SUBSCRIBED` subscriber URIs only. -/
  | fetchedSubscribers (subscribers : List Uri)
  /-- Dynamic delivery opportunity. -/
  | sampled (client : Nat)
  /-- Malformed response (including omitted or mismatched echoed topic). -/
  | protocolError
  /-- Peer refused a past renewal. -/
  | rejected (id : Nat) (code : UCode)
  /-- Persistent and volatile tables have been cleared. -/
  | cleared
  deriving DecidableEq, Repr

/-- Durable rows, remote episode state, unordered-peer repair history, and transport state. -/
structure State where
  /-- Shared test clock in ms. -/
  now : Nat := 0
  /-- Durable per-client options. -/
  holders : List Holder := []
  /-- Fanout common to the tracked rows. -/
  status : Relation := .off
  /-- Local belief about the remote topic. -/
  remoteStatus : Relation := .off
  /-- Last positively confirmed upstream grant not yet cleared by a stop or refusal;
  prevents a failed replacement `Subscribe` from leaking residual peer interest or forcing
  an unnecessary resend when returning to covered demand. -/
  established : Option Options := none
  /-- Pending peer interest left open by a current `SUBSCRIBE_PENDING` reply, tracked separately
  from `established` and from any replacement `Subscribe` attempt. -/
  pendingPeer : Option Options := none
  /-- Actual upstream coverage after peer actions. -/
  peer : Option Options := none
  /-- Rejected wire IDs cannot later confirm establishment. -/
  rejected : List Nat := []
  /-- Last requested upstream coverage. -/
  promised : Options := {}
  /-- Persisted independently (numeric compatibility handles). -/
  observers : List Nat := []
  /-- Persisted independently (canonical v4 observer `UUri` keys). -/
  observerUris : List Uri := []
  /-- Canonical-key bindings for numeric compatibility handles `(handle, canonicalUri)`. -/
  handleBindings : List (Nat × Uri) := []
  /-- Active membership generation. -/
  episode : Nat := 0
  /-- Fresh wire number. -/
  next : Nat := 0
  /-- Actionable calls (at most ONE current `.start` attempt, plus active stops). -/
  calls : List Call := []
  /-- Superseded/answered `.start` attempts retained through `D` for v4 unordered-peer repairs
  (NEVER decide status or retry). -/
  supersededStarts : List Call := []
  /-- Start IDs already answered once (suppresses duplicate Repair 3 weaker-start sends ONLY;
  never suppresses Repair 2 no-client withdrawals). -/
  answeredSuperseded : List Nat := []
  /-- Retained attribution records for all remote Unsubscribe RPC attempts in this generation. -/
  stopRecords : List StopRecord := []
  /-- Distinct logical stop command IDs in this generation still awaiting positive confirmation. -/
  pendingStops : List Nat := []
  /-- Distinct logical stop command IDs in this generation already positively confirmed. -/
  settledStops : List Nat := []
  /-- Logical command ID of the latest issued remote Unsubscribe in this generation. -/
  latestStopCmd : Option Nat := none
  /-- Next fresh logical stop command ID (monotonic across resets). -/
  nextCmd : Nat := 0
  /-- Transient logical stop ID carried from `retry` into `issue` so retries preserve command ID. -/
  retryCmd : Option Nat := none
  /-- Retained RPC request deadlines `(id, D)` for `.start` attempts. -/
  startDeadlines : List (Nat × Nat) := []
  /-- True after positive confirmation of the latest logical `.stop` until a later command. -/
  lastStopConfirmed : Bool := false
  /-- Summarize unconfirmed ended stops. -/
  unresolved : Bool := false
  /-- RPC failure permits the optional v4 resend. -/
  failed : Bool := false
  /-- A success reported pending. -/
  remotePending : Bool := false
  /-- Packets still subject to peer scheduling. -/
  transit : List Call := []
  /-- Monotonic transport-level command sequence number spanning resets. -/
  seq : Nat := 0
  /-- Sequence of the latest command applied by an ordered peer, spanning resets. -/
  peerSeq : Option Nat := none
  /-- Output history, outside service storage. -/
  log : List Output := []
  deriving Repr

/-- Look up the canonical `UUri` bound to numeric handle `id`, if recorded. -/
def State.boundUri (s : State) (id : Nat) : Option Uri :=
  (s.handleBindings.find? (·.1 == id)).map Prod.snd

/-- Resolve numeric compatibility handle `id` consistently to its canonical `UUri` key. -/
def State.resolveHandleUri (p : Policy) (s : State) (id : Nat) : Uri :=
  (s.boundUri id).getD
    ((s.holders.find? (·.client == id)).map (·.canonicalUri p) |>.getD (p.subscriberUri id))

/-- Record a handle-to-canonical-key binding, rejecting any attempt to rebind `id` to a
distinct canonical identity (against both `handleBindings` and live `holders`). -/
def State.bindHandle (p : Policy) (s : State) (id : Nat) (key : Uri) :
    Option (List (Nat × Uri)) :=
  let fromHolder := (s.holders.find? (·.client == id)).map (·.canonicalUri p)
  if fromHolder.any (· != key) then none
  else match s.boundUri id with
    | some old => if old == key then some s.handleBindings else none
    | none => some ((id, key) :: s.handleBindings)

/-- No record always reads unsubscribed. Resolves bound aliases to their canonical holder. -/
def State.read (s : State) (id : Nat) : Relation :=
  let boundKey := s.boundUri id
  if s.holders.any (fun h => h.client == id ||
      match boundKey, h.uri with
      | some k, some hu => k == hu
      | _, _ => false) then s.status else .off

/-- Read a caller's subscription status by canonical `UUri` key. -/
def State.readUri (p : Policy) (s : State) (u : Uri) : Relation :=
  let key := p.normalizeUri u
  if s.holders.any (fun h => h.canonicalUri p == key) then s.status else .off

/-- Confirmation debt: true while any logical stop in the current generation awaits positive
confirmation (`req~usubscription-v4-remote-stop-pending-marker~1`). -/
def State.debt (s : State) : Bool :=
  s.unresolved || !s.pendingStops.isEmpty || s.calls.any (·.kind == .stop)

/-- Lookup the logical stop command identity for wire attempt `id`. -/
def State.stopCmdOf (s : State) (id : Nat) : Option Nat :=
  (s.stopRecords.find? (·.id == id)).map StopRecord.cmdId

/-- Lookup the inclusive RPC request deadline `D` for attempt `c`, defaulting to `c.due`. -/
def State.attemptDeadline (s : State) (c : Call) : Nat :=
  if c.kind == .stop then
    (s.stopRecords.find? (·.id == c.id)).map StopRecord.rpcDue |>.getD c.due
  else
    (s.startDeadlines.find? (·.1 == c.id)).map Prod.snd |>.getD c.due

/-- The actual upstream contract can expire while a longer-lived local holder remains. -/
def alive (now : Nat) (o : Options) : Bool := o.expiry.all (now ≤ ·)

/-- A shared contract covers a holder's lifetime and maximum tolerated interval. -/
def covers (shared localOpts : Options) : Bool :=
  shared.expiry.all (fun t => localOpts.expiry.any (· ≤ t)) &&
    shared.period.all (fun n => localOpts.period.any (n ≤ ·))

/-- Snapshot fanout uses pre-removal roles. Reset also notifies former holders. -/
def notices (p : Policy) (s : State) (c : Change) (leaving reset : Bool) : List Output :=
  let audience :=
    s.observers.map (Output.observe · c) ++ s.observerUris.map (Output.observeUri · c)
  if p.version == .v3 then [.update c] ++ audience
  else (if reset then [] else [.publish c]) ++
    (if leaving && !reset then [] else [.notify c]) ++ audience

/-- Record net changes to relationships and their options. In v4, holder presence is matched
by canonical caller `UUri` key. -/
def persist (p : Policy) (s : State) (rows : List Holder) (r : Relation)
    (leaving := false) : State :=
  let sameCaller := fun (a b : Holder) =>
    if p.version == .v4 then a.canonicalUri p == b.canonicalUri p else a.client == b.client
  let before := s.holders.flatMap fun h =>
    if rows.any (sameCaller · h) || s.status == .off then []
    else notices p s ⟨p.topic, h.visible, .off⟩ leaving false
  let after := rows.flatMap fun h =>
    if s.status == r && s.holders.any (·.visible == h.visible) then []
    else notices p s ⟨p.topic, h.visible, r⟩ false false
  { s with
    holders := rows, status := if rows.isEmpty then .off else r,
    log := s.log ++ before ++ after }

/-- End retry eligibility on a prior stop without fabricating a successful confirmation. -/
def supersede (c : Call) : Call :=
  if c.kind == .stop && c.phase == .live then { c with phase := .superseded } else c

/-- Issue a new remote command ONLY if wire relay encoding succeeds.
Enforces a single current `.start` attempt per topic, preserves prior confirmed peer coverage
across replacement `.start` attempts, and preserves logical stop command identity across retries. -/
def issue (p : Policy) (s : State) (k : Kind) (o : Options) : State :=
  let c : Call := ⟨s.next, s.episode, k, s.now + p.timeout, o, .live, s.seq⟩
  match encodeCall p c with
  | none => { s with retryCmd := none, log := s.log ++ [.error .invalidArgument] }
  | some r =>
    let rpcDue := s.now + p.rpcDeadline
    let oldStarts := (s.calls.filter (·.kind == .start)).map
      fun a => { a with phase := .superseded }
    let isStopRetry := k == .stop && s.retryCmd.isSome
    let stopCmd := s.retryCmd.getD s.nextCmd
    let keep := if isStopRetry then s.calls.filter (·.kind == .stop) else []
    let unrecorded := s.calls.any fun a =>
      a.kind == .stop && !keep.contains a && (s.stopCmdOf a.id).isNone
    let stopRecords' :=
      if k == .stop then
        let baseRecs := if isStopRetry then s.stopRecords
          else s.stopRecords.map fun sr => { sr with superseded := true }
        { id := c.id, cmdId := stopCmd, rpcDue } :: baseRecs
      else
        s.stopRecords.map fun sr => { sr with superseded := true }
    let pendingStops' :=
      if k == .stop && !isStopRetry then stopCmd :: s.pendingStops else s.pendingStops
    let t := if k == .start then persist p s s.holders .pending else s
    { t with
      promised := if k == .start then o else t.promised
      established := if k == .stop then none else s.established
      pendingPeer := if k == .stop then none else s.pendingPeer
      calls := c :: keep
      supersededStarts := oldStarts ++ s.supersededStarts
      stopRecords := stopRecords'
      pendingStops := pendingStops'
      latestStopCmd := if k == .stop && !isStopRetry then some stopCmd else s.latestStopCmd
      nextCmd := if k == .stop && !isStopRetry then s.nextCmd + 1 else s.nextCmd
      retryCmd := none
      startDeadlines := if k == .start then (c.id, rpcDue) :: s.startDeadlines else s.startDeadlines
      lastStopConfirmed := false
      unresolved := s.unresolved || unrecorded
      next := s.next + 1
      seq := s.seq + 1
      transit := c :: s.transit
      log := t.log ++ [.sent c, .transmitted c.id r]
      failed := false
      remotePending := false
      remoteStatus := if k == .start then .pending else .off }

/-- Start again on new demand unless a live confirmed peer grant or live current attempt already
covers the topic (`req~usubscription-v3-subscribe-remote-no-duplicate~1`,
`dsn~usubscription-v3-state-machine-remote-subscribe-reused~2`). -/
def needsStart (p : Policy) (s : State) : Bool :=
  let liveConfirmed := s.established.any (alive s.now) ||
    (s.remoteStatus == .active && alive s.now s.promised)
  let liveAttempt := s.calls.any fun c =>
    c.kind == .start && c.phase == .live &&
      s.now ≤ c.due && s.now ≤ s.attemptDeadline c && c.episode == s.episode
  p.remote && (s.debt || (s.holders.isEmpty && !liveConfirmed) ||
    (!liveAttempt && !liveConfirmed && (s.status == .pending || s.status != .active)))

/-- Merge one holder's demand: the longest lifetime and the fastest period, omission dominating. -/
def mergeOptions (o : Options) (h : Holder) : Options :=
  Options.mk (do return max (← o.expiry) (← h.options.expiry))
    (do return min (← o.period) (← h.options.period))

/-- Combine the longest lifetime with the fastest period. Omission dominates both. Every
attempt, including a retry or recovery, recomputes this from the surviving holders. -/
def aggregate (p : Policy) (rows : List Holder) : Options :=
  match rows with
  | [] => {}
  | h :: hs =>
    let o := hs.foldl mergeOptions h.options
    if p.indefinite then { o with expiry := none } else o

/-- Last removal retires all Subscribe attempts of this episode into `supersededStarts`
(leaving only `.stop` calls in `calls`). -/
def retire (s : State) : State :=
  if s.holders.isEmpty then
    let oldStarts := (s.calls.filter (·.kind == .start)).map
      fun a => { a with phase := .superseded }
    { s with
      calls := s.calls.filter (·.kind == .stop)
      supersededStarts := oldStarts ++ s.supersededStarts }
  else s

/-- Accept one join or renewal with an optional explicit subscriber `UUri`.
In v4, normalizes the incoming caller source once to a concrete authority-qualified canonical key,
enforces consistent numeric-handle binding, evaluates coverage against ALL surviving post-join
demands over a live established grant (restoring `.active` on confirmed reuse) or a same-episode
live attempt within both deadlines, and honors stop debt. Preserves v3 behavior. -/
def joinWithUri (p : Policy) (s : State) (id : Nat) (clientUri : Option Uri)
    (o : Options) : State :=
  if !validTopic p.version p.topic then
    { s with log := s.log ++ [.error .invalidArgument] }
  else if p.version == .v4 then
    let key? : Option Uri :=
      match clientUri with
      | some u => p.canonicalCallerUri u
      | none => some (s.resolveHandleUri p id)
    match key? with
    | none => { s with log := s.log ++ [.error .invalidArgument] }
    | some key =>
      if !alive s.now o then
        { s with log := s.log ++ [.error .invalidArgument] }
      else match s.bindHandle p id key with
      | none => { s with log := s.log ++ [.error .invalidArgument] }
      | some bindings' =>
        let existing := s.holders.find? (fun h => h.canonicalUri p == key)
        let others := s.holders.filter (fun h => h.canonicalUri p != key)
        let clientId := existing.map Holder.client |>.getD id
        let last := existing.bind Holder.last
        let rows := { client := clientId, options := o, last, uri := some key } :: others
        let est? := s.established.orElse fun _ =>
          if s.remoteStatus == .active then some s.promised else none
        let confirmedGrant :=
          if s.debt then none
          else est?.filter fun est =>
            alive s.now est && rows.all (fun h => covers est h.options)
        let confirmed := confirmedGrant.isSome
        let joinable := !s.debt && s.calls.any fun c =>
          c.kind == .start && c.phase == .live &&
            s.now ≤ c.due && s.now ≤ s.attemptDeadline c && c.episode == s.episode &&
            rows.all (fun h => covers c.options h.options)
        let send := p.remote && (s.debt || (!confirmed && !joinable))
        let r := if !p.remote then Relation.active else if send then .pending
          else if confirmed then .active else .pending
        let base := persist p { s with handleBindings := bindings' } rows r
        let t0 := { base with episode := s.episode + (if s.holders.isEmpty then 1 else 0) }
        let t := match confirmedGrant with
          | some est =>
            if p.remote && !send then
              { t0 with
                remoteStatus := .active, promised := est, failed := false, remotePending := false }
            else t0
          | none => t0
        let u := if send then issue p t .start (aggregate p rows) else t
        { u with log := u.log ++ [.subscribed p.topic r] }
  else if !clientUri.all (·.valid) then
    { s with log := s.log ++ [.error .invalidArgument] }
  else
    let others := s.holders.filter (·.client != id)
    if !alive s.now o then
      let t := retire (persist p s others s.status)
      { t with log := t.log ++ [.subscribed p.topic .off] }
    else
      let existing := s.holders.find? (·.client == id)
      let last := existing.bind Holder.last
      let uri := (clientUri.map p.normalizeUri).orElse fun _ => existing.bind Holder.uri
      let rows := { client := id, options := o, last, uri } :: others
      let est? := s.established.orElse fun _ =>
        if s.remoteStatus == .active then some s.promised else none
      let confirmedGrant :=
        if s.debt then none
        else est?.filter fun est => alive s.now est && covers est o
      let confirmed := confirmedGrant.isSome
      let joinable := !s.debt && s.calls.any fun c =>
        c.kind == .start && c.phase == .live &&
          s.now ≤ c.due && s.now ≤ s.attemptDeadline c && c.episode == s.episode &&
          covers c.options o
      let send := needsStart p s || (p.remote && !confirmed && !joinable)
      let r := if !p.remote then Relation.active else if send then .pending
        else if confirmed then .active else .pending
      let base := persist p s rows r
      let t := { base with episode := s.episode + (if s.holders.isEmpty then 1 else 0) }
      let u := if send then issue p t .start (aggregate p rows) else t
      { u with log := u.log ++ [.subscribed p.topic r] }

/-- Accept one join or renewal, changing options only after validation.
Checks `s.now ≤ c.due` before joining a live attempt. -/
def join (p : Policy) (s : State) (id : Nat) (o : Options) : State :=
  joinWithUri p s id none o

/-- Membership is ALWAYS required for an Unsubscribe-triggered stop:
a nonmember never sends a stop or supersedes a pending start. A genuine pending v3 member still
sends one stop even with survivors; v4 requires the last member. -/
def stopDue (p : Policy) (r : Relation) (member last : Bool) : Bool :=
  p.remote && member && match r with
    | .active => last
    | .off => false
    | .pending => p.version == .v3 || last

/-- Idempotent empty response, including the no-record case. In v4, resolves numeric handle `id`
consistently to its canonical caller `UUri` key. -/
def leave (p : Policy) (s : State) (id : Nat) : State :=
  if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
  else if p.version == .v4 then
    let key := s.resolveHandleUri p id
    let member := s.holders.any (fun h => h.canonicalUri p == key)
    let rows := s.holders.filter (fun h => h.canonicalUri p != key)
    let due := stopDue p s.status member rows.isEmpty
    let t := retire (persist p s rows s.status true)
    let u := if due then issue p t .stop {} else t
    { u with log := u.log ++ [.ok] }
  else
    let rows := s.holders.filter (·.client != id)
    let due := stopDue p s.status (s.holders.any (·.client == id)) rows.isEmpty
    let t := retire (persist p s rows s.status true)
    let u := if due then issue p t .stop {} else t
    { u with log := u.log ++ [.ok] }

/-- Explicit `Unsubscribe` keyed by incoming caller `UUri` (normalized once to canonical key in
v4 under `req~usubscription-v4-unsubscribe~3`). -/
def leaveUri (p : Policy) (s : State) (uri : Uri) : State :=
  if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
  else if p.version == .v4 then
    match p.canonicalCallerUri uri with
    | none => { s with log := s.log ++ [.error .invalidArgument] }
    | some key =>
      let member := s.holders.any (fun h => h.canonicalUri p == key)
      let rows := s.holders.filter (fun h => h.canonicalUri p != key)
      let due := stopDue p s.status member rows.isEmpty
      let t := retire (persist p s rows s.status true)
      let u := if due then issue p t .stop {} else t
      { u with log := u.log ++ [.ok] }
  else if !uri.valid then { s with log := s.log ++ [.error .invalidArgument] }
  else
    let key := p.normalizeUri uri
    let member := s.holders.any (fun h => h.canonicalUri p == key)
    let rows := s.holders.filter (fun h => h.canonicalUri p != key)
    let due := stopDue p s.status member rows.isEmpty
    let t := retire (persist p s rows s.status true)
    let u := if due then issue p t .stop {} else t
    { u with log := u.log ++ [.ok] }

/-- Age all holders independently. In v4, when the last holder expires with residual active or
pending peer interest (including a confirmed grant or pending peer interest surviving a failed
replacement `Subscribe`) — unless finite upstream expiration already ended or a required stop is
already outstanding — issue ONE remote Unsubscribe
(`req~usubscription-v4-remote-last-expiry-release~1`). -/
def advance (p : Policy) (s : State) (now : Nat) : State :=
  let surviving := s.holders.filter (alive now ·.options)
  let lastExpired := !s.holders.isEmpty && surviving.isEmpty
  let establishedAlive := s.established.any (alive now)
  let pendingPeerAlive := s.pendingPeer.any (alive now)
  let activeAlive := s.remoteStatus == .active && alive now s.promised
  let attemptAlive :=
    s.calls.any (fun c => c.kind == .start && c.phase != .superseded && alive now c.options)
  let hasResidual := establishedAlive || pendingPeerAlive || activeAlive || attemptAlive
  let stopOutstanding := s.calls.any (fun c => c.kind == .stop && c.phase != .superseded)
  let sendV4Stop := p.version == .v4 && p.remote && lastExpired && hasResidual && !stopOutstanding
  let t := retire (persist p s surviving s.status)
  let ended := fun (c : Call) => c.phase == .superseded && now > c.due
  let u := { t with
    now
    unresolved := t.unresolved || t.calls.any ended
    calls := t.calls.filter (fun c => !ended c)
    established := t.established.filter (alive now)
    pendingPeer := t.pendingPeer.filter (alive now)
    remoteStatus :=
      if t.remoteStatus == .active && !alive now t.promised then .off else t.remoteStatus
    peer := t.peer.filter (alive now) }
  if sendV4Stop then issue p u .stop {} else u

/-- Peer application is independent of local RPC completion and can be reordered.
When `p.orderedPeer = true`, transport ordering (`peerSeq`) prevents obsolete commands (even
across resets) from overwriting newer state. When `p.orderedPeer = false`, packets
apply in arrival order and v4 unordered-peer repairs reconcile the peer. -/
def applyPeer (p : Policy) (s : State) (id : Nat) : State :=
  match s.transit.find? (·.id == id) with
  | none => s
  | some c =>
    let t := { s with transit := s.transit.filter (·.id != id) }
    if s.now > s.attemptDeadline c then t
    else if p.orderedPeer && s.peerSeq.any (c.seq ≤ ·) then t
    else if c.kind == .stop then
      { t with peer := none, peerSeq := if p.orderedPeer then some c.seq else s.peerSeq }
    else if alive s.now c.options then
      { t with peer := some c.options,
               peerSeq := if p.orderedPeer then some c.seq else s.peerSeq }
    else if p.version == .v4 then
      { t with rejected := id :: s.rejected, log := t.log ++ [.rejected id .invalidArgument] }
    else { t with peer := none }

/-- Result domain at the RPC boundary, including echoed topic validation. -/
inductive Reply where
  /-- Decodable status object or defaulted scalar, plus echoed response topic. -/
  | success (field : Option Nat) (echoedTopic : Option Uri := none)
  /-- Non-OK RPC. -/
  | failure
  /-- Missing body or unusable status object. -/
  | malformed
  /-- Successful stop. -/
  | confirmed
  deriving DecidableEq, Repr

/-- Convenience constructor for a well-formed Subscribe reply echoing `p.topic`. -/
def Reply.ok (p : Policy) (r : Relation) : Reply :=
  .success (some (tag p.version r)) (some p.topic)

/-- Apply an already correlated Subscribe reply for the CURRENT attempt, tracking confirmed
(`established`) and pending (`pendingPeer`) peer options separately. -/
def fanout (p : Policy) (s : State) (r : Relation) (opts : Options := s.promised) : State :=
  { persist p s s.holders r with
    remoteStatus := r, failed := false,
    established := match r with
      | .active => some opts
      | .off => none
      | .pending => s.established
    pendingPeer := match r with
      | .active => none
      | .off => none
      | .pending => some opts
    remotePending := r == .pending }

/-- Evaluate v4 unordered-peer repairs for an attributable non-current `.start` attempt within its
RPC deadline `D` inclusive. Repair 2 (`req~usubscription-v4-remote-stale-start-repair~3`) fires on
any attributable matching-topic `SUBSCRIBED` reply (including duplicates)
after positive confirmation
of the latest logical stop with no tracked clients; Repair 3
(`req~usubscription-v4-remote-stale-weaker-start-repair~2`) fires only on the first qualifying reply
(gated by `answeredSuperseded`). -/
def handleSupersededStart (p : Policy) (s : State) (c : Call) (result : Reply) : State :=
  if s.now > s.attemptDeadline c then s
  else if p.orderedPeer || p.version != .v4 || s.rejected.contains c.id then s
  else match result with
    | .success field echoed =>
      if echoed != some p.topic then s
      else match decode .v4 field with
        | some .active =>
          if s.holders.isEmpty && s.lastStopConfirmed then
            -- Repair 2 (`req~usubscription-v4-remote-stale-start-repair~3`)
            issue p s .stop {}
          else if !s.holders.isEmpty && !s.answeredSuperseded.contains c.id then
            let t := { s with answeredSuperseded := c.id :: s.answeredSuperseded }
            if !covers c.options (aggregate p s.holders) then
              -- Repair 3 (`req~usubscription-v4-remote-stale-weaker-start-repair~2`)
              issue p t .start (aggregate p s.holders)
            else t
          else s
        | some _ =>
          if !s.answeredSuperseded.contains c.id then
            { s with answeredSuperseded := c.id :: s.answeredSuperseded }
          else s
        | none => s
    | _ => s

/-- Process a reply matched to a retained `StopRecord` within its RPC deadline `D` inclusive
(`def~usubscription-v4-unsubscribe-positive-confirmation~3`,
`req~usubscription-v4-remote-stop-settled-once~1`,
`req~usubscription-v4-remote-unsubscribe-late-expired-no-settle~2`). -/
def settleStop (p : Policy) (s : State) (rec : StopRecord) (result : Reply) : State :=
  if s.now > rec.rpcDue || rec.terminal then s
  else
    let stopRecords' := s.stopRecords.map fun r =>
      if r.id == rec.id then { r with terminal := true } else r
    if result == .confirmed then
      if s.pendingStops.contains rec.cmdId then
        let sameCmdIds := (s.stopRecords.filter (·.cmdId == rec.cmdId)).map StopRecord.id
        let u := { s with
          calls := s.calls.filter fun a => !sameCmdIds.contains a.id
          stopRecords := stopRecords'
          pendingStops := s.pendingStops.filter (· != rec.cmdId)
          settledStops := rec.cmdId :: s.settledStops
          lastStopConfirmed := if s.latestStopCmd == some rec.cmdId && !rec.superseded then true
            else s.lastStopConfirmed }
        -- Repair 1 (`req~usubscription-v4-remote-stale-stop-repair~2`)
        if rec.superseded && !p.orderedPeer && p.version == .v4 && !u.holders.isEmpty then
          issue p u .start (aggregate p u.holders)
        else u
      else
        { s with calls := s.calls.filter (·.id != rec.id), stopRecords := stopRecords' }
    else
      { s with calls := s.calls.filter (·.id != rec.id), stopRecords := stopRecords' }

/-- Apply a reply to a live current call or a retained attribution record.
1. Only the current `.live` `.start` attempt within `due` and `D` can update holder status via
   `fanout`; echoed `topic` must match `p.topic`
   (`req~usubscription-v3-subscribe-remote-response~2`,
   `req~usubscription-v3-subscribe-remote-topic-mismatch-ignored~2`). In v3, a malformed current
   reply leaves the retry decision unchanged
   (`req~usubscription-v3-malformed-remote-reply-no-retry-change~1`).
2. Logical `.stop` commands settle at most once on the first eligible terminal `.confirmed` within
   `D` on any attempt (`settleStop`); duplicates trigger zero repairs
   (`req~usubscription-v4-remote-stale-stop-duplicate-no-repair-send~1`).
3. Non-current `.start` replies within `D` delegate to `handleSupersededStart`. -/
def reply (p : Policy) (s : State) (id : Nat) (result : Reply) : State :=
  match s.calls.find? (·.id == id) with
  | some c =>
    if c.kind == .start then
      if c.phase == .live && s.now ≤ c.due && s.now ≤ s.attemptDeadline c &&
          c.episode == s.episode && !s.holders.isEmpty then
        let t := { s with
          calls := s.calls.filter (·.id != id)
          supersededStarts := { c with phase := .superseded } :: s.supersededStarts
          answeredSuperseded := id :: s.answeredSuperseded }
        let bad := { (if p.version == .v3 then s else t) with
          failed := false, log := s.log ++ [.protocolError] }
        match (if s.rejected.contains id then Reply.failure else result) with
        | .success field echoed =>
          if echoed != some p.topic then bad
          else (decode p.version field).elim bad (fun r => fanout p t r c.options)
        | .failure => { t with failed := true }
        | _ => bad
      else
        handleSupersededStart p s c result
    else
      match s.stopRecords.find? (·.id == id) with
      | some rec => settleStop p s rec result
      | none =>
        if s.now > c.due || (c.phase != .live && c.phase != .superseded) then s
        else
          let t := { s with calls := s.calls.filter (·.id != id) }
          let u := { t with
            unresolved := s.unresolved || result != .confirmed
            lastStopConfirmed := if result == .confirmed && c.phase == .live then true
              else s.lastStopConfirmed }
          if c.phase == .superseded && result == .confirmed && !p.orderedPeer &&
              p.version == .v4 && !u.holders.isEmpty then
            issue p u .start (aggregate p u.holders)
          else u
  | none =>
    match s.stopRecords.find? (·.id == id) with
    | some rec => settleStop p s rec result
    | none =>
      match s.supersededStarts.find? (·.id == id) with
      | none => s
      | some c => handleSupersededStart p s c result

/-- A timeout only ends the wire attempt, with no synchronous resend. -/
def timeout (now id : Nat) (c : Call) : Call :=
  if c.id == id && c.phase == .live && now > c.due then { c with phase := .timedOut }
  else c

/-- Check current need at the actual retry point (superseded calls never retry).
An unconfirmed, unsuperseded `.stop` remains required even with a silent surviving holder in v3
(`req~usubscription-v3-pending-cancel-stop-required-with-survivor~1`,
`def~usubscription-v4-remote-command-required~3`). -/
def required (s : State) (c : Call) : Bool :=
  if c.kind == .start then c.phase != .superseded && c.episode == s.episode && !s.holders.isEmpty
  else c.phase != .superseded

/-- A retry replaces just this expired current attempt, preserving logical stop command identity
across retries and retaining superseded `.start` attribution through `D`. -/
def retry (p : Policy) (s : State) (id : Nat) : State :=
  match s.calls.find? (·.id == id) with
  | none => s
  | some c =>
    if c.phase == .queued && required s c then
      let o := if c.kind == .start then aggregate p s.holders else c.options
      let s' := { s with
        calls := s.calls.filter (·.id != id)
        supersededStarts := if c.kind == .start then
            { c with phase := .superseded } :: s.supersededStarts
          else s.supersededStarts
        retryCmd := if c.kind == .stop then s.stopCmdOf id else none }
      issue p s' c.kind o
    else s

/-- Dynamic consumer sampling using `Policy.remoteForwarding`.
An omitted period allows every arrival; cross-transport shared-instance forwarding honors
the requested sampling period without sending a self-RPC. -/
def sample (p : Policy) (s : State) : State :=
  let due := fun (h : Holder) =>
    !p.remoteForwarding || p.version == .v3 ||
      h.last.all fun t => t + (h.options.period.getD 0).toNat ≤ s.now
  if s.status != .active then s else
    { s with
      log := s.log ++ (s.holders.filter due).map (fun h => .sampled h.client),
      holders := s.holders.map (fun h => if due h then { h with last := some s.now } else h) }

/-- v3 rejected wildcard URI predicate (`def~usubscription-v3-wildcard-uri-predicate~1`):
wildcard authority (`"*"`), wildcard uEntity ID (`service = 0xFFFF` or `instanceId = 0xFFFF`),
or wildcard resource (`resource = 0xFFFF`). -/
def v3HasWildcard (u : Uri) : Bool :=
  u.host == "*" || u.service == 65535 || u.instanceId == 65535 || u.resource == 65535

/-- Valid v3 `SubscriberInfo.uri` (`dsn~usubscription-v3-fetch-subscriptions-invalid-subscriber~1`,
`dsn~usubscription-v3-fetch-subscriptions-invalid-subscriber-wildcard~1`). -/
def validV3SubscriberUri (u : Uri) : Bool :=
  u.valid && !v3HasWildcard u

/-- V3 FetchSubscriptions selector: a oneof of an exact topic, a subscriber (numeric shorthand or
full `SubscriberInfo.uri`), or unset
(`dsn~usubscription-v3-fetch-subscriptions-unset-request~1`). -/
inductive V3Selector where
  /-- Exact, wildcard-free topic. -/
  | topic (u : Uri)
  /-- Exact authenticated subscriber identity (numeric shorthand for `Policy.subscriberUri`). -/
  | subscriber (client : Nat)
  /-- Full `SubscriberInfo.uri` validated under `validV3SubscriberUri`. -/
  | subscriberUri (u : Uri)
  /-- Unset `oneof` selector (always rejected with `InvalidArgument`). -/
  | unset
  deriving DecidableEq, Repr

/-- V4 FetchSubscriptions filter: independent optional topic pattern and subscriber filter. -/
structure V4Filter where
  /-- Optional topic pattern, admitted directionally (pattern accepts the tracked topic). -/
  topic : Option Uri := none
  /-- Optional exact authenticated subscriber identity (numeric shorthand). -/
  subscriber : Option Nat := none
  /-- Optional `subscriberFilter` UUri pattern, normalized via `Policy.normalizeUri` and matched
  directionally via `Uri.accepts`
  (`req~usubscription-v4-fetch-subscriptions-subscriber-filter~2`). -/
  subscriberUri : Option Uri := none
  deriving DecidableEq, Repr

/-- A query is tagged with the API version that defines its shape. -/
inductive Query where
  /-- V3 oneof selector. -/
  | v3 (selector : V3Selector)
  /-- V4 independent filters. -/
  | v4 (filter : V4Filter)
  deriving DecidableEq, Repr

/-- Validate a query against the service version. None means InvalidArgument. -/
def Query.select (p : Policy) (q : Query) (h : Holder) : Option Bool :=
  match q, p.version with
  | .v3 (.topic u), .v3 => if validTopic .v3 u then some (u == p.topic) else none
  | .v3 (.subscriber n), .v3 => some (n == h.client)
  | .v3 (.subscriberUri u), .v3 =>
    if validV3SubscriberUri u then some (u == h.canonicalUri p) else none
  | .v3 .unset, .v3 => none
  | .v4 f, .v4 =>
    if f.topic.all (·.valid) && f.subscriberUri.all (·.valid) then
      some (f.topic.all (·.accepts p.topic) &&
        f.subscriber.all (· == h.client) &&
        f.subscriberUri.all (fun u => (p.normalizeUri u).accepts (h.canonicalUri p)))
    else none
  | _, _ => none

/-- Validate a query against the service version in state `s`, resolving v4 numeric handles
consistently against `s.handleBindings`. None means InvalidArgument. -/
def Query.selectIn (p : Policy) (s : State) (q : Query) (h : Holder) : Option Bool :=
  match q, p.version with
  | .v4 f, .v4 =>
    if f.topic.all (·.valid) && f.subscriberUri.all (·.valid) then
      some (f.topic.all (·.accepts p.topic) &&
        f.subscriber.all (fun n => h.canonicalUri p == s.resolveHandleUri p n) &&
        f.subscriberUri.all (fun u => (p.normalizeUri u).accepts (h.canonicalUri p)))
    else none
  | _, _ => q.select p h

/-- Local and remote input alphabet. Clock advances are explicit. -/
inductive Event where
  /-- Add or update. -/
  | join (id : Nat) (o : Options)
  /-- Add or update with an explicit caller `UUri` (normalized at admission). -/
  | joinUri (id : Nat) (uri : Uri) (o : Options)
  /-- Explicit cancellation (numeric compatibility handle). -/
  | leave (id : Nat)
  /-- Explicit cancellation keyed by caller `UUri`. -/
  | leaveUri (uri : Uri)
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
  /-- Register an observer (numeric compatibility handle). -/
  | watch (id : Nat)
  /-- End the observer role without affecting holder rights (numeric handle). -/
  | unwatch (id : Nat)
  /-- Register an observer keyed by canonical caller `UUri`. -/
  | watchUri (uri : Uri)
  /-- End the observer role keyed by canonical caller `UUri`. -/
  | unwatchUri (uri : Uri)
  /-- Versioned FetchSubscriptions request. -/
  | query (q : Query)
  /-- V3 FetchSubscribers request for a topic UURI (`req~usubscription-v3-fetch-subscribers~2`). -/
  | fetchSubscribers (topic : Uri)
  /-- Fetch this topic. -/
  | fetch
  /-- Publication arrival. -/
  | sample
  /-- Reload durable directory and command journal. -/
  | restart
  /-- Reset from an authenticated service source. -/
  | reset (callerType : UInt16)

/-- Clear all local/remote subscription storage before emitting reset notifications from a
retained snapshot, while preserving external transport/peer state (`peer`, `transit`, `seq`,
`peerSeq`) and monotonic logical command allocator `nextCmd`. -/
def reset (p : Policy) (s : State) : State :=
  let events := s.holders.flatMap fun h => notices p s ⟨p.topic, h.visible, .off⟩ false true
  { next := s.next, now := s.now, episode := s.episode + 1, peer := s.peer,
    transit := s.transit, seq := s.seq, peerSeq := s.peerSeq, nextCmd := s.nextCmd,
    log := s.log ++ [.cleared] ++ events ++ [.ok] }

/-- Serialized processing. Restart only resets volatile sampling history. -/
def step (p : Policy) (s : State) : Event → State
  | .join id o => join p s id o
  | .joinUri id uri o => joinWithUri p s id (some uri) o
  | .leave id => leave p s id
  | .leaveUri uri => leaveUri p s uri
  | .tick n => advance p s (max n s.now)
  | .peer id => applyPeer p s id
  | .reply id r => reply p s id r
  | .timer id => { s with calls := s.calls.map (timeout s.now id) }
  | .queue id => { s with calls := s.calls.map fun c =>
      if c.id == id && c.phase == .timedOut then { c with phase := .queued } else c }
  | .retry id => retry p s id
  | .recover =>
    if p.version == .v4 && s.failed && !s.holders.isEmpty then
      issue p s .start (aggregate p s.holders) else s
  | .watch id =>
    if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
    else if p.version == .v4 then
      let key := s.resolveHandleUri p id
      match s.bindHandle p id key with
      | none => { s with log := s.log ++ [.error .invalidArgument] }
      | some bindings' =>
        if s.observerUris.contains key ||
            s.observers.any (fun n => s.resolveHandleUri p n == key) then
          { s with handleBindings := bindings' }
        else { s with observers := s.observers.insert id, handleBindings := bindings' }
    else { s with observers := s.observers.insert id }
  | .unwatch id =>
    if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
    else if p.version == .v4 then
      let key := s.resolveHandleUri p id
      { s with
        observers := s.observers.filter (fun n => s.resolveHandleUri p n != key)
        observerUris := s.observerUris.erase key }
    else { s with observers := s.observers.erase id }
  | .watchUri uri =>
    if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
    else if p.version == .v4 then
      match p.canonicalCallerUri uri with
      | none => { s with log := s.log ++ [.error .invalidArgument] }
      | some key =>
        if s.observerUris.contains key ||
            s.observers.any (fun n => s.resolveHandleUri p n == key) then s
        else { s with observerUris := s.observerUris.insert key }
    else if !uri.valid then { s with log := s.log ++ [.error .invalidArgument] }
    else { s with observerUris := s.observerUris.insert (p.normalizeUri uri) }
  | .unwatchUri uri =>
    if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
    else if p.version == .v4 then
      match p.canonicalCallerUri uri with
      | none => { s with log := s.log ++ [.error .invalidArgument] }
      | some key =>
        { s with
          observerUris := s.observerUris.erase key
          observers := s.observers.filter (fun n => s.resolveHandleUri p n != key) }
    else if !uri.valid then { s with log := s.log ++ [.error .invalidArgument] }
    else { s with observerUris := s.observerUris.erase (p.normalizeUri uri) }
  | .query q =>
    let valid := (q.selectIn p s { client := 0 }).isSome
    let rows := s.holders.filter fun h => (q.selectIn p s h).getD false
    let xs := rows.map fun h => Change.mk p.topic h.visible s.status
    { s with log := s.log ++ [if valid then .fetched xs else .error .invalidArgument] }
  | .fetchSubscribers u =>
    if p.version != .v3 || !validTopic .v3 u then
      { s with log := s.log ++ [.error .invalidArgument] }
    else
      let subs :=
        if u == p.topic && s.status == .active then s.holders.map (·.canonicalUri p) else []
      { s with log := s.log ++ [.fetchedSubscribers subs] }
  | .fetch =>
    let rows := s.holders.map fun h => Change.mk p.topic h.visible s.status
    { s with log := s.log ++ [.fetched rows] }
  | .sample => sample p s
  | .restart => { s with holders := s.holders.map fun h => { h with last := none } }
  | .reset caller =>
    if caller == 0 then reset p s else { s with log := s.log ++ [.error .permissionDenied] }

/-- Run from empty, with durable and transient output evidence. -/
def run (p : Policy) (events : List Event) : State := events.foldl (step p) {}

/-- Checked entry point enforcing `Policy.activate` before executing a trace. -/
def runChecked (p : Policy) (events : List Event) : Except UCode State :=
  p.activate.map fun ap => run ap events

/-- Wire transmissions in emission order, distinct from logical attempts (`sends`). -/
def wireSends (s : State) : List Nat :=
  s.log.filterMap fun e => match e with
    | .transmitted id _ => some id
    | _ => none

/-- The log without wire transmission records. -/
def logical (s : State) : List Output :=
  s.log.filter fun e => match e with
    | .transmitted .. => false
    | _ => true

/-- Project logical command kinds and attempt numbers in emission order. -/
def sends (s : State) : List (Kind × Nat) :=
  s.log.filterMap fun e => match e with
    | .sent c => some (c.kind, c.id)
    | _ => none

end UPProtocol.Execution.Subscription
