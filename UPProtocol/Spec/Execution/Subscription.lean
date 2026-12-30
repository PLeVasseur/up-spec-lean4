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
combined with `Policy.remote` to determine which callers need peer commands.

## up-spec References
* dsn~up-attributes-ttl-timeout~3
* req~usubscription-v3-remote-coverage-extend~2
* req~usubscription-v3-subscribe-multiple-status~1
* req~usubscription-v3-subscribe-expiration-extension~1
* req~usubscription-v3-fetch-subscriptions-by-subscriber~2
* req~usubscription-v3-fetch-subscriptions-by-topic~2
* def~usubscription-v4-subscribe-accepted~1
* req~usubscription-v4-subscribe-rejected-no-local-mutation~1
* req~usubscription-v4-subscribe-rejected-no-remote-request~1
* dsn~usubscription-v4-state-remote-subscribe-reuse~2
* def~usubscription-v4-current-attempt~3
* req~usubscription-v4-subscribe-remote-pending~2
* req~usubscription-v4-subscribe-remote-malformed-ignored~2
* req~usubscription-v4-subscribe-remote-response~3
* req~usubscription-v4-subscription-object~1
* req~usubscription-v4-notification-sink-key~1
* req~usubscription-v4-reset-notify-unsubscribed~1
* req~usubscription-v4-register-observer-key~1
* req~usubscription-v4-unregister-observer-key~1
* def~usubscription-v4-local-and-remote~3
* dsn~usubscription-v4-no-peer-no-relay~1
* req~usubscription-v4-sample-period-remote-downsampling~2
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
* up-l3/usubscription/v4/overview-and-subscriber.adoc:119-132,376-420,551-998,1344-1466
* req~usubscription-v4-fetch-subscriptions~3
* def~usubscription-v4-caller-identity~2
* req~usubscription-v4-caller-identity-source~2
* req~usubscription-v4-subscribe~3
* req~usubscription-v4-unsubscribe~3
* req~usubscription-v4-unsubscribe-subscribe-pending~2
* req~usubscription-v4-unsubscribe-no-remote-while-tracked~1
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

/-- Classify forwarding for this canonical caller, including an incoming peer on the
publisher's own host. Transport and implementation describe the deployment domains. -/
def Policy.remoteForwarding (p : Policy) (caller : Uri) : Bool :=
  (if p.topic.host == "" then p.host else p.topic.host) != caller.host ||
    (p.version == .v4 && !(p.sameNetwork && p.sameImplementation))

/-- Distinct peer service requiring remote Subscribe/Unsubscribe RPCs. -/
def Policy.remote (p : Policy) : Bool :=
  (p.topic.host != "" && p.topic.host != p.host) ||
    (p.version == .v4 && p.localInstance != p.peerInstance &&
      !(p.sameNetwork && p.sameImplementation))

/-- V4 first classifies the canonical caller, then asks if a distinct peer serves it.
V3 retains its topic-wide decision. -/
def Policy.usesPeer (p : Policy) (key : Uri) : Bool :=
  (p.version == .v3 || p.remoteForwarding key) && p.remote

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

/-- Validate the effective RPC source, including the substituted local authority. -/
def Policy.canonicalCallerUri (p : Policy) (u : Uri) : Option Uri :=
  let key := p.normalizeUri u
  if key.reply && key.host != "" then some key else none

/-- Reject out-of-range and wildcard shorthand before narrowing to the service field. -/
def Policy.subscriberUri (p : Policy) (client : Nat) : Option Uri :=
  if client < 65535 then p.canonicalCallerUri ⟨p.host, client.toUInt16, 1, 1, 0⟩
  else none

/-- Persistent row indexed by the canonical subscriber key, in both versions. -/
structure Holder where
  /-- Stable first handle for sampling and display. -/
  client : Nat
  /-- Authority-qualified caller key. -/
  uri : Uri
  /-- Individual relationship state. -/
  status : Relation := .off
  /-- Independent lifetime and rate. -/
  options : Options := {}
  /-- Last sampled publication. -/
  last : Option Nat := none
  deriving DecidableEq, Repr

/-- Retry lifecycle, with a cancellation window between timeout and dispatch. -/
inductive Phase where
  /-- RPC can still accept a response. -/
  | live
  /-- Service timer fired. The independent RPC may still settle. -/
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
  /-- Last empty-to-nonempty peer demand boundary. -/
  episode : Nat
  /-- Start or stop. -/
  kind : Kind
  /-- Service decision time. At equality serialized order matters. -/
  due : Nat
  /-- Options sent on this command. -/
  options : Options
  /-- Current wait state. -/
  phase : Phase := .live
  /-- Transport-level causal sequence number spanning resets. -/
  seq : Nat := 0
  /-- Immutable inclusive transport deadline, also on packets surviving Reset. -/
  rpcDue : Nat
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
  relay p.version p.host p.localInstance p.peerInstance p.topic c.kind c.options p.rpcDeadline

/-- Endpoint policy checked at activation: both directory commands for this topic
can be materialized as wire relays, so no recorded remote attempt lacks a relay. -/
def Policy.endpointsValid (p : Policy) : Bool :=
  (relay p.version p.host p.localInstance p.peerInstance p.topic .start {} p.rpcDeadline).isSome &&
    (relay p.version p.host p.localInstance p.peerInstance p.topic .stop {} p.rpcDeadline).isSome

/-- Activate a policy only with valid endpoints when the topic is remote. -/
def Policy.activate (p : Policy) : Except UCode Policy :=
  if !validTTL p.rpcDeadline || (p.remote && !p.endpointsValid) then .error .invalidArgument
  else .ok p

/-- Visible holder fields exclude the sampling cursor. -/
structure Subscriber where
  /-- Caller identity. -/
  client : Nat
  /-- Mandatory subscriber and destination of a holder notification. -/
  uri : Uri
  /-- Public lease and period. -/
  options : Options := {}
  deriving DecidableEq, Repr

/-- Projection used for notification equality and fetching. -/
def Holder.visible (h : Holder) : Subscriber := ⟨h.client, h.uri, h.options⟩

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
  /-- Notification to `c.holder.uri`, even after erasure. -/
  | notify (c : Change)
  /-- V3 topic-specific numeric observer. -/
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

/-- Resolve the v4 directed sink from the immutable output alone. -/
def Output.sink? : Output → Option Uri
  | .notify c => some c.holder.uri
  | .observeUri u _ => some u
  | _ => none

/-- An upstream request which may still have an effect, independently of reuse. -/
structure Lease where
  /-- Sending attempt, even when several attempts have identical options. -/
  id : Nat
  /-- Bounds actually requested. -/
  options : Options
  /-- First wire number not yet issued when a response was observed. -/
  before : Option Nat := none
  deriving DecidableEq, Repr

/-- Durable rows, remote episode state, unordered-peer repair history, and transport state. -/
structure State where
  /-- Shared test clock in ms. -/
  now : Nat := 0
  /-- Durable per-client options. -/
  holders : List Holder := []
  /-- Local belief about the remote topic. -/
  remoteStatus : Relation := .off
  /-- Last positively confirmed upstream grant not yet cleared by a stop or refusal;
  prevents a failed replacement `Subscribe` from leaking residual peer interest or forcing
  an unnecessary resend when returning to covered demand. -/
  established : Option Options := none
  /-- Possible leases, never evidence for reuse. -/
  leases : List Lease := []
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

/-- Possible coverage includes unanswered and malformed attempts. -/
def State.residual (s : State) : List Options := s.leases.map Lease.options

/-- Look up the canonical `UUri` bound to numeric handle `id`, if recorded. -/
def State.boundUri (s : State) (id : Nat) : Option Uri :=
  (s.handleBindings.find? (·.1 == id)).map Prod.snd

/-- Numeric compatibility handles refer to a checked binding or a checked shorthand. -/
def State.resolveHandleUri (p : Policy) (s : State) (id : Nat) : Option Uri :=
  if id ≥ 65535 then none else
    match s.boundUri id with
    | some key => p.canonicalCallerUri key
    | none => p.subscriberUri id

/-- Reject rebinding a handle to another subscriber. A subscriber may have aliases. -/
def State.bindHandle (s : State) (id : Nat) (key : Uri) : Option (List (Nat × Uri)) :=
  if id ≥ 65535 || s.holders.any (fun h => h.client == id && h.uri != key) then none
  else match s.boundUri id with
    | some old => if old == key then some s.handleBindings else none
    | none => some ((id, key) :: s.handleBindings)

/-- Diagnostic head projection. Only individual rows decide client behavior. -/
def State.status (s : State) : Relation := (s.holders.head?.map Holder.status).getD .off

/-- Resolve aliases via their persisted key. No record always reads unsubscribed. -/
def State.read (s : State) (id : Nat) : Relation :=
  let h := s.holders.find? fun h => h.client == id || s.boundUri id == some h.uri
  (h.map Holder.status).getD .off

/-- Read a caller's subscription status by canonical key. -/
def State.readUri (p : Policy) (s : State) (u : Uri) : Relation :=
  ((s.holders.find? (·.uri == p.normalizeUri u)).map Holder.status).getD .off

/-- Confirmation belongs to a logical stop, independently of subsequent starts. -/
def State.lastStopConfirmed (s : State) : Bool :=
  s.latestStopCmd.any s.settledStops.contains

/-- Confirmation debt: true while any logical stop in the current generation awaits positive
confirmation (`req~usubscription-v4-remote-stop-pending-marker~1`). -/
def State.debt (s : State) : Bool :=
  s.unresolved || !s.pendingStops.isEmpty || s.calls.any (·.kind == .stop)

/-- Lookup the logical stop command identity for wire attempt `id`. -/
def State.stopCmdOf (s : State) (id : Nat) : Option Nat :=
  (s.stopRecords.find? (·.id == id)).map StopRecord.cmdId

/-- The actual upstream contract can expire while a longer-lived local holder remains. -/
def alive (now : Nat) (o : Options) : Bool := o.expiry.all (now ≤ ·)

/-- A shared contract covers a holder's lifetime and maximum tolerated interval. -/
def covers (shared localOpts : Options) : Bool :=
  shared.expiry.all (fun t => localOpts.expiry.any (· ≤ t)) &&
    shared.period.all (fun n => localOpts.period.any (n ≤ ·))

/-- Snapshot fanout uses pre-removal roles. Reset also notifies former holders. -/
def notices (p : Policy) (s : State) (c : Change) (leaving reset : Bool) : List Output :=
  let audience := s.observerUris.map (Output.observeUri · c)
  if p.version == .v3 then [.update c] ++ s.observers.map (Output.observe · c) ++ audience
  else (if reset then [] else [.publish c]) ++
    (if leaving && !reset then [] else [.notify c]) ++ audience

/-- Diff canonical rows using their own status and public options. Capture destinations
from the old snapshot on removal and ignore cursor-only updates. -/
def persist (p : Policy) (s : State) (rows : List Holder) (leaving := false) : State :=
  let before := s.holders.flatMap fun h =>
    if rows.any (·.uri == h.uri) || h.status == .off then []
    else notices p s ⟨p.topic, h.visible, .off⟩ leaving false
  let after := rows.flatMap fun h =>
    if s.holders.any (fun old => old.visible == h.visible && old.status == h.status) then []
    else notices p s ⟨p.topic, h.visible, h.status⟩ false false
  { s with holders := rows, log := s.log ++ before ++ after }

/-- Exactly the rows served by an onward peer, independent of local membership. -/
def State.demand (s : State) (p : Policy) : List Holder :=
  s.holders.filter fun h => p.usesPeer h.uri

/-- Sends and applicable replies affect only peer-dependent relationships. -/
def setAll (p : Policy) (s : State) (r : Relation) : State :=
  persist p s (s.holders.map fun h =>
    { h with status := if p.usesPeer h.uri then r else h.status })

/-- End retry eligibility on a prior stop without fabricating a successful confirmation. -/
def supersede (c : Call) : Call :=
  if c.kind == .stop && c.phase == .live then { c with phase := .superseded } else c

/-- Allocate both deadlines from the issue instant. -/
def newCall (p : Policy) (s : State) (k : Kind) (o : Options) : Call :=
  ⟨s.next, s.episode, k, s.now + p.timeout, o, .live, s.seq, s.now + p.rpcDeadline⟩

/-- Issue a new remote command ONLY if wire relay encoding succeeds.
Enforces a single current `.start` attempt per topic, preserves prior confirmed peer coverage
across replacement `.start` attempts, and preserves logical stop command identity across retries. -/
def issue (p : Policy) (s : State) (k : Kind) (o : Options) : State :=
  let c := newCall p s k o
  match encodeCall p c with
  | none => { s with log := s.log ++ [.error .invalidArgument] }
  | some r =>
    let rpcDue := c.rpcDue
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
    let t := if k == .start then setAll p s .pending else s
    { t with
      promised := if k == .start then o else t.promised
      established := if k == .stop then none else s.established
      leases := if k == .start then ⟨c.id, o, none⟩ :: s.leases else s.leases
      calls := c :: keep
      supersededStarts := oldStarts ++ s.supersededStarts
      stopRecords := stopRecords'
      pendingStops := pendingStops'
      latestStopCmd := if k == .stop && !isStopRetry then some stopCmd else s.latestStopCmd
      nextCmd := if k == .stop && !isStopRetry then s.nextCmd + 1 else s.nextCmd
      retryCmd := none
      unresolved := s.unresolved || unrecorded
      next := s.next + 1
      seq := s.seq + 1
      transit := c :: s.transit
      log := t.log ++ [.sent c, .transmitted c.id r]
      failed := false
      remotePending := false
      remoteStatus := if k == .start then .pending else .off }

/-- An outstanding replacement has priority over an older confirmed grant. -/
def currentStart (s : State) : Option Call :=
  s.calls.find? fun c => c.kind == .start && c.phase == .live &&
    s.now ≤ c.due && s.now ≤ c.rpcDue && c.episode == s.episode

/-- Test coverage of the peer-dependent rows supplied by the admission decision. -/
def needsStart (p : Policy) (s : State) (rows : List Holder := s.demand p) : Bool :=
  let enough := fun o => alive s.now o && rows.all (fun h => covers o h.options)
  p.remote && !rows.isEmpty && (s.debt || !(match currentStart s with
    | some c => enough c.options
    | none => s.established.any enough))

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
def retire (p : Policy) (s : State) : State :=
  if (s.demand p).isEmpty then
    let oldStarts := (s.calls.filter (·.kind == .start)).map
      fun a => { a with phase := .superseded }
    { s with
      calls := s.calls.filter (·.kind == .stop)
      supersededStarts := oldStarts ++ s.supersededStarts }
  else s

/-- Replace just the keyed row. Retain its display handle and sampling cursor. -/
def renewal (s : State) (id : Nat) (key : Uri) (o : Options) : Holder :=
  let old := s.holders.find? (·.uri == key)
  { client := (old.map Holder.client).getD id, uri := key, options := o,
    last := old.bind Holder.last }

/-- Compute the decision before applying any row changes. On reuse or joining an attempt
only the caller changes. A send sets every peer-dependent row pending through `issue`. -/
def acceptJoin (p : Policy) (s : State) (h : Holder) (others : List Holder) : State :=
  let peer := p.usesPeer h.uri
  let rows := h :: others.filter (fun a => p.usesPeer a.uri)
  let send := peer && needsStart p s rows
  let r := if send || (peer && (currentStart s).isSome) then
      Relation.pending else .active
  let base := persist p s ({ h with status := r } :: others)
  let t := { base with episode := s.episode + (if peer && (s.demand p).isEmpty then 1 else 0) }
  let u := if send then issue p t .start (aggregate p rows)
    else if peer && r == .active then
      { t with
        remoteStatus := .active, promised := s.established.getD s.promised
        failed := false, remotePending := false }
    else t
  { u with log := u.log ++ [.subscribed p.topic r] }

/-- Rejection preserves the full pre-event state except for the reported failure. -/
def invalid (s : State) : State := { s with log := s.log ++ [.error .invalidArgument] }

/-- Resolve exactly one source. An invalid explicit source never falls back to shorthand. -/
def State.caller (p : Policy) (s : State) (id : Nat) : Option Uri → Option Uri
  | some u => p.canonicalCallerUri u
  | none => s.resolveHandleUri p id

/-- Join by normalized source or checked numeric alias in either generation. -/
def joinWithUri (p : Policy) (s : State) (id : Nat) (clientUri : Option Uri)
    (o : Options) : State :=
  if !validTopic p.version p.topic || !o.validFor .start || !validTTL p.rpcDeadline ||
      (p.remote && !p.endpointsValid) then invalid s
  else
    match s.caller p id clientUri with
    | none => invalid s
    | some key =>
      match s.bindHandle id key with
      | none => invalid s
      | some bindings =>
        let others := s.holders.filter (·.uri != key)
        if alive s.now o then
          acceptJoin p { s with handleBindings := bindings } (renewal s id key o) others
        else if p.version == .v3 then
          let t := retire p (persist p s others)
          { t with log := t.log ++ [.subscribed p.topic .off] }
        else invalid s

/-- Accept one join or renewal, changing options only after validation.
Checks `s.now ≤ c.due` before joining a live attempt. -/
def join (p : Policy) (s : State) (id : Nat) (o : Options) : State :=
  joinWithUri p s id none o

/-- Decide an Unsubscribe-triggered stop from the departing member's own relation `r`.
`last` holds when no other client remains tracked for the topic, whether that client uses
the peer or is served directly (`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`).
A nonmember never sends a stop or supersedes a pending start. A genuine pending v3 member still
sends one stop even with survivors; v4 requires the last member. -/
def stopDue (p : Policy) (r : Relation) (member last : Bool) : Bool :=
  p.remote && member && match r with
    | .active => last
    | .off => false
    | .pending => p.version == .v3 || last

/-- Cancellation uses the departing holder's own status and a canonical membership test.
`last` is emptiness of every remaining tracked row, so a surviving direct client blocks the v4
stop exactly as a surviving peer client does (`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`,
`req~usubscription-v4-unsubscribe-subscribe-pending~2`). When the last tracked holder departs in v4
(even if that last survivor was served directly), any live residual peer lease without an
outstanding required stop is released, matching `expiryStopDue` and `Causal.residualRelease`. -/
def leaveKey (p : Policy) (s : State) (key : Option Uri) : State :=
  if !validTopic p.version p.topic || (p.remote && !p.endpointsValid) then invalid s
  else match key with
  | none => invalid s
  | some k =>
    let member := s.holders.find? (·.uri == k)
    let rows := s.holders.filter (·.uri != k)
    let last := rows.isEmpty
    let due :=
      if p.usesPeer k then
        stopDue p ((member.map Holder.status).getD .off) member.isSome last
      else
        p.version == .v4 && p.remote && member.isSome && last &&
          s.leases.any (alive s.now ·.options) &&
          !s.calls.any (fun c => c.kind == .stop && c.phase != .superseded)
    let t := retire p (persist p s rows true)
    let u := if due then issue p t .stop {} else t
    { u with log := u.log ++ [.ok] }

/-- Cancel via a numeric alias. -/
def leave (p : Policy) (s : State) (id : Nat) : State :=
  leaveKey p s (s.resolveHandleUri p id)

/-- Cancel via the original caller or another spelling of that caller. -/
def leaveUri (p : Policy) (s : State) (uri : Uri) : State :=
  leaveKey p s (p.canonicalCallerUri uri)

/-- The v4 last-expiry release decision at `now`
(`req~usubscription-v4-remote-last-expiry-release~1`). "Last" is emptiness of every surviving
tracked row, exactly as in `leaveKey`: a surviving direct client blocks the stop just as a
surviving peer client does (`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`). Once
the last tracked client of either kind has expired, residual peer interest is released whichever
kind of client went last, so a peer client that expired earlier cannot orphan the upstream
lease. A finite upstream expiration that already ended the interest, or an outstanding required
stop, owes nothing. -/
def expiryStopDue (p : Policy) (s : State) (now : Nat) : Bool :=
  p.version == .v4 && p.remote && !s.holders.isEmpty &&
    (s.holders.filter (alive now ·.options)).isEmpty &&
    s.leases.any (alive now ·.options) &&
    !s.calls.any (fun c => c.kind == .stop && c.phase != .superseded)

/-- Age every holder, call, lease, grant and peer record to `now` without any stop. -/
def ageAll (p : Policy) (s : State) (now : Nat) : State :=
  let surviving := s.holders.filter (alive now ·.options)
  let t := retire p (persist p s surviving)
  let ended := fun (c : Call) => c.phase == .superseded && now > c.due
  { t with
    now
    unresolved := t.unresolved || t.calls.any ended
    calls := t.calls.filter (fun c => !ended c)
    established := t.established.filter (alive now)
    leases := t.leases.filter (alive now ·.options)
    remoteStatus :=
      if t.remoteStatus == .active && !alive now t.promised then .off else t.remoteStatus
    peer := t.peer.filter (alive now) }

/-- Age all holders independently. In v4, when the last tracked holder expires with residual
active or pending peer interest (including a confirmed grant or pending peer interest surviving a
failed replacement `Subscribe`) — unless finite upstream expiration already ended or a required
stop is already outstanding — issue ONE remote Unsubscribe (`expiryStopDue`). -/
def advance (p : Policy) (s : State) (now : Nat) : State :=
  if expiryStopDue p s now then issue p (ageAll p s now) .stop {} else ageAll p s now

/-- Peer application is independent of local RPC completion and can be reordered.
When `p.orderedPeer = true`, transport ordering (`peerSeq`) prevents obsolete commands (even
across resets) from overwriting newer state. When `p.orderedPeer = false`, packets
apply in arrival order and v4 unordered-peer repairs reconcile the peer. -/
def applyPeer (p : Policy) (s : State) (id : Nat) : State :=
  match s.transit.find? (·.id == id) with
  | none => s
  | some c =>
    let t := { s with transit := s.transit.filter (·.id != id) }
    if s.now > c.rpcDue then t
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

/-- A replacement or withdrawal rules out earlier effects only if ordered, or if
their answers were observed before this command was sent. Never consult peer state. -/
def State.afterCommand (s : State) (p : Policy) (id : Nat) : List Lease :=
  s.leases.filter fun l => id ≤ l.id ||
    (p.version == .v4 && !p.orderedPeer && !l.before.any (· ≤ id))

/-- A correlated answer bounds execution order, even when its payload is unusable.
Only a refusal rules out that attempt's own interest. -/
def State.noteAnswer (s : State) (p : Policy) (id : Nat) (r : Option Relation) : List Lease :=
  let remaining := if r == some .active || r == some .off then s.afterCommand p id else s.leases
  remaining.filterMap fun l =>
    if l.id != id || l.before.isSome then some l
    else if r == some .off then none else some { l with before := some s.next }

/-- The current grant alone determines reuse. Residual coverage can be longer. -/
def fanout (p : Policy) (s : State) (r : Relation) (opts : Options := s.promised)
    (id : Nat := s.next - 1) : State :=
  { setAll p s r with
    remoteStatus := r, failed := false,
    established := if r == .active then some opts else none
    leases := s.noteAnswer p id (some r)
    remotePending := r == .pending }

/-- Evaluate v4 unordered-peer repairs for an attributable non-current `.start` attempt within its
RPC deadline `D` inclusive. Repair 2 (`req~usubscription-v4-remote-stale-start-repair~3`) fires on
any attributable matching-topic `SUBSCRIBED` reply (including duplicates)
after positive confirmation
of the latest logical stop only when no tracked client (peer or direct) remains
(`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`); Repair 3
(`req~usubscription-v4-remote-stale-weaker-start-repair~2`) fires only on the first qualifying reply
(gated by `answeredSuperseded`). -/
def handleSupersededStart (p : Policy) (s : State) (c : Call) (result : Reply) : State :=
  if s.now > c.rpcDue then s
  else if p.orderedPeer || p.version != .v4 || s.rejected.contains c.id then s
  else match result with
    | .success field echoed =>
      if echoed != some p.topic then s
      else match decode .v4 field with
        | some .active =>
          let first := !s.answeredSuperseded.contains c.id
          let t := { s with
            answeredSuperseded := s.answeredSuperseded.insert c.id
            leases := if first then s.noteAnswer p c.id (some .active) else s.leases }
          if s.holders.isEmpty && s.lastStopConfirmed then
            issue p t .stop {}
          else if first && !(s.demand p).isEmpty &&
              !covers c.options (aggregate p (s.demand p)) then
            issue p t .start (aggregate p (s.demand p))
          else t
        | some r =>
          if !s.answeredSuperseded.contains c.id then
            { s with answeredSuperseded := c.id :: s.answeredSuperseded
                     leases := s.noteAnswer p c.id (some r) }
          else s
        | none => { s with leases := s.noteAnswer p c.id none }
    | .malformed => { s with leases := s.noteAnswer p c.id none }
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
          leases := s.afterCommand p rec.id }
        -- Repair 1 (`req~usubscription-v4-remote-stale-stop-repair~2`)
        if rec.superseded && !p.orderedPeer && p.version == .v4 && !(u.demand p).isEmpty then
          issue p u .start (aggregate p (u.demand p))
        else u
      else
        { s with calls := s.calls.filter (·.id != rec.id), stopRecords := stopRecords' }
    else
      -- In both versions, failure ends this RPC. Only an unanswered timeout
      -- creates retry work, which a later failure cannot cancel.
      let keep := fun (c : Call) => c.id != rec.id ||
        c.phase == .timedOut || c.phase == .queued
      { s with calls := s.calls.filter keep, stopRecords := stopRecords' }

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
      if c.phase == .live && s.now ≤ c.due && s.now ≤ c.rpcDue &&
          c.episode == s.episode && !(s.demand p).isEmpty then
        let t := { s with
          calls := s.calls.filter (·.id != id)
          supersededStarts := { c with phase := .superseded } :: s.supersededStarts
          answeredSuperseded := id :: s.answeredSuperseded }
        let bad := if p.version == .v3 then { s with log := s.log ++ [.protocolError] }
          else { t with established := none, failed := false, log := s.log ++ [.protocolError]
                        leases := s.noteAnswer p id none }
        match (if s.rejected.contains id then Reply.failure else result) with
        | .success field echoed =>
          if echoed != some p.topic then bad
          else (decode p.version field).elim bad (fun r => fanout p t r c.options id)
        | .failure => { t with failed := true }
        | _ => bad
      else
        handleSupersededStart p s c result
    else
      match s.stopRecords.find? (·.id == id) with
      | some rec => settleStop p s rec result
      | none => s
  | none =>
    match s.stopRecords.find? (·.id == id) with
    | some rec => settleStop p s rec result
    | none =>
      match s.supersededStarts.find? (·.id == id) with
      | none => s
      | some c => handleSupersededStart p s c result

/-- Service decision time. The v3 policy waits through its configured minimum. -/
def decisionTime (p : Policy) (c : Call) : Nat :=
  if p.version == .v4 then c.due else c.due + 1

/-- Service timeout closes current status without ending RPC attribution or sending. -/
def timeout (p : Policy) (now id : Nat) (c : Call) : Call :=
  if c.id == id && c.phase == .live && decisionTime p c ≤ now then
    { c with phase := .timedOut }
  else c

/-- Check current need at the actual retry point (superseded calls never retry).
An unconfirmed, unsuperseded `.stop` remains required even with a silent surviving holder in v3
(`req~usubscription-v3-pending-cancel-stop-required-with-survivor~1`,
`def~usubscription-v4-remote-command-required~3`). -/
def required (p : Policy) (s : State) (c : Call) : Bool :=
  if c.kind == .start then
    c.phase != .superseded && c.episode == s.episode && !(s.demand p).isEmpty
  else c.phase != .superseded

/-- A retry replaces just this expired current attempt, preserving logical stop command identity
across retries and retaining superseded `.start` attribution through `D`. -/
def retry (p : Policy) (s : State) (id : Nat) : State :=
  match s.calls.find? (·.id == id) with
  | none => s
  | some c =>
    if c.phase == .queued && required p s c then
      let o := if c.kind == .start then aggregate p (s.demand p) else c.options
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
    h.status == .active && (!p.remoteForwarding h.uri || p.version == .v3 ||
      h.last.all fun t => t + (h.options.period.getD 0).toNat ≤ s.now)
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

/-- Validate once per service request, then test a stored topic and canonical caller. -/
def V4Filter.predicate (p : Policy) (s : State) (f : V4Filter) :
    Option (Uri → Holder → Bool) := do
  guard (f.topic.all (·.valid) && f.subscriberUri.all (·.valid))
  let exactKey ← match f.subscriber with
    | none => some none
    | some n => (s.resolveHandleUri p n).map some
  let caller := f.subscriberUri.map p.normalizeUri
  return fun u h => f.topic.all (·.accepts u) && exactKey.all (· == h.uri) &&
    caller.all (·.accepts h.uri)

/-- Resolve numeric selectors through the same checked key table as mutations.
`none` means InvalidArgument. The predicate is available even when there are no rows. -/
def Query.predicate (p : Policy) (s : State) (q : Query) : Option (Holder → Bool) :=
  match q, p.version with
  | .v3 (.topic u), .v3 => if validTopic .v3 u then some (fun _ => u == p.topic) else none
  | .v3 (.subscriber n), .v3 => (s.resolveHandleUri p n).map fun k h => h.uri == k
  | .v3 (.subscriberUri u), .v3 =>
    if validV3SubscriberUri u then some (fun h => p.normalizeUri u == h.uri) else none
  | .v4 f, .v4 => (f.predicate p s).map (· p.topic)
  | _, _ => none

/-- Match in a directory with aliases. -/
def Query.selectIn (p : Policy) (s : State) (q : Query) (h : Holder) : Option Bool :=
  (q.predicate p s).map (· h)

/-- Match without any preexisting handle bindings. -/
def Query.select (p : Policy) (q : Query) (h : Holder) : Option Bool :=
  q.selectIn p {} h

/-- Local and remote input alphabet. Clock advances are explicit. -/
inductive Event where
  /-- Add or update. -/
  | join (id : Nat) (o : Options)
  /-- Add or update with an explicit caller `UUri` (normalized at admission). -/
  | joinUri (id : Nat) (uri : Uri) (o : Options)
  /-- Raw Subscribe expiration and period. Invalid Timestamp cannot mean omitted. -/
  | joinWire (id : Nat) (uri : Option Uri) (expiry : Option (Int × Int)) (period : Option UInt32)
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
  /-- Fetch this projection or, through Directory, all projections. -/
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

/-- V3 registrations are topic-scoped. V4 uses only the service registry of canonical
sinks. Numeric observers bind their shorthand so later joins cannot redirect notices. -/
def register (p : Policy) (s : State) (id : Option Nat) (caller : Option Uri)
    (add : Bool) : State :=
  if p.version == .v3 && !validTopic .v3 p.topic then invalid s
  else match caller with
  | none => invalid s
  | some key =>
    let uris := if add then s.observerUris.insert key else s.observerUris.erase key
    match id with
    | none => { s with observerUris := uris }
    | some n =>
      if p.version == .v3 then
        { s with observers := if add then s.observers.insert n else s.observers.erase n }
      else if !add then { s with observerUris := uris }
      else match s.bindHandle n key with
        | none => invalid s
        | some bs => { s with observerUris := uris, handleBindings := bs }

/-- Serialized processing. Restart only resets volatile sampling history. -/
def step (p : Policy) (s : State) : Event → State
  | .join id o => join p s id o
  | .joinUri id uri o => joinWithUri p s id (some uri) o
  | .joinWire id uri expiry period =>
    match decodeOptions expiry period with
    | none => invalid s
    | some o => joinWithUri p s id uri o
  | .leave id => leave p s id
  | .leaveUri uri => leaveUri p s uri
  | .tick n => advance p s (max n s.now)
  | .peer id => applyPeer p s id
  | .reply id r => reply p s id r
  | .timer id => { s with calls := s.calls.map (timeout p s.now id) }
  | .queue id => { s with calls := s.calls.map fun c =>
      if c.id == id && c.phase == .timedOut then { c with phase := .queued } else c }
  | .retry id => retry p s id
  | .recover =>
    if p.version == .v4 && s.failed && !(s.demand p).isEmpty then
      issue p s .start (aggregate p (s.demand p)) else s
  | .watch id => register p s (some id) (s.resolveHandleUri p id) true
  | .unwatch id => register p s (some id) (s.resolveHandleUri p id) false
  | .watchUri uri => register p s none (p.canonicalCallerUri uri) true
  | .unwatchUri uri => register p s none (p.canonicalCallerUri uri) false
  | .query q =>
    match q.predicate p s with
    | none => invalid s
    | some pred =>
      let rows := (s.holders.filter pred).map fun h => Change.mk p.topic h.visible h.status
      { s with log := s.log ++ [.fetched rows] }
  | .fetchSubscribers u =>
    if p.version != .v3 || !validTopic .v3 u then
      { s with log := s.log ++ [.error .invalidArgument] }
    else
      let subs :=
        if u == p.topic then (s.holders.filter (·.status == .active)).map Holder.uri else []
      { s with log := s.log ++ [.fetchedSubscribers subs] }
  | .fetch =>
    let rows := s.holders.map fun h => Change.mk p.topic h.visible h.status
    { s with log := s.log ++ [.fetched rows] }
  | .sample => sample p s
  | .restart => { s with holders := s.holders.map fun h => { h with last := none } }
  | .reset caller =>
    if caller == 0 then reset p s else { s with log := s.log ++ [.error .permissionDenied] }

/-- A v4 service with multiple independent topic projections. The registry and handle
namespace are shared. Topic logs and remote attempts remain indexed by topic. -/
structure Directory where
  /-- Registered observers for every topic. -/
  observers : List Uri := []
  /-- Caller bindings for the service. -/
  bindings : List (Nat × Uri) := []
  /-- Stored topic projections without redundant copies of the registry. -/
  topics : List (Uri × State) := []

/-- Materialize the selected projection with the latest service-wide registrations. -/
def Directory.project (d : Directory) (topic : Uri) : State :=
  let s := (d.topics.lookup topic).getD {}
  { s with observerUris := d.observers, handleBindings := d.bindings }

/-- Append a single service response to the selected log. The log's topic is not a filter. -/
def Directory.fetch (d : Directory) (p : Policy) (s : State) (f : V4Filter) : State :=
  match f.predicate p s with
  | none => invalid s
  | some matchesRow =>
    let rows := d.topics.flatMap fun (u, t) =>
      (t.holders.filter (matchesRow u)).map fun h => Change.mk u h.visible h.status
    { s with log := s.log ++ [.fetched rows] }

/-- Run a v4 event. An authorized reset snapshots every projection before clearing
the shared registry. V3 uses the topic-local `step` directly. -/
def Directory.stepV4 (d : Directory) (p : Policy) (e : Event) : Directory :=
  let v := { p with version := .v4 }
  match e with
  | .reset 0 =>
    { topics := d.topics.map fun (u, _) => (u, reset { v with topic := u } (d.project u)) }
  | _ =>
    let s := d.project p.topic
    let t := match e with
      | .fetch => d.fetch v s {}
      | .query (.v4 f) => d.fetch v s f
      | _ => step v s e
    let row := { t with observerUris := [], handleBindings := [] }
    ⟨t.observerUris, t.handleBindings, (p.topic, row) :: d.topics.filter (·.1 != p.topic)⟩

/-- Run from empty, with durable and transient output evidence. -/
def run (p : Policy) (events : List Event) : State := events.foldl (step p) {}

/-- Empty v4 registration requests require no topic endpoint. -/
def Event.registration : Event → Bool
  | .watch _ | .unwatch _ | .watchUri _ | .unwatchUri _ => true
  | _ => false

/-- Activate the topic for any trace using it. A pure v4 registry trace needs no topic
or peer. A rejected request within a trace reports InvalidArgument in the output log. -/
def runChecked (p : Policy) (events : List Event) : Except UCode State :=
  if validTTL p.rpcDeadline && p.version == .v4 && !events.isEmpty &&
      events.all Event.registration then
    .ok (run p events)
  else p.activate.map fun ap => run ap events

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

namespace UPProtocol.Execution.Subscription.Causal

/-- Attribution contract for v3. Ordered operation requires transport evidence. -/
inductive Peer where
  /-- Echoed topic required. -/
  | unordered
  /-- Explicit transport order. -/
  | ordered (verified : Bool)
  deriving DecidableEq

/-- One exposed relay survives supersession until its own inclusive deadline. -/
structure Attempt where
  /-- Never reused. -/
  id : Nat
  /-- Shared by retransmissions. -/
  command : Nat
  /-- Reset fence. -/
  boot : Nat
  /-- Echo for unordered peers. -/
  topic : Uri
  /-- Start or stop. -/
  kind : Kind
  /-- Requested coverage. -/
  grant : Options
  /-- Inclusive transport deadline. -/
  due : Nat
  deriving DecidableEq

/-- Upper bound on any uncancelled remote peer lease on the monotonic Unix-millisecond clock. -/
inductive LeaseBound where
  /-- No uncancelled remote peer lease can exist. -/
  | none
  /-- Any uncancelled remote peer lease expires by `expiry` inclusive on the monotonic
  Unix-millisecond clock. -/
  | finite (expiry : Nat)
  /-- An uncancelled remote peer lease may have no finite expiry or an unconfirmed start may
  have installed one. -/
  | indefinite
  deriving DecidableEq

/-- Lattice join of lease upper bounds (`none` is bottom, `indefinite` is top). -/
def LeaseBound.join : LeaseBound → LeaseBound → LeaseBound
  | .none, b => b
  | a, .none => a
  | .indefinite, _ => .indefinite
  | _, .indefinite => .indefinite
  | .finite a, .finite b => .finite (max a b)

/-- Convert a confirmed grant's expiry into a lease upper bound. -/
def LeaseBound.ofOptions (o : Options) : LeaseBound :=
  match o.expiry with
  | Option.some e => .finite e
  | Option.none => .indefinite

/-- Whether the bound still permits an active remote peer lease at inclusive time `now`. -/
def LeaseBound.activeAt (now : Nat) : LeaseBound → Bool
  | .none => false
  | .finite e => now ≤ e
  | .indefinite => true

/-- Retire a proven finite lease bound strictly past its inclusive end. -/
def LeaseBound.retire (now : Nat) : LeaseBound → LeaseBound
  | .finite e => if e < now then .none else .finite e
  | b => b

/-- One topic's durable command journal. An empty demand differs from an indefinite lease. -/
structure Journal where
  /-- Boot identity. -/
  boot : Nat
  /-- Next transmission number. -/
  next : Nat
  /-- Latest intent. -/
  command : Nat
  /-- Effective peer-dependent demand. -/
  demand : Option Options
  /-- Unsettled attempts, including superseded ones. -/
  pending : List Attempt
  /-- Logical command receipts. -/
  settled : List Nat
  /-- Required compensation under current intent. -/
  debt : Option Kind
  /-- Durable effects awaiting handoff. -/
  outbox : List Attempt
  /-- A surviving direct client still protects v4 against stale peer-start repairs. -/
  tracked : Bool := false
  /-- Inclusive deadline on the monotonic Unix-millisecond clock until pre-reboot starts are
  quiescent. -/
  quiesceUntil : Option Nat := none
  /-- Inclusive deadline on the monotonic Unix-millisecond clock until pre-reboot or sibling stops
  are quiescent. -/
  quiesceStopUntil : Option Nat := none
  /-- Upper bound on any uncancelled remote peer lease on the monotonic Unix-millisecond clock. -/
  leaseBound : LeaseBound := .none
  /-- Durable monotonic Unix-millisecond clock floor. -/
  clock : Nat := 0
  /-- A surviving tracked holder carries an indefinite lease (survives unknown downtime). -/
  trackedIndefinite : Bool := false
  /-- Untrusted reboot requires dropping unvalidated pre-boot finite holders before demand reuse. -/
  untrustedFinite : Bool := false
  deriving DecidableEq

/-- Latest inclusive deadline among in-flight attempts of kind `k` and any prior barrier of that
kind. -/
def maxDue (s : Journal) (k : Kind) : Option Nat :=
  let init := match k with
    | .start => s.quiesceUntil
    | .stop => s.quiesceStopUntil
  ((s.pending ++ s.outbox).filter (·.kind == k)).foldl
    (fun acc a => some (acc.elim a.due (max · a.due))) init

/-- Decide on the canonical departing member, including tracked direct survivors.
Use the same validation and pending-v3 exception as the service transition. -/
def peerDeparture (p : Policy) (st : State) (key : Option Uri) : Bool :=
  if !validTopic p.version p.topic || (p.remote && !p.endpointsValid) then false
  else match key with
  | none => false
  | some k =>
    let member := st.holders.find? (·.uri == k)
    let last := (st.holders.filter (·.uri != k)).isEmpty
    if p.usesPeer k then
      stopDue p ((member.map Holder.status).getD .off) member.isSome last
    else
      p.version == .v4 && p.remote && member.isSome && last &&
        st.leases.any (alive st.now ·.options) &&
        !st.calls.any (fun c => c.kind == .stop && c.phase != .superseded)

/-- A direct survivor or possible remote lease can outlive peer demand and the last attributable
RPC. Retain recovery ownership until a conclusive stop confirms or no remote lease can remain.
Already-settled stop retry siblings do not create logical stop ownership. -/
def Journal.needsOwner (s : Journal) : Bool :=
  s.debt.isSome || s.demand.isSome ||
    s.pending.any (fun a => a.kind == .start || !s.settled.contains a.command) ||
    s.outbox.any (fun a => a.kind == .start || !s.settled.contains a.command) ||
    s.quiesceUntil.isSome || s.leaseBound != .none ||
    (s.tracked && s.next != 0 && !s.settled.contains s.command)

/-- If a start was already pruned or outlived peer demand behind a direct holder or reset, the
empty-holder state can still leave live remote coverage on either ordered or unordered peers.
Reconcile the remaining lease when no holders survive and no start remains pending. -/
def residualRelease (p : Policy) (s : Journal) (before after : State) (now : Nat) : Bool :=
  p.remote && s.next != 0 && !s.pending.any (·.kind == .start) &&
    (!before.holders.isEmpty || s.demand.isSome || s.tracked) && after.holders.isEmpty &&
    (s.leaseBound.activeAt now || s.demand.any (alive now) ||
      before.leases.any (alive now ·.options))

/-- Reconcile a recovered directory against `s`: carry the durable transmission counter floor
`s.next` onto both `st.next` and `st.seq`, and after an untrusted clock restart drop unvalidated
pre-boot finite holders before evaluating service or relay transitions and invalidate reusable
coverage when no holder remains or the prior grant was finite. -/
def reconcileState (p : Policy) (s : Journal) (st : State) : State :=
  let st := { st with next := max st.next s.next, seq := max st.seq s.next }
  if s.untrustedFinite then
    let t := retire p (persist p st (st.holders.filter (·.options.expiry.isNone)))
    let est := if t.holders.isEmpty then none else t.established.filter (·.expiry.isNone)
    { t with established := est, remoteStatus := if est.isNone then .off else t.remoteStatus }
  else st

/-- Recompute peer demand separately. A pending v3 cancellation can require a stop
even when demand survives. Loss of peer demand alone never authorizes one. Whenever a
stop is owed or triggered, invalidate reusable upstream coverage on the reconciled state.
Rejects any timestamp below `max before.now s.clock`, and ages expired holders before a
departure so stale pre-boot `before.now < s.clock` never resurrects expired demand. -/
def updateIntent (p : Policy) (s : Journal) (before : State) (id : Option Nat)
    (now : Nat) : Journal × State :=
  if now < max before.now s.clock then (s, before) else
  let leaseBound :=
    if !s.pending.any (·.kind == .start) && s.quiesceUntil.isNone then
      s.leaseBound.retire now
    else s.leaseBound
  let base := reconcileState p s before
  let (st, due) := match id with
    | some i =>
      if base.now < now then
        let aged := advance p base now
        (leave p aged i,
         expiryStopDue p base now || peerDeparture p aged (aged.resolveHandleUri p i))
      else
        (leave p base i, peerDeparture p base (base.resolveHandleUri p i))
    | none => (advance p base now, expiryStopDue p base now)
  let due := due || residualRelease p { s with leaseBound } before st now
  let wanted := (st.demand p).filter (·.status != .off)
  let demand := if wanted.isEmpty then none else some (aggregate p wanted)
  let tracked := !st.holders.isEmpty
  let trackedIndefinite := st.holders.any (·.options.expiry.isNone)
  let clock := max s.clock now
  let out := if s.debt == some .stop || due then
      { st with established := none, remoteStatus := .off } else st
  -- Keep the stop's identity and reservations. Its success will use the latest demand.
  (if s.debt == some .stop || (!due && demand == s.demand) then
     { s with demand, tracked, trackedIndefinite, untrustedFinite := false, leaseBound, clock }
   else
     { s with command := s.command + 1, demand, tracked, trackedIndefinite,
              untrustedFinite := false, outbox := [], leaseBound, clock,
              debt := if due then some .stop else demand.map (fun _ => .start) }, out)

/-- Thread the actual service transition and its versioned cancellation decision together,
advancing onto at least `s.clock` so post-reboot departures cannot resurrect expired demand. -/
def leaveIntent (p : Policy) (s : Journal) (st : State) (id : Nat) : Journal × State :=
  updateIntent p s st (some id) (max st.now s.clock)

/-- Reserve independent journal, effect and control capacity before exposing an attempt. -/
def reserveRelay (p : Policy) (s : Journal) (now j h : Nat) (k : Kind) : Option Journal := do
  guard (p.endpointsValid && validTTL p.rpcDeadline && s.pending.length < j &&
    s.outbox.length + (if k == .start then 1 else 0) < h &&
    s.debt == some k && (k == .stop || (!s.untrustedFinite && s.demand.any (alive now))) &&
    !s.settled.contains s.command)
  let grant := if k == .stop then {} else s.demand.getD {}
  let a : Attempt := ⟨s.next, s.command, s.boot, p.topic, k, grant, now + p.rpcDeadline⟩
  let _ ← relay p.version p.host p.localInstance p.peerInstance p.topic k a.grant p.rpcDeadline
  return { s with next := s.next + 1, pending := a :: s.pending, outbox := s.outbox ++ [a],
                  clock := max s.clock now }

/-- Required repair depends on actual demand after the effect, including weaker starts. -/
def repairFor (demand : Option Options) (effect : Kind) (granted : Options) : Option Kind :=
  match demand, effect with
  | none, .start => some .stop
  | some _, .stop => some .start
  | some need, .start => if covers granted need then none else some .start
  | none, .stop => none

/-- Settle once per command, repair once per attributable effect. A stale attempt cannot
clear another command's debt. Only a causal, current success may discharge it. -/
def confirmEffect (s : Journal) (peer : Peer) (now id : Nat) (echo : Option Uri)
    (granted : Options) : Journal :=
  match s.pending.filter (·.id == id) with
  | [a] =>
    let attributed := match peer with
      | .unordered => echo == some a.topic
      | .ordered v => v && echo.all (· == a.topic)
    if !attributed || a.boot != s.boot || now > a.due then s else
    let current := a.command == s.command
    let rest := s.pending.filter (·.id != id)
    let clock := max s.clock now
    let stopSettled := if a.kind == .stop && !s.settled.contains a.command then
                         a.command :: s.settled
                       else s.settled
    let stopBarrier :=
      if peer == .unordered && a.kind == .stop then
        maxDue { s with pending := rest, outbox := [] } .stop
      else s.quiesceStopUntil
    let startBound :=
      if a.kind == .start then s.leaseBound.join (LeaseBound.ofOptions granted)
      else s.leaseBound
    -- On an unordered link either reply can arrive first. A stop is conclusive
    -- only after all competing starts and any pre-reboot start barrier have cleared.
    let raced := peer == .unordered && current && a.kind == .stop &&
      (rest.any (·.kind == .start) || s.quiesceUntil.isSome)
    if s.debt == some .stop && (!current || a.kind != .stop || raced) then
      if raced || (peer == .unordered && a.kind == .start) then
        { s with pending := rest, settled := stopSettled, command := s.command + 1, outbox := [],
                 quiesceStopUntil := stopBarrier, leaseBound := startBound, clock }
      else
        { s with pending := rest, settled := stopSettled,
                 quiesceStopUntil := stopBarrier, leaseBound := startBound, clock }
    else if a.kind == .stop && s.settled.contains a.command then
      { s with pending := rest, outbox := s.outbox.filter (·.id != id),
               quiesceStopUntil := stopBarrier, clock }
    else
    let repair := (repairFor s.demand a.kind granted).filter fun k => k != .stop || !s.tracked
    let debt := if current then repair else repair.orElse (fun _ => s.debt)
    let finished := if (current || a.kind == .stop) && !s.settled.contains a.command then
                      a.command :: s.settled
                    else s.settled
    let leaseBound :=
      if a.kind == .start then startBound
      else if current && s.debt == some .stop && !rest.any (·.kind == .start) &&
          s.quiesceUntil.isNone then .none
      else s.leaseBound
    -- An observed conflicting effect invalidates every previously issued repair.
    -- Retain exposed attempts for attribution, but never transmit the old outbox.
    { s with pending := rest, settled := finished, debt,
             command := if repair.isSome then s.command + 1 else s.command,
             outbox := if repair.isSome then [] else
               s.outbox.filter fun o => o.id != id && !(a.kind == .stop && o.command == a.command),
             quiesceStopUntil := stopBarrier, leaseBound, clock }
  | _ => s

/-- Retry scheduling respects the immutable request deadline. -/
def backoff (now deadline delay attempts maxAttempts : Nat) : Option Nat :=
  if 0 < delay ∧ attempts < maxAttempts ∧ now + delay ≤ deadline then some (now + delay) else none

/-- Advance a pre-reboot barrier deadline onto monotonic Unix-millisecond time `now ≥ lastClock`.
When `clockTrusted = true`, physical deadlines `d` are unchanged and drop once `d < now`.
When elapsed downtime is unknown (`clockTrusted = false`), retain remaining pre-crash lifetime
`d - lastClock` conservatively past `now` (`≥ d`), bounded by `now + D`. -/
def quiesceAt (lastClock now : Nat) (clockTrusted : Bool) (barrier : Option Nat) : Option Nat := do
  let d ← barrier
  if clockTrusted then
    guard (now ≤ d)
    some d
  else
    guard (lastClock ≤ d)
    some (now + (d - lastClock))

/-- Restore counters and reconcile uncertain effects on the shared monotonic Unix-millisecond clock.
Never erases unsettled stop debt or a live remote lease bound, preserves exact Unix-ms wire
expiries when `clockTrusted = true`, fails closed on finite demand when `clockTrusted = false`,
and never revives already-expired demand (`e < now`).
Callers must run `ageIntent` before `reserveRelay .start` after recovery. -/
def restoreBoot (s : Journal) (authenticated clockTrusted : Bool) (boot now floor : Nat) :
    Option Journal := do
  guard (authenticated && boot > s.boot && s.clock ≤ now && s.next ≥ floor &&
    s.pending.all (fun a => a.id < s.next && a.command ≤ s.command))
  let untrustedFinite := s.untrustedFinite || !clockTrusted
  let demand := s.demand.filter fun o =>
    if !untrustedFinite then alive now o else o.expiry.isNone
  let quiesceUntil := quiesceAt s.clock now clockTrusted (maxDue s .start)
  let quiesceStopUntil := quiesceAt s.clock now clockTrusted (maxDue s .stop)
  let hasUncertainStart := s.pending.any (·.kind == .start) ||
    s.outbox.any (·.kind == .start) || s.quiesceUntil.isSome
  let leaseBound : LeaseBound :=
    if hasUncertainStart then .indefinite
    else match s.leaseBound with
      | .finite e => (quiesceAt s.clock now clockTrusted (some e)).elim .none .finite
      | b => b
  let tracked := (if !untrustedFinite then s.tracked else s.tracked && s.trackedIndefinite) &&
    (demand.isSome || quiesceUntil.isSome || leaseBound != .none)
  let trackedIndefinite := s.trackedIndefinite && tracked
  let stop := s.debt == some .stop ||
    s.pending.any (fun a => a.kind == .stop && !s.settled.contains a.command) ||
    s.outbox.any (fun a => a.kind == .stop && !s.settled.contains a.command)
  let debt := if stop then some Kind.stop
              else if demand.isSome then some Kind.start
              else if !tracked && (quiesceUntil.isSome || leaseBound != .none) then some Kind.stop
              else none
  return ⟨boot, s.next, s.command + 1, demand, [], [], debt, [], tracked,
          quiesceUntil, quiesceStopUntil, leaseBound, now, trackedIndefinite, untrustedFinite⟩

/-- A comparable directory snapshot is always bound to origin, boot and observer. -/
structure Snapshot where
  /-- Authenticated origin. -/
  origin : Uri
  /-- Boot generation. -/
  epoch : Nat
  /-- Last installed revision. -/
  revision : Nat
  /-- Authenticated observer. -/
  observer : Uri
  /-- Canonical active topics. -/
  topics : List Uri
  deriving DecidableEq

/-- Replace only after a complete, current paginated read. Reject a stale empty page. -/
def replaceSnapshot (s next : Snapshot) (startRevision : Nat) (negotiated complete : Bool)
    (quota : Nat) : Option Snapshot := do
  guard (negotiated && complete && s.origin == next.origin && s.observer == next.observer &&
    s.epoch == next.epoch && s.revision == startRevision && next.revision > s.revision &&
    next.topics.length ≤ quota && decide next.topics.Nodup && next.topics.all (validTopic .v4))
  return next

/-- Validate each dynamic notification independently, retaining good siblings. -/
def noticesFor (s : Snapshot) (observer : Uri) (boot : Nat) (authorized live : Bool)
    (topics : List Uri) : List Uri :=
  if authorized && live && observer == s.observer && boot == s.epoch then
    (topics.filter fun u => validTopic .v4 u && s.topics.contains u).eraseDups
  else []

/-- Reject absent instances, unassigned methods and unauthenticated reset. -/
def methodGate (p : Policy) (id : Nat) (authenticated : Bool) (stamp : Option (Int × Int)) :
    Bool :=
  let permitted := match p.version with
    | .v3 => [1,2,3,6,7,8,9].contains id && (id != 9 || authenticated)
    | .v4 => [1,2,3,4,5,6].contains id && (id != 6 || authenticated)
  p.localInstance != 0 && p.localInstance != 65535 && permitted &&
    (id == 1 || stamp.isNone) && stamp.all (fun t => (decodeTimestamp t.1 t.2).isSome)

/-- Age the actual service, including leases and outstanding stops. Even if peer
demand vanished earlier, final direct expiry can release residual peer interest. -/
def ageIntent (p : Policy) (s : Journal) (st : State) (now : Nat) : Journal × State :=
  updateIntent p s st none now

/-- The journal keeps stop command identity through the last attributable attempt. -/
def stopRecords (s : Journal) : List StopRecord :=
  s.pending.filterMap fun a => if a.kind == .stop then
    some ⟨a.id,a.command,a.due,a.command != s.command,false⟩ else none

/-- Fence exposed attempts across supersession and reboot. Clear expired outbox work. -/
def expireCommands (s : Journal) (now : Nat) : Journal :=
  let current := fun (a : Attempt) => a.boot == s.boot && now ≤ a.due
  let pending := s.pending.filter current
  let expired := s.pending.any fun a => a.command == s.command && !current a &&
    !s.settled.contains a.command
  let expiredBarrier := s.quiesceUntil.any (· < now)
  let quiesceUntil := if expiredBarrier then none else s.quiesceUntil
  let expiredStopBarrier := s.quiesceStopUntil.any (· < now)
  let quiesceStopUntil := if expiredStopBarrier then none else s.quiesceStopUntil
  let expiredStart := expiredBarrier || s.pending.any fun a => a.kind == .start && !current a
  let expiredStop := expiredStopBarrier ||
    s.pending.any fun a => a.kind == .stop && !current a && !s.settled.contains a.command
  let expiredWeakerStart := s.pending.any fun a =>
    a.kind == .start && !current a && s.demand.any (fun d => !covers a.grant d)
  let leaseBound :=
    if expiredStart then .indefinite
    else if !pending.any (·.kind == .start) && quiesceUntil.isNone then s.leaseBound.retire now
    else s.leaseBound
  -- A lost start or expired pre-reboot start barrier may have run after every stop
  -- already issued and leaves lease state indefinite until a post-quiescence stop confirms.
  let orphan := s.demand.isNone && !s.tracked &&
    (!s.settled.contains s.command || leaseBound.activeAt now)
  let fence := expiredStart && (s.debt == some .stop || orphan)
  let refresh := (expiredBarrier || expiredStop || expiredWeakerStart) &&
    s.demand.isSome && s.debt != some .stop
  { s with pending, quiesceUntil, quiesceStopUntil, leaseBound
           clock := max s.clock now
           command := if fence || refresh then s.command + 1 else s.command
           outbox := if fence || refresh then [] else
             s.outbox.filter (fun a => current a && a.command == s.command)
           debt := if fence then some .stop else if refresh then some .start
             else if expired && s.debt.isNone then
               if s.demand.isSome then some .start
               else if !s.tracked &&
                   s.pending.any (fun a => a.command == s.command && a.kind == .stop)
                 then some .stop else none
             else s.debt }

/-- Bind the decoded method to its actual payload and authenticated caller before dispatch.
Version four removed FetchSubscribers and renumbered both observer methods and Reset. -/
def handleMethod (p : Policy) (s : State) (authenticated : Bool) (who : Uri)
    (method holders observers effects : Nat) (event : Event) : Option State := do
  let stamp := match event with
    | .joinWire _ _ expiry _ => expiry
    | _ => none
  guard (authenticated && methodGate p method authenticated stamp)
  let caller ← p.canonicalCallerUri who
  let v3 := p.version == .v3
  let shape : Bool := match event with
    | .joinWire _ (some uri) expiry period =>
      method == 1 && p.normalizeUri uri == caller && (decodeOptions expiry period).isSome
    | .leaveUri u => method == 2 && p.normalizeUri u == caller
    | .query q => method == 3 && (q.predicate p s).isSome
    | .watchUri u => method == (if v3 then 6 else 4) && p.normalizeUri u == caller
    | .unwatchUri u => method == (if v3 then 7 else 5) && p.normalizeUri u == caller
    | .fetchSubscribers u => method == 8 && v3 && validTopic .v3 u
    | .reset id => method == (if v3 then 9 else 6) && id == 0 && caller.service == 0
    | _ => false
  guard (shape == true)
  let next := step p s event
  guard (next.holders.length ≤ holders && next.observerUris.length ≤ observers &&
    next.log.length ≤ s.log.length + effects)
  return next

/-- Coupled method dispatch that reconciles durable journal state (`updateIntent` at
`now ≥ max st.now s.clock`) before running `handleMethod`, carries any pre-departure
`peerDeparture` stop decision on `.leaveUri` into the post-method journal update once, and
enforces the end-to-end `effects` budget against `st.log.length`. -/
def joinMethod (p : Policy) (s : Journal) (st : State) (now : Nat) (authenticated : Bool)
    (who : Uri) (method holders observers effects : Nat) (event : Event) :
    Option (Journal × State) := do
  guard (max st.now s.clock ≤ now)
  let (j0, s0) := updateIntent p s st none now
  let s1 ← handleMethod p s0 authenticated who method holders observers effects event
  let (j1, s2) := updateIntent p j0 s1 none now
  guard (s2.log.length ≤ st.log.length + effects)
  if (match event with | .leaveUri u => peerDeparture p s0 (p.canonicalCallerUri u) | _ => false) &&
      j0.debt != some .stop && j1.debt != some .stop then
    return ({ j1 with command := j0.command + 1, outbox := [], debt := some .stop },
      { s2 with established := none, remoteStatus := .off })
  else
    return (j1, s2)

/-- Recover the full call and encode its concrete relay from the durable attempt. -/
def pendingCall (p : Policy) (s : Journal) (a : Attempt) : Option (Call × Relay) := do
  guard (a.boot == s.boot && a.topic == p.topic && s.pending.contains a &&
    a.id < s.next && a.due ≥ p.rpcDeadline)
  let c : Call := ⟨a.id,a.command,a.kind,a.due-p.rpcDeadline+p.timeout,a.grant,
    if s.command == a.command then .live else .superseded,a.id,a.due⟩
  return (c,← encodeCall p c)

/-- A listener may close locally while a durable recovery owner continues remote cleanup. -/
def finishShutdown (s : Journal) (listeners callbacks : Nat) (recovery : Option Nat) :
    Option (Option Nat) := do
  guard (listeners == 0 && callbacks == 0)
  if s.needsOwner then
    return some (← recovery)
  return none

/-- A restart never silently reopens the duplicate window of an accepted command. -/
def recoverDedup (boot floor now : Nat) (downtime : Option Nat) (cap : Nat)
    (stored : List (Nat × Nat)) : Option (List (Nat × Nat)) := do
  guard (boot > floor && stored.length ≤ cap && decide (stored.map Prod.fst).Nodup)
  let elapsed ← downtime
  return stored.filterMap (fun (id,left) =>
    if elapsed ≤ left then some (id,now + (left-elapsed)) else none)

/-- Install one complete revision and emit only notices bound to that same authenticated cut.
The extension must supply the old and new revisions. Unknown ordering is not guessed. -/
def installRevision (s next : Snapshot) (startRevision noticeRevision quota : Nat)
    (extension complete authorized live : Bool) (topics : List Uri) :
    Option (Snapshot × List Uri) := do
  guard (authorized && live && noticeRevision == next.revision && topics.length ≤ quota)
  let installed ← replaceSnapshot s next startRevision extension complete quota
  return (installed, noticesFor installed s.observer s.epoch authorized live topics)

end UPProtocol.Execution.Subscription.Causal
