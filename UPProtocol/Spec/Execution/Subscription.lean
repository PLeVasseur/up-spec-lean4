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
* up-l3/usubscription/v3/README.adoc:187-205,275-321,543,681-704
* req~usubscription-v3-subscribe-remote-response~1
* up-l3/usubscription/v4/overview-and-subscriber.adoc:88-124,271-525,670-712
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:35-112,152-236,312-361,423-429
* up-l3/usubscription/v4/topics-states-and-notifications.adoc:166-258,274-315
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
  /-- Separate registered audience. -/
  | observe (client : Nat) (c : Change)
  /-- Unfiltered FetchSubscriptions. -/
  | fetched (rows : List Change)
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
  /-- Actionable calls (at most ONE current `.start` attempt, plus stops). -/
  calls : List Call := []
  /-- Superseded `.start` attempts retained ONLY for v4 unordered-peer repair attribution
  (NEVER decide status or retry). -/
  supersededStarts : List Call := []
  /-- Superseded start IDs already answered once (excludes duplicate repair sends). -/
  answeredSuperseded : List Nat := []
  /-- True after positive confirmation of the latest `.stop` until a later `.start` is sent. -/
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

/-- End retry eligibility on a prior stop without fabricating a successful confirmation. -/
def supersede (c : Call) : Call :=
  if c.kind == .stop && c.phase == .live then { c with phase := .superseded } else c

/-- Issue a new remote command ONLY if wire relay encoding succeeds.
Enforces a single current `.start` attempt per topic by moving every prior `.start` into
`supersededStarts`. -/
def issue (p : Policy) (s : State) (k : Kind) (o : Options) : State :=
  let c : Call := ⟨s.next, s.episode, k, s.now + p.timeout, o, .live, s.seq⟩
  match encodeCall p c with
  | none => { s with log := s.log ++ [.error .invalidArgument] }
  | some r =>
    let oldStarts := (s.calls.filter (·.kind == .start)).map
      fun a => { a with phase := .superseded }
    let prior := if k == .start then s.calls.map supersede else s.calls
    let keep := prior.filter fun a =>
      if k == .stop then a.kind == .stop
      else a.kind == .stop && a.phase == .superseded
    let debt := s.unresolved || prior.any (fun a => a.kind == .stop && !keep.contains a)
    let t := if k == .start then persist p s s.holders .pending else s
    { t with
      promised := if k == .start then o else t.promised
      calls := c :: keep
      supersededStarts := oldStarts ++ s.supersededStarts
      lastStopConfirmed := if k == .start then false else s.lastStopConfirmed
      unresolved := debt
      next := s.next + 1
      seq := s.seq + 1
      transit := c :: s.transit
      log := t.log ++ [.sent c, .transmitted c.id r]
      failed := false
      remotePending := false
      remoteStatus := if k == .start then .pending else .off }

/-- Start again on new demand after a completed but unestablished attempt. -/
def needsStart (p : Policy) (s : State) : Bool :=
  p.remote && (s.debt || s.holders.isEmpty ||
    (!s.calls.any (fun c => c.kind == .start && c.phase == .live && s.now ≤ c.due) &&
      s.status != .active))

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

/-- Accept one join or renewal, changing options only after validation.
Checks `s.now ≤ c.due` before joining a live attempt. -/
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
      let confirmed := s.remoteStatus == .active && covers s.promised o
      let joinable := s.calls.any fun c => c.kind == .start && c.phase == .live &&
        s.now ≤ c.due && c.episode == s.episode && covers c.options o
      let send := needsStart p s || (p.remote && !confirmed && !joinable)
      let r := if !p.remote then Relation.active else if send then .pending
        else if confirmed then .active else .pending
      let base := persist p s rows r
      let t := { base with episode := s.episode + (if s.holders.isEmpty then 1 else 0) }
      let u := if send then issue p t .start (aggregate p rows) else t
      { u with log := u.log ++ [.subscribed p.topic r] }

/-- Membership is ALWAYS required for an Unsubscribe-triggered stop:
a nonmember never sends a stop or supersedes a pending start. A genuine pending v3 member still
sends one stop even with survivors; v4 requires the last member. -/
def stopDue (p : Policy) (r : Relation) (member last : Bool) : Bool :=
  p.remote && member && match r with
    | .active => last
    | .off => false
    | .pending => p.version == .v3 || last

/-- Idempotent empty response, including the no-record case. -/
def leave (p : Policy) (s : State) (id : Nat) : State :=
  if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
  else
    let rows := s.holders.filter (·.client != id)
    let due := stopDue p s.status (s.holders.any (·.client == id)) rows.isEmpty
    let t := retire (persist p s rows s.status true)
    let u := if due then issue p t .stop {} else t
    { u with log := u.log ++ [.ok] }

/-- Age all holders independently. In v4, when the last holder expires with residual active or
pending peer interest — unless a finite upstream expiration already ended or a required stop is
already outstanding — issue ONE remote Unsubscribe. -/
def advance (p : Policy) (s : State) (now : Nat) : State :=
  let surviving := s.holders.filter (alive now ·.options)
  let lastExpired := !s.holders.isEmpty && surviving.isEmpty
  let hasResidual := s.remoteStatus == .active || s.remotePending ||
    s.calls.any (fun c => c.kind == .start && c.phase != .superseded)
  let upstreamEnded := s.promised.expiry.any (· < now)
  let stopOutstanding := s.calls.any (fun c => c.kind == .stop && c.phase != .superseded)
  let sendV4Stop := p.version == .v4 && p.remote && lastExpired && hasResidual &&
    !upstreamEnded && !stopOutstanding
  let t := retire (persist p s surviving s.status)
  let ended := fun (c : Call) => c.phase == .superseded && now > c.due
  let u := { t with
    now
    unresolved := t.unresolved || t.calls.any ended
    calls := t.calls.filter (fun c => !ended c)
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
    if s.now > c.due then t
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

/-- Apply an already correlated Subscribe reply for the CURRENT attempt. -/
def fanout (p : Policy) (s : State) (r : Relation) : State :=
  { persist p s s.holders r with
    remoteStatus := r, failed := false,
    remotePending := r == .pending }

/-- Apply a reply to a live current call or a superseded call.
1. Only the current `.live` `.start` attempt can update holder status via `fanout`; echoed
   `topic` must match `p.topic` (otherwise `.protocolError`).
2. Superseded `.start` replies NEVER update holder status. Under `!p.orderedPeer` (v4), a
   first attributable echoed-topic `SUBSCRIBED` reply triggers Repair 2 (withdraw after
   confirmed stop when no holders remain) or Repair 3 (re-assert stronger demand when weaker).
3. Positive `.confirmed` on a superseded `.stop` under `!p.orderedPeer` (v4) triggers Repair 1
   (re-assert coverage while holders remain). -/
def reply (p : Policy) (s : State) (id : Nat) (result : Reply) : State :=
  match s.calls.find? (·.id == id) with
  | some c =>
    if s.now > c.due || (c.phase != .live && c.phase != .superseded) then s
    else
      let t := { s with calls := s.calls.filter (·.id != id) }
      if c.kind == .stop then
        let u := { t with
          unresolved := s.unresolved || result != .confirmed
          lastStopConfirmed := if result == .confirmed && c.phase == .live then true
            else s.lastStopConfirmed }
        -- Repair 1 (`req~usubscription-v4-remote-stale-stop-repair~2`)
        if c.phase == .superseded && result == .confirmed && !p.orderedPeer &&
            p.version == .v4 && !u.holders.isEmpty then
          issue p u .start (aggregate p u.holders)
        else u
      else if c.phase != .live || c.episode != s.episode || s.holders.isEmpty then t
      else
        let bad := { t with failed := false, log := t.log ++ [.protocolError] }
        match (if s.rejected.contains id then Reply.failure else result) with
        | .success field echoed =>
          if echoed != some p.topic then bad
          else (decode p.version field).elim bad (fanout p t)
        | .failure => { t with failed := true }
        | _ => bad
  | none =>
    -- Check superseded starts for v4 unordered-peer Repairs 2 & 3
    match s.supersededStarts.find? (·.id == id) with
    | none => s
    | some c =>
      if s.now > c.due || s.answeredSuperseded.contains id then s
      else
        let t := { s with answeredSuperseded := id :: s.answeredSuperseded }
        if p.orderedPeer || p.version != .v4 || s.rejected.contains id then t
        else match result with
          | .success field echoed =>
            if echoed != some p.topic then t
            else match decode .v4 field with
              | some .active =>
                if s.holders.isEmpty && s.lastStopConfirmed then
                  -- Repair 2 (`req~usubscription-v4-remote-stale-start-repair~2`)
                  issue p t .stop {}
                else if !s.holders.isEmpty && !covers c.options (aggregate p s.holders) then
                  -- Repair 3 (`req~usubscription-v4-remote-stale-weaker-start-repair~1`)
                  issue p t .start (aggregate p s.holders)
                else t
              | _ => t
          | _ => t

/-- A timeout only ends the wire attempt, with no synchronous resend. -/
def timeout (now id : Nat) (c : Call) : Call :=
  if c.id == id && c.phase == .live && now > c.due then { c with phase := .timedOut }
  else c

/-- Check current need at the actual retry point (superseded calls never retry). -/
def required (s : State) (c : Call) : Bool :=
  if c.kind == .start then c.phase != .superseded && c.episode == s.episode && !s.holders.isEmpty
  else c.phase != .superseded && s.holders.isEmpty

/-- A retry replaces just this expired current attempt, preserving independent subscriptions. -/
def retry (p : Policy) (s : State) (id : Nat) : State :=
  match s.calls.find? (·.id == id) with
  | none => s
  | some c =>
    if c.phase == .queued && required s c then
      let o := if c.kind == .start then aggregate p s.holders else c.options
      issue p { s with calls := s.calls.filter (·.id != id) } c.kind o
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

/-- V3 FetchSubscriptions selector: a oneof of an exact topic or a subscriber. -/
inductive V3Selector where
  /-- Exact, wildcard-free topic. -/
  | topic (u : Uri)
  /-- Exact authenticated subscriber identity. -/
  | subscriber (client : Nat)
  deriving DecidableEq, Repr

/-- V4 FetchSubscriptions filter: independent optional topic pattern and subscriber. -/
structure V4Filter where
  /-- Optional topic pattern, admitted directionally (pattern accepts the tracked topic). -/
  topic : Option Uri := none
  /-- Optional exact authenticated subscriber identity. -/
  subscriber : Option Nat := none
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
  | .v4 f, .v4 =>
    if f.topic.all (·.valid) then
      some (f.topic.all (·.accepts p.topic) && f.subscriber.all (· == h.client))
    else none
  | _, _ => none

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
  /-- Versioned FetchSubscriptions request. -/
  | query (q : Query)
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
`peerSeq`). -/
def reset (p : Policy) (s : State) : State :=
  let events := s.holders.flatMap fun h => notices p s ⟨p.topic, h.visible, .off⟩ false true
  { next := s.next, now := s.now, episode := s.episode + 1, peer := s.peer,
    transit := s.transit, seq := s.seq, peerSeq := s.peerSeq,
    log := s.log ++ [.cleared] ++ events ++ [.ok] }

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
    if p.version == .v4 && s.failed && !s.holders.isEmpty then
      issue p s .start (aggregate p s.holders) else s
  | .watch id =>
    if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
    else { s with observers := s.observers.insert id }
  | .unwatch id =>
    if !validTopic p.version p.topic then { s with log := s.log ++ [.error .invalidArgument] }
    else { s with observers := s.observers.erase id }
  | .query q =>
    let valid := (q.select p { client := 0 }).isSome
    let rows := s.holders.filter fun h => (q.select p h).getD false
    let xs := rows.map fun h => Change.mk p.topic h.visible s.status
    { s with log := s.log ++ [if valid then .fetched xs else .error .invalidArgument] }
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
