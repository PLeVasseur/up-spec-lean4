import UPProtocol.Spec.Transport.SomeIp

/-!
# SOME/IP scoped attempts, exclusion and offer lifetimes

## Main definitions

`Cache`, `live`, `attemptsFor`, `prepare`, `activate`, `settle`, `forward`, `restart`.

## Main theorems

See `UPProtocol.Thm.Transport.SomeIp` for proofs of the following results.
`live_keys_unique`, `strict_candidate`, `retry_claims`, `cycle_counterexample`,
`restart_loses_open_entries`, `restart_fences_associations`, `assign_full_refused`,
`refused_transfer_not_release`, `prepare_row1_first`, `commstatus_defaults`,
`commstatus_defaults_all`.

## up-spec References

* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-boundary-missing-refused~1`
  * `dsn~up-transport-someip-restart-open-entries-lost~3`
  * `dsn~up-transport-someip-restart-bound-d-released-at-restart~2`
  * `dsn~up-transport-someip-restart-bound-d-key-exclusion~2`
  * `dsn~up-transport-someip-restart-bound-d-resume-coverage~2`
  * `dsn~up-transport-someip-restart-exclusion~1`
  * `dsn~up-transport-someip-exclusion-after-release~2`
  * `dsn~up-transport-someip-session-candidate-order~1`
  * `dsn~up-transport-someip-candidate-settlement~2`
  * `dsn~up-transport-someip-candidate-no-second-request~1`
  * `dsn~up-transport-someip-candidate-late-outcome-use~1`
  * `dsn~up-transport-someip-candidate-late-outcome-settles~1`
  * `dsn~up-transport-someip-candidate-next-follows~1`
  * `dsn~up-transport-someip-restart-next-candidate-surviving~1`
  * `dsn~up-transport-someip-live-uniqueness~1`
  * `dsn~up-transport-someip-restart-cycle-reset~1`
* `up-l1/bindings/someip/service-translation-send.adoc`
  * `req~up-transport-someip-route-declarations-complete~1`
  * `req~up-transport-someip-route-unadmitted-encoding-refused~1`
  * `req~up-transport-someip-route-unadmitted-encoding-refusal-named~1`
* `up-l1/bindings/someip/service-translation-delivery.adoc`
  * `req~up-transport-someip-rpc-scope-delivery-required~1`
  * `req~up-transport-someip-rpc-scope-delivery-refusal-named~1`
* `up-l1/bindings/someip/entry-lifecycle-rules.adoc`
  * `dsn~up-transport-someip-entry-lifecycles~3`
  * `dsn~up-transport-someip-entry-preparation-private~1`
  * `dsn~up-transport-someip-prepared-record-not-matchable~1`
  * `dsn~up-transport-someip-prepared-record-no-deadline~1`
  * `dsn~up-transport-someip-entry-active-at-handover~1`
  * `dsn~up-transport-someip-late-handover-expires-at-once~1`
  * `dsn~up-transport-someip-pre-exposure-refusal-no-entry~1`
  * `dsn~up-transport-someip-prepared-drop-no-release~1`
  * `dsn~up-transport-someip-prepared-drop-no-exclusion~1`
* `up-l1/bindings/someip/forward-entry-lifecycle.adoc`
  * `dsn~up-transport-someip-fw2-entry-open~1`
  * `dsn~up-transport-someip-fw4-entry-open~1`
  * `dsn~up-transport-someip-fw4-caller-retry-permitted~1`
  * `dsn~up-transport-someip-connection-loss-policy~1`
  * `dsn~up-transport-someip-reconnection-claim-permitted~1`
* `up-l1/bindings/someip/reverse-entry-lifecycle.adoc`
  * `dsn~up-transport-someip-rv8-entry-reopened~1`
* `up-l1/bindings/someip/caller-results-and-notifications.adoc`
  * `dsn~up-transport-someip-results~4`
* `up-l1/bindings/someip/message-type-and-status.adoc`
  * `dsn~up-transport-someip-commstatus-mapping~3`
-/

namespace UPProtocol.Transport.SomeIp

/-- Transfer evidence comes from the delivery mechanism's documented contract. -/
inductive Transfer where
  /-- Mechanism accepted the message. -/
  | accepted
  /-- Refusal before exposure. -/
  | refused
  /-- Failure with uncertain exposure. -/
  | indeterminate
  deriving DecidableEq

/-- The selected stack reports Unavailable for either kind of failure (caller row 8). -/
def Transfer.code (outcome : Transfer) : UCode :=
  if outcome == .accepted then .ok else .unavailable

/-- A forward scope includes a connection only under answer affinity. -/
structure Scope where
  /-- Agreed Client ID. -/
  client : UInt16
  /-- Destination endpoint. -/
  server : Endpoint
  /-- Association only for affinity-bound scopes. -/
  connection : Option Nat
  deriving DecidableEq

/-- The received-key interval uses both endpoints, the complete wire RequestID, and (under
answer affinity) the server-side association identity. -/
structure Received where
  /-- Remote client endpoint. -/
  remote : Endpoint
  /-- Local service endpoint. -/
  server : Endpoint
  /-- Received Client ID. -/
  client : UInt16
  /-- Received Session ID. -/
  session : UInt16
  /-- Association only for affinity-bound scopes. -/
  connection : Option Nat := none
  deriving DecidableEq

/-- Forward and reverse keys are disjoint even when all IDs happen to agree. -/
inductive Key where
  /-- Scope and assigned Session ID. -/
  | outgoing (scope : Scope) (session : UInt16)
  /-- Complete received request key. -/
  | incoming (received : Received)
  deriving DecidableEq

/-- Connection-neutral scopes continue under cycle and bound D. -/
def scope (c : Contract) (ctx : Context) (client : UInt16) : Scope :=
  ⟨client,ctx.server,if c.reuse == .association then ctx.association else none⟩

/-- Private reservations have no deadline and cannot match answers. -/
structure Draft where
  /-- Direction-specific correlation key. -/
  key : Key
  /-- Attempt identity independent of message UUID. -/
  tenure : Nat
  /-- Original or reconstructed valid request. -/
  request : Message
  /-- Exact request header and body. -/
  wire : Wire
  /-- Original connection, even if it does not participate in key equality. -/
  connection : Option Nat
  /-- Contract under which this attempt was prepared. Its answer slots and status
  policy govern every later claim; an alternate contract cannot claim this tenure. -/
  contract : Contract
  deriving DecidableEq

/-- Reopened reverse entries remember that an earlier answer already claimed them. -/
inductive Phase where
  /-- Activated request with exposure knowledge. -/
  | transferring (exposed : Bool)
  /-- Unclaimed settled request. -/
  | openCall
  /-- RV8 returned the entry to service. -/
  | reopened
  /-- Retained FW5 answer. -/
  | forwardOffer (answer : Message)
  /-- RV5 transfer awaiting outcome. -/
  | reverseOffer (answer : Wire)
  deriving DecidableEq

/-- The deadline belongs to the original request, including while an offer is pending. -/
structure Entry where
  /-- Reserved identity and message pair. -/
  draft : Draft
  /-- Immutable Unix millisecond deadline. -/
  deadline : Nat
  /-- Transfer and claim status. -/
  phase : Phase
  deriving DecidableEq

/-- Only an on-time active transfer or open entry can be claimed. -/
def matchable (e : Entry) (now : Nat) : Bool :=
  isWithinDeadline now e.deadline && match e.phase with
    | .transferring _ | .openCall | .reopened => true
    | _ => false

/-- One counter update per classified event, separate from diagnostic return codes. -/
inductive Count where
  /-- Unit failed framing. -/
  | framing
  /-- Invalid protocol version. -/
  | badProtocol
  /-- Unsupported or failed segmentation. -/
  | unsupportedSegment
  /-- Unrecognized type. -/
  | unknownType
  /-- One-way request rejected. -/
  | noReturn
  /-- Nonzero REQUEST code. -/
  | returnCode
  /-- Zero request session. -/
  | session
  /-- Reserved method value. -/
  | range
  /-- Undeclared service. -/
  | service
  /-- Missing client agreement. -/
  | identity
  /-- Inadmissible request body. -/
  | body
  /-- Duplicate live received key. -/
  | repeated
  /-- No free cache entry. -/
  | capacity
  /-- RV3 transfer refused. -/
  | requestNotDelivered
  /-- RV6 or RV11 caller refusal. -/
  | responseRefused
  /-- FW6 identity mismatch. -/
  | mismatched
  /-- FW12 has no open entry. -/
  | unmatched
  /-- Invalid answer pair or slot. -/
  | answerRefused
  /-- Accepted reserved return code. -/
  | unlisted
  /-- Indeterminate FW9 offer. -/
  | uncertain
  /-- FW10 expired retained answer. -/
  | answerNotDelivered
  /-- Generated wire offer failed. -/
  | generatedFailed
  /-- Generated timeout offer failed. -/
  | timeoutFailed
  /-- RV10 unanswered request. -/
  | expired
  /-- Inbound event rejected. -/
  | eventRefused
  /-- Event offer failed. -/
  | eventNotDelivered
  /-- Admitted subscription NACK. -/
  | declined
  deriving DecidableEq

/-- State changes indexed by key. A tombstone represents release or withdrawal. -/
abbrev Journal := List (Key × Option Entry)

/-- Materialize one live occurrence per key, respecting the newest tombstone. -/
def live : Journal → List (Key × Entry)
  | [] => []
  | (k,v) :: xs =>
    let rest := (live xs).filter (·.1 != k)
    match v with
    | none => rest
    | some e => (k,e) :: rest

/-- Immutable attempt IDs survive restart. Assignment outlives a reentrant release. -/
structure Cache where
  /-- Maximum reserved plus live entries. -/
  capacity : Nat := 4
  /-- Private reservations without deadlines. -/
  pending : List Draft := []
  /-- Forward candidates awaiting settlement. -/
  assignments : List Draft := []
  /-- Newest-first changes and withdrawals. -/
  journal : Journal := []
  /-- Last used session by scope. -/
  cursor : List (Scope × UInt16) := []
  /-- Actual releases with their own boundary, even if a later contract changes policy. -/
  releases : List (Key × Nat × Boundary) := []
  /-- Deployment-wide holds or exclusions. -/
  wider : List Key := []
  /-- Inclusive restart deadlines for affected scopes. Every outstanding hold applies. -/
  quarantine : List (Scope × Nat) := []
  /-- Ended associations. -/
  lost : List Nat := []
  /-- Live-association registry, kept independently of request success: every
  association that carried an attempt, including one later refused before exposure, and every
  idle association registered through `connect`. -/
  associations : List Nat := []
  /-- Next attempt or UUID nonce index. -/
  next : Nat := 0
  /-- Classified events in reverse order. -/
  counts : List Count := []
  /-- One-shot wire reply offers. -/
  generatedOffers : List Wire := []
  /-- Generated but not yet offered FW11 responses, indexed by attempt. -/
  due : List (Nat × Message) := []
  /-- Terminal offer outcomes, recorded once on the actual delivery path. -/
  outcomes : List (Nat × Transfer) := []
  /-- One-shot FW11 response offers. -/
  timeouts : List Message := []
  /-- Scheduled next FW8 re-offer timestamps (Unix ms) for retained forward answers,
  indexed by tenure (`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`). -/
  reoffers : List (Nat × Nat) := []
  /-- Last active logical event session per configured stream domain, separate from RPC. -/
  eventCursors : List (Nat × UInt16) := []
  deriving DecidableEq

/-- Documented FW8 re-offer schedule: a positive retry interval governing when a claimed forward
answer is re-offered until FW7/FW9/FW10 (`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`). -/
structure OfferSchedule where
  /-- Milliseconds between consecutive FW8 re-offer attempts (normalized to at least `1`). -/
  interval : Nat := 10
  deriving DecidableEq

/-- Acceptance chooses exactly one mechanism, including in dual-mode deployments. -/
inductive Mechanism where
  /-- Commit every matching invocation. -/
  | push
  /-- Retain in a bounded pull store. -/
  | pull
  /-- Send on a documented UTransport leg. -/
  | leg (outcome : Transfer)
  deriving DecidableEq

/-- The translator's committed callback set and retained pull FIFO share Classic matching. -/
structure Service where
  /-- Attempt and count history. -/
  cache : Cache := {}
  /-- Listener commitments and pull store. -/
  classic : Classic.Service
  /-- Documented acceptance mechanism. -/
  mechanism : Mechanism
  /-- Local pull or callback capacity. -/
  bound : Nat
  /-- Fixed positive FW8 re-offer interval for retained forward answers. -/
  offerSchedule : OfferSchedule := {}
  /-- Optional selection of the example C1/C2 policy with its current target-use records. -/
  selector : Option SdSelector := none
  /-- Uniquely attributed selector results, newest first. The flag distinguishes Ack from Nack. -/
  sdApplied : List (SdAttempt × Bool) := []
  /-- Late Ack decisions for the selected policy, newest first. -/
  lateAcks : List SdLateAckOutcome := []
  deriving DecidableEq

/-- Check the selected acceptance mechanism against the actual advertised scope. -/
def setupError (c : Contract) (s : Service) : Option SetupError :=
  (checkContract c).orElse fun _ =>
    let cfg := s.classic.config
    let usable := match s.mechanism with
      | .push => cfg.push
      | .pull => cfg.pull
      | .leg _ => cfg.push || cfg.pull
    if usable then none else some (.delivery c.address)

/-- Each declared forwarding leg carries its own promises and finite encoding set. -/
structure ForwardRoute where
  /-- Address and deployment leg identifier. -/
  id : RouteId
  /-- Payload encodings left unrestricted. -/
  opaqueForward : Bool
  /-- Promises to preserve an attribute lost in this direction. -/
  endToEnd : Bool
  /-- Encoding identifiers named by this leg. -/
  encodings : List Nat
  deriving DecidableEq

/-- Complete forwarding inventory onto one fixed contract and separate deployment allowlist. -/
structure Declared where
  /-- Every leg must target the deployed address and pass individually. -/
  routes : List ForwardRoute
  /-- Deployment allowlist covering all service slots. -/
  encodings : List Nat
  deriving DecidableEq

/-- Fixed encodings in the actual slots. Events have no response or modelled failure slot. -/
def slotEncodings (c : Contract) : List Nat :=
  let replies := if c.kind == .request then c.success :: c.failure.toList else []
  (c.input :: replies).filterMap (·.encoding)

/-- One route can restrict the service image further but cannot enlarge it. -/
def routeError (c : Contract) (r : ForwardRoute) : Option SetupError :=
  if r.id.scope != c.address then some (.invalidRoute r.id)
  else (promiseError r.id r.opaqueForward r.endToEnd).orElse fun _ =>
    (r.encodings.find? fun n => !(slotEncodings c).contains n).map (.encoding r.id)

/-- Visit every leg, including later legs on the same method. Refuse duplicate names. -/
def routesError (c : Contract) : List ForwardRoute → Option SetupError
  | [] => none
  | r :: rs =>
    (routeError c r).orElse fun _ =>
      if rs.any (·.id == r.id) then some (.invalidRoute r.id)
      else routesError c rs

/-- Validate the contract and nonempty inventory before the independent slot allowlist. -/
def declarationError (c : Contract) (d : Declared) : Option SetupError :=
  (checkContract c).orElse fun _ =>
    if d.routes.isEmpty then some (.route c.address)
    else (routesError c d.routes).orElse fun _ =>
      ((slotEncodings c).find? fun n => !d.encodings.contains n).map (.slotEncoding c.address)

/-- Bind the exact service to the checked deployment before any request is assigned. -/
structure Deployment where
  /-- Declared agreement. -/
  contract : Contract
  /-- Actual delivery configuration and state. -/
  service : Service
  /-- Declared promises, routes and encodings. -/
  declared : Declared
  /-- No missing scope, method, boundary or mapping. -/
  checked : setupError contract service = none
  /-- Promises, route inventory and encodings are consistent with the contract. -/
  admitted : declarationError contract declared = none

/-- Setup failures name the affected scope independently of invocation statuses. Declaration
errors, including explicit promises, are checked first. -/
def deploy (c : Contract) (s : Service) (d : Declared) : Except SetupError Deployment :=
  match a : declarationError c d with
  | some why => .error why
  | none =>
    match e : setupError c s with
    | some why => .error why
    | none => .ok ⟨c,s,d,e,a⟩

/-- Increment one classified event without changing any attempt. -/
def count (s : Cache) (why : Count) : Cache := { s with counts := why :: s.counts }

/-- Authoritative record lookup by scoped wire key, never by forward UUID alone. -/
def find (s : Cache) (k : Key) : Option Entry := (live s.journal).lookup k

/-- A UUID may select several distinct forward attempts. -/
def attemptsFor (s : Cache) (id : Id) : List Key :=
  (live s.journal).filterMap fun (k,e) => match k with
    | .outgoing .. => if e.draft.request.id == id then some k else none
    | _ => none

/-- Lookup by private tenure prevents old outcomes from targeting a reused key. -/
def byTenure (s : Cache) (n : Nat) : Option Entry :=
  ((live s.journal).find? (fun x => x.2.draft.tenure == n)).map Prod.snd

/-- Append one immutable version. -/
def store (s : Cache) (e : Entry) : Cache :=
  { s with journal := (e.draft.key,some e) :: s.journal }

/-- A withdrawal is distinct from a release and starts no exclusion. -/
def withdraw (s : Cache) (k : Key) : Cache := { s with journal := (k,none) :: s.journal }

/-- Schedule or advance the next FW8 re-offer timestamp for tenure `tenure`. -/
def scheduleReoffer (s : Cache) (tenure nextAt : Nat) : Cache :=
  { s with reoffers := (tenure, nextAt) :: s.reoffers.filter (·.1 != tenure) }

/-- Clear any scheduled FW8 re-offer timestamp for tenure `tenure`. -/
def clearReoffer (s : Cache) (tenure : Nat) : Cache :=
  { s with reoffers := s.reoffers.filter (·.1 != tenure) }

/-- Only an existing tenure can release capacity or start exclusion; any scheduled FW8 re-offer
for that tenure is cleared on release. -/
def release (s : Cache) (tenure now : Nat) : Cache :=
  match byTenure s tenure with
  | none => clearReoffer s tenure
  | some e =>
    let k := e.draft.key
    { withdraw s k with
      releases := (k,now,e.draft.contract.reuse) :: s.releases
      reoffers := s.reoffers.filter (·.1 != tenure) }

/-- Session zero is skipped at initialization and wrap. -/
def successor (n : UInt16) : UInt16 := if n == 65535 then 1 else n + 1

/-- The previous settled assignment, not the last live entry, determines the next session. -/
def candidate (s : Cache) (sc : Scope) : UInt16 := successor ((s.cursor.lookup sc).getD 0)

/-- Inclusive exclusion is measured from release. Cycle has no extra waiting period. -/
def excluded (boundary : Boundary) (now released : Nat) : Bool :=
  match boundary with
  | .cycle => false
  | .missing | .association => true
  | .bound delay => now ≤ released + delay

/-- Restart quarantine applies to every candidate in a damaged forward scope. -/
def quarantined (s : Cache) (k : Key) (now : Nat) : Bool :=
  match k with
  | .outgoing sc _ => s.quarantine.any fun q => q.1 == sc && now ≤ q.2
  | .incoming _ => false

/-- Row 6 uses the original release policy even if the caller supplies a different one.
Private reservations consume capacity but hold no live key before activation. -/
def row6Blocked (_c : Contract) (s : Cache) (k : Key) (now : Nat) : Bool :=
  s.wider.contains k || (find s k).isSome || quarantined s k now ||
    s.releases.any fun (key,t,b) => key == k && excluded b now t

/-- Candidate still assigned to an unsettled transfer (session rule 6). -/
def assignedUnsettled (s : Cache) (k : Key) : Bool :=
  s.assignments.any (·.key == k)

/-- Private preparation and unsettled assignment both serialize reuse, after peer checks. -/
def reserved (s : Cache) (k : Key) : Bool :=
  assignedUnsettled s k || s.pending.any (·.key == k)

/-- Live, prepared, unsettled and deployment-wide holds all prevent assignment. -/
def blocked (c : Contract) (s : Cache) (k : Key) (now : Nat) : Bool :=
  row6Blocked c s k now || reserved s k

/-- The stock translator's row 2 uses an authenticated allowlist when available. -/
structure Runtime where
  /-- Current Unix time in milliseconds. -/
  now : Nat
  /-- Transport endpoints and connection context. -/
  ctx : Context
  /-- Known source authorization, if determinable. -/
  authorities : Option (List String) := none
  /-- Required peer is available. -/
  offered : Bool := true
  /-- Known closed client associations. A stored remote endpoint known unreachable also
  establishes absence, including on connected traffic. Delayed knowledge alone does not
  (`dsn~up-transport-someip-result-row7-unavailable~3`). -/
  closedClients : List Nat := []
  deriving DecidableEq

/-- Determinable authority violations precede lookup and mapping. -/
def forbidden (r : Runtime) (m : Message) : Bool :=
  r.authorities.any fun names => !names.contains m.source.authority

/-- Cache pressure includes private preparations. -/
def full (s : Cache) : Bool := s.capacity ≤ s.pending.length + (live s.journal).length

/-- Session assignment after validating mapping, authority and TTL. Row 6 covers cache full
and held/excluded candidates; row 7 checks peer availability before assignment-only
serialization prevents double assignment. -/
def assign (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (client : Client) (ids : Image) : Except UCode (Draft × Cache) := do
  let sc := scope c r.ctx client.id
  let session := candidate s sc
  let k := Key.outgoing sc session
  if full s || row6Blocked c s k r.now then throw .resourceExhausted
  if !r.offered || (c.reuse == .association && sc.connection.isNone) ||
      r.ctx.association.any s.lost.contains then throw .unavailable
  if reserved s k then throw .resourceExhausted
  let w : Wire := { service := ids.service, resource := ids.resource, major := ids.major
                    kind := 0, client := client.id, session, body := m.bytes
                    length := UInt32.ofNat (8 + m.bytes.length) }
  let d : Draft := ⟨k,s.next,m,w,r.ctx.association,c⟩
  return (d,{ s with pending := d :: s.pending, assignments := d :: s.assignments
                     next := s.next + 1
                     associations := r.ctx.association.toList ++ s.associations })

/-- Caller rows 1–7 for a new request. No row can skip a held candidate. -/
def prepare (d : Deployment) (r : Runtime) (m : Message) :
    Except UCode (Draft × Cache) := do
  let c := d.contract
  let s := d.service.cache
  if !m.valid || m.kind != .request then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some client := c.clients.find? (·.uri == m.source) | throw .outOfRange
  let some ids := image c | throw .outOfRange
  if c.kind != .request || c.server != r.ctx.server ||
      m.sink != some c.address || !c.input.accepts m ||
      (!c.lossDeclared && (m.token.isSome || m.permission.isSome)) ||
      (!c.segment && m.bytes.length > c.maxBody) || m.bytes.length + 8 ≥ 2^32 then
    throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  assign c s r m client ids

/-- Activate only a real pending attempt, deriving its immutable Unix deadline. -/
def activate (s : Cache) (tenure : Nat) (exposed := false) : Cache :=
  match s.pending.find? (·.tenure == tenure) with
  | none => s
  | some d =>
    let m := d.request
    let e : Entry := ⟨d,m.id.unix + m.ttl.getD 0,.transferring exposed⟩
    store { s with pending := s.pending.erase d } e

/-- One wire reply offer. Its failure is counted even when expiry has its own count. -/
def offerGenerated (s : Cache) (w : Wire) (result : Transfer) : Cache :=
  let t := { s with generatedOffers := w :: s.generatedOffers }
  if result == .accepted then t else count t .generatedFailed

/-- Reconstructed and timeout responses swap addresses and preserve priority and TTL. -/
def reply (q : Message) (id : Id) (status : UCode) : Message :=
  { id, status := some (statusOfCode status), kind := .response, requestId := some q.id
    source := q.sink.getD q.source, sink := some q.source, priority := q.priority, ttl := q.ttl }

/-- Mint only representable, distinct response IDs. The nonce source is monotonic. -/
def freshId (s : Cache) (now : Nat) (avoid : Id) : Option Id := do
  let id ← makeId now (2 * s.next)
  if id == avoid then makeId now (2 * s.next + 1) else some id

/-- Open expiry performs FW11 or RV10 exactly once, using the contract captured on the
entry (`e.draft.contract`) rather than an external argument. -/
def timeout (_c : Contract) (s : Cache) (e : Entry) (now : Nat) (result : Transfer) : Cache :=
  let a := release s e.draft.tenure now
  match e.draft.key with
  | .incoming _ =>
    let b := count a .expired
    match e.draft.contract.expiry with
    | none => b
    | some code => offerGenerated b (generated e.draft.wire code) result
  | .outgoing .. =>
    match freshId s now e.draft.request.id with
    | none => count a .timeoutFailed
    | some id =>
      let m := reply e.draft.request id .deadlineExceeded
      { a with due := (e.draft.tenure,m) :: a.due, next := s.next + 1 }

/-- Unknown exposure waits for settlement. Reverse offers wait even after expiry. -/
def expire (c : Contract) (s : Cache) (n now : Nat) (result := Transfer.accepted) : Cache :=
  match byTenure s n with
  | none => s
  | some e =>
    if now ≤ e.deadline then s
    else match e.phase with
      | .transferring false | .reverseOffer _ => s
      | .forwardOffer _ => count (release s n now) .answerNotDelivered
      | _ => timeout c s e now result

/-- Refusal preserves the cursor. Late settlement never reopens an entry. -/
def settleCursor (s : Cache) (n : Nat) (result : Transfer) : Cache :=
  match s.assignments.find? (·.tenure == n) with
  | none => s
  | some d =>
    let a := { s with assignments := s.assignments.erase d }
    match d.key with
    | .outgoing sc k =>
      if result == .refused then a else { a with cursor := (sc,k) :: a.cursor }
    | _ => a

/-- Drop a refused private transfer without activating it or touching the live journal.
An incoming refusal still counts the failed delivery. -/
def dropPrivate (s : Cache) (n : Nat) : Cache :=
  match s.pending.find? (·.tenure == n) with
  | none => s
  | some d =>
    let a := { s with pending := s.pending.erase d }
    match d.key with
    | .outgoing .. => a
    | .incoming _ => count a .requestNotDelivered

/-- A synchronous or reentrant outcome settles the correct tenure in either direction. A late
accepted settlement may expire immediately. The generated RV10 offer then has its own,
separately supplied outcome `generated`, never assumed accepted. A still-private draft whose
scope a restart has quarantined (`quarantined`, from `lostBounds`) never activates while the
quarantine lasts: the scope sends no new request then, so the draft is dropped as refused, its
cursor is kept, and the call reports `Unavailable`
(`dsn~up-transport-someip-restart-bound-d-resume-coverage~2`,
`dsn~up-transport-someip-restart-exclusion~1`). -/
def settle (c : Contract) (s : Cache) (n now : Nat) (result generated : Transfer) :
    UCode × Cache :=
  if (s.pending.find? (·.tenure == n)).any (fun d => quarantined s d.key now) then
    (.unavailable, settleCursor (dropPrivate s n) n .refused)
  else
  let prepared := if result == .refused then dropPrivate s n else activate s n
  let a := settleCursor prepared n result
  let next := match byTenure a n with
    | some e => match e.phase with
      | .transferring _ =>
        if result == .refused then
          let b := withdraw a e.draft.key
          match e.draft.key with
          | .incoming _ => count b .requestNotDelivered
          | _ => b
        else expire c (store a { e with phase := .openCall }) n now generated
      | _ => a
    | none => a
  (result.code,next)

/-- Register a live association, including one that never carries a successful request. -/
def connect (s : Cache) (connection : Nat) : Cache :=
  { s with associations := connection :: s.associations }

/-- A surviving association cannot be reused after a loss of state. -/
def lose (s : Cache) (connection : Nat) : Cache := { s with lost := connection :: s.lost }

/-- Only lost live entries, including claims, leave a gap in bound-D coverage. A private
preparation has never held the key. A prior release keeps its actual timestamp. -/
def lostBounds (s : Cache) (now : Nat) : List (Scope × Nat) :=
  (live s.journal).map (·.2.draft) |>.filterMap fun d =>
    match d.key, d.contract.reuse with
    | .outgoing sc _, .bound delay => some (sc,now + delay)
    | _, _ => none

/-- Restart loses live entries and ends old associations. Only continuing forward assignments
can still settle. A draft still private retains its slot and activation data. An assignment
whose draft has already activated carries no authority to restore a lost or released entry. -/
def restart (_c : Contract) (s : Cache) (now : Nat) (keepSequence : Bool) : Cache :=
  let keys := (s.pending ++ s.assignments).map Draft.key ++ (live s.journal).map Prod.fst ++
    s.releases.map Prod.fst ++ s.cursor.map (fun x => Key.outgoing x.1 x.2)
  let closed := keys.filterMap fun k => match k with
    | .outgoing sc _ => sc.connection
    | .incoming rk => rk.connection
  let assignments := s.assignments.filter (·.contract.reuse != .association)
  let cursor := s.cursor.filter fun (sc,_) =>
    sc.connection.isNone && (keepSequence || assignedUnsettled s (.outgoing sc (candidate s sc)))
  { s with cursor, assignments
           pending := s.pending.filter assignments.contains
           journal := [], reoffers := []
           quarantine := lostBounds s now ++ s.quarantine
           lost := closed ++ s.associations ++ s.lost }

/-- `eligibleAt` keeps the original inclusive deadline across loss of a TCP connection. -/
def eligibleAt (now deadline : Nat) : Bool := now ≤ deadline

/-- Parse and claim a complete answer against its activated scoped key. Matchability and
connection eligibility are checked before contract or identity mismatch (FW12). -/
def forward (c : Contract) (s : Cache) (r : Runtime) (w : Wire) : Cache :=
  let sc := scope c r.ctx w.client
  let k := Key.outgoing sc w.session
  match find s k with
  | none => count s .unmatched
  | some e =>
    let q := e.draft.request
    let original := e.draft.wire
    let ended := e.draft.contract.reuse == .association &&
      e.draft.connection.any s.lost.contains
    if !matchable e r.now || ended then
      count s .unmatched
    else if e.draft.contract != c || w.service != original.service ||
        w.resource != original.resource || w.major != original.major then
      count s .mismatched
    else match answerSlot e.draft.contract w, freshId s r.now q.id with
      | some (encoding,payload), some id =>
        let m := { reply q id (decodeCode e.draft.contract w.code) with encoding, payload }
        let a := store { s with next := s.next + 1 } { e with phase := .forwardOffer m }
        if unlisted w.code then count a .unlisted else a
      | _, _ => count s .answerRefused

/-- FW7–10 and RV7–10. A failed, still-retryable forward offer retains the exact answer. A
refused reverse offer past its deadline reopens and expires immediately; the generated RV10
offer then records its own outcome `generated` exactly once. A forward offer that ends past its
deadline takes the FW10 expiry and counts `answerNotDelivered`, so its code is
`DeadlineExceeded`, never the offer outcome's `Ok`. -/
def endOffer (c : Contract) (s : Cache) (n now : Nat) (result generated : Transfer) :
    UCode × Cache :=
  let late := (byTenure s n).any fun e =>
    (match e.phase with | .forwardOffer _ => true | _ => false) && decide (now > e.deadline)
  let next := match byTenure s n with
    | none => s
    | some e => match e.phase with
      | .forwardOffer _ =>
        if now > e.deadline then expire c s n now
        else match result with
          | .accepted => release s n now
          | .refused => s
          | .indeterminate => count (release s n now) .uncertain
      | .reverseOffer _ =>
        if result == .refused then
          expire c (store s { e with phase := .reopened }) n now generated
        else release s n now
      | _ => s
  (if late then .deadlineExceeded else result.code,next)

end UPProtocol.Transport.SomeIp

namespace UPProtocol.Transport.SomeIp.Direct

/-- The stock stack assigns SessionID too late for pre-send correlation. -/
inductive Backend where
  /-- External cursor. -/
  | libvsomeip3
  /-- Exclusive socket and cursor ownership. -/
  | direct
  deriving DecidableEq

/-- RPC capability is independent of the availability of server and event paths. -/
def supports_client_rpc (stack : Backend) : Bool := stack == .direct

/-- Local evidence for service and event dispatch. Group identity includes the peer. -/
structure Ready where
  /-- Runtime has registered. -/
  registered : Bool
  /-- Offered service versions. -/
  available : List (Endpoint × UInt16 × UInt16 × UInt8)
  /-- Acknowledged event groups. -/
  groups : List SdTarget
  deriving DecidableEq

/-- An event requires its exact subscription in addition to the service offer. -/
def readyFor (s : Ready) (target : SdTarget) (event : Bool) : Bool :=
  s.registered && s.available.contains
    (target.peer, target.service, target.instanceId, target.major) &&
    (!event || s.groups.contains target)

/-- Preserve every attributable attempt until the inclusive duplicate bound elapses. -/
structure History where
  /-- Attempts and inclusive retention deadlines. -/
  rows : List (SdAttempt × Nat)
  /-- Attempt IDs already handled. -/
  resolved : List Nat
  /-- Monotone identity, independent of the four-bit counter. -/
  next : Nat
  /-- Original members no longer reserving a selector while siblings remain attributable. -/
  retired : List SdAttempt := []
  deriving DecidableEq

/-- Reclaim a selector independently of its request. An unresolved retired member
cannot be acknowledged later. Keep its identity, expiration and outcome until the last
sibling leaves the duplicate window. A new occurrence uses a fresh attempt ID. -/
def compactSelectors (s : History) (now : Nat) : History :=
  let rows := s.rows.filter (fun a => now ≤ a.2)
  let needed := fun (a : SdAttempt) => rows.any (·.1.requestId == a.requestId)
  let old := (s.rows.filter (fun a => a.2 < now)).map Prod.fst ++ s.retired
  let retired := old.filter needed
  let ids := (rows.map (·.1.attemptId)) ++ retired.map SdAttempt.attemptId
  {s with rows, retired, resolved := s.resolved.filter ids.contains}

/-- Return failure rather than recycle an attributable selector. Once a request
starts settling, membership is closed even if a selector has already aged out. -/
def subscribeAt (s : History) (now untilMs cap requestId : Nat) (k : SdKey) : Option History :=
  let cut := compactSelectors s now
  if now > untilMs || cut.rows.length ≥ cap || cut.rows.any (·.1.key == k) ||
      cut.retired.any (·.requestId == requestId) ||
      cut.rows.any (fun (a,_) => a.requestId == requestId &&
        (a.expired || cut.resolved.contains a.attemptId)) then none
  else some {cut with rows := (⟨requestId,s.next,k,false⟩,untilMs) :: cut.rows, next := s.next + 1}

/-- Late acknowledgments never activate a group. A cleanup names a TTL-zero stop target. -/
def acceptSdAck (s : History) (now : Nat) (active : List (Nat × SdTarget)) (k : SdKey) :
    History × Option SdTarget × Option SdTarget :=
  let sel : SdSelector := ⟨(s.rows.filter (fun a => now ≤ a.2)).map Prod.fst, active⟩
  match sdAttribute k sel with
  | none => (s, none, none)
  | some a =>
    if s.resolved.contains a.attemptId then (s, none, none)
    else
      let next := { s with resolved := a.attemptId :: s.resolved }
      if a.expired then
        (next, none, if (sdLateAckDecision k sel).any (·.stopsEmitted == 1)
                     then some k.target else none)
      else (next, some k.target, none)

/-- Whether a release record remains active after pruning elapsed exclusions and association
releases (outgoing or incoming) whose connection is already fenced in `s.lost`. -/
def releaseActive (s : Cache) (now : Nat) (k : Key) (released : Nat) (b : Boundary) : Bool :=
  excluded b now released &&
    !(b == .association && match k with
      | .outgoing sc _ => sc.connection.any s.lost.contains
      | .incoming rk => rk.connection.any s.lost.contains)

/-- Compact records whose stored exclusion has elapsed or whose outgoing or incoming association
is already fenced in `s.lost`. Active-association, missing, and inclusive bound-D exclusions stay
blocked. Pending transfers and restart holds are separate. -/
def compactReleases (s : Cache) (now : Nat) : Cache :=
  {s with releases := s.releases.filter fun (k,t,b) => releaseActive s now k t b}

/-- Validate direct mapping and the bounded history in caller row order. The
assignment step retains its separate serialization check after peer availability. -/
def prepareDirect (d : Deployment) (r : Runtime) (m : Message) (t : InstanceTable)
    (s : Ready) (historyCap : Nat) (allowedEncodings : List Nat := defaultDirectEncodings) :
    Except UCode (Draft × Cache) := do
  let c := d.contract
  if !m.valid || m.kind != .request then throw .invalidArgument
  if forbidden r m then throw .permissionDenied
  let some client := c.clients.find? (·.uri == m.source) | throw .outOfRange
  let some i := image c | throw .outOfRange
  if c.kind != .request || c.server != r.ctx.server || m.sink != some c.address ||
      !c.input.accepts m || (!c.segment && m.bytes.length > c.maxBody) ||
      m.bytes.length + 8 ≥ 2^32 || !instancePair t r.ctx.server i c.address.instanceId ||
      (!c.lossDeclared && (m.trace.isSome || m.token.isSome || m.permission.isSome)) ||
      !(slotEncodings c).all (fun n => n ≤ 65535 && allowedEncodings.contains n) then
    throw .outOfRange
  if !m.fresh r.now then throw .deadlineExceeded
  let cache := compactReleases d.service.cache r.now
  if cache.releases.length + cache.pending.length + (live cache.journal).length ≥ historyCap then
    throw .resourceExhausted
  let ready := readyFor s ⟨t.server,i.service,i.instanceId,i.major,0⟩ false
  assign c cache {r with offered := r.offered && ready} m client i

/-- Prepared transfer emits only from the activated entry and under its original scope. -/
def beginRpc (b : Backend) (d : Deployment) (r : Runtime) (m : Message)
    (t : InstanceTable) (s : Ready) (historyCap : Nat)
    (allowedEncodings : List Nat := defaultDirectEncodings) : Except UCode (Wire × Cache) := do
  if !supports_client_rpc b then throw .unimplemented
  let c := d.contract
  let cache := d.service.cache
  let (a, privateCache) ← prepareDirect d r m t s historyCap allowedEncodings
  let active := activate privateCache a.tenure true
  let sc := scope c r.ctx a.wire.client
  let key := Key.outgoing sc a.wire.session
  if a.key != key || a.wire.session != candidate cache sc || blocked c cache key r.now ||
      !(find active key).any (fun e => e.draft == a && matchable e r.now) then
    throw .unavailable
  return (a.wire, active)

end UPProtocol.Transport.SomeIp.Direct
