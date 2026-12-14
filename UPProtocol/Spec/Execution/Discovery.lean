import UPProtocol.Spec.Execution.Wire

/-!
# Discovery from local service through root

## Main definitions
An operation carries its original creation time and deadline across hops. Lifetimes are
half-open `[received, untilMs)` and `[invoked, expires)` computed from response creation or
origin time. Deduplication ranks complete records by strict authoritative provenance,
update rank and branch priority. Sub-second refresh is integrated with search state,
budget, type, freshness and visibility re-checks. Reconciliation requires explicit
full-scope visibility assurance before replacement or `NotFound` flush and uses response origin
time.

## up-spec References
* up-l3/udiscovery/v3/client.adoc:58-140,193-268
* up-l3/udiscovery/v3/service.adoc:47-217,255-271,317-458,561-651
  (`dsn~discovery-query-evaluation-order~2`, `dsn~discovery-getservicetopics-wildcard-support~3`,
  `dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
  `dsn~discovery-recursive-async~4`, `def~discovery-upward-candidate-set~1`,
  `dsn~discovery-upward-replication-branch-winner~1`,
  `dsn~discovery-reconciliation-snapshot-branch-winners~1`,
  `dsn~discovery-upward-replication-last-winner-removed~1`)
* up-core-api/uprotocol/core/udiscovery/v3/{udiscovery,udiscovery_replicator}.proto
-/

namespace UPProtocol.Execution.Discovery

/-- ServiceTopicInfo including the nested service descriptor and its lifetime. -/
structure Topic where
  /-- Topic URI. -/
  uri : Uri
  /-- UServiceTopic.id, checked independently against the URI. -/
  id : UInt32
  /-- Topic name. -/
  name : String
  /-- Protobuf message name. -/
  message : String
  /-- Repeated descriptor field 4, in wire order. -/
  resources : List String
  /-- Optional minimum read permission, distinct from explicit zero. -/
  permission : Option UInt32
  /-- Seconds. Zero is indefinite. -/
  ttl : UInt32
  deriving DecidableEq, Repr

/-- Cross-check the decoded service descriptor against its concrete topic key. -/
def Topic.valid (t : Topic) : Bool := t.uri.topic && t.id.toNat == t.uri.resource.toNat

/-- A service result has no metadata TTL. -/
inductive Item where
  /-- FindServices. -/
  | service (uri : Uri)
  /-- GetServiceTopics. -/
  | topic (info : Topic)
  deriving DecidableEq, Repr

/-- URI identity for merge and replacement. -/
def Item.key : Item → Uri
  | .service u => u
  | .topic t => t.uri

/-- Zero duration denotes no upper bound at this receiving interface. -/
def limit (origin duration : Nat) : Option Nat :=
  if duration == 0 then none else some (origin + duration)

/-- Intersect two half-open expiry instants. -/
def earlier : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | a, none => a
  | none, b => b

/-- Strict authoritative provenance classes (`service.adoc:268-271`,
`def~discovery-upward-candidate-set~1`). -/
inductive Provenance where
  /-- 1. Live locally authored authoritative data of this instance. -/
  | localAuth
  /-- 2. Live direct deployment-grantee record written at this instance. -/
  | directGrantee
  /-- 3. Live child-replicated source data on its authoritative child branch. -/
  | childReplicated
  /-- 4a. Fresh parent response from the current lookup (never in upward candidate set). -/
  | parentFresh
  /-- 4b. Surviving older parent-cached copy (never in upward candidate set). -/
  | parentCached
  deriving DecidableEq, Repr

/-- Numeric rank (`0` highest, `4` lowest) implementing strict provenance order. -/
def Provenance.rank : Provenance → Nat
  | .localAuth => 0
  | .directGrantee => 1
  | .childReplicated => 2
  | .parentFresh => 3
  | .parentCached => 4

/-- Whether a record's provenance belongs to this instance's own branch (ranks 1–3,
`def~discovery-upward-candidate-set~1`): parent-derived records are never in the upward candidate
set even while they serve ordinary local queries. -/
def Provenance.inBranch : Provenance → Bool
  | .localAuth | .directGrantee | .childReplicated => true
  | .parentFresh | .parentCached => false

/-- Read-only recursive copy or authoritative record with provenance and tie-breaking rank
-/
structure Entry where
  /-- Complete selection unit (metadata, permissions and lifetime together). -/
  item : Item
  /-- No hit before receipt. -/
  received : Nat
  /-- Half-open local cache residence bound (`now < untilMs`). -/
  untilMs : Option Nat
  /-- Independent half-open metadata horizon retained for emission (`now < metadataUntil`). -/
  metadataUntil : Option Nat
  /-- Authoritative provenance class (`localAuth` > `directGrantee` > `childReplicated` >
  `parentFresh` > `parentCached`). -/
  provenance : Provenance := .parentCached
  /-- Authoritative update sequence (higher wins on same-provenance tie). -/
  updateSeq : Nat := 0
  /-- Stable deployment branch priority (lower number = higher priority on equal-rank tie). -/
  branchPriority : Nat := 0
  deriving DecidableEq, Repr

/-- Strict preference relation over candidate records (`service.adoc:268-271`). -/
def Entry.outranks (a b : Entry) : Bool :=
  a.provenance.rank < b.provenance.rank ||
    (a.provenance.rank == b.provenance.rank &&
      (a.updateSeq > b.updateSeq ||
        (a.updateSeq == b.updateSeq && a.branchPriority < b.branchPriority)))

/-- Construct a parent entry. Both residence and metadata bounds are ALWAYS computed from
response creation time `created` (never `received`), retaining any earlier `sourceLimit`
-/
def fromParent (created received : Nat) (ttl : UInt32) (i : Item)
    (provenance : Provenance := .parentCached) (updateSeq : Nat := 0)
    (branchPriority : Nat := 0) (sourceLimit : Option Nat := none) : Entry :=
  let inner := earlier sourceLimit (match i with
    | .service _ => none
    | .topic t => limit created (t.ttl.toNat * 1000))
  ⟨i, received, earlier (limit created ttl.toNat) inner, inner,
    provenance, updateSeq, branchPriority⟩

/-- Construct a fresh parent response entry from the current lookup. -/
def fromFreshParent (created received : Nat) (ttl : UInt32) (i : Item)
    (updateSeq : Nat := 0) (branchPriority : Nat := 0)
    (sourceLimit : Option Nat := none) : Entry :=
  fromParent created received ttl i .parentFresh updateSeq branchPriority sourceLimit

/-- A conforming parent copies the request's positive TTL. -/
def produced (request response : UInt32) : Bool := request > 0 && response == request

/-- Half-open validity `[received, untilMs)` (`service.adoc:256-259`): usable strictly
before the expiry instant (`now < stop`), never at the expiry instant itself. -/
def fresh (now : Nat) (e : Entry) : Bool :=
  e.received ≤ now && e.untilMs.all (now < ·)

/-- Conservative metadata re-export. Withhold if no whole positive second remains. -/
def exportTopic (now : Nat) (t : Topic) (bound : Option Nat) : Option Topic :=
  match bound with
  | none => some t
  | some stop =>
    let seconds := (stop - now) / 1000
    let ttl := if t.ttl == 0 then seconds else min t.ttl.toNat seconds
    if ttl == 0 || ttl > 0xffffffff then none else some { t with ttl := ttl.toUInt32 }

/-- Validated UUri or malformed / absent input at the client boundary. -/
inductive Method where
  /-- FindServices (1). -/
  | find
  /-- GetServiceTopics (2). -/
  | topics
  deriving DecidableEq, Repr

/-- One invocation, with a caller's service rights and minimum read level. -/
structure Query where
  /-- Requested operation. -/
  method : Method
  /-- None for an invalid or absent URI. -/
  pattern : Option Uri
  /-- Client flag. -/
  recursive : Bool
  /-- Invocation authorization decision. -/
  permitted : Bool
  /-- Per-topic authorization input. -/
  level : UInt32
  /-- Invocation budget in ms. -/
  ttl : UInt32
  /-- Per-key decisions for service or topic visibility under wildcard queries. -/
  hidden : List Uri := []
  /-- Whether the receiving child recognizes this request through its parent reconciliation
  authorization context as a parent data-reconciliation read. -/
  parentReconciliation : Bool := false
  deriving DecidableEq, Repr

/-- Service-level restrictions. Reject the empty FindServices URI too. -/
def valid (q : Query) : Bool :=
  q.ttl != 0 && q.pattern.any fun u =>
    u.valid && (q.method == .topics || u.service != 65535)

/-- Whether `q` is a child-recognized parent reconciliation `GetServiceTopics` read
(`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-reconciliation-snapshot-branch-winners~1`). -/
def isReconciliationRead (q : Query) : Bool :=
  q.method == .topics && q.parentReconciliation

/-- Recursive traversal requires an exact wildcard authority and excludes any child-recognized
parent reconciliation `GetServiceTopics` read, which stays local-only whatever `recursive` is
(`dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
`dsn~discovery-recursive-async~4`, `dsn~discovery-reconciliation-snapshot-branch-winners~1`). -/
def ascends (q : Query) : Bool :=
  !isReconciliationRead q && q.recursive && q.pattern.any (·.host == "*")

/-- The stub checks the caller rule before dispatch. -/
def stub (q : Query) : Option UCode :=
  if !valid q || (q.method == .find && q.recursive && !ascends q) then some .invalidArgument
  else if !q.permitted then some .permissionDenied else none

/-- Type and URI match. FindServices ignores the resource on the search URI. -/
def matchesItem (q : Query) (i : Item) : Bool :=
  q.pattern.any fun u => match q.method, i with
    | .find, .service a => ({ u with resource := a.resource } : Uri).accepts a
    | .topics, .topic t => t.valid && u.accepts t.uri
    | _, _ => false

/-- Local policy defaults an absent permission level to zero only at authorization. -/
def allowed (q : Query) (x : Item) : Bool :=
  q.permitted && !q.hidden.contains x.key && match x with
    | .service _ => true
    | .topic t => q.level ≥ t.permission.getD 0

/-- Key of a timed selection, before any TTL narrowing. -/
def Entry.key (e : Entry) : Uri := e.item.key

/-- Select the highest-ranked record for key `k` as an indivisible unit. -/
def bestForKey (k : Uri) : List Entry → Option Entry
  | [] => none
  | e :: es =>
    match bestForKey k es with
    | none => if e.key == k then some e else none
    | some b => if e.key == k then some (if e.outranks b then e else b) else some b

/-- Deduplicate URI keys preserving first-seen key order. -/
def distinctKeys : List Uri → List Uri
  | [] => []
  | k :: ks => k :: (distinctKeys ks).filter (· != k)

/-- Deduplicate by key keeping the provenance/rank winner (NOT first-wins). -/
def unique (es : List Entry) : List Entry :=
  (distinctKeys (es.map Entry.key)).filterMap (fun k => bestForKey k es)

/-- Invalid and denied outcomes carry no data. -/
inductive Result where
  /-- Terminal RPC failure. -/
  | error (code : UCode)
  /-- Typed successful payload. -/
  | data (items : List Item)
  deriving DecidableEq, Repr

/-- Serialize only the remaining metadata lifetime. A residence cap stays local. -/
def emit (now : Nat) (e : Entry) : Option Item :=
  match e.item with
  | .service u => some (.service u)
  | .topic t => (exportTopic now t e.metadataUntil).map Item.topic

/-- Return every visible result without refresh. A live subsecond limit fails without a false
miss (`DeadlineExceeded` if budget exhausted, `Unavailable` while budget remains). -/
def resolve (q : Query) (now : Nat) (items : List Entry) (budgetLeft : Nat := 1) : Result :=
  let visible := items.filter (fun e => allowed q e.item)
  if !valid q then .error .invalidArgument
  else if !q.permitted then .error .permissionDenied
  else if items.isEmpty then .error .notFound
  else if visible.isEmpty then .error .permissionDenied
  else match visible.mapM (emit now) with
    | none => .error (if budgetLeft == 0 then .deadlineExceeded else .unavailable)
    | some xs => .data xs

/-- Representability premise of the success claim: every visible entry can be emitted with a
whole positive second of remaining metadata validity. -/
def representable (q : Query) (now : Nat) (items : List Entry) : Bool :=
  (items.filter (fun e => allowed q e.item)).all fun e => (emit now e).isSome

/-- Outcome of emitting or refreshing one visible entry under budget and full validation
re-checks key, freshness, query type/pattern match, fresh/authoritative provenance,
and caller visibility! -/
inductive EmitStep where
  /-- Emitted an authorized, type-matched, fresh item. -/
  | emitted (item : Item)
  /-- Refreshed authoritative record exists but is NOT visible to this caller (hidden). -/
  | hidden
  /-- Exhausted call budget before obtaining a representable copy (`DeadlineExceeded`). -/
  | timedOut
  /-- No valid representable copy available while budget remains (`Unavailable`). -/
  | unavailable
  deriving DecidableEq, Repr

/-- Emit an entry or refresh a subsecond entry within remaining budget `budgetLeft`.
Refreshes MUST preserve key, `fresh now`, `matchesItem q`, non-stale provenance, and re-check
`allowed q`. -/
def emitOrRefresh (q : Query) (now budgetLeft : Nat) (refresh : Entry → Option Entry)
    (e : Entry) : EmitStep :=
  match emit now e with
  | some x => .emitted x
  | none =>
    if budgetLeft == 0 then .timedOut
    else match refresh e with
      | none => .unavailable
      | some f =>
        if f.key != e.key || !fresh now f || !matchesItem q f.item ||
            f.provenance == .parentCached then
          .unavailable
        else if !allowed q f.item then .hidden
        else match emit now f with
          | some y => .emitted y
          | none => .unavailable

/-- Combine per-entry `EmitStep` results into a whole-lookup `Result`. -/
def collectEmits : List EmitStep → Except UCode (List Item)
  | [] => .ok []
  | .timedOut :: _ => .error .deadlineExceeded
  | .unavailable :: _ => .error .unavailable
  | .hidden :: rest => collectEmits rest
  | .emitted x :: rest => (collectEmits rest).map (x :: ·)

/-- `resolveWith` with integrated budget-aware refresh, full revalidation (key, freshness, type,
provenance, visibility), and `DeadlineExceeded` on exhausted budget. -/
def resolveWith (refresh : Entry → Option Entry) (q : Query) (now : Nat) (items : List Entry)
    (budgetLeft : Nat := 1) : Result :=
  let visible := items.filter (fun e => allowed q e.item)
  if !valid q then .error .invalidArgument
  else if !q.permitted then .error .permissionDenied
  else if items.isEmpty then .error .notFound
  else if visible.isEmpty then .error .permissionDenied
  else match collectEmits (visible.map (emitOrRefresh q now budgetLeft refresh)) with
    | .error c => .error c
    | .ok [] => .error .permissionDenied
    | .ok xs => .data xs

/-- Keep the highest-ranked live matching record per key, including its absolute metadata bound
-/
def select (q : Query) (now : Nat) (es : List Entry) : List Entry :=
  unique (es.filter fun e => fresh now e && matchesItem q e.item)

/-- Upward candidate set for a child uDiscovery instance (`def~discovery-upward-candidate-set~1`):
live records belonging to its own branch (ranks 1–3), strictly excluding parent-derived copies. -/
def upwardCandidates (now : Nat) (es : List Entry) : List Entry :=
  es.filter fun e => fresh now e && e.provenance.inBranch

/-- Current upward winner for topic `k` (`def~discovery-upward-candidate-set~1`); `none` when
no live own-branch record exists, even if an unexpired parent cache entry survives. -/
def upwardWinner (now : Nat) (k : Uri) (es : List Entry) : Option Entry :=
  bestForKey k (upwardCandidates now es)

/-- Upward add/update replication payload (`dsn~discovery-upward-replication-branch-winner~1`):
at most one record per full topic `UUri`, namely its current upward winner. -/
def upwardReplicate (now : Nat) (es : List Entry) : List Entry :=
  unique (upwardCandidates now es)

/-- Child response to a parent's reconciliation `GetServiceTopics` query
(`dsn~discovery-reconciliation-snapshot-branch-winners~1`): upward winners only, omitting every
topic with no upward winner. -/
def reconciliationSnapshot (q : Query) (now : Nat) (es : List Entry) : List Entry :=
  select q now (upwardCandidates now es)

/-- Whole child reply to a child-recognized parent reconciliation `GetServiceTopics` read
(`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-reconciliation-snapshot-branch-winners~1`,
`dsn~discovery-getservicetopics-wildcard-support~3`): stage 3 restricts the admitted lookup,
whatever `recursive` is and with zero parent queries, to the live local upward candidates
(ranks 1–3, no parent-derived rank-4 record) before stage-4 merging, visibility filtering,
representability checks and empty-set evaluation, so a topic known only from a parent cache
yields `NotFound` rather than being re-exported upward. -/
def reconciliationResolve (q : Query) (now : Nat) (es : List Entry) (budgetLeft : Nat := 1) :
    Result :=
  resolve q now (reconciliationSnapshot q now es) budgetLeft

/-- Previously replicated topics whose upward candidate set is now empty and therefore require
explicit removal replication to the parent
(`dsn~discovery-upward-replication-last-winner-removed~1`). -/
def upwardRemovalNeeded (replicated : List Uri) (now : Nat) (es : List Entry) : List Uri :=
  replicated.filter fun k => (upwardWinner now k es).isNone

/-- Promote entries arriving on a parent/root hop of the current lookup from `.parentCached` to
`.parentFresh` so fresh parent responses strictly outrank older cached copies. -/
def markFreshHop (e : Entry) : Entry :=
  if e.provenance == .parentCached then { e with provenance := .parentFresh } else e

/-- One parent step, root completion, failure, or finish (with optional refresh hook). -/
inductive Hop where
  /-- Another non-root node answered. -/
  | parent (rows : List Entry)
  /-- Root answered. -/
  | root (rows : List Entry)
  /-- Early upstream failure. -/
  | failure
  /-- Complete the search, optionally refreshing any subsecond winner within remaining budget. -/
  | finish (refresh : Entry → Option Entry := fun _ => none)

/-- Search state between visits, retaining the original invocation creation time & deadline. -/
structure Search where
  /-- Original query binds method, access and pattern across all visits. -/
  query : Query
  /-- Original request creation time. -/
  createdAt : Nat
  /-- Last accepted sample. -/
  now : Nat
  /-- Absolute invocation deadline (`createdAt + query.ttl`). -/
  deadline : Nat
  /-- Local-to-root accumulation. -/
  rows : List Entry
  /-- Local-only or root reached. -/
  complete : Bool
  /-- Returned only once. -/
  result : Option Result := none
  deriving Repr

/-- Start a search carrying the original request creation time `createdAt` (defaults to `now`,
). -/
def start (q : Query) (now : Nat) (rows : List Entry) (root : Bool)
    (createdAt : Nat := now) : Search :=
  let fail := if !valid q then some (Result.error .invalidArgument)
              else if !q.permitted then some (.error .permissionDenied) else none
  ⟨q, createdAt, now, createdAt + q.ttl.toNat, rows, root || !ascends q, fail⟩

/-- Milliseconds remaining to visit the next node. -/
def remaining (s : Search) : Nat := s.deadline - s.now

/-- Start a parent request only with a positive remainder of the original budget. -/
def outbound (s : Search) : Option Nat :=
  if s.result.isSome || s.complete || remaining s == 0 then none else some (remaining s)

/-- Keep one total deadline, promote fresh parent/root hop rows, scope recognized parent
reconciliation reads to local upward candidates (ranks 1–3) with no parent search, and integrate
budget-aware refresh at `.finish` (`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-recursive-central~4`, `dsn~discovery-recursive-async~4`,
`dsn~discovery-reconciliation-snapshot-branch-winners~1`). -/
def visit (s : Search) (now : Nat) (e : Hop) : Search :=
  let t := { s with now }
  if s.result.isSome || now < s.now then s
  else if now > s.deadline then { t with result := some (.error .deadlineExceeded) }
  else if s.complete then
    match e with
    | .finish refresh =>
      let selected :=
        if isReconciliationRead s.query then reconciliationSnapshot s.query now s.rows
        else select s.query now s.rows
      { t with result := some (resolveWith refresh s.query now selected (remaining t)) }
    | _ => t
  else match e with
    | .parent rows => { t with rows := s.rows ++ rows.map markFreshHop }
    | .root rows => { t with rows := s.rows ++ rows.map markFreshHop, complete := true }
    | .failure => { t with result := some (.error .unavailable) }
    | .finish _ => t

/-- Clock-aware wrapper around `visit` (`client.adoc:136-140,264-268`): a failed
required read of the deadline clock (`wall = none`) expires a still-pending search immediately
with `DeadlineExceeded`, whereas a still-pending observation at exactly `now = deadline` ends
nothing. -/
def visitTimed (s : Search) (wall : Option Nat) (e : Hop) : Search :=
  match wall with
  | none =>
    if s.result.isSome then s else { s with result := some (.error .deadlineExceeded) }
  | some now => visit s now e

/-- Registry row, kept separate from the recursive parent cache. -/
structure Row where
  /-- Owner's authenticated identity. -/
  child : Nat
  /-- Replicated payload. -/
  info : Topic
  /-- Origin of the outer lease. -/
  invoked : Nat
  /-- Half-open expiry instant (`now < expires`). Omission means forever. -/
  expires : Option Nat
  deriving DecidableEq, Repr

/-- Half-open registry lifetime `[invoked, expires)` (`service.adoc:395-398`):
expired at `now = expires`. -/
def current (now : Nat) (r : Row) : Bool :=
  r.invoked ≤ now && r.expires.all (now < ·)

/-- Re-export never extends the outer lease or the original nested finite lifetime. -/
def reexport (now : Nat) (r : Row) : Option Topic :=
  let inner := limit r.invoked (r.info.ttl.toNat * 1000)
  if current now r then exportTopic now r.info (earlier r.expires inner) else none

/-- Actor with a separately authenticated subtree grant. -/
structure Writer where
  /-- Provenance. -/
  id : Nat
  /-- Writable authorities independent of service identity. -/
  authorities : List String
  /-- Authenticated adjacent service in the hierarchy. -/
  directChild : Bool
  /-- Deployment-specific authorization. -/
  grant : Bool := false
  deriving Repr

/-- One RPC status, with Unit representing the empty success response. -/
abbrev Mutation := Except UCode Unit × List Row

/-- Check the complete request before mutating the selected writer slice. Expired replicas are
flushed via half-open `current now` BEFORE existence checks. -/
def replicate (atomic : Bool) (w : Writer) (now : Nat) (ttl : Option UInt32)
    (batch : List Topic) (old : List Row) : Mutation :=
  let keys := batch.map Topic.uri
  let owns := fun (r : Row) => r.child == w.id && keys.contains r.info.uri
  let live := old.filter (current now)
  let missing := keys.any fun k => !live.any (fun r => r.child == w.id && r.info.uri == k)
  let other := live.filter fun r => !owns r
  if keys.isEmpty || !batch.all Topic.valid || !decide keys.Nodup then
    (.error .invalidArgument, old)
  else if !(w.directChild || w.grant) || !keys.all (fun k => w.authorities.contains k.host) then
    (.error .permissionDenied, old)
  else if ttl == some 0 then
    if missing then (.error .notFound, if atomic then old else other) else (.ok (), other)
  else
    let stop := ttl.map fun n => now + n.toNat * 1000
    let installed := batch.map fun i =>
      Row.mk w.id i now (earlier stop (limit now (i.ttl.toNat * 1000)))
    (.ok (), installed ++ other)

/-- Child topic query for a parent reconciliation. -/
structure Sync where
  /-- Queried child. -/
  child : Nat
  /-- Authoritative slice. -/
  pattern : Uri
  deriving Repr

/-- A child response or reconciliation failure carrying explicit full-scope visibility assurance
and response origin time (`service.adoc:597-625`). -/
inductive Refresh where
  /-- Data returned with full-scope visibility assurance, response origin timestamp, and optional
  outer remaining lifetime cap in ms. -/
  | success (items : List Topic) (fullScope : Bool) (origin : Nat)
      (responseCapMs : Option Nat := none)
  /-- Query failed; `NotFound` flushes ONLY when `fullScope = true`. -/
  | failure (code : UCode) (fullScope : Bool := false)

/-- A concrete one-record upward mutation, retaining original absolute validity. -/
inductive Delta where
  /-- Metadata insertion or change. -/
  | put (row : Row)
  /-- Remove a formerly transmitted topic. -/
  | remove (info : Topic)
  deriving DecidableEq, Repr

/-- Apply one upward update at the destination invocation time under the domain grant. -/
def propagate (w : Writer) (now : Nat) (old : List Row) (d : Delta) : Mutation :=
  match d with
  | .remove t => replicate true w now (some 0) [t] old
  | .put row =>
    match reexport now row with
    | none => (.error .deadlineExceeded, old)
    | some t => replicate true w now (if t.ttl == 0 then none else some t.ttl) [t] old

/-- Persistent cache, resynchronization schedule and diagnostics. -/
structure Registry where
  /-- Child data. -/
  rows : List Row := []
  /-- Failure log. -/
  errors : List UCode := []
  /-- Next periodic poll by child. -/
  next : Nat → Nat := fun _ => 0
  /-- Configured reconciliation interval. -/
  frequency : Nat := 1000
  /-- Parent-bound changes in emission order. -/
  upward : List Delta := []

/-- Test child and pattern together, independently of other provenances. -/
def owned (q : Sync) (r : Row) : Bool :=
  r.child == q.child && q.pattern.accepts r.info.uri

/-- Compute deletions by key and forward the new snapshot with its actual data. -/
def changes (old freshRows : List Row) : List Delta :=
  let removed := old.filter fun x => !freshRows.any (·.info.uri == x.info.uri)
  removed.map (fun x => .remove x.info) ++ freshRows.map Delta.put

/-- Replace the authenticated child slice ONLY when `fullScope = true` (`service.adoc:597-625`).
Without full-scope visibility assurance, BOTH `.success` and `.failure.notFound` log
an error and preserve all current unexpired cached rows without inferring deletion. Full-scope
replacement computes each row's lifetime from response `origin` (never `now`). -/
def reconcile (q : Sync) (now : Nat) (s : Registry) (r : Refresh) : Registry :=
  let old := s.rows.filter (owned q)
  let other := s.rows.filter fun x => !owned q x
  match r with
  | .failure code fullScope =>
    let doFlush := decide (code = .notFound) && fullScope
    { s with
      errors := code :: s.errors
      rows := if doFlush then other else s.rows
      upward := if doFlush then s.upward ++ changes old [] else s.upward }
  | .success items fullScope origin capMs =>
    if !fullScope then
      { s with errors := .permissionDenied :: s.errors }
    else
      let validRows := items.filter fun i => i.valid && q.pattern.accepts i.uri
      let updated := (validRows.map fun i =>
        let cap := capMs.bind (fun d => limit origin d)
        Row.mk q.child i origin (earlier cap (limit origin (i.ttl.toNat * 1000)))).filter
          (current now)
      { s with rows := updated ++ other, upward := s.upward ++ changes old updated }

/-- Change-driven or periodic reconciliation. Only the queried child's due time advances. -/
def resync (changed : Bool) (q : Sync) (now : Nat) (s : Registry) (r : Refresh) :
    Registry :=
  if changed || now ≥ s.next q.child then
    let next := fun i => if i == q.child then now + s.frequency else s.next i
    reconcile q now { s with next } r
  else s

end UPProtocol.Execution.Discovery
