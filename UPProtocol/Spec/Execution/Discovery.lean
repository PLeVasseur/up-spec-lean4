import UPProtocol.Spec.Execution.Wire

/-!
# Discovery from local service through root

## Main definitions
An operation carries its original creation time and deadline across hops. Lifetimes are
half-open `[received, untilMs)` and `[invoked, expires)` computed from response creation or
origin time. Deduplication ranks complete records by strict authoritative provenance,
per-writer recency and stable total writer priority order. Sub-second refresh is integrated
with search state, admitted scope, authoritative writer precedence, budget, type, freshness
and visibility re-checks. Parent/root hops are reclassified relative to the child and require
explicit complete-visibility assurance. Reconciliation requires explicit full-scope visibility
assurance before replacement or `NotFound` flush, uses response origin time, computes upward
replication deltas solely from branch upward winners, and supports sender-side replication delay
bounds separating calculation from receipt.

## up-spec References
* up-l3/udiscovery/v3/client.adoc:58-140,193-268
* up-l3/udiscovery/v3/service.adoc:47-217,255-395,451-651,875-971
  (`dsn~discovery-query-evaluation-order~2`, `dsn~discovery-getservicetopics-wildcard-support~3`,
  `dsn~discovery-recursive-local-first~3`, `dsn~discovery-recursive-central~4`,
  `dsn~discovery-recursive-async~5`, `dsn~discovery-recursive-budget-propagation~2`,
  `dsn~discovery-recursive-failed-branch-status~2`,
  `dsn~discovery-recursive-failed-branch-stop~1`,
  `dsn~discovery-recursive-parent-full-visibility-assured~1`,
  `dsn~discovery-recursive-caller-visibility-at-child~1`,
  `dsn~discovery-recursive-merge-precedence~3`,
  `dsn~discovery-setservicetopic-update~4`,
  `dsn~discovery-setservicetopic-update-finite-entry-ttl~1`,
  `dsn~discovery-setservicetopic-update-subsecond-not-sent~1`,
  `dsn~discovery-setservicetopic-update-forever~2`,
  `def~discovery-upward-candidate-set~1`,
  `dsn~discovery-upward-replication-branch-winner~1`,
  `dsn~discovery-reconciliation-snapshot-branch-winners~1`,
  `dsn~discovery-upward-replication-last-winner-removed~1`,
  `dsn~discovery-data-reconciliation-replicator-api~3`)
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

/-- Strict authoritative provenance classes (`service.adoc:389-391,533-537`,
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

/-- Read-only recursive copy or authoritative record with provenance, writer identity, and
tie-breaking rank (`dsn~discovery-recursive-merge-precedence~3`). -/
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
  /-- Authoritative per-writer update sequence (higher wins ONLY within the same writer). -/
  updateSeq : Nat := 0
  /-- Stable deployment writer/branch priority (lower number = higher priority across distinct
  equal-rank writers). -/
  branchPriority : Nat := 0
  /-- Authoritative writer identity separating distinct equal-rank writers. -/
  writer : Nat := 0
  deriving DecidableEq, Repr

/-- Stable total writer preference across distinct equal-rank writers
(`dsn~discovery-recursive-merge-precedence~3`): strict provenance rank first, then stable
deployment-configured `branchPriority`, tie-broken by `writer` for totality. -/
def Entry.writerOutranks (a b : Entry) : Bool :=
  a.provenance.rank < b.provenance.rank ||
    (a.provenance.rank == b.provenance.rank &&
      (a.branchPriority < b.branchPriority ||
        (a.branchPriority == b.branchPriority && a.writer < b.writer)))

/-- Strict preference relation over candidate records
(`dsn~discovery-recursive-merge-precedence~3`):
strict provenance rank first; within equal rank, same-writer records break ties by latest
authoritative `updateSeq`, while distinct equal-rank writers compare by stable total deployment
writer priority (`branchPriority`, then `writer`) regardless of `updateSeq`. -/
def Entry.outranks (a b : Entry) : Bool :=
  a.provenance.rank < b.provenance.rank ||
    (a.provenance.rank == b.provenance.rank &&
      if a.writer == b.writer then
        a.updateSeq > b.updateSeq ||
          (a.updateSeq == b.updateSeq && a.branchPriority < b.branchPriority)
      else
        a.branchPriority < b.branchPriority ||
          (a.branchPriority == b.branchPriority && a.writer < b.writer))

/-- Construct a parent entry. Both residence and metadata bounds are ALWAYS computed from
response creation time `created` (never `received`), retaining any earlier `sourceLimit`. -/
def fromParent (created received : Nat) (ttl : UInt32) (i : Item)
    (provenance : Provenance := .parentCached) (updateSeq : Nat := 0)
    (branchPriority : Nat := 0) (sourceLimit : Option Nat := none)
    (writer : Nat := 0) : Entry :=
  let inner := earlier sourceLimit (match i with
    | .service _ => none
    | .topic t => limit created (t.ttl.toNat * 1000))
  ⟨i, received, earlier (limit created ttl.toNat) inner, inner,
    provenance, updateSeq, branchPriority, writer⟩

/-- Construct a fresh parent response entry from the current lookup. -/
def fromFreshParent (created received : Nat) (ttl : UInt32) (i : Item)
    (updateSeq : Nat := 0) (branchPriority : Nat := 0)
    (sourceLimit : Option Nat := none) (writer : Nat := 0) : Entry :=
  fromParent created received ttl i .parentFresh updateSeq branchPriority sourceLimit writer

/-- A conforming parent copies the request's positive TTL. -/
def produced (request response : UInt32) : Bool := request > 0 && response == request

/-- Half-open validity `[received, untilMs)` (`service.adoc:371-373`): usable strictly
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
`dsn~discovery-recursive-async~5`, `dsn~discovery-reconciliation-snapshot-branch-winners~1`). -/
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

/-- Distinct `(provenance, writer)` slots preserving first-seen order. -/
def distinctWriters : List (Provenance × Nat) → List (Provenance × Nat)
  | [] => []
  | pw :: pws => pw :: (distinctWriters pws).filter (· != pw)

/-- Latest record for one `(key, provenance, writer)` slot by `updateSeq` (tie-breaking equal
`updateSeq` by `branchPriority`). -/
def latestForWriter (k : Uri) (p : Provenance) (w : Nat) : List Entry → Option Entry
  | [] => none
  | e :: es =>
    match latestForWriter k p w es with
    | none =>
      if e.key == k && e.provenance == p && e.writer == w then some e else none
    | some b =>
      if e.key == k && e.provenance == p && e.writer == w then
        some (if e.updateSeq > b.updateSeq ||
            (e.updateSeq == b.updateSeq && e.branchPriority < b.branchPriority) then e else b)
      else some b

/-- Select the highest-ranked record for key `k` as an indivisible unit
(`dsn~discovery-recursive-merge-precedence~3`): first select the latest version per
`(provenance, writer)` slot by `updateSeq`, then select the winner across distinct writers by
strict provenance rank and stable total deployment priority (`writerOutranks`). -/
def bestForKey (k : Uri) (es : List Entry) : Option Entry :=
  let matching := es.filter (fun e => e.key == k)
  let slots := distinctWriters (matching.map fun e => (e.provenance, e.writer))
  let perWriter := slots.filterMap fun pw => latestForWriter k pw.1 pw.2 matching
  perWriter.foldl (fun acc e =>
    match acc with
    | none => some e
    | some b => some (if e.writerOutranks b then e else b)) none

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

/-- Whether an entry's provenance belongs to the admitted lookup scope of `q`
(`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-reconciliation-snapshot-branch-winners~1`): a child-recognized parent
reconciliation read admits ONLY live own-branch records (ranks 1–3). -/
def inAdmittedScope (q : Query) (e : Entry) : Bool :=
  if isReconciliationRead q then e.provenance.inBranch else true

/-- Whether refresh replacement `f` is authoritatively eligible to supersede subsecond winner `e`:
either it is a current/newer version from the same `(provenance, writer)` slot, or it comes from
a strictly higher-ranked authoritative writer (`f.writerOutranks e`). -/
def refreshEligible (e f : Entry) : Bool :=
  (f.provenance == e.provenance && f.writer == e.writer && e.updateSeq ≤ f.updateSeq) ||
    f.writerOutranks e

/-- Emit an entry or refresh a subsecond entry within remaining budget `budgetLeft`.
Both direct emission and refreshes MUST stay within `inAdmittedScope q`, and refreshes MUST
preserve key, `fresh now`, `matchesItem q`, non-stale provenance, authoritative precedence
(`refreshEligible e f`), and re-check `allowed q` before emission. -/
def emitOrRefresh (q : Query) (now budgetLeft : Nat) (refresh : Entry → Option Entry)
    (e : Entry) : EmitStep :=
  if !inAdmittedScope q e then .unavailable
  else match emit now e with
  | some x => .emitted x
  | none =>
    if budgetLeft == 0 then .timedOut
    else match refresh e with
      | none => .unavailable
      | some f =>
        if f.key != e.key || !fresh now f || !matchesItem q f.item ||
            !inAdmittedScope q f || f.provenance == .parentCached ||
            !refreshEligible e f then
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

/-- Reclassify EVERY entry arriving on a parent/root hop relative to the receiving child as
`.parentFresh` (`dsn~discovery-recursive-merge-precedence~3`,
`dsn~discovery-recursive-caller-visibility-at-child~1`): parent-local `.localAuth`,
`.directGrantee`, or `.childReplicated` provenance NEVER enters the child's own branch
(ranks 1–3), and older `.parentCached` copies are promoted to `.parentFresh`. -/
def markFreshHop (e : Entry) : Entry :=
  { e with provenance := .parentFresh }

/-- One parent step, root completion, failure, or finish (with optional refresh hook).
Parent and root hops carry explicit complete-visibility assurance (`fullScope`,
`dsn~discovery-recursive-parent-full-visibility-assured~1`); an unassured or filtered reply
(`fullScope = false`) terminates the recursive lookup immediately as a failed parent branch
(`dsn~discovery-recursive-async~5`, `dsn~discovery-recursive-failed-branch-stop~1`,
`dsn~discovery-recursive-failed-branch-status~2`). -/
inductive Hop where
  /-- Another non-root node answered, with explicit complete-visibility assurance. -/
  | parent (rows : List Entry) (fullScope : Bool := true)
  /-- Root answered, with explicit complete-visibility assurance. -/
  | root (rows : List Entry) (fullScope : Bool := true)
  /-- Early upstream failure (`timedOut = true` for timeout / parent `DeadlineExceeded` /
  undispatchable budget `B < 1 ms`; `false` for `Unavailable`, parent `PermissionDenied`, or
  other non-timeout branch failure). -/
  | failure (timedOut : Bool := false)
  /-- Complete the search, optionally refreshing any subsecond winner within remaining budget. -/
  | finish (refresh : Entry → Option Entry := fun _ => none)

/-- Search state between visits, retaining the original invocation creation time, deadline,
and positive parent-dispatch evidence across recursive hops
(`dsn~discovery-recursive-budget-propagation~2`, `dsn~discovery-recursive-failed-branch-stop~1`,
`dsn~discovery-recursive-failed-branch-status~2`). -/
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
  /-- Positive granted budget (`≥ 1 ms`) for the currently outstanding parent branch, if any. -/
  dispatchedBudget : Option Nat := none
  /-- Positive dispatch budgets consumed by accepted parent/root replies (most recent first). -/
  consumedDispatches : List Nat := []
  deriving Repr

/-- Start a search carrying the original request creation time `createdAt` (defaults to `now`).
After validation and authorization, a required initial parent ascent with remaining budget
`B < 1 ms` fails immediately with `DeadlineExceeded`; a positive remaining budget records
the initial dispatch evidence (`dispatchedBudget = some B`). Local, root, and recognized
reconciliation reads start locally complete with no outbound parent dispatch. -/
def start (q : Query) (now : Nat) (rows : List Entry) (root : Bool)
    (createdAt : Nat := now) : Search :=
  let complete := root || !ascends q
  let deadline := createdAt + q.ttl.toNat
  let budget := deadline - now
  let fail :=
    if !valid q then some (Result.error .invalidArgument)
    else if !q.permitted then some (.error .permissionDenied)
    else if !complete && budget == 0 then some (.error .deadlineExceeded)
    else none
  let dispatchedBudget := if fail.isNone && !complete then some budget else none
  { query := q, createdAt, now, deadline, rows, complete, result := fail,
    dispatchedBudget, consumedDispatches := [] }

/-- Milliseconds remaining to visit the next node. -/
def remaining (s : Search) : Nat := s.deadline - s.now

/-- Start a parent request only with a positive remainder of the original budget. -/
def outbound (s : Search) : Option Nat :=
  if s.result.isSome || s.complete || remaining s == 0 then none else some (remaining s)

/-- Keep one total deadline, consume recorded positive dispatch evidence on every parent/root
hop and independently guard any subsequent ascent (`B < 1 ms` fails immediately with
`DeadlineExceeded`), reclassify fresh parent/root hop rows relative to the child,
require assured complete parent visibility (`fullScope = true`) on every parent/root hop,
terminate failed parent branches immediately with timeout-aware status, scope recognized parent
reconciliation reads to local upward candidates (ranks 1–3) with no parent search, and integrate
scope-checked, budget-aware refresh at `.finish` (`dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-recursive-central~4`, `dsn~discovery-recursive-async~5`,
`dsn~discovery-recursive-budget-propagation~2`,
`dsn~discovery-recursive-failed-branch-stop~1`, `dsn~discovery-recursive-failed-branch-status~2`,
`dsn~discovery-recursive-parent-full-visibility-assured~1`,
`dsn~discovery-reconciliation-snapshot-branch-winners~1`). -/
def visit (s : Search) (now : Nat) (e : Hop) : Search :=
  let t := { s with now }
  if s.result.isSome || now < s.now then s
  else if now > s.deadline then
    { t with result := some (.error .deadlineExceeded), dispatchedBudget := none }
  else if s.complete then
    match e with
    | .finish refresh =>
      let selected :=
        if isReconciliationRead s.query then reconciliationSnapshot s.query now s.rows
        else select s.query now s.rows
      { t with result := some (resolveWith refresh s.query now selected (remaining t)) }
    | _ => t
  else match e with
    | .parent rows fullScope =>
      match s.dispatchedBudget with
      | some b =>
        if b == 0 then
          { t with result := some (.error .deadlineExceeded), dispatchedBudget := none }
        else if !fullScope then
          { t with result := some (.error .unavailable), dispatchedBudget := none }
        else
          let nextBudget := remaining t
          let nextRows := s.rows ++ rows.map markFreshHop
          let consumed := b :: s.consumedDispatches
          if nextBudget == 0 then
            { t with
              rows := nextRows, dispatchedBudget := none, consumedDispatches := consumed,
              result := some (.error .deadlineExceeded) }
          else
            { t with
              rows := nextRows, dispatchedBudget := some nextBudget,
              consumedDispatches := consumed }
      | none =>
        { t with result := some (.error .deadlineExceeded), dispatchedBudget := none }
    | .root rows fullScope =>
      match s.dispatchedBudget with
      | some b =>
        if b == 0 then
          { t with result := some (.error .deadlineExceeded), dispatchedBudget := none }
        else if !fullScope then
          { t with result := some (.error .unavailable), dispatchedBudget := none }
        else
          { t with
            rows := s.rows ++ rows.map markFreshHop, complete := true,
            dispatchedBudget := none, consumedDispatches := b :: s.consumedDispatches }
      | none =>
        { t with result := some (.error .deadlineExceeded), dispatchedBudget := none }
    | .failure timedOut =>
      { t with
        result := some (.error (if timedOut then .deadlineExceeded else .unavailable)),
        dispatchedBudget := none }
    | .finish _ => t

/-- Clock-aware wrapper around `visit` (`client.adoc:64-68`): a failed
required read of the deadline clock (`wall = none`) expires a still-pending search immediately
with `DeadlineExceeded`, whereas a still-pending observation at exactly `now = deadline` ends
nothing. -/
def visitTimed (s : Search) (wall : Option Nat) (e : Hop) : Search :=
  match wall with
  | none =>
    if s.result.isSome then s
    else { s with result := some (.error .deadlineExceeded), dispatchedBudget := none }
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

/-- Half-open registry lifetime `[invoked, expires)` (`service.adoc:581-583,747-751`):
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
and response origin time (`service.adoc:355-364,879-881,908-919`). -/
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

/-- Sender-side upward replication re-export debiting the declared maximum replication delay bound
`delayBoundMs` before flooring whole seconds (`dsn~discovery-setservicetopic-update~4`,
`dsn~discovery-setservicetopic-update-finite-entry-ttl~1`,
`dsn~discovery-setservicetopic-update-subsecond-not-sent~1`,
`dsn~discovery-setservicetopic-update-forever~2`):
unlimited entries (`bound = none`) are unaffected; finite entries require a declared delay bound
and at least one guaranteed remaining whole second after debiting `delayBoundMs`. -/
def reexportWithDelay (calcNow : Nat) (delayBoundMs : Option Nat) (r : Row) : Option Topic :=
  let inner := limit r.invoked (r.info.ttl.toNat * 1000)
  let bound := earlier r.expires inner
  if !current calcNow r then none
  else match bound with
    | none => some r.info
    | some stop =>
      match delayBoundMs with
      | none => none
      | some dBound =>
        if stop ≤ calcNow + dBound then none
        else exportTopic (calcNow + dBound) r.info (some stop)

/-- Apply one upward update separating sender calculation time `calcNow`, declared maximum
replication delay bound `delayBoundMs`, and receiver invocation time `recvNow`
(`dsn~discovery-setservicetopic-update~4`,
`dsn~discovery-setservicetopic-update-finite-entry-ttl~1`,
`dsn~discovery-setservicetopic-update-subsecond-not-sent~1`). -/
def propagateDelayed (w : Writer) (calcNow : Nat) (delayBoundMs : Option Nat) (recvNow : Nat)
    (old : List Row) (d : Delta) : Mutation :=
  match d with
  | .remove t => replicate true w recvNow (some 0) [t] old
  | .put row =>
    match reexportWithDelay calcNow delayBoundMs row with
    | none => (.error .deadlineExceeded, old)
    | some t => replicate true w recvNow (if t.ttl == 0 then none else some t.ttl) [t] old

/-- Apply one upward update at the destination invocation time under the domain grant,
defaulting to zero declared delay bound and immediate receipt (`recvNow = now`). -/
def propagate (w : Writer) (now : Nat) (old : List Row) (d : Delta)
    (delayBoundMs : Option Nat := some 0) (recvNow : Nat := now) : Mutation :=
  propagateDelayed w now delayBoundMs recvNow old d

/-- Persistent cache, writer provenance/priority configuration, advertised upward winners,
resynchronization schedule and diagnostics. -/
structure Registry where
  /-- Branch writer-slice data. -/
  rows : List Row := []
  /-- Failure log. -/
  errors : List UCode := []
  /-- Next periodic poll by child. -/
  next : Nat → Nat := fun _ => 0
  /-- Configured reconciliation interval. -/
  frequency : Nat := 1000
  /-- Parent-bound changes in emission order. -/
  upward : List Delta := []
  /-- Authoritative provenance class per writer slice ID (defaults to `.childReplicated`). -/
  writerProvenance : Nat → Provenance := fun _ => .childReplicated
  /-- Stable deployment-configured writer priority (lower = higher priority; defaults to `id`). -/
  writerPriority : Nat → Nat := id
  /-- Per-key advertised upward winner history folded strictly from emitted upward deltas
  (absent key = initial no-history fallback to `branchWinner`; `some r` = last `.put r`;
  `none` = last `.remove`). -/
  advertised : List (Uri × Option Row) := []

/-- Project a registry `Row` into a branch `Entry` using `s`'s provenance and stable total
deployment writer priority configuration. -/
def Registry.rowEntry (s : Registry) (r : Row) : Entry :=
  { item := .topic r.info
    received := r.invoked
    untilMs := r.expires
    metadataUntil := earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000))
    provenance := s.writerProvenance r.child
    updateSeq := r.invoked
    branchPriority := s.writerPriority r.child
    writer := r.child }

/-- Distinct writer IDs preserving first-seen order. -/
def distinctNats : List Nat → List Nat
  | [] => []
  | n :: ns => n :: (distinctNats ns).filter (· != n)

/-- Latest row for one `(key, writer)` slot by `invoked`. -/
def latestRowForWriter (k : Uri) (w : Nat) : List Row → Option Row
  | [] => none
  | r :: rs =>
    match latestRowForWriter k w rs with
    | none => if r.info.uri == k && r.child == w then some r else none
    | some b =>
      if r.info.uri == k && r.child == w then
        some (if r.invoked > b.invoked then r else b)
      else some b

/-- Current live upward winner row for topic `k` across all own-branch slices in `s`
(`def~discovery-upward-candidate-set~1`, `dsn~discovery-upward-replication-branch-winner~1`):
first picks the latest live row per writer slice, then selects the winner across distinct
writers using `Entry.writerOutranks` over `s.rowEntry`. -/
def Registry.branchWinner (s : Registry) (now : Nat) (k : Uri) : Option Row :=
  let live := s.rows.filter fun r =>
    current now r && (s.writerProvenance r.child).inBranch && r.info.uri == k
  let writers := distinctNats (live.map Row.child)
  let perWriter := writers.filterMap fun w => latestRowForWriter k w live
  perWriter.foldl (fun acc r =>
    match acc with
    | none => some r
    | some b => some (if (s.rowEntry r).writerOutranks (s.rowEntry b) then r else b)) none

/-- Prior live upward winner advertised to the parent for topic `k` at time `now`.
An explicit per-key history entry governs when present (respecting its original lifetime);
an untouched key preserves the initial no-history fallback (`branchWinner`) without synthesizing
unseen entries across unrelated reconciliations. -/
def Registry.priorAdvertised (s : Registry) (now : Nat) (k : Uri) : Option Row :=
  match s.advertised.find? (·.1 == k) with
  | some (_, some r) => if current now r && r.info.uri == k then some r else none
  | some (_, none) => none
  | none => s.branchWinner now k

/-- Fold one actually emitted upward delta into the per-key advertised state, preserving every
unrelated key and its lifetime unchanged (`dsn~discovery-upward-replication-branch-winner~1`,
`dsn~discovery-data-reconciliation-replicator-api~3`). -/
def applyAdvertisedDelta (adv : List (Uri × Option Row)) (d : Delta) :
    List (Uri × Option Row) :=
  match d with
  | .put row => (row.info.uri, some row) :: adv.filter (·.1 != row.info.uri)
  | .remove info => (info.uri, none) :: adv.filter (·.1 != info.uri)

/-- All current live upward winner rows in `s` (at most one per distinct topic URI). -/
def Registry.currentWinners (s : Registry) (now : Nat) : List Row :=
  (distinctKeys (s.rows.map (·.info.uri))).filterMap (s.branchWinner now)

/-- Compute parent-bound upward deltas by comparing prior advertised winners against new
branch upward winners per affected key (`dsn~discovery-upward-replication-branch-winner~1`,
`dsn~discovery-upward-replication-last-winner-removed~1`):
forwards only the winning record, suppresses losing updates, replaces from a surviving
lower-ranked writer on winner removal, and emits `.remove` ONLY on last non-expiry loss. -/
def Registry.upwardChanges (s sNext : Registry) (now : Nat) (affected : List Uri) : List Delta :=
  (distinctKeys affected).filterMap fun k =>
    match s.priorAdvertised now k, sNext.branchWinner now k with
    | some oldW, none => some (.remove oldW.info)
    | none, some newW => some (.put newW)
    | some oldW, some newW => if newW == oldW then none else some (.put newW)
    | none, none => none

/-- Test child and pattern together, independently of other provenances. -/
def owned (q : Sync) (r : Row) : Bool :=
  r.child == q.child && q.pattern.accepts r.info.uri

/-- Compute per-slice deletions by key and forward new slice rows (low-level slice diff). -/
def changes (old freshRows : List Row) : List Delta :=
  let removed := old.filter fun x => !freshRows.any (·.info.uri == x.info.uri)
  removed.map (fun x => .remove x.info) ++ freshRows.map Delta.put

/-- Replace the authenticated child slice ONLY when `fullScope = true` (`service.adoc:875-971`).
Without full-scope visibility assurance, BOTH `.success` and `.failure.notFound` log
an error and preserve all current unexpired cached rows without inferring deletion. Full-scope
replacement computes each row's lifetime from response `origin` (never `now`), emits upward
deltas strictly from prior vs new branch upward winners (`Registry.upwardChanges`), and folds
ONLY those actually emitted `.put`/`.remove` deltas into `advertised`. -/
def reconcile (q : Sync) (now : Nat) (s : Registry) (r : Refresh) : Registry :=
  let old := s.rows.filter (owned q)
  let other := s.rows.filter fun x => !owned q x
  match r with
  | .failure code fullScope =>
    let doFlush := decide (code = .notFound) && fullScope
    if doFlush then
      let sNext : Registry := { s with rows := other }
      let deltas := s.upwardChanges sNext now (old.map (·.info.uri))
      { sNext with
        errors := code :: s.errors
        upward := s.upward ++ deltas
        advertised := deltas.foldl applyAdvertisedDelta s.advertised }
    else
      { s with errors := code :: s.errors }
  | .success items fullScope origin capMs =>
    if !fullScope then
      { s with errors := .permissionDenied :: s.errors }
    else
      let validRows := items.filter fun i => i.valid && q.pattern.accepts i.uri
      let updated := (validRows.map fun i =>
        let cap := capMs.bind (fun d => limit origin d)
        Row.mk q.child i origin (earlier cap (limit origin (i.ttl.toNat * 1000)))).filter
          (current now)
      let sNext : Registry := { s with rows := updated ++ other }
      let affected := old.map (·.info.uri) ++ updated.map (·.info.uri)
      let deltas := s.upwardChanges sNext now affected
      { sNext with
        upward := s.upward ++ deltas
        advertised := deltas.foldl applyAdvertisedDelta s.advertised }

/-- Change-driven or periodic reconciliation. Only the queried child's due time advances. -/
def resync (changed : Bool) (q : Sync) (now : Nat) (s : Registry) (r : Refresh) :
    Registry :=
  if changed || now ≥ s.next q.child then
    let next := fun i => if i == q.child then now + s.frequency else s.next i
    reconcile q now { s with next } r
  else s

end UPProtocol.Execution.Discovery
