import UPProtocol.Spec.Execution.Wire
import UPProtocol.Spec.Execution.Rpc

/-!
# Discovery from local service through root

## Main definitions
`start` and `visit` collect authenticated levels. Each returning node merges its own
candidates with its parent's winners before the child applies the original caller's policy.
`replicate` and `reconcile` share winner selection and mutation bookkeeping. Paired sends
and parent reads track the receiver’s actual slice and the last confirmed pushed version.

## up-spec References
* up-l3/udiscovery/v3/client.adoc
  * 59-61 `dsn~discovery-client-apis-rpc-client~1`
  * 89-91 `dsn~discovery-findservices-mandatory-ue-id~1`
  * 98-100 `dsn~discovery-findservices-instance-uri-matching~2`
  * 109-111 `dsn~discovery-findservices-error-empty-uri~1`
  * 118-120 `dsn~discovery-findservices-error-invalid-argument~2`
  * 127-129 `dsn~discovery-findservices-error-permission-denied~4`
  * 136-138 `dsn~discovery-client-findservices-error-notfound~3`
  * 280-282 `dsn~discovery-getservicetopics-wildcard-support~3`
  * 289-291 `dsn~discovery-getservicetopics-error-invalid-argument~2`
  * 298-300 `dsn~discovery-getservicetopics-error-permission-denied~4`
  * 307-309 `dsn~discovery-client-getservicetopics-error-notfound~3`
* up-l3/udiscovery/v3/service.adoc
  * 56-58 `dsn~discovery-query-evaluation-order~2`
  * 65-67 `dsn~discovery-query-visibility-filtering~2`
  * 92-94 `dsn~discovery-findservices-error-invalid~3`
  * 101-103 `dsn~discovery-findservices-error-permission~3`
  * 110-112 `dsn~discovery-findservices-error-notfound~3`
  * 124-126 `dsn~discovery-getservicetopics-error-invalid~3`
  * 133-135 `dsn~discovery-getservicetopics-error-permission~3`
  * 142-144 `dsn~discovery-getservicetopics-error-notfound~3`
  * 170-172 `dsn~discovery-recursive-authority-wildcard~2`
  * 179-181 `dsn~discovery-recursive-authority-wildcard-service~1`
  * 188-190 `dsn~discovery-recursive-local-first~3`
  * 197-199 `dsn~discovery-recursive-central~4`
  * 206-208 `dsn~discovery-recursive-async~5`
  * 215-217 `dsn~discovery-recursive-failed-branch-status~2`
  * 224-226 `dsn~discovery-recursive-failed-branch-stop~1`
  * 233-235 `dsn~discovery-recursive-async-ttl-timeout~1`
  * 242-244 `dsn~discovery-recursive-budget-propagation~2`
  * 253-255 `dsn~discovery-recursive-parent-child-identity~1`
  * 280-282 `dsn~discovery-recursive-parent-full-visibility-assured~1`
  * 289-291 `dsn~discovery-recursive-parent-permission-denied-failed-branch~1`
  * 298-300 `dsn~discovery-recursive-caller-visibility-at-child~1`
  * 307-309 `dsn~discovery-findservices-service-visibility-policy~2`
  * 316-318 `dsn~discovery-findservices-policy-unavailable-stop~1`
  * 325-327 `dsn~discovery-findservices-policy-unavailable-status~1`
  * 371-373 `dsn~discovery-recursive-internal~3`
  * 380-382 `dsn~discovery-cached-entry-no-zero-ttl-reexport~1`
  * 389-391 `dsn~discovery-recursive-merge-precedence~3`
  * 455-457 `dsn~discovery-setservicetopic-update~4`
  * 464-466 `dsn~discovery-setservicetopic-update-finite-entry-ttl~1`
  * 473-475 `dsn~discovery-setservicetopic-update-subsecond-not-sent~1`
  * 482-484 `dsn~discovery-setservicetopic-update-forever~2`
  * 491-493 `dsn~discovery-setservicetopic-remove~2`
  * 513-517 `def~discovery-concrete-topic-key~1`
  * 524-526 `dsn~discovery-inter-node-authority-qualification~2`
  * 533-538 `def~discovery-upward-candidate-set~1`
  * 545-547 `dsn~discovery-upward-replication-branch-winner~1`
  * 554-556 `dsn~discovery-reconciliation-snapshot-branch-winners~1`
  * 563-565 `dsn~discovery-upward-replication-last-winner-removed~1`
  * 572-574 `dsn~discovery-setservicetopic-receiver-update-own-slice~1`
  * 581-583 `dsn~discovery-setservicetopic-receiver-retention~1`
  * 590-592 `dsn~discovery-setservicetopic-receiver-remove~2`
  * 617-619 `dsn~discovery-setservicetopic-error-precedence~2`
  * 626-628 `dsn~discovery-setservicetopic-error-no-mutation~2`
  * 635-637 `dsn~discovery-setservicetopic-error-empty~1`
  * 653-655 `dsn~discovery-setservicetopic-error-duplicate-topic~1`
  * 671-673 `dsn~discovery-setservicetopic-error-invalid~4`
  * 680-682 `dsn~discovery-setservicetopic-descriptor-consistency~1`
  * 689-691 `dsn~discovery-setservicetopic-error-permission~3`
  * 698-700 `dsn~discovery-setservicetopic-error-notfound~4`
  * 814-816 `dsn~discovery-data-reconciliation-child~2`
  * 850-852 `dsn~discovery-data-reconciliation-replicator-api~3`
  * 859-861 `dsn~discovery-data-reconciliation-central-writes~1`
  * 879-881 `dsn~discovery-data-reconciliation-full-scope~1`
  * 888-890 `dsn~discovery-data-reconciliation-push-ordering~2`
  * 897-899 `dsn~discovery-data-reconciliation-abort-refetch~1`
  * 908-910 `dsn~discovery-data-reconciliation-data~4`
  * 917-919 `dsn~discovery-data-reconciliation-not-found~4`
  * 926-928 `dsn~discovery-data-reconciliation-failure-logged~1`
  * 935-937 `dsn~discovery-data-reconciliation-failure-keeps-cache~2`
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
  /-- Optional maximum caller level, distinct from explicit zero. -/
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
  /-- Creation of this version. For a decoded parent reply this is response creation,
  distinct from reception and any older source deadline carried in `metadataUntil`. -/
  origin : Nat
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
  ⟨i, created, received, earlier (limit created ttl.toNat) inner, inner,
    provenance, updateSeq, branchPriority, writer⟩

/-- Decode a parent response created at `created`. A pre-existing descriptor's earlier
absolute metadata horizon belongs in `sourceLimit`, never in the reply creation sample. -/
def fromFreshParent (created received : Nat) (ttl : UInt32) (i : Item)
    (updateSeq : Nat := 0) (branchPriority : Nat := 0)
    (sourceLimit : Option Nat := none) (writer : Nat := 0) : Entry :=
  fromParent created received ttl i .parentFresh updateSeq branchPriority sourceLimit writer

/-- A conforming parent copies the request's positive TTL. -/
def produced (request response : UInt32) : Bool := request > 0 && response == request

/-- Finite metadata always retains an absolute bound from this version's origin. -/
def Entry.bounded (e : Entry) : Bool :=
  match e.item with
  | .service _ => true
  | .topic t => t.ttl == 0 ||
      e.metadataUntil.any (· ≤ e.origin + t.ttl.toNat * 1000)

/-- Both independently measured horizons are half open. -/
def fresh (now : Nat) (e : Entry) : Bool :=
  (e.received ≤ now && e.untilMs.all (now < ·)) &&
    (e.origin ≤ e.received && e.bounded && e.metadataUntil.all (now < ·))

/-- Conservative metadata re-export. An unbounded finite descriptor is malformed. -/
def exportTopic (now : Nat) (t : Topic) (bound : Option Nat) : Option Topic :=
  match bound with
  | none => if t.ttl == 0 then some t else none
  | some stop =>
    let seconds := (stop - now) / 1000
    let ttl := if t.ttl == 0 then seconds else min t.ttl.toNat seconds
    if ttl == 0 || ttl > 0xffffffff then none else some { t with ttl := ttl.toUInt32 }

/-- Concrete authority of a deployed service node. -/
abbrev Host := { s : String // validHost s = true ∧ s ≠ "" ∧ s ≠ "*" }

/-- Deployment inputs for the current level. Missing parent designates the root. -/
structure Site where
  /-- Node identity within this hierarchy. -/
  host : Host
  /-- Authenticated adjacent parent. -/
  parent : Option Host
  /-- Stable priority per writer, with ID as the default total order. -/
  priority : Nat → Nat := id

/-- One canonical cross-authority key for reads, writes, deletion and reconciliation. -/
def exportKey (host : Host) (u : Uri) : Uri :=
  if u.host == "" then { u with host := host.val } else u

/-- Qualify the complete service or topic record before matching and deduplication. -/
def Entry.qualify (host : Host) (e : Entry) : Entry :=
  { e with item := match e.item with
    | .service u => .service (exportKey host u)
    | .topic t => .topic { t with uri := exportKey host t.uri } }

/-- Operation selector for FindServices and GetServiceTopics. -/
inductive Method where
  /-- FindServices (1). -/
  | find
  /-- GetServiceTopics (2). -/
  | topics
  deriving DecidableEq, Repr

/-- Result of evaluating the deployment's service policy for this caller and key. -/
inductive Visibility where
  /-- Caller may see this service. -/
  | visible
  /-- Caller may not see this service. -/
  | restricted
  /-- Required assessment could not be made. -/
  | unavailable
  deriving DecidableEq, Repr

/-- Invocation and deployment inputs. Topic permission and service visibility are independent. -/
structure Query where
  /-- Service handling the original request. -/
  site : Site
  /-- Per-instance decision for the original caller. -/
  policy : Uri → Visibility
  /-- Requested operation. -/
  method : Method
  /-- Absent input. -/
  pattern : Option Uri
  /-- Client flag. -/
  recursive : Bool
  /-- Handler authorization. -/
  permitted : Bool
  /-- Topic read level. -/
  level : UInt32
  /-- Incoming milliseconds. -/
  ttl : UInt32
  /-- Additional per-topic restrictions. -/
  hidden : List Uri := []
  /-- Recognition through the parent's reconciliation authorization context. -/
  parentReconciliation : Bool := false
  /-- Reply crosses an authority boundary even without recursion. -/
  interNode : Bool := false
  /-- Platform CAP ceiling. The full uint32 domain is the default deployment. -/
  maxLevel : UInt32 := 0xFFFFFFFF

/-- Checked operations at the RPC client boundary. -/
def checked (q : Query) : Bool := q.ttl != 0 && q.pattern.any Uri.valid

/-- Stage 1 additionally rejects wildcard service type for FindServices. -/
def valid (q : Query) : Bool :=
  checked q && (q.method == .topics || q.pattern.any (·.service != 65535))

/-- Reconciliation suppresses ascent for either recursive flag. -/
def isReconciliationRead (q : Query) : Bool :=
  q.method == .topics && q.parentReconciliation

/-- Ordinary recursive wildcard lookup only. -/
def ascends (q : Query) : Bool :=
  !isReconciliationRead q && q.recursive && q.pattern.any (·.host == "*")

/-- Pre-dispatch rejection only. Neither handler validation nor denial is a local outcome. -/
def stub (q : Query) : Option UCode :=
  if !checked q || (q.method == .find && q.recursive && !ascends q) then some .invalidArgument
  else none

/-- Pass the client's configured authority to the RPC layer. An empty configuration keeps
exact URI matching. The destination never supplies a default client authority. -/
def invoke (q : Query) (id now : Nat) (source : Uri) (args : Bytes)
    (localAuthority : String := "") : Except UCode Rpc.Slot :=
  match stub q with
  | some c => .error c
  | none =>
    let dest : Uri := ⟨q.site.host.val, 1, 1, 3, if q.method == .find then 1 else 2⟩
    let slot := Rpc.beginCall 0 id now
      { method := dest, source, micros := q.ttl.toNat * 1000, payload := some args,
        localAuthority }
    .ok (Rpc.drive slot 0 now (.submit .ok))

/-- Terminal history, even for a lost handle. Only `Slot.observed` records observation. -/
def committed (call : Except UCode Rpc.Slot) : Option Rpc.Delivery :=
  match call with
  | .error c => some (Rpc.Delivery.ofUCode c)
  | .ok s => match s.outcome with
    | some (.delivered d) => some d
    | _ => none

/-- Advance a submitted client call under the upstream admission and commitment rules. -/
def observe (call : Except UCode Rpc.Slot) (now : Nat) (event : Rpc.Action) :
    Except UCode Rpc.Slot :=
  call.map fun s => Rpc.drive s s.tenure now event

/-- Test the unmodified five-field pattern against concrete instances or valid topics. -/
def matchesItem (q : Query) (i : Item) : Bool :=
  q.pattern.any fun u => match q.method, i with
    | .find, .service a => a.reply && u.accepts a
    | .topics, .topic t => t.valid && u.accepts t.uri
    | _, _ => false

/-- A missing policy is a failure of the whole lookup, independent of other winners. -/
def assessable (q : Query) : Item → Bool
  | .service u => q.policy (exportKey q.site.host u) != .unavailable
  | .topic _ => true

/-- Apply visibility only to the winning record. -/
def allowed (q : Query) (x : Item) : Bool :=
  q.permitted && match x with
    | .service u => q.policy (exportKey q.site.host u) == .visible
    | .topic t => !(q.hidden.map (exportKey q.site.host)).contains (exportKey q.site.host t.uri) &&
        q.level ≤ t.permission.getD q.maxLevel && t.permission.getD q.maxLevel ≤ q.maxLevel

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

/-- A grant identifies the invoking child, destination, scope and actual creation sample. -/
structure Dispatch where
  /-- Authenticated service identity, never the calling application. -/
  child : Host
  /-- Adjacent server. -/
  parent : Host
  /-- Method in the forwarded call. -/
  method : Method
  /-- Exact forwarded search pattern. -/
  pattern : Option Uri
  /-- Creation on the incoming call's clock. -/
  created : Nat
  /-- Whole milliseconds granted. -/
  granted : Nat
  deriving DecidableEq

/-- Construct the largest representable positive grant, if one exists. -/
def issue (q : Query) (site : Site) (now deadline : Nat) : Option Dispatch :=
  if ascends q && now < deadline then
    site.parent.map fun p =>
      ⟨site.host, p, q.method, q.pattern, now, min (deadline - now) 0xffffffff⟩
  else none

/-- Evidence supplied by the authenticated channel for one specific outbound request. -/
structure Assurance where
  /-- Invocation whose visibility was assessed. -/
  request : Dispatch
  /-- Positive assurance covers every matching entry, including for an empty reply. -/
  fullScope : Bool

/-- One level of the recursive search, stored separately until the return traversal. -/
structure Level where
  /-- The responding node. -/
  site : Site
  /-- Its own input before merging the next level. -/
  rows : List Entry
  /-- Parent-hop evidence for this contribution. -/
  auth : Assurance
  /-- Explicit creation and receipt of the reply, or synchronous at return. -/
  reply : Option (Nat × Nat) := none

/-- Freeze the default return clock at completion of the branch, never at a later reread. -/
def Level.stamp (l : Level) (now : Nat) : Level :=
  { l with reply := some (l.reply.getD (now, now)) }

/-- Check every adjacent identity and exact grant, through the root, before stage 4. -/
def grantsValid (q : Query) (now deadline : Nat) (site : Site) : List Level → Bool
  | [] => !ascends q || site.parent.isNone
  | l :: ls =>
    let d := l.auth.request
    l.auth.fullScope && d.parent == l.site.host && d.created ≤ now &&
      issue q site d.created deadline == some d &&
      grantsValid q now (d.created + d.granted) l.site ls

/-- Whether this operation needs a cross-authority view of the key. -/
def qualifies (q : Query) : Bool :=
  isReconciliationRead q || q.interNode || ascends q || q.pattern.any (·.host != "")

/-- Empty keys are legal only at their local origin. -/
def localKey (e : Entry) : Bool :=
  e.key.host != "" || e.provenance == .localAuth || e.provenance == .directGrantee

/-- Explicit local references and their qualified aliases name the same local deployment. -/
def inContext (q : Query) (site : Site) (e : Entry) : Entry :=
  if qualifies q then e.qualify site.host
  else if e.key.host == site.host.val then
    { e with item := match e.item with
      | .service u => .service { u with host := "" }
      | .topic t => .topic { t with uri := { t.uri with host := "" } } }
  else e

/-- Contradictory descriptions of one writer version are not admissible evidence. -/
def agrees (e f : Entry) : Bool :=
  if e.key == f.key && e.provenance == f.provenance && e.writer == f.writer then
    e.branchPriority == f.branchPriority && (e.updateSeq != f.updateSeq || e == f)
  else true

/-- Common validation for materialized records, including refresh replacements. -/
def admitted (q : Query) (site : Site) (now : Nat) (e : Entry) : Bool :=
  fresh now e && matchesItem q e.item &&
    (!isReconciliationRead q || e.provenance.inBranch) &&
    e.branchPriority == site.priority e.writer

/-- Only eligible live rows participate in version agreement. -/
def inventory (q : Query) (site : Site) (now : Nat) (es : List Entry) : List Entry :=
  ((es.filter localKey).map (inContext q site)).filter fun e =>
    e.provenance != .parentFresh && admitted q site now e

/-- Conflicting live descriptions fail the lookup instead of hiding the disputed key. -/
def consistent (rows : List Entry) : Bool := rows.all fun e => rows.all (agrees e)

/-- Encode a winner before importing the wire value, intersecting the floored descriptor
with any earlier source bound. Response residence is local to the receiving node. -/
def encodeHop (child : Site) (created received grant : Nat) (e : Entry) : Option Entry :=
  (emit created e).map fun i =>
    fromFreshParent created received grant.toUInt32 i e.updateSeq (child.priority e.writer)
      e.metadataUntil e.writer

/-- A full-scope reply is either complete (possibly an assured miss) or a branch failure.
Transport deadlines are inclusive. Keep the encoded wire values as evidence, including
entries that age out in transit. Each receiving merge filters by its own sample time. -/
def returning (q : Query) (now : Nat) (child : Site) : List Level → Option (List Entry)
  | [] => some []
  | l :: ls =>
    let (created, received) := l.reply.getD (now, now)
    let d := l.auth.request
    let rows := inventory q l.site created l.rows
    if l.auth.fullScope && d.created ≤ created && created ≤ received && received ≤ now &&
        received ≤ d.created + d.granted && received ≤ created + d.granted && consistent rows
    then
      match returning q created l.site ls with
      | none => none
      | some parent =>
        let winners := unique (rows ++ parent.filter (fresh created))
        let encode := encodeHop child created received d.granted
        if winners.all fun e => (encode e).isSome then some (winners.filterMap encode)
        else none
    else none

/-- A completed path has ordered requests and fully encodable responses at every level. -/
def pathValid (q : Query) (now deadline : Nat) (site : Site) (path : List Level) : Bool :=
  grantsValid q now deadline site path &&
    decide (path.Pairwise fun a b => a.auth.request.created ≤ b.auth.request.created) &&
    (returning q now site path).isSome

/-- A failed local consistency check produces no usable candidates. The resolver reports
failure before testing emptiness, so this state is never interpreted as an assured miss. -/
def candidates (q : Query) (now : Nat) (es : List Entry) (path : List Level) : List Entry :=
  let rows := inventory q q.site now es
  if consistent rows then
    rows ++ ((returning q now q.site path).getD []).filter (admitted q q.site now)
  else []

/-- One winner per live, matching, in-scope key. Authorization follows selection. -/
def select (q : Query) (now : Nat) (es : List Entry) (path : List Level := []) : List Entry :=
  unique (candidates q now es path)

/-- Only valid concrete branch topics participate in upward agreement. -/
def branchRows (site : Site) (now : Nat) (es : List Entry) : List Entry :=
  ((es.filter localKey).map (Entry.qualify site.host)).filter fun e =>
    fresh now e && e.provenance.inBranch && e.branchPriority == site.priority e.writer &&
      match e.item with
      | .topic t => t.valid && t.uri.host != ""
      | .service _ => false

/-- Quarantine a contradictory key without affecting any other key. -/
def upwardCandidates (site : Site) (now : Nat) (es : List Entry) : List Entry :=
  let rows := branchRows site now es
  rows.filter fun e => consistent (rows.filter (·.key == e.key))

/-- Winner for a single canonical topic. -/
def upwardWinner (site : Site) (now : Nat) (k : Uri) (es : List Entry) : Option Entry :=
  bestForKey (exportKey site.host k) (upwardCandidates site now es)

/-- Complete topic projection. -/
def upwardReplicate (site : Site) (now : Nat) (es : List Entry) : List Entry :=
  unique (upwardCandidates site now es)

/-- Force branch scope before duplicate selection. -/
def reconciliationSnapshot (q : Query) (now : Nat) (es : List Entry) : List Entry :=
  select { q with method := .topics, parentReconciliation := true } now es

/-- Distinguish local renewal from a new fully assured parent contribution. -/
inductive Renewal where
  /-- Local, grantee or child writer. -/
  | branch (entry : Entry)
  /-- New read at the immediate parent, with its own authorization context. -/
  | upstream (auth : Assurance) (entry : Entry)

/-- Same-slot recency cannot be overridden by priority drift. -/
def refreshEligible (e f : Entry) : Bool :=
  if f.provenance == e.provenance && f.writer == e.writer then
    f.branchPriority == e.branchPriority &&
      (e == f || (e.updateSeq < f.updateSeq && e.origin ≤ f.origin))
  else f.writerOutranks e

/-- A finish hook dispatches synchronously on this sample. Check response creation and
reception against that very grant, retaining both earlier metadata and residence caps. -/
def renewalEntry (q : Query) (now budget : Nat) : Renewal → Option Entry
  | .branch e =>
    if e.provenance.inBranch && localKey e then some (inContext q q.site e) else none
  | .upstream auth e =>
    if auth.fullScope && issue q q.site now (now + budget) == some auth.request &&
        e.provenance == .parentFresh && auth.request.created ≤ e.origin &&
        e.origin ≤ e.received && e.received == now && e.key.host != "" then
      some { e with untilMs := earlier e.untilMs (some (e.origin + auth.request.granted)) }
    else none

/-- Verify a replacement against the actual winner and the entire admitted writer set. -/
def replacement (q : Query) (now budget : Nat) (pool : List Entry) (e : Entry)
    (r : Renewal) : Option Entry :=
  (renewalEntry q now budget r).filter fun f =>
    budget > 0 && f.key == e.key && admitted q q.site now f && refreshEligible e f &&
      pool.all (agrees f)

/-- An absent or rejected renewal retains the unrepresentable winner, failing the whole call. -/
def source (refresh : Entry → Option Renewal) (q : Query) (now budget : Nat)
    (pool : List Entry) (e : Entry) : Entry :=
  if (emit now e).isSome || budget == 0 then e
  else ((refresh e).bind (replacement q now budget pool e)).getD e

/-- Original visible winners. Hidden winners never trigger a substitution. -/
def visible (q : Query) (now : Nat) (es : List Entry) (path : List Level) : List Entry :=
  (select q now es path).filter fun e => allowed q e.item

/-- Wire sources after rechecking the visibility of every renewal. -/
def sources (refresh : Entry → Option Renewal) (q : Query) (now budget : Nat)
    (es : List Entry) (path : List Level) : List Entry :=
  ((visible q now es path).map (source refresh q now budget (candidates q now es path))).filter
    fun e => allowed q e.item

/-- Complete checked search, including scope, precedence and whole-call failure. -/
def resolveWith (refresh : Entry → Option Renewal) (q : Query) (now : Nat) (es : List Entry)
    (budget : Nat) (path : List Level := []) : Result :=
  let winners := select q now es path
  let ready := sources refresh q now budget es path
  let failure := if budget == 0 then UCode.deadlineExceeded else .unavailable
  if !valid q then .error .invalidArgument
  else if !q.permitted then .error .permissionDenied
  else if !pathValid q now (now + budget) q.site path ||
      !consistent (inventory q q.site now es) then .error failure
  else if winners.isEmpty then .error .notFound
  -- The clock check precedes stage 4. Zero dispatch budget still admits a timely answer.
  else if !winners.all (fun e => assessable q e.item) then .error .unavailable
  else if ready.isEmpty then .error .permissionDenied
  else if !ready.all (fun e => (emit now e).isSome) then .error failure
  else .data (ready.filterMap (emit now))

/-- No-refresh variant with the same admission checks. -/
def resolve (q : Query) (now : Nat) (es : List Entry) (budget : Nat)
    (path : List Level := []) : Result :=
  resolveWith (fun _ => none) q now es budget path

/-- Recognized branch-only response. -/
def reconciliationResolve (q : Query) (now : Nat) (es : List Entry) (budget : Nat) : Result :=
  resolve { q with method := .topics, parentReconciliation := true } now es budget

/-- Each parent reply, empty or nonempty, requires explicit evidence. -/
inductive Hop where
  /-- Non-root node along the branch. -/
  | parent (level : Level)
  /-- Root contribution. -/
  | root (level : Level)
  /-- Parent error or timeout. -/
  | failure (timedOut : Bool := false)
  /-- Complete with a budgeted renewal hook. -/
  | finish (refresh : Entry → Option Renewal := fun _ => none)

/-- One outstanding dispatch and the chronological sequence of contributions. -/
structure Search where
  /-- Original caller context. -/
  query : Query
  /-- Invocation epoch. -/
  createdAt : Nat
  /-- Last accepted sample. -/
  now : Nat
  /-- Unchanged absolute deadline. -/
  deadline : Nat
  /-- Original inventory. -/
  rows : List Entry
  /-- No further ascent required. -/
  complete : Bool
  /-- Immutable terminal outcome. -/
  result : Option Result := none
  /-- Outstanding grant, with its creation sample. -/
  dispatchedBudget : Option Dispatch := none
  /-- Immediate parent first. -/
  path : List Level := []

/-- Evidence of all consumed grants, with the exact child, scope and creation sample. -/
def Search.consumedDispatches (s : Search) : List Dispatch :=
  s.path.map (·.auth.request)

/-- Milliseconds remaining on the original invocation. -/
def remaining (s : Search) : Nat := s.deadline - s.now

/-- Stages 1 and 2 precede every dispatch. -/
def start (q : Query) (now : Nat) (rows : List Entry) (createdAt : Nat := now) : Search :=
  let complete := q.site.parent.isNone || !ascends q
  let deadline := createdAt + q.ttl.toNat
  let fail :=
    if !valid q then some (Result.error .invalidArgument)
    else if !q.permitted then some (.error .permissionDenied)
    else if !complete && deadline ≤ now then some (.error .deadlineExceeded)
    else none
  { query := q, createdAt, now, deadline, rows, complete, result := fail
    dispatchedBudget := if fail.isNone then issue q q.site now deadline else none }

/-- A capped RPC can expire before the incoming call. Equality still admits its reply. -/
def Search.parentExpired (s : Search) (t : Nat) : Bool :=
  s.dispatchedBudget.any fun d => d.created + d.granted < t

/-- Offer only a live grant while the incoming call has dispatch budget. -/
def outbound (s : Search) : Option Dispatch :=
  if s.result.isSome || s.complete || remaining s == 0 || s.parentExpired s.now then none
  else s.dispatchedBudget

/-- Close an unfinished branch without exposing any local results. -/
def Search.stop (s : Search) (c : UCode) : Search :=
  { s with result := some (.error c), dispatchedBudget := none }

/-- Accept a contribution only on the exact outstanding channel. -/
def receive (s : Search) (l : Level) (root : Bool) : Search :=
  if s.dispatchedBudget.isNone then s.stop .deadlineExceeded
  else if s.dispatchedBudget != some l.auth.request then s.stop .unavailable
  else if s.now > l.auth.request.created + l.auth.request.granted then s.stop .deadlineExceeded
  else if !l.auth.fullScope || l.auth.request.parent != l.site.host ||
      l.auth.request.granted == 0 ||
      l.site.parent.isNone != root then s.stop .unavailable
  else
    let next := issue s.query l.site s.now (l.auth.request.created + l.auth.request.granted)
    let path := (s.path ++ [l]).map fun a => if root then a.stamp s.now else a
    let t := { s with path, complete := root, dispatchedBudget := next }
    if !root && next.isNone then t.stop .deadlineExceeded
    else if root && (returning s.query s.now s.query.site path).isNone then
      t.stop (if s.now == s.deadline then .deadlineExceeded else .unavailable)
    else t

/-- Complete only after all required hops. An admitted root may arrive at equality. -/
def visit (s : Search) (now : Nat) (e : Hop) : Search :=
  let t := { s with now }
  if s.result.isSome || now < s.now then s
  else if now > s.deadline || (!s.complete && s.parentExpired now) then t.stop .deadlineExceeded
  else if s.complete then
    match e with
    | .finish refresh =>
      { t with result := some (resolveWith refresh s.query now s.rows (remaining t) s.path) }
    | _ => t
  else match e with
    | .parent l => receive t l false
    | .root l => receive t l true
    | .failure timedOut => t.stop (if timedOut then .deadlineExceeded else .unavailable)
    | .finish _ => t

/-- Clock-aware wrapper around `visit` (`client.adoc:64-68`): a failed
required read of the deadline clock (`wall = none`) expires a still-pending search immediately
with `DeadlineExceeded`. An observation at equality leaves a wait open only if neither
deadline has passed. -/
def visitTimed (s : Search) (wall : Option Nat) (e : Hop) : Search :=
  match wall with
  | none =>
    if s.result.isSome then s
    else { s with result := some (.error .deadlineExceeded), dispatchedBudget := none }
  | some now => visit s now e

/-! ### Event order separated from the deadline clock

`visitTimed` hands a wall sample straight to `visit`, whose old-time guard returns the unchanged
search when the reading is earlier than the last accepted one. Under a common wall clock that
step can be a lawful backward adjustment, and the event handed in (for example a current parent
failure) is then silently dropped. `visitClocked` names the deadline clock: a backward step of a
wall clock is honored and the current event is processed at the last accepted instant (time in
the search never moves backward), while a backward step of a receipt-anchored monotonic clock is
a detected rollback, a failed required time reading, which expires the pending search. A failed
read expires it as `visitTimed` does. A forward or equal reading is exactly `visit`. -/

/-- The declared deadline clock of a search. -/
inductive SearchClock where
  /-- Receipt-anchored monotonic time: it never lawfully steps backward. -/
  | monotonic
  /-- Common wall time with bounded conversion: it may lawfully step backward. -/
  | wall
  deriving DecidableEq, Repr

/-- Clock-aware `visit` with the deadline clock named and event order kept separate. -/
def visitClocked (clock : SearchClock) (s : Search) (reading : Option Nat) (e : Hop) :
    Search :=
  match reading with
  | none => visitTimed s none e
  | some now =>
    if s.result.isSome then s
    else if now < s.now then
      match clock with
      | .monotonic => s.stop .deadlineExceeded
      | .wall => visit s s.now e
    else visit s now e

/-- Grant computed from finer clock units before flooring. `nowFine` and `deadlineFine` are
samples in units of `1 / unit` millisecond. The remaining duration is subtracted first and only
then floored to whole milliseconds, so independently floored timestamps are never subtracted. A
remainder below one millisecond grants nothing: the dispatch is omitted. A positive grant is
capped at `0xffffffff`. -/
def issueFine (q : Query) (site : Site) (nowFine deadlineFine unit : Nat) : Option Dispatch :=
  let granted := (deadlineFine - nowFine) / unit
  if ascends q && 0 < unit && 0 < granted then
    site.parent.map fun p =>
      ⟨site.host, p, q.method, q.pattern, nowFine / unit, min granted 0xffffffff⟩
  else none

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
  /-- Authenticated class of this slice. -/
  provenance : Provenance := .childReplicated
  deriving DecidableEq, Repr

/-- Half-open registry lifetime `[invoked, expires)` (`service.adoc:581-583,747-751`):
expired at `now = expires`. -/
def current (now : Nat) (r : Row) : Bool :=
  r.invoked ≤ now && r.expires.all (now < ·) &&
    (limit r.invoked (r.info.ttl.toNat * 1000)).all (now < ·)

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

/-- A concrete one-record upward mutation, retaining original absolute validity. -/
inductive Delta where
  /-- Metadata insertion or change. -/
  | put (row : Row)
  /-- Remove a formerly transmitted topic. -/
  | remove (key : Uri)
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

/-- Removal targets identify keys without requiring an info message. -/
structure Write where
  /-- Concrete topic. -/
  key : Uri
  /-- Absent on a key-only request. Removal never inspects this field. -/
  info : Option Topic := none
  deriving DecidableEq, Repr

/-- Canonical well-shaped update payload. -/
def Write.put (t : Topic) : Write := ⟨t.uri, some t⟩

/-- Qualification of local grantee keys also applies to their removal keys. -/
def Write.canonical (host : Host) (x : Write) : Write :=
  ⟨exportKey host x.key, x.info.map fun t => { t with uri := exportKey host t.uri }⟩

/-- Wire validity before mutation. An inter-node sender must already have qualified the key. -/
def Write.valid (w : Writer) (del : Bool) (x : Write) : Bool :=
  x.key.topic && (!w.directChild || x.key.host != "") &&
    (del || x.info.any fun t => t.uri == x.key && t.valid)

/-- Authenticated slice class is fixed by the writer's role. -/
def Writer.kind (w : Writer) : Provenance :=
  if w.directChild then .childReplicated else .directGrantee

/-- Select the writer slice independently of other roles using the same numeric ID. -/
def Writer.owns (w : Writer) (r : Row) : Bool :=
  r.child == w.id && r.provenance == w.kind

/-- Delta target. -/
def Delta.key : Delta → Uri
  | .put r => r.info.uri
  | .remove k => k

/-- Capture a query's scope and the local revision at initiation, independent of wall time. -/
structure Sync where
  /-- Authenticated child. -/
  child : Nat
  /-- Authority of the exporting child node. -/
  exporter : Host
  /-- Requested scope. -/
  pattern : Uri
  /-- Number of push revisions when this read began. -/
  revision : Nat
  /-- Caller correlation for simultaneous fetches, independent of push revision. -/
  requestId : Nat := 0
  /-- Abort count of this exact child and scope when the request began. -/
  generation : Nat := 0
  deriving DecidableEq, Repr

/-- Local correlation includes the initiating token for either disposition. -/
inductive Refresh where
  /-- The optional earlier source limit is separate from any transport residence cap. -/
  | success (token : Sync) (items : List Topic) (fullScope : Bool) (origin : Nat)
      (sourceCapMs : Option Nat := none)
  /-- An assured miss is destructive only when its original revision remains current. -/
  | failure (token : Sync) (code : UCode) (fullScope : Bool)

/-- State at one node. Explicit history may be seeded from confirmed parent state. -/
structure Registry where
  /-- Deployment inputs. -/
  site : Site
  /-- Authoritative and replicated records. -/
  rows : List Row := []
  /-- Logged failures, newest first. -/
  errors : List UCode := []
  /-- Next periodic fetch by child. -/
  next : Nat → Nat := fun _ => 0
  /-- Poll interval. -/
  frequency : Nat := 1000
  /-- Ordered changes, newest first. Tombstones remain visible to overlapping queries. -/
  revisions : List (Nat × Uri) := []
  /-- Linearized read commits, newest first, separate from the push and deletion log. -/
  reads : List (Sync × Nat) := []
  /-- Aborted scopes requiring a new fetch. -/
  refetch : List (Nat × Uri) := []
  /-- Pending work, coalesced by canonical key. -/
  upward : List Delta := []
  /-- Last confirmed push version, invalidated if a parent read changes its slice. -/
  sent : Uri → Option Row := fun _ => none
  /-- Confirmed parent slice, retaining the actual narrowed lease installed at receipt. -/
  advertised : Uri → List Row := fun _ => []
  /-- Explicit losses survive coalescing into an unsent put, even across its expiry. -/
  withdrawals : List Uri := []
  /-- Persistent per-scope abort counters, independent of pushes and read commits. -/
  aborts : Nat → Uri → Nat := fun _ _ => 0
  /-- Latest explicit live-to-empty transition per canonical key since its last push.
  Unlike active work, this survives an empty pull while older reads may still commit. -/
  lossAt : Uri → Option Nat := fun _ => none
  /-- Last explicit retirement of a live source, even if another grantee survived.
  Protects against a delayed reply whose lease outlasts every remaining candidate. -/
  retiredAt : Uri → Option Nat := fun _ => none

/-- Project a stored row through the same lifetime and deployment checks as reads. -/
def Registry.rowEntry (s : Registry) (r : Row) : Entry :=
  fromParent r.invoked r.invoked 0 (.topic r.info) r.provenance r.invoked
    (s.site.priority r.child) r.expires r.child

/-- Convert the winner back to a sendable row with its tightest absolute source horizon. -/
def Entry.asRow (e : Entry) : Option Row :=
  match e.item with
  | .service _ => none
  | .topic t => some ⟨e.writer, t, e.origin, e.metadataUntil, e.provenance⟩

/-- Registry mutations and lookups use the very same branch winner. -/
def Registry.branchWinner (s : Registry) (now : Nat) (k : Uri) : Option Row :=
  (upwardWinner s.site now k (s.rows.map s.rowEntry)).bind Entry.asRow

/-- A source version counts only while its confirmed parent copy is still live. -/
def Registry.priorAdvertised (s : Registry) (now : Nat) (k : Uri) : Option Row :=
  let k := exportKey s.site.host k
  if (s.advertised k).any (current now) then s.sent k else none

/-- A narrowed push lease may have been extended by a parent read. Keep the successful
send as evidence even after its wire lease expires, until confirmed replacement or removal. -/
def Registry.mayHold (s : Registry) (now : Nat) (k : Uri) : Bool :=
  let key := exportKey s.site.host k
  (s.sent key).isSome || (s.advertised key).any (current now)

/-- Only explicit loss of a live winner creates a new removal. -/
def upwardRemovalNeeded (s after : Registry) (now : Nat) (k : Uri) : Bool :=
  s.mayHold now k && (s.branchWinner now k).isSome &&
    (after.branchWinner now k).isNone

/-- Compare confirmed history with the current winner, never with a queued put. -/
def Registry.change (s after : Registry) (now : Nat) (k : Uri) : Option Delta :=
  match after.branchWinner now k with
  | some r => if s.priorAdvertised now k == some r then none else some (.put r)
  | none =>
    let key := exportKey s.site.host k
    let retry := s.withdrawals.contains key ||
      (s.upward.contains (.remove key) && s.mayHold now k)
    if upwardRemovalNeeded s after now k || retry then some (.remove key) else none

/-- At most one new delta for each affected canonical key, and no root traffic. -/
def Registry.upwardChanges (s after : Registry) (now : Nat) (keys : List Uri) : List Delta :=
  if s.site.parent.isNone then []
  else ((distinctKeys keys).filterMap (s.change after now)).eraseDups

/-- An explicit edit dropped a live branch row. Passage of time alone cannot do this. -/
def Registry.retired (s : Registry) (now : Nat) (rows : List Row) (k : Uri) : Bool :=
  s.rows.any fun r => r.provenance.inBranch && current now r &&
    exportKey s.site.host r.info.uri == k && !rows.contains r

/-- A live parent lease extends past every remaining branch source. Even a surviving
winner may be too short to transmit before expiry. Compare both metadata and outer TTL. -/
def Registry.outlastsBranch (s : Registry) (now : Nat) (row : Row) : Bool :=
  let stop := earlier row.expires (limit row.invoked (row.info.ttl.toNat * 1000))
  current now row && !(upwardCandidates s.site now (s.rows.map s.rowEntry)).any fun e =>
    e.key == row.info.uri && earlier e.metadataUntil stop == stop

/-- Atomically commit a mutation and replace obsolete work for its affected keys only. -/
def Registry.commit (s : Registry) (now : Nat) (rows : List Row) (keys : List Uri)
    (writes : List (Nat × Uri)) : Registry :=
  let after := { s with rows, revisions := writes ++ s.revisions }
  let canon := exportKey s.site.host
  let affected := keys.map canon
  let kept := s.upward.filter fun d => !affected.contains (canon d.key)
  if s.site.parent.isNone then
    { after with upward := [], sent := fun _ => none, advertised := fun _ => []
                 withdrawals := [], lossAt := fun _ => none, retiredAt := fun _ => none }
  else
    let batch := s.upwardChanges after now keys
    let losses := batch.filterMap fun
      | .remove k => some k
      | .put _ => none
    let prior := affected.filter fun k => s.upward.contains (.remove k) && s.mayHold now k
    let lossAt := fun k =>
      if affected.contains k && (s.branchWinner now k).isSome &&
          (after.branchWinner now k).isNone then some now else s.lossAt k
    let retired := affected.filter (s.retired now rows)
    let retiredAt := fun k => if retired.contains k then some now else s.retiredAt k
    let exposed := retired.filter fun k => (s.advertised k).any (after.outlastsBranch now)
    { after with upward := kept ++ batch, lossAt, retiredAt
                 withdrawals := (losses ++ prior ++ exposed ++ s.withdrawals).eraseDups }

/-- Reset the local branch without losing knowledge of previously advertised keys. -/
def Registry.reset (s : Registry) (now : Nat) : Registry :=
  let keys := s.rows.map fun r => exportKey s.site.host r.info.uri
  let writes := s.rows.filterMap fun r =>
    if r.provenance == .childReplicated then some (r.child, r.info.uri) else none
  s.commit now [] keys writes

/-- RPC result paired with the new registry. -/
abbrev Mutation := Except UCode Unit × Registry

/-- Enforcement of authorization, distinct concrete keys and optional descriptors. -/
def validateBatch (s : Registry) (w : Writer) (del : Bool) (xs : List Write) : Option UCode :=
  let keys := xs.map fun x => exportKey s.site.host x.key
  if xs.isEmpty || !xs.all (Write.valid w del) || !decide keys.Nodup then some .invalidArgument
  else if !(w.directChild || w.grant) || !keys.all (fun k =>
      w.authorities.contains k.host ||
        (!w.directChild && k.host == s.site.host.val && w.authorities.contains ""))
    then some .permissionDenied
  else none

/-- Receiver lifetime is the earliest positive batch or nested TTL, measured from invocation. -/
def install (w : Writer) (now : Nat) (ttl : Option UInt32) (t : Topic) : Row :=
  let stop := ttl.map fun n => now + n.toNat * 1000
  ⟨w.id, t, now, earlier stop (limit now (t.ttl.toNat * 1000)), w.kind⟩

/-- Validate the entire batch before checking existence. A mixed deletion may roll back.
Every actual mutation, including a mixed deletion without rollback, enters the revision log. -/
def replicate (atomic : Bool) (w : Writer) (now : Nat) (ttl : Option UInt32)
    (batch : List Write) (s : Registry) : Mutation :=
  let del := ttl == some 0
  match validateBatch s w del batch with
  | some c => (.error c, s)
  | none =>
    let xs := batch.map (Write.canonical s.site.host)
    let keys := xs.map Write.key
    let existsKey := fun k => s.rows.any fun r =>
      w.owns r && exportKey s.site.host r.info.uri == k && current now r
    let missing := del && !keys.all existsKey
    let changed := if del then keys.filter existsKey else keys
    let keep := s.rows.filter fun r =>
      !(w.owns r && changed.contains (exportKey s.site.host r.info.uri))
    let put := if del then [] else (xs.filterMap Write.info).map (install w now ttl)
    let writes := if w.directChild then changed.map (w.id, ·) else []
    let after := s.commit now (put ++ keep) changed writes
    if missing then (.error .notFound, if atomic || changed.isEmpty then s else after)
    else (.ok (), after)

/-- An old delay promise cannot justify a later invocation outside its interval. -/
def delayedPayload (calcNow : Nat) (bound : Option Nat) (recv : Nat) (r : Row) : Option Topic :=
  if recv < calcNow then none
  else if (earlier r.expires (limit r.invoked (r.info.ttl.toNat * 1000))).isSome &&
      !bound.any (recv ≤ calcNow + ·) then none
  else reexportWithDelay calcNow bound r

/-- Withhold a finite put if its delay bound no longer holds through receipt. -/
def propagateDelayed (w : Writer) (calcNow : Nat) (bound : Option Nat) (recv : Nat)
    (parent : Registry) (d : Delta) : Mutation :=
  if !w.directChild then (.error .permissionDenied, parent)
  else match d with
  | .remove k => replicate true w recv (some 0) [⟨k, none⟩] parent
  | .put row =>
    match delayedPayload calcNow bound recv row with
    | none => (.error .deadlineExceeded, parent)
    | some t =>
      replicate true w recv (if t.ttl == 0 then none else some t.ttl) [.put t] parent

/-- Zero-delay convenience path. A later finite receipt needs a sufficient explicit bound. -/
def propagate (w : Writer) (now : Nat) (parent : Registry) (d : Delta)
    (bound : Option Nat := some 0) (recv : Nat := now) : Mutation :=
  propagateDelayed w now bound recv parent d

/-- Exact writer/key projection at the parent, including invocation time and actual expiry. -/
def slice (w : Writer) (k : Uri) (parent : Registry) : List Row :=
  parent.rows.filter fun r => w.owns r && r.info.uri == k

/-- Acknowledge only the affected key using the actual parent installation. -/
def applyAdvertisedDelta (s : Registry) (w : Writer) (d : Delta) (parent : Registry) :
    Registry :=
  let k := d.key
  let version := match d with
    | .put r => some r
    | .remove _ => none
  { s with upward := s.upward.filter (·.key != k)
           withdrawals := s.withdrawals.filter (· != k)
           lossAt := fun u => if u == k then none else s.lossAt u
           retiredAt := fun u => if u == k then none else s.retiredAt u
           sent := fun u => if u == k then version else s.sent u
           advertised := fun u => if u == k then slice w k parent else s.advertised u }

/-- Paired state at the ends of an authenticated replication link. -/
structure Link where
  /-- Sender. -/
  sender : Registry
  /-- Receiver. -/
  parent : Registry
  /-- Parent's authentication of this sender. -/
  writer : Writer

/-- Recheck the key when either its last pushed source (`s.sent k`) or its narrowed parent wire
lease (`s.advertised k`) has expired, even with no queued edit. A failed attempt leaves the
expired source in place for retry, except that `.remove` returning `.notFound` confirms the
parent already holds no live row for `k` and converges cleanly via `applyAdvertisedDelta`. -/
def Link.transmit (l : Link) (calcNow : Nat) (bound : Option Nat) (recv : Nat) (k : Uri) : Link :=
  let s := l.sender
  let k := exportKey s.site.host k
  let pending := s.upward.any (·.key == k) || s.withdrawals.contains k
  let expired := ((s.sent k).any fun r => r.invoked ≤ calcNow && !current calcNow r) ||
    ((s.advertised k).any fun r => r.invoked ≤ calcNow && !current calcNow r)
  if s.site.parent != some l.parent.site.host || !(pending || expired) then l
  else match s.change s calcNow k with
  | none => { l with sender := { s with upward := s.upward.filter (·.key != k) } }
  | some d =>
    match d, propagateDelayed l.writer calcNow bound recv l.parent d with
    | .remove _, (.error .notFound, p) =>
      { l with parent := p, sender := applyAdvertisedDelta s l.writer d p }
    | _, (.error _, _) => l
    | _, (.ok _, p) => { l with parent := p, sender := applyAdvertisedDelta s l.writer d p }

/-- Start a fetch at the current push revision. Concurrent queries on the same child and
pattern use distinct caller-supplied request IDs. An unambiguous single read can use zero. -/
def beginSync (s : Registry) (child : Nat) (exporter : Host) (pattern : Uri)
    (requestId : Nat := 0) : Sync :=
  let key := exportKey exporter pattern
  ⟨child, exporter, key, s.revisions.length, requestId, s.aborts child key⟩

/-- Only child-replicated rows belong to this scope, never a grantee's own slice. -/
def owned (q : Sync) (r : Row) : Bool :=
  r.provenance == .childReplicated && r.child == q.child &&
    q.pattern.accepts (exportKey q.exporter r.info.uri)

/-- The log is newest first. Inspect exactly the changes since query initiation. -/
def superseded (q : Sync) (s : Registry) : Bool :=
  q.revision > s.revisions.length ||
    (s.revisions.take (s.revisions.length - q.revision)).any fun p =>
      p.1 == q.child && q.pattern.accepts p.2

/-- Re-fetch an aborted scope even if the periodic poll for that child is not due. -/
def retryScope (q : Sync) (s : Registry) (c : UCode) : Registry :=
  { s with errors := c :: s.errors
           refetch := (q.child, q.pattern) :: s.refetch.erase (q.child, q.pattern)
           aborts := fun i k =>
             if i == q.child && k == q.pattern then s.aborts i k + 1 else s.aborts i k }

/-- All rows of a successful snapshot must be concrete, in scope and distinct. -/
def snapshotValid (q : Sync) (xs : List Topic) : Bool :=
  !xs.isEmpty && decide (xs.map Topic.uri).Nodup &&
    xs.all fun t => t.valid && t.uri.host != "" && q.pattern.accepts t.uri

/-- Preserve any earlier finite source bound independently of response arrival time. -/
def snapshotRows (q : Sync) (now origin : Nat) (cap : Option Nat) (xs : List Topic) : List Row :=
  (xs.map fun t =>
    let stop := earlier (cap.map (origin + ·)) (limit origin (t.ttl.toNat * 1000))
    Row.mk q.child t origin stop .childReplicated).filter (current now)

/-- Replace one entire scope at its correlated completion. The registry serializes read
commits in completion order, recording the query and clock even on an empty flush. Only
intervening mutations enter the independent push revision log. -/
def replaceScope (q : Sync) (now : Nat) (s : Registry) (xs : List Row) : Registry :=
  let old := s.rows.filter (owned q)
  let other := s.rows.filter fun r => !owned q r
  let keys := (old ++ xs).map (·.info.uri)
  let next := s.commit now (xs ++ other) keys []
  let scope := (q.child, q.pattern)
  let refetch := if q.generation == s.aborts q.child q.pattern then
      s.refetch.filter (· != scope)
    else s.refetch
  { next with reads := (q, now) :: s.reads, refetch }

/-- Check correlation, authorization and ordering before replacement or destructive miss. -/
def reconcile (q : Sync) (now : Nat) (s : Registry) (r : Refresh) : Registry :=
  match r with
  | .failure token c full =>
    if token != q || !q.pattern.valid then retryScope q s .invalidArgument
    else if c != .notFound || !full then { s with errors := c :: s.errors }
    else if superseded q s then retryScope q s c
    else { replaceScope q now s [] with errors := c :: s.errors }
  | .success token xs full origin cap =>
    if token != q || !q.pattern.valid then retryScope q s .invalidArgument
    else if !full then { s with errors := .permissionDenied :: s.errors }
    else if superseded q s then retryScope q s .aborted
    else if origin > now || !snapshotValid q xs then retryScope q s .invalidArgument
    else replaceScope q now s (snapshotRows q now origin cap xs)

/-- Periodic fetch, change-driven fetch or an outstanding retry of this exact scope. -/
def resync (changed : Bool) (q : Sync) (now : Nat) (s : Registry) (r : Refresh) : Registry :=
  if changed || now ≥ s.next q.child || s.refetch.contains (q.child, q.pattern) then
    let next := fun i => if i == q.child then now + s.frequency else s.next i
    reconcile q now { s with next } r
  else s

/-- Re-arm work when a live snapshot predating an explicit loss reappears. Use the
response creation sample, including a possible pre-loss read in the same millisecond.
A later version or an expiry alone cannot start a withdrawal. -/
def Registry.restored (s : Registry) (w : Writer) (now : Nat) (p : Registry) : List Uri :=
  (p.rows.filter fun row => w.owns row && current now row &&
    ((s.lossAt row.info.uri).any (row.invoked ≤ ·) ||
      ((s.retiredAt row.info.uri).any (row.invoked ≤ ·) && s.outlastsBranch now row))).map
        (·.info.uri)

/-- The old slice supplies keys lost in a flush. The new slice includes newly installed keys.
Only changed writer slices with live winners need a new put. -/
def Link.repairKeys (l : Link) (now : Nat) (p : Registry) : List Uri :=
  ((l.parent.rows ++ p.rows).map (·.info.uri)).filter fun k =>
    k.host != "" && slice l.writer k p != l.sender.advertised k &&
      (l.sender.branchWinner now k).isSome

/-- Record the actual lease, invalidate changed push evidence and preserve explicit losses.
An empty slice retires active withdrawals without erasing their history. -/
def Link.observed (l : Link) (now : Nat) (p : Registry) : Registry :=
  let actual := fun k => slice l.writer k p
  let sent := fun k => if actual k == l.sender.advertised k then l.sender.sent k else none
  let due := l.sender.withdrawals.filter fun k => !(actual k).isEmpty
  let withdrawals := (due ++ l.sender.restored l.writer now p).eraseDups
  { l.sender with advertised := actual, sent, withdrawals }

/-- Install the read unmodified. Recompute only the queue against the observed parent,
coalescing by canonical key. A pull never acknowledges a put or creates a push revision. -/
def Link.pull (l : Link) (q : Sync) (now : Nat) (r : Refresh) : Link :=
  let p := reconcile q now l.parent r
  let s := l.observed now p
  let work := (s.commit now s.rows (l.repairKeys now p) []).upward
  { l with parent := p, sender := { s with upward := work } }

/-- Operations on one link, including both directions of reconciliation. -/
inductive Link.Event where
  /-- A local or lower-node write, including deletion. -/
  | write (w : Writer) (time : Nat) (ttl : Option UInt32) (xs : List Write)
  /-- A read of a lower node. -/
  | read (q : Sync) (time : Nat) (r : Refresh)
  /-- A read at the parent. -/
  | pull (q : Sync) (time : Nat) (r : Refresh)
  /-- A possibly delayed push. -/
  | send (time : Nat) (delay : Option Nat) (recv : Nat) (key : Uri)

/-- A root has no outgoing link. Sender-side writes here use the atomic deletion policy. -/
def Link.step (l : Link) (event : Link.Event) : Link :=
  if l.sender.site.parent.isNone then l else
    match event with
    | .write w n ttl xs => { l with sender := (replicate true w n ttl xs l.sender).2 }
    | .read q n r => { l with sender := reconcile q n l.sender r }
    | .pull q n r => l.pull q n r
    | .send t b recv k => l.transmit t b recv k

end UPProtocol.Execution.Discovery
