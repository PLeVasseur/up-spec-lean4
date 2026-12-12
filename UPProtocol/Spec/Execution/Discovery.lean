import UPProtocol.Spec.Execution.Wire

/-!
# Discovery from local service through root

## Main definitions
An operation has one deadline. Only `finish` exposes a completed search.
`replicate` and `reconcile` act on child-owned rows independently of recursive cache copies.

## up-spec References
* up-l3/udiscovery/v3/client.adoc:57-139,162-212
* up-l3/udiscovery/v3/service.adoc:48-174,201-282,315-393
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

-- SPEC-GAP [A09-S09] uoptions.proto:220-290 has no payload format field.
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

/-- Intersect two inclusive expiry times. -/
def earlier : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | a, none => a
  | none, b => b

/-- Read-only recursive copy or local record. -/
structure Entry where
  /-- Complete selection unit. -/
  item : Item
  /-- No hit before receipt. -/
  received : Nat
  /-- Local cache residence including any RPC cap. -/
  untilMs : Option Nat
  /-- Independent metadata horizon retained for emission. -/
  metadataUntil : Option Nat
  deriving DecidableEq, Repr

-- SPEC-GAP [A09-S11] W637 leaves the recursive transit origin open.
/-- Parent cache input. The origin policy optionally charges transit against both bounds. -/
def fromParent (chargeTransit : Bool) (sent received : Nat) (ttl : UInt32) (i : Item) :
    Entry :=
  let base := if chargeTransit then sent else received
  let inner := match i with
    | .service _ => none
    | .topic t => limit base (t.ttl.toNat * 1000)
  ⟨i, received, earlier (limit base ttl.toNat) inner, inner⟩

/-- A conforming parent copies the request's positive TTL. -/
def produced (request response : UInt32) : Bool := request > 0 && response == request

/-- Receipt and both bounds apply when reading. -/
def fresh (now : Nat) (e : Entry) : Bool :=
  e.received ≤ now && e.untilMs.all (now ≤ ·)

-- SPEC-GAP [A09-S11] Never convert a finite subsecond remainder to the forever sentinel.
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
  deriving DecidableEq, Repr

/-- Service-level restrictions. Reject the empty FindServices URI too. -/
def valid (q : Query) : Bool :=
  q.ttl != 0 && q.pattern.any fun u =>
    u.valid && (q.method == .topics || u.service != 65535)

/-- Recursive traversal requires an exact wildcard authority. -/
def ascends (q : Query) : Bool := q.recursive && q.pattern.any (·.host == "*")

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

/-- Deduplicate by key before authorization, without blending metadata. -/
def unique : List Entry → List Entry
  | [] => []
  | i :: rest => i :: (unique rest).filter (·.key != i.key)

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

/-- Return every visible result. Do not substitute an older copy for a restricted local one.
A live subsecond limit cannot be represented, so fail the response without a false miss. -/
def resolve (q : Query) (now : Nat) (items : List Entry) : Result :=
  let visible := items.filter (fun e => allowed q e.item)
  if !valid q then .error .invalidArgument
  else if !q.permitted then .error .permissionDenied
  else if items.isEmpty then .error .notFound
  else if visible.isEmpty then .error .permissionDenied
  else match visible.mapM (emit now) with
    | none => .error .unavailable
    | some xs => .data xs

/-- Keep the nearest complete live record, including its absolute metadata bound. -/
def select (q : Query) (now : Nat) (es : List Entry) : List Entry :=
  unique (es.filter fun e => fresh now e && matchesItem q e.item)

/-- One parent step or explicit termination at the root. -/
inductive Hop where
  /-- Another non-root node answered. -/
  | parent (rows : List Entry)
  /-- Root answered. -/
  | root (rows : List Entry)
  /-- Early upstream failure. -/
  | failure
  /-- Try to return. -/
  | finish
  deriving Repr

/-- Search state between visits. -/
structure Search where
  /-- Original query binds method, access and pattern across all visits. -/
  query : Query
  /-- Last accepted sample. -/
  now : Nat
  /-- Absolute invocation deadline. -/
  deadline : Nat
  /-- Local-to-root accumulation. -/
  rows : List Entry
  /-- Local-only or root reached. -/
  complete : Bool
  /-- Returned only once. -/
  result : Option Result := none
  deriving Repr

/-- The handler may receive a nonrecursive effective search despite the caller flag. -/
def start (q : Query) (now : Nat) (rows : List Entry) (root : Bool) : Search :=
  let fail := if !valid q then some (Result.error .invalidArgument)
              else if !q.permitted then some (.error .permissionDenied) else none
  ⟨q, now, now + q.ttl.toNat, rows, root || !ascends q, fail⟩

/-- Milliseconds remaining to visit the next node. -/
def remaining (s : Search) : Nat := s.deadline - s.now

/-- Start a parent request only with a positive remainder of the original budget. -/
def outbound (s : Search) : Option Nat :=
  if s.result.isSome || s.complete || remaining s == 0 then none else some (remaining s)

/-- Keep one total deadline and defer an early return even after a local hit. -/
def visit (s : Search) (now : Nat) (e : Hop) : Search :=
  let t := { s with now }
  if s.result.isSome || now < s.now then s
  else if now > s.deadline then { t with result := some (.error .deadlineExceeded) }
  else if s.complete then
    match e with
    | .finish => { t with result := some (resolve s.query now (select s.query now s.rows)) }
    | _ => t
  else match e with
    | .parent rows => { t with rows := s.rows ++ rows }
    | .root rows => { t with rows := s.rows ++ rows, complete := true }
    | .failure => { t with result := some (.error .unavailable) }
    | .finish => t

/-- Registry row, kept separate from the recursive parent cache. -/
structure Row where
  /-- Owner's authenticated identity. -/
  child : Nat
  /-- Replicated payload. -/
  info : Topic
  /-- Origin of the outer lease. -/
  invoked : Nat
  /-- Omission means forever. -/
  expires : Option Nat
  deriving DecidableEq, Repr

/-- Registry eviction uses invocation time, independent of recursive receipt. -/
def current (now : Nat) (r : Row) : Bool :=
  r.invoked ≤ now && r.expires.all (now ≤ ·)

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

-- W637 explicitly permits implementation-defined rollback for a mixed delete.
/-- Check the complete request before mutating the selected writer slice. -/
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

/-- A child response or a reconciliation failure. -/
inductive Refresh where
  /-- Data returned. -/
  | success (items : List Topic)
  /-- Query failed. -/
  | failure (code : UCode)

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

/-- Replace exactly the authenticated child slice. A miss flushes it and logs the error. -/
def reconcile (q : Sync) (now : Nat) (s : Registry) (r : Refresh) : Registry :=
  let old := s.rows.filter (owned q)
  let other := s.rows.filter fun x => !owned q x
  match r with
  | .failure code =>
    { s with
      errors := code :: s.errors
      rows := if code = .notFound then other else s.rows
      upward := if code = .notFound then s.upward ++ changes old [] else s.upward }
  | .success items =>
    let validRows := items.filter fun i => i.valid && q.pattern.accepts i.uri
    let updated := validRows.map fun i =>
      Row.mk q.child i now (limit now (i.ttl.toNat * 1000))
    { s with rows := updated ++ other, upward := s.upward ++ changes old updated }

/-- Change-driven or periodic reconciliation. Only the queried child's due time advances. -/
def resync (changed : Bool) (q : Sync) (now : Nat) (s : Registry) (r : Refresh) :
    Registry :=
  if changed || now ≥ s.next q.child then
    let next := fun i => if i == q.child then now + s.frequency else s.next i
    reconcile q now { s with next } r
  else s

end UPProtocol.Execution.Discovery
