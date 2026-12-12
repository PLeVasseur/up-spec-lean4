import UPProtocol.Spec.Execution.Wire

/-!
# Discovery from local service through root

## Main definitions
An operation has one deadline. Only `finish` exposes a completed search.
`replicate` and `reconcile` act on child-owned rows independently of recursive cache copies.

## up-spec References
* up-l3/udiscovery/v3/client.adoc:89-116,139,167-182
* up-l3/udiscovery/v3/service.adoc:48-158,185-250,278-350
* up-core-api/uprotocol/core/udiscovery/v3/{udiscovery,udiscovery_replicator}.proto
-/

namespace UPProtocol.Execution.Discovery

/-- ServiceTopicInfo including the nested service descriptor and its lifetime. -/
structure Topic where
  /-- Topic URI. -/
  uri : Uri
  /-- Topic name, with id given by the resource. -/
  name : String
  /-- Protobuf message name. -/
  message : String
  /-- Minimum read permission. -/
  permission : UInt32
  /-- Payload format tag. -/
  format : UInt32
  /-- Seconds. Zero is indefinite. -/
  ttl : UInt32
  deriving DecidableEq, Repr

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
  /-- Absolute inclusive expiry. -/
  untilMs : Option Nat
  deriving DecidableEq, Repr

-- SPEC-GAP [A04-S09,A04-S20]: Separate transport residence from the defensive zero case.
/-- Parent cache input. The origin policy optionally charges transit against both bounds. -/
def fromParent (chargeTransit : Bool) (sent received : Nat) (ttl : UInt32) (i : Item) :
    Entry :=
  let base := if chargeTransit then sent else received
  let inner := match i with
    | .service _ => none
    | .topic t => limit base (t.ttl.toNat * 1000)
  ⟨i, received, earlier (limit base ttl.toNat) inner⟩

/-- A conforming parent copies the request's positive TTL. -/
def produced (request response : UInt32) : Bool := request > 0 && response == request

/-- Receipt and both bounds apply when reading. -/
def fresh (now : Nat) (e : Entry) : Bool :=
  e.received ≤ now && e.untilMs.all (now ≤ ·)

-- SPEC-GAP [A04-S12]: Never convert a finite subsecond remainder to the forever sentinel.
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
  deriving DecidableEq, Repr

/-- Service-level restrictions. Reject the empty FindServices URI too. -/
def valid (q : Query) : Bool :=
  q.ttl != 0 && q.pattern.any fun u =>
    q.method == .topics || (u.service != 65535 && u != ⟨"", 0, 0, 0, 0⟩)

/-- Recursive traversal requires an exact wildcard authority. -/
def ascends (q : Query) : Bool := q.recursive && q.pattern.any (·.host == "*")

/-- The stub checks the caller rule before dispatch. -/
def stub (q : Query) : Option UCode :=
  if !valid q || (q.recursive && !ascends q) then some .invalidArgument
  else if !q.permitted then some .permissionDenied else none

/-- Type and URI match. FindServices ignores the resource on the search URI. -/
def matchesItem (q : Query) (i : Item) : Bool :=
  q.pattern.any fun u => match q.method, i with
    | .find, .service a => ({ u with resource := a.resource } : Uri).accepts a
    | .topics, .topic t => u.accepts t.uri
    | _, _ => false

/-- Authorization on a selected record. -/
def allowed (q : Query) : Item → Bool
  | .service _ => q.permitted
  | .topic t => q.permitted && q.level ≥ t.permission

-- SPEC-GAP [A04-S10]: Retain whole records in local-first order. Reversing gives root-first.
/-- Deduplicate by key before authorization, without blending metadata. -/
def unique : List Item → List Item
  | [] => []
  | i :: rest => i :: (unique rest).filter (·.key != i.key)

/-- Invalid and denied outcomes carry no data. -/
inductive Result where
  /-- Terminal RPC failure. -/
  | error (code : UCode)
  /-- Typed successful payload. -/
  | data (items : List Item)
  deriving DecidableEq, Repr

-- SPEC-GAP [A04-S11]: Validate, check invocation rights, then deny a restricted union.
/-- Resolve the complete list under the selected consistency and authorization policy. -/
def resolve (q : Query) (items : List Item) : Result :=
  if !valid q then .error .invalidArgument
  else if !q.permitted then .error .permissionDenied
  else if items.isEmpty then .error .notFound
  else if items.all (allowed q) then .data items else .error .permissionDenied

/-- Evaluate the pattern against live results after completing the search. -/
def select (q : Query) (now : Nat) (es : List Entry) : List Item :=
  unique (((es.filter (fresh now)).map Entry.item).filter (matchesItem q))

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

-- SPEC-GAP [A04-S22]: Propagate failure instead of answering from incomplete data.
/-- Keep one total deadline and defer an early return even after a local hit. -/
def visit (s : Search) (now : Nat) (e : Hop) : Search :=
  let t := { s with now }
  if s.result.isSome || now < s.now then s
  else if now > s.deadline then { t with result := some (.error .deadlineExceeded) }
  else if s.complete then
    match e with
    | .finish => { t with result := some (resolve s.query (select s.query now s.rows)) }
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

/-- Actor scoped to one authenticated authority. -/
structure Writer where
  /-- Provenance. -/
  id : Nat
  /-- Writable authority. -/
  host : String
  /-- Authenticated adjacent service in the hierarchy. -/
  directChild : Bool
  /-- Deployment-specific authorization. -/
  grant : Bool := false
  deriving Repr

/-- One RPC status, with Unit representing the empty success response. -/
abbrev Mutation := Except UCode Unit × List Row

-- SPEC-GAP [A04-S18]: Atomic and best-effort readings differ for mixed removal.
/-- Check the complete request before mutating the selected writer slice. -/
def replicate (atomic : Bool) (w : Writer) (now : Nat) (ttl : Option UInt32)
    (batch : List Topic) (old : List Row) : Mutation :=
  let keys := batch.map Topic.uri
  let owns := fun (r : Row) => r.child == w.id && keys.contains r.info.uri
  let live := old.filter (current now)
  let missing := keys.any fun k => !live.any (fun r => r.child == w.id && r.info.uri == k)
  let other := live.filter fun r => !owns r
  if keys.isEmpty || !keys.all Uri.topic || !decide keys.Nodup then (.error .invalidArgument, old)
  else if !(w.directChild || w.grant) || !keys.all (·.host == w.host) then
    (.error .permissionDenied, old)
  else if ttl == some 0 then
    if missing then (.error .notFound, if atomic then old else other) else (.ok (), other)
  else
    let stop := ttl.map fun n => now + n.toNat * 1000
    (.ok (), batch.map (fun i => ⟨w.id, i, now, stop⟩) ++ other)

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

/-- Persistent cache, resynchronization schedule and diagnostics. -/
structure Registry where
  /-- Child data. -/
  rows : List Row := []
  /-- Failure log. -/
  errors : List UCode := []
  /-- Next periodic poll. -/
  next : Nat := 0
  /-- Configured reconciliation interval. -/
  frequency : Nat := 1000
  /-- Parent resync requests by originating child. -/
  upward : List Nat := []
  deriving Repr

/-- Test child and pattern together, independently of other provenances. -/
def owned (q : Sync) (r : Row) : Bool :=
  r.child == q.child && q.pattern.accepts r.info.uri

-- SPEC-GAP [A04-S19]: A complete snapshot also removes absent members of the queried slice.
/-- Reconcile returned records or log a failure and flush only an authoritative miss. -/
def reconcile (snapshot : Bool) (q : Sync) (now : Nat) (s : Registry) (r : Refresh) :
    Registry :=
  let other := s.rows.filter fun x => !owned q x
  match r with
  | .failure code =>
    { s with errors := code :: s.errors, rows := if code = .notFound then other else s.rows }
  | .success items =>
    let validRows := items.filter fun i => q.pattern.accepts i.uri
    let keep := s.rows.filter fun x =>
      !owned q x || (!snapshot && !validRows.any (·.uri == x.info.uri))
    let updated := validRows.map fun i =>
      Row.mk q.child i now (limit now (i.ttl.toNat * 1000))
    { s with rows := updated ++ keep }

/-- A change forces an immediate upward refresh. Otherwise respect the deployment interval. -/
def resync (changed snapshot : Bool) (q : Sync) (now : Nat) (s : Registry) (r : Refresh) :
    Registry :=
  if changed || now ≥ s.next then
    reconcile snapshot q now
      { s with next := now + s.frequency, upward := s.upward ++ [q.child] } r
  else s

end UPProtocol.Execution.Discovery
