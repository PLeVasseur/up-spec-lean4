import UPProtocol.Spec.Execution.Wire

/-!
# uTwin managed ingress and per-topic GetLastMessages

## Main definitions
The cache represents arrival order. `keepNewest` is a separate consumer policy.
`encode` projects to response records. `payload` and `publicationFields` give the modeled
Publish profile as format-neutral schema fields (`UPProtocol.Basics.Field`); the serialized
wire format that renders them is chosen by the binding, not here.

## up-spec References
* up-l3/utwin/v2/README.adoc:146-157,224-226,256-280,331-359,387-398,452-506
  (`req~utwin-store-last-published-event~2`, `req~utwin-replacement-failure-invalidates-prior~1`,
  `dsn~utwin-getlastmessages-nonconcrete-topic-rejected~1`, `dsn~utwin-getlastmessages-notfound~2`)
* up-core-api/uprotocol/core/utwin/v2/utwin.proto:32-75
* up-core-api/uprotocol/v1/{uri,umessage,uattributes,uuid,ustatus}.proto
-/

namespace UPProtocol.Execution.Twin

/-- Decoded Publish with source key, UUID timestamp and optional bytes. -/
structure Publication where
  /-- Publisher's source. -/
  topic : Uri
  /-- UUIDv7. -/
  id : Id
  /-- Service class. -/
  priority : UPriority := .cs1
  /-- Wire milliseconds. -/
  ttl : UInt32 := 0
  /-- A present body always carries its encoding, even for zero bytes. -/
  data : Option (UInt16 × Bytes) := none
  deriving DecidableEq, Repr

/-- Combine independent descriptor fields at decode time. Reject both presence mismatches. -/
def fromFields (base : Publication) : Option UInt16 → Option Bytes → Option Publication
  | none, none => some { base with data := none }
  | some e, some b => some { base with data := some (e, b) }
  | _, _ => none

/-- Remaining Publish checks for this untargeted profile. -/
def Publication.valid (p : Publication) : Bool := p.topic.topic && p.id.valid

/-- Map from full topic URI to most recent publication. -/
abbrev Cache := Uri → Option Publication

/-- No retained messages. -/
def empty : Cache := fun _ => none

/-- Every arrival replaces the corresponding slot, irrespective of timestamp. -/
def receive (c : Cache) (p : Publication) : Cache :=
  fun k => if k = p.topic then some p else c k

/-- Last arrival for this key by a reverse scan, independent of the cache. -/
def last (k : Uri) (ps : List Publication) : Option Publication :=
  ps.reverse.find? (fun p => decide (k = p.topic))

/-- Storage disposition of a received publication, distinct from a later eviction. -/
inductive Storage where
  /-- The new publication is retained. -/
  | stored
  /-- The new publication supersedes any prior value but cannot be retained. -/
  | failed
  deriving DecidableEq, Repr

/-- Cache events include memory pressure and nonpersistent restart. -/
inductive Event where
  /-- Local or Streamer-delivered publication. -/
  | ingress (p : Publication) (storage : Storage)
  /-- Copy of an already received message. -/
  | egress (p : Publication)
  /-- Remove a managed entry. -/
  | evict (k : Uri)
  /-- Replay a persistent image in order. -/
  | restore (saved : List Publication)
  /-- Empty volatile storage. -/
  | restart

/-- Only valid, managed arrivals supersede the old entry, even when storage fails. -/
def ingest (managed : List Uri) (c : Cache) (p : Publication) (storage : Storage) : Cache :=
  if p.valid && managed.contains p.topic then
    match storage with
    | .stored => receive c p
    | .failed => fun k => if k = p.topic then none else c k
  else c

/-- Restore by source, never by an untrusted external map key. -/
def step (managed : List Uri) (c : Cache) : Event → Cache
  | .ingress p result => ingest managed c p result
  | .egress _ => c
  | .evict k => fun u => if k = u then none else c u
  | .restore saved => saved.foldl (fun t p => ingest managed t p .stored) empty
  | .restart => empty

/-- Opt-in consumer policy. Equal timestamps still use arrival order. -/
def keepNewest (c : Cache) (p : Publication) : Cache :=
  if (c p.topic).any (fun old => old.id.created > p.id.created) then c else receive c p

/-- Result of querying a publisher's authenticated uTwin instance. -/
structure Peer where
  /-- Authenticated authority. -/
  device : String
  /-- Publisher permission decision by topic. -/
  permitted : List Uri
  /-- Returned messages. -/
  lookup : Cache

/-- Model inputs for one authorized caller's batch. -/
structure Access where
  /-- Local authority. -/
  device : String
  /-- Topics this caller may read. -/
  permitted : List Uri
  /-- Optional freshness policy threshold in ms. -/
  staleBefore : Nat
  /-- Serve stale after unsuccessful fallback. -/
  useStale : Bool
  /-- None disables fallback. -/
  peer : Option Peer

/-- Per-topic UStatus and optional nested UMessage. -/
structure Response where
  /-- Requested URI. -/
  topic : Uri
  /-- Topic-specific outcome. -/
  status : Status
  /-- Only a hit carries the publication. -/
  message : Option Publication
  deriving DecidableEq, Repr

/-- Only a remote publisher may answer a fallback, subject to its own permission check. -/
def fallback (a : Access) (k : Uri) : Option Publication := do
  let p ← a.peer
  guard (k.host != "" && k.host != a.device && p.device == k.host && p.permitted.contains k)
  (p.lookup k).filter (fun m => m.topic == k && m.valid)

/-- Local integrity and freshness checks precede remote lookup and stale policy. -/
def choose (a : Access) (c : Cache) (k : Uri) : Option Publication :=
  let here := (c k).filter (fun m => m.topic == k && m.valid)
  if here.any (fun p => p.id.created ≥ a.staleBefore) then here
  else fallback a k <|> if a.useStale then here else none

/-- No message, including a malformed restore or forged peer key, may bypass authorization. -/
def get (a : Access) (c : Cache) (k : Uri) : Response :=
  if !a.permitted.contains k then ⟨k, { code := .permissionDenied }, none⟩
  else match choose a c k with
    | some p => ⟨k, { code := .ok }, some p⟩
    | none => ⟨k, { code := .notFound }, none⟩

/-- Validate EVERY requested key with `Uri.topic` BEFORE deduplication, permissions or lookups
(`up-l3/utwin/v2/README.adoc:256-280`). Any invalid key (method URI, wildcard, zero
instance) fails the entire call with `InvalidArgument`. -/
def batch (dedup : Bool) (a : Access) (c : Cache) (ks : List Uri)
    (rejectEmpty : Bool := true) : Except UCode (List Response) :=
  if (rejectEmpty && ks.isEmpty) || !ks.all Uri.topic then .error .invalidArgument
  else .ok ((if dedup then ks.eraseDups else ks).map (get a c))

/-- A response contract fault is distinct from a per-topic service failure. -/
inductive ClientError where
  /-- Missing, inconsistent or invalid entry. -/
  | malformed
  /-- Preserve the service's failure status. -/
  | remote (status : Status)
  deriving DecidableEq, Repr

/-- Consume only well-keyed publications, retaining well-formed per-topic failures. -/
def consume (r : Response) : Except ClientError Publication :=
  match r.message with
  | some p =>
    if r.status.code = .ok ∧ p.topic = r.topic ∧ p.valid then .ok p else .error .malformed
  | none =>
    if r.status.code = .ok then .error .malformed else .error (.remote r.status)

/-- Match by topic, independent of response order. -/
def findResult (k : Uri) (rs : List Response) : Except ClientError Publication :=
  match rs.find? (·.topic == k) with
  | none => .error .malformed
  | some r => consume r

/-- Decoded repeated field, preserving field number and nested message presence. -/
structure Field where
  /-- Outer GetLastMessagesResponse field. -/
  tag : Nat
  /-- MessageResponse.topic. -/
  key : Uri
  /-- MessageResponse.status. -/
  status : Status
  /-- MessageResponse.message. -/
  value : Option Publication
  deriving DecidableEq, Repr

/-- Refine response order to the repeated field 2 of GetLastMessagesResponse. -/
def encode (rs : List Response) : List Field :=
  rs.map fun r => ⟨2, r.topic, r.status, r.message⟩

/-- Decode at the record boundary, rejecting accidental field 1. -/
def decode (fs : List Field) : Option (List Response) :=
  fs.mapM fun f => if f.tag = 2 then some ⟨f.key, f.status, f.value⟩ else none

/-- Publish schema fields with explicit attributes, UUID halves and optional payload. -/
def publicationFields (p : Publication) : List Basics.Field :=
  let id : List Basics.Field := [.fixed64 1 p.id.high, .fixed64 2 p.id.low]
  let header : List Basics.Field := [.message 1 id, .scalar 2 1, .message 3 p.topic.fields,
    .scalar 5 p.priority.rank, .scalar 6 p.ttl.toNat] ++
    p.data.toList.map (fun b => .scalar 12 b.1.toNat)
  .message 1 header :: p.data.toList.map (fun b => .bytes 2 b.2)

/-- The projected response as schema fields, with one outer nested field per entry. -/
def payload (rs : List Response) : List Basics.Field :=
  (encode rs).map fun f =>
    .message f.tag ([.message 1 f.key.fields, .message 2 f.status.fields] ++
      f.value.toList.map (fun p => .message 3 (publicationFields p)))

/-- At checked ingress, an invalid, expired or older event cannot replace or
invalidate the current entry. Equal creation times preserve arrival order. -/
def ingestChecked (managed : List Uri) (c : Cache) (p : Publication) (storage : Storage)
    (now : Nat) : Cache :=
  if !p.valid || (p.ttl != 0 && decide (p.id.created + p.ttl.toNat < now)) ||
      (c p.topic).any (fun old => old.id.created > p.id.created) then c
  else ingest managed c p storage

end UPProtocol.Execution.Twin
