import UPProtocol.Spec.Execution.Wire

/-!
# uTwin managed ingress and per-topic GetLastMessages

## Main definitions
The cache represents arrival order. `keepNewest` is a separate consumer policy.
`encode` projects to protobuf records. `bytes` serializes the modeled Publish profile.

## up-spec References
* up-l3/utwin/v2/README.adoc:96-114,121-145,170-188,203-218
* up-core-api/uprotocol/core/utwin/v2/utwin.proto:32-70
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
  /-- Payload encoding if present. -/
  encoding : Option UInt16 := none
  /-- Absent differs from present empty. -/
  payload : Option Bytes := none
  deriving DecidableEq, Repr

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

/-- Cache events include memory pressure and nonpersistent restart. -/
inductive Event where
  /-- Local or Streamer-delivered publication. -/
  | ingress (p : Publication)
  /-- Copy of an already received message. -/
  | egress (p : Publication)
  /-- Remove a managed entry. -/
  | evict (k : Uri)
  /-- Replay a persistent image in order. -/
  | restore (saved : List Publication)
  /-- Empty volatile storage. -/
  | restart

/-- Deliver only configured managed topics. -/
def ingest (managed : List Uri) (c : Cache) (p : Publication) : Cache :=
  if managed.contains p.topic then receive c p else c

/-- Restore by source, never by an untrusted external map key. -/
def step (managed : List Uri) (c : Cache) : Event → Cache
  | .ingress p => ingest managed c p
  | .egress _ => c
  | .evict k => fun u => if k = u then none else c u
  | .restore saved => saved.foldl (ingest managed) empty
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
  (p.lookup k).filter (fun m => m.topic == k && m.id.created ≥ a.staleBefore)

/-- Local integrity and freshness checks precede remote lookup and stale policy. -/
def choose (a : Access) (c : Cache) (k : Uri) : Option Publication :=
  let here := (c k).filter (·.topic == k)
  if here.any (fun p => p.id.created ≥ a.staleBefore) then here
  else fallback a k <|> if a.useStale then here else none

/-- No message, including a malformed restore or forged peer key, may bypass authorization. -/
def get (a : Access) (c : Cache) (k : Uri) : Response :=
  if !a.permitted.contains k then ⟨k, { code := .permissionDenied }, none⟩
  else match choose a c k with
    | some p => ⟨k, { code := .ok }, some p⟩
    | none => ⟨k, { code := .notFound }, none⟩

-- SPEC-GAP [A04-S21]: The schema admits empty and duplicate entries despite set wording.
/-- Strict sets reject empty and repeated keys. The positional profile echoes multiplicity. -/
def batch (strict : Bool) (a : Access) (c : Cache) (ks : List Uri) :
    Except UCode (List Response) :=
  if strict && (ks.isEmpty || !decide ks.Nodup) then .error .invalidArgument
  else .ok (ks.map (get a c))

/-- Model the client handling a missing or denied value without assuming availability. -/
def consume (r : Response) : Except Status Publication :=
  match r.message with
  | some p => if r.status.code = .ok && p.topic == r.topic then .ok p else .error r.status
  | none => .error r.status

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

/-- Decode at the protobuf record boundary, rejecting accidental field 1. -/
def decode (fs : List Field) : Option (List Response) :=
  fs.mapM fun f => if f.tag = 2 then some ⟨f.key, f.status, f.value⟩ else none

/-- Serialize Publish with explicit attributes, UUID halves and optional payload. -/
def publicationBytes (p : Publication) : Bytes :=
  let id := Proto.fixed 1 p.id.high ++ Proto.fixed 2 p.id.low
  let header := Proto.blob 1 id ++ Proto.scalar 2 1 ++ Proto.blob 3 (Proto.uri p.topic) ++
    Proto.scalar 5 p.priority.rank ++ Proto.scalar 6 p.ttl.toNat ++
    p.encoding.toList.flatMap (fun e => Proto.scalar 12 e.toNat)
  Proto.blob 1 header ++ p.payload.toList.flatMap (Proto.blob 2)

/-- Serialize the projected response, with one outer length-delimited field per entry. -/
def bytes (rs : List Response) : Bytes :=
  (encode rs).flatMap fun f =>
    Proto.blob f.tag (Proto.blob 1 (Proto.uri f.key) ++ Proto.blob 2 (Proto.status f.status) ++
      f.value.toList.flatMap (fun p => Proto.blob 3 (publicationBytes p)))

end UPProtocol.Execution.Twin
