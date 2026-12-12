import UPProtocol.Prelude

/-!
# uDiscovery v3 metadata and uTwin v2 publications

* up-l3/udiscovery/v3/service.adoc — dsn~discovery-recursive-internal~2,
  dsn~discovery-getservicetopics-error-notfound~2,
  dsn~discovery-setservicetopic-remove~2,
  dsn~discovery-data-reconciliation-not-found~2.
* up-l3/udiscovery/v3/client.adoc — dsn~discovery-getservicetopics-wildcard-support~1,
  dsn~discovery-client-findservices-error-notfound~1.
* up-l3/utwin/v2/README.adoc — req~utwin-store-last-published-event~1,
  req~utwin-getlastmessages-permissions~1, dsn~utwin-getlastmessages-notfound~1,
  dsn~utwin-remote-rpc-fallback-optional~1.
* up-core-api/uprotocol/core/udiscovery/v3/udiscovery.proto,
  up-core-api/uprotocol/core/udiscovery/v3/udiscovery_replicator.proto and
  up-core-api/uprotocol/core/utwin/v2/utwin.proto.

Keys stand for validated canonical URIs. Matching and authorization are inputs.
Discovery TTLs govern metadata. They do not order uTwin publications.
-/

namespace UPProtocol.Execution.Discovery

/-- A registry entry has provenance for reconciliation and an optional absolute expiry in ms. -/
structure Entry where
  key : Nat
  child : Nat
  metadata : Nat
  expires : Option Nat
  deriving DecidableEq, Repr

/-- Compare two relative bounds in milliseconds. Zero contributes no limit. -/
def cacheLimit (responseMs metadataSec : Nat) : Nat :=
  if responseMs = 0 then metadataSec * 1000
  else if metadataSec = 0 then responseMs
  else min responseMs (metadataSec * 1000)

-- SPEC-GAP [L04-GAP-09]: Parent-result cache duration lacks an explicit origin
-- and endpoint rule. Start residence at receipt and accept equality in whole ms.
/-- Parent results use both TTLs. For FindServices there is no metadata TTL, so pass zero. -/
def fromParent (key parent value received responseMs metadataSec : Nat) : Entry :=
  let duration := cacheLimit responseMs metadataSec
  ⟨key, parent, value, if duration = 0 then none else some (received + duration)⟩

/-- A finite entry ceases to be usable strictly after its deadline. -/
def fresh (now : Nat) (e : Entry) : Bool :=
  match e.expires with
  | none => true
  | some d => decide (now ≤ d)

/-- Freshness satisfies both nonzero TTLs, with seconds converted to milliseconds. -/
theorem parent_fresh_iff (key parent value start responseMs metadataSec now : Nat) :
    fresh now (fromParent key parent value start responseMs metadataSec) = true ↔
      (responseMs = 0 ∨ now ≤ start + responseMs) ∧
      (metadataSec = 0 ∨ now ≤ start + metadataSec * 1000) := by
  by_cases r : responseMs = 0
  · by_cases m : metadataSec = 0
    · simp [fromParent, cacheLimit, fresh, r, m]
    · have nonzero : metadataSec * 1000 ≠ 0 := by omega
      simp [fromParent, cacheLimit, fresh, r, m, nonzero]
  · by_cases m : metadataSec = 0
    · simp [fromParent, cacheLimit, fresh, r, m]
    · have positive : min responseMs (metadataSec * 1000) ≠ 0 := by omega
      simp [fromParent, cacheLimit, fresh, r, m, positive]
      omega

/-- Perform stale eviction before selecting a result. -/
def evict (now : Nat) (db : List Entry) : List Entry := db.filter (fresh now)

/-- A second sweep at the same instant changes nothing. -/
theorem evict_idempotent (now : Nat) (db : List Entry) :
    evict now (evict now db) = evict now db := by
  simp [evict, List.filter_filter]

/-- Local data precedes the complete parent branch, up to the root, even after a local hit. -/
def scope (recursive : Bool) (authority : String) (here : List Entry)
    (parents : List (List Entry)) : List Entry :=
  if recursive && authority == "*" then here ++ parents.flatten else here

-- SPEC-GAP [L04-GAP-10]: Recursive results deduplicate URIs without a rule for
-- conflicting fresh metadata. Pick the first fresh record in local-to-root order.
/-- Exact-key lookup. A stale local match cannot conceal a fresh parent match. -/
def lookup (now key : Nat) (db : List Entry) : Option Entry :=
  (evict now db).find? (fun e => e.key == key)

/-- Every successful lookup returns the requested key, from this registry, still fresh. -/
theorem lookup_sound (now key : Nat) (db : List Entry) (e : Entry)
    (hit : lookup now key db = some e) :
    e ∈ db ∧ e.key = key ∧ fresh now e = true := by
  have inCache := List.mem_of_find?_eq_some hit
  have correct := List.find?_some hit
  simp [evict] at inCache
  exact ⟨inCache.1, by simpa using correct, inCache.2⟩

/-- With no fresh local answer, lookup falls through to the searched parent branch. -/
theorem stale_local_falls_through (now key : Nat) (here : List Entry)
    (parents : List (List Entry)) (miss : lookup now key here = none) :
    lookup now key (scope true "*" here parents) = lookup now key parents.flatten := by
  unfold lookup evict at *
  simp only [scope, beq_self_eq_true, Bool.and_true, ↓reduceIte, List.filter_append,
    List.find?_append, miss, Option.none_or]

/-- The keys returned by a valid authorized pattern lookup, with duplicate URIs removed. -/
def matchingKeys (now : Nat) (accepts : Nat → Bool) (db : List Entry) : List Nat :=
  (((evict now db).map Entry.key).filter accepts).eraseDups

/-- Every matching fresh URI is present, and no stale-only URI is present. -/
theorem matches_iff (now key : Nat) (accepts : Nat → Bool) (db : List Entry) :
    key ∈ matchingKeys now accepts db ↔
    accepts key = true ∧ ∃ e ∈ db, fresh now e = true ∧ e.key = key := by
  simp [matchingKeys, evict, and_comm, and_left_comm]

-- SPEC-GAP [L04-GAP-11]: Coexisting invalid URI, denial and absence have no
-- common precedence. Check syntax before permission and permission before absence.
/-- Return a service lookup status without disclosing missing data to denied callers. -/
def status (valid permitted : Bool) (now : Nat) (accepts : Nat → Bool) (db : List Entry) : UCode :=
  if !valid then .invalidArgument
  else if !permitted then .permissionDenied
  else if (matchingKeys now accepts db).isEmpty then .notFound
  else .ok

/-- NotFound for a valid, permitted exact query is equivalent to a miss after eviction. -/
theorem not_found_iff (now key : Nat) (db : List Entry) :
    status true true now (fun k => k == key) db = .notFound ↔ lookup now key db = none := by
  have empty : ∀ xs : List Nat, xs.isEmpty = true ↔ ∀ k, k ∉ xs := by
    intro xs
    cases xs <;> simp <;> grind
  simp [status, empty, matches_iff, lookup, List.find?_eq_none, evict]

/-- A lookup cannot distinguish an eager sweep from eviction on demand. -/
theorem lookup_after_eviction (now key : Nat) (db : List Entry) :
    lookup now key (evict now db) = lookup now key db := by
  simp [lookup, evict_idempotent]

-- SPEC-GAP [L04-GAP-12]: SetServiceTopics embeds a second TTL inside each
-- ServiceTopicInfo. Use the outer optional TTL for the receiving registry.
/-- One valid authorized replication item. Omission means forever, explicit zero removes. -/
def replicate (now key child value : Nat) (ttlSec : Option Nat) (db : List Entry) :
    UCode × List Entry :=
  let current := evict now db
  let other := current.filter (fun e => e.key != key)
  match ttlSec with
  | some 0 => (if (lookup now key db).isSome then .ok else .notFound, other)
  | _ =>
    let expires := ttlSec.map (fun seconds => now + seconds * 1000)
    (.ok, ⟨key, child, value, expires⟩ :: other)

/-- Explicit deletion removes the key even if multiple copies had been cached. -/
theorem removal_clears (now key child value : Nat) (db : List Entry) :
    lookup now key (replicate now key child value (some 0) db).2 = none := by
  simp [lookup, replicate, evict, List.find?_eq_none]
  grind

/-- A removal returns NotFound exactly when no live record was available to remove. -/
theorem removal_miss (now key child value : Nat) (db : List Entry) :
    (replicate now key child value (some 0) db).1 = .notFound ↔ lookup now key db = none := by
  cases h : lookup now key db <;> simp [replicate, h]

/-- For a failed reconciliation, only NotFound authorizes a scoped flush. -/
def onFailure (child : Nat) (accepts : Nat → Bool) (error : UCode) (db : List Entry) :
    List Entry :=
  if error = .notFound then db.filter (fun e => !(e.child == child && accepts e.key)) else db

/-- A child's negative answer cannot flush another child or a different topic pattern. -/
theorem reconciliation_scope (child : Nat) (accepts : Nat → Bool) (db : List Entry) (e : Entry) :
    e ∈ onFailure child accepts .notFound db ↔
      e ∈ db ∧ ¬(e.child = child ∧ accepts e.key = true) := by
  simp [onFailure]
  grind

private def short : Entry := fromParent 7 1 20 100 500 60
private def long : Entry := fromParent 7 2 30 100 0 60
private def forever : Entry := fromParent 9 3 42 100 0 0

#guard lookup 600 7 [short] = some short
#guard lookup 601 7 [short] = none
#guard status true true 601 (· == 7) [short] = .notFound
#guard status true false 601 (· == 7) [short] = .permissionDenied
#guard status false false 601 (· == 7) [short] = .invalidArgument
#guard lookup 601 7 (scope true "*" [short] [[long]]) = some long
#guard lookup 601 7 (scope true "a*b" [short] [[long]]) = none
#guard matchingKeys 500 (fun _ => true) (scope true "*" [short] [[long], [forever]]) = [7, 9]
#guard evict 60101 [short, long, forever] = [forever]
#guard (replicate 601 7 1 20 (some 0) [short]).1 = .notFound
#guard (replicate 500 7 1 20 (some 0) [short]).2 = []
#guard lookup 100000 7 (replicate 500 7 1 20 none []).2 = some ⟨7, 1, 20, none⟩
#guard lookup 1501 7 (replicate 500 7 1 20 (some 1) []).2 = none
#guard onFailure 1 (· == 7) .notFound [short, long, forever] = [long, forever]
#guard onFailure 1 (· == 7) .unavailable [short, long] = [short, long]

end UPProtocol.Execution.Discovery

namespace UPProtocol.Execution.UTwin

/-- A managed Publish, with source timestamp and an opaque message value. -/
structure Publication where
  topic : Nat
  published : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- Partial map from topic URI to the message available locally. -/
abbrev Cache := Nat → Option Publication

/-- A non-persistent cache after restart, or a device with no ingress yet. -/
def empty : Cache := fun _ => none

/-- Arrival order is authoritative, including for a delayed older publication. -/
def receive (cache : Cache) (event : Publication) : Cache :=
  fun topic => if event.topic = topic then some event else cache topic

/-- The newest arrival is immediately visible, even after an earlier publication was lost. -/
theorem read_after_receive (cache : Cache) (event : Publication) :
    receive cache event event.topic = some event := by
  simp [receive]

/-- A publish on another topic cannot disturb this topic's cache. -/
theorem other_topic_stable (cache : Cache) (event : Publication) (topic : Nat)
    (other : event.topic ≠ topic) : receive cache event topic = cache topic := by
  simp [receive, other]

/-- After any ingress sequence, lookup agrees with a backward search for the last arrival. -/
theorem latest_arrival (cache : Cache) (events : List Publication) (topic : Nat) :
    events.foldl receive cache topic =
      (events.reverse.find? (fun e => e.topic == topic)).or (cache topic) := by
  induction events generalizing cache with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.find?_append]
    cases es.reverse.find? (fun p => p.topic == topic) <;> simp [receive]
    split <;> simp_all

-- SPEC-GAP [L04-GAP-13]: A delayed P1 after P2 must replace P2 per line 105.
-- Timestamp monotonicity therefore requires ordered ingress or a separate consumer view.
/-- The published contract permits a timestamp regression on a same-topic delayed arrival. -/
theorem delayed_overwrites_newer (cache : Cache) (p1 p2 : Publication)
    (sameTopic : p1.topic = p2.topic) (older : p1.published < p2.published) :
    receive (receive cache p2) p1 p2.topic = some p1 ∧
    receive (receive cache p2) p1 p2.topic ≠ some p2 := by
  have distinct : p1 ≠ p2 := by
    intro eq
    rw [eq] at older
    exact Nat.lt_irrefl _ older
  simp [receive, sameTopic, distinct]

/-- Optional consumer-side timestamp view, separate from the uTwin arrival-order cache.
Equal timestamps use the last arrival as a tiebreaker. -/
def keepNewest (cache : Cache) (event : Publication) : Cache :=
  match cache event.topic with
  | some old => if event.published < old.published then cache else receive cache event
  | none => receive cache event

/-- An older timestamp cannot overwrite a newer message in the consumer view. -/
theorem newer_timestamp_preserved (cache : Cache) (old incoming : Publication)
    (stored : cache incoming.topic = some old) (older : incoming.published < old.published) :
    keepNewest cache incoming = cache := by
  simp [keepNewest, stored, older]

/-- The timestamp view and mandatory replacement agree for in-order arrivals. -/
theorem ordered_agreement (cache : Cache) (event : Publication)
    (ordered : ∀ old, cache event.topic = some old → old.published ≤ event.published) :
    keepNewest cache event = receive cache event := by
  unfold keepNewest
  split
  · rename_i old found
    exact ite_eq_right (Nat.not_lt.mpr (ordered old found))
  · rfl

/-- A trace of strictly older values for this topic leaves its newer timestamp intact. -/
theorem delayed_trace_preserves_newer (cache : Cache) (topic : Nat) (old : Publication)
    (events : List Publication) (stored : cache topic = some old)
    (delayed : ∀ p ∈ events, p.topic = topic → p.published < old.published) :
    events.foldl keepNewest cache topic = some old := by
  induction events generalizing cache with
  | nil => exact stored
  | cons p ps ih =>
    apply ih
    · by_cases same : p.topic = topic
      · rw [newer_timestamp_preserved cache old p (same ▸ stored) (delayed p (by simp) same)]
        exact stored
      · cases h : cache p.topic with
        | none => simp [keepNewest, h, receive, same, stored]
        | some prior =>
          by_cases older : p.published < prior.published <;>
            simp [keepNewest, h, older, receive, same, stored]
    · exact fun e member => delayed e (by simp [member])

/-- The ordinary uTwin cache itself preserves a newer timestamp across a trace
when each subsequent arrival for this key is at least as new as the initial event. -/
theorem ordered_timestamp_bound (cache : Cache) (topic : Nat) (old : Publication)
    (events : List Publication) (stored : cache topic = some old)
    (ordered : ∀ p ∈ events, p.topic = topic → old.published ≤ p.published) :
    ∃ p, events.foldl receive cache topic = some p ∧ old.published ≤ p.published := by
  rw [latest_arrival, stored]
  cases h : events.reverse.find? (fun p => p.topic == topic) with
  | none => exact ⟨old, rfl, Nat.le_refl _⟩
  | some p =>
    have member := List.mem_of_find?_eq_some h
    have same := List.find?_some h
    exact ⟨p, rfl, ordered p (by simpa using member) (by simpa using same)⟩

/-- One MessageResponse. Failure must not disclose the message. -/
structure MessageResponse where
  topic : Nat
  status : UCode
  message : Option Publication
  deriving DecidableEq, Repr

/-- Per-topic policy and the result, if any, of the optional publisher-device lookup. -/
structure Access where
  allowed : Bool
  stale : Bool := false
  allowStale : Bool := false
  fromPeer : Option Publication := none
  deriving DecidableEq, Repr

/-- Permissions precede retrieval. A fresh local result takes priority over fallback.
A remote answer for a different topic is unusable. -/
def get (cache : Cache) (topic : Nat) (access : Access) : MessageResponse :=
  if !access.allowed then ⟨topic, .permissionDenied, none⟩
  else
    let localValue := cache topic
    let peer := access.fromPeer.filter (fun p => p.topic == topic)
    let selected := if access.stale then
        peer.or (if access.allowStale then localValue else none)
      else localValue.or peer
    match selected with
    | some p => ⟨topic, .ok, some p⟩
    | none => ⟨topic, .notFound, none⟩

/-- The RPC evaluates permissions separately for each requested topic. -/
def getLastMessages (cache : Cache) (topics : List Nat) (access : Nat → Access) :
    List MessageResponse :=
  topics.map (fun t => get cache t (access t))

/-- Neither the cache nor a remote value can bypass the permission check. -/
theorem denied_has_no_payload (cache : Cache) (topic : Nat) (a : Access)
    (denied : a.allowed = false) : get cache topic a = ⟨topic, .permissionDenied, none⟩ := by
  simp [get, denied]

/-- With permission but no available message, the response names the missing topic. -/
theorem missing_is_not_found (cache : Cache) (topic : Nat) (a : Access)
    (permitted : a.allowed = true) (absent : cache topic = none) (miss : a.fromPeer = none) :
    get cache topic a = ⟨topic, .notFound, none⟩ := by
  simp [get, permitted, absent, miss]

/-- A permitted fresh local hit reports the actual last received publication. -/
theorem fresh_hit (cache : Cache) (p : Publication) (a : Access)
    (permitted : a.allowed = true) (fresh : a.stale = false) :
    get (receive cache p) p.topic a = ⟨p.topic, .ok, some p⟩ := by
  simp [get, permitted, fresh, read_after_receive]

private def early : Publication := ⟨4, 10, 21⟩
private def late : Publication := ⟨4, 12, 22⟩
private def permitted : Access := {allowed := true}

#guard [early, late].foldl receive empty 4 = some late
#guard [late, early].foldl receive empty 4 = some early
#guard [late, early].foldl keepNewest empty 4 = some late
#guard [late, {early with published := 12}].foldl keepNewest empty 4 = some {early with published := 12}
#guard receive (receive empty late) {early with topic := 6} 4 = some late
#guard get (receive empty late) 4 {allowed := false, fromPeer := some early} =
    ⟨4, .permissionDenied, none⟩
#guard get empty 4 {permitted with fromPeer := some late} = ⟨4, .ok, some late⟩
#guard get empty 5 {permitted with fromPeer := some late} = ⟨5, .notFound, none⟩
#guard get (receive empty early) 4 {permitted with stale := true} = ⟨4, .notFound, none⟩
#guard get (receive empty early) 4 {permitted with stale := true, allowStale := true} =
    ⟨4, .ok, some early⟩
#guard getLastMessages empty [4, 5] (fun key => {allowed := key == 4}) =
    [⟨4, .notFound, none⟩, ⟨5, .permissionDenied, none⟩]

end UPProtocol.Execution.UTwin
