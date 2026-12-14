import UPProtocol.Spec.Transport.Translator

/-!
# SOME/IP table inversion, correlation and reuse boundaries

## Main definitions

* `Table`, `conflict`, `translate`, `checkContract`, `parse`, `answerSlot`, `inbound`.
* `Cache`, `live`, `attemptsFor`, `prepare`, `activate`, `settle`, `forward`, `restart`.
* `judge`, `reverseClaim`, `sendRequest`, `deliver`, `sendEvent`, `ingest`, `tick`.

## Main theorems

* `table_round_trip`, `generated_echo`, `error_zero_refused`.
* `live_keys_unique`, `strict_candidate`, `retry_claims`, `cycle_counterexample`.
* `generated_echo`, `reverse_count`, `retry_claims`.

## up-spec References

* `up-l1/bindings/someip/stock-profile-and-identifiers.adoc`
  * `dsn~up-transport-someip-identifiers~1`
* `up-l1/bindings/someip/message-type-and-status.adoc`
  * `dsn~up-transport-someip-commstatus-mapping~2`
* `up-l1/bindings/someip/inbound-admission.adoc`
  * `dsn~up-transport-someip-inbound-admission-stop-first~1`
  * `dsn~up-transport-someip-request-list~2`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-session-candidate-order~1`
  * `dsn~up-transport-someip-live-uniqueness~1`
  * `dsn~up-transport-someip-restart-cycle-reset~1`
  * `dsn~up-transport-someip-event-session~1`
* `up-l1/bindings/someip/entry-lifecycle-rules.adoc`
  * `dsn~up-transport-someip-entry-lifecycles~2`
* `up-l1/bindings/someip/forward-entry-lifecycle.adoc`
  * `dsn~up-transport-someip-fw4-caller-retry-permitted~1`
* `up-l1/bindings/someip/reverse-entry-lifecycle.adoc`
  * `dsn~up-transport-someip-rv8-entry-reopened~1`
  * `dsn~up-transport-someip-connection-loss-policy~1`
* `up-l1/bindings/someip/caller-results-and-notifications.adoc`
  * `dsn~up-transport-someip-results-return-first~1`
* `up-l1/bindings/someip/service-translation-delivery.adoc`
  * `req~up-transport-someip-push-commit-all-or-none~1`
-/

namespace UPProtocol.Transport.SomeIp

/-- Lookup on a list with distinct first components recovers every actual occurrence. -/
theorem lookup_member {α β : Type} [DecidableEq α] (xs : List (α × β)) (a : α) (b : β)
    (ok : (xs.map Prod.fst).Nodup) (mem : (a,b) ∈ xs) : xs.lookup a = some b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    simp only [List.map_cons,List.nodup_cons] at ok
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact List.lookup_cons_self
    · have ne : a ≠ k := by
        intro eq
        subst k
        exact ok.1 (List.mem_map_of_mem tail)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, ih ok.2 tail]

/-- Neither source nor image may repeat in an accepted combined table. -/
theorem conflict_free (f : Field) (xs : List (Nat × Nat)) (ok : conflict f xs = none) :
    (xs.map Prod.fst).Nodup ∧ (xs.map Prod.snd).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    unfold conflict at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i found
    have absent := List.find?_eq_none.mp found
    obtain ⟨left,right⟩ := ih ok
    simp [left,right]
    grind

/-- Partial bijection on the declared domain, including the explicit exception rows. -/
theorem table_round_trip (t : Table) (x y : Nat) (ok : conflict t.field t.rows = none)
    (mem : (x,y) ∈ t.rows) :
    translate t false x = some y ∧ translate t true y = some x := by
  obtain ⟨a,b⟩ := conflict_free _ _ ok
  have inverse : ((t.rows.map Prod.swap).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact b
  have entry : (y,x) ∈ t.rows.map Prod.swap := List.mem_map_of_mem mem
  simp [translate, ok, guard, lookup_member _ _ _ a mem, lookup_member _ _ _ inverse entry]

/-- A key occurs at most once after any sequence of updates, tombstones and reuse. -/
theorem live_keys_unique (j : Journal) : ((live j).map Prod.fst).Nodup := by
  induction j with
  | nil => simp [live]
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    have sub := ih.sublist (List.filter_sublist
      (p := fun x : Key × Entry => x.1 != k) |>.map Prod.fst)
    cases v with
    | none => exact sub
    | some e =>
      apply List.nodup_cons.mpr
      refine ⟨?_,sub⟩
      simp

/-- Recovery is by key occurrence, independent of collisions among request UUIDs. -/
theorem recover_attempt (s : Cache) (k : Key) (e : Entry) (mem : (k,e) ∈ live s.journal) :
    find s k = some e := lookup_member _ _ _ (live_keys_unique _) mem

/-- Removal never reveals an older mapping of the same key. -/
theorem withdrawal_hides_history (s : Cache) (k : Key) : find (withdraw s k) k = none := by
  simp [find, withdraw, live, List.lookup_eq_none_iff]
  grind

/-- Removing one attempt leaves all other scoped attempts recoverable. -/
theorem removal_isolated (s : Cache) (k other : Key) (e : Entry)
    (mem : (other,e) ∈ live s.journal) (different : other ≠ k) :
    find (withdraw s k) other = some e := by
  apply recover_attempt
  simp [withdraw, live, different, mem]

/-- A fresh session is always nonzero, including at the wrap. -/
theorem successor_nonzero (n : UInt16) : successor n ≠ 0 := by
  simp only [successor, beq_iff_eq]
  split
  · decide
  · rename_i ne
    have bound := n.toNat_lt
    rw [Ne, ← UInt16.toNat_inj,UInt16.toNat_add]
    rw [← UInt16.toNat_inj] at ne
    simp at ne ⊢
    omega

/-- Bound-D protects equality and permits reassignment only strictly later. -/
theorem exclusion_boundary (d t : Nat) :
    excluded (.bound d) (t+d) t = true ∧ excluded (.bound d) (t+d+1) t = false := by
  simp [excluded]

/-- Settling a live assignment as indeterminate consumes its exact session. -/
theorem settlement_advances (s : Cache) (n : Nat) (d : Draft) (sc : Scope) (x : UInt16)
    (assigned : s.assignments.find? (·.tenure == n) = some d) (key : d.key = .outgoing sc x) :
    candidate (settleCursor s n .indeterminate) sc = successor x := by
  simp [candidate, settleCursor, assigned, key]

/-- Before settlement, that exact assignment blocks reuse even after reentrant release. -/
theorem assigned_excluded (s : Cache) (c : Contract) (d : Draft) (now : Nat)
    (pending : d ∈ s.assignments) : blocked c s d.key now = true := by
  have lock : assignedUnsettled s d.key = true := List.any_eq_true.mpr ⟨d, pending, by simp⟩
  simp [blocked, lock]

/-- An ERROR with code zero is an invalid pair, for either error representation. -/
theorem error_zero_refused (c : Contract) (w : Wire) :
    answerSlot c { w with kind := 0x81, code := 0 } = none := by rfl

/-- IN5 generated replies echo every identifying field and carry no body. -/
theorem generated_echo (w : Wire) (k : UInt8) :
    let g := generated w k
    g.service = w.service ∧ g.resource = w.resource ∧ g.client = w.client ∧
    g.session = w.session ∧ g.major = w.major ∧ g.protocol = 1 ∧ g.kind = 0x80 ∧
    g.code = k ∧ g.length = 8 ∧ g.body = [] := by
  simp [generated]

/--  eligibility and strict expiry partition every tick, including reconnects. -/
theorem inclusive_partition (now deadline : Nat) :
    eligibleAt now deadline = true ↔ ¬deadline < now := by
  simp [eligibleAt]

/-- Method declaration used to exercise the wire and session lifecycle. -/
def method : Contract :=
  { server := ⟨"server",30500⟩, address := ⟨"service",3,1,1,7⟩, boundary := .cycle
    clients := [⟨⟨"client",1,1,1,0⟩,⟨"client",30501⟩,17⟩] }

/-- Valid service request at Unix millisecond 1000. -/
def request : Message :=
  { source := ⟨"client",1,1,1,0⟩, sink := some method.address, kind := .request
    priority := .cs4, ttl := some 500, id := ⟨0x3E87000,0x8000000000000011⟩ }

/-- One endpoint context for the concrete timelines. -/
def runtime (now : Nat) : Runtime :=
  { now, ctx := { server := method.server, remote := ⟨"client",30501⟩ } }

/-- A complete 16-byte wire answer, with no semantic flags supplied by the test. -/
def answerBytes (session : UInt8) : Bytes :=
  [0,3,0,7,0,0,0,8,0,17,0,session,1,1,0x80,0]

/-- Declarations for one scope: no promises, its own route and its own slot encodings. -/
def declaredFor (c : Contract) : Declared := ⟨false, false, [c.address], slotEncodings c⟩

/-- A checked RPC scope with bounded pull storage. -/
def rpc (capacity : Nat) (cache : Cache := {}) : Deployment :=
  ⟨method,{ cache, classic := { config := { mapping := .zenoh } }, mechanism := .pull,
             bound := capacity },declaredFor method,rfl,rfl⟩

/-- Actual assignment, activation and transfer settlement for the tutorial profile. -/
def issue (s : Cache) (q : Message) (time : Nat) (result : Transfer) : Cache :=
  match prepare (rpc 4 s) (runtime time) q with
  | .error _ => s
  | .ok (d,t) => (settle method t d.tenure time result .accepted).2

/-- Decode one complete inbound response and return the cache after IN1–4 and FW5. -/
def answer (s : Cache) (time : Nat) (bs : Bytes) : Cache :=
  let service := (rpc 4 s).service
  (ingest method service (runtime time) bs).cache

/-- The reconstructed answer held by an actual forward claim. -/
def correlation (s : Cache) (n : Nat) : Option Id := do
  let e ← byTenure s n
  let .forwardOffer m := e.phase | none
  return ← m.requestId

/-- FW4 retries the very same message under a second key. -/
def retried : Cache :=
  issue (issue {} request 1000 .indeterminate) request 1001 .accepted

/-- Both retry attempts recover the same UUID and can independently claim an answer. -/
theorem retry_claims :
    (attemptsFor retried request.id).length = 2 ∧
    let a := answer (answer retried 1050 (answerBytes 1)) 1051 (answerBytes 2)
    correlation a 0 = some request.id ∧ correlation a 1 = some request.id := by
  decide +kernel

/-- Cycle restart with lost sequence state admits session one for a different UUID. -/
def renewed : Message := { request with id := ⟨0x44C7000,0x8000000000000012⟩ }

/-- Identical wire bytes can legally claim two different generations after sequence loss. -/
theorem cycle_counterexample :
    let first := issue {} request 1000 .accepted
    let bs := answerBytes 1
    let claimed := answer first 1050 bs
    let released := (endOffer method claimed 0 1051 .accepted .accepted).2
    let after := restart method released 1099 false
    let later := issue after renewed 1100 .accepted
    request.id ≠ renewed.id ∧ correlation claimed 0 = some request.id ∧
      (live released.journal).isEmpty = true ∧
      correlation (answer later 1101 bs) later.next.pred = some renewed.id := by
  decide +kernel

/-- Every successful assignment uses exactly the next candidate, including after wrap. -/
theorem strict_candidate (c : Contract) (s a : Cache) (r : Runtime) (m : Message)
    (client : Client) (ids : Image) (d : Draft) (ok : assign c s r m client ids = .ok (d,a)) :
    let sc := scope c r.ctx client.id
    d.key = .outgoing sc (candidate s sc) ∧ d.wire.session = candidate s sc ∧
      a.cursor = s.cursor ∧ d ∈ a.assignments := by
  simp [assign, Bind.bind, Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  simp

/-- Row-6 holds and exclusions refuse assignment with `ResourceExhausted` without skipping
a session candidate. -/
theorem no_skip (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (client : Client) (ids : Image)
    (held : row6Blocked c s (.outgoing (scope c r.ctx client.id)
      (candidate s (scope c r.ctx client.id))) r.now) :
    assign c s r m client ids = .error .resourceExhausted := by
  simp [assign, held]
  rfl

/-- Assignment-only serialization (entry released, room available, not held or
excluded) never masks row 7 `Unavailable` when the required peer is absent, while still
forbidding double assignment. -/
theorem assigned_only_peer_unavailable (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (client : Client) (ids : Image)
    (room : full s = false)
    (notRow6 : row6Blocked c s (.outgoing (scope c r.ctx client.id)
      (candidate s (scope c r.ctx client.id))) r.now = false)
    (absent : r.offered = false) :
    assign c s r m client ids = .error .unavailable := by
  simp [assign, room, notRow6, absent]
  rfl

/-- Any blocked candidate (held, excluded, or assignment-only) is never assigned to
a second request without skipping. -/
theorem blocked_never_assigns (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (client : Client) (ids : Image)
    (held : blocked c s (.outgoing (scope c r.ctx client.id)
      (candidate s (scope c r.ctx client.id))) r.now) :
    (assign c s r m client ids).toOption = none := by
  simp only [blocked, Bool.or_eq_true] at held
  simp only [assign, Bind.bind, Except.bind]
  rcases held with h6 | ha
  · simp [h6]; rfl
  · split
    · rfl
    · split
      · rfl
      · simp_all; rfl

/-- Every caller-side preflight refusal retains the exact cache and adds one RV count. -/
theorem reverse_count (c : Contract) (s : Cache) (r : Runtime) (m : Message) (e : UCode)
    (bad : reversePreflight c s r m = .error e) :
    reverseClaim c s r m = (.error e,{ s with counts := .responseRefused :: s.counts }) := by
  simp [reverseClaim, bad, count]

/-- The bound-D and cycle scopes continue even when the connection changes. -/
theorem continuing_scope (c : Contract) (a b : Context) (id : UInt16)
    (bound : c.reuse ≠ .association) (same : a.server = b.server) :
    scope c a id = scope c b id := by
  simp [scope, bound, same]

/-- An association change under answer affinity separates even identical numeric sessions. -/
theorem association_isolated (c : Contract) (a b : Context) (id x : UInt16)
    (policy : c.reuse = .association) (different : a.association ≠ b.association) :
    Key.outgoing (scope c a id) x ≠ Key.outgoing (scope c b id) x := by
  simp [scope, policy, different]

/-- A delayed result cannot settle an already forgotten candidate. -/
theorem forgotten_result (s : Cache) (n : Nat) (result : Transfer)
    (gone : s.assignments.find? (·.tenure == n) = none) : settleCursor s n result = s := by
  simp [settleCursor,gone]

/-- Neither a duplicate nor a late answer can cause a pending claim to run twice. -/
theorem claimed_unmatchable (e : Entry) (m : Message) (now : Nat) :
    matchable { e with phase := .forwardOffer m } now = false := by
  simp [matchable]

/-- Consumption removes all pending authority for this timeout, for every transfer result. -/
theorem timeout_not_retried (s : Service) (n now later : Nat) :
    let a := offerTimeout s n now
    offerTimeout a n later = a := by
  have gone : (s.cache.due.filter (·.1 != n)).lookup n = none := by
    simp [List.lookup_eq_none_iff]
    grind
  cases issued : s.cache.due.lookup n with
  | none => simp [offerTimeout,issued]
  | some m =>
    cases result : (deliver s m now).1 <;> simp [offerTimeout,issued,result,count,gone]

/-- Settlement past the deadline makes one real offer, also when the FIFO is full. -/
theorem late_settlement :
    let a := (sendRequest (rpc 1) (runtime 1000) request .accepted 1501).2
    let b := (sendRequest (rpc 0) (runtime 1000) request .accepted 1501).2
    a.classic.fifo.length = 1 ∧ a.cache.outcomes = [(0,.accepted)] ∧
    b.cache.counts = [.timeoutFailed] ∧ b.cache.outcomes = [(0,.refused)] ∧
    tick method a 0 1502 = a ∧ tick method b 0 1502 = b := by decide +kernel

/-- The SD identifier alone suffices, for any following bytes and terminal status. -/
theorem sd_first (c : Contract) (ctx : Context) (tail : Bytes) (more : Bool) :
    inbound c ctx (255 :: 255 :: 129 :: 0 :: tail) more = .control := by rfl

/-- A rejected SD header suppresses every body result, even a reported NACK. -/
theorem sd_header_first (stack : SdStack) (bs : Bytes) (w : Wire)
    (parsed : parse bs = some w) (bad : stack.header w = false) :
    sdResult stack bs = none := by
  simp [sdResult,parsed,bad,guard]

/-- The original deadline remains eligible across a connection change. -/
theorem reconnect_claim_tie :
    let tcp := { method with connections := true }
    let r5 := { runtime 1000 with ctx := { (runtime 1000).ctx with association := some 5 } }
    let d : Deployment := ⟨tcp,(rpc 1).service,declaredFor tcp,by decide,by decide⟩
    let a := (sendRequest d r5 request .accepted 1000).2.cache
    let s := lose a 5
    let w : Wire := { service := 3, resource := 7, client := 17, session := 1
                      major := 1, kind := 128 }
    let r := { runtime 1500 with ctx := { (runtime 1500).ctx with association := some 6 } }
    correlation (forward tcp s r w) 0 = some request.id ∧
      correlation (forward tcp s { r with now := 1501 } w) 0 = none := by decide +kernel

/-- A sent Notification carries a singleton delivery context whose recipients are
exactly the requested destination; the SOME/IP wire itself is unchanged. -/
theorem notification_single (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (subs : List Uri) (delayed : Bool) (w : Wire) (ctx : DeliveryContext) (t : Cache)
    (kind : m.kind = .notification) (ok : sendEventCtx c s r m subs delayed = .ok (w,ctx,t)) :
    ∃ d, m.sink = some d ∧ ctx = .single d ∧ ctx.recipients subs = [d] := by
  simp only [sendEventCtx, Bind.bind, Except.bind] at ok
  split at ok
  · contradiction
  · split at ok
    · rename_i _ _ x hx
      cases hs : m.sink with
      | none => simp [contextFor, kind, hs] at hx
      | some d =>
        simp [contextFor, kind, hs] at hx
        subst hx
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, rfl, _⟩ := ok
        exact ⟨d, rfl, rfl, rfl⟩
    · contradiction

/-- Restart fences every registered association, independent of request success. -/
theorem restart_fences (c : Contract) (s : Cache) (now : Nat) (keep : Bool) (n : Nat)
    (registered : n ∈ s.associations) : n ∈ (restart c s now keep).lost := by
  simp [restart, registered]

/-- An attempt registers its association before any settlement can refuse it. -/
theorem assign_registers (c : Contract) (s a : Cache) (r : Runtime) (m : Message)
    (client : Client) (ids : Image) (d : Draft) (n : Nat) (conn : r.ctx.association = some n)
    (ok : assign c s r m client ids = .ok (d,a)) : n ∈ a.associations := by
  simp only [assign, Bind.bind, Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok
  simp [conn]

/-- After restart a fenced association refuses a new request as Unavailable. -/
theorem fenced_refused (c : Contract) (s : Cache) (r : Runtime) (m : Message) (client : Client)
    (ids : Image) (n : Nat) (conn : r.ctx.association = some n) (fenced : n ∈ s.lost) :
    (assign c s r m client ids).toOption = none := by
  simp only [assign, Bind.bind, Except.bind]
  repeat' first | rfl | split
  all_goals simp_all

/-- Both complete URIs agree, including authority, before a reverse claim can succeed. -/
theorem reverse_addresses (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (e : Entry) (w : Wire) (ok : reversePreflight c s r m = .ok (e,w)) :
    e.draft.request.sink = some m.source ∧ m.sink = some e.draft.request.source := by
  simp only [reversePreflight, Bind.bind, Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok
  simp_all

/-- `dsn~up-transport-someip-result-row7-unavailable~3`. A reverse claim succeeds only when the
selected entry's stored client connection is not known closed before the transfer. -/
theorem reverse_client_present (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (e : Entry) (w : Wire) (ok : reversePreflight c s r m = .ok (e,w)) :
    (e.draft.connection.any r.closedClients.contains) = false := by
  simp only [reversePreflight, Bind.bind, Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok
  simp_all

/-- `dsn~up-transport-someip-result-row7-unavailable~3`. A refused response, including one whose
client is known absent, counts exactly one refused response and leaves the journal unchanged. -/
theorem reverse_refusal_unchanged (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (code : UCode) (bad : reversePreflight c s r m = .error code) :
    (reverseClaim c s r m).2.journal = s.journal ∧
      (reverseClaim c s r m).2.counts = .responseRefused :: s.counts := by
  simp [reverseClaim, bad, count]

/-- A second simultaneous assignment in the same scope is refused until settlement. -/
theorem outstanding_blocks_next (c : Contract) (s a : Cache) (r : Runtime) (m m' : Message)
    (client : Client) (ids : Image) (d : Draft) (ok : assign c s r m client ids = .ok (d,a)) :
    assign c a r m' client ids = .error .resourceExhausted := by
  simp only [assign, Bind.bind, Except.bind] at ok
  split at ok; · contradiction
  split at ok; · contradiction
  split at ok; · contradiction
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl⟩ := ok
  have hPend : row6Blocked c
      { s with
        pending := ⟨.outgoing (scope c r.ctx client.id)
          (candidate s (scope c r.ctx client.id)), s.next, m,
          { service := ids.service, resource := ids.resource, major := ids.major
            kind := 0, client := client.id, session := candidate s (scope c r.ctx client.id)
            body := m.bytes, length := UInt32.ofNat (8 + m.bytes.length) },
          r.ctx.association, c⟩ :: s.pending,
        assignments := ⟨.outgoing (scope c r.ctx client.id)
          (candidate s (scope c r.ctx client.id)), s.next, m,
          { service := ids.service, resource := ids.resource, major := ids.major
            kind := 0, client := client.id, session := candidate s (scope c r.ctx client.id)
            body := m.bytes, length := UInt32.ofNat (8 + m.bytes.length) },
          r.ctx.association, c⟩ :: s.assignments,
        next := s.next + 1,
        associations := r.ctx.association.toList ++ s.associations }
      (.outgoing (scope c r.ctx client.id)
        (candidate s (scope c r.ctx client.id))) r.now = true := by
    simp [row6Blocked]
  exact no_skip c _ r m' client ids (by simpa [candidate] using hPend)

/-- A pre-exposure refusal keeps every session cursor, across any such outcome history. -/
theorem refused_history (s : Cache) (ns : List Nat) :
    (ns.foldl (fun a n => settleCursor a n .refused) s).cursor = s.cursor := by
  induction ns generalizing s with
  | nil => rfl
  | cons n ns ih =>
    rw [List.foldl_cons, ih]
    unfold settleCursor
    split
    · rfl
    · split <;> rfl

/-- Release changes neither the counters nor the generated offer log. -/
private theorem release_fields (s : Cache) (n now : Nat) :
    (release s n now).counts = s.counts ∧
      (release s n now).generatedOffers = s.generatedOffers := by
  unfold release
  split <;> simp [withdraw]

/-- RV10 expiry counts `expired` exactly once, uses the expiry code stored
on `e.draft.contract` (independent of any external contract argument `c`), offers at most one
generated reply, and adds exactly one `generatedFailed` iff that offer did not succeed. -/
theorem timeout_incoming_counts (c : Contract) (s : Cache) (e : Entry) (now : Nat)
    (g : Transfer) (rk : Received) (k : e.draft.key = .incoming rk) :
    (timeout c s e now g).counts =
        (if e.draft.contract.expiry.isSome && g != .accepted then [Count.generatedFailed]
         else []) ++ Count.expired :: s.counts ∧
      (timeout c s e now g).generatedOffers.length =
        s.generatedOffers.length + (if e.draft.contract.expiry.isSome then 1 else 0) := by
  obtain ⟨counts, offers⟩ := release_fields s e.draft.tenure now
  unfold timeout
  rw [k]
  cases hx : e.draft.contract.expiry with
  | none => simp [count, counts, offers]
  | some code =>
    by_cases ok : g = .accepted
    · simp [offerGenerated, count, counts, offers, ok]
    · simp [offerGenerated, count, counts, offers, ok]

/-- `timeout` depends solely on `e.draft.contract`, never on an external contract. -/
theorem timeout_uses_stored_contract (c1 c2 : Contract) (s : Cache) (e : Entry)
    (now : Nat) (g : Transfer) :
    timeout c1 s e now g = timeout c2 s e now g := rfl

/-- A matchable, eligible entry prepared under another contract cannot be
claimed by this one. The answer is counted as mismatched and the journal is unchanged. -/
theorem alternate_contract_refused (c : Contract) (s : Cache) (r : Runtime) (w : Wire)
    (e : Entry) (found : find s (.outgoing (scope c r.ctx w.client) w.session) = some e)
    (elig : matchable e r.now = true)
    (notLost : r.ctx.association.any s.lost.contains = false)
    (notReconnFail : (e.draft.connection.any s.lost.contains &&
      (r.ctx.association.isNone || !eligibleAt r.now e.deadline)) = false)
    (other : e.draft.contract ≠ c) :
    forward c s r w = count s .mismatched ∧ (forward c s r w).journal = s.journal := by
  have neq : (e.draft.contract != c) = true := by simpa using other
  simp [forward, found, elig, notLost, notReconnFail, neq, count]

/-- Under FW12, an unmatchable entry (expired or already claimed) ALWAYS counts as
`.unmatched`, even when evaluated against an alternate contract. -/
theorem unmatchable_counts_unmatched (c : Contract) (s : Cache) (r : Runtime) (w : Wire)
    (e : Entry) (found : find s (.outgoing (scope c r.ctx w.client) w.session) = some e)
    (unmatch : matchable e r.now = false) :
    forward c s r w = count s .unmatched ∧ (forward c s r w).journal = s.journal := by
  simp [forward, found, unmatch, count]

/-- A live reverse entry prepared under `e.draft.contract` refuses any claim made
under an alternate contract `c ≠ e.draft.contract`, counting `.responseRefused` and leaving
the journal unchanged. -/
theorem reverse_alternate_contract_refused (c : Contract) (s : Cache) (r : Runtime)
    (m : Message) (e : Entry) (sel : selected s m r.now = some e)
    (other : e.draft.contract ≠ c) :
    (reverseClaim c s r m).1.toOption = none ∧
    (reverseClaim c s r m).2 = count s .responseRefused ∧
    (reverseClaim c s r m).2.journal = s.journal := by
  have hPre : (reversePreflight c s r m).toOption = none := by
    have hne : (e.draft.contract != c) = true := bne_iff_ne.mpr other
    simp only [reversePreflight, Bind.bind, Except.bind]
    split; · rfl
    split; · rfl
    simp only [sel]
    split; · rfl
    simp [hne]; rfl
  cases h : reversePreflight c s r m with
  | ok _ => simp [h, Except.toOption] at hPre
  | error code => simp [reverseClaim, h, count, Except.toOption]

/-- Translator push unregistration waits while any owed invocation of the ending
generation has not yet started or been discharged, preserving `s.classic.owed` intact. -/
theorem push_unregister_waits_for_owed (s : Service) (k : Classic.Registration)
    (caller : Option Nat) (push : s.classic.config.push = true)
    (ok : k.pattern.valid = true) (listed : k ∈ s.classic.listeners)
    (i : Classic.Invocation) (owed : i ∈ s.classic.owed)
    (key : i.key = k) (gen : some i.generation = Classic.generation s.classic k) :
    unregisterPush s k caller = (none, s) := by
  have hasOwed : (s.classic.owed.any fun j =>
      j.key == k && some j.generation == Classic.generation s.classic k) = true :=
    List.any_eq_true.mpr ⟨i, owed, by simp [key, gen]⟩
  simp [unregisterPush, push, ok, listed, hasOwed]

/-- Translator push unregistration waits for any other running invocation of the
ending generation, while exempting `caller` itself. -/
theorem push_unregister_waits_for_other_running (s : Service) (k : Classic.Registration)
    (caller : Option Nat) (push : s.classic.config.push = true)
    (ok : k.pattern.valid = true) (listed : k ∈ s.classic.listeners)
    (i : Classic.Invocation) (run : i ∈ s.classic.running)
    (key : i.key = k) (gen : some i.generation = Classic.generation s.classic k)
    (other : some i.number ≠ caller) :
    unregisterPush s k caller = (none, s) := by
  have hasRun : (s.classic.running.any fun j =>
      (j.key == k && some j.generation == Classic.generation s.classic k) &&
        some j.number != caller) = true :=
    List.any_eq_true.mpr ⟨i, run, by simp [key, gen, other]⟩
  simp [unregisterPush, push, ok, listed, hasRun]

/-- Once every owed invocation has started or expired and no other invocation of
the ending generation is running (including self-unregistration), `unregisterPush` completes
with `.ok` and prevents any later start for `k`. -/
theorem push_unregister_completes_when_clear (s : Service) (k : Classic.Registration)
    (caller : Option Nat) (push : s.classic.config.push = true)
    (ok : k.pattern.valid = true) (listed : k ∈ s.classic.listeners)
    (noOwed : ∀ i ∈ s.classic.owed, i.key = k →
      some i.generation ≠ Classic.generation s.classic k)
    (noOther : ∀ i ∈ s.classic.running, i.key = k →
      some i.generation = Classic.generation s.classic k → some i.number = caller) :
    (unregisterPush s k caller).1 = some .ok ∧
      ∀ now i, (dispatchPush (unregisterPush s k caller).2 now).1 = some i → i.key ≠ k := by
  have lc : s.classic.listeners.contains k = true := by simpa using listed
  have hOwed : (s.classic.owed.any fun j =>
      j.key == k && some j.generation == Classic.generation s.classic k) = false := by
    rw [List.any_eq_false]
    intro j mem
    by_cases hk : j.key = k
    · have := noOwed j mem hk
      simp [hk, this]
    · simp [hk]
  have hRun : (s.classic.running.any fun j =>
      (j.key == k && some j.generation == Classic.generation s.classic k) &&
        some j.number != caller) = false := by
    rw [List.any_eq_false]
    intro j mem
    by_cases hk : j.key = k <;>
      by_cases hg : some j.generation = Classic.generation s.classic k
    · have := noOther j mem hk hg
      simp [hk, hg, this]
    · simp [hk, hg]
    · simp [hk]
    · simp [hk]
  let cleaned : Classic.Service := { s.classic with
      listeners := s.classic.listeners.erase k
      generations := s.classic.generations.filter (·.1 != k) }
  have hRes : unregisterPush s k caller = (some .ok, { s with classic := cleaned }) := by
    simp [unregisterPush, push, ok, listed, hOwed, hRun, cleaned]
  refine ⟨by rw [hRes], ?_⟩
  intro now i hDisp hk
  rw [hRes] at hDisp
  dsimp only [dispatchPush] at hDisp
  have hGen : Classic.generation cleaned i.key = some i.generation := by
    unfold Classic.dispatch at hDisp
    split at hDisp
    · simp at hDisp
    · split at hDisp
      · rename_i cond
        simp only [Option.some.injEq] at hDisp
        subst hDisp
        simp only [Bool.and_eq_true, beq_iff_eq] at cond
        exact cond.1.2
      · simp at hDisp
  rw [hk] at hGen
  have hNone : (s.classic.generations.filter (·.1 != k)).lookup k = none := by
    rw [List.lookup_eq_none_iff]
    intro a hmem
    have hne : a.1 ≠ k := bne_iff_ne.mp (List.mem_filter.mp hmem).2
    exact bne_iff_ne.mpr (Ne.symm hne)
  simp [Classic.generation, cleaned, hNone] at hGen

/-- A checked deployment carries its own route evidence, its admitted encodings and
a contract that passes with the declared promises. -/
theorem deployment_declared (d : Deployment) :
    checkContract d.contract d.declared.opaqueForward d.declared.endToEnd = none ∧
      d.contract.address ∈ d.declared.routes ∧
      ∀ n ∈ slotEncodings d.contract, n ∈ d.declared.encodings := by
  have h := d.admitted
  unfold declarationError at h
  cases hc : checkContract d.contract d.declared.opaqueForward d.declared.endToEnd with
  | some e => simp [hc] at h
  | none =>
    simp only [hc, Option.orElse] at h
    split at h
    · cases h
    · rename_i hr
      simp at h
      exact ⟨rfl, by simpa using hr, h⟩

/-- Any explicit promise the contract cannot honor rejects deployment. -/
theorem deploy_promise_refused (c : Contract) (s : Service) (d : Declared) (e : SetupError)
    (bad : checkContract c d.opaqueForward d.endToEnd = some e) :
    deploy c s d = .error e := by
  have first : declarationError c d = some e := by simp [declarationError, bad]
  unfold deploy
  split
  · rename_i why h; rw [first] at h; cases h; rfl
  · rename_i h; rw [first] at h; cases h

/-- Express affinity with an explicit conflicting bound is rejected by name. -/
theorem affinity_conflict :
    checkContract { method with affinity := true, connections := true, boundary := .bound 100 } =
      some (.boundaryConflict method.address) := by decide

/-- Invalid expiry codes name their own method scope. -/
theorem status_names_scope :
    checkContract { method with expiry := some 6 } = some (.status method.address) ∧
    checkContract { method with address := ⟨"service",3,1,1,5⟩, expiry := some 6 } =
      some (.status ⟨"service",3,1,1,5⟩) := by decide

/--  (`up-l3/usubscription/v4/someip-sd.adoc`): a late Ack tagged for expired request
`r1` is attributed to `r1` alone; if another subscribed request `r2` uses target `(inst, major)`,
zero `StopSubscribeEventGroup` entries are emitted, whereas if no other subscribed request uses
`(inst, major)`, exactly one stop is emitted. -/
theorem sd_late_ack_shared_target_no_stop (r1 r2 inst major : Nat) (hNe : r2 ≠ r1)
    (active : List (Nat × Nat × Nat)) (hMem : (r2, inst, major) ∈ active) :
    sdLateAckDecision r1 inst major active = ⟨r1, 0⟩ := by
  have hAny : active.any (fun (req, i, m) => req != r1 && i == inst && m == major) = true := by
    rw [List.any_eq_true]
    exact ⟨(r2, inst, major), hMem, by simp [hNe]⟩
  simp [sdLateAckDecision, hAny]

/--  (`up-l3/usubscription/v4/someip-sd.adoc`): when no other subscribed request uses
target `(inst, major)`, a late Ack tagged for `r1` is attributed to `r1` and emits exactly one
`StopSubscribeEventGroup`. -/
theorem sd_late_ack_unshared_target_emits_one_stop (r1 inst major : Nat)
    (active : List (Nat × Nat × Nat))
    (hNone : ∀ req i m, (req, i, m) ∈ active → req ≠ r1 → i = inst → m ≠ major) :
    sdLateAckDecision r1 inst major active = ⟨r1, 1⟩ := by
  have hAny : active.any (fun (req, i, m) => req != r1 && i == inst && m == major) = false := by
    rw [List.any_eq_false]
    intro x hx
    rcases x with ⟨req, i, m⟩
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
    intro h12 h3
    exact hNone req i m hx h12.1 h12.2 h3
  simp [sdLateAckDecision, hAny]

end UPProtocol.Transport.SomeIp
