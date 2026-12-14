import UPProtocol.Spec.Transport.Translator

/-!
# SOME/IP table inversion, correlation and reuse boundaries

## Main definitions

* `Table`, `conflict`, `translate`, `checkContract`, `parse`, `answerSlot`, `inbound`.
* `Cache`, `live`, `attemptsFor`, `prepare`, `activate`, `settle`, `forward`, `restart`.
* `judge`, `reverseClaim`, `sendRequest`, `deliver`, `sendEvent`, `ingest`, `tick`.

## Main theorems

* `table_round_trip`, `generated_echo`, `error_zero_refused`, `commstatus_defaults`,
  `commstatus_defaults_all`.
* `live_keys_unique`, `strict_candidate`, `retry_claims`, `cycle_counterexample`,
  `restart_loses_open_entries`, `restart_fences_associations`, `assign_full_refused`,
  `refused_transfer_not_release`, `prepare_row1_first`.
* `reverse_count`, `sequential_unregister_push`, `ingest_tick_reoffers`.

## up-spec References

* `up-l1/bindings/someip/stock-profile-and-identifiers.adoc`
  * `dsn~up-transport-someip-identifiers~1`
* `up-l1/bindings/someip/message-type-and-status.adoc`
  * `dsn~up-transport-someip-commstatus-mapping~3`
* `up-l1/bindings/someip/inbound-admission.adoc`
  * `dsn~up-transport-someip-inbound-admission-stop-first~1`
  * `dsn~up-transport-someip-in1-short-length-ignored~2`
  * `dsn~up-transport-someip-request-list~2`
* `up-l1/bindings/someip/uuids.adoc`
  * `dsn~up-transport-someip-session-candidate-order~1`
  * `dsn~up-transport-someip-live-uniqueness~1`
  * `dsn~up-transport-someip-restart-cycle-reset~1`
  * `dsn~up-transport-someip-event-session~1`
* `up-l1/bindings/someip/entry-lifecycle-rules.adoc`
  * `dsn~up-transport-someip-entry-lifecycles~3`
* `up-l1/bindings/someip/forward-entry-lifecycle.adoc`
  * `dsn~up-transport-someip-fw4-caller-retry-permitted~1`
  * `dsn~up-transport-someip-fw5-response-offered~1`
  * `dsn~up-transport-someip-fw8-reoffer-until-terminal~1`
  * `dsn~up-transport-someip-connection-loss-policy~1`
* `up-l1/bindings/someip/reverse-entry-lifecycle.adoc`
  * `dsn~up-transport-someip-rv8-entry-reopened~1`
* `up-l1/bindings/someip/caller-results-and-notifications.adoc`
  * `dsn~up-transport-someip-results~4`
  * `dsn~up-transport-someip-results-return-first~1`
  * `dsn~up-transport-someip-result-row7-unavailable~3`
* `up-l1/bindings/someip/service-translation-delivery.adoc`
  * `req~up-transport-someip-delivery-acceptance~3`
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

/-- `eligibleAt` eligibility and strict expiry partition every tick, including reconnects. -/
theorem inclusive_partition (now deadline : Nat) :
    eligibleAt now deadline = true ↔ ¬deadline < now := by
  simp [eligibleAt]

-- Concrete inclusive-boundary guard for T10 (`eligibleAt D D = true`).
#guard eligibleAt 1500 1500 = true
#guard eligibleAt 1501 1500 = false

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

/-- Decode one complete inbound response against a zero-capacity pull store so the mandatory FW5
first offer is refused under FW8, retaining the claimed answer in `.forwardOffer` for inspection. -/
def answer (s : Cache) (time : Nat) (bs : Bytes) : Cache :=
  let service := (rpc 0 s).service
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
  simp only [reverseClientAbsent] at *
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
  split <;> simp [withdraw, clearReoffer]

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
generation has not yet started or been discharged, preserving `owed`, `listeners`, `running`,
`generations` and `cache` intact while persisting any valid in-callback caller mark. -/
theorem push_unregister_waits_for_owed (s : Service) (k : Classic.Registration)
    (caller : Option Nat) (push : s.classic.config.push = true)
    (ok : k.pattern.valid = true) (listed : k ∈ s.classic.listeners)
    (i : Classic.Invocation) (owed : i ∈ s.classic.owed)
    (key : i.key = k) (gen : some i.generation = Classic.generation s.classic k) :
    let res := unregisterPush s k caller
    res.1 = none ∧ res.2.classic.owed = s.classic.owed ∧
      res.2.classic.listeners = s.classic.listeners ∧
      res.2.classic.running = s.classic.running ∧
      res.2.classic.generations = s.classic.generations ∧
      res.2.cache = s.cache := by
  have lc : s.classic.listeners.contains k = true := by simpa using listed
  have hasOwed : (s.classic.owed.any fun j =>
      j.key == k && some j.generation == Classic.generation s.classic k) = true :=
    List.any_eq_true.mpr ⟨i, owed, by simp [key, gen]⟩
  simp only [unregisterPush, unregisterPushMany, push, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, ok, lc, hasOwed, Bool.true_or, and_self]

/-- Translator push unregistration waits for any running invocation of the ending generation that
is unexempt (either the caller is outside the ending generation, or `i` is neither the caller nor
already marked in `s.classic.unregistering`), preserving `owed` and all unrelated state. -/
theorem push_unregister_waits_for_other_running (s : Service) (k : Classic.Registration)
    (caller : Option Nat) (push : s.classic.config.push = true)
    (ok : k.pattern.valid = true) (listed : k ∈ s.classic.listeners)
    (i : Classic.Invocation) (run : i ∈ s.classic.running)
    (key : i.key = k) (gen : some i.generation = Classic.generation s.classic k)
    (unexempt : (∀ c ∈ s.classic.running, c.key = k →
        some c.generation = Classic.generation s.classic k → some c.number ≠ caller) ∨
      (some i.number ≠ caller ∧ i.number ∉ s.classic.unregistering)) :
    let res := unregisterPush s k caller
    res.1 = none ∧ res.2.classic.owed = s.classic.owed ∧
      res.2.classic.listeners = s.classic.listeners ∧
      res.2.classic.running = s.classic.running ∧
      res.2.classic.generations = s.classic.generations ∧
      res.2.cache = s.cache := by
  have lc : s.classic.listeners.contains k = true := by simpa using listed
  let g := Classic.generation s.classic k
  let ending := fun (j : Classic.Invocation) => j.key == k && some j.generation == g
  let liveCallers :=
    (s.classic.running.filter fun j => ending j && caller.toList.contains j.number).map (·.number)
  have hBlocked : (s.classic.running.any fun j =>
      ending j && (!(!liveCallers.isEmpty) ||
        (!liveCallers.contains j.number &&
          !s.classic.unregistering.contains j.number))) = true := by
    apply List.any_eq_true.mpr
    refine ⟨i, run, ?_⟩
    have hEnd : ending i = true := by simp [ending, g, key, gen]
    rcases unexempt with hOut | ⟨hNe, hFresh⟩
    · have hEmpty : liveCallers = [] := by
        simp only [liveCallers, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro c hc
        simp only [Bool.and_eq_true, ending, g, beq_iff_eq, not_and]
        intro hkg hIn
        cases caller with
        | none => simp at hIn
        | some cid =>
          simp only [Option.toList_some, List.contains_cons, List.contains_nil, Bool.or_false,
            beq_iff_eq] at hIn
          exact hOut c hc hkg.1 hkg.2 (congrArg some hIn)
      simp [hEnd, hEmpty]
    · have hNotMem : i.number ∉ liveCallers := by
        intro hMem
        obtain ⟨c, hcFilt, hEq⟩ := List.mem_map.mp hMem
        have hIn : caller.toList.contains c.number = true :=
          (Bool.and_eq_true _ _).mp (List.mem_filter.mp hcFilt).2 |>.2
        cases caller with
        | none => simp at hIn
        | some cid =>
          simp only [Option.toList_some, List.contains_cons, List.contains_nil, Bool.or_false,
            beq_iff_eq] at hIn
          exact hNe (congrArg some (hEq.symm.trans hIn))
      simp [hEnd, hNotMem, hFresh]
  have hCond : (s.classic.owed.any ending || s.classic.running.any (fun j =>
      ending j && (!(!liveCallers.isEmpty) ||
        (!liveCallers.contains j.number &&
          !s.classic.unregistering.contains j.number)))) = true := by
    rw [hBlocked, Bool.or_true]
  have hEq : unregisterPush s k caller =
      (none, { s with classic := { s.classic with
        unregistering :=
          (liveCallers.filter fun n => !s.classic.unregistering.contains n).eraseDups ++
            s.classic.unregistering } }) := by
    simp only [unregisterPush, unregisterPushMany, push, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, ok, lc]
    change (if s.classic.owed.any ending || s.classic.running.any (fun j =>
        ending j && (!(!liveCallers.isEmpty) ||
          (!liveCallers.contains j.number && !s.classic.unregistering.contains j.number))) then
        (none, { s with classic := { s.classic with
          unregistering :=
            (liveCallers.filter fun n => !s.classic.unregistering.contains n).eraseDups ++
              s.classic.unregistering } })
      else (some UCode.ok, _)) = _
    rw [hCond]; rfl
  simp [hEq]

/-- Once every owed invocation has started or expired and either no invocation of the ending
generation is running or `caller` is a live inside caller and every running invocation of that
generation is `caller` or already marked, `unregisterPush` completes with `.ok` and prevents any
later start for `k`. -/
theorem push_unregister_completes_when_clear (s : Service) (k : Classic.Registration)
    (caller : Option Nat) (push : s.classic.config.push = true)
    (ok : k.pattern.valid = true) (listed : k ∈ s.classic.listeners)
    (noOwed : ∀ i ∈ s.classic.owed, i.key = k →
      some i.generation ≠ Classic.generation s.classic k)
    (noOther : ∀ i ∈ s.classic.running, i.key = k →
      some i.generation = Classic.generation s.classic k →
      (∃ c ∈ s.classic.running, c.key = k ∧ some c.generation = Classic.generation s.classic k ∧
        some c.number = caller) ∧
      (some i.number = caller ∨ i.number ∈ s.classic.unregistering)) :
    (unregisterPush s k caller).1 = some .ok ∧
      ∀ now i, (dispatchPush (unregisterPush s k caller).2 now).1 = some i → i.key ≠ k := by
  have lc : s.classic.listeners.contains k = true := by simpa using listed
  let g := Classic.generation s.classic k
  let ending := fun (j : Classic.Invocation) => j.key == k && some j.generation == g
  let liveCallers :=
    (s.classic.running.filter fun j => ending j && caller.toList.contains j.number).map (·.number)
  have hOwed : s.classic.owed.any ending = false := by
    rw [List.any_eq_false]
    intro j mem
    by_cases hk : j.key = k
    · have := noOwed j mem hk
      simp [ending, g, hk, this]
    · simp [ending, hk]
  have hRun : (s.classic.running.any fun j =>
      ending j && (!(!liveCallers.isEmpty) ||
        (!liveCallers.contains j.number &&
          !s.classic.unregistering.contains j.number))) = false := by
    rw [List.any_eq_false]
    intro j mem
    by_cases hk : j.key = k <;> by_cases hg : some j.generation = g
    · obtain ⟨⟨c, hcMem, hcK, hcG, hcN⟩, hSelfOrMark⟩ := noOther j mem hk hg
      have hcIn : c.number ∈ caller.toList := by
        cases caller with
        | none => simp at hcN
        | some cid =>
          have : c.number = cid := Option.some.inj hcN
          simp [this]
      have hcLive : c.number ∈ liveCallers :=
        List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcMem, by simp [ending, g, hcK, hcG, hcIn]⟩, rfl⟩
      have hNonEmpty : liveCallers.isEmpty = false := by
        cases hlc : liveCallers with
        | nil => rw [hlc] at hcLive; cases hcLive
        | cons _ _ => rfl
      rcases hSelfOrMark with hSelf | hMark
      · have hjIn : j.number ∈ caller.toList := by
          cases caller with
          | none => simp at hSelf
          | some cid =>
            have : j.number = cid := Option.some.inj hSelf
            simp [this]
        have hjLive : j.number ∈ liveCallers :=
          List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨mem, by simp [ending, g, hk, hg, hjIn]⟩, rfl⟩
        simp [ending, g, hk, hg, hNonEmpty, hjLive]
      · simp [ending, g, hk, hg, hNonEmpty, hMark]
    · simp [ending, g, hk, hg]
    · simp [ending, hk]
    · simp [ending, hk]
  let newMarks := (liveCallers.filter fun n => !s.classic.unregistering.contains n).eraseDups
  let cleaned : Classic.Service := { s.classic with
      unregistering := newMarks ++ s.classic.unregistering
      listeners := s.classic.listeners.erase k
      generations := s.classic.generations.filter (·.1 != k) }
  have hRes : unregisterPush s k caller = (some UCode.ok, { s with classic := cleaned }) := by
    simp only [unregisterPush, unregisterPushMany, push, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, ok, lc]
    change (if s.classic.owed.any ending || s.classic.running.any (fun j =>
        ending j && (!(!liveCallers.isEmpty) ||
          (!liveCallers.contains j.number && !s.classic.unregistering.contains j.number))) then _
      else (some UCode.ok, { s with classic := cleaned })) = _
    rw [hOwed, hRun]; rfl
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

/-- Late SD Ack stop decision (`up-l3/usubscription/v4/someip-sd.adoc`): a late Ack tagged for
expired request `r1` is attributed to `r1` alone; if another subscribed request `r2` uses target
`(inst, major)`, zero `StopSubscribeEventGroup` entries are emitted, whereas if no other
subscribed request uses `(inst, major)`, exactly one stop is emitted. -/
theorem sd_late_ack_shared_target_no_stop (r1 r2 inst major : Nat) (hNe : r2 ≠ r1)
    (active : List (Nat × Nat × Nat)) (hMem : (r2, inst, major) ∈ active) :
    sdLateAckDecision r1 inst major active = ⟨r1, 0⟩ := by
  have hAny : active.any (fun (req, i, m) => req != r1 && i == inst && m == major) = true := by
    rw [List.any_eq_true]
    exact ⟨(r2, inst, major), hMem, by simp [hNe]⟩
  simp [sdLateAckDecision, hAny]

/-- Late SD Ack stop decision (`up-l3/usubscription/v4/someip-sd.adoc`): when no other subscribed
request uses target `(inst, major)`, a late Ack tagged for `r1` is attributed to `r1` and emits
exactly one `StopSubscribeEventGroup`. -/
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

/-! ## Moved Correlation Stage 5 Theorems & Complete Default Status Table (T09 / T11) -/

/-- Restart loses the open entries themselves
(`dsn~up-transport-someip-restart-open-entries-lost~3`): this translator declares no retention
of complete live correlation entries, so no live, pending or assigned entry survives a restart
under any reuse boundary. -/
theorem restart_loses_open_entries (c : Contract) (s : Cache) (now : Nat) (keep : Bool) :
    live (restart c s now keep).journal = [] ∧ (restart c s now keep).pending = [] ∧
      (restart c s now keep).assignments = [] := by
  simp [restart, live]

/-- Under every reuse boundary a restart ends every earlier registered association, so no
pre-restart association can carry a matchable entry afterwards
(`dsn~up-transport-someip-restart-open-entries-lost~3`, `association` bullet). -/
theorem restart_fences_associations (c : Contract) (s : Cache) (now : Nat) (keep : Bool)
    (a : Nat) (mem : a ∈ s.associations) : a ∈ (restart c s now keep).lost := by
  simp [restart, mem]

/-- The declared size bound is enforced (`dsn~up-transport-someip-entry-lifecycles~3`): a full
cache, counting private preparations and live entries, refuses assignment with ResourceExhausted. -/
theorem assign_full_refused (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (client : Client) (ids : Image) (hf : full s = true) :
    assign c s r m client ids = .error .resourceExhausted := by
  simp [assign, hf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A prepared request whose transfer fails before exposure is dropped, not released: it starts
no exclusion record (`dsn~up-transport-someip-entry-lifecycles~3`, eligibility table). -/
theorem refused_transfer_not_release (c : Contract) (s : Cache) (n now : Nat) (g : Transfer) :
    (settle c s n now .refused g).2.releases = s.releases := by
  have act : (activate s n).releases = s.releases := by
    unfold activate; split <;> rfl
  have cur : (settleCursor (activate s n) n .refused).releases = s.releases := by
    unfold settleCursor; split
    · exact act
    · rename_i d _
      cases d.key <;> simp [act]
  simp only [settle]
  split
  · rename_i e _
    split
    · simp [withdraw, count] ; split <;> simp [cur]
    · exact cur
  · exact cur

/-- Result rows apply in table order (`dsn~up-transport-someip-results~4`): row 1
(InvalidArgument) wins over every later row, whatever else holds. -/
theorem prepare_row1_first (d : Deployment) (r : Runtime) (m : Message) (bad : m.valid = false) :
    prepare d r m = .error .invalidArgument := by
  simp [prepare, bad, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Complete default outbound SOME/IP return-code table
(`dsn~up-transport-someip-commstatus-mapping~3`) stated independently of `encodeCode` across all
17 canonical `UCode` values for both `legacyReady` settings. -/
theorem commstatus_defaults_all (c : Contract) (none_ : c.outboundCodes = []) (u : UCode) :
    encodeCode c u =
      match u with
      | .ok => 0
      | .cancelled => 1
      | .unknown => 1
      | .invalidArgument => 1
      | .deadlineExceeded => 1
      | .notFound => 2
      | .alreadyExists => 1
      | .permissionDenied => 1
      | .unauthenticated => 1
      | .resourceExhausted => 1
      | .failedPrecondition => 1
      | .aborted => 1
      | .outOfRange => 1
      | .unimplemented => 1
      | .internal => 1
      | .unavailable => if c.legacyReady then 4 else 1
      | .dataLoss => 9 := by
  cases h : c.legacyReady <;> cases u <;> simp [encodeCode, none_, h]

/-- Default outbound return codes (`dsn~up-transport-someip-commstatus-mapping~3`, six-case
corollary of `commstatus_defaults_all`). -/
theorem commstatus_defaults (c : Contract) (none_ : c.outboundCodes = []) :
    encodeCode c .ok = 0 ∧ encodeCode c .notFound = 2 ∧ encodeCode c .dataLoss = 9 ∧
      encodeCode c .unavailable = (if c.legacyReady then 4 else 1) ∧
      encodeCode c .cancelled = 1 ∧ encodeCode c .internal = 1 :=
  ⟨commstatus_defaults_all c none_ .ok,
   commstatus_defaults_all c none_ .notFound,
   commstatus_defaults_all c none_ .dataLoss,
   commstatus_defaults_all c none_ .unavailable,
   commstatus_defaults_all c none_ .cancelled,
   commstatus_defaults_all c none_ .internal⟩

/-! ## Track B v0.6.0 / Stage 5 Verification Theorems & Guards -/

/-- `dsn~up-transport-someip-commstatus-mapping~3`: `UCode.ok` always encodes to `0x00` (`E_OK`). -/
theorem encodeCode_ok_always_zero (c : Contract) : encodeCode c .ok = 0 := rfl

/-- `dsn~up-transport-someip-commstatus-mapping~3`: for any non-`Ok` canonical `UCode` with an
in-range (`0x20..0x3F`) designated outbound interface-specific code in `outboundCodes`,
`encodeCode` emits that designated code regardless of inbound-only aliases in `codes` or
`legacyReady`. -/
theorem encodeCode_designated_outbound (c : Contract) (status : UCode) (code : UInt8)
    (hNe : status ≠ .ok) (hRange : 32 ≤ code ∧ code < 64)
    (hLookup : c.outboundCodes.lookup status = some code) :
    encodeCode c status = code := by
  cases status <;> first | contradiction | simp [encodeCode, hLookup, hRange.1, hRange.2]

/-- `dsn~up-transport-someip-commstatus-mapping~3`: an out-of-range override outside `0x20..0x3F`
is never emitted by `encodeCode`, even on an unchecked `Contract`. -/
theorem encodeCode_override_bounded (c : Contract) (status : UCode) :
    let code := encodeCode c status
    code = 0 ∨ code = 1 ∨ code = 2 ∨ code = 4 ∨ code = 9 ∨ (32 ≤ code ∧ code < 64) := by
  unfold encodeCode
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · rename_i code _
      by_cases h : (32 ≤ code && code < 64) = true
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases status <;> simp <;> try (split <;> simp)
    · cases status <;> simp <;> try (split <;> simp)

/-- `dsn~up-transport-someip-commstatus-mapping~3`: inbound-only aliases in `codes` never affect
`encodeCode` when no designated outbound override is declared for `status`. -/
theorem encodeCode_inbound_only_uses_default (c : Contract) (status : UCode)
    (hNone : c.outboundCodes.lookup status = none) :
    encodeCode c status = encodeCode { c with codes := [] } status := by
  simp [encodeCode, hNone]

section CommstatusStage5Guards
private def aliasContract : Contract :=
  { method with
    codes := [(0x22, .failedPrecondition), (0x21, .failedPrecondition)]
    outboundCodes := [(.failedPrecondition, 0x21)] }
-- Inbound-only alias 0x22 listed first does NOT hijack outbound encoding (picks designated 0x21).
#guard checkContract aliasContract == none
#guard encodeCode aliasContract .failedPrecondition == 0x21
#guard decodeCode aliasContract 0x21 == .failedPrecondition
#guard decodeCode aliasContract 0x22 == .failedPrecondition
-- Inbound-only alias with no designated outbound code falls back to default E_NOT_OK (0x01).
#guard encodeCode { method with codes := [(0x22, .failedPrecondition)] } .failedPrecondition == 1
-- Duplicate outbound designations for one UCode are rejected at setup.
#guard checkContract { method with
    outboundCodes := [(.failedPrecondition, 0x21), (.failedPrecondition, 0x22)] } ==
  some (.status method.address)
-- Outbound override for Ok or out-of-range wire code is rejected at setup.
#guard checkContract { method with outboundCodes := [(.ok, 0x21)] } ==
  some (.status method.address)
#guard checkContract { method with outboundCodes := [(.internal, 0x01)] } ==
  some (.status method.address)
#guard checkContract { method with outboundCodes := [(.internal, 0x40)] } ==
  some (.status method.address)
-- Many-to-one outbound projection is permitted.
#guard checkContract { method with
    outboundCodes := [(.failedPrecondition, 0x21), (.internal, 0x21)] } == none
-- Designated outbound code for Unavailable takes precedence over legacyReady (E_NOT_READY 0x04).
#guard encodeCode { method with legacyReady := true, outboundCodes := [(.unavailable, 0x25)] }
    .unavailable == 0x25
#guard encodeCode { method with legacyReady := true } .unavailable == 4
end CommstatusStage5Guards

/-- `dsn~up-transport-someip-in1-short-length-ignored~2`: once the 8-byte header prefix holding
the SOME/IP Length field is present, a Length below 8 is discarded immediately before withholding,
even on a partial streaming read (`bs.length < 16`, `more = true`). -/
theorem in1_short_length_discarded_before_withhold (c : Contract) (ctx : Context) (bs : Bytes)
    (more : Bool) (reassembly : Reassembly)
    (hNotSd : bs.take 4 ≠ [255, 255, 129, 0])
    (hLen8 : 8 ≤ bs.length) (hShort : number bs 4 4 < 8) :
    inbound c ctx bs more reassembly = .discarded := by
  have hSd : (bs.take 4 == [255, 255, 129, 0]) = false := beq_false_of_ne hNotSd
  have hDecl : (declaredLength? bs).any (· < 8) = true := by
    simp [declaredLength?, hLen8, hShort]
  simp [inbound, hSd, hDecl]

/-- `dsn~up-transport-someip-in1-uncompletable-discarded~2`: an overlong framed unit whose byte
count already exceeds `Length + 8` can never become complete by reading more bytes and is
discarded even when `more = true`. -/
theorem in1_overlong_unit_discarded_even_when_more (c : Contract) (ctx : Context) (bs : Bytes)
    (more : Bool) (reassembly : Reassembly) (w : Wire)
    (hNotSd : bs.take 4 ≠ [255, 255, 129, 0])
    (hParsed : parse bs = some w) (hNoCookie : cookie ctx w = false)
    (hOver : bs.length > w.length.toNat + 8) :
    inbound c ctx bs more reassembly = .discarded := by
  have hSd : (bs.take 4 == [255, 255, 129, 0]) = false := beq_false_of_ne hNotSd
  unfold inbound
  simp only [hSd, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rw [hParsed]
    simp only [hNoCookie, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · have hNotLt : ¬(bs.length < w.length.toNat + 8) := by omega
      simp [hNotLt]

section FramingStage5Guards
-- 8-byte and 12-byte partial headers with Length < 8 are discarded even when `more = true`.
#guard inbound method (runtime 1000).ctx [0,3,0,7,0,0,0,7] true == .discarded
#guard inbound method (runtime 1000).ctx [0,3,0,7,0,0,0,0,0,17,0,1] true == .discarded
-- 8-byte partial header with Length = 8 is still withheld when `more = true`, discarded if false.
#guard inbound method (runtime 1000).ctx [0,3,0,7,0,0,0,8] true == .withheld
#guard inbound method (runtime 1000).ctx [0,3,0,7,0,0,0,8] false == .discarded
-- 17-byte overlong frame (Length = 8 expects 16 bytes) is discarded even when `more = true`.
#guard inbound method (runtime 1000).ctx ((answerBytes 1) ++ [99]) true == .discarded
-- 16-byte truncated frame (Length = 12 expects 20 bytes) is withheld when `more = true`.
#guard inbound method (runtime 1000).ctx ((answerBytes 1).set 7 12) true == .withheld
#guard inbound method (runtime 1000).ctx ((answerBytes 1).set 7 12) false == .discarded
end FramingStage5Guards

/-- `dsn~up-transport-someip-result-row7-unavailable~3` and `dsn~up-transport-someip-results~4`:
a reverse preflight succeeds only when neither the entry's stored client association nor its stored
remote client endpoint is known closed/unreachable before transfer. -/
theorem reverse_client_endpoint_present (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (unreachable : List Endpoint) (e : Entry) (w : Wire)
    (ok : reversePreflight c s r m unreachable = .ok (e, w)) :
    e.draft.connection.any r.closedClients.contains = false ∧
      e.remoteEndpoint.any unreachable.contains = false := by
  simp only [reversePreflight, Bind.bind, Except.bind] at ok
  repeat' first | contradiction | split at ok
  cases ok
  simp only [reverseClientAbsent] at *
  simp_all

/-- `dsn~up-transport-someip-result-row7-unavailable~3` and `dsn~up-transport-someip-results~4`:
a connectionless reverse entry (`connection = none`) whose stored remote client endpoint is known
unreachable is refused at row 7 with `UCode.Unavailable`, leaves the journal unchanged, and counts
exactly one `.responseRefused`. -/
theorem reverse_connectionless_unreachable_refused (c : Contract) (s : Cache) (r : Runtime)
    (m : Message) (unreachable : List Endpoint) (e : Entry) (rk : Received) (w : Wire)
    (hValid : m.valid = true) (hKind : m.kind = .response) (hPerm : forbidden r m = false)
    (hSel : selected s m r.now = some e)
    (hKey : e.draft.key = .incoming rk) (hConn : e.draft.connection = none)
    (hSrc : e.draft.request.sink = some m.source) (hSnk : m.sink = some e.draft.request.source)
    (hOrig : e.draft.contract = c) (hAddr : c.address = m.source) (hSrv : c.server = r.ctx.server)
    (hWire : reverseWire c e.draft.wire m = some w) (hFresh : m.fresh r.now = true)
    (hUnreach : rk.remote ∈ unreachable) :
    reverseClaim c s r m unreachable = (.error .unavailable, count s .responseRefused) := by
  have hAbsent : reverseClientAbsent r e unreachable = true := by
    simp [reverseClientAbsent, Entry.remoteEndpoint, hKey, hConn, hUnreach]
  have hKindBne : (m.kind != .response) = false := by rw [hKind]; rfl
  have hPre : reversePreflight c s r m unreachable = .error .unavailable := by
    unfold reversePreflight
    simp [hValid, hKindBne, hPerm, hSel, hSrc, hSnk, hOrig, hAddr, hSrv, hWire, hFresh, hAbsent,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  simp [reverseClaim, hPre]

section ReverseRow7AndRow4Guards
private def udpStock : Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0
private def udpReq : Message :=
  ((byTenure udpActive 0).map (·.draft.request)).getD request
private def udpResp : Message :=
  reply udpReq ⟨0x44C7000, 0x8000000000000012⟩ .ok
private def udpRespExpired : Message :=
  { udpResp with id := ⟨0x3847000, 0x8000000000000013⟩, ttl := some 500 }
private def udpClientEp : Endpoint := ⟨"client", 30501⟩
private def otherEp : Endpoint := ⟨"client", 30599⟩
private def errOf {α : Type} : Except UCode α → Option UCode
  | .error e => some e
  | .ok _ => none
-- Connectionless reverse entry (`connection = none`) refused at row 7 on unreachable endpoint.
#guard ((byTenure udpActive 0).bind (·.draft.connection)) == none
#guard errOf (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).1 ==
  some .unavailable
#guard (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).2.journal ==
  udpActive.journal
#guard (reverseClaim method udpActive (runtime 1100) udpResp [udpClientEp]).2.counts ==
  [.responseRefused]
-- Reachable endpoint (or unrelated unreachable endpoint) proceeds to transfer.
#guard (reverseClaim method udpActive (runtime 1100) udpResp []).1.toOption.isSome
#guard (reverseClaim method udpActive (runtime 1100) udpResp [otherEp]).1.toOption.isSome
-- Row 5 (DeadlineExceeded) precedes row 7 (Unavailable) on an expired matchable response.
#guard errOf (reverseClaim method udpActive (runtime 1450) udpRespExpired [udpClientEp]).1 ==
  some .deadlineExceeded
-- Stage 5 dsn~up-transport-someip-results~4 row 4: noncanonical commstatus (17, -1) -> OutOfRange,
-- beating row 5/7, while row 3 (NotFound) still precedes row 4 (even if entry expired).
#guard errOf (reverseClaim method udpActive (runtime 1450)
    { udpRespExpired with status := some (17 : Int32) } [udpClientEp]).1 == some .outOfRange
#guard errOf (reverseClaim method udpActive (runtime 1100)
    { udpResp with status := some (-1 : Int32) } []).1 == some .outOfRange
#guard errOf (reverseClaim method {} (runtime 1100)
    { udpResp with status := some (17 : Int32) } []).1 == some .notFound
#guard errOf (reverseClaim method udpActive (runtime 1600)
    { udpResp with status := some (17 : Int32) } [udpClientEp]).1 == some .notFound
end ReverseRow7AndRow4Guards

/-- `dsn~up-transport-someip-results~4`: a Publish carrying an authority-only sink preserves the
contract's authority-to-endpoint selection in `DeliveryContext.selected` and restricts fanout to
those endpoints. -/
theorem publish_selected_preserves_endpoints (c : Contract) (s : Cache) (r : Runtime)
    (m : Message) (subs : List Uri) (delayed : Bool) (u : Uri) (w : Wire)
    (ctx : DeliveryContext) (t : Cache)
    (hKind : m.kind = .publish) (hSink : m.sink = some u)
    (ok : sendEventCtx c s r m subs delayed = .ok (w, ctx, t)) :
    ∃ eps, c.selectedEndpoints u.authority = some eps ∧
      ctx = .selected u.authority eps ∧
      ∀ subscribed, ctx.selectedSubscribers subscribed = subscribed.filter eps.contains := by
  simp only [sendEventCtx, Bind.bind, Except.bind] at ok
  split at ok
  · contradiction
  · split at ok
    · rename_i _ _ x hx
      cases hSel : c.selectedEndpoints u.authority with
      | none => simp [contextFor, hKind, hSink, hSel] at hx
      | some eps =>
        simp [contextFor, hKind, hSink, hSel] at hx
        subst hx
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, rfl, _⟩ := ok
        exact ⟨eps, rfl, rfl, fun _ => rfl⟩
    · contradiction

/-- `dsn~up-transport-someip-results~4`: a Publish whose sink authority is mapped to no endpoint
by the contract is refused at row 4 with `UCode.OutOfRange`. -/
theorem publish_unmapped_sink_outOfRange (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (subs : List Uri) (delayed : Bool) (u : Uri)
    (hValid : m.valid = true) (hPerm : forbidden r m = false)
    (hKind : m.kind = .publish) (hSink : m.sink = some u)
    (hUnmapped : c.selectedEndpoints u.authority = none) :
    sendEventCtx c s r m subs delayed = .error .outOfRange := by
  have hCore : sendEventCore c s r m subs delayed = .error .outOfRange := by
    unfold sendEventCore
    simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPerm]
    cases hi : image c with
    | none => rfl
    | some ids =>
      simp only [hKind, hSink, hUnmapped, Option.isNone_none, Bool.or_true, Bool.true_or,
        ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  simp only [sendEventCtx, hCore, Bind.bind, Except.bind]

section PublishSelectionGuards
private def epA1 : Endpoint := ⟨"10.0.0.1", 30501⟩
private def epA2 : Endpoint := ⟨"10.0.0.2", 30502⟩
private def epB1 : Endpoint := ⟨"10.0.1.1", 30503⟩
private def pubAddr : Uri := ⟨"service", 3, 1, 1, 0x8001⟩
private def pubMsg (sink : Option Uri) : Message :=
  { source := pubAddr, sink, kind := .publish, priority := .cs1, ttl := some 500
    id := ⟨0x3E87000, 0x8000000000000021⟩ }
private def pubCfg : Contract :=
  { method with
    kind := .publish, address := pubAddr
    publishEndpoints := [("zonea", [epA1, epA2]), ("emptyzone", [])] }
-- Mapped Publish sink preserves endpoint selection even when no subscriber is present (no row 7).
#guard ((sendEventCtx pubCfg {} { runtime 1000 with offered := false }
    (pubMsg (some (authorityOnly "zonea"))) []).toOption.map (·.2.1)) ==
  some (.selected "zonea" [epA1, epA2])
#guard (DeliveryContext.selected "zonea" [epA1, epA2]).selectedSubscribers [epA1, epB1] == [epA1]
#guard (DeliveryContext.selected "zonea" [epA1, epA2]).selectedSubscribers [] == []
-- Unmapped authority or empty endpoint list fails at row 4 with OutOfRange.
#guard errOf (sendEventCtx pubCfg {} (runtime 1000) (pubMsg (some (authorityOnly "zoneb"))) []) ==
  some .outOfRange
#guard errOf (sendEventCtx pubCfg {} (runtime 1000)
    (pubMsg (some (authorityOnly "emptyzone"))) []) ==
  some .outOfRange
-- Duplicate authority mappings in publishEndpoints are rejected at setup.
#guard checkContract { pubCfg with
    publishEndpoints := [("zonea", [epA1]), ("zonea", [epA2])] } == some (.address pubAddr)
-- Sinkless Publish continues to return unrestricted `.fanout`.
#guard ((sendEventCtx pubCfg {} (runtime 1000) (pubMsg none) []).toOption.map (·.2.1)) ==
  some .fanout
end PublishSelectionGuards

/-- `dsn~up-transport-someip-fw8-reoffer-until-terminal~1`: once a forward entry has terminated
(released under FW7, FW9, or FW10), `runOfferSchedule` makes no further offers. -/
theorem fw8_reoffer_stops_on_terminal (c : Contract) (s : Service) (n : Nat) (times : List Nat)
    (env : Nat → Service → Service) (hGone : byTenure s.cache n = none) :
    runOfferSchedule c s n times env = (s, []) := by
  induction times with
  | nil => rfl
  | cons t ts ih =>
    simp [runOfferSchedule, hGone] at ih ⊢
    exact ih

/-- `dsn~up-transport-someip-fw5-response-offered~1`: when a valid answer arrives via `ingest`
for an open forward entry and uProtocol pull delivery has free capacity, the mandatory FW5 first
offer delivers the reconstructed response and releases the entry under FW7 in one step. -/
theorem fw5_ingest_first_offer_delivers :
    let openCache := issue {} request 1000 .accepted
    let s := (rpc 1 openCache).service
    let out := ingest method s (runtime 1050) (answerBytes 1)
    out.classic.fifo.length = 1 ∧
      byTenure out.cache 0 = none ∧
      out.cache.counts = [] := by
  decide +kernel

/-- Helper: releasing an entry whose tenure occurs uniquely in `live s.journal` removes it from
`byTenure`. -/
private theorem byTenure_release_none_of_unique (s : Cache) (n now : Nat) (e : Entry)
    (hTen : byTenure s n = some e)
    (hUnique : ∀ p ∈ live s.journal, p.2.draft.tenure = n → p.1 = e.draft.key) :
    byTenure (release s n now) n = none := by
  simp only [release, hTen, withdraw]
  unfold byTenure
  have hNone : (live ((e.draft.key, none) :: s.journal)).find?
      (fun x => x.2.draft.tenure == n) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [live, List.mem_filter, bne_iff_ne] at hp
    simp only [beq_iff_eq]
    intro ht
    exact hp.2 (hUnique p hp.1 ht)
  simp [hNone]

/-- `dsn~up-transport-someip-fw8-reoffer-until-terminal~1`: for any claimed forward entry whose
tenure occurs uniquely in the live journal, `offer` at `now > e.deadline` releases it under FW10. -/
theorem fw10_offer_past_deadline_releases (c : Contract) (s : Service) (n now : Nat) (e : Entry)
    (ans : Message) (hTen : byTenure s.cache n = some e) (hPhase : e.phase = .forwardOffer ans)
    (hPast : now > e.deadline)
    (hUnique : ∀ p ∈ live s.cache.journal, p.2.draft.tenure = n → p.1 = e.draft.key) :
    byTenure (offer c s n now).cache n = none := by
  have hNotLe : ¬(now ≤ e.deadline) := by omega
  simp only [offer, hTen, hPhase, hPast, ↓reduceIte, expire, hNotLe, count]
  exact byTenure_release_none_of_unique s.cache n now e hTen hUnique

/-- `dsn~up-transport-someip-fw8-reoffer-until-terminal~1`: an `offer` step on a uniquely-tenured
claimed forward entry either releases it (FW7/FW9/FW10) or leaves `journal` identical (FW8, while
advancing `reoffers`). -/
private theorem offer_releases_or_preserves_journal (c : Contract) (s : Service) (n t : Nat)
    (e : Entry) (ans : Message) (hTen : byTenure s.cache n = some e)
    (hPhase : e.phase = .forwardOffer ans)
    (hUnique : ∀ p ∈ live s.cache.journal, p.2.draft.tenure = n → p.1 = e.draft.key) :
    byTenure (offer c s n t).cache n = none ∨ (offer c s n t).cache.journal = s.cache.journal := by
  by_cases hPast : t > e.deadline
  · exact Or.inl (fw10_offer_past_deadline_releases c s n t e ans hTen hPhase hPast hUnique)
  · simp only [offer, hTen, hPhase, hPast, ↓reduceIte]
    have hDelCache : (deliver s ans t).2.cache = s.cache := by
      unfold deliver
      by_cases hv : (!ans.valid || !ans.fresh t) = true
      · simp [hv]
      · simp only [hv]
        cases s.mechanism with
        | leg _ => rfl
        | pull =>
          by_cases hp : (!s.classic.config.pull || s.classic.fifo.length ≥ s.bound) = true <;>
            simp [hp]
        | push =>
          dsimp only
          by_cases hp : (!s.classic.config.push ||
              (Classic.arrive s.classic (some ans) t).owed.length == s.classic.owed.length ||
              (Classic.arrive s.classic (some ans) t).owed.length > s.bound) = true <;> simp [hp]
    rw [hDelCache]
    simp only [endOffer, hTen, hPhase, hPast, ↓reduceIte]
    cases (deliver s ans t).1 with
    | accepted =>
      exact Or.inl (byTenure_release_none_of_unique s.cache n t e hTen hUnique)
    | refused => exact Or.inr (by simp [scheduleReoffer])
    | indeterminate =>
      simp only [count]
      exact Or.inl (byTenure_release_none_of_unique s.cache n t e hTen hUnique)

/-- `dsn~up-transport-someip-fw8-reoffer-until-terminal~1`: running `runOfferSchedule` along
`scheduledTimes sched firstAt e.deadline` (with static delivery environment) ALWAYS terminates a
uniquely-tenured claimed forward entry (`byTenure final.cache n = none`) via FW7, FW9, or FW10. -/
theorem fw8_reoffer_schedule_terminates (c : Contract) (sched : OfferSchedule) (s : Service)
    (n firstAt : Nat) (e : Entry) (ans : Message)
    (hTen : byTenure s.cache n = some e) (hPhase : e.phase = .forwardOffer ans)
    (hUnique : ∀ p ∈ live s.cache.journal, p.2.draft.tenure = n → p.1 = e.draft.key) :
    byTenure (runOfferSchedule c s n
      (scheduledTimes sched firstAt e.deadline)).1.cache n = none := by
  let stepFn : Service × List Nat → Nat → Service × List Nat := fun acc t =>
    match byTenure acc.1.cache n with
    | some e0 => match e0.phase with
      | .forwardOffer _ => (offer c acc.1 n t, acc.2 ++ [t])
      | _ => acc
    | none => acc
  have hStep : ∀ (ts : List Nat) (cur : Service) (log : List Nat),
      (byTenure cur.cache n = none ∨ cur.cache.journal = s.cache.journal) →
      byTenure (ts.foldl stepFn (cur, log)).1.cache n = none ∨
        (ts.foldl stepFn (cur, log)).1.cache.journal = s.cache.journal := by
    intro ts
    induction ts with
    | nil => intro cur log h; exact h
    | cons t rest ih =>
      intro cur log h
      rw [List.foldl_cons]
      rcases h with hGone | hEq
      · have hStepEq : stepFn (cur, log) t = (cur, log) := by simp [stepFn, hGone]
        rw [hStepEq]
        exact ih cur log (Or.inl hGone)
      · have hCurTen : byTenure cur.cache n = some e := by
          unfold byTenure; rw [hEq]; exact hTen
        have hCurUniq : ∀ p ∈ live cur.cache.journal, p.2.draft.tenure = n → p.1 = e.draft.key := by
          rw [hEq]; exact hUnique
        have hStepEq : stepFn (cur, log) t = (offer c cur n t, log ++ [t]) := by
          simp [stepFn, hCurTen, hPhase]
        rw [hStepEq]
        rcases offer_releases_or_preserves_journal c cur n t e ans hCurTen hPhase hCurUniq with
          hRel | hPres
        · exact ih (offer c cur n t) (log ++ [t]) (Or.inl hRel)
        · exact ih (offer c cur n t) (log ++ [t]) (Or.inr (hPres.trans hEq))
  unfold runOfferSchedule scheduledTimes
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  let prefixTimes := (List.range
    (if firstAt < e.deadline then (e.deadline - firstAt) / max 1 sched.interval else 0)).map
      fun i => firstAt + (i + 1) * max 1 sched.interval
  have hMid := hStep prefixTimes s [] (Or.inr rfl)
  change byTenure (stepFn (prefixTimes.foldl stepFn (s, [])) (e.deadline + 1)).1.cache n = none
  generalize hAcc : prefixTimes.foldl stepFn (s, []) = mid at hMid ⊢
  rcases hMid with hGone | hEq
  · dsimp only [stepFn]
    rw [hGone]
    exact hGone
  · have hMidTen : byTenure mid.1.cache n = some e := by
      unfold byTenure; rw [hEq]; exact hTen
    have hMidUniq : ∀ p ∈ live mid.1.cache.journal, p.2.draft.tenure = n → p.1 = e.draft.key := by
      rw [hEq]; exact hUnique
    simp only [stepFn, hMidTen, hPhase]
    exact fw10_offer_past_deadline_releases c mid.1 n (e.deadline + 1) e ans hMidTen hPhase
      (by omega) hMidUniq

/-- T03 (`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`): retained forward answers are
driven on the active `ingest` + `tick` clock path without manual `offer` calls. Exercises issue at
1000 (deadline 1500), interval 10, full queue at 1460, no early/duplicate/backdated offers,
drain at 1489 delivering at 1490, last due attempt at equality 1500, and single
`.answerNotDelivered` loss past `D` (1501), plus clearing `reoffers` on FW7, FW9, FW10, and
`restart`. -/
theorem ingest_tick_reoffers :
    let openC := issue {} request 1000 .accepted
    let s0 : Service := { (rpc 0 openC).service with offerSchedule := { interval := 10 } }
    let s1460 := ingest method s0 (runtime 1460) (answerBytes 1)
    let sEarly := tick method { s1460 with bound := 1 } 0 1469
    let s1470 := tick method s1460 0 1470
    let s1470Dup := tick method { s1470 with bound := 1 } 0 1470
    let sSkip := tick method s1460 0 1485
    let s1480 := tick method s1470 0 1480
    let sFreed1489 := tick method { s1480 with bound := 1 } 0 1489
    let s1490Ok := tick method sFreed1489 0 1490
    let s1490Full := tick method s1480 0 1490
    let s1500Ok := tick method { s1490Full with bound := 1 } 0 1500
    let s1500Full := tick method s1490Full 0 1500
    let s1501 := tick method s1500Full 0 1501
    let sIndet := ingest method { s0 with mechanism := .leg .indeterminate }
      (runtime 1460) (answerBytes 1)
    let afterRestart := restart method s1460.cache 1465 false
    -- Refusal at 1460 retains answer and schedules 1470 with zero counts.
    s1460.classic.fifo.length = 0 ∧ s1460.cache.reoffers.lookup 0 = some 1470 ∧
      s1460.cache.counts = [] ∧
    -- No early offer at 1469 even if capacity is freed.
    sEarly.classic.fifo.length = 0 ∧ sEarly.cache.reoffers.lookup 0 = some 1470 ∧
    -- Refusal at 1470 advances due to 1480; duplicate tick at 1470 does not re-offer.
    s1470.cache.reoffers.lookup 0 = some 1480 ∧ s1470Dup.classic.fifo.length = 0 ∧
    -- Never backdates: jumping from 1460 to 1485 schedules 1495, not 1480.
    sSkip.cache.reoffers.lookup 0 = some 1495 ∧
    -- Drain at 1489 waits until due at 1490, then delivers, releases, and clears reoffers.
    sFreed1489.classic.fifo.length = 0 ∧
      s1490Ok.classic.fifo.length = 1 ∧ byTenure s1490Ok.cache 0 = none ∧
      s1490Ok.cache.reoffers.lookup 0 = none ∧ s1490Ok.cache.counts = [] ∧
      tick method s1490Ok 0 1500 = s1490Ok ∧ tick method s1490Ok 0 1501 = s1490Ok ∧
    -- Last due attempt at deadline equality (1500) succeeds when capacity frees at 1500.
    s1500Ok.classic.fifo.length = 1 ∧ byTenure s1500Ok.cache 0 = none ∧
      s1500Ok.cache.reoffers.lookup 0 = none ∧ s1500Ok.cache.counts = [] ∧
    -- Permanent refusal past D (1501) counts exactly one loss and clears reoffers.
    s1500Full.cache.counts = [] ∧ byTenure s1501.cache 0 = none ∧
      s1501.cache.reoffers.lookup 0 = none ∧ s1501.cache.counts = [.answerNotDelivered] ∧
      tick method s1501 0 1502 = s1501 ∧
    -- FW9 indeterminate and restart both clear reoffers.
    sIndet.cache.reoffers = [] ∧ sIndet.cache.counts = [.uncertain] ∧
      afterRestart.reoffers = [] := by
  decide +kernel

/-- `dsn~up-transport-someip-entry-lifecycles~3`: strict expiry boundary (`t ≤ deadline`
is matchable, `t = deadline + 1` is unmatchable). -/
theorem matchable_deadline_boundary (e : Entry) (hOpen : e.phase = .openCall) :
    matchable e e.deadline = true ∧ matchable e (e.deadline + 1) = false := by
  simp [matchable, isWithinDeadline, hOpen]

section ForwardScheduleAndLifecycleGuards
private def openFwd : Cache := issue {} request 1000 .accepted
private def ansWire : Wire := (parse (answerBytes 1)).getD
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0x80 }
private def sched10 : OfferSchedule := { interval := 10 }
-- FW5 first offer with free pull capacity delivers and releases immediately at [1050].
private def drvImmediate := driveForwardAnswer method sched10 (rpc 1 openFwd).service
  (runtime 1050) ansWire
#guard drvImmediate.2 == [1050]
#guard drvImmediate.1.classic.fifo.length == 1
#guard byTenure drvImmediate.1.cache 0 == none
#guard drvImmediate.1.cache.counts == []
-- FW8 re-offer recovers when pull frees at 1490 (retries 1470, 1480, 1490; stops before 1500).
private def drvRecover := driveForwardAnswer method sched10 (rpc 0 openFwd).service
  (runtime 1470) ansWire (fun t sv => if t == 1490 then { sv with bound := 1 } else sv)
#guard drvRecover.2 == [1470, 1480, 1490]
#guard drvRecover.1.classic.fifo.length == 1
#guard byTenure drvRecover.1.cache 0 == none
#guard drvRecover.1.cache.counts == []
-- FW8 retries through deadline 1500 with zero FW8 counts, then FW10 expires once at 1501.
private def drvExpire := driveForwardAnswer method sched10 (rpc 0 openFwd).service
  (runtime 1470) ansWire
#guard drvExpire.2 == [1470, 1480, 1490, 1500, 1501]
#guard byTenure drvExpire.1.cache 0 == none
#guard drvExpire.1.cache.counts == [.answerNotDelivered]
-- FW9 indeterminate leg terminates on first offer with [.uncertain] and zero retries.
private def drvIndet := driveForwardAnswer method sched10
  { (rpc 1 openFwd).service with mechanism := .leg .indeterminate } (runtime 1050) ansWire
#guard drvIndet.2 == [1050]
#guard byTenure drvIndet.1.cache 0 == none
#guard drvIndet.1.cache.counts == [.uncertain]
-- Stage 5 dsn~up-transport-someip-entry-lifecycles~3: release restores cache capacity even while
-- retaining an exclusion record in `releases`.
private def cap1Open : Cache := { openFwd with capacity := 1 }
private def cap1Released : Cache := release cap1Open 0 1100
#guard full cap1Open == true
#guard full cap1Released == false
#guard cap1Released.releases.length == 1
end ForwardScheduleAndLifecycleGuards

/-- `req~up-transport-someip-delivery-acceptance~3`: in-callback push unregistration with at least
one live caller in `callers` exempts every live invocation in `callers` and any already-marked
peer in `s.classic.unregistering`, while waiting for any other running invocation of the ending
generation. -/
theorem push_unregister_many_exempts_all_callers (s : Service) (k : Classic.Registration)
    (callers : List Nat) (push : s.classic.config.push = true)
    (ok : k.pattern.valid = true) (listed : k ∈ s.classic.listeners)
    (noOwed : ∀ i ∈ s.classic.owed, i.key = k →
      some i.generation ≠ Classic.generation s.classic k)
    (allExempt : ∀ i ∈ s.classic.running, i.key = k →
      some i.generation = Classic.generation s.classic k →
      (∃ c ∈ s.classic.running, c.key = k ∧ some c.generation = Classic.generation s.classic k ∧
        c.number ∈ callers) ∧
      (i.number ∈ callers ∨ i.number ∈ s.classic.unregistering)) :
    (unregisterPushMany s k callers).1 = some .ok := by
  have lc : s.classic.listeners.contains k = true := by simpa using listed
  let g := Classic.generation s.classic k
  let ending := fun (j : Classic.Invocation) => j.key == k && some j.generation == g
  let liveCallers :=
    (s.classic.running.filter fun j => ending j && callers.contains j.number).map (·.number)
  have hOwed : s.classic.owed.any ending = false := by
    rw [List.any_eq_false]
    intro j mem
    by_cases hk : j.key = k
    · simp [ending, g, hk, noOwed j mem hk]
    · simp [ending, hk]
  have hRun : (s.classic.running.any fun j =>
      ending j && (!(!liveCallers.isEmpty) ||
        (!liveCallers.contains j.number &&
          !s.classic.unregistering.contains j.number))) = false := by
    rw [List.any_eq_false]
    intro j mem
    by_cases hk : j.key = k <;> by_cases hg : some j.generation = g
    · obtain ⟨⟨c, hcMem, hcK, hcG, hcIn⟩, hEx⟩ := allExempt j mem hk hg
      have hcLive : c.number ∈ liveCallers :=
        List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcMem, by simp [ending, g, hcK, hcG, hcIn]⟩, rfl⟩
      have hNonEmpty : liveCallers.isEmpty = false := by
        cases hlc : liveCallers with
        | nil => rw [hlc] at hcLive; cases hcLive
        | cons _ _ => rfl
      rcases hEx with hIn | hMark
      · have hjLive : j.number ∈ liveCallers :=
          List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨mem, by simp [ending, g, hk, hg, hIn]⟩, rfl⟩
        simp [ending, g, hk, hg, hNonEmpty, hjLive]
      · simp [ending, g, hk, hg, hNonEmpty, hMark]
    · simp [ending, g, hk, hg]
    · simp [ending, hk]
    · simp [ending, hk]
  simp only [unregisterPushMany, push, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ok, lc]
  change (if s.classic.owed.any ending || s.classic.running.any (fun j =>
      ending j && (!(!liveCallers.isEmpty) ||
        (!liveCallers.contains j.number && !s.classic.unregistering.contains j.number))) then _
    else (some UCode.ok, _)).1 = some UCode.ok
  rw [hOwed, hRun]; rfl

section DeliveryAcceptanceStage5Guards
private def pushPat : Classic.Pattern := { source := pubAddr }
private def pushReg : Classic.Registration := ⟨pushPat, 1⟩
private def pushBase : Service :=
  let c0 : Classic.Service := { config := { mapping := .zenoh, push := true } }
  { classic := (Classic.register c0 pushReg).2, mechanism := .push, bound := 4 }
private def invMsg (ttl : Option Nat) (nonce : UInt64) : Message :=
  { source := pubAddr, kind := .publish, priority := .cs1, ttl, id := ⟨0x3E87000, nonce⟩ }
-- Two concurrent in-callback callers [0, 1] wait for non-caller 2, then complete when 2 returns.
private def multiRunning : Service :=
  let (_, s1) := deliver pushBase (invMsg (some 100) 0x8000000000000001) 1000
  let (_, s2) := deliver s1 (invMsg (some 100) 0x8000000000000002) 1000
  let (_, s3) := deliver s2 (invMsg (some 100) 0x8000000000000003) 1000
  let (_, r1) := dispatchPush s3 1000
  let (_, r2) := dispatchPush r1 1000
  (dispatchPush r2 1000).2
#guard (unregisterPushMany multiRunning pushReg [0, 1]).1 == none
#guard (unregisterPushMany (returnedPush multiRunning 2) pushReg [0, 1]).1 == some .ok
-- Owed invocation (ttl = 10) runs at t = 1010 and discharges at t = 1011, unblocking unregister.
private def owedTtl10 : Service := (deliver pushBase (invMsg (some 10) 0x8000000000000004) 1000).2
#guard (dispatchPush owedTtl10 1010).1.isSome
#guard (dispatchPush owedTtl10 1011).1 == none
#guard (unregisterPush (dispatchPush owedTtl10 1011).2 pushReg none).1 == some .ok
-- Owed invocation with ttl = 0 never expires and is never discharged at dispatch.
private def owedTtl0 : Service := (deliver pushBase (invMsg (some 0) 0x8000000000000005) 1000).2
#guard (dispatchPush owedTtl0 999999).1.isSome

/-- T02 (`req~up-transport-someip-delivery-acceptance~3`,
`dsn~utransport-unregisterlistener-no-self-wait~2`): sequential `unregisterPush` by 0 then 1
persists 0's mark on wait and succeeds on 1's call; an outside caller still waits for marked 0
after 1 returns until 0 returns; owed invocations block both 0 and 1 while preserving `owed`;
`returnedPush` clears marks; and duplicate removal after completion returns `NotFound`. -/
theorem sequential_unregister_push :
    let (_, s1) := deliver pushBase (invMsg (some 100) 0x8000000000000011) 1000
    let (_, s2) := deliver s1 (invMsg (some 100) 0x8000000000000012) 1000
    let (_, d1) := dispatchPush s2 1000
    let (_, twoRun) := dispatchPush d1 1000
    let u0 := unregisterPush twoRun pushReg (some 0)
    let u1 := unregisterPush u0.2 pushReg (some 1)
    let dup := unregisterPush u1.2 pushReg (some 0)
    -- Outside wait on marked peer 0 after 1 returns, then cleanup and outside Ok.
    let after1 := returnedPush u0.2 1
    let outWait := unregisterPush after1 pushReg none
    let after0 := returnedPush outWait.2 0
    let outOk := unregisterPush after0 pushReg none
    -- Owed invocation blocks both 0 and 1 sequentially while preserving owed.
    let (_, withOwed) := deliver twoRun (invMsg (some 100) 0x8000000000000013) 1000
    let ow0 := unregisterPush withOwed pushReg (some 0)
    let ow1 := unregisterPush ow0.2 pushReg (some 1)
    u0.1 = none ∧ 0 ∈ u0.2.classic.unregistering ∧
      u1.1 = some .ok ∧ pushReg ∉ u1.2.classic.listeners ∧
      dup.1 = some .notFound ∧
      outWait.1 = none ∧ 0 ∉ after0.classic.unregistering ∧ outOk.1 = some .ok ∧
      ow0.1 = none ∧ ow0.2.classic.owed.length = 1 ∧
      ow1.1 = none ∧ ow1.2.classic.owed.length = 1 ∧
      0 ∈ ow1.2.classic.unregistering ∧ 1 ∈ ow1.2.classic.unregistering := by
  decide +kernel
end DeliveryAcceptanceStage5Guards

end UPProtocol.Transport.SomeIp
