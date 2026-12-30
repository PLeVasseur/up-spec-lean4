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
* `reverse_count`, `sequential_unregister_push`, `ingest_tick_reoffers`,
  `drive_forward_answer_times_scheduled`, `drive_forward_answer_service_schedule`.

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
  * `dsn~up-transport-someip-result-row6-resource-exhausted~2`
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

/-- Every invalid row and every later duplicate partner are reported, independently. -/
theorem table_witnesses (f : Field) (before after : List (Nat × Nat)) (x : Nat × Nat) :
    let faults := tableFaults f (before ++ x :: after)
    ((sourceDomain f x.1 && wireDomain f x.2) = false → (x,none) ∈ faults) ∧
    ∀ y ∈ after, x.1 = y.1 ∨ x.2 = y.2 → (x,some y) ∈ faults := by
  induction before with
  | nil =>
    constructor
    · intro h
      simp [tableFaults, h]
    · intro y mem dup
      simp [tableFaults, mem, dup]
  | cons z zs ih =>
    constructor
    · exact fun h => List.mem_append_right _ (ih.1 h)
    · exact fun y mem dup => List.mem_append_right _ (ih.2 y mem dup)

/-- Neither source nor image may repeat in an accepted combined table. -/
theorem conflict_free (f : Field) (xs : List (Nat × Nat)) (ok : conflict f xs = none) :
    (xs.map Prod.fst).Nodup ∧ (xs.map Prod.snd).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [conflict, List.head?_eq_none_iff, tableFaults, List.append_eq_nil_iff,
      List.map_eq_nil_iff, List.filter_eq_nil_iff] at ok
    have absent := ok.1.2
    obtain ⟨left,right⟩ := ih (List.head?_eq_none_iff.mpr ok.2)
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
  simp [blocked, reserved, lock]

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
def declaredFor (c : Contract) : Declared :=
  ⟨[⟨⟨c.address,0⟩,false,false,slotEncodings c⟩],slotEncodings c⟩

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

/-- With room and no hold or exclusion, a known absent peer wins even during private
preparation or after early release while the assignment still awaits settlement. -/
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
    cases result : (deliverChecked s m now).1 <;> simp [offerTimeout,issued,result,count,gone]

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

/-- A fence prevents assignment. The first applicable row determines the refusal code. -/
theorem fenced_refused (c : Contract) (s : Cache) (r : Runtime) (m : Message) (client : Client)
    (ids : Image) (n : Nat) (conn : r.ctx.association = some n) (fenced : n ∈ s.lost) :
    (assign c s r m client ids).toOption = none := by
  simp only [assign, Bind.bind, Except.bind]
  repeat' first | rfl | split
  all_goals simp_all

/-- A fence gives row 7 exactly when no row 6 cause has already refused assignment. -/
theorem fenced_unavailable (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (client : Client) (ids : Image) (n : Nat) (conn : r.ctx.association = some n)
    (fenced : n ∈ s.lost) (room : full s = false)
    (free : row6Blocked c s (.outgoing (scope c r.ctx client.id)
      (candidate s (scope c r.ctx client.id))) r.now = false) :
    assign c s r m client ids = .error .unavailable := by
  simp [assign, room, free, conn, fenced]
  rfl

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
  -- The same runtime already passed the peer check on the first assignment.
  simp only [assign, Bind.bind, Except.bind]
  split
  · rfl
  · simp_all [reserved, assignedUnsettled, candidate]
    rfl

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
    (eligible : (e.draft.contract.reuse == .association &&
      e.draft.connection.any s.lost.contains) = false)
    (other : e.draft.contract ≠ c) :
    forward c s r w = count s .mismatched ∧ (forward c s r w).journal = s.journal := by
  have neq : (e.draft.contract != c) = true := by simpa using other
  simp [forward, found, elig, eligible, neq, count]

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
        exact cond.1.1.2
      · simp at hDisp
  rw [hk] at hGen
  have hNone : (s.classic.generations.filter (·.1 != k)).lookup k = none := by
    rw [List.lookup_eq_none_iff]
    intro a hmem
    have hne : a.1 ≠ k := bne_iff_ne.mp (List.mem_filter.mp hmem).2
    exact bne_iff_ne.mpr (Ne.symm hne)
  simp [Classic.generation, cleaned, hNone] at hGen

private theorem routes_checked (c : Contract) (rs : List ForwardRoute)
    (h : routesError c rs = none) : ∀ r ∈ rs, routeError c r = none := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [routesError] at h
    cases he : routeError c r with
    | some e => simp [he] at h
    | none =>
      simp only [he, Option.orElse] at h
      split at h
      · contradiction
      · exact List.forall_mem_cons.mpr ⟨he, ih h⟩

/-- Every declared leg is bound to this method or event and can name only encodings
admitted by its slots. The deployment allowlist is a separate check in the other direction. -/
theorem deployment_declared (d : Deployment) :
    checkContract d.contract = none ∧ d.declared.routes ≠ [] ∧
    (∀ r ∈ d.declared.routes, r.id.scope = d.contract.address ∧
      r.opaqueForward = false ∧ r.endToEnd = false ∧
      ∀ n ∈ r.encodings, n ∈ slotEncodings d.contract) ∧
    ∀ n ∈ slotEncodings d.contract, n ∈ d.declared.encodings := by
  have h := d.admitted
  unfold declarationError at h
  cases hc : checkContract d.contract with
  | some e => simp [hc] at h
  | none =>
    simp only [hc, Option.orElse] at h
    split at h
    · contradiction
    · rename_i nonempty
      cases hr : routesError d.contract d.declared.routes with
      | some e => simp [hr] at h
      | none =>
        refine ⟨rfl, by simpa using nonempty, ?_, by simpa [hr, Option.orElse] using h⟩
        intro r mem
        have he := routes_checked _ _ hr r mem
        unfold routeError at he
        split at he
        · contradiction
        · rename_i scopeOk
          cases ho : r.opaqueForward <;> cases hp : r.endToEnd <;>
            simp [promiseError, ho, hp, Option.orElse] at he
          exact ⟨by simpa using scopeOk, rfl, rfl, he⟩

/-- Any diagnosed declaration error reaches the deployment boundary unchanged. -/
theorem deploy_error (c : Contract) (s : Service) (d : Declared) (e : SetupError)
    (bad : declarationError c d = some e) : deploy c s d = .error e := by
  unfold deploy
  split
  · rename_i why h; rw [bad] at h; cases h; rfl
  · rename_i h; rw [bad] at h; cases h

/-- An unachievable promise on the first leg of a valid contract refuses that route by name. -/
theorem deploy_promise_refused (c : Contract) (s : Service) (r : ForwardRoute)
    (rs : List ForwardRoute) (allowed : List Nat) (e : SetupError)
    (ok : checkContract c = none) (scopeOk : r.id.scope = c.address)
    (bad : promiseError r.id r.opaqueForward r.endToEnd = some e) :
    deploy c s ⟨r :: rs,allowed⟩ = .error e := by
  apply deploy_error
  simp [declarationError, ok, routesError, routeError, scopeOk, bad, Option.orElse]

/-- Express affinity with an explicit conflicting bound is rejected by name. -/
theorem affinity_conflict :
    checkContract { method with affinity := true, connections := true, boundary := .bound 100 } =
      some (.boundaryConflict method.address) := by decide

/-- Invalid expiry codes name their own method scope. -/
theorem status_names_scope :
    checkContract { method with expiry := some 6 } = some (.status method.address) ∧
    checkContract { method with address := ⟨"service",3,1,1,5⟩, expiry := some 6 } =
      some (.status ⟨"service",3,1,1,5⟩) := by decide

/-- An attributed result selects exactly one whole attempt, across all request states. -/
theorem sd_attribute_unique (k : SdKey) (p : SdSelector) (a : SdAttempt) :
    sdAttribute k p = some a ↔ p.attempts.filter (·.key == k) = [a] := by
  unfold sdAttribute
  cases p.attempts.filter (·.key == k) with
  | nil => simp
  | cons x xs => cases xs <;> simp

/-- Example C2. A unique expired attempt and another subscribed user of the complete
target give no stop. The discriminator participates in attribution, not target sharing. -/
theorem sd_late_ack_shared_target_no_stop (k : SdKey) (p : SdSelector) (a : SdAttempt)
    (r : Nat) (unique : p.attempts.filter (·.key == k) = [a]) (late : a.expired = true)
    (other : r ≠ a.requestId) (user : (r,k.target) ∈ p.active) :
    sdLateAckDecision k p = some ⟨a,0⟩ := by
  have shared : p.active.any (fun u => u.1 != a.requestId && u.2 == k.target) = true :=
    List.any_eq_true.mpr ⟨(r,k.target),user,by simp [other]⟩
  simp [sdLateAckDecision, (sd_attribute_unique k p a).mpr unique, late, shared, guard]

/-- Example C1. A unique expired attempt on a target with no other active user emits one stop. -/
theorem sd_late_ack_unshared_target_emits_one_stop (k : SdKey) (p : SdSelector) (a : SdAttempt)
    (unique : p.attempts.filter (·.key == k) = [a]) (late : a.expired = true)
    (unused : ∀ r, (r,k.target) ∈ p.active → r = a.requestId) :
    sdLateAckDecision k p = some ⟨a,1⟩ := by
  have shared : p.active.any (fun u => u.1 != a.requestId && u.2 == k.target) = false := by
    rw [List.any_eq_false]
    rintro ⟨r,t⟩ mem
    by_cases ht : t = k.target
    · subst t; simp [unused r mem]
    · simp [ht]
  simp [sdLateAckDecision, (sd_attribute_unique k p a).mpr unique, late, shared, guard]

/-! ## Correlation and the complete default status table -/

/-- Restart loses the open entries themselves
(`dsn~up-transport-someip-restart-open-entries-lost~3`): this translator declares no retention
of live entries. Private drafts stay private exactly for surviving assignments. -/
theorem restart_loses_open_entries (c : Contract) (s : Cache) (now : Nat) (keep : Bool) :
    live (restart c s now keep).journal = [] ∧
      (restart c s now keep).pending =
        s.pending.filter (restart c s now keep).assignments.contains ∧
      (restart c s now keep).assignments =
        s.assignments.filter (·.contract.reuse != .association) := by
  simp [restart, live]

private theorem lookup_kept (xs : List (Scope × UInt16)) (p : Scope → Bool)
    (sc : Scope) (yes : p sc = true) :
    (xs.filter (fun x => p x.1)).lookup sc = xs.lookup sc := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    by_cases eq : sc = k
    · subst k
      simp [yes]
    · by_cases h : p k = true <;> simp [h, List.lookup_cons, beq_eq_false_iff_ne.mpr eq, ih]

/-- A continuing assignment keeps the strict candidate even when unrelated cursors reset.
Neither the restart contract nor the clock allows a second successful assignment. -/
theorem restart_blocks_unsettled (c via : Contract) (s : Cache) (t : Nat) (keep : Bool)
    (r : Runtime) (m : Message) (client : Client) (ids : Image) (d : Draft)
    (assigned : d ∈ s.assignments) (stored : d.contract.reuse ≠ .association)
    (continuing : c.reuse ≠ .association)
    (key : d.key = .outgoing (scope c r.ctx client.id)
      (candidate s (scope c r.ctx client.id))) :
    (assign c (restart via s t keep) r m client ids).toOption = none := by
  let sc := scope c r.ctx client.id
  have lock : assignedUnsettled s (.outgoing sc (candidate s sc)) = true :=
    List.any_eq_true.mpr ⟨d,assigned,beq_iff_eq.mpr key⟩
  have saved : (restart via s t keep).cursor.lookup sc = s.cursor.lookup sc := by
    refine lookup_kept s.cursor (fun k => k.connection.isNone &&
      (keep || assignedUnsettled s (.outgoing k (candidate s k)))) sc ?_
    have neutral : sc.connection = none := by simp [sc, scope, continuing]
    simp [neutral,lock]
  have same : candidate (restart via s t keep) sc = candidate s sc := by
    simp only [candidate, saved]
  apply blocked_never_assigns
  rw [same, ← key]
  exact assigned_excluded _ _ _ _ (List.mem_filter.mpr ⟨assigned,by simp [stored]⟩)

private theorem unique_tenure (xs : List Draft) (d : Draft)
    (unique : (xs.map Draft.tenure).Nodup) (mem : d ∈ xs) :
    xs.find? (·.tenure == d.tenure) = some d ∧
    (xs.erase d).find? (·.tenure == d.tenure) = none := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    by_cases h : e = d
    · subst e
      simp only [List.find?_cons, beq_self_eq_true, List.erase_cons_head]
      exact ⟨trivial,List.find?_eq_none.mpr fun x hx eq =>
        fresh (List.mem_map.mpr ⟨x,hx,beq_iff_eq.mp eq⟩)⟩
    · have rest := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      have ne : e.tenure ≠ d.tenure := fun eq =>
        fresh (List.mem_map.mpr ⟨d,rest,eq.symm⟩)
      simp [h,ne,ih tail rest]

/-- After activation, loss or early release leaves only the assignment. A consuming outcome
records the session once. Even a duplicate result cannot restore the missing entry. -/
theorem restart_settles_once (c : Contract) (s : Cache) (t now later : Nat) (keep : Bool)
    (d : Draft) (sc : Scope) (x : UInt16) (result repeated : Transfer)
    (unique : (s.assignments.map Draft.tenure).Nodup) (mem : d ∈ s.assignments)
    (cont : d.contract.reuse ≠ .association) (key : d.key = .outgoing sc x)
    (activated : s.pending.find? (·.tenure == d.tenure) = none)
    (consumed : result ≠ .refused) :
    let a := restart c s t keep
    let b := (settle c a d.tenure now result .accepted).2
    candidate b sc = successor x ∧ b.releases = s.releases ∧ b.journal = [] ∧
      (settle c b d.tenure later repeated .accepted).2 = b := by
  intro a
  have nodup : (a.assignments.map Draft.tenure).Nodup :=
    unique.sublist (List.filter_sublist.map Draft.tenure)
  obtain ⟨found,gone⟩ := unique_tenure a.assignments d nodup
    (List.mem_filter.mpr ⟨mem,by simp [cont]⟩)
  have empty : a.pending.find? (·.tenure == d.tenure) = none :=
    List.find?_eq_none.mpr fun e he =>
      List.find?_eq_none.mp activated e (List.mem_filter.mp he).1
  have lost : a.journal = [] := rfl
  simp [settle, activate, dropPrivate, empty, settleCursor, found, gone, key,
    beq_eq_false_iff_ne.mpr consumed, byTenure, lost, live, candidate]
  rfl

/-- For a still-private assignment the original draft survives. A timely consuming settlement
outside any restart quarantine of its scope opens exactly that entry with its original deadline,
even if the sequence was reset (`restart_quarantine_fences_private` covers the fenced case). -/
theorem restart_private_opens (c : Contract) (s : Cache) (t now later : Nat) (keep : Bool)
    (d : Draft) (sc : Scope) (x : UInt16) (result repeated : Transfer)
    (unique : (s.assignments.map Draft.tenure).Nodup) (mem : d ∈ s.assignments)
    (distinct : (s.pending.map Draft.tenure).Nodup) (draft : d ∈ s.pending)
    (cont : d.contract.reuse ≠ .association) (key : d.key = .outgoing sc x)
    (consumed : result ≠ .refused) (timely : now ≤ d.request.id.unix + d.request.ttl.getD 0)
    (unfenced : quarantined (restart c s t keep) d.key now = false) :
    let a := restart c s t keep
    let b := (settle c a d.tenure now result .accepted).2
    candidate b sc = successor x ∧ b.releases = s.releases ∧
      byTenure b d.tenure = some ⟨d,d.request.id.unix + d.request.ttl.getD 0,.openCall⟩ ∧
      (settle c b d.tenure later repeated .accepted).2 = b := by
  intro a
  have saved : d ∈ a.assignments := List.mem_filter.mpr ⟨mem,by simp [cont]⟩
  have retained : d ∈ a.pending :=
    List.mem_filter.mpr ⟨draft,List.contains_iff_mem.mpr saved⟩
  obtain ⟨found,gone⟩ := unique_tenure a.assignments d
    (unique.sublist (List.filter_sublist.map Draft.tenure)) saved
  obtain ⟨prepared,removed⟩ := unique_tenure a.pending d
    (distinct.sublist (List.filter_sublist.map Draft.tenure)) retained
  have lost : a.journal = [] := rfl
  have fence : quarantined a (.outgoing sc x) now = false := key ▸ unfenced
  simp [settle, activate, dropPrivate, prepared, removed, settleCursor, found, gone, key,
    beq_eq_false_iff_ne.mpr consumed, byTenure, lost, live, candidate, store, expire, timely,
    fence]
  rfl

/-- Without live entries a restart starts no exclusion, regardless of private reservations. -/
theorem restart_private_no_exclusion (c : Contract) (s : Cache) (now : Nat) (keep : Bool)
    (empty : live s.journal = []) :
    (restart c s now keep).quarantine = s.quarantine ∧
      (restart c s now keep).releases = s.releases := by
  simp [restart, lostBounds, empty]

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
  have act : (dropPrivate s n).releases = s.releases := by
    unfold dropPrivate
    split
    · rfl
    · split <;> rfl
  have cur : (settleCursor (dropPrivate s n) n .refused).releases = s.releases := by
    unfold settleCursor; split
    · exact act
    · rename_i d _
      cases d.key <;> simp [act]
  simp only [settle]
  split
  · exact cur
  · simp only [beq_self_eq_true, ite_true]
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

/-! ## Status encoding and transport checks -/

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

/-- The first overflowing reassembly and every larger one fail before conversion. -/
theorem reassembly_overflow (w : Wire) (body : Bytes) (overflow : 2^32 ≤ 8 + body.length) :
    finishReassembly w body = .reassemblyFailed := by
  simp [finishReassembly, Nat.not_lt.mpr overflow]

/-- Every dispatched reassembly has the exact positive mathematical length. -/
theorem reassembly_exact_length (w x : Wire) (body : Bytes)
    (sent : finishReassembly w body = .dispatch x) :
    x.length.toNat = 8 + body.length ∧ 0 < x.length.toNat := by
  unfold finishReassembly at sent
  split at sent
  · rename_i fits
    dsimp only at sent
    split at sent
    · contradiction
    · cases sent
      have exactLen : (UInt32.ofNat (8 + body.length)).toNat = 8 + body.length :=
        Nat.mod_eq_of_lt fits
      exact ⟨exactLen, by dsimp only; rw [exactLen]; omega⟩
  · contradiction

/-- A well-framed segmented request at the first wrapping length is refused by IN4.
The symbolic body avoids constructing a four-gigabyte fixture. -/
theorem inbound_wrapping_length_regression (body : Bytes) (size : body.length = 2^32 - 8) :
    inbound { method with segment := true } (runtime 1000).ctx
      ((answerBytes 1).set 14 32) false (.assembled body) = .reassemblyFailed := by
  exact reassembly_overflow
    { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 32 }
    body (by omega)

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
    (hTrace : c.lossDeclared = true ∨ m.trace = none)
    (hWire : reverseWire c e.draft.wire m = some w) (hFresh : m.fresh r.now = true)
    (hUnreach : rk.remote ∈ unreachable) :
    reverseClaim c s r m unreachable = (.error .unavailable, count s .responseRefused) := by
  have hAbsent : reverseClientAbsent s r e unreachable = true := by
    simp [reverseClientAbsent, Entry.remoteEndpoint, hKey, hConn, hUnreach]
  have hKindBne : (m.kind != .response) = false := by rw [hKind]; rfl
  have hTraceOk : (!c.lossDeclared && m.trace.isSome) = false := by
    rcases hTrace with hLoss | hNoTrace
    · simp [hLoss]
    · simp [hNoTrace]
  have hPre : reversePreflight c s r m unreachable = .error .unavailable := by
    unfold reversePreflight
    simp [hValid, hKindBne, hPerm, hSel, hSrc, hSnk, hOrig, hAddr, hSrv, hTraceOk, hWire, hFresh,
      hAbsent, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  simp [reverseClaim, hPre]

section ReverseRow7AndRow4Guards
private def udpStock : Wire :=
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0 }
private def udpActive : Cache :=
  activate (reserve method {} (runtime 1000) udpStock .accepted) 0
#guard let c := { method with boundary := Boundary.bound 100 }
       let opened := activate (reserve c {} (runtime 1000) udpStock .accepted) 0
       let done := release opened 0 1001
       let delayed := reserve method done (runtime 1101) udpStock .accepted
       let later := reserve method delayed (runtime 1102) udpStock .accepted
       delayed.pending.isEmpty && delayed.counts.head? == some .repeated &&
         later.pending.length == 1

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

/-- Delivery only updates Classic state, leaving the correlation journal untouched. -/
theorem deliverChecked_cache (s : Service) (m : Message) (now : Nat) :
    (deliverChecked s m now).2.cache = s.cache := by
  simp only [deliverChecked]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl
    · split <;> rfl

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
    have hDelCache := deliverChecked_cache s ans t
    rw [hDelCache]
    simp only [endOffer, hTen, hPhase, hPast, ↓reduceIte]
    cases (deliverChecked s ans t).1 with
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

/-- Every timestamp logged by `runOfferSchedule` is one of the supplied `times`. -/
theorem run_offer_schedule_log_mem (c : Contract) (s : Service) (n : Nat) (times : List Nat)
    (env : Nat → Service → Service) (t : Nat)
    (mem : t ∈ (runOfferSchedule c s n times env).2) : t ∈ times := by
  let stepFn : Service × List Nat → Nat → Service × List Nat := fun acc u =>
    match byTenure acc.1.cache n with
    | some e0 => match e0.phase with
      | .forwardOffer _ => (offer c (env u acc.1) n u, acc.2 ++ [u])
      | _ => acc
    | none => acc
  have step : ∀ (ts : List Nat) (acc : Service × List Nat),
      t ∈ (ts.foldl stepFn acc).2 → t ∈ acc.2 ∨ t ∈ ts := by
    intro ts
    induction ts with
    | nil => intro acc h; exact Or.inl h
    | cons u rest ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih (stepFn acc u) h with inLog | inRest
      · have sub : t ∈ acc.2 ∨ t = u := by
          dsimp only [stepFn] at inLog
          split at inLog
          · split at inLog
            · simpa using inLog
            · exact Or.inl inLog
          · exact Or.inl inLog
        rcases sub with old | new
        · exact Or.inl old
        · exact Or.inr (by simp [new])
      · exact Or.inr (List.mem_cons_of_mem u inRest)
  have start : t ∈ (times.foldl stepFn (s, [])).2 := mem
  simpa using step times (s, []) start

/-- Membership in `scheduledTimes`: the FW10 stop at `deadline + 1`, or a whole number of
normalized intervals after `firstAt` that is still within the deadline. -/
theorem scheduled_times_mem (sched : OfferSchedule) (firstAt deadline t : Nat)
    (mem : t ∈ scheduledTimes sched firstAt deadline) :
    t = deadline + 1 ∨
      ∃ i, t = firstAt + (i + 1) * max 1 sched.interval ∧ t ≤ deadline := by
  unfold scheduledTimes at mem
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at mem
  rcases mem with ⟨i, small, eq⟩ | last
  · refine Or.inr ⟨i, eq.symm, ?_⟩
    have pos : 0 < max 1 sched.interval := by omega
    split at small
    · rename_i before
      have fit : (i + 1) * max 1 sched.interval ≤ deadline - firstAt :=
        (Nat.le_div_iff_mul_le pos).mp (by omega)
      omega
    · omega
  · exact Or.inl last

/-- Under `dsn~up-transport-someip-fw8-reoffer-until-terminal~1`,
`driveForwardAnswer` offers a claimed answer at the claim time, after a whole number of
service intervals (`s.offerSchedule`) within the original deadline, or at the
FW10 stop at `deadline + 1`. No caller-supplied schedule can move a replay off that grid. -/
theorem drive_forward_answer_times_scheduled (c : Contract) (s : Service) (r : Runtime)
    (w : Wire) (env : Nat → Service → Service) (e : Entry)
    (claimed : claimedByForward c s.cache r w = some e) (t : Nat)
    (mem : t ∈ (driveForwardAnswer c s r w env).2) :
    t = r.now ∨ t = e.deadline + 1 ∨
      ∃ i, t = r.now + (i + 1) * max 1 s.offerSchedule.interval ∧ t ≤ e.deadline := by
  simp only [driveForwardAnswer, claimed, List.mem_cons] at mem
  rcases mem with first | later
  · exact Or.inl first
  · exact Or.inr (scheduled_times_mem s.offerSchedule r.now e.deadline t
      (run_offer_schedule_log_mem c _ _ _ env t later))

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
-- The driver takes its re-offer times from the service's documented schedule. The four
-- timelines below leave `offerSchedule` unset, so they run on the documented 10 ms default.
#guard (rpc 0 openFwd).service.offerSchedule.interval == 10
-- FW5 first offer with free pull capacity delivers and releases immediately at [1050].
private def drvImmediate := driveForwardAnswer method (rpc 1 openFwd).service
  (runtime 1050) ansWire
#guard drvImmediate.2 == [1050]
#guard drvImmediate.1.classic.fifo.length == 1
#guard byTenure drvImmediate.1.cache 0 == none
#guard drvImmediate.1.cache.counts == []
-- FW8 re-offer recovers when pull frees at 1490 (retries 1470, 1480, 1490; stops before 1500).
private def drvRecover := driveForwardAnswer method (rpc 0 openFwd).service
  (runtime 1470) ansWire (fun t sv => if t == 1490 then { sv with bound := 1 } else sv)
#guard drvRecover.2 == [1470, 1480, 1490]
#guard drvRecover.1.classic.fifo.length == 1
#guard byTenure drvRecover.1.cache 0 == none
#guard drvRecover.1.cache.counts == []
-- FW8 retries through deadline 1500 with zero FW8 counts, then FW10 expires once at 1501.
private def drvExpire := driveForwardAnswer method (rpc 0 openFwd).service
  (runtime 1470) ansWire
#guard drvExpire.2 == [1470, 1480, 1490, 1500, 1501]
#guard byTenure drvExpire.1.cache 0 == none
#guard drvExpire.1.cache.counts == [.answerNotDelivered]
-- FW9 indeterminate leg terminates on first offer with [.uncertain] and zero retries.
private def drvIndet := driveForwardAnswer method
  { (rpc 1 openFwd).service with mechanism := .leg .indeterminate } (runtime 1050) ansWire
#guard drvIndet.2 == [1050]
#guard byTenure drvIndet.1.cache 0 == none
#guard drvIndet.1.cache.counts == [.uncertain]
-- A replay follows the service's own documented schedule. The answer is
-- refused at 1470 (deadline 1500). `freeAt` frees pull capacity for one attempt only and
-- `freeFrom` keeps it free from a given time on.
private def svcEvery (ms : Nat) : Service :=
  { (rpc 0 openFwd).service with offerSchedule := { interval := ms } }
private def freeAt (open_ : Nat) : Nat → Service → Service :=
  fun t sv => if t = open_ then { sv with bound := 1 } else sv
private def freeFrom (open_ : Nat) : Nat → Service → Service :=
  fun t sv => if open_ ≤ t then { sv with bound := 1 } else sv
-- Documented 10 ms default: next due at 1480, so 1475 is never attempted and FW10 expires the
-- claim once at 1501.
private def drvDefaultMiss := driveForwardAnswer method (rpc 0 openFwd).service
  (runtime 1470) ansWire (freeAt 1475)
#guard drvDefaultMiss.2 == [1470, 1480, 1490, 1500, 1501]
#guard drvDefaultMiss.1.classic.fifo.length == 0
#guard byTenure drvDefaultMiss.1.cache 0 == none
#guard drvDefaultMiss.1.cache.counts == [.answerNotDelivered]
-- Capacity that stays free from 1475 is used at the first documented due time, 1480.
private def drvDefaultWait := driveForwardAnswer method (rpc 0 openFwd).service
  (runtime 1470) ansWire (freeFrom 1475)
#guard drvDefaultWait.2 == [1470, 1480]
#guard drvDefaultWait.1.classic.fifo.length == 1
#guard drvDefaultWait.1.cache.counts == []
-- A service that documents 5 ms is due at 1475 and delivers there.
private def drvFive := driveForwardAnswer method (svcEvery 5) (runtime 1470) ansWire (freeAt 1475)
#guard drvFive.2 == [1470, 1475]
#guard drvFive.1.classic.fifo.length == 1
#guard byTenure drvFive.1.cache 0 == none
#guard drvFive.1.cache.counts == []
-- Other documented intervals: 5 ms and 7 ms run to FW10 on their own due times, an interval of
-- zero is normalized to 1 ms, and an explicit 10 ms equals the default.
#guard (driveForwardAnswer method (svcEvery 5) (runtime 1470) ansWire).2 ==
  [1470, 1475, 1480, 1485, 1490, 1495, 1500, 1501]
#guard (driveForwardAnswer method (svcEvery 7) (runtime 1470) ansWire).2 ==
  [1470, 1477, 1484, 1491, 1498, 1501]
#guard (driveForwardAnswer method (svcEvery 0) (runtime 1497) ansWire).2 ==
  [1497, 1498, 1499, 1500, 1501]
#guard driveForwardAnswer method (svcEvery 10) (runtime 1470) ansWire == drvExpire

/-- (`dsn~up-transport-someip-fw8-reoffer-until-terminal~1`,
`dsn~up-transport-someip-fw8-answer-retained~1`): `driveForwardAnswer` replays a retained answer on
the service's own documented schedule, in step with the due time that `tick` stores. The answer
is refused at 1470 with deadline 1500 and pull capacity is free for the 1475 attempt only. The
documented 10 ms default is next due at 1480, never attempts 1475 and counts one loss at 1501. A
service that documents 5 ms is due at 1475 and delivers the retained answer there. A refused
re-offer changes neither the retained answer nor the original deadline. -/
theorem drive_forward_answer_service_schedule :
    let s10 := (rpc 0 openFwd).service
    let s5 : Service := { s10 with offerSchedule := { interval := 5 } }
    let free : Nat → Service → Service :=
      fun t sv => if t = 1475 then { sv with bound := 1 } else sv
    let held10 := receiveAnswer method s10 (runtime 1470) ansWire
    let held5 := receiveAnswer method s5 (runtime 1470) ansWire
    let d10 := driveForwardAnswer method s10 (runtime 1470) ansWire free
    let d5 := driveForwardAnswer method s5 (runtime 1470) ansWire free
    -- Default 10 ms: the stored due time is 1480 and `tick` makes no offer at 1475.
    s10.offerSchedule.interval = 10 ∧ held10.cache.reoffers.lookup 0 = some 1480 ∧
      (tick method { held10 with bound := 1 } 0 1475).classic.fifo.length = 0 ∧
    -- The replay agrees: 1475 is skipped, FW8 retries run to 1500 and FW10 counts once at 1501.
    d10.2 = [1470, 1480, 1490, 1500, 1501] ∧ d10.1.classic.fifo.length = 0 ∧
      byTenure d10.1.cache 0 = none ∧ d10.1.cache.counts = [.answerNotDelivered] ∧
    -- Documented 5 ms: the stored due time is 1475 and `tick` delivers there.
    held5.cache.reoffers.lookup 0 = some 1475 ∧
      (tick method { held5 with bound := 1 } 0 1475).classic.fifo.length = 1 ∧
    -- The replay agrees and delivers exactly the retained answer at 1475 without a count.
    d5.2 = [1470, 1475] ∧ byTenure d5.1.cache 0 = none ∧ d5.1.cache.counts = [] ∧
      correlation held5.cache 0 = some request.id ∧
      d5.1.classic.fifo.map (·.map Phase.forwardOffer) =
        [(byTenure held5.cache 0).map (·.phase)] ∧
    -- A refused re-offer keeps the whole entry: same answer, same original deadline.
    byTenure (offer method held10 0 1480).cache 0 = byTenure held10.cache 0 ∧
      (byTenure held10.cache 0).map (·.deadline) = some 1500 := by
  decide +kernel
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

private def twoRun : Service := returnedPush multiRunning 2

/-- First history. Caller 0 waits, caller 1 removes the registration, then returns.
A new outside call sees no registration, even though caller 0 is still running. -/
theorem sequential_unregister_push :
    let u0 := unregisterPush twoRun pushReg (some 0)
    let u1 := unregisterPush u0.2 pushReg (some 1)
    let after1 := returnedPush u1.2 1
    u0.1 = none ∧ 0 ∈ u0.2.classic.unregistering ∧
      u1.1 = some .ok ∧ pushReg ∉ u1.2.classic.listeners ∧
      (unregisterPush u1.2 pushReg (some 0)).1 = some .notFound ∧
      1 ∉ after1.classic.unregistering ∧ 0 ∈ after1.classic.unregistering ∧
      unregisterPush after1 pushReg none = (some .notFound,after1) := by decide +kernel

/-- Second history. Caller 1 returns without requesting removal. The outside caller
starts while marked caller 0 is running, then resumes its original token after 0 returns. -/
theorem outside_unregister_push :
    let u0 := unregisterPush twoRun pushReg (some 0)
    let after1 := returnedPush u0.2 1
    let out := startUnregisterPush after1 pushReg none
    let after0 := returnedPush out.2 0
    u0.1 = none ∧ 0 ∈ after1.classic.unregistering ∧
      (unregisterPush after1 pushReg none).1 = none ∧
      0 ∉ after0.classic.unregistering ∧
      let p : Classic.PendingUnregister := ⟨pushReg,0,none⟩
      out.1 = .waiting p ∧ (resumeUnregisterPush after0 p).1 = .done .ok := by decide +kernel

/-- Third history. Both inside callers wait with their marks and the same push obligation.
It runs at equality and blocks completion until return, or is discharged after expiry. -/
theorem owed_unregister_push :
    let queued := (deliver twoRun (invMsg (some 100) 0x8000000000000013) 1000).2
    let ow0 := startUnregisterPush queued pushReg (some 0)
    let ow1 := startUnregisterPush ow0.2 pushReg (some 1)
    let started := dispatchPush ow1.2 1100
    let expired := dispatchPush ow1.2 1101
    ow0.2.classic.owed.length = 1 ∧ ow1.2.classic.owed = ow0.2.classic.owed ∧
      0 ∈ ow1.2.classic.unregistering ∧ 1 ∈ ow1.2.classic.unregistering ∧
      let p : Classic.PendingUnregister := ⟨pushReg,0,some 0⟩
      let q : Classic.PendingUnregister := ⟨pushReg,0,some 1⟩
      ow0.1 = .waiting p ∧ ow1.1 = .waiting q ∧
      resumeUnregisterPush ow1.2 p = (.waiting p,ow1.2) ∧
      (started.1.map (·.number)) = some 3 ∧
      (resumeUnregisterPush started.2 p).1 = .waiting p ∧
      (resumeUnregisterPush (returnedPush started.2 3) p).1 = .done .ok ∧
      expired.1 = none ∧ (resumeUnregisterPush expired.2 q).1 = .done .ok := by decide +kernel

/-- A stale token never removes a replacement or touches any newly owed work. -/
theorem push_stale_generation (s : Service) (p : Classic.PendingUnregister)
    (changed : Classic.generation s.classic p.key ≠ some p.generation) :
    resumeUnregisterPush s p =
      (if s.classic.owed.any (fun i => i.key == p.key && i.generation == p.generation) ||
          p.blocked s.classic then (.waiting p,s) else (.done .notFound,s)) := by
  simp [resumeUnregisterPush, changed]

private def resumeAfterRemoval (origin : Option Nat) (replaceListener : Bool) : Bool := Id.run do
  let (.waiting p,a) := startUnregisterPush twoRun pushReg origin | return false
  let (.waiting _,b) := startUnregisterPush a pushReg (some 0) | return false
  let (.done .ok,c) := startUnregisterPush b pushReg (some 1) | return false
  let d := if replaceListener then
      let reg := (Classic.register c.classic pushReg).2
      (deliver { c with classic := reg } (invMsg (some 100) 0x8000000000000023) 1000).2
    else c
  let drained := returnedPush (returnedPush d 1) 0
  let expected := if origin.isNone then Classic.UnregisterResult.waiting p else .done .notFound
  return p.caller == origin && resumeUnregisterPush d p == (expected,d) &&
    resumeUnregisterPush drained p == (.done .notFound,drained) &&
    (drained.classic.listeners.contains pushReg == replaceListener) &&
    (dispatchPush drained 1000).1.isSome == replaceListener

#guard [none,some 0].all fun caller => [false,true].all (resumeAfterRemoval caller)
#guard (startUnregisterPushMany multiRunning pushReg [0,1,1,77]).2.classic.unregistering.length == 2
#guard Id.run do
  let (.waiting p,s) := startUnregisterPush owedTtl0 pushReg (some 0) | return false
  let (_,t) := dispatchPush s 999999
  return p.caller.isNone && resumeUnregisterPush t p == (.waiting p,t) &&
    (resumeUnregisterPush (returnedPush t 0) p).1 == .done .ok

/-- Both inside and outside continuations survive removal with or without a replacement. -/
theorem push_replacement_survives :
    resumeAfterRemoval (some 0) true = true ∧ resumeAfterRemoval none true = true ∧
    resumeAfterRemoval (some 0) false = true ∧ resumeAfterRemoval none false = true := by
  decide +kernel
end DeliveryAcceptanceStage5Guards

/-- An ended association vetoes every claim before any identity or slot check. -/
theorem ended_association_unmatched (c : Contract) (s : Cache) (r : Runtime) (w : Wire)
    (e : Entry) (found : find s (.outgoing (scope c r.ctx w.client) w.session) = some e)
    (assoc : e.draft.contract.reuse = .association)
    (ended : e.draft.connection.any s.lost.contains = true) :
    forward c s r w = count s .unmatched := by
  simp [forward, found, assoc, ended]

/-- Loss history is irrelevant to the forward transition of a continuing scope, including
the incoming connection. All other checks, counters and journal changes remain in effect. -/
theorem continuing_forward (c : Contract) (s : Cache) (r : Runtime) (w : Wire) (e : Entry)
    (found : find s (.outgoing (scope c r.ctx w.client) w.session) = some e)
    (cont : e.draft.contract.reuse ≠ .association) :
    forward c s r w = { forward c { s with lost := [] } r w with lost := s.lost } := by
  have h : find { s with lost := [] } (.outgoing (scope c r.ctx w.client) w.session) =
      some e := found
  have fresh : freshId { s with lost := [] } r.now e.draft.request.id =
      freshId s r.now e.draft.request.id := rfl
  simp only [forward, found, h, fresh, beq_eq_false_iff_ne.mpr cont, Bool.false_and,
    Bool.or_false]
  repeat' first | rfl | split

/-- A lost live bound-D entry quarantines the whole scope, including a saved candidate. -/
theorem restart_protects_scope (s : Cache) (c other : Contract) (sc : Scope) (d : Draft)
    (x y : UInt16) (t delay now : Nat) (keep : Bool)
    (held : d ∈ (live s.journal).map (·.2.draft))
    (key : d.key = .outgoing sc x) (policy : d.contract.reuse = .bound delay)
    (inclusive : now ≤ t + delay) :
    row6Blocked other (restart c s t keep) (.outgoing sc y) now = true := by
  have mem : (sc,t + delay) ∈ lostBounds s t :=
    List.mem_filterMap.mpr ⟨d,held,by simp [key, policy]⟩
  have blocked : quarantined (restart c s t keep) (.outgoing sc y) now = true :=
    List.any_eq_true.mpr ⟨(sc,t + delay),by simp [restart, mem],by simp [inclusive]⟩
  simp [row6Blocked, blocked]

/-- Repeated restarts cannot shorten earlier quarantine or change known releases and holds. -/
theorem restart_preserves_holds (s : Cache) (c : Contract) (k : Key) (t now : Nat)
    (keep : Bool) :
    (restart c s t keep).releases = s.releases ∧ (restart c s t keep).wider = s.wider ∧
    (quarantined s k now = true → row6Blocked c (restart c s t keep) k now = true) := by
  refine ⟨rfl,rfl,?_⟩
  cases k with
  | incoming _ => simp [quarantined]
  | outgoing sc x =>
    intro h
    have still : quarantined (restart c s t keep) (.outgoing sc x) now = true := by
      unfold quarantined at h ⊢
      obtain ⟨q,mem,ok⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨q,List.mem_append_right _ mem,ok⟩
    simp [row6Blocked, still]

/-- No caller-selected contract can shorten a previously released bound key's exclusion. -/
theorem release_survives_restart (s : Cache) (c : Contract) (k : Key) (t u delay now : Nat)
    (keep : Bool) (mem : (k,u,Boundary.bound delay) ∈ s.releases) (time : now ≤ u + delay) :
    row6Blocked c (restart c s t keep) k now = true := by
  unfold row6Blocked
  apply (Bool.or_eq_true _ _).mpr
  exact Or.inr (List.any_eq_true.mpr ⟨(k,u,.bound delay),mem,by simp [excluded,time]⟩)

section ScopeTraces
private def connected (c : Contract) (n t : Nat) : Runtime :=
  { runtime t with ctx := { (runtime t).ctx with server := c.server, association := some n } }
private def tcp : Contract := { method with connections := true }
private def timed : Contract := { tcp with boundary := .bound 100 }
private def boundPeer : Contract :=
  { timed with server := ⟨"peer",30500⟩, boundary := .bound 40 }
private def cyclePeer : Contract := { tcp with server := ⟨"other",30500⟩ }
private def aff : Contract := { tcp with affinity := true, boundary := .association }

private def sendOn (c : Contract) (s : Cache) (n t : Nat) : Option (UCode × Service) := do
  let d ← (deploy c (rpc 4 s).service (declaredFor c)).toOption
  return sendRequest d (connected c n t) request .accepted t

private def sent (c : Contract) (s : Cache) (n t : Nat) : Option Cache := do
  let (.ok,a) ← sendOn c s n t | none
  return a.cache

private def afterLoss (c : Contract) (n t : Nat) : Option Service := do
  let cache ← sent c {} 5 1000
  return ingest c (rpc 1 (lose cache 5)).service (connected c n t) (answerBytes 1)

private def deliveredOnce (c : Contract) (n : Nat) : Bool :=
  (afterLoss c n 1500).any fun s =>
    s.classic.fifo.length == 1 && s.cache.counts.isEmpty && (byTenure s.cache 0).isNone &&
    (ingest c s (connected c n 1500) (answerBytes 1)).cache.counts == [.unmatched]

private def noClaim (c : Contract) (n t : Nat) : Bool :=
  (afterLoss c n t).any fun s => s.cache.counts == [.unmatched] && s.classic.fifo.isEmpty &&
    (byTenure s.cache 0).any (·.phase == .openCall)

#guard [tcp,timed].all fun c => [5,6].all fun n => deliveredOnce c n && noClaim c n 1501
#guard [5,6].all fun n => noClaim aff n 1500 && noClaim aff n 1501
#guard (sent timed {} 5 1000).any fun s =>
  let lost := lose s 5
  let bad := (answerBytes 1).set 3 8
  let out := ingest timed (rpc 1 lost).service (connected timed 5 1500) bad
  out.cache.counts == [.mismatched] && out.cache.journal == lost.journal

/-- A queued answer on the lost connection reaches FW7 at equality under both continuing
policies. Even a new connection cannot recover an ended affinity association. -/
theorem loss_deadline_paths :
    deliveredOnce tcp 5 = true ∧ deliveredOnce timed 5 = true ∧
    noClaim aff 5 1500 = true ∧ noClaim aff 6 1500 = true := by decide +kernel

private def restartTrace (first second via : Contract) (keep : Bool) : Bool :=
  ((sent first {} 5 1000).bind (sent second · 6 1000)).any fun s =>
    let a := restart via s 1010 keep
    let b := restart method a 1020 keep
    let result := fun cache t => (sendOn timed cache 7 t).map Prod.fst
    (live s.journal).length == 2 && (live a.journal).isEmpty &&
      result a 1011 == some .resourceExhausted && result a 1110 == some .resourceExhausted &&
      result b 1110 == some .resourceExhausted && result b 1111 == some .ok &&
      (sent cyclePeer a 8 1011).isSome

#guard [true,false].all fun keep => [timed,cyclePeer].all fun via =>
  restartTrace timed cyclePeer via keep && restartTrace cyclePeer timed via keep
#guard ((sent timed {} 5 1000).bind (sent boundPeer · 6 1000)).any fun s =>
  let a := restart method s 1010 false
  (sendOn boundPeer a 8 1050).map Prod.fst == some .resourceExhausted &&
    (sent boundPeer a 8 1051).isSome &&
    (sendOn timed a 7 1110).map Prod.fst == some .resourceExhausted &&
    (sent timed a 7 1111).isSome
#guard (sent timed {} 5 1000).any fun s =>
  let a := restart method (release s 0 1005) 1010 false
  let k := Key.outgoing (scope timed (runtime 1000).ctx 17) 1
  a.releases == [(k,1005,.bound 100)] &&
    (sendOn tcp a 7 1105).map Prod.fst == some .resourceExhausted &&
    (sent timed a 7 1106).isSome

/-- Exercise actual deployments in both orders and restart through the other contract. -/
theorem mixed_restart :
    restartTrace timed cyclePeer cyclePeer false = true ∧
    restartTrace cyclePeer timed timed true = true := by decide +kernel

private def bounded : Contract := { method with boundary := .bound 100 }

private def lateTrace (c : Contract) (keep : Bool) (result : Transfer) : Bool := Id.run do
  let .ok d := deploy c (rpc 4).service (declaredFor c) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let reply := ingest c { d.service with cache := activate p q.tenure true }
    (runtime 1003) (answerBytes 1)
  let s := reply.cache
  let a := restart c s 1010 keep
  let .ok retry := deploy c (rpc 4 a).service (declaredFor c) | return false
  let .error .resourceExhausted := prepare retry (runtime 1104) renewed | return false
  let .error .unavailable := prepare retry { runtime 1104 with offered := false } renewed
    | return false
  let (code,b) := settle c a q.tenure 1105 result .accepted
  let .ok after := deploy c (rpc 4 b).service (declaredFor c) | return false
  let .ok (next,u) := prepare after (runtime 1106) renewed | return false
  let sc := scope c (runtime 1000).ctx 17
  return q.key == .outgoing sc 1 && reply.classic.fifo.length == 1 &&
    (byTenure s q.tenure).isNone && s.releases == [(q.key,1003,c.reuse)] &&
    a.releases == s.releases && a.quarantine.isEmpty && assignedUnsettled a q.key &&
    row6Blocked c a q.key 1103 == (c.reuse == .bound 100) && !row6Blocked c a q.key 1104 &&
    code == result.code && b.assignments.isEmpty && b.cursor == [(sc,1)] &&
    b.releases == s.releases && b.journal.isEmpty && b.due.isEmpty &&
    next.key == .outgoing sc 2 && next.tenure != q.tenure &&
    (settle c u q.tenure 1107 .accepted .accepted).2 == u

/-- FW7 release before settlement survives both sequence choices. After the actual release
window passes, assignment alone bars reuse. Each consuming result advances exactly once. -/
theorem restart_after_early_release :
    ([method,bounded].all fun c => [true,false].all fun keep =>
      lateTrace c keep .accepted && lateTrace c keep .indeterminate) = true := by
  decide +kernel

#guard [method,bounded].all fun c => [true,false].all fun keep =>
  lateTrace c keep .accepted && lateTrace c keep .indeterminate

private def privateTrace (keep : Bool) : Bool := Id.run do
  let .ok d := deploy bounded (rpc 4).service (declaredFor bounded) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let a := restart bounded p 1010 keep
  let .ok retry := deploy bounded (rpc 4 a).service (declaredFor bounded) | return false
  let .error .resourceExhausted := prepare retry (runtime 1011) request | return false
  let (_,b) := settle bounded a q.tenure 1011 .refused .accepted
  let .ok after := deploy bounded (rpc 4 b).service (declaredFor bounded) | return false
  let .ok (x,_) := prepare after (runtime 1011) request | return false
  let .ok (y,_) := prepare after (runtime 1110) renewed | return false
  return a.assignments == [q] && a.pending == [q] && !row6Blocked bounded a q.key 1011 &&
    a.quarantine.isEmpty && b.quarantine.isEmpty && b.releases.isEmpty &&
    b.assignments.isEmpty && b.pending.isEmpty && b.cursor.isEmpty && b.journal.isEmpty &&
    b.due.isEmpty && (settle bounded b q.tenure 1501 .accepted .accepted).2 == b &&
    x.key == q.key && x.tenure != q.tenure && y.key == q.key && y.tenure != q.tenure

/-- A private preparation serializes assignment until refusal without starting any timer. -/
theorem restart_private_refusal : privateTrace true = true ∧ privateTrace false = true := by
  decide +kernel

#guard privateTrace true && privateTrace false

private def privateCompletion (keep : Bool) (result : Transfer) : Bool := Id.run do
  let .ok d := deploy bounded (rpc 4).service (declaredFor bounded) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let sc := scope bounded (runtime 1000).ctx 17
  let a := restart bounded p 1010 keep
  let service := { d.service with cache := a }
  let (code,b) := settleRequest bounded service q.tenure 1011 result .accepted
  let delivered := ingest bounded b (runtime 1012) (answerBytes 1)
  -- Independent branch from the same settlement, with no reply until after state loss.
  let c := restart bounded b.cache 1099 false
  let .ok retry := deploy bounded { b with cache := c } (declaredFor bounded) | return false
  let .error .resourceExhausted := prepare retry (runtime 1100) renewed | return false
  let (.resourceExhausted,refused) := sendRequest retry (runtime 1100) renewed .accepted 1100
    | return false
  let stale := ingest bounded refused (runtime 1101) (answerBytes 1)
  let .ok after := deploy bounded stale (declaredFor bounded) | return false
  let .error .resourceExhausted := prepare after (runtime 1199) renewed | return false
  let .ok (z,_) := prepare after (runtime 1200) renewed | return false
  return q.key == .outgoing sc 1 && q.wire.client == 17 && q.wire.session == 1 &&
    a.pending == [q] && a.assignments == [q] && a.journal.isEmpty && a.quarantine.isEmpty &&
    (ingest bounded service (runtime 1010) (answerBytes 1)).cache.counts == [.unmatched] &&
    code == result.code && b.cache.assignments.isEmpty && b.cache.pending.isEmpty &&
    b.cache.cursor == [(sc,1)] && b.cache.releases.isEmpty && b.cache.quarantine.isEmpty &&
    byTenure b.cache q.tenure == some ⟨q,1500,.openCall⟩ &&
    (settleRequest bounded b q.tenure 1012 .indeterminate .accepted).2 == b &&
    delivered.classic.fifo.map (fun i => i.bind Message.requestId) == [some request.id] &&
    delivered.cache.releases == [(q.key,1012,.bound 100)] && delivered.cache.counts.isEmpty &&
    (settleRequest bounded delivered q.tenure 1013 .accepted .accepted).2 == delivered &&
    candidate c sc == 1 && c.quarantine == [(sc,1199)] && refused.cache == c &&
    stale.classic.fifo.isEmpty && stale.cache.counts == [.unmatched] &&
    request.id != renewed.id && z.key == q.key && z.wire == q.wire && z.tenure != q.tenure

/-- A private handover can still succeed after restart. Its answer either reaches the original
UUID or, after another restart, is unmatched. Reuse is refused through 1199 and works at 1200. -/
theorem restart_private_no_alias :
    ([true,false].all fun keep =>
      privateCompletion keep .accepted && privateCompletion keep .indeterminate) = true := by
  decide +kernel

private def overduePrivate (keep : Bool) (result : Transfer) : Bool := Id.run do
  let .ok d := deploy bounded (rpc 4).service (declaredFor bounded) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let a := restart bounded p 1010 keep
  let active := activate a q.tenure true
  let finish := fun s => settleRequest bounded { d.service with cache := s }
    q.tenure 1501 result .accepted
  let expiresOnce := fun start =>
    let (code,b) := finish start
    code == result.code && b.cache.releases == [(q.key,1501,.bound 100)] &&
    (byTenure b.cache q.tenure).isNone && b.cache.pending.isEmpty &&
    b.cache.assignments.isEmpty && b.cache.due.isEmpty &&
    b.cache.timeouts.map (·.requestId) == [some request.id] &&
    b.cache.outcomes == [(q.tenure,.accepted)] && b.classic.fifo == b.cache.timeouts.map some &&
    (settleRequest bounded b q.tenure 1502 .accepted .accepted).2 == b &&
    tick bounded b q.tenure 1503 == b
  return byTenure active q.tenure == some ⟨q,1500,.transferring true⟩ &&
    tick bounded { d.service with cache := a } q.tenure 1501 == { d.service with cache := a } &&
    finish a == finish p && expiresOnce a && expiresOnce active

/-- With explicit or automatic activation after restart, a late consuming outcome immediately
expires the original entry. FW11 offers its timeout just once. -/
theorem restart_private_overdue :
    ([true,false].all fun keep =>
      overduePrivate keep .accepted && overduePrivate keep .indeterminate) = true := by
  decide +kernel

private def privatePeer (c : Contract) : Bool := Id.run do
  let .ok d := deploy c (rpc 4).service (declaredFor c) | return false
  let .ok (q,p) := prepare d (runtime 1000) request | return false
  let a := restart c p 1099 false
  let absent := { runtime 1100 with offered := false }
  let refuses := fun s r expected => Id.run do
    let .ok target := deploy c (rpc 4 s).service (declaredFor c) | return false
    let .error code := prepare target r renewed | return false
    return code == expected
  return p.capacity == 4 && p.pending == [q] && p.assignments == [q] && !full p &&
    p.journal.isEmpty && p.wider.isEmpty && p.quarantine.isEmpty && p.releases.isEmpty &&
    refuses {} absent .unavailable && [p,a].all fun s =>
      !row6Blocked c s q.key 1100 && blocked c s q.key 1100 &&
      refuses s absent .unavailable && refuses s (runtime 1100) .resourceExhausted &&
      refuses (activate s q.tenure) absent .resourceExhausted &&
      refuses { s with capacity := 1 } absent .resourceExhausted &&
      refuses { s with wider := [q.key] } absent .resourceExhausted &&
      refuses { s with releases := [(q.key,1000,.bound 100)] } absent .resourceExhausted

/-- A real private reservation cannot mask a known absent peer, before or after restart.
A full cache, live key, wider hold or inclusive release exclusion still wins at row 6. -/
theorem private_peer_precedence :
    privatePeer method = true ∧ privatePeer bounded = true := by decide +kernel

-- A lost claim excludes the scope through equality. A late result cannot reopen it.
#guard Id.run do
  let .ok d := deploy timed (rpc 0).service (declaredFor timed) | return false
  let .ok (q,s) := prepare d (connected timed 5 1000) request | return false
  let claimed := forward timed (activate s q.tenure) (connected timed 5 1002) ansWire
  let a := restart method claimed 1010 false
  let b := (settle timed a q.tenure 1112 .indeterminate .accepted).2
  return correlation claimed q.tenure == some request.id &&
    quarantined a q.key 1110 && !quarantined a q.key 1111 &&
    (sendOn timed a 5 1110).map Prod.fst == some .resourceExhausted &&
    (sendOn timed a 5 1111).map Prod.fst == some .unavailable &&
    (sendOn timed a 7 1111).map Prod.fst == some .resourceExhausted &&
    b.journal.isEmpty && (sent timed b 7 1112).isSome

-- Losing unrelated sequence state cannot reset a continuing assignment from 2 to 1.
#guard Id.run do
  let first := issue {} request 1000 .accepted
  let .ok (q,p) := prepare (rpc 4 first) (runtime 1100) renewed | return false
  let sc := scope method (runtime 1100).ctx 17
  let a := restart method (restart method p 1101 false) 1102 false
  let .error .resourceExhausted := prepare (rpc 4 a) (runtime 1103) request | return false
  let refused := (settle method a q.tenure 1104 .refused .accepted).2
  let accepted := (settle method a q.tenure 1104 .accepted .accepted).2
  return q.key == .outgoing sc 2 && candidate a sc == 2 && candidate refused sc == 2 &&
    candidate accepted sc == 3 && accepted.pending.isEmpty && accepted.assignments.isEmpty &&
    byTenure accepted q.tenure == some ⟨q,1600,.openCall⟩

private def fencedCode (capacity : Nat) : Option UCode :=
  (sendOn tcp {capacity, lost := [42]} 42 1000).map Prod.fst
#guard fencedCode 0 == some .resourceExhausted
#guard fencedCode 1 == some .unavailable
end ScopeTraces

section SetupTraces
private def diagnosis (c : Contract) (d : Declared) : Option SetupError :=
  match deploy c (rpc 1).service d with
  | .error e => some e
  | .ok _ => none
private def method8 : Contract := { method with address.resource := 8 }
private def encoded : Contract := { method with input := ⟨some 13,2⟩ }
private def leg (c : Contract) (i : Nat) (ids : List Nat := []) : ForwardRoute :=
  ⟨⟨c.address,i⟩,false,false,ids⟩
private def diagnoses (c : Contract) : Bool :=
  let a := leg c 0
  let b := leg c 1
  diagnosis c ⟨[a,b],[]⟩ == none &&
    diagnosis c ⟨[a,{ b with opaqueForward := true }],[]⟩ == some (.opaque b.id) &&
    diagnosis c ⟨[{ a with endToEnd := true },b],[]⟩ == some (.promise a.id) &&
    diagnosis c ⟨[a,a],[]⟩ == some (.invalidRoute a.id) &&
    diagnosis { c with boundary := .association } (declaredFor c) ==
      some (.affinity c.associationScope) &&
    diagnosis { c with affinity := true, boundary := .association } (declaredFor c) ==
      some (.connectionless c.associationScope) &&
    diagnosis { c with boundary := .missing } (declaredFor c) == some (.boundary c.address)

/-- Both the method and the forwarding leg survive setup refusal. -/
theorem route_diagnostics :
    method.address ≠ method8.address ∧ diagnoses method = true ∧ diagnoses method8 = true := by
  decide +kernel

private def associationErrors (affinity : Bool) : Bool :=
  let a := { method with boundary := .association, connections := !affinity, affinity }
  let b := { a with server := ⟨"second",30500⟩ }
  let c := { a with clients := a.clients.map (fun v => { v with id := 27 }) }
  let reason := if affinity then SetupError.connectionless else SetupError.affinity
  let error := fun x => diagnosis x (declaredFor x)
  error a == some (reason ⟨method.address,method.server,[17]⟩) &&
    error b == some (reason ⟨method.address,b.server,[17]⟩) &&
    error c == some (reason ⟨method.address,method.server,[27]⟩) &&
    error a != error b && error a != error c

/-- Changing only server or Client ID distinguishes both failures on the same method. -/
theorem association_diagnostics :
    associationErrors false = true ∧ associationErrors true = true := by decide +kernel

#guard associationErrors false && associationErrors true
#guard let client : Client := ⟨⟨"other",1,1,1,0⟩,⟨"other",30501⟩,27⟩
  let c := { method with boundary := .association, clients := client :: method.clients }
  diagnosis c (declaredFor c) == some (.affinity ⟨method.address,method.server,[27,17]⟩)

#guard [method,method8].all diagnoses
#guard diagnosis method ⟨[],[]⟩ == some (.route method.address)
#guard diagnosis method (declaredFor method8) == some (.invalidRoute ⟨method8.address,0⟩)
#guard diagnosis encoded ⟨[leg encoded 1 [13]],[]⟩ == some (.slotEncoding encoded.address 13)
#guard diagnosis encoded ⟨[leg encoded 1 []],[13]⟩ == none
#guard diagnosis encoded ⟨[leg encoded 1 [13]],[13]⟩ == none
#guard diagnosis encoded ⟨[leg encoded 1 [13],leg encoded 2 [13,99]],[13,99]⟩ ==
  some (.encoding ⟨encoded.address,2⟩ 99)
#guard diagnosis encoded ⟨[leg encoded 1 [99]],[13]⟩ == some (.encoding ⟨encoded.address,1⟩ 99)
#guard diagnosis method ⟨[leg method 0 [99]],[99]⟩ == some (.encoding ⟨method.address,0⟩ 99)
#guard let ev := { pubCfg with success := ⟨some 13,1⟩ }
  diagnosis ev ⟨[leg ev 0 [13]],[13]⟩ == some (.encoding ⟨ev.address,0⟩ 13)

private def tableFailure (ts : List Table) :=
  diagnosis { method with tables := ts } (declaredFor method)
private def paired : Table := ⟨.method,[],[(1,9),(2,9),(3,4)]⟩

/-- Setup retains the precise pair or range witness, excluding uninvolved direct uses. -/
theorem table_diagnostics :
    tableFailure [paired] = some (.table .method (1,9) (some (2,9))) ∧
    tableFailure [⟨.method,[5],[(3,4),(2,32767)]⟩] = some (.table .method (2,32767) none) ∧
    tableFailure [⟨.method,[] ,[]⟩,⟨.method,[8],[]⟩] = some (.duplicateField .method) := by
  decide +kernel

#guard tableFailure [paired] == some (.table .method (1,9) (some (2,9)))
#guard tableFailure [⟨.method,[5],[(3,4),(2,7)]⟩] == some (.table .method (2,7) (some (7,7)))
#guard tableFailure [⟨.method,[5],[(3,4),(3,6)]⟩] == some (.table .method (3,4) (some (3,6)))
#guard tableFailure [⟨.method,[5],[(3,4),(2,32767)]⟩] == some (.table .method (2,32767) none)
#guard tableFailure [⟨.method,[],[]⟩,⟨.method,[8],[]⟩] == some (.duplicateField .method)

private def mixedTable (rows : List (Nat × Nat)) (faults : List TableFault) : Bool :=
  let c := { method with tables := [⟨.method,[],rows⟩] }
  let expected := some (SetupError.tableFaults .method faults)
  checkContract c == expected && setupError c (rpc 1).service == expected &&
    declarationError c (declaredFor c) == expected && diagnosis c (declaredFor c) == expected

private def sharedRow : Bool :=
  mixedTable [(1,32767),(1,9),(3,4)] [((1,32767),none),((1,32767),some (1,9))] &&
  mixedTable [(1,9),(1,32767),(3,4)] [((1,9),some (1,32767)),((1,32767),none)]

private def disjointRows : Bool :=
  mixedTable [(1,9),(2,9),(3,32767)] [((1,9),some (2,9)),((3,32767),none)] &&
  mixedTable [(3,32767),(1,9),(2,9)] [((3,32767),none),((1,9),some (2,9))]

/-- Range and duplicate evidence coexist in both orders, even with a common row. -/
theorem mixed_table_diagnostics : sharedRow = true ∧ disjointRows = true := by decide +kernel

#guard sharedRow && disjointRows
-- Direct 7 participates alongside three equal images and two distinct range errors.
#guard mixedTable [(1,7),(2,7),(3,32767),(4,0)]
  [((1,7),some (2,7)),((1,7),some (7,7)),((2,7),some (7,7)),((3,32767),none),((4,0),none)]
end SetupTraces

private theorem apply_sd_preserves_counts (s : Service) (key : SdKey) (ack : Bool) :
    (applySdResult s key ack).cache.counts = s.cache.counts := by
  unfold applySdResult
  repeat' first | rfl | dsimp only | split

private def nackCount : SdObservation → Nat
  | .nack _ => 1
  | _ => 0

/-- An arbitrary list of admitted entries contributes precisely its number of Nacks.
Unknown or ambiguous selectors still contribute their declines, independently of attribution. -/
theorem sd_entries_counted (s : Service) (entries : List SdObservation) :
    (entries.foldl observeSdEntry s).cache.counts =
      List.replicate (entries.map nackCount).sum Count.declined ++ s.cache.counts := by
  induction entries generalizing s with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    cases e <;> simp [observeSdEntry, nackCount, apply_sd_preserves_counts, count,
      Nat.add_comm 1, List.replicate_succ']

/-- A failed unit contributes neither a decline nor a selector action. -/
theorem sd_rejected_unchanged (c : Contract) (s : Service) (r : Runtime) (bs : Bytes)
    (stack : SdStack) (control : inbound c r.ctx bs false = .control)
    (bad : sdResult stack bs = none) : ingest c s r bs (sd := some stack) = s := by
  simp [ingest, control, bad]

/-- The SD admission path, including selector actions, uses the entire admitted list. -/
theorem ingest_sd_entries (c : Contract) (s : Service) (r : Runtime) (bs : Bytes)
    (stack : SdStack) (entries : List SdObservation) (checked : setupError c s = none)
    (control : inbound c r.ctx bs false = .control) (ok : sdResult stack bs = some entries) :
    ingest c s r bs (sd := some stack) = entries.foldl observeSdEntry s := by
  simp [ingest, checked, control, ok]

/-- No result is applied when the peer, concrete target and echoed discriminator fail to
identify exactly one originating attempt. -/
theorem sd_no_unique_origin (s : Service) (p : SdSelector) (k : SdKey) (ack : Bool)
    (selectedPolicy : s.selector = some p)
    (ambiguous : ∀ a, p.attempts.filter (·.key == k) ≠ [a]) :
    applySdResult s k ack = s := by
  cases h : sdAttribute k p with
  | none => simp [applySdResult, selectedPolicy, h]
  | some a => exact False.elim (ambiguous a ((sd_attribute_unique k p a).mp h))

section DiscoveryTraces
private def targetA : SdTarget := ⟨⟨"ecu",30490⟩,3,1,1,1⟩
private def keyA : SdKey := ⟨targetA,1⟩
private def keyB : SdKey := ⟨{ targetA with instanceId := 2 },1⟩
private def oldAttempt : SdAttempt := ⟨1,10,keyA,true⟩
private def pending : SdAttempt := ⟨2,20,⟨targetA,2⟩,false⟩
private def policy : SdSelector := ⟨[oldAttempt,pending],[]⟩
private def withUser (target : SdTarget) : SdSelector :=
  { policy with active := [(2,target)] }

-- A complete SD unit with two 16-byte Eventgroup entries, at instances 1 and 2.
private def sdUnit (ttl : UInt8) : Wire :=
  let entry := fun (inst : UInt8) => [7,0,0,0,0,3,0,inst,1,0,0,ttl,0,1,0,1]
  { service := 65535, resource := 0x8100, length := 52, client := 0, session := 1,
    major := 1, kind := 2, body := [0,0,0,0,0,0,0,32] ++ entry 1 ++ entry 2 ++ [0,0,0,0] }
private def twoNacks : SdStack :=
  ⟨fun w => w.kind == 2 && w.code == 0,fun w =>
    if w == sdUnit 0 then some [.nack keyA,.nack keyB] else none⟩
private def observe (p : SdSelector) (entries : List SdObservation) : Service :=
  let s := { (rpc 1).service with selector := some p }
  let st : SdStack := { twoNacks with body := fun _ => some entries }
  ingest method s (runtime 1000) (sdUnit 1).bytes (sd := some st)

#guard (sdUnit 0).bytes.length == 60
#guard sdResult twoNacks (sdUnit 0).bytes == some [.nack keyA,.nack keyB]
#guard (ingest method (rpc 1).service (runtime 1000) (sdUnit 0).bytes
  (sd := some twoNacks)).cache.counts == [.declined,.declined]
#guard (observe policy []).cache.counts.isEmpty
#guard (observe policy [.other,.ack keyA]).cache.counts.isEmpty
#guard (observe policy [.nack keyA,.other]).cache.counts == [.declined]
#guard (observe policy [.nack keyA,.nack keyA]).cache.counts == [.declined,.declined]
#guard [{ twoNacks with header := fun _ => false },{ twoNacks with body := fun _ => none }].all
  fun st => ingest method (rpc 1).service (runtime 1000) (sdUnit 0).bytes (sd := some st) ==
    (rpc 1).service

private def ambiguousPolicy : SdSelector :=
  { policy with attempts := [oldAttempt,{ pending with key := keyA }] }
private def ambiguousRetry : SdSelector :=
  { policy with attempts := [oldAttempt,{ oldAttempt with attemptId := 11 }] }
private def otherTargets : List SdTarget :=
  [{ targetA with peer.port := 30491 },{ targetA with service := 4 },keyB.target,
   { targetA with major := 2 },{ targetA with groupId := 2 }]

#guard [ambiguousPolicy,ambiguousRetry].all fun p =>
  (observe p [.ack keyA,.nack keyA]).sdApplied.isEmpty &&
    (observe p [.ack keyA,.nack keyA]).lateAcks.isEmpty &&
    (observe p [.ack keyA,.nack keyA]).cache.counts == [.declined]
#guard otherTargets.all fun t =>
  (observe policy [.ack ⟨t,1⟩]).sdApplied.isEmpty &&
  (observe (withUser t) [.ack keyA]).lateAcks == [⟨oldAttempt,1⟩]
#guard (observe policy [.ack ⟨targetA,3⟩]).sdApplied.isEmpty
#guard (observe policy [.ack pending.key]).sdApplied == [(pending,true)]
#guard (observe policy [.ack pending.key]).lateAcks.isEmpty
#guard (observe policy [.nack keyA]).sdApplied == [(oldAttempt,false)]
#guard (observe policy [.nack keyA]).lateAcks.isEmpty
#guard (observe policy [.ack keyA,.ack keyA]).lateAcks == [⟨oldAttempt,1⟩]
#guard (observe (withUser targetA) [.ack keyA]).lateAcks == [⟨oldAttempt,0⟩]

/-- Ingestion distinguishes the C1 and C2 examples and refuses ambiguous or wrong-peer
attribution. An active subscription on another service cannot suppress a C1 stop. -/
theorem sd_ingest_attribution :
    (observe policy [.ack keyA]).lateAcks = [⟨oldAttempt,1⟩] ∧
    (observe (withUser targetA) [.ack keyA]).lateAcks = [⟨oldAttempt,0⟩] ∧
    (observe (withUser { targetA with service := 4 }) [.ack keyA]).lateAcks =
      [⟨oldAttempt,1⟩] ∧
    (observe ambiguousPolicy [.ack keyA]).sdApplied = [] ∧
    (observe policy [.ack ⟨{ targetA with peer.host := "other" },1⟩]).sdApplied = [] := by
  decide +kernel
/-- A preceding NACK marks the attributed attempt expired without suppressing a subsequent
late-ACK cleanup stop (aligned with `Direct.handleAcks`). -/
theorem applySdResult_nack_then_ack_emits_late_stop (s : Service) (p : SdSelector) (k : SdKey)
    (a : SdAttempt) (hs : s.selector = some p) (hatt : sdAttribute k p = some a)
    (hnone : s.sdApplied.any (fun (x, _) =>
      x.requestId == a.requestId && x.attemptId == a.attemptId && x.key == k) = false) :
    let s1 := applySdResult s k false
    let s2 := applySdResult s1 k true
    let aExp := { a with expired := true }
    let shared := p.active.any fun u => u.1 != a.requestId && u.2 == k.target
    s2.lateAcks = ⟨aExp, if shared then 0 else 1⟩ :: s.lateAcks := by
  have hfilter : p.attempts.filter (·.key == k) = [a] := (sd_attribute_unique k p a).mp hatt
  have hka : a.key = k := by
    have hm : a ∈ p.attempts.filter (·.key == k) := by simp [hfilter]
    exact beq_iff_eq.mp (List.mem_filter.mp hm).2
  let f : SdAttempt → SdAttempt := fun x =>
    if x.requestId == a.requestId && x.attemptId == a.attemptId && x.key == k
    then { x with expired := true } else x
  have hmap : (p.attempts.map f).filter (·.key == k) = [{ a with expired := true }] := by
    rw [List.filter_map]
    have hcomp : ((fun x => x.key == k) ∘ f) = (fun x => x.key == k) := by
      funext x; dsimp only [Function.comp_def, f]; split <;> rfl
    rw [hcomp, hfilter]
    simp [f, hka]
  have hatt' : sdAttribute k { p with attempts := p.attempts.map f } =
      some { a with expired := true } := by
    unfold sdAttribute; dsimp only; rw [hmap]
  have hnotNack : (s.sdApplied.any fun (x, b) =>
      x.requestId == a.requestId && x.attemptId == a.attemptId && x.key == k && (b || !false)) =
      false := by simpa using hnone
  have hnotAck : (((a, false) :: s.sdApplied).any fun (x, b) =>
      x.requestId == a.requestId && x.attemptId == a.attemptId && x.key == k && (b || !true)) =
      false := by
    simp only [List.any_cons, Bool.not_true, Bool.or_false, Bool.and_false, Bool.false_or]
    cases h : s.sdApplied.any (fun (x, b) =>
        x.requestId == a.requestId && x.attemptId == a.attemptId && x.key == k && b) with
    | false => rfl
    | true =>
      obtain ⟨⟨x, b⟩, hmem, hb⟩ := List.any_eq_true.mp h
      have hbad : s.sdApplied.any (fun (x, _) =>
          x.requestId == a.requestId && x.attemptId == a.attemptId && x.key == k) = true :=
        List.any_eq_true.mpr ⟨(x, b), hmem, (Bool.and_eq_true _ _ |>.mp hb).1⟩
      rw [hnone] at hbad; cases hbad
  have hs1 : applySdResult s k false =
      { s with selector := some { p with attempts := p.attempts.map f },
               sdApplied := (a, false) :: s.sdApplied } := by
    unfold applySdResult
    simp only [hs, hatt, hnotNack, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
      List.nil_append, f]
  dsimp only
  rw [hs1]
  unfold applySdResult
  simp only [hatt', hnotAck, Bool.false_eq_true, ↓reduceIte]
  simp only [sdLateAckDecision, hatt', guard, Bind.bind, Option.bind, pure,
    ↓reduceIte, Option.toList_some, List.singleton_append]

-- NACK followed by late ACK emits cleanup stop (both pre-expired and initially pending),
-- while a second ACK does not emit a duplicate stop.
#guard (observe policy [.nack keyA, .ack keyA]).lateAcks == [⟨oldAttempt, 1⟩]
#guard (observe policy [.nack keyA, .ack keyA, .ack keyA]).lateAcks == [⟨oldAttempt, 1⟩]
#guard (observe policy [.nack pending.key, .ack pending.key]).lateAcks ==
  [⟨{ pending with expired := true }, 1⟩]
#guard (observe (withUser targetA) [.nack keyA, .ack keyA]).lateAcks == [⟨oldAttempt, 0⟩]
end DiscoveryTraces

/-- A successful send allocates exactly once using the contract domain. Segmentation can
activate this progression even when unsegmented events normally use zero. -/
theorem send_event_session (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (subs : List Uri) (delayed : Bool) (w : Wire) (t : Cache)
    (ok : sendEventCore c s r m subs delayed = .ok (w,t)) :
    w.client = 0 ∧ (w.session,t) =
      eventSession s c.eventDomain (c.eventSessions || m.bytes.length > c.maxBody) := by
  simp only [sendEventCore, Bind.bind, Except.bind] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; exact ⟨rfl,rfl⟩

/-- Active event allocation advances its own nonzero cursor while preserving the entire
remaining cache, including all RPC state. -/
theorem event_cursor_step (s : Cache) (domain : Nat) :
    let n := successor ((s.eventCursors.lookup domain).getD 0)
    let next := (domain,n) :: s.eventCursors.filter (·.1 != domain)
    n ≠ 0 ∧ eventSession s domain true = (n,{ s with eventCursors := next }) ∧
    (eventSession s domain true).2.eventCursors.lookup domain = some n := by
  simp [eventSession, successor_nonzero]

section EventTraces
private def streamA : Contract := { pubCfg with eventSessions := true, eventDomain := 10 }
private def streamB (domain : Nat) : Contract :=
  { streamA with eventDomain := domain, address.resource := 0x8002 }
private def streamTrace (domain : Nat) : Option (List UInt16) := do
  let b := streamB domain
  let (x,s) ← (sendEvent streamA {} (runtime 1000) (pubMsg none) []).toOption
  let (y,t) ← (sendEvent b s (runtime 1001) { pubMsg none with source := b.address } []).toOption
  let (z,_) ← (sendEvent streamA t (runtime 1002) (pubMsg none) []).toOption
  return [x.session,y.session,z.session]

/-- Shared and independent domains give the two specified A,B,A sequences. -/
theorem event_domain_traces :
    streamTrace 10 = some [1,2,3] ∧ streamTrace 11 = some [1,1,2] := by decide +kernel

#guard streamTrace 10 == some [1,2,3]
#guard streamTrace 11 == some [1,1,2]
#guard let c := { openFwd with eventCursors := [(10,65535),(11,7)] }
  (sendEvent streamA c (runtime 1000) (pubMsg none) []).toOption.any fun (w,t) =>
    w.client == 0 && w.session == 1 && t == { c with eventCursors := [(10,1),(11,7)] }
#guard let c := { openFwd with eventCursors := [(0,77)] }
  (sendEvent pubCfg c (runtime 1000) (pubMsg none) []).toOption.any fun (w,t) =>
    w.session == 0 && t == c

-- The stack receives one logical wire for both endpoints and all TP segments.
private def segmentedFanout : Bool := Id.run do
  let c := { pubCfg with input := ⟨some 13,4⟩, segment := true, maxBody := 2, eventDomain := 5 }
  let m := { pubMsg (some (authorityOnly "zonea")) with
    payload := some [1,2,3,4], encoding := some 13 }
  let .ok (w,ctx,t) := sendEventCtx c openFwd (runtime 1000) m [] | return false
  let endpoints := ctx.selectedSubscribers [epA1,epA2,epB1]
  let pieces := [w.body.take c.maxBody,w.body.drop c.maxBody]
  let transmissions := endpoints.flatMap fun ep => pieces.map fun bs => (ep,w.session,bs)
  return transmissions == [(epA1,1,[1,2]),(epA1,1,[3,4]),(epA2,1,[1,2]),(epA2,1,[3,4])] &&
    t == { openFwd with eventCursors := [(5,1)] }
#guard segmentedFanout

private def notify : Contract :=
  { streamA with kind := .notification, recipients := [request.source] }
private def notice : Message :=
  { pubMsg none with kind := .notification, sink := some request.source }
private def delayedNotice :=
  (sendEventCtx notify {} (runtime 1000) notice [] true).toOption

#guard delayedNotice.any fun (w,ctx,t) =>
  w.session == 1 && t.eventCursors == [(10,1)] && ctx == .single request.source
#guard errOf (sendEventCtx notify {} (runtime 1000) notice []) == some .unavailable
#guard (sendEvent notify {} (runtime 1000) notice [request.source]).toOption.isSome

private def connectedReverse : Cache :=
  activate (reserve tcp {} (connected tcp 7 1000) udpStock .accepted) 0
private def reverseOn (closed : List Nat) (absent : List Endpoint) :=
  reverseClaim tcp connectedReverse { connected tcp 8 1100 with closedClients := closed }
    udpResp absent

#guard ((byTenure connectedReverse 0).bind (·.draft.connection)) == some 7
#guard (reverseOn [8] [otherEp]).1.toOption.isSome
#guard errOf (reverseOn [7] []).1 == some .unavailable
#guard errOf (reverseOn [] [udpClientEp]).1 == some .unavailable
#guard (reverseOn [] [udpClientEp]).2 == count connectedReverse .responseRefused

/-- A connected client can be known absent by either stored identity. A delayed subscriber
list alone leaves the Notification in its single-recipient context. -/
theorem row_seven_peer_evidence :
    reverseOn [] [udpClientEp] = (.error .unavailable,count connectedReverse .responseRefused) ∧
    reverseOn [7] [] = (.error .unavailable,count connectedReverse .responseRefused) ∧
    (reverseOn [] []).1.toOption.isSome = true ∧
    delayedNotice.map (·.2.1) = some (.single request.source) ∧
    sendEventCtx notify {} (runtime 1000) notice [] = .error .unavailable := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end EventTraces

-- Dispatch a real event to two listeners. Neither waiting nor removing one registration
-- can discard the other listener's committed delivery.
#guard Id.run do
  let other := { pushReg with listener := 2 }
  let (.ok,a) := Classic.register pushBase.classic other | return false
  let w : Wire := { service := 3, resource := 0x8001, client := 0, session := 0,
                    major := 1, kind := 2 }
  let queued := ingest pubCfg { pushBase with classic := a } (runtime 1000) w.bytes
  let (.waiting p,b) := startUnregisterPush queued other none | return false
  let (some i,c) := dispatchPush b 1000 | return false
  let (.done .ok,d) := resumeUnregisterPush (returnedPush c i.number) p | return false
  return queued.classic.owed.length == 2 && b.classic.owed == queued.classic.owed &&
    i.key == other && (dispatchPush d 1000).1.any (·.key == pushReg)

-- Starting outside captures that origin even if the caller number later becomes valid.
-- Conversely a returned inside origin still skips its live marked peers on resume.
#guard Id.run do
  let (.waiting p,a) := startUnregisterPush multiRunning pushReg (some 0) | return false
  let (.waiting _,b) := startUnregisterPush a pushReg (some 1) | return false
  let c := returnedPush b 0
  let (.waiting _,d) := resumeUnregisterPush c p | return false
  let (.done .ok,_) := resumeUnregisterPush (returnedPush d 2) p | return false
  return p.caller == some 0 && !c.classic.unregistering.contains 0 &&
    c.classic.unregistering.contains 1

-- Exercise the same queued answer through the scheduler as well as the ingest path.
#guard [tcp,timed].all fun c => (sent c {} 5 1000).any fun cache =>
  let s := (rpc 1 (lose cache 5)).service
  let (out,times) := driveForwardAnswer c s (connected c 5 1500) ansWire
  times == [1500] && out.classic.fifo.length == 1 && out.cache.counts.isEmpty


/-! ## Translator delivery, restart and offer expiry -/

/-- A push delivery of a message from or to a denied authority is refused with no state change. -/
theorem deliverChecked_denied_push (s : Service) (m : Message) (now : Nat)
    (hm : s.mechanism = .push) (hd : Classic.messageDenied s.classic.config m = true) :
    deliverChecked s m now = (.refused, s) := by
  simp only [deliverChecked, hm]
  simp [hd]

/-- A single draining match blocks the whole push, regardless of spare capacity or
the presence of another active match. The refusal preserves every prior obligation. -/
theorem deliverChecked_draining_atomic (s : Service) (m : Message) (now : Nat)
    (push : s.mechanism = .push) (k : Classic.Registration) (registered : k ∈ s.classic.listeners)
    (draining : s.classic.drainingKey k) (hit : k.pattern.accepts s.classic.config.localName m) :
    deliverChecked s m now = (.refused, s) := by
  have blocked : s.classic.listeners.any (fun j => s.classic.drainingKey j &&
      j.pattern.accepts s.classic.config.localName m) = true :=
    List.any_eq_true.mpr ⟨k, registered, by simp [draining, hit]⟩
  simp only [deliverChecked, push, blocked, Bool.true_or, ↓reduceIte, ite_self]

/-- A still-private draft whose scope is quarantined never activates: the settlement reports
`Unavailable` and drops the draft as refused, keeping the cursor
(`dsn~up-transport-someip-restart-bound-d-resume-coverage~2`). -/
theorem settle_quarantined_fenced (c : Contract) (s : Cache) (n now : Nat)
    (result g : Transfer) (d : Draft) (hf : s.pending.find? (·.tenure == n) = some d)
    (hq : quarantined s d.key now = true) :
    settle c s n now result g = (.unavailable, settleCursor (dropPrivate s n) n .refused) := by
  simp [settle, hf, hq]

/-- A fenced settlement adds no journal entry, so nothing can claim an answer for it. -/
theorem settle_fenced_no_entry (c : Contract) (s : Cache) (n now : Nat)
    (result g : Transfer) (d : Draft) (hf : s.pending.find? (·.tenure == n) = some d)
    (hq : quarantined s d.key now = true) :
    (settle c s n now result g).2.journal = s.journal := by
  rw [settle_quarantined_fenced c s n now result g d hf hq]
  have dropped : (dropPrivate s n).journal = s.journal := by
    unfold dropPrivate
    split
    · rfl
    · split <;> rfl
  unfold settleCursor
  split
  · exact dropped
  · split <;> exact dropped

/-- A forward offer that ends past its deadline reports `DeadlineExceeded` together with the
FW10 expiry, never the offer outcome's code. -/
theorem endOffer_late_forward (c : Contract) (s : Cache) (n now : Nat) (result g : Transfer)
    (e : Entry) (m : Message) (he : byTenure s n = some e) (hp : e.phase = .forwardOffer m)
    (hl : now > e.deadline) :
    endOffer c s n now result g = (.deadlineExceeded, expire c s n now) := by
  simp [endOffer, he, hp, hl]

/-- A forward offer that ends within its deadline reports the offer outcome's code. -/
theorem endOffer_timely_forward (c : Contract) (s : Cache) (n now : Nat) (result g : Transfer)
    (e : Entry) (m : Message) (he : byTenure s n = some e) (hp : e.phase = .forwardOffer m)
    (hl : now ≤ e.deadline) : (endOffer c s n now result g).1 = result.code := by
  simp [endOffer, he, hp, Nat.not_lt.mpr hl]

namespace HammerFixA1

private def pushCfg : Classic.Config :=
  { mapping := .cloudEvents, localName := some "local", limit := 2 }
private def msg (n : Nat) : Message :=
  { id := ⟨UInt64.ofNat (1000 * 65536 + 0x7000 + n), 0x8000000000000001⟩
    source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, kind := .publish, priority := .cs1, ttl := some 50 }
private def reg : Classic.Registration := ⟨⟨(msg 0).source, none⟩, 42⟩

/-- A matching drain cannot produce a partial commitment, even with ample space.
After the drain, capacity for just one still refuses the entire two-listener batch. -/
theorem checked_push_atomic_regression :
    let other := { reg with listener := 43 }
    let a := (Classic.register (Classic.register { config := pushCfg } reg).2 other).2
    let s : Service := { classic := a, mechanism := .push, bound := 2 }
    let d := { s with classic := { a with draining := [(reg, 0)] } }
    let small := { s with bound := 1 }
    deliverChecked d (msg 0) 1000 = (.refused, d) ∧
      deliverChecked small (msg 0) 1000 = (.refused, small) ∧
      (deliverChecked s (msg 0) 1000).2.classic.owed.map (·.key) = [other, reg] := by
  decide +kernel

/-- Requests, events, forward answers and timeouts cannot enter a barred pull FIFO.
The corresponding permitted deliveries each append one message. -/
theorem checked_ingress_regression :
    let s := (rpc 4).service
    let barred := { s with classic.config.denied := ["client", "service", "device1"] }
    let sizes := fun (x : Service) =>
      [(receiveRequest method x (runtime 1000) { ansWire with kind := 0 } .accepted),
       (receiveEvent pubCfg x (runtime 1000) { ansWire with kind := 2, resource := 0x8001 } none),
       (receiveAnswer method { x with cache := openFwd } (runtime 1050) ansWire),
       (offerTimeout { x with cache.due := [(0, msg 0)] } 0 1000)].map (·.classic.fifo.length)
    sizes s = [1,1,1,1] ∧ sizes barred = [0,0,0,0] := by decide +kernel

/-- Translator regression on the fixture: the post-start delivery is refused, no
fresh callback starts, and the push unregistration completes after the in-flight return. -/
theorem h3_04_translator_drain_regression :
    (let base : Service :=
       { classic := (Classic.register { config := pushCfg } reg).2, mechanism := .push
         bound := 4 }
     let (t0, s1) := deliverChecked base (msg 0) 1000
     let (inv0, s2) := dispatchPush s1 1000
     let (uRes, s3) := startUnregisterPushDraining s2 reg none
     let (t1, s4) := deliverChecked s3 (msg 1) 1001
     let (inv1, s5) := dispatchPush s4 1001
     let s6 := returnedPush s5 0
     match inv0, uRes, inv1 with
     | some i0, .waiting p, none =>
       t0 == .accepted && t1 == .refused && i0.number == 0 &&
       (resumeUnregisterPushDraining s6 p).1 == .done .ok
     | _, _, _ => false) = true := by
  decide

/-- Translator overlap regression on the fixture. Outside callers
A and B both start draining generation 0 while callback 0 runs. After the return, A completes
and the registration comes back as generation 1, whose callback 1 runs while outside caller Q
drains it. B's stale generation-0 token then completes with `NotFound` and keeps Q's live mark
`(reg, 1)`, so the next checked push delivery is refused and owes nothing; without that mark it
would be accepted. Once callback 1 returns, Q completes and clears its own mark. -/
theorem s1_1_translator_stale_token_regression :
    (let base : Service :=
       { classic := (Classic.register { config := pushCfg } reg).2, mechanism := .push
         bound := 4 }
     let (_, s1) := deliverChecked base (msg 0) 1000
     let (inv0, s2) := dispatchPush s1 1000
     let (uA, s3) := startUnregisterPushDraining s2 reg none
     let (uB, s4) := startUnregisterPushDraining s3 reg none
     let s5 := returnedPush s4 0
     match inv0, uA, uB with
     | some _, .waiting pA, .waiting pB =>
       let (rA, s6) := resumeUnregisterPushDraining s5 pA
       let (c1, a7) := Classic.register s6.classic reg
       let s7 : Service := { s6 with classic := a7 }
       let (t1, s8) := deliverChecked s7 (msg 1) 1000
       let (inv1, s9) := dispatchPush s8 1000
       match inv1, startUnregisterPushDraining s9 reg none with
       | some i1, (.waiting pQ, s10) =>
         let (rB, s11) := resumeUnregisterPushDraining s10 pB
         let (t2, s12) := deliverChecked s11 (msg 2) 1000
         let (rQ, s13) := resumeUnregisterPushDraining (returnedPush s12 1) pQ
         rA == .done .ok && c1 == .ok && t1 == .accepted && pA.generation == 0 &&
         pB.generation == 0 && i1.generation == 1 && pQ.generation == 1 &&
         s10.classic.draining == [(reg, 1)] && rB == .done .notFound &&
         s11.classic.draining == [(reg, 1)] && s11.classic.drainingKey reg &&
         t2 == .refused && s12.classic.owed.isEmpty && (dispatchPush s12 1000).1.isNone &&
         (deliverChecked { s11 with classic := { s11.classic with draining := [] } }
           (msg 2) 1000).1 == .accepted &&
         rQ == .done .ok && s13.classic.draining.isEmpty
       | _, _ => false
     | _, _, _ => false) = true := by
  decide

private def boundContract : Contract :=
  { server := ⟨"server", 30500⟩, address := ⟨"service", 3, 1, 1, 7⟩, boundary := .bound 100,
    clients := [⟨⟨"client", 1, 1, 1, 0⟩, ⟨"client", 30501⟩, 17⟩] }
private def decl : Declared :=
  ⟨[⟨⟨boundContract.address, 0⟩, false, false, slotEncodings boundContract⟩],
    slotEncodings boundContract⟩
private def rt (now : Nat) : Runtime :=
  { now, ctx := { server := boundContract.server, remote := ⟨"client", 30501⟩ } }
private def pullSvc : Service :=
  { classic := { config := { mapping := .zenoh } }, mechanism := .pull, bound := 4 }
private def dep0 : Deployment := ⟨boundContract, pullSvc, decl, by decide, by decide⟩
private def req0 : Message :=
  { source := ⟨"client", 1, 1, 1, 0⟩, sink := some boundContract.address, kind := .request,
    priority := .cs4, ttl := some 500, id := ⟨0x3E87000, 0x8000000000000011⟩ }
private def req1 : Message := { req0 with id := ⟨req0.id.high + 1, req0.id.low⟩ }

/-- Settling the pre-restart private draft
inside the quarantine reports `Unavailable`, creates no entry, and the wire answer finds nothing
to claim. -/
theorem h3_06a_quarantine_regression :
    (let (_, svc1) := sendRequest dep0 (rt 1000) req0 .accepted 1000
     (deploy boundContract svc1 decl).toOption.any fun dep1 =>
       (prepare dep1 (rt 1000) req1).toOption.any fun (d1, cPre) =>
         let cRestart := restart boundContract cPre 1010 false
         let (settleCode, cFenced) :=
           settle boundContract cRestart d1.tenure 1011 .accepted .accepted
         let ansWire : Wire :=
           { service := d1.wire.service, resource := d1.wire.resource,
             client := d1.wire.client, session := d1.wire.session,
             major := d1.wire.major, kind := 128, code := 0 }
         let cAfter := forward boundContract cFenced (rt 1015) ansWire
         quarantined cRestart d1.key 1011 && settleCode == .unavailable &&
         (byTenure cFenced d1.tenure).isNone && cFenced.pending.isEmpty &&
         cFenced.assignments.isEmpty && (byTenure cAfter d1.tenure).isNone &&
         cAfter.counts == [.unmatched]) = true := by
  decide

/-- The forward offer ending at `1501`, past
its deadline `1500`, reports `DeadlineExceeded` while FW10 counts the undelivered answer; at the
deadline itself the code is the accepted outcome's `Ok`. -/
theorem h3_06b_late_offer_regression :
    let (_, svc1) := sendRequest dep0 (rt 1000) req0 .accepted 1000
    let ansWire : Wire :=
      { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 128
        code := 0 }
    let claimed := forward boundContract svc1.cache (rt 1100) ansWire
    let (retCode, afterEnd) := endOffer boundContract claimed 0 1501 .accepted .accepted
    retCode = .deadlineExceeded ∧ afterEnd.counts = [.answerNotDelivered] ∧
      (endOffer boundContract claimed 0 1500 .accepted .accepted).1 = .ok := by
  decide

end HammerFixA1

/-! ## Draining push unregistration (`startUnregisterPushDraining`,
`resumeUnregisterPushDraining`) -/

/-- The draining push start reports exactly the held `startUnregisterPush` result. -/
theorem startUnregisterPushDraining_fst (s : Service) (k : Classic.Registration)
    (caller : Option Nat) :
    (startUnregisterPushDraining s k caller).1 = (startUnregisterPush s k caller).1 := by
  rcases h : startUnregisterPush s k caller with ⟨code | p, t⟩ <;>
    simp [startUnregisterPushDraining, h]

/-- A waiting push start marks exactly the captured generation as draining. -/
theorem startUnregisterPushDraining_waiting (s : Service) (k : Classic.Registration)
    (caller : Option Nat) (p : Classic.PendingUnregister) (t : Service)
    (h : startUnregisterPush s k caller = (.waiting p, t)) :
    startUnregisterPushDraining s k caller =
      (.waiting p, { t with classic := { t.classic with
        draining := (p.key, p.generation) :: t.classic.draining.filter (·.1 != p.key) } }) := by
  simp [startUnregisterPushDraining, h]

/-- A completed push start leaves no draining mark for the registration. -/
theorem startUnregisterPushDraining_done (s : Service) (k : Classic.Registration)
    (caller : Option Nat) (code : UCode) (t : Service)
    (h : startUnregisterPush s k caller = (.done code, t)) :
    startUnregisterPushDraining s k caller =
      (.done code, { t with classic := { t.classic with
        draining := t.classic.draining.filter (·.1 != k) } }) := by
  simp [startUnregisterPushDraining, h]

/-- The draining push resume reports exactly the held `resumeUnregisterPush` result. -/
theorem resumeUnregisterPushDraining_fst (s : Service) (p : Classic.PendingUnregister) :
    (resumeUnregisterPushDraining s p).1 = (resumeUnregisterPush s p).1 := by
  rcases h : resumeUnregisterPush s p with ⟨code | q, t⟩ <;>
    simp [resumeUnregisterPushDraining, h]

/-- A push resume that still waits keeps the held service, draining mark included. -/
theorem resumeUnregisterPushDraining_waiting (s : Service) (p q : Classic.PendingUnregister)
    (t : Service) (h : resumeUnregisterPush s p = (.waiting q, t)) :
    resumeUnregisterPushDraining s p = (.waiting q, t) := by
  simp [resumeUnregisterPushDraining, h]

/-- A completed push resume clears exactly the token's own draining mark
`(p.key, p.generation)`. -/
theorem resumeUnregisterPushDraining_done (s : Service) (p : Classic.PendingUnregister)
    (code : UCode) (t : Service) (h : resumeUnregisterPush s p = (.done code, t)) :
    resumeUnregisterPushDraining s p =
      (.done code, { t with classic := { t.classic with
        draining := t.classic.draining.filter (· != (p.key, p.generation)) } }) := by
  simp [resumeUnregisterPushDraining, h]

/-- A completed push resume keeps every draining mark other than the token's own exact pair. -/
theorem resumeUnregisterPushDraining_done_keeps_other (s : Service)
    (p : Classic.PendingUnregister) (code : UCode) (t : Service)
    (h : resumeUnregisterPush s p = (.done code, t)) (m : Classic.Registration × Nat)
    (hm : m ∈ t.classic.draining) (hne : m ≠ (p.key, p.generation)) :
    m ∈ (resumeUnregisterPushDraining s p).2.classic.draining := by
  rw [resumeUnregisterPushDraining_done s p code t h]
  simp [List.mem_filter, hm, hne]

/-- A push token whose generation is not the registration's current one leaves the service
unchanged: it waits while its own generation is owed or running, or completes with
`NotFound`. -/
theorem resumeUnregisterPush_stale (s : Service) (p : Classic.PendingUnregister)
    (hg : Classic.generation s.classic p.key ≠ some p.generation) :
    resumeUnregisterPush s p =
      (if (s.classic.owed.any fun i => i.key == p.key && i.generation == p.generation) ||
          p.blocked s.classic then .waiting p else .done .notFound, s) := by
  unfold resumeUnregisterPush
  split
  · next hw => simp [hw]
  · next hw => simp [hw, hg]

/-- Draining-mark removal of the pair `x` preserves `Classic.Service.drainingKey` whenever `x` is
not the service's current generation of its registration. -/
private theorem classic_drainingKey_filter_stale (a : Classic.Service)
    (x : Classic.Registration × Nat) (hx : Classic.generation a x.1 ≠ some x.2)
    (k : Classic.Registration) :
    { a with draining := a.draining.filter (· != x) }.drainingKey k = a.drainingKey k := by
  unfold Classic.Service.drainingKey
  simp only [Classic.generation] at hx ⊢
  induction a.draining with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : y = x
    · subst hy
      have hf : (y.1 == k && a.generations.lookup k == some y.2) = false := by
        by_cases hk : y.1 = k
        · subst hk; simp [hx]
        · simp [hk]
      simp [List.any_cons, hf, ih]
    · simp [List.any_cons, hy, ih]

/-- Every invocation a checked Classic arrival adds belongs to a registration whose current
generation is not draining. -/
private theorem classic_arriveChecked_commits_shown (a : Classic.Service) (m : Message)
    (now : Nat) :
    ∀ i ∈ (Classic.arriveChecked a (some m) now).owed, i ∈ a.owed ∨
      (i.key ∈ a.listeners ∧ a.drainingKey i.key = false) := by
  intro i hi
  simp only [Classic.arriveChecked, Classic.arrive, List.mem_append] at hi
  rcases hi with hi | hi
  · exact Or.inl hi
  · right
    rw [List.mem_filterMap] at hi
    obtain ⟨⟨k, n⟩, hk, he⟩ := hi
    have hmem := List.fst_mem_of_mem_zipIdx hk
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    simp only [List.mem_filter, Bool.not_eq_true'] at hmem
    exact hmem.1

/-- (stale completion): an unblocked stale push token completes with `NotFound` and
changes nothing but its own, already dead, draining mark. -/
theorem resumeUnregisterPushDraining_stale_notFound (s : Service) (p : Classic.PendingUnregister)
    (hg : Classic.generation s.classic p.key ≠ some p.generation)
    (hw : ((s.classic.owed.any fun i => i.key == p.key && i.generation == p.generation) ||
      p.blocked s.classic) = false) :
    resumeUnregisterPushDraining s p =
      (.done .notFound, { s with classic := { s.classic with
        draining := s.classic.draining.filter (· != (p.key, p.generation)) } }) :=
  resumeUnregisterPushDraining_done s p .notFound s
    (by rw [resumeUnregisterPush_stale s p hg, hw]; rfl)

/-- (stale completion): whatever a stale push token's resume returns, the service other
than its draining marks is unchanged and every registration keeps its draining status, so a
replacement generation that is draining stays hidden from `deliverChecked`. -/
theorem resumeUnregisterPushDraining_stale_drainingKey (s : Service)
    (p : Classic.PendingUnregister)
    (hg : Classic.generation s.classic p.key ≠ some p.generation) (k : Classic.Registration) :
    { (resumeUnregisterPushDraining s p).2 with
        classic := { (resumeUnregisterPushDraining s p).2.classic with
          draining := s.classic.draining } } = s ∧
      (resumeUnregisterPushDraining s p).2.classic.drainingKey k = s.classic.drainingKey k := by
  cases hw : ((s.classic.owed.any fun i => i.key == p.key && i.generation == p.generation) ||
      p.blocked s.classic)
  · rw [resumeUnregisterPushDraining_stale_notFound s p hg hw]
    exact ⟨rfl, classic_drainingKey_filter_stale s.classic (p.key, p.generation) hg k⟩
  · rw [resumeUnregisterPushDraining_waiting s p p s
      (by rw [resumeUnregisterPush_stale s p hg, hw]; rfl)]
    exact ⟨rfl, rfl⟩

/-- (stale completion): the live mark `(p.key, g')` of a replacement generation `g'`
survives a stale push token's resume. -/
theorem resumeUnregisterPushDraining_stale_keeps_replacement (s : Service)
    (p : Classic.PendingUnregister)
    (hg : Classic.generation s.classic p.key ≠ some p.generation) (g' : Nat)
    (hne : g' ≠ p.generation) (hm : (p.key, g') ∈ s.classic.draining) :
    (p.key, g') ∈ (resumeUnregisterPushDraining s p).2.classic.draining := by
  cases hw : ((s.classic.owed.any fun i => i.key == p.key && i.generation == p.generation) ||
      p.blocked s.classic)
  · rw [resumeUnregisterPushDraining_stale_notFound s p hg hw]
    simp [List.mem_filter, hm, hne]
  · rw [resumeUnregisterPushDraining_waiting s p p s
      (by rw [resumeUnregisterPush_stale s p hg, hw]; rfl)]
    exact hm

/-- Every invocation a checked delivery owes belongs to a registration whose current generation
is not draining, or was already owed. -/
theorem deliverChecked_commits_shown (s : Service) (m : Message) (now : Nat) :
    ∀ i ∈ (deliverChecked s m now).2.classic.owed, i ∈ s.classic.owed ∨
      (i.key ∈ s.classic.listeners ∧ s.classic.drainingKey i.key = false) := by
  intro i hi
  have harr := classic_arriveChecked_commits_shown s.classic m now i
  simp only [deliverChecked] at hi
  repeat' (split at hi)
  all_goals first | exact Or.inl hi | exact harr hi

/-- (stale completion): while registration `k`'s current generation drains, a stale push
token's resume leaves the queue as it was and the next checked delivery owes nothing to `k`. -/
theorem resumeUnregisterPushDraining_stale_blocks_delivery (s : Service)
    (p : Classic.PendingUnregister)
    (hg : Classic.generation s.classic p.key ≠ some p.generation) (k : Classic.Registration)
    (hk : s.classic.drainingKey k = true) (m : Message) (now : Nat) :
    (resumeUnregisterPushDraining s p).2.classic.owed = s.classic.owed ∧
      ∀ i ∈ (deliverChecked (resumeUnregisterPushDraining s p).2 m now).2.classic.owed,
        i ∈ s.classic.owed ∨ i.key ≠ k := by
  obtain ⟨hsame, hkey⟩ := resumeUnregisterPushDraining_stale_drainingKey s p hg k
  have howed : (resumeUnregisterPushDraining s p).2.classic.owed = s.classic.owed := by
    have := congrArg (fun x : Service => x.classic.owed) hsame
    simpa using this
  refine ⟨howed, fun i hi => ?_⟩
  rcases deliverChecked_commits_shown _ m now i hi with hold | ⟨_, hfree⟩
  · exact Or.inl (howed ▸ hold)
  · right
    intro hik
    have hk' := resumeUnregisterPushDraining_stale_drainingKey s p hg i.key
    rw [hk'.2, hik, hk] at hfree
    exact Bool.noConfusion hfree

-- ============================================================================
-- Universal branch, boundary, and error-pinning theorems
-- ============================================================================

-- 1. sourceDomain

/-- `sourceDomain .service` accepts exactly `x < 65535`. -/
theorem sourceDomain_service_iff (x : Nat) :
    sourceDomain .service x = true ↔ x < 65535 := by
  simp [sourceDomain]

/-- Exact service-field boundaries: `0` and `65534` are accepted; `65535` is rejected. -/
theorem sourceDomain_service_boundaries :
    sourceDomain .service 0 = true ∧ sourceDomain .service 65534 = true ∧
      sourceDomain .service 65535 = false := by
  simp [sourceDomain]

/-- `sourceDomain .instanceId` accepts strictly positive IDs below `65535`. -/
theorem sourceDomain_instanceId_iff (x : Nat) :
    sourceDomain .instanceId x = true ↔ 0 < x ∧ x < 65535 := by
  simp [sourceDomain]

/-- Zero is outside `sourceDomain .instanceId`. -/
theorem sourceDomain_instanceId_zero_false :
    sourceDomain .instanceId 0 = false := by
  simp [sourceDomain]

/-- Any `x ≥ 65535` is outside `sourceDomain .instanceId`. -/
theorem sourceDomain_instanceId_ge_max_false (x : Nat) (h : 65535 ≤ x) :
    sourceDomain .instanceId x = false := by
  have hlt : ¬x < 65535 := by omega
  simp [sourceDomain, hlt]

/-- `sourceDomain .major` accepts exactly `x < 255`. -/
theorem sourceDomain_major_iff (x : Nat) :
    sourceDomain .major x = true ↔ x < 255 := by
  simp [sourceDomain]

/-- Any `x ≥ 255` is outside `sourceDomain .major`. -/
theorem sourceDomain_major_ge_255_false (x : Nat) (h : 255 ≤ x) :
    sourceDomain .major x = false := by
  have hlt : ¬x < 255 := by omega
  simp [sourceDomain, hlt]

/-- `sourceDomain .method` accepts strictly positive IDs below `32768`. -/
theorem sourceDomain_method_iff (x : Nat) :
    sourceDomain .method x = true ↔ 0 < x ∧ x < 32768 := by
  simp [sourceDomain]

/-- `sourceDomain .event` accepts IDs in `[32768, 65535)`. -/
theorem sourceDomain_event_iff (x : Nat) :
    sourceDomain .event x = true ↔ 32768 ≤ x ∧ x < 65535 := by
  simp [sourceDomain]

/-- Any `x < 32768` (including `32767`) is outside `sourceDomain .event`. -/
theorem sourceDomain_event_lt_32768_false (x : Nat) (h : x < 32768) :
    sourceDomain .event x = false := by
  have hle : ¬32768 ≤ x := by omega
  simp [sourceDomain, hle]

/-- Exact event boundaries: `32768` and `65534` are accepted; `65535` is rejected. -/
theorem sourceDomain_event_true_of_bounds (x : Nat) (hlo : 32768 ≤ x) (hhi : x < 65535) :
    sourceDomain .event x = true := by
  simp [sourceDomain, hlo, hhi]

/-- Method and event source domains are disjoint for every identifier. -/
theorem sourceDomain_method_event_disjoint (x : Nat) :
    !(sourceDomain .method x && sourceDomain .event x) = true := by
  by_cases h : x < 32768
  · have hge : ¬32768 ≤ x := by omega
    simp [sourceDomain, hge]
  · simp [sourceDomain, h]

-- 2. translate

/-- Any table conflict causes `translate` to return `none` in both directions. -/
theorem translate_none_of_conflict (t : Table) (inv : Bool) (x : Nat) (f : TableFault)
    (h : conflict t.field t.rows = some f) :
    translate t inv x = none := by
  simp [translate, h, guard, failure, Alternative.failure]

/-- On a conflict-free table, forward `translate` is exact `rows.lookup`. -/
theorem translate_forward_of_no_conflict (t : Table) (x : Nat)
    (h : conflict t.field t.rows = none) :
    translate t false x = t.rows.lookup x := by
  simp [translate, h, guard]

/-- On a conflict-free table, inverse `translate` is exact `(rows.map Prod.swap).lookup`. -/
theorem translate_inverse_of_no_conflict (t : Table) (x : Nat)
    (h : conflict t.field t.rows = none) :
    translate t true x = (t.rows.map Prod.swap).lookup x := by
  simp [translate, h, guard]

/-- An empty table translates no identifier in either direction. -/
theorem translate_empty_none (f : Field) (inv : Bool) (x : Nat) :
    translate ⟨f, [], []⟩ inv x = none := by
  cases inv <;> simp [translate, Table.rows, conflict, tableFaults, guard]

/-- A singleton direct table with a valid wire-domain entry maps `x` to `some x` both ways. -/
theorem translate_single_direct_some (f : Field) (inv : Bool) (x : Nat)
    (hs : sourceDomain f x = true) (hw : wireDomain f x = true) :
    translate ⟨f, [x], []⟩ inv x = some x := by
  have he : ([x] : List Nat).eraseDups = [x] := rfl
  cases inv <;> simp [translate, Table.rows, he, conflict, tableFaults, hs, hw, guard]

-- 3. Contract.reuse

/-- Express answer affinity always selects `.association`, overriding `c.boundary`. -/
theorem contract_reuse_of_affinity (c : Contract) (h : c.affinity = true) :
    Contract.reuse c = .association := by
  simp [Contract.reuse, h]

/-- Without answer affinity, `Contract.reuse` returns `c.boundary` unchanged. -/
theorem contract_reuse_of_no_affinity (c : Contract) (h : c.affinity = false) :
    Contract.reuse c = c.boundary := by
  simp [Contract.reuse, h]

/-- `Contract.reuse` is `.missing` if and only if affinity is false and `c.boundary = .missing`. -/
theorem contract_reuse_eq_missing_iff (c : Contract) :
    Contract.reuse c = .missing ↔ c.affinity = false ∧ c.boundary = .missing := by
  cases h : c.affinity <;> simp [Contract.reuse, h]

/-- `Contract.reuse` is `.association` iff affinity holds or `c.boundary = .association`. -/
theorem contract_reuse_eq_association_iff (c : Contract) :
    Contract.reuse c = .association ↔ c.affinity = true ∨ c.boundary = .association := by
  cases h : c.affinity <;> simp [Contract.reuse, h]

-- 4. Contract.selectedEndpoints

/-- Unmapped Publish sink authorities return `none` from `Contract.selectedEndpoints`. -/
theorem selectedEndpoints_none_of_missing (c : Contract) (auth : String)
    (h : c.publishEndpoints.lookup auth = none) :
    Contract.selectedEndpoints c auth = none := by
  simp [Contract.selectedEndpoints, h]

/-- A Publish authority mapped to an empty endpoint list returns `none`. -/
theorem selectedEndpoints_none_of_empty (c : Contract) (auth : String)
    (h : c.publishEndpoints.lookup auth = some []) :
    Contract.selectedEndpoints c auth = none := by
  simp [Contract.selectedEndpoints, h]

/-- A Publish authority mapped to a non-empty endpoint list returns that list. -/
theorem selectedEndpoints_some_of_nonempty (c : Contract) (auth : String)
    (e : Endpoint) (es : List Endpoint) (h : c.publishEndpoints.lookup auth = some (e :: es)) :
    Contract.selectedEndpoints c auth = some (e :: es) := by
  simp [Contract.selectedEndpoints, h]

/-- Exact characterization of `Contract.selectedEndpoints` returning `some eps`. -/
theorem selectedEndpoints_eq_some_iff (c : Contract) (auth : String) (eps : List Endpoint) :
    Contract.selectedEndpoints c auth = some eps ↔
      c.publishEndpoints.lookup auth = some eps ∧ eps ≠ [] := by
  cases h : c.publishEndpoints.lookup auth with
  | none => simp [Contract.selectedEndpoints, h]
  | some xs =>
    cases xs with
    | nil => simp [Contract.selectedEndpoints, h]
    | cons e es =>
      simp only [Contract.selectedEndpoints, h, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq]
      constructor
      · intro heq; exact ⟨heq, heq ▸ List.cons_ne_nil e es⟩
      · exact And.left

-- 5. deployed

/-- For `.service` without an exception entry, `deployed` prepends `c.address.service`. -/
theorem deployed_service_no_exc (c : Contract) (t : Table) (hf : t.field = .service)
    (he : t.exceptions.lookup c.address.service = none) :
    deployed c t = { t with direct := c.address.service :: t.direct } := by
  simp [deployed, hf, he]

/-- For `.service` with an explicit exception entry, `deployed` leaves `t` unchanged. -/
theorem deployed_service_with_exc (c : Contract) (t : Table) (y : Nat) (hf : t.field = .service)
    (he : t.exceptions.lookup c.address.service = some y) :
    deployed c t = t := by
  simp [deployed, hf, he]

/-- For `.instanceId` without an exception entry, `deployed` prepends `c.address.instanceId`. -/
theorem deployed_instanceId_no_exc (c : Contract) (t : Table) (hf : t.field = .instanceId)
    (he : t.exceptions.lookup c.address.instanceId = none) :
    deployed c t = { t with direct := c.address.instanceId :: t.direct } := by
  simp [deployed, hf, he]

/-- For `.major` without an exception entry, `deployed` prepends `c.address.major`. -/
theorem deployed_major_no_exc (c : Contract) (t : Table) (hf : t.field = .major)
    (he : t.exceptions.lookup c.address.major = none) :
    deployed c t = { t with direct := c.address.major :: t.direct } := by
  simp [deployed, hf, he]

/-- For `.method` on a `.request` contract without an exception, `deployed` prepends `resource`. -/
theorem deployed_method_request_no_exc (c : Contract) (t : Table) (hf : t.field = .method)
    (hk : c.kind = .request) (he : t.exceptions.lookup c.address.resource = none) :
    deployed c t = { t with direct := c.address.resource :: t.direct } := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  simp [deployed, hf, hk, hrr, he]

/-- For `.method` on a non-`.request` contract, `deployed` leaves `t` unchanged. -/
theorem deployed_method_nonrequest (c : Contract) (t : Table) (hf : t.field = .method)
    (hk : c.kind ≠ .request) :
    deployed c t = t := by
  have hneq : (c.kind == .request) = false := by
    cases h : c.kind <;> first | exact absurd h hk | rfl
  simp [deployed, hf, hneq]

/-- For `.event` on a `.request` contract, `deployed` leaves `t` unchanged. -/
theorem deployed_event_request (c : Contract) (t : Table) (hf : t.field = .event)
    (hk : c.kind = .request) :
    deployed c t = t := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  simp [deployed, hf, hk, hrr]

/-- For `.event` on a non-`.request` contract without an exception, `deployed` prepends
`resource`. -/
theorem deployed_event_nonrequest_no_exc (c : Contract) (t : Table) (hf : t.field = .event)
    (hk : c.kind ≠ .request) (he : t.exceptions.lookup c.address.resource = none) :
    deployed c t = { t with direct := c.address.resource :: t.direct } := by
  have hneq : (c.kind == .request) = false := by
    cases h : c.kind <;> first | exact absurd h hk | rfl
  simp [deployed, hf, hneq, he]

/-- `deployed` always preserves `t.field` and `t.exceptions`. -/
theorem deployed_preserves_field_and_exceptions (c : Contract) (t : Table) :
    (deployed c t).field = t.field ∧ (deployed c t).exceptions = t.exceptions := by
  unfold deployed
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

-- 6. mapped

/-- Without a table for `f`, `mapped` is identity on `wireDomain f`. -/
theorem mapped_no_table_valid (c : Contract) (f : Field) (x : Nat)
    (ht : c.tables.find? (·.field == f) = none) (hw : wireDomain f x = true) :
    mapped c f x = some x := by
  simp [mapped, ht, Option.guard, hw]

/-- Without a table for `f`, `mapped` rejects every identifier outside `wireDomain f`. -/
theorem mapped_no_table_invalid (c : Contract) (f : Field) (x : Nat)
    (ht : c.tables.find? (·.field == f) = none) (hw : wireDomain f x = false) :
    mapped c f x = none := by
  simp [mapped, ht, Option.guard, hw]

/-- With a declared table `t` for `f`, `mapped` delegates to `translate (deployed c t) false`. -/
theorem mapped_with_table (c : Contract) (f : Field) (x : Nat) (t : Table)
    (ht : c.tables.find? (·.field == f) = some t) :
    mapped c f x = translate (deployed c t) false x := by
  simp [mapped, ht]

/-- Exact reserved-service boundary without a table: `0` and `0xFFFE` are rejected while `1` and
`0xFFFD` map to themselves. -/
theorem mapped_no_table_service_boundaries (c : Contract)
    (ht : c.tables.find? (·.field == .service) = none) :
    mapped c .service 0 = none ∧ mapped c .service 1 = some 1 ∧
      mapped c .service 0xFFFD = some 0xFFFD ∧ mapped c .service 0xFFFE = none := by
  simp [mapped, ht, Option.guard, wireDomain, sourceDomain]

-- 7. tableError

/-- An empty table list has no setup error. -/
theorem tableError_nil : tableError [] = none := rfl

/-- A table with a single fault yields `some (.table t.field x y)`. -/
theorem tableError_single_fault (t : Table) (ts : List Table) (x : Nat × Nat)
    (y : Option (Nat × Nat)) (h : tableFaults t.field t.rows = [(x, y)]) :
    tableError (t :: ts) = some (.table t.field x y) := by
  simp [tableError, h]

/-- A table with two or more faults preserves all of them in `some (.tableFaults ...)`. -/
theorem tableError_multi_faults (t : Table) (ts : List Table) (f1 f2 : TableFault)
    (fs : List TableFault) (h : tableFaults t.field t.rows = f1 :: f2 :: fs) :
    tableError (t :: ts) = some (.tableFaults t.field (f1 :: f2 :: fs)) := by
  simp [tableError, h]

/-- A fault-free table whose field recurs in `ts` fails with `some (.duplicateField t.field)`. -/
theorem tableError_duplicateField (t : Table) (ts : List Table)
    (hclean : tableFaults t.field t.rows = []) (hdup : ts.any (·.field == t.field) = true) :
    tableError (t :: ts) = some (.duplicateField t.field) := by
  simp [tableError, hclean, hdup]

/-- A fault-free table with a unique field advances to `tableError ts`. -/
theorem tableError_cons_clean_unique (t : Table) (ts : List Table)
    (hclean : tableFaults t.field t.rows = []) (huniq : ts.any (·.field == t.field) = false) :
    tableError (t :: ts) = tableError ts := by
  simp [tableError, hclean, huniq]

-- 8. promiseError

/-- Unrestricted opaque forwarding always returns `some (.opaque id)`, preempting `endToEnd`. -/
theorem promiseError_opaque (id : RouteId) (endToEnd : Bool) :
    promiseError id true endToEnd = some (.opaque id) := rfl

/-- End-to-end preservation without opaque forwarding returns `some (.promise id)`. -/
theorem promiseError_endToEnd (id : RouteId) :
    promiseError id false true = some (.promise id) := rfl

/-- When neither overpromise flag is set, `promiseError` returns `none`. -/
theorem promiseError_none (id : RouteId) :
    promiseError id false false = none := rfl

/-- Exact characterization of `promiseError` acceptance. -/
theorem promiseError_eq_none_iff (id : RouteId) (op e2e : Bool) :
    promiseError id op e2e = none ↔ op = false ∧ e2e = false := by
  cases op <;> cases e2e <;> simp [promiseError]

-- 9. clientError

/-- An empty client list has no client setup error. -/
theorem clientError_nil : clientError [] = none := rfl

/-- A client with a non-concrete URI fails with `some (.client x)`. -/
theorem clientError_nonconcrete (x : Client) (xs : List Client) (h : x.uri.concrete = false) :
    clientError (x :: xs) = some (.client x) := by
  simp [clientError, h]

/-- A client with a non-zero resource ID fails with `some (.client x)`. -/
theorem clientError_nonzero_resource (x : Client) (xs : List Client) (h : x.uri.resource ≠ 0) :
    clientError (x :: xs) = some (.client x) := by
  simp [clientError, h]

/-- A valid client colliding on ID or URI with a later client `y` fails with
`some (.collision x y)`. -/
theorem clientError_collision (x y : Client) (xs : List Client)
    (hc : x.uri.concrete = true) (hr : x.uri.resource = 0)
    (hf : xs.find? (fun z => x.id == z.id || x.uri == z.uri) = some y) :
    clientError (x :: xs) = some (.collision x y) := by
  simp [clientError, hc, hr, hf]

/-- A valid, collision-free head client advances to `clientError xs`. -/
theorem clientError_cons_clean (x : Client) (xs : List Client)
    (hc : x.uri.concrete = true) (hr : x.uri.resource = 0)
    (hf : xs.find? (fun z => x.id == z.id || x.uri == z.uri) = none) :
    clientError (x :: xs) = clientError xs := by
  simp [clientError, hc, hr, hf]

-- 10. checkContract (pins every reachable SetupError arm & exact boundaries)

/-- Table faults take highest precedence in `checkContract`. -/
theorem checkContract_tableError (c : Contract) (op e2e : Bool) (e : SetupError)
    (h : tableError (c.tables.map (deployed c)) = some e) :
    checkContract c op e2e = some e := by
  simp [checkContract, h]

/-- Client errors take second precedence in `checkContract`. -/
theorem checkContract_clientError (c : Contract) (op e2e : Bool) (e : SetupError)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = some e) :
    checkContract c op e2e = some e := by
  simp [checkContract, ht, hc]

/-- An unmappable wire image fails `checkContract` with `some (.address c.address)`. -/
theorem checkContract_address_of_no_image (c : Contract) (op e2e : Bool)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = none)
    (hi : image c = none) :
    checkContract c op e2e = some (.address c.address) := by
  simp [checkContract, ht, hc, hi]

/-- A `.request` contract with missing reuse boundary fails with `some (.boundary c.address)`. -/
theorem checkContract_boundary_missing (c : Contract) (op e2e : Bool) (img : Image)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = none)
    (hi : image c = some img) (hpub : (c.publishEndpoints.map Prod.fst).Nodup)
    (hk : c.kind = .request) (haff : c.affinity = false) (hb : c.boundary = .missing) :
    checkContract c op e2e = some (.boundary c.address) := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  have hrn : (UMessageType.request == UMessageType.notification) = false := rfl
  simp [checkContract, ht, hc, hi, hpub, hk, hrr, hrn, Contract.reuse, haff, hb]

/-- Express affinity paired with a non-missing, non-association boundary fails with
`some (.boundaryConflict c.address)`. -/
theorem checkContract_boundaryConflict (c : Contract) (op e2e : Bool) (img : Image)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = none)
    (hi : image c = some img) (hpub : (c.publishEndpoints.map Prod.fst).Nodup)
    (hk : c.kind = .request) (haff : c.affinity = true)
    (hbm : c.boundary ≠ .missing) (hba : c.boundary ≠ .association) :
    checkContract c op e2e = some (.boundaryConflict c.address) := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  have hrn : (UMessageType.request == UMessageType.notification) = false := rfl
  simp [checkContract, ht, hc, hi, hpub, hk, hrr, hrn, Contract.reuse, haff, hbm, hba]

/-- Association reuse without answer affinity fails with `some (.affinity c.associationScope)`. -/
theorem checkContract_affinity_missing (c : Contract) (op e2e : Bool) (img : Image)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = none)
    (hi : image c = some img) (hpub : (c.publishEndpoints.map Prod.fst).Nodup)
    (hk : c.kind = .request) (haff : c.affinity = false) (hb : c.boundary = .association) :
    checkContract c op e2e = some (.affinity c.associationScope) := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  have hrn : (UMessageType.request == UMessageType.notification) = false := rfl
  simp [checkContract, ht, hc, hi, hpub, hk, hrr, hrn, Contract.reuse, haff, hb]

/-- Association reuse with affinity on a connectionless stack fails with
`some (.connectionless c.associationScope)`. -/
theorem checkContract_connectionless (c : Contract) (op e2e : Bool) (img : Image)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = none)
    (hi : image c = some img) (hpub : (c.publishEndpoints.map Prod.fst).Nodup)
    (hk : c.kind = .request) (haff : c.affinity = true) (hb : c.boundary = .association)
    (hconn : c.connections = false) :
    checkContract c op e2e = some (.connectionless c.associationScope) := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  have hrn : (UMessageType.request == UMessageType.notification) = false := rfl
  simp [checkContract, ht, hc, hi, hpub, hk, hrr, hrn, Contract.reuse, haff, hb, hconn]

/-- A `.request` contract with zero TTL fails with `some (.slot c.address)`. -/
theorem checkContract_slot_zero_ttl_request (c : Contract) (op e2e : Bool) (img : Image)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = none)
    (hi : image c = some img) (hpub : (c.publishEndpoints.map Prod.fst).Nodup)
    (hk : c.kind = .request) (haff : c.affinity = false) (hb : c.boundary = .cycle)
    (hp : c.priorityOverride = none) (httl : c.ttl = 0) :
    checkContract c op e2e = some (.slot c.address) := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  have hrn : (UMessageType.request == UMessageType.notification) = false := rfl
  have hcs : (UPriority.cs4 == UPriority.unspecified) = false := rfl
  simp [checkContract, ht, hc, hi, hpub, hk, hrr, hrn, Contract.reuse, haff, hb,
    Contract.priority, hp, hcs, httl]

/-- Mapping an inbound interface-specific return code to `.ok` fails with
`some (.status c.address)`. -/
theorem checkContract_status_ok_mapping_rejected (c : Contract) (op e2e : Bool) (img : Image)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = none)
    (hi : image c = some img) (hpub : (c.publishEndpoints.map Prod.fst).Nodup)
    (hk : c.kind = .request) (haff : c.affinity = false) (hb : c.boundary = .cycle)
    (hp : c.priorityOverride = none) (httl1 : 0 < c.ttl) (httl2 : c.ttl < 2^32)
    (hin : c.input.encoding.getD 0 ≤ 65535) (hsuc : c.success.encoding.getD 0 ≤ 65535)
    (hfail : c.failure = none) (hcodes : c.codes = [(32, .ok)]) :
    checkContract c op e2e = some (.status c.address) := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  have hrn : (UMessageType.request == UMessageType.notification) = false := rfl
  have hcs : (UPriority.cs4 == UPriority.unspecified) = false := rfl
  have hcsElig : UPriority.cs4.isRpcEligible = true := rfl
  have hok : (UCode.ok == UCode.ok) = true := rfl
  have hlt1 : ¬(2^32 ≤ c.ttl) := by omega
  have hne0 : c.ttl ≠ 0 := by omega
  have hin' : ¬(65535 < c.input.encoding.getD 0) := by omega
  have hsuc' : ¬(65535 < c.success.encoding.getD 0) := by omega
  simp [checkContract, ht, hc, hi, hpub, hk, hrr, hrn, Contract.reuse, haff, hb,
    Contract.priority, hp, hcs, hcsElig, hlt1, hne0, hin', hsuc', hfail, hcodes, hok]

/-- After all structural checks pass, `checkContract` delegates directly to `promiseError`:
`.opaque`, `.promise`, or `none`. -/
theorem checkContract_reaches_promiseError (c : Contract) (op e2e : Bool) (img : Image)
    (ht : tableError (c.tables.map (deployed c)) = none) (hc : clientError c.clients = none)
    (hi : image c = some img) (hpub : (c.publishEndpoints.map Prod.fst).Nodup)
    (hk : c.kind = .request) (haff : c.affinity = false) (hb : c.boundary = .cycle)
    (hp : c.priorityOverride = none) (httl1 : 0 < c.ttl) (httl2 : c.ttl < 2^32)
    (hin : c.input.encoding.getD 0 ≤ 65535) (hsuc : c.success.encoding.getD 0 ≤ 65535)
    (hfail : c.failure = none) (hexp : c.expiry = none)
    (hcodes : c.codes = []) (hout : c.outboundCodes = []) :
    checkContract c op e2e = promiseError ⟨c.address, 0⟩ op e2e := by
  have hrr : (UMessageType.request == UMessageType.request) = true := rfl
  have hrn : (UMessageType.request == UMessageType.notification) = false := rfl
  have hcs : (UPriority.cs4 == UPriority.unspecified) = false := rfl
  have hcsElig : UPriority.cs4.isRpcEligible = true := rfl
  have hlt1 : ¬(2^32 ≤ c.ttl) := by omega
  have hne0 : c.ttl ≠ 0 := by omega
  have hin' : ¬(65535 < c.input.encoding.getD 0) := by omega
  have hsuc' : ¬(65535 < c.success.encoding.getD 0) := by omega
  simp [checkContract, ht, hc, hi, hpub, hk, hrr, hrn, Contract.reuse, haff, hb,
    Contract.priority, hp, hcs, hcsElig, hlt1, hne0, hin', hsuc', hfail, hexp, hcodes, hout]

-- 11. decodeCode

/-- Fixed stock return codes `0` and `2..10` map deterministically independent of `c.codes`. -/
theorem decodeCode_fixed_table (c : Contract) :
    decodeCode c 0 = .ok ∧ decodeCode c 2 = .notFound ∧
      decodeCode c 3 = .invalidArgument ∧ decodeCode c 4 = .unavailable ∧
      decodeCode c 5 = .internal ∧ decodeCode c 6 = .deadlineExceeded ∧
      decodeCode c 7 = .failedPrecondition ∧ decodeCode c 8 = .failedPrecondition ∧
      decodeCode c 9 = .dataLoss ∧ decodeCode c 10 = .invalidArgument := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `E_NOT_OK` (`1`) looks up `c.codes.lookup 1`, defaulting to `.unknown`. -/
theorem decodeCode_eNotOk (c : Contract) :
    decodeCode c 1 = (c.codes.lookup 1).getD .unknown := by
  simp [decodeCode]

/-- Interface-specific return codes in `[32, 64)` use `c.codes.lookup n`, defaulting to
`.unknown`. -/
theorem decodeCode_interface_specific (c : Contract) (n : UInt8) (hlo : 32 ≤ n) (hhi : n < 64) :
    decodeCode c n = (c.codes.lookup n).getD .unknown := by
  have hge : 32 ≤ n.toNat := hlo
  unfold decodeCode
  split
  all_goals first | (simp at hge) | simp [hlo, hhi]

/-- Unlisted return codes in `[11, 32)` always decode to `.unknown`, ignoring `c.codes`. -/
theorem decodeCode_unlisted_gap (c : Contract) (n : UInt8) (hlo : 11 ≤ n) (hhi : n < 32) :
    decodeCode c n = .unknown := by
  have hge : 11 ≤ n.toNat := hlo
  have hlt : n.toNat < 32 := hhi
  have hne1 : n ≠ 1 := fun h => by subst h; simp at hge
  have hnot32 : ¬(32 ≤ n) := fun h => by
    have : 32 ≤ n.toNat := h
    omega
  unfold decodeCode
  split
  all_goals first | (simp at hge) | simp [hne1, hnot32]

/-- Reserved return codes `n ≥ 64` always decode to `.unknown`, ignoring `c.codes`. -/
theorem decodeCode_unlisted_high (c : Contract) (n : UInt8) (hlo : 64 ≤ n) :
    decodeCode c n = .unknown := by
  have hge : 64 ≤ n.toNat := hlo
  have hne1 : n ≠ 1 := fun h => by subst h; simp at hge
  have hnot64 : ¬(n < 64) := fun h => by
    have : n.toNat < 64 := h
    omega
  unfold decodeCode
  split
  all_goals first | (simp at hge) | simp [hne1, hnot64]

-- 12. answerSlot

/-- Non-answer wire kinds (`≠ 0x80` and `≠ 0x81`) return `none` from `answerSlot`. -/
theorem answerSlot_bad_kind_none (c : Contract) (w : Wire)
    (h1 : w.kind ≠ 0x80) (h2 : w.kind ≠ 0x81) :
    answerSlot c w = none := by
  simp [answerSlot, h1, h2, guard, failure, Alternative.failure]

/-- An `ERROR` (`0x81`) wire with return code `0` is refused (`answerSlot = none`). -/
theorem answerSlot_error_zero_code_none (c : Contract) (w : Wire)
    (hk : w.kind = 0x81) (hc : w.code = 0) :
    answerSlot c w = none := by
  simp [answerSlot, hk, hc, guard, failure, Alternative.failure]

/-- A `RESPONSE` (`0x80`) wire with return code `0` decodes against `c.success`. -/
theorem answerSlot_response_zero_code (c : Contract) (w : Wire)
    (hk : w.kind = 0x80) (hc : w.code = 0) :
    answerSlot c w = (c.success.decode w.body).map (fun p => (c.success.encoding, p)) := by
  cases hd : c.success.decode w.body <;> simp [answerSlot, hk, hc, hd, guard]

/-- A `RESPONSE` (`0x80`) wire with nonzero return code discards its body. -/
theorem answerSlot_response_nonzero_discards_body (c : Contract) (w : Wire)
    (hk : w.kind = 0x80) (hc : w.code ≠ 0) :
    answerSlot c w = some (none, none) := by
  simp [answerSlot, hk, hc, guard]

/-- An `ERROR` (`0x81`) wire with nonzero code and modelled failure slot decodes via that slot. -/
theorem answerSlot_error_nonzero_modelled (c : Contract) (w : Wire) (s : Slot)
    (hk : w.kind = 0x81) (hc : w.code ≠ 0) (hf : c.failure = some s) :
    answerSlot c w = (s.decode w.body).map (fun p => (s.encoding, p)) := by
  cases hd : s.decode w.body <;> simp [answerSlot, hk, hc, hf, hd, guard]

/-- An `ERROR` (`0x81`) wire with nonzero code and no failure slot yields `some (none, none)`. -/
theorem answerSlot_error_nonzero_unmodelled (c : Contract) (w : Wire)
    (hk : w.kind = 0x81) (hc : w.code ≠ 0) (hf : c.failure = none) :
    answerSlot c w = some (none, none) := by
  simp [answerSlot, hk, hc, hf, guard]

-- 13. reverseWire

/-- An unrecognized raw status (`effectiveStatus = none`) has no outbound `reverseWire`. -/
theorem reverseWire_none_of_bad_status (c : Contract) (req : Wire) (m : Message)
    (h : m.effectiveStatus = none) :
    reverseWire c req m = none := by
  simp [reverseWire, h]

/-- A `.ok` answer failing `c.success.accepts` is rejected (`reverseWire = none`). -/
theorem reverseWire_ok_rejected_slot (c : Contract) (req : Wire) (m : Message)
    (hs : m.effectiveStatus = some .ok) (ha : c.success.accepts m = false) :
    reverseWire c req m = none := by
  have hok : (UCode.ok == UCode.ok) = true := rfl
  simp [reverseWire, hs, hok, ha, guard, failure, Alternative.failure]

/-- An accepted `.ok` answer within size limits emits `kind = 0x80`, `code = 0`, and full body. -/
theorem reverseWire_ok_accepted (c : Contract) (req : Wire) (m : Message)
    (hs : m.effectiveStatus = some .ok) (ha : c.success.accepts m = true)
    (hfit : c.segment = true ∨ m.bytes.length ≤ c.maxBody) (hlen : m.bytes.length + 8 < 2^32) :
    reverseWire c req m =
      some { req with body := m.bytes, length := UInt32.ofNat (8 + m.bytes.length),
                      kind := 0x80, code := 0 } := by
  have hok : (UCode.ok == UCode.ok) = true := rfl
  have hne : (UCode.ok != UCode.ok) = false := rfl
  simp [reverseWire, hs, hok, hne, ha, encodeCode, hfit, hlen, guard]

/-- Without segmentation, a `.ok` answer exceeding `c.maxBody` is rejected
(`reverseWire = none`). -/
theorem reverseWire_ok_oversized_unsegmented_none (c : Contract) (req : Wire) (m : Message)
    (hs : m.effectiveStatus = some .ok) (hseg : c.segment = false)
    (hbig : c.maxBody < m.bytes.length) :
    reverseWire c req m = none := by
  have hok : (UCode.ok == UCode.ok) = true := rfl
  have hne : (UCode.ok != UCode.ok) = false := rfl
  have hle : ¬m.bytes.length ≤ c.maxBody := by omega
  cases ha : c.success.accepts m <;>
    simp [reverseWire, hs, hok, hne, ha, hseg, hle, guard, failure, Alternative.failure]

/-- A modelled non-`.ok` error emits `kind = 0x81`, encoded status, and its error body. -/
theorem reverseWire_modelled_error_accepted (c : Contract) (req : Wire) (m : Message)
    (st : UCode) (s : Slot) (hs : m.effectiveStatus = some st) (hne : st ≠ .ok)
    (hf : c.failure = some s) (henc : s.encoding = m.encoding) (ha : s.accepts m = true)
    (hfit : c.segment = true ∨ m.bytes.length ≤ c.maxBody) (hlen : m.bytes.length + 8 < 2^32) :
    reverseWire c req m =
      some { req with body := m.bytes, length := UInt32.ofNat (8 + m.bytes.length),
                      kind := 0x81, code := encodeCode c st } := by
  have hbeq : (st == .ok) = false := by cases st <;> first | exact absurd rfl hne | rfl
  have hbne : (st != .ok) = true := by cases st <;> first | exact absurd rfl hne | rfl
  simp [reverseWire, hs, hbeq, hbne, hf, henc, ha, hfit, hlen, guard]

/-- An unmodelled non-`.ok` error (`c.failure = none`) strips the payload and emits `kind = 0x80`
with `length = 8`. -/
theorem reverseWire_unmodelled_error_strips_body (c : Contract) (req : Wire) (m : Message)
    (st : UCode) (hs : m.effectiveStatus = some st) (hne : st ≠ .ok) (hf : c.failure = none) :
    reverseWire c req m =
      some { req with body := [], length := 8, kind := 0x80, code := encodeCode c st } := by
  have hbeq : (st == .ok) = false := by cases st <;> first | exact absurd rfl hne | rfl
  simp [reverseWire, hs, hbeq, hf, guard]

-- 14. cookie

/-- Without an active TCP association, no wire frame is recognized as a magic cookie. -/
theorem cookie_false_without_association (ctx : Context) (w : Wire) (h : ctx.association = none) :
    cookie ctx w = false := by
  simp [cookie, h]

/-- Exact client-to-server TCP magic cookie is accepted when `fromServer = false`. -/
theorem cookie_client_true (ctx : Context) (a : Nat)
    (hassoc : ctx.association = some a) (hdir : ctx.fromServer = false) :
    cookie ctx ⟨65535, 0, 8, 0xDEAD, 0xBEEF, 1, 1, 1, 0, []⟩ = true := by
  simp [cookie, hassoc, hdir]

/-- Exact server-to-client TCP magic cookie is accepted when `fromServer = true`. -/
theorem cookie_server_true (ctx : Context) (a : Nat)
    (hassoc : ctx.association = some a) (hdir : ctx.fromServer = true) :
    cookie ctx ⟨65535, 0x8000, 8, 0xDEAD, 0xBEEF, 1, 1, 2, 0, []⟩ = true := by
  simp [cookie, hassoc, hdir]

/-- A client-direction magic cookie is rejected when received from the server side. -/
theorem cookie_client_rejected_from_server (ctx : Context) (hdir : ctx.fromServer = true) :
    cookie ctx ⟨65535, 0, 8, 0xDEAD, 0xBEEF, 1, 1, 1, 0, []⟩ = false := by
  simp [cookie, hdir]

/-- A server-direction magic cookie is rejected when received from the client side. -/
theorem cookie_server_rejected_from_client (ctx : Context) (hdir : ctx.fromServer = false) :
    cookie ctx ⟨65535, 0x8000, 8, 0xDEAD, 0xBEEF, 1, 1, 2, 0, []⟩ = false := by
  simp [cookie, hdir]

/-- Any frame with a non-empty payload is rejected by `cookie`. -/
theorem cookie_false_of_nonempty_body (ctx : Context) (w : Wire) (b : UInt8) (bs : Bytes)
    (h : w.body = b :: bs) :
    cookie ctx w = false := by
  simp [cookie, h]

/-- A client-to-server magic cookie is exactly one frame: association present, service
`0xFFFF`, resource `0`, length 8, client `0xDEAD`, session `0xBEEF`, protocol and interface 1,
message type `REQUEST_NO_RETURN` (1), code 0 and no body. Every field is required
for the equivalence. -/
theorem cookie_client_iff (ctx : Context) (w : Wire) (hdir : ctx.fromServer = false) :
    cookie ctx w = true ↔ ctx.association.isSome = true ∧
      w = ⟨65535, 0, 8, 0xDEAD, 0xBEEF, 1, 1, 1, 0, []⟩ := by
  obtain ⟨sv, rs, ln, cl, se, pr, mj, kd, cd, bd⟩ := w
  cases ha : ctx.association <;> simp [cookie, hdir, ha, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, h10⟩, h4⟩, h5⟩, h6⟩, h7⟩, h9⟩, h2, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, h10⟩, h4⟩, h5⟩, h6⟩, h7⟩, h9⟩, h2, h8⟩

/-- A client-direction frame that is exact except for the server-direction resource `0x8000`
is not a cookie. -/
theorem cookie_client_resource_required (ctx : Context) (hdir : ctx.fromServer = false) :
    cookie ctx ⟨65535, 0x8000, 8, 0xDEAD, 0xBEEF, 1, 1, 1, 0, []⟩ = false := by
  simp [cookie, hdir]

/-- A client-direction frame with resource `0` but the server-direction message type is not a
cookie. -/
theorem cookie_client_kind_required (ctx : Context) (hdir : ctx.fromServer = false) :
    cookie ctx ⟨65535, 0, 8, 0xDEAD, 0xBEEF, 1, 1, 2, 0, []⟩ = false := by
  simp [cookie, hdir]

-- 15. declaredLength?

/-- Buffers shorter than 8 bytes have no `declaredLength?`. -/
theorem declaredLength?_none_of_lt_eight (bs : Bytes) (h : bs.length < 8) :
    declaredLength? bs = none := by
  have hge : ¬8 ≤ bs.length := by omega
  simp [declaredLength?, hge]

/-- Buffers of 8 or more bytes expose `some (number bs 4 4)`. -/
theorem declaredLength?_some_of_ge_eight (bs : Bytes) (h : 8 ≤ bs.length) :
    declaredLength? bs = some (number bs 4 4) := by
  simp [declaredLength?, h]

/-- Exact domain characterization of `declaredLength?`. -/
theorem declaredLength?_eq_none_iff (bs : Bytes) :
    declaredLength? bs = none ↔ bs.length < 8 := by
  unfold declaredLength?
  split <;> simp <;> omega

/-- Exact 7-vs-8-byte boundary pair for `declaredLength?`. -/
theorem declaredLength?_boundary_seven_vs_eight (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    declaredLength? [b0, b1, b2, b3, b4, b5, b6] = none ∧
      declaredLength? [b0, b1, b2, b3, b4, b5, b6, b7] =
        some (number [b0, b1, b2, b3, b4, b5, b6, b7] 4 4) := by
  simp [declaredLength?]

-- 16. sdAttribute

/-- Zero matching attempts yield `sdAttribute = none`. -/
theorem sdAttribute_none_of_empty (key : SdKey) (policy : SdSelector)
    (h : policy.attempts.filter (·.key == key) = []) :
    sdAttribute key policy = none := by
  simp [sdAttribute, h]

/-- Exactly one matching attempt yields `sdAttribute = some a`. -/
theorem sdAttribute_some_of_unique (key : SdKey) (policy : SdSelector) (a : SdAttempt)
    (h : policy.attempts.filter (·.key == key) = [a]) :
    sdAttribute key policy = some a := by
  simp [sdAttribute, h]

/-- Two or more matching attempts are ambiguous and yield `sdAttribute = none`. -/
theorem sdAttribute_none_of_ambiguous (key : SdKey) (policy : SdSelector)
    (a b : SdAttempt) (rest : List SdAttempt)
    (h : policy.attempts.filter (·.key == key) = a :: b :: rest) :
    sdAttribute key policy = none := by
  simp [sdAttribute, h]

/-- Exact characterization of unique SD attempt attribution. -/
theorem sdAttribute_eq_some_iff (key : SdKey) (policy : SdSelector) (a : SdAttempt) :
    sdAttribute key policy = some a ↔ policy.attempts.filter (·.key == key) = [a] := by
  unfold sdAttribute
  cases h : policy.attempts.filter (·.key == key) with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp [eq_comm]
    | cons y ys => simp

-- 17. sdLateAckDecision

/-- An unattributed Ack yields no late-Ack stop decision (`none`). -/
theorem sdLateAckDecision_none_of_unattributed (key : SdKey) (policy : SdSelector)
    (h : sdAttribute key policy = none) :
    sdLateAckDecision key policy = none := by
  simp [sdLateAckDecision, h]

/-- An Ack attributed to a still-live (unexpired) attempt yields `none`. -/
theorem sdLateAckDecision_none_of_unexpired (key : SdKey) (policy : SdSelector) (a : SdAttempt)
    (ha : sdAttribute key policy = some a) (hexp : a.expired = false) :
    sdLateAckDecision key policy = none := by
  simp [sdLateAckDecision, ha, hexp, guard, failure, Alternative.failure]

/-- A late Ack for an expired attempt whose target is still used by another active request emits
zero stop entries (`stopsEmitted = 0`). -/
theorem sdLateAckDecision_zero_stops_when_shared (key : SdKey) (policy : SdSelector)
    (a : SdAttempt) (otherReq : Nat) (ha : sdAttribute key policy = some a)
    (hexp : a.expired = true) (hne : otherReq ≠ a.requestId)
    (hact : (otherReq, key.target) ∈ policy.active) :
    sdLateAckDecision key policy = some ⟨a, 0⟩ := by
  have hsh : (policy.active.any fun u => u.1 != a.requestId && u.2 == key.target) = true :=
    List.any_eq_true.mpr ⟨(otherReq, key.target), hact, by simp [hne]⟩
  simp [sdLateAckDecision, ha, hexp, hsh, guard]

/-- A late Ack for an expired attempt whose target has no other active subscriber emits exactly
one stop entry (`stopsEmitted = 1`). -/
theorem sdLateAckDecision_one_stop_when_unshared (key : SdKey) (policy : SdSelector)
    (a : SdAttempt) (ha : sdAttribute key policy = some a) (hexp : a.expired = true)
    (hno : ∀ u ∈ policy.active, u.1 ≠ a.requestId → u.2 ≠ key.target) :
    sdLateAckDecision key policy = some ⟨a, 1⟩ := by
  have hsh : (policy.active.any fun u => u.1 != a.requestId && u.2 == key.target) = false := by
    rw [List.any_eq_false]
    intro u hu
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
    exact hno u hu
  simp [sdLateAckDecision, ha, hexp, hsh, guard]

/-! ### Translator admission guards -/

/-- A denied message is refused before any leg, leaving the service unchanged. -/
theorem deliverChecked_denied (s : Service) (m : Message) (now : Nat)
    (h : Classic.messageDenied s.classic.config m = true) :
    deliverChecked s m now = (.refused, s) := by
  simp [deliverChecked, h]

/-- An invalid message is refused even when fresh, leaving the service unchanged. -/
theorem deliverChecked_invalid (s : Service) (m : Message) (now : Nat) (h : m.valid = false) :
    deliverChecked s m now = (.refused, s) := by
  simp [deliverChecked, h]

/-- An expired message is refused even when valid, leaving the service unchanged. -/
theorem deliverChecked_stale (s : Service) (m : Message) (now : Nat)
    (h : m.fresh now = false) : deliverChecked s m now = (.refused, s) := by
  simp [deliverChecked, h]

/-- A non-request message type is silently counted first. -/
theorem judge_nonrequest_kind (c : Contract) (s : Cache) (ctx : Context) (w : Wire)
    (hk : w.kind ≠ 0) : judge c s ctx w = .silent .unknownType := by
  simp [judge, hk]

/-- A request carrying a return code is silently counted. -/
theorem judge_nonzero_code (c : Contract) (s : Cache) (ctx : Context) (w : Wire)
    (hk : w.kind = 0) (hc : w.code ≠ 0) : judge c s ctx w = .silent .returnCode := by
  simp [judge, hk, hc]

/-- A request with session zero is silently counted. -/
theorem judge_zero_session (c : Contract) (s : Cache) (ctx : Context) (w : Wire)
    (hk : w.kind = 0) (hc : w.code = 0) (hs : w.session = 0) :
    judge c s ctx w = .silent .session := by
  simp [judge, hk, hc, hs]

/-- A request reaching another server endpoint is silent, even for the right service. -/
theorem judge_server_mismatch (c : Contract) (s : Cache) (ctx : Context) (w : Wire)
    (ids : Image) (hk : w.kind = 0) (hc : w.code = 0) (hs : w.session ≠ 0)
    (hd : wireDomain .method w.resource.toNat = true) (hi : image c = some ids)
    (hsrv : c.server ≠ ctx.server) : judge c s ctx w = .silent .service := by
  simp [judge, hk, hc, hs, hd, hi, hsrv]

/-- A request naming another service is silent, even on the right server endpoint. -/
theorem judge_service_mismatch (c : Contract) (s : Cache) (ctx : Context) (w : Wire)
    (ids : Image) (hk : w.kind = 0) (hc : w.code = 0) (hs : w.session ≠ 0)
    (hd : wireDomain .method w.resource.toNat = true) (hi : image c = some ids)
    (hsvc : ids.service ≠ w.service) : judge c s ctx w = .silent .service := by
  simp [judge, hk, hc, hs, hd, hi, hsvc]

/-- With server and service matching, a wrong interface version gets reply code 8. -/
theorem judge_major_mismatch (c : Contract) (s : Cache) (ctx : Context) (w : Wire)
    (ids : Image) (hk : w.kind = 0) (hc : w.code = 0) (hs : w.session ≠ 0)
    (hd : wireDomain .method w.resource.toNat = true) (hi : image c = some ids)
    (hsrv : c.server = ctx.server) (hsvc : ids.service = w.service)
    (hm : ids.major ≠ w.major) : judge c s ctx w = .reply 8 := by
  simp [judge, hk, hc, hs, hd, hi, hsrv, hsvc, hm]

/-- With server, service and version matching, a wrong method gets reply code 3. -/
theorem judge_resource_mismatch (c : Contract) (s : Cache) (ctx : Context) (w : Wire)
    (ids : Image) (hk : w.kind = 0) (hc : w.code = 0) (hs : w.session ≠ 0)
    (hd : wireDomain .method w.resource.toNat = true) (hi : image c = some ids)
    (hsrv : c.server = ctx.server) (hsvc : ids.service = w.service)
    (hm : ids.major = w.major) (hr : ids.resource ≠ w.resource) :
    judge c s ctx w = .reply 3 := by
  simp [judge, hk, hc, hs, hd, hi, hsrv, hsvc, hm, hr]

theorem release_delay (c : Contract) (s : Cache) (k : Key) (start delay now : Nat)
    (saved : (k, start, Boundary.bound delay) ∈ s.releases) (early : now ≤ start + delay) :
    blocked c s k now = true := by
  have hit : s.releases.any (fun (key,t,b) => key == k && excluded b now t) = true :=
    List.any_eq_true.mpr ⟨_, saved, by simp [excluded, early]⟩
  simp [blocked, row6Blocked, hit]

end UPProtocol.Transport.SomeIp

namespace UPProtocol.Transport.SomeIp.Direct

/-- Emitting a frame neither loses nor invents stream bytes. -/
theorem split_conservation (link : Link) (cap : Nat) (bs u tail : Bytes)
    (h : splitUnit link cap bs = .emit u tail) :
    u ++ tail = bs ∧ 16 ≤ u.length ∧ u.length ≤ cap := by
  unfold splitUnit at h
  dsimp only at h
  split at h
  · split at h <;> contradiction
  · split at h
    · contradiction
    · rename_i ok
      simp at ok
      split at h
      · split at h <;> contradiction
      · rename_i enough
        split at h
        · contradiction
        · cases h
          simp only [List.take_append_drop, List.length_take]
          constructor
          · trivial
          · omega

/-- A gap cannot be skipped even when the next range is final. -/
theorem gap_withheld (n : Nat) (p : Part) (ps : List Part) (h : p.start ≠ n) :
    contiguous n (p :: ps) = none := by simp [contiguous, guard, h]

/-- Completion consumes the retained flow. -/
theorem tp_closed (e : Bool) (c : Limits) (n t : Nat) (ctx : Context)
    (w out : Wire) (f : Option Flow) (g : Flow) :
    reassemble e c n t ctx w f ≠ (.dispatch out, some g) := by
  unfold reassemble
  dsimp only
  split <;> try simp
  split <;> try simp
  split <;> try simp
  split <;> simp

/-- The receiver and sender agree on detail, presence and status. -/
theorem failure_inverse (p : SomeIpFailureBodyPolicy) (q w : Wire) (code : UInt8)
    (d : Option Bytes) (h : failureWire p q code d = some w) :
    replyBody p {} w = some (code, d) := by
  simp [failureWire, guard, bind, Option.bind] at h
  split at h <;> simp_all
  split at h <;> simp_all

/-- The reverse instance is fixed by admitted external evidence. -/
theorem instance_unique (t : InstanceTable) (s : Endpoint) (i : Image) (x y : Nat)
    (a : instancePair t s i x) (b : instancePair t s i y) : x = y := by
  simp [instancePair] at a b
  exact Option.some.inj (a.2.symm.trans b.2)

/-- An event cannot be a request or a no-return request. -/
theorem event_only (p : SomeIpEventIdPolicy) (b : Bool) (w : Wire)
    (h : eventEligible p b w) : w.kind = 2 := by
  simp only [eventEligible, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1

private def req : Wire := ⟨1, 2, 8, 3, 4, 1, 1, 0, 0, []⟩
private def ep : Endpoint := ⟨"server", 10⟩
private def context : Context := ⟨ep, ep, none, false⟩
private def caps : Limits := ⟨2, 3, 36, 5⟩
private def first := { req with kind := 32, length := 28, body := [0,0,0,1] ++ List.replicate 16 7 }
private def last (off : UInt8) :=
  { req with kind := 32, length := 16, body := [0,0,0,off,1,2,3,4] }
private def part (w : Wire) := reassemble true caps 0 0 context w none

#guard (reassemble true caps 0 1 context (last 32) (part first).2).1 == .withheld
#guard reassemble true caps 0 1 context first (part first).2 == (.reassemblyFailed, none)
#guard reassemble true caps 0 5 context first (part (last 16)).2 == (.reassemblyFailed, none)
#guard reassemble true caps 0 1 context first (part (last 16)).2 ==
  (.dispatch { req with length := 28, body := List.replicate 16 7 ++ [1,2,3,4] }, none)
#guard (part (last 18)).1 == .reassemblyFailed && (part (last 48)).1 == .reassemblyFailed
#guard (reassemble true caps 0 1 context (last 16) (part (last 32)).2).1 == .reassemblyFailed
#guard (reassemble true caps 0 1 context { first with session := 5 } (part first).2).1 ==
  .reassemblyFailed
#guard (generated req 8).bytes.length == 16 && (generated req 8).length == 8

/-- No stock client attempt can enter preparation or transfer. -/
theorem stock_refusal (d : Deployment) (r : Runtime) (m : Message) (t : InstanceTable)
    (s : Ready) (n : Nat) :
    supports_client_rpc .libvsomeip3 = false ∧
    beginRpc .libvsomeip3 d r m t s n = .error .unimplemented := by
  exact ⟨rfl, rfl⟩

/-- A group acknowledgment alone cannot make an unavailable service ready. -/
theorem readiness (s : Ready) (target : SdTarget) :
    UPProtocol.Transport.SomeIp.Direct.readyFor s target true = true ↔
    s.registered = true ∧ (target.peer,target.service,target.instanceId,target.major) ∈
      s.available ∧ target ∈ s.groups := by
  simp [UPProtocol.Transport.SomeIp.Direct.readyFor, and_assoc]

/-- A live selector collision refuses allocation without overwriting its owner. -/
theorem selector_busy (s : History) (a : SdAttempt) (t now untilMs cap id : Nat)
    (h : (a,t) ∈ s.rows) (valid : now ≤ t) :
    subscribeAt s now untilMs cap id a.key = none := by
  have x : ((s.rows.filter (fun r => now ≤ r.2)).any (·.1.key == a.key)) = true :=
    List.any_eq_true.mpr ⟨(a,t), by simp [h, valid], by simp⟩
  simp [subscribeAt, compactSelectors, x]

/-- A duplicate cannot produce a second stop or a second activation. -/
theorem ack_once (s : History) (now : Nat) (xs ys : List (Nat × SdTarget)) (k : SdKey) :
    let a := (UPProtocol.Transport.SomeIp.Direct.acceptSdAck s now xs k).1
    UPProtocol.Transport.SomeIp.Direct.acceptSdAck a now ys k = (a, none, none) := by
  have same (z : History) (us : List (Nat × SdTarget)) :
      sdAttribute k ⟨(z.rows.filter (fun a => now ≤ a.2)).map Prod.fst,us⟩ =
        sdAttribute k ⟨(z.rows.filter (fun a => now ≤ a.2)).map Prod.fst,xs⟩ := rfl
  generalize h : UPProtocol.Transport.SomeIp.Direct.acceptSdAck s now xs k = z
  simp only [UPProtocol.Transport.SomeIp.Direct.acceptSdAck] at h
  split at h
  · subst z
    simp_all [UPProtocol.Transport.SomeIp.Direct.acceptSdAck, same s ys]
  · split at h
    · subst z
      simp_all [UPProtocol.Transport.SomeIp.Direct.acceptSdAck, same s ys]
    · split at h <;> subst z <;>
        simp_all [UPProtocol.Transport.SomeIp.Direct.acceptSdAck, same s ys]

private def sd : SdTarget := ⟨method.server, 3, 1, 1, 42⟩
private def key : SdKey := ⟨sd, 15⟩
private def online : Ready := ⟨true, [(method.server,3,1,1)], []⟩
private def table : InstanceTable := ⟨method.server,3,[(1,1)]⟩
private def scope1 : Scope := ⟨17,method.server,none⟩
private def quarantine : Cache := { releases := [(.outgoing scope1 1, 995, .bound 5)] }

#guard match beginRpc .direct (rpc 4 quarantine) (runtime 1000) request table online 4 with
  | .error .resourceExhausted => true
  | _ => false
private def fastReply : Sum UCode (UInt16 × UInt16 × Bool) :=
  match beginRpc .direct (rpc 4 quarantine) (runtime 1001) request table online 4 with
  | .ok (w,s) => .inr (w.session, w.client, (find s (.outgoing scope1 1)).any
      (fun e => matchable e 1001 && e.draft.wire == w))
  | .error why => .inl why

#guard fastReply == .inr (1,17,true)

/-- Short UDP and over-budget lengths cannot cause any dispatch. -/
theorem framing_first (link : Link) (cap : Nat) (bs : Bytes) (ctx : Context) (sd : SdStack)
    (tp : Bool) (lim : Limits) (n now : Nat) (f : Option Flow)
    (h : splitUnit link cap bs = .reject) :
    ingestOne link cap bs ctx sd tp lim n now f = (.bad, []) := by simp [ingestOne, h]

/-- Duplicate exclusion runs before any UUID allocation. -/
theorem duplicate_before_mint (c : Contract) (s : Cache) (r : Runtime) (w : Wire)
    (out : Transfer) (x : Client) (body : Option Bytes) (k : Received)
    (h : judge c s r.ctx w = .reserve x body k) (b : blocked c s (.incoming k) r.now) :
    (serverStep c s r w out).next = s.next := by
  have hjudge : judge c (compactReleases s r.now) r.ctx w = .reserve x body k := h
  have hunlost : k.connection.all (!s.lost.contains ·) = true := by
    unfold judge at h
    generalize hkv : (⟨r.ctx.remote, r.ctx.server, w.client, w.session,
      if c.reuse == .association then r.ctx.association else none⟩ : Received) = kv at h
    cases h1 : (w.kind != 0) with
    | true => simp [h1] at h
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : (w.code != 0) with
      | true => simp [h2] at h
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : (w.session == 0) with
        | true => simp [h3] at h
        | false =>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          cases h4 : (!wireDomain .method w.resource.toNat) with
          | true => simp [h4] at h
          | false =>
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
            cases himg : image c with
            | none => simp [himg] at h
            | some ids =>
              simp only [himg] at h
              cases h5 : (c.server != r.ctx.server || ids.service != w.service) with
              | true => simp [h5] at h
              | false =>
                simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
                cases h6 : (ids.major != w.major) with
                | true => simp [h6] at h
                | false =>
                  simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
                  cases h7 : (c.kind != .request || ids.resource != w.resource) with
                  | true => simp [h7] at h
                  | false =>
                    simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                    cases hassoc : (c.reuse == .association && r.ctx.association.isNone) with
                    | true => simp [hassoc] at h
                    | false =>
                      simp only [hassoc, Bool.false_eq_true, ↓reduceIte] at h
                      cases hcl : c.clients.find? (fun x => x.id == w.client && x.remote == r.ctx.remote) with
                      | none => simp [hcl] at h
                      | some cx =>
                        cases hbd : c.input.decode w.body with
                        | none => simp [hcl, hbd] at h
                        | some bd =>
                          simp only [hcl, hbd] at h
                          cases hrep : (kv.connection.any s.lost.contains ||
                              s.pending.any (·.key == .incoming kv) || (find s (.incoming kv)).isSome)
                          case true => simp [hrep] at h
                          case false =>
                            simp only [hrep, Bool.false_eq_true, ↓reduceIte] at h
                            cases hfull : full s
                            case true => simp [hfull] at h
                            case false =>
                              simp only [hfull, Bool.false_eq_true, ↓reduceIte] at h
                              cases h
                              cases hc : k.connection with
                              | none => rfl
                              | some n =>
                                simp only [hc, Option.any_some, Bool.or_eq_false_iff] at hrep
                                simp only [Option.all_some, hrep.1.1, Bool.not_false]
  have hblk : blocked c (compactReleases s r.now) (.incoming k) r.now = true := by
    have hrel :
        (compactReleases s r.now).releases.any
          (fun (key, t, bnd) => key == .incoming k && excluded bnd r.now t) =
        s.releases.any (fun (key, t, bnd) => key == .incoming k && excluded bnd r.now t) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Prod.exists, compactReleases, List.mem_filter]
      constructor
      · rintro ⟨key, t, bnd, ⟨hm, _⟩, hh⟩; exact ⟨key, t, bnd, hm, hh⟩
      · rintro ⟨key, t, bnd, hm, hh⟩
        obtain ⟨rfl, hex⟩ := by simpa using hh
        refine ⟨.incoming k, t, bnd, ⟨hm, ?_⟩, hh⟩
        cases hc : k.connection with
        | none => simp [releaseActive, hex, hc]
        | some n =>
          have hnf : n ∉ s.lost := by simpa [hc] using hunlost
          simp [releaseActive, hex, hc, hnf]
    have hr6 : row6Blocked c (compactReleases s r.now) (.incoming k) r.now =
        row6Blocked c s (.incoming k) r.now := by
      rw [row6Blocked, row6Blocked, hrel]; rfl
    have hres : reserved (compactReleases s r.now) (.incoming k) = reserved s (.incoming k) := rfl
    rw [blocked, hr6, hres]
    exact b
  unfold serverStep
  dsimp only
  split
  · rfl
  · rw [hjudge]
    dsimp only
    split
    · rfl
    · rfl

/-- Unauthorized TP or an oversized plain body can never populate an empty pending
cache, even when called directly. Activation at any tenure leaves the cache unchanged. -/
theorem server_frame (c : Contract) (s : Cache) (r : Runtime) (w : Wire) (out : Transfer)
    (seg : Bool) (id : Nat) (empty : s.pending = []) (bad : frameAllowed c w seg = false) :
    let z := serverStep c s r w out seg
    z.pending = [] ∧ z.next = s.next ∧ activate z id = z ∧ byTenure z id = byTenure s id := by
  have same : let z := serverStep c s r w out seg
              z.pending = [] ∧ z.next = s.next ∧ z.journal = s.journal := by
    unfold serverStep
    dsimp only
    split
    · exact ⟨empty, rfl, rfl⟩
    · split
      · simp only [bad, Bool.not_false, ↓reduceIte]
        exact ⟨empty, rfl, rfl⟩
      · unfold offerGenerated
        split <;> exact ⟨empty, rfl, rfl⟩
      · exact ⟨empty, rfl, rfl⟩
  exact ⟨same.1,same.2.1,by simp [activate,same.1],by simp [byTenure,same.2.2]⟩

/-- Mutation of the protocol version invalidates every role. -/
theorem protocol_before_role (d : Deployment) (t : InstanceTable) (r : Runtime) (s : Ready)
    (p : SomeIpEventIdPolicy) (g : UInt16) (u : Option Uri) (w : Wire) (o : Transfer)
    (seg : Bool) (h : w.protocol ≠ 1) : dispatchUnit d t r s p g u w seg o = none := by
  simp [dispatchUnit, guard, h]

/-- A candidate request cannot reserve a tenure under unauthorized framing. -/
theorem request_frame (d : Deployment) (t : InstanceTable) (r : Runtime) (s : Ready)
    (p : SomeIpEventIdPolicy) (g : UInt16) (u : Option Uri) (w : Wire) (o : Transfer)
    (seg : Bool) (req : w.kind = 0) (x : Client) (body : Option Bytes) (k : Received)
    (eligible : judge d.contract d.service.cache r.ctx w = .reserve x body k)
    (bad : frameAllowed d.contract w seg = false) :
    dispatchUnit d t r s p g u w seg o = none := by
  simp [dispatchUnit,guard,req,requestAllowed,eligible,bad]

/-- Both positive cases preserve a reservation candidate, and earlier ordered
refusals remain the server's responsibility. -/
theorem request_framing_order (c : Contract) (b : Cache) (r : Runtime) (w : Wire) (tp : Bool)
    (ok : frameAllowed c w tp ∨ ∀ x body k, judge c b r.ctx w ≠ .reserve x body k) :
    requestAllowed c b r w tp = true := by
  unfold requestAllowed
  split
  · next x body k h => exact ok.resolve_right fun refuse => refuse x body k h
  · rfl

/-- A response cannot claim its pending call under unauthorized framing. -/
theorem answer_frame (d : Deployment) (t : InstanceTable) (r : Runtime) (s : Ready)
    (p : SomeIpEventIdPolicy) (g : UInt16) (u : Option Uri) (w : Wire) (o : Transfer)
    (seg : Bool) (req : w.kind ≠ 0) (evt : w.kind ≠ 2)
    (bad : frameAllowed d.contract w seg = false) :
    dispatchUnit d t r s p g u w seg o = none := by
  simp [dispatchUnit,guard,req,evt,bad]

/-- Both RPC roles use the same exact TP and plain deployment limits. -/
theorem framing_iff (c : Contract) (w : Wire) :
    (frameAllowed c w true ↔ c.segment) ∧
    (frameAllowed c w false ↔ w.body.length ≤ c.maxBody) := by simp [frameAllowed]

/-- Retained payloads prevent reuse even after closure begins. -/
theorem callback_barrier (s : Callbacks) (gen id n cap : Nat) (x : Option (Bytes × Nat))
    (old : gen ≠ s.generation) (held : s.pinned ≠ []) :
    callbackStep s gen id n cap x = none ∧ UPProtocol.Transport.SomeIp.Direct.recycle s = none := by
  simp [callbackStep, guard, old, UPProtocol.Transport.SomeIp.Direct.recycle, held]

private def testSD : SdStack := ⟨fun _ => false, fun _ => none⟩
private def input (bs : Bytes) := ingestOne .tcp 32 bs context testSD false caps 0 0 none
#guard (input []).1 == .need
#guard (input (answerBytes 1 ++ req.bytes)).2 == req.bytes
#guard (input [255,255,129,0]).1 == .need
#guard (input { req with service := 65535, resource := 0x8100 }.bytes).1 == .bad
#guard (input { req with protocol := 2 }.bytes).1 == .bad
private def incoming : Wire := ⟨3,7,8,17,1,1,1,0,0,[]⟩
private def seen : Cache := { releases := [(.incoming
  ⟨(runtime 0).ctx.remote,method.server,17,1,none⟩,995,.bound 5)] }
#guard (serverStep method seen (runtime 1000) incoming .accepted).next == seen.next
#guard (serverStep method seen (runtime 1001) incoming .accepted).next == seen.next + 1
#guard judge method {} (runtime 0).ctx { incoming with major := 2, resource := 8 } == .reply 8
#guard judge method {} (runtime 0).ctx { incoming with resource := 8 } == .reply 3
#guard judge method {} (runtime 0).ctx { incoming with kind := 1 } == .silent .unknownType
#guard (dispatchUnit (rpc 1) table (runtime 1000) online .canonical 0 none incoming
  false .accepted).map (·.cache.next) == some 1
#guard callbackStep ⟨3,false,[]⟩ 3 1 4 2 (some ([1],2)) == none
#guard recycle ⟨3,true,[(1,[1])]⟩ == none && recycle ⟨3,true,[]⟩ == some ⟨4,false,[]⟩

/-- A full fragment ledger rejects even a valid final fragment before storage. -/
theorem tp_limit (c : Limits) (xs : List Part) (w : Wire) (full : c.fragments ≤ xs.length) :
    insertPart c xs w = none := by
  simp [insertPart, guard, Nat.not_lt.mpr full]

/-- Expiry does not immediately return a counter. -/
theorem timeout_capacity (s : History) (n : Nat) :
    (timeoutAttempt s n).rows.length = s.rows.length := by
  unfold timeoutAttempt
  split <;> simp

/-- Resolution also fences delayed timers after a selector was reclaimed. -/
theorem resolved_timeout (s : History) (n : Nat) (done : n ∈ s.resolved) :
    timeoutAttempt s n = s := by simp [timeoutAttempt,done]

/-- Wire order cannot cause the same late action twice. -/
theorem duplicate_action (s : History) (t : Nat) (xs : List (Nat × SdTarget)) (k : SdKey) :
    (handleAcks s t xs [.ack k,.ack k]).2 =
      [(acceptSdAck s t (s.users ++ xs) k).2,(none,none)] := by
  simp only [handleAcks, ack_once]

/-- Missing reverse attribution or any preflight error cannot be substituted by a syntactically
valid response. `issueFailure` refuses whenever `reversePreflight` does, agrees on Rows 1–4,
and enforces Row 4 (`OutOfRange`) ahead of Row 5 (`DeadlineExceeded`) and Row 7 (`Unavailable`). -/
theorem no_request_no_failure (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (u : UCode) (h : reversePreflight c s r m = .error u) :
    (UPProtocol.Transport.SomeIp.Direct.issueFailure c s r m).isOk = false ∧
      (u ≠ .deadlineExceeded → u ≠ .unavailable →
        UPProtocol.Transport.SomeIp.Direct.issueFailure c s r m = .error u) := by
  unfold reversePreflight at h
  unfold UPProtocol.Transport.SomeIp.Direct.issueFailure
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h ⊢
  cases h1 : (!m.valid || m.kind != .response) with
  | true => simp [h1] at h ⊢; subst h; exact ⟨rfl, fun _ _ => rfl⟩
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h2 : forbidden r m with
    | true => simp [h2] at h ⊢; subst h; exact ⟨rfl, fun _ _ => rfl⟩
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hsel : selected s m r.now with
      | none => simp [hsel] at h ⊢; subst h; exact ⟨rfl, fun _ _ => rfl⟩
      | some e =>
        simp only [hsel] at h ⊢
        cases h3 : (e.draft.request.sink != some m.source || m.sink != some e.draft.request.source) with
        | true => simp [h3] at h ⊢; subst h; exact ⟨rfl, fun _ _ => rfl⟩
        | false =>
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases h4a : (e.draft.contract != c || e.draft.contract.address != m.source ||
              e.draft.contract.server != r.ctx.server) with
          | true => simp [h4a] at h ⊢; subst h; exact ⟨rfl, fun _ _ => rfl⟩
          | false =>
            simp only [h4a, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases h4t : (!e.draft.contract.lossDeclared && m.trace.isSome) with
            | true =>
              simp only [h4t, ↓reduceIte, Except.error.injEq] at h
              subst h
              cases hst : m.effectiveStatus with
              | none => exact ⟨rfl, fun _ _ => rfl⟩
              | some st =>
                simp only [Bool.or_true, ↓reduceIte]
                exact ⟨rfl, fun _ _ => trivial⟩
            | false =>
              simp only [h4t, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hw : reverseWire e.draft.contract e.draft.wire m with
              | none =>
                rw [hw] at h
                cases h
                cases hst : m.effectiveStatus with
                | none => exact ⟨rfl, fun _ _ => rfl⟩
                | some st =>
                  cases hok : (st == .ok) with
                  | true =>
                    simp only [hok, ↓reduceIte]
                    exact ⟨rfl, fun _ _ => trivial⟩
                  | false =>
                    simp only [hok, Bool.false_eq_true, ↓reduceIte]
                    cases hbp : (m.encoding.isNone && m.payload.isNone && e.draft.contract.failure.isSome)
                    · cases henc : (m.encoding != e.draft.contract.failure.bind Slot.encoding)
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        exact ⟨rfl, fun _ _ => trivial⟩
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        exact ⟨rfl, fun _ _ => trivial⟩
                    · simp only [↓reduceIte]
                      exact ⟨rfl, fun _ _ => trivial⟩
              | some w =>
                rw [hw] at h
                cases hst : m.effectiveStatus with
                | none =>
                  cases hf : (!m.fresh r.now) with
                  | true => simp [hf] at h; subst h; exact ⟨rfl, fun hd _ => absurd rfl hd⟩
                  | false =>
                    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
                    cases ha : reverseClientAbsent s r e with
                    | true => simp [ha] at h; subst h; exact ⟨rfl, fun _ hu => absurd rfl hu⟩
                    | false => simp [ha] at h
                | some st =>
                  cases hok : (st == .ok) with
                  | true =>
                    simp only [hok, ↓reduceIte]
                    cases hf : (!m.fresh r.now) with
                    | true => simp [hf] at h; subst h; exact ⟨rfl, fun hd _ => absurd rfl hd⟩
                    | false =>
                      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
                      cases ha : reverseClientAbsent s r e with
                      | true => simp [ha] at h; subst h; exact ⟨rfl, fun _ hu => absurd rfl hu⟩
                      | false => simp [ha] at h
                  | false =>
                    simp only [hok, Bool.false_eq_true, ↓reduceIte]
                    split
                    · cases hf : (!m.fresh r.now) with
                      | true => simp [hf] at h; subst h; exact ⟨rfl, fun hd _ => absurd rfl hd⟩
                      | false =>
                        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
                        cases ha : reverseClientAbsent s r e with
                        | true => simp [ha] at h; subst h; exact ⟨rfl, fun _ hu => absurd rfl hu⟩
                        | false => simp [ha] at h
                    · cases hf : (!m.fresh r.now) with
                      | true =>
                        simp [hf] at h ⊢; subst h; exact ⟨rfl, fun hd _ => absurd rfl hd⟩
                      | false =>
                        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        cases ha : reverseClientAbsent s r e with
                        | true =>
                          simp [ha] at h ⊢; subst h; exact ⟨rfl, fun _ hu => absurd rfl hu⟩
                        | false => simp [ha] at h

/-- Every event output inherits exactly the transfer context and allocated SessionID. -/
theorem issue_event_policy (c : Contract) (s : Cache) (r : Runtime) (m : Message)
    (xs : List Uri) (t : InstanceTable) (p : SomeIpEventIdPolicy) (a : Ready) (g : UInt16)
    (w : Wire) (d : DeliveryContext) (next : Cache)
    (h : issueEvent c s r m xs t p a g = .ok (w,d,next)) :
    eventEligible p (c.eventSessions || m.bytes.length > c.maxBody) w = true := by
  unfold UPProtocol.Transport.SomeIp.Direct.issueEvent at h
  simp only [bind, Except.bind, pure, Except.pure, throw] at h
  repeat' first | contradiction | split at h
  simp_all

/-- Every internally active user comes from a complete original request. -/
theorem user_complete (s : History) (id : Nat) (t : SdTarget) (mem : (id,t) ∈ s.users) :
    ∀ a ∈ s.members, a.requestId = id → a.expired = false ∧ a.attemptId ∈ s.resolved := by
  simp [History.users] at mem
  obtain ⟨b,⟨_,done⟩,rfl,_⟩ := mem
  intro a ha eq
  unfold History.complete at done
  have h := List.all_eq_true.mp done a ha
  simpa [eq] using h

/-- The actual batch head always consults the aggregate, regardless of compaction. -/
theorem batch_users (s : History) (now : Nat) (active : List (Nat × SdTarget)) (k : SdKey)
    (xs : List SdObservation) :
    let users := s.users ++ active
    (handleAcks s now active (.ack k :: xs)).2.head? = some (acceptSdAck s now users k).2 ∧
    ∀ x ∈ users, x ∉ active → ∀ a ∈ s.members, a.requestId = x.1 →
      a.expired = false ∧ a.attemptId ∈ s.resolved := by
  refine ⟨rfl,?_⟩
  rintro ⟨id,t⟩ h ext
  exact user_complete s id t ((List.mem_append.mp h).resolve_right ext)

/-- Reclaiming the short-lived selector cannot discard its recorded result while a
sibling remains attributable, even if the selector is immediately reassigned. -/
theorem subscribe_retains (s z : History) (now deadline cap id : Nat) (k : SdKey)
    (ok : subscribeAt s now deadline cap id k = some z) (a b : SdAttempt) (ta tb : Nat)
    (ha : (a,ta) ∈ s.rows) (hb : (b,tb) ∈ s.rows) (same : b.requestId = a.requestId)
    (early : ta < now) (live : now ≤ tb) :
    a ∈ z.retired ∧ (a.attemptId ∈ z.resolved ↔ a.attemptId ∈ s.resolved) := by
  simp only [subscribeAt] at ok
  split at ok
  · contradiction
  obtain rfl := Option.some.inj ok
  have kept : a ∈ (compactSelectors s now).retired := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨(a,ta),?_,rfl⟩),
      List.any_eq_true.mpr ⟨(b,tb),?_,?_⟩⟩ <;> simp [ha,hb,early,live,same]
  refine ⟨kept,?_⟩
  change a.attemptId ∈ (compactSelectors s now).resolved ↔ _
  refine ⟨fun h => (List.mem_filter.mp h).1,fun h => List.mem_filter.mpr ⟨h,?_⟩⟩
  exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨a,kept,rfl⟩))

/-- Membership includes the early selector even after a second compaction. -/
theorem retained_member (s : History) (a : SdAttempt) (h : a ∈ s.retired) :
    a ∈ s.members := List.mem_append_right _ h

/-- A failed or unresolved member blocks every target in its request, including
when a delayed positive ACK has already paid out a cleanup stop. -/
theorem incomplete_request (s : History) (a : SdAttempt) (t : SdTarget)
    (h : a ∈ s.members) (failed : a.expired ∨ a.attemptId ∉ s.resolved) :
    (a.requestId,t) ∉ s.users := by
  intro user
  obtain ⟨good,done⟩ := user_complete _ _ _ user a h rfl
  simp [good,done] at failed

/-- Splitting an ordered batch cannot change attribution, stops or activation. -/
theorem batch_append (s : History) (t : Nat) (active : List (Nat × SdTarget))
    (xs ys : List SdObservation) :
    handleAcks s t active (xs ++ ys) =
      let first := handleAcks s t active xs
      let rest := handleAcks first.1 t active ys
      (rest.1,first.2 ++ rest.2) := by
  induction xs generalizing s with
  | nil => simp [handleAcks]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,handleAcks]
    · simp [ih]
    · split <;> simp [ih]
    · exact ih s

private def sibling : SdKey := ⟨{sd with groupId := 43},0⟩
private def staggered : History :=
  ⟨[(⟨1,0,sibling,false⟩,5),(⟨1,1,key,false⟩,10),(⟨2,2,⟨sd,1⟩,true⟩,10)],[],3,[]⟩
#guard
  let done := (handleAcks staggered 5 [] [.ack sibling,.ack key]).1
  let cut := compactSelectors done 6
  timeoutAttempt cut 0 == cut && timeoutAttempt cut 1 == cut
#guard
  let c := {method with input := ⟨some 4,8⟩, maxBody := 3, segment := false}
  let w := {incoming with body := [1,2,3,4], length := 12}
  [false,true].all fun tp => (serverStep c {} (runtime 1000) w .accepted tp).pending.isEmpty

private def mixedAcks (es : List SdObservation) (compact : Bool) := do
  let s := (handleAcks staggered 5 [] es).1
  let z ← if compact then subscribeAt s 6 12 3 3 sibling else some s
  return (handleAcks z 6 [] [.ack key,.ack ⟨sd,1⟩]).2
#guard [true,false].all fun b => mixedAcks [] b == some [(some sd,none),(none,some sd)]
#guard [true,false].all fun b =>
  mixedAcks [.nack sibling] b == some [(some sd,none),(none,some sd)]
#guard [true,false].all fun b =>
  mixedAcks [.ack sibling] b == some [(some sd,none),(none,none)]
#guard (handleAcks (timeoutAttempt staggered 0) 6 [] [.ack key,.ack ⟨sd,1⟩]).2 ==
  [(some sd,none),(none,some sd)]

private def allSelectors : History :=
  ⟨(List.finRange 16).map (fun x => (⟨1,x.val,⟨sd,x⟩,false⟩,20)),[],16,[]⟩
#guard (List.finRange 16).all fun x => (subscribeAt allSelectors 20 25 17 2 ⟨sd,x⟩).isNone
#guard (subscribeAt allSelectors 21 25 16 2 key).isSome
#guard (handleAcks allSelectors 20 [] [.nack key,.ack key,.ack key]).2 ==
  [(none,some sd),(none,none)]
#guard (handleAcks allSelectors 20 [] [.ack key,.ack key]).2 == [(some sd,none),(none,none)]
private def actualReply (session : UInt16) (now : Nat) : Option (List (Option Message)) := do
  let (.ok (_,cache)) := beginRpc .direct (rpc 4) (runtime 1000) request table online 4 | none
  let w := { incoming with kind := 128, session }
  let service ←
    dispatchUnit (rpc 4 cache) table (runtime now) online .canonical 0 none w false .accepted
  return service.classic.fifo
#guard (actualReply 1 1000).any fun xs => xs.length == 1 &&
  xs.head?.join.any (fun m => m.requestId == some request.id)
#guard actualReply 2 1000 == some [] && actualReply 1 1501 == some []
private def frameTest (reply tp allowed : Bool) (limit : Nat) : Option Nat := do
  let c := {method with
    input := ⟨some 4,2⟩,success := ⟨some 4,2⟩,segment := allowed,maxBody := limit}
  let d ← (deploy c (rpc 4).service (declaredFor c)).toOption
  let (.ok (_,cache)) := beginRpc .direct d (runtime 1000)
    {request with encoding := some 4,payload := some [1]} table online 4 | none
  let target ← (deploy c (rpc 4 (if reply then cache else {})).service (declaredFor c)).toOption
  let w := {incoming with kind := if reply then 128 else 0, body := [1,2], length := 10}
  let z ← dispatchUnit target table (runtime 1000) online .canonical 0 none w tp .accepted
  return z.classic.fifo.length
#guard [true,false].all fun reply => frameTest reply false false 2 == some 1
#guard [true,false].all fun reply => frameTest reply true true 1 == some 1
#guard [true,false].all fun reply => frameTest reply true false 2 == none
#guard [true,false].all fun reply => frameTest reply false true 1 == none

private def eventReady := {online with groups := [sd]}
private def observeEvent (c : Contract) (m : Message) (s : Ready) :
    Sum UCode (UInt8 × UInt16 × UInt16 × DeliveryContext) :=
  match issueEvent c {} (runtime 1000) m [request.source] table (.legacy true) s 42 with
  | .ok (w,route,_) => .inr (w.kind,w.session,w.resource,route)
  | .error why => .inl why

#guard observeEvent pubCfg (pubMsg none) eventReady == .inr (2,0,0x8001,.fanout)
#guard observeEvent notify notice eventReady == .inr (2,1,0x8001,.single request.source)
#guard match issueEvent pubCfg {} (runtime 1000) (pubMsg none) [] table .canonical
    eventReady 42 with
  | .error .outOfRange => true
  | _ => false
#guard match issueEvent notify {} (runtime 1000) notice [request.source] table (.legacy true)
    online 42 with
  | .error .unavailable => true
  | _ => false
#guard match issueFailure method udpActive (runtime 1100) udpResp with
  | .error .outOfRange => true
  | _ => false
private def failReq := reply udpReq udpResp.id .notFound
private def failOutput : Sum UCode Wire :=
  match issueFailure method udpActive (runtime 1100) failReq with
  | .ok (w,_) => .inr w
  | .error why => .inl why
#guard failOutput == .inr {udpStock with kind := 129,code := 2}

/-- A delivered body consists of every fragment in order with one final segment.
Every recursive step consumes exactly the preceding range, so overlaps and holes fail. -/
theorem contiguous_exact (ps : List Part) (pos : Nat) (body : Bytes)
    (h : contiguous pos ps = some body) :
    body = ps.flatMap Part.data ∧ ps.getLast?.map Part.more = some false ∧
      ∀ j (p : Part), ps[j]? = some p →
        p.start = pos + ((ps.take j).flatMap Part.data).length := by
  induction ps generalizing pos body with
  | nil => simp [contiguous] at h
  | cons p ps ih =>
    by_cases start : p.start = pos
    · cases more : p.more with
      | false =>
        cases ps <;> simp [contiguous, guard, start, more, failure, Option.bind] at h
        subst body
        refine ⟨by simp, by simp [more], ?_⟩
        intro j q
        cases j <;> simp
        rintro rfl
        exact start
      | true =>
        cases e : contiguous (pos + p.data.length) ps with
        | none => simp [contiguous, guard, start, more, e] at h
        | some b =>
          simp [contiguous, guard, start, more, e] at h
          have ⟨bytes,last,offsets⟩ := ih _ b e
          refine ⟨by rw [← h,bytes,List.flatMap_cons], ?_, ?_⟩
          · cases ps
            · simp at last
            · exact last
          intro j q mem
          cases j with
          | zero =>
            simp at mem
            subst q
            simpa using start
          | succ j =>
            have eq := offsets j q (by simpa using mem)
            rw [eq, List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc]
    · simp [contiguous, guard, start, failure, Option.bind] at h

/-- Nonzero RESPONSE is a status only, even for a negotiated failure-detail slot. -/
theorem status_only (p : SomeIpFailureBodyPolicy) (s : Slot) (w : Wire)
    (k : w.kind = 128) (bad : w.code ≠ 0) (v : w.protocol = 1) (sid : w.session ≠ 0)
    (n : w.length.toNat = 8 + w.body.length) :
    replyBody p s w = some (w.code,none) := by simp [replyBody, guard, k, bad, v, sid, n]

/-- A successful client handoff already owns the strictly next, live wire key. -/
theorem direct_reserved (d : Deployment) (r : Runtime) (m : Message)
    (t : InstanceTable) (s : Ready) (n : Nat) (w : Wire) (active : Cache)
    (h : beginRpc .direct d r m t s n = .ok (w,active)) :
    let sc := scope d.contract r.ctx w.client
    let key := Key.outgoing sc w.session
    w.session = candidate d.service.cache sc ∧ w.session ≠ 0 ∧
      blocked d.contract d.service.cache key r.now = false ∧
      ∃ e, find active key = some e ∧ e.draft.wire = w ∧ matchable e r.now = true := by
  unfold beginRpc at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction

  rename_i ok
  cases h
  simp at ok
  obtain ⟨⟨⟨_,strict⟩,available⟩,live⟩ := ok
  refine ⟨strict, ?_, available, ?_⟩
  · rw [strict]
    exact successor_nonzero _
  · have witness {x : Option Entry} {f : Entry → Bool} (yes : x.any f) :
        ∃ v, x = some v ∧ f v = true := by
      cases x with
      | none => contradiction
      | some v => exact ⟨v,rfl,yes⟩
    obtain ⟨e,found,evidence⟩ := witness live
    simp at evidence
    exact ⟨e,found,congrArg Draft.wire evidence.1,evidence.2⟩

/-- Compaction preserves active exclusions while reclaiming elapsed bounds and outgoing
association releases whose connection is already fenced in `s.lost`. -/
theorem retained_release (s : Cache) (k : Key) (t now : Nat) (b : Boundary) :
    (k,t,b) ∈ (compactReleases s now).releases ↔
    (k,t,b) ∈ s.releases ∧ releaseActive s now k t b = true := by
  simp [compactReleases]

/-- An outgoing `.association` release whose connection is fenced in `s.lost` is reclaimed. -/
theorem compactReleases_reclaims_lost_association (s : Cache) (sc : Scope) (sid : UInt16)
    (t now n : Nat) (conn : sc.connection = some n) (fenced : n ∈ s.lost) :
    (Key.outgoing sc sid, t, Boundary.association) ∉ (compactReleases s now).releases := by
  simp [compactReleases, releaseActive, conn, fenced]

/-- Compaction preserves `row6Blocked` for every key outside fenced associations. -/
theorem compactReleases_preserves_row6 (c : Contract) (s : Cache) (k : Key) (now : Nat)
    (unlost : match k with
      | .outgoing sc _ => sc.connection.all (!s.lost.contains ·) = true
      | .incoming rk => rk.connection.all (!s.lost.contains ·) = true) :
    row6Blocked c (compactReleases s now) k now = row6Blocked c s k now := by
  have hrel :
      (compactReleases s now).releases.any (fun (key, t, b) => key == k && excluded b now t) =
      s.releases.any (fun (key, t, b) => key == k && excluded b now t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Prod.exists, compactReleases, List.mem_filter]
    constructor
    · rintro ⟨key, t, b, ⟨hm, _⟩, hh⟩
      exact ⟨key, t, b, hm, hh⟩
    · rintro ⟨key, t, b, hm, hh⟩
      obtain ⟨rfl, hex⟩ := by simpa using hh
      refine ⟨key, t, b, ⟨hm, ?_⟩, hh⟩
      cases key with
      | incoming rk =>
        cases hconn : rk.connection with
        | none => simp [releaseActive, hex, hconn]
        | some n =>
          have hnf : n ∉ s.lost := by simpa [hconn] using unlost
          simp [releaseActive, hex, hconn, hnf]
      | outgoing sc _ =>
        cases hconn : sc.connection with
        | none => simp [releaseActive, hex, hconn]
        | some n =>
          have hnf : n ∉ s.lost := by simpa [hconn] using unlost
          simp [releaseActive, hex, hconn, hnf]
  rw [row6Blocked, row6Blocked, hrel]
  cases k <;> rfl

/-- An incoming `.association` release whose connection is fenced in `s.lost` is reclaimed. -/
theorem compactReleases_reclaims_lost_incoming_association (s : Cache) (rk : Received)
    (t now n : Nat) (conn : rk.connection = some n) (fenced : n ∈ s.lost) :
    (Key.incoming rk, t, Boundary.association) ∉ (compactReleases s now).releases := by
  simp [compactReleases, releaseActive, conn, fenced]

/-- Restart fences incoming `.association` release connections in `lost`. -/
theorem restart_closes_incoming_association (c : Contract) (s : Cache) (rk : Received)
    (t now n : Nat) (b : Boundary) (keep : Bool) (hmem : (Key.incoming rk, t, b) ∈ s.releases)
    (conn : rk.connection = some n) :
    n ∈ (restart c s now keep).lost := by
  simp only [restart, List.mem_append, List.mem_filterMap]
  left; left
  refine ⟨Key.incoming rk, ?_, conn⟩
  simp only [List.mem_append, List.mem_map]
  left; right
  exact ⟨(Key.incoming rk, t, b), hmem, rfl⟩

/-- `insertPart` rejects any SOME/IP-TP segment with an empty payload (`body.length ≤ 4`). -/
theorem insertPart_rejects_empty_segment (cap : Limits) (held : List Part) (w : Wire)
    (hempty : w.body.length ≤ 4) :
    insertPart cap held w = none := by
  unfold insertPart
  by_cases hlen : w.length.toNat = 8 + w.body.length
  · simp only [guard, failure, Alternative.failure, hlen, UInt32.le_iff_toNat_le]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h13 : (13 : UInt32).toNat = 13 := rfl
      omega
    · rfl
  · simp [guard, failure, Alternative.failure, hlen]

/-- Unmodelled `ERROR` (`0x81`) discards any payload in `Direct.replyBody`, matching L1
`SomeIp.answerSlot`. -/
theorem replyBody_emptyOnly_discards_body (s : Slot) (w : Wire) (allowed : List Nat)
    (hk : w.kind = 129) (hc : w.code ≠ 0) (hv : w.protocol = 1) (hs : w.session ≠ 0)
    (hl : w.length.toNat = 8 + w.body.length) :
    replyBody .emptyOnly s w allowed = some (w.code, none) := by
  simp [replyBody, guard, hk, hc, hv, hs, hl]

/-- `Direct.issueFailure` enforces Row 4 (`OutOfRange`) for `status = .ok` ahead of Row 5
(`DeadlineExceeded`) and Row 7 (`Unavailable`). -/
theorem issueFailure_ok_status_before_row5_row7 (c : Contract) (s : Cache) (r : Runtime)
    (m : Message) (e : Entry) (unreach : List Endpoint) (allowed : List Nat)
    (hValid : m.valid = true) (hKind : m.kind = .response) (hPerm : forbidden r m = false)
    (hSel : selected s m r.now = some e)
    (hSrc : e.draft.request.sink = some m.source) (hSnk : m.sink = some e.draft.request.source)
    (hOrig : e.draft.contract = c) (hAddr : c.address = m.source) (hSrv : c.server = r.ctx.server)
    (hOk : m.effectiveStatus = some .ok) :
    issueFailure c s r m unreach allowed = .error .outOfRange := by
  have hKindBne : (m.kind != .response) = false := by rw [hKind]; rfl
  have hOkEq : (UCode.ok == UCode.ok) = true := rfl
  unfold issueFailure
  simp [hValid, hKindBne, hPerm, hSel, hSrc, hSnk, hOrig, hAddr, hSrv, hOk, hOkEq,
    Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

-- v0.11.5 SOME/IP erratum regression guards:
-- 1. Client-server TCP `.association` reconnect (conn 1 -> conn 2, fresh session = 1),
--    historyCap reclamation after server release/lose/restart, and serverStep compaction.
#guard
  let aff : Contract :=
    { method with
      connections := true, affinity := true, boundary := .association,
      input := ⟨some 4, 4⟩, success := ⟨some 4, 4⟩, failure := some ⟨some 4, 4⟩ }
  let runAt (n now : Nat) (closed : List Nat := []) : Runtime :=
    { runtime now with ctx := { (runtime now).ctx with association := some n },
                       closedClients := closed }
  let setup := fun s => (deploy aff (rpc 1 s).service (declaredFor aff)).toOption
  let reqAt := fun (t : Nat) (seq : Nat) =>
    { request with id := ⟨UInt64.ofNat (t * 65536 + 0x7000), UInt64.ofNat (0x8000000000000000 + seq)⟩,
                   encoding := some 4, payload := some [1] }
  let check : Option Bool := do
    let dCli0 ← setup (connect { capacity := 2 } 1)
    let dSrv0 ← setup (connect { capacity := 2 } 1)
    let (.ok (w1, c1)) := beginRpc .direct dCli0 (runAt 1 1000) (reqAt 1000 1) table online 2 | none
    let srv1 ← dispatchUnit dSrv0 table (runAt 1 1000) online .canonical 0 none w1 false .accepted
    let e ← byTenure srv1.cache 0
    -- Row-4 precedes Row-7 (closed client) and Row-5 (stale response), plus bodyless error on
    -- a contract declaring an optional failure slot emits 0x80 matching reverseWire.
    let okResp : Message :=
      { reply e.draft.request ⟨UInt64.ofNat (1000 * 65536 + 0x7000), 0x8000000000000010⟩ .ok with
          encoding := some 4, payload := some [0x77] }
    let staleOk : Message :=
      { reply e.draft.request ⟨UInt64.ofNat (900 * 65536 + 0x7000), 0x8000000000000011⟩ .ok with
          ttl := some 50, encoding := some 4, payload := some [0x77] }
    let bodylessErr : Message :=
      { reply e.draft.request ⟨UInt64.ofNat (1000 * 65536 + 0x7000), 0x8000000000000012⟩ .internal with
          encoding := none, payload := none }
    let tracedOk : Message :=
      { okResp with trace := some "00-0123456789abcdef0123456789abcdef-0123456789abcdef-01" }
    let row4Before7 := match issueFailure aff srv1.cache (runAt 1 1000 [1]) okResp with
      | .error .outOfRange => true | _ => false
    let row4Before5 := match issueFailure aff srv1.cache (runAt 1 1006) staleOk with
      | .error .outOfRange => true | _ => false
    let bodylessOk := match issueFailure aff srv1.cache (runAt 1 1000) bodylessErr with
      | .ok (w, _) => w.kind == 0x80 && w.body.isEmpty | _ => false
    let traceSym := match reversePreflight aff srv1.cache (runAt 1 1000) tracedOk with
      | .error .outOfRange => true | _ => false
    -- Complete RPC on conn 1, lose conn 1, reconnect on conn 2 (fresh session = 1).
    let (_, sc2) := reverseClaim aff srv1.cache (runAt 1 1000) okResp
    let sc3 := (endOffer aff sc2 0 1000 .accepted .accepted).2
    let scLost := connect (compactReleases (restart aff (lose sc3 1) 1000 true) 2000) 2
    let dCli2 ← setup (connect (lose (release c1 0 1000) 1) 2)
    let dSrv2 ← setup scLost
    let (.ok (w2, _)) := beginRpc .direct dCli2 (runAt 2 2000) (reqAt 2000 2) table online 2 | none
    let srv2 ← dispatchUnit dSrv2 table (runAt 2 2000) online .canonical 0 none w2 false .accepted
    -- Elapsed `.bound` release is compacted by `serverStep`.
    let compacted := serverStep method seen (runtime 1001) incoming .accepted
    -- Unmodelled ERROR 0x81 with non-empty body accepted by replyBody, matching answerSlot.
    let wErr : Wire := { incoming with kind := 0x81, code := 1, length := 9, body := [1] }
    let errParity := answerSlot method wErr == some (none, none) &&
      replyBody (failurePolicy method) method.success wErr == some (1, none)
    -- 0-byte TP segments rejected (standalone and trailing).
    let wZero : Wire := { req with kind := 32, length := 12, body := [0, 0, 0, 0] }
    let wTail : Wire := { req with kind := 32, length := 12, body := [0, 0, 0, 16] }
    let tpZeroRefused := (reassemble true caps 0 0 context wZero none).1 == .reassemblyFailed &&
      (reassemble true caps 0 1 context wTail (part first).2).1 == .reassemblyFailed
    -- Custom `allowedEncodings` admits Protobuf EncodingId(1).
    let pbC := { method with input := ⟨some 1, 4⟩, success := ⟨some 1, 4⟩ }
    let dPb ← (deploy pbC (rpc 1).service (declaredFor pbC)).toOption
    let pbReq := { request with encoding := some 1, payload := some [7] }
    let pbAllowed :=
      (prepareDirect dPb (runtime 1000) pbReq table online 4).isOk == false &&
      (prepareDirect dPb (runtime 1000) pbReq table online 4 [1, 4, 5]).isOk == true
    -- A3: lost affinity-bound conn 1 + reconnect conn 2 (same Client/Session ID): timely bodyless
    -- failure and reversePreflight for req 1 refuse `.unavailable`, stale reports timeout, conn 2 ok.
    let dSrvReconn ← setup (connect (lose srv1.cache 1) 2)
    let srvReconn ← dispatchUnit dSrvReconn table (runAt 2 1000) online .canonical 0 none w1 false .accepted
    let e2 ← byTenure srvReconn.cache 1
    let staleBodyless := { bodylessErr with id := staleOk.id, ttl := some 50 }
    let bodylessErr2 := { bodylessErr with requestId := some e2.draft.request.id }
    let lostRow7 :=
      (match issueFailure aff srvReconn.cache (runAt 2 1000) bodylessErr with
        | .error .unavailable => true | _ => false) &&
      (match reversePreflight aff srvReconn.cache (runAt 2 1000) okResp with
        | .error .unavailable => true | _ => false) &&
      (match issueFailure aff srvReconn.cache (runAt 2 1006) staleBodyless with
        | .error .deadlineExceeded => true | _ => false) &&
      (match issueFailure aff srvReconn.cache (runAt 2 1000) bodylessErr2 with
        | .ok (w, _) => w.kind == 0x80 && w.body.isEmpty | _ => false)
    -- A4: missing `ctx.association` under `.association` reuse refused; endpoint-only still admitted.
    let noAssoc := runtime 1000
    let missingAssocRefused :=
      judge aff srv1.cache noAssoc.ctx w1 == .silent .identity &&
      (serverStep aff srv1.cache noAssoc w1 .accepted).next == srv1.cache.next &&
      (serverStep aff {} noAssoc w1 .accepted).pending.isEmpty &&
      (serverStep method {} noAssoc incoming .accepted).next == 1
    return row4Before7 && row4Before5 && bodylessOk && traceSym && lostRow7 && missingAssocRefused &&
      scLost.releases.isEmpty && w1.session == 1 && w2.session == 1 &&
      srv2.cache.counts.isEmpty && compacted.releases.isEmpty &&
      errParity && tpZeroRefused && pbAllowed
  check == some true

-- Closed association releases are reclaimed on reconnect and restart while active ones stay held.
#guard
  let aff : Contract :=
    { method with connections := true, affinity := true, boundary := .association }
  let runAt := fun (n now : Nat) => { runtime now with ctx.association := some n }
  let setup := fun s => (deploy aff (rpc 1 s).service (declaredFor aff)).toOption
  let check : Option Bool := do
    let d ← setup { capacity := 1 }
    let (.ok (w, b)) := beginRpc .direct d (runAt 5 1000) request table online 1 | none
    let (.ok, opened) := settle aff b 0 1000 .accepted .accepted | none
    let replyWire ← parse (answerBytes 1)
    let a ← setup opened
    let z ← dispatchUnit a table (runAt 5 1001) online .canonical 0 none replyWire false .accepted
    let lost := lose z.cache 5
    let next ← setup (connect lost 6)
    let m := { request with id := ⟨0x3EA7000, 0x8000000000000012⟩ }
    let (.ok (w6, _)) := beginRpc .direct next (runAt 6 1002) m table online 1 | none
    let afterRestart ← setup (connect (restart aff lost 1002 true) 7)
    let (.ok (w7, _)) := beginRpc .direct afterRestart (runAt 7 1003) m table online 1 | none
    let (.error .unavailable) := beginRpc .direct next (runAt 5 1002) m table online 1 | none
    return (compactReleases z.cache 1002).releases.length == 1 &&
      (compactReleases lost 1002).releases.isEmpty &&
      w.session == 1 && w6.session == 1 && w7.session == 1
  check == some true

-- Lost TCP reverse connections refuse `reverseClaim` (`.responseRefused` once, journal intact)
-- and `Direct.issueFailure` with `.unavailable` across `.cycle`, `.bound 100`, and `.association`.
#guard [tcp, timed, aff].all fun c =>
  let active := activate (reserve c {} (connected c 7 1000) udpStock .accepted) 0
  let lost := lose active 7
  let r := connected c 8 1100
  let rc := reverseClaim c lost r udpResp
  ((byTenure active 0).bind (·.draft.connection)) == some 7 &&
    errOf rc.1 == some .unavailable && rc.2.counts == [.responseRefused] &&
    rc.2.journal == lost.journal && errOf (issueFailure c lost r failReq) == some .unavailable &&
    errOf (reverseClaim c lost (connected c 8 1450) udpRespExpired).1 == some .deadlineExceeded &&
    (reverseClaim c (lose active 8) r udpResp).1.isOk &&
    (issueFailure c (lose active 8) r failReq).isOk

/-- The reserved default source requires the designated negotiated image. -/
theorem canonical_default (id : UInt16) : eventImage .canonical true id ↔ id = 0x8002 := by
  constructor
  · intro h
    simp [eventImage] at h
    exact h.2
  · rintro rfl
    rfl

/-- Direct mapping or readiness cannot mask a malformed request or event. -/
theorem direct_invalid (d : Deployment) (r : Runtime) (m : Message) (t : InstanceTable)
    (s : Ready) (n : Nat) (p : SomeIpEventIdPolicy) (g : UInt16) (xs : List Uri)
    (h : ¬m.valid) :
    prepareDirect d r m t s n = .error .invalidArgument ∧
      issueEvent d.contract d.service.cache r m xs t p s g = .error .invalidArgument := by
  simp [prepareDirect, issueEvent, h]
  exact ⟨rfl,rfl⟩

/-- A determinable authorization violation also precedes any mapping failure. -/
theorem direct_denied (d : Deployment) (r : Runtime) (m : Message) (t : InstanceTable)
    (s : Ready) (n : Nat) (p : SomeIpEventIdPolicy) (g : UInt16) (xs : List Uri)
    (h : m.valid) (k : m.kind = .request) (bad : forbidden r m) :
    prepareDirect d r m t s n = .error .permissionDenied ∧
      issueEvent d.contract d.service.cache r m xs t p s g = .error .permissionDenied := by
  simp [prepareDirect, issueEvent, h, k, bad]
  exact ⟨rfl,rfl⟩

end UPProtocol.Transport.SomeIp.Direct
