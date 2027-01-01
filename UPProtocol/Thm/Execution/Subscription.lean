import UPProtocol.Spec.Execution.Subscription

/-!
# Remote fanout, cancellation, expiry, supersession and unordered-peer repairs

## Main theorems
`run_executes` checks the retry rule for supplied events. It does not schedule timers,
queues or retries. Conditional progress under an explicit schedule is proved in Service.
The concrete traces below check selected boundary cases. The v4 expiry stop
waits for the last tracked client of either kind (`expiryStopDue_iff`,
`advance_survivor_no_stop`, `advance_last_expiry_stop`, `alive_boundary`,
`mixed_peer_expiry_last_releases`, `cl3b_mixed_expiry_regression`).

## up-spec References
* up-l3/usubscription/v3/README.adoc:239-379,446-774,831-895,1065-1106
* req~usubscription-v3-subscribe-remote-response~2
* req~usubscription-v3-subscribe-remote-topic-mismatch-ignored~2
* req~usubscription-v3-malformed-remote-reply-no-retry-change~1
* req~usubscription-v3-pending-cancel-stop-required-with-survivor~1
* req~usubscription-v3-subscribe-remote-no-duplicate~1
* dsn~usubscription-v3-state-machine-remote-subscribe-reused~2
* req~usubscription-v3-fetch-subscribers~2
* dsn~usubscription-v3-fetch-subscriptions-unset-request~1
* up-l3/usubscription/v4/overview-and-subscriber.adoc:376-420,551-998,1344-1466
* def~usubscription-v4-caller-identity~2
* req~usubscription-v4-caller-identity-source~2
* req~usubscription-v4-subscribe~3
* req~usubscription-v4-unsubscribe~3
* req~usubscription-v4-unsubscribe-last-remote~2
* req~usubscription-v4-unsubscribe-subscribe-pending~2
* req~usubscription-v4-unsubscribe-no-remote-while-tracked~1
* req~usubscription-v4-subscribe-remote~3
* req~usubscription-v4-subscribe-remote-no-duplicate-send~2
* req~usubscription-v4-remote-last-expiry-release~1
* def~usubscription-v4-remote-reply-correlation-retention~2
* def~usubscription-v4-unsubscribe-positive-confirmation~3
* req~usubscription-v4-remote-stop-settled-once~1
* req~usubscription-v4-remote-stop-pending-marker~1
* req~usubscription-v4-remote-stale-stop-repair~2
* req~usubscription-v4-remote-stale-stop-duplicate-no-repair-send~1
* req~usubscription-v4-remote-stale-start-repair~3
* req~usubscription-v4-remote-stale-weaker-start-repair~2
* req~usubscription-v4-subscriber-filter-normalization~1
* req~usubscription-v4-fetch-subscriptions-subscriber-filter~2
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:221-340
* req~usubscription-v4-remote-unsubscribe-late-expired-no-settle~2
* up-l3/usubscription/v4/topics-states-and-notifications.adoc:192-315
* up-core-api/uprotocol/core/usubscription/{v3,v4}/usubscription.proto
-/

namespace UPProtocol.Execution.Subscription

/-- No v3 request contains the subscriber field, even when attributes are present. -/
theorem v3_reserved (u : Uri) (k : Kind) (o : Options) :
    (fields .v3 u k o).map UPProtocol.Basics.Field.tag =
      if k == .start && (o.expiry.isSome || o.period.isSome) then [1, 3] else [1] := by
  cases k <;> cases o with
  | mk expiry period => cases expiry <;> cases period <;> rfl

/-- Relay success binds both endpoints, the exact payload and the checked envelope TTL. -/
theorem relay_exact (v : Version) (h : String) (a b : UInt16) (u : Uri) (k : Kind)
    (o : Options) (ttl : Nat) (r : Relay) (ok : relay v h a b u k o ttl = some r) :
    let m : UInt8 := if v == .v3 then 3 else 4
    r.source = ⟨h, 0, a, m, 0⟩ ∧ r.sink = ⟨u.host, 0, b, m, if k == .start then 1 else 2⟩ ∧
    r.body = fields v u k o ∧ r.ttl = ttl ∧ validTTL ttl ∧ o.validFor k := by
  cases v <;> cases k <;> simp [relay] at ok <;>
    obtain ⟨⟨⟨_, good⟩, cal⟩, rfl⟩ := ok <;> exact ⟨rfl, rfl, rfl, rfl, good, cal⟩

/-- Options add exactly the calendar gate to the endpoint and duration checks. -/
theorem relay_options (v : Version) (h : String) (a b : UInt16) (u : Uri) (k : Kind)
    (o : Options) (ttl : Nat) :
    (relay v h a b u k o ttl).isSome =
      ((relay v h a b u k {} ttl).isSome && o.validFor k) := by
  have empty : ({} : Options).validFor k = true := by simp [Options.validFor]
  simp only [relay, apply_ite Option.isSome, Option.isSome_some, Option.isSome_none,
    empty, Bool.and_true] <;> simp

/-- With endpoints and duration checked at activation the calendar is the remaining gate. -/
theorem encode_total (p : Policy) (ok : p.endpointsValid) (c : Call)
    (valid : c.options.validFor c.kind) : (encodeCall p c).isSome := by
  simp only [Policy.endpointsValid, Bool.and_eq_true] at ok
  unfold encodeCall
  rw [relay_options, valid, Bool.and_true]
  cases hk : c.kind
  · exact ok.1
  · exact ok.2

/-- A nonmember NEVER triggers a stop in either v3 or v4. -/
theorem member_guard (p : Policy) (r : Relation) (last : Bool) :
    stopDue p r false last = false := by cases r <;> simp [stopDue]

/-- Under v4 a remaining peer holder excludes every early stop. -/
theorem remaining_prevents_stop (p : Policy) (r : Relation) (member : Bool)
    (guarded : p.version = .v4) :
    stopDue p r member false = false := by
  cases r <;> simp [stopDue, guarded]

/-- A refused relationship does not require a stop in the established-only reading. -/
theorem refusal_no_stop (p : Policy) (m last : Bool) : stopDue p .off m last = false := by
  simp [stopDue]

/-- A member holding an unrefused relation and leaving nobody behind owes the stop of every
remote topic, in both versions. -/
theorem last_member_stops (p : Policy) (r : Relation) (held : r ≠ .off) :
    stopDue p r true true = p.remote := by
  cases r <;> simp_all [stopDue]

/-- Emptiness of every remaining tracked row decides as the peer-only test did for v3, for
an empty remainder and for a remainder keeping a peer user. The two differ only for a v4
remainder made solely of directly served clients, where
`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1` forbids the stop. -/
theorem tracked_rows_agree (p : Policy) (r : Relation) (member : Bool) (rows : List Holder)
    (same : p.version = .v3 ∨ rows = [] ∨ rows.any (fun h => p.usesPeer h.uri) = true) :
    stopDue p r member rows.isEmpty =
      stopDue p r member (!rows.any (fun h => p.usesPeer h.uri)) := by
  rcases same with v3 | empty | peer
  · cases remote : p.remote
    · simp [stopDue, remote]
    · have uses (u : Uri) : p.usesPeer u = true := by
        show ((p.version == .v3 || p.remoteForwarding u) && p.remote) = true
        simp [v3, remote]
      cases rows <;> simp [uses]
  · simp [empty]
  · cases rows
    · simp at peer
    · simp only [peer, List.isEmpty_cons, Bool.not_true]

/-- The one case where the two tests part: a v4 remainder made solely of directly served
clients. The peer-only test read it as empty and owed the stop of a remote topic. Emptiness of
the tracked rows withholds it. -/
theorem direct_remainder_withholds (p : Policy) (r : Relation) (rows : List Holder)
    (v4 : p.version = .v4) (held : r ≠ .off) (tracked : rows ≠ [])
    (direct : rows.any (fun h => p.usesPeer h.uri) = false) :
    stopDue p r true rows.isEmpty = false ∧
      stopDue p r true (!rows.any (fun h => p.usesPeer h.uri)) = p.remote := by
  refine ⟨?_, by rw [direct]; exact last_member_stops p r held⟩
  cases rows
  · exact absurd rfl tracked
  · exact remaining_prevents_stop p r true v4

/-- Every matched peer holder (including its aliases) receives the reply. A caller
served locally retains its own status, even on a topic with active remote demand. -/
theorem fanout_all (p : Policy) (s : State) (r : Relation) (id : Nat) (h : Holder)
    (member : s.holders.find? (fun a => a.client == id || s.boundUri id == some a.uri) =
      some h) :
    (fanout p s r).read id = if p.usesPeer h.uri then r else h.status := by
  simp [State.read, fanout, setAll, persist, State.boundUri, List.find?_map,
    Function.comp_def] at member ⊢
  simp [member]

/-- On remote topics unconfirmed stop evidence always forces another send. -/
theorem renewal_exception (p : Policy) (s : State) (remote : p.remote = true)
    (demand : s.demand p ≠ []) (debt : s.debt = true) : needsStart p s = true := by
  simp [needsStart, remote, demand, debt]

/-- A fresh demand restarts stranded pending work in the absence of confirmation. -/
theorem restart_idle (p : Policy) (s : State) (remote : p.remote = true)
    (demand : s.demand p ≠ []) (idle : s.calls = []) (noEst : s.established = none) :
    needsStart p s = true := by
  simp [needsStart, currentStart, remote, demand, idle, noEst]

/-- Coverage of a live local option implies the shared upstream contract is itself live. -/
private theorem covers_alive (now : Nat) (shared o : Options) (live : alive now o = true)
    (enough : covers shared o = true) : alive now shared = true := by
  rcases shared with ⟨se, sp⟩
  rcases o with ⟨oe, op⟩
  cases se <;> cases oe <;> simp_all [alive, covers]
  omega

private theorem bindHandle_boundUri (s : State) (id : Nat) (key : Uri)
    (bs : List (Nat × Uri)) (h : s.bindHandle id key = some bs) :
    ({ s with handleBindings := bs } : State).boundUri id = some key := by
  unfold State.bindHandle at h
  split at h
  · contradiction
  · cases hb : s.boundUri id with
    | none =>
      simp [hb] at h
      rw [← h]; simp [State.boundUri]
    | some old =>
      simp [hb] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hb

/-- With no current attempt or stop debt, a live covering grant allows direct reuse
after validation. This also includes v3's empty-holder case. -/
theorem covered_join (p : Policy) (s : State) (id : Nat) (o g : Options)
    (key : Uri) (bs : List (Nat × Uri))
    (topic : validTopic p.version p.topic) (cal : o.validFor .start)
    (ttl : validTTL p.rpcDeadline) (ok : p.remote → p.endpointsValid)
    (resolved : s.resolveHandleUri p id = some key) (bound : s.bindHandle id key = some bs)
    (live : alive s.now o) (clear : s.debt = false) (idle : currentStart s = none)
    (est : s.established = some g) (enough : covers g o)
    (all : ∀ h ∈ s.holders, h.uri ≠ key → covers g h.options) :
    (join p s id o).read id = .active ∧ (join p s id o).next = s.next := by
  let rows := (s.holders.filter (·.uri != key)).filter (fun h => p.usesPeer h.uri)
  have rest : rows.all (fun h => covers g h.options) := by
    rw [List.all_eq_true]
    intro h hm
    simp only [rows, List.mem_filter, bne_iff_ne] at hm
    exact all h hm.1.1 hm.1.2
  let t := { s with handleBindings := bs }
  have cur : currentStart t = none := idle
  have free : t.debt = false := clear
  have grant : t.established = some g := est
  have due : alive t.now g := covers_alive _ _ o live enough
  have binding : t.boundUri id = some key := bindHandle_boundUri _ _ _ _ bound
  have send : needsStart p t (renewal s id key o :: rows) =
      false := by
    simp only [needsStart, free, cur, grant, due, renewal, List.all_cons, enough, rest,
      Option.any_some, Bool.true_and, Bool.false_or, Bool.not_true, Bool.and_false]
  have gate : (p.remote && !p.endpointsValid) = false := by
    cases h : p.remote <;> simp_all only [Bool.false_and, Bool.true_and, Bool.not_eq_false']
  simp only [join, joinWithUri, State.caller, topic, cal, ttl, gate, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, resolved, bound, live]
  change (acceptJoin p t (renewal s id key o) _).read id = .active ∧
    (acceptJoin p t (renewal s id key o) _).next = s.next
  unfold rows at send
  simp only [acceptJoin, send, cur, Option.isSome_none, Bool.and_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  have b : (bs.find? (·.1 == id)).map Prod.snd = some key := binding
  cases hp : p.usesPeer key <;> simp [State.read, State.boundUri, renewal, persist, t, b, hp]

/-- Service timeout is inclusive in v4. V3 waits through its configured minimum. -/
theorem timeout_boundary (p : Policy) (c : Call) (live : c.phase = .live) :
    (timeout p c.due c.id c).phase = (if p.version == .v4 then .timedOut else .live) ∧
    (timeout p (c.due + 1) c.id c).phase = .timedOut := by
  cases v : p.version <;> simp [timeout, decisionTime, live, v, Nat.not_succ_le_self]

/-- The independent retry obligation counts new transmissions, ignoring journal layout. -/
def retryDue (p : Policy) (s : State) (id : Nat) : Prop :=
  ∃ c, s.calls.find? (·.id == id) = some c ∧ c.phase = .queued ∧
    ((c.kind = .start ∧ c.episode = s.episode ∧ s.demand p ≠ [] ∧
      (aggregate p (s.demand p)).validFor .start = true) ∨
     c.kind = .stop)

/-- Simulation of the retry decision in both directions for a queued command under valid
activated endpoints. -/
theorem retry_simulates (p : Policy) (ok : p.endpointsValid) (s : State) (id : Nat) :
    (step p s (.retry id)).next = s.next + 1 ↔ retryDue p s id := by
  have count (u : State) (k : Kind) (o : Options) :
      (issue p u k o).next = u.next + 1 ↔ o.validFor k = true := by
    cases h : encodeCall p (newCall p u k o) with
    | none =>
      have bad : o.validFor k ≠ true := by
        intro valid
        have enc := encode_total p ok (newCall p u k o) valid
        simp [h] at enc
      simp [issue, h, bad]
    | some r =>
      have valid : o.validFor k := (relay_exact _ _ _ _ _ _ _ _ _ h).2.2.2.2.2
      simp [issue, h, valid]
  simp only [step, retry, retryDue]
  cases h : s.calls.find? (·.id == id) with
  | none => simp
  | some c =>
    cases k : c.kind <;> cases ph : c.phase <;> simp [required, k, ph]
    · split
      · rename_i hg
        exact (count _ .start _).trans (by simp_all)
      · simp_all
    · exact (count _ .stop _).mpr (by simp [Options.validFor])

/-- Finite traces satisfying the retry rule, with explicit witnesses for each prefix. -/
inductive Executes (p : Policy) : State → List Event → State → Prop where
  /-- Empty suffix. -/
  | done (s : State) : Executes p s [] s
  /-- A transition with a separately checked action obligation. -/
  | more {s t u : State} {e : Event} {es : List Event}
      (transition : step p s e = t)
      (law : ∀ id, e = .retry id → (t.next = s.next + 1 ↔ retryDue p s id))
      (tail : Executes p t es u) : Executes p s (e :: es) u

/-- Check supplied retry events on activated endpoints. This is a finite trace property. -/
theorem run_executes (p : Policy) (ok : p.endpointsValid) (es : List Event) (s : State) :
    Executes p s es (es.foldl (step p) s) := by
  induction es generalizing s with
  | nil => exact .done s
  | cons e es ih =>
    apply Executes.more rfl _ (ih _)
    intro id he
    subst e
    exact retry_simulates p ok s id

/-- Indefinite lifetime and full rate cover every per-holder option. -/
theorem full_coverage (o : Options) : covers {} o = true := by
  simp [covers]

/-- A holder notification can cease while an observer notice for that client remains due. -/
theorem observer_survives (p : Policy) (s : State) (c : Change) (id : Uri)
    (v : p.version = .v4) (registered : id ∈ s.observerUris) :
    .observeUri id c ∈ notices p s c true false ∧ .notify c ∉ notices p s c true false := by
  simp [notices, v, registered]

/-- A rejected v4 renewal consumes its packet without touching prior coverage. -/
theorem past_renewal (p : Policy) (s : State) (id : Nat) (c : Call)
    (found : s.transit.find? (·.id == id) = some c) (v : p.version = .v4)
    (start : c.kind = .start) (due : s.now ≤ c.rpcDue)
    (past : alive s.now c.options = false)
    (newer : p.orderedPeer = false ∨ s.peerSeq.any (c.seq ≤ ·) = false) :
    (applyPeer p s id).peer = s.peer ∧ id ∈ (applyPeer p s id).rejected ∧
    (applyPeer p s id).transit = s.transit.filter (·.id != id) := by
  rcases newer with h | h <;>
    simp [applyPeer, found, v, start, Nat.not_lt.mpr due, past, h]

/-- A past v3 renewal removes the canonical row, including all aliases. -/
theorem expired_v3 (p : Policy) (s : State) (id : Nat) (o : Options)
    (key : Uri) (bs : List (Nat × Uri)) (v : p.version = .v3)
    (topic : validTopic .v3 p.topic) (cal : o.validFor .start)
    (ttl : validTTL p.rpcDeadline) (ok : (p.remote && !p.endpointsValid) = false)
    (resolved : s.resolveHandleUri p id = some key) (bound : s.bindHandle id key = some bs)
    (past : alive s.now o = false) :
    let t := join p s id o
    t.next = s.next ∧ ∀ h ∈ t.holders, h.uri ≠ key := by
  simp [join, joinWithUri, State.caller, v, topic, cal, ttl, ok, resolved, bound, past,
    retire, persist]
  split <;> simp

/-- Even a strengthening send preserves the canonical row's sampling cursor. -/
theorem rejoin_cursor (p : Policy) (s : State) (id : Nat) (o : Options)
    (key : Uri) (bs : List (Nat × Uri)) (topic : validTopic p.version p.topic)
    (cal : o.validFor .start) (ttl : validTTL p.rpcDeadline)
    (ok : (p.remote && !p.endpointsValid) = false)
    (resolved : s.resolveHandleUri p id = some key) (bound : s.bindHandle id key = some bs)
    (live : alive s.now o) :
    ((join p s id o).holders.head?).bind Holder.last =
      (s.holders.find? (·.uri == key)).bind Holder.last := by
  simp only [join, joinWithUri, State.caller, topic, cal, ttl, ok, resolved, bound, live,
    Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, acceptJoin]
  have keep (u : State) (x : Options) :
      ((issue p u .start x).holders.head?).bind Holder.last =
        u.holders.head?.bind Holder.last := by
    cases h : encodeCall p (newCall p u .start x) <;> simp [issue, h, setAll, persist]
    cases u.holders.head? <;> rfl
  repeat' first | rw [keep] | rfl | split

/-- A cursor change alone cannot affect the subscription carried by a notice. -/
theorem cursor_hidden (h : Holder) (t : Option Nat) :
    ({ h with last := t } : Holder).visible = h.visible := rfl

/-! ## Directory invariants -/

private theorem issue_map {α : Type} (f : Holder → α)
    (same : ∀ h r, f { h with status := r } = f h)
    (p : Policy) (s : State) (k : Kind) (o : Options) :
    (issue p s k o).holders.map f = s.holders.map f := by
  cases enc : encodeCall p (newCall p s k o) <;> simp [issue, enc]
  cases k <;> simp [setAll, persist, Function.comp_def, same]

private theorem accepted_map {α : Type} (f : Holder → α)
    (same : ∀ h r, f { h with status := r } = f h)
    (p : Policy) (s : State) (h : Holder) (rest : List Holder) :
    (acceptJoin p s h rest).holders.map f = f h :: rest.map f := by
  simp only [acceptJoin]
  repeat' first | rw [issue_map f same] | exact congrArg (· :: rest.map f) (same h _) | split

private theorem retire_rows (p : Policy) (s : State) : (retire p s).holders = s.holders := by
  unfold retire; split <;> rfl

/-- Under v4 any other tracked client, served directly or through the peer, keeps a departure
from issuing a remote command. It consumes no wire number and queues no packet
(`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`). -/
theorem tracked_survivor_no_send (p : Policy) (s : State) (k : Uri) (v4 : p.version = .v4)
    (other : s.holders.any (·.uri != k) = true) :
    (leaveKey p s (some k)).next = s.next ∧ (leaveKey p s (some k)).transit = s.transit := by
  have kept : (s.holders.filter (·.uri != k)).isEmpty = false := by
    obtain ⟨h, mem, ne⟩ := List.any_eq_true.mp other
    have row : h ∈ s.holders.filter (·.uri != k) := List.mem_filter.mpr ⟨mem, ne⟩
    cases rows : s.holders.filter (·.uri != k) with
    | nil => rw [rows] at row; cases row
    | cons => rfl
  simp only [leaveKey, kept, remaining_prevents_stop p _ _ v4]
  split
  · exact ⟨rfl, rfl⟩
  · cases hp : p.usesPeer k <;> simp only [↓reduceIte, Bool.and_false, Bool.false_and,
      Bool.false_eq_true] <;> (unfold retire; split <;> exact ⟨rfl, rfl⟩)

private theorem distinct_clients (rows : List Holder) (x y : Holder)
    (unique : (rows.map Holder.client).Nodup) (hx : x ∈ rows) (hy : y ∈ rows)
    (same : x.client = y.client) : x = y := by
  induction rows with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at unique hx hy
    rcases hx with rfl | hm <;> rcases hy with rfl | hn
    · rfl
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_, hn, same.symm⟩))
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨_, hm, same⟩))
    · exact ih unique.2 hm hn

/-- The chosen display handle is unique even if the join uses another numeric alias. -/
theorem join_unique (p : Policy) (s : State) (id : Nat) (o : Options)
    (unique : (s.holders.map Holder.client).Nodup) :
    ((join p s id o).holders.map Holder.client).Nodup := by
  unfold join joinWithUri
  simp only [State.caller]
  split
  · exact unique
  split
  · exact unique
  rename_i key resolved
  have rest : ((s.holders.filter (·.uri != key)).map Holder.client).Nodup :=
    unique.sublist (List.filter_sublist.map Holder.client)
  split
  · exact unique
  rename_i bs bound
  split
  · rw [accepted_map Holder.client (by intros; rfl), List.nodup_cons]
    refine ⟨?_, rest⟩
    intro mem
    obtain ⟨x, xm, eq⟩ := List.mem_map.mp mem
    obtain ⟨inRows, diff⟩ := List.mem_filter.mp xm
    simp only [renewal] at eq
    cases found : s.holders.find? (·.uri == key) with
    | none =>
      simp [found] at eq
      have conflict : s.holders.any (fun h => h.client == id && h.uri != key) :=
        List.any_eq_true.mpr ⟨x, inRows, by simp [eq, diff]⟩
      simp [State.bindHandle, conflict] at bound
    | some y =>
      simp [found] at eq
      have same := distinct_clients _ _ _ unique inRows (List.mem_of_find?_eq_some found) eq
      have hy : y.uri = key := by simpa using List.find?_some found
      simp [same, hy] at diff
  · split
    · simp only [retire_rows, persist]; exact rest
    · exact unique

private theorem join_keys (p : Policy) (s : State) (id : Nat) (u : Option Uri) (o : Options)
    (unique : (s.holders.map Holder.uri).Nodup) :
    ((joinWithUri p s id u o).holders.map Holder.uri).Nodup := by
  unfold joinWithUri
  split
  · exact unique
  cases s.caller p id u with
  | none => exact unique
  | some k =>
    have rest : ((s.holders.filter (·.uri != k)).map Holder.uri).Nodup :=
      unique.sublist (List.filter_sublist.map Holder.uri)
    simp only
    cases s.bindHandle id k with
    | none => exact unique
    | some bindings =>
      simp only
      split
      · rw [accepted_map Holder.uri (by intros; rfl), List.nodup_cons]
        exact ⟨by simp [renewal], rest⟩
      · split
        · simp only [retire_rows, persist]; exact rest
        · exact unique

private theorem issue_keys (p : Policy) (s : State) (k : Kind) (o : Options) :
    (issue p s k o).holders.map Holder.uri = s.holders.map Holder.uri :=
  issue_map Holder.uri (by intros; rfl) p s k o

private theorem repair_keys (p : Policy) (s : State) (c : Call) (r : Reply) :
    (handleSupersededStart p s c r).holders.map Holder.uri = s.holders.map Holder.uri := by
  simp only [handleSupersededStart]
  repeat' first | rfl | rw [issue_keys] | split

private theorem settle_keys (p : Policy) (s : State) (rec : StopRecord) (r : Reply) :
    (settleStop p s rec r).holders.map Holder.uri = s.holders.map Holder.uri := by
  simp only [settleStop]
  repeat' first | rfl | rw [issue_keys] | split

private theorem reply_keys (p : Policy) (s : State) (id : Nat) (r : Reply) :
    (reply p s id r).holders.map Holder.uri = s.holders.map Holder.uri := by
  simp only [reply, Option.elim]
  repeat' first | rfl | rw [settle_keys] | rw [repair_keys] |
    simp only [fanout, setAll, persist, List.map_map, Function.comp_def] | split

private theorem keys_step (p : Policy) (s : State) (e : Event)
    (unique : (s.holders.map Holder.uri).Nodup) :
    ((step p s e).holders.map Holder.uri).Nodup := by
  have subset (f : Holder → Bool) : ((s.holders.filter f).map Holder.uri).Nodup :=
    unique.sublist (List.filter_sublist.map Holder.uri)
  cases e with
  | join id o => exact join_keys _ _ _ _ _ unique
  | joinUri id u o => exact join_keys _ _ _ _ _ unique
  | joinWire id u exp period =>
    simp only [step]; split
    · exact unique
    · exact join_keys _ _ _ _ _ unique
  | reply id r => rw [step, reply_keys]; exact unique
  | sample =>
    simp only [step, sample, List.map_map]
    have same (f : Holder → Bool) :
        Holder.uri ∘ (fun h => if f h then { h with last := some s.now } else h) =
        Holder.uri := by funext h; simp; split <;> rfl
    rw [same]; exact unique
  | restart => simpa [step, Function.comp_def] using unique
  | reset caller => simp only [step]; split; exact List.nodup_nil; exact unique
  | _ =>
    simp only [step, leave, leaveUri, leaveKey, advance, ageAll, applyPeer, register, retry]
    repeat' first | exact unique | exact subset _ | rw [issue_keys] | rw [retire_rows] | split

/-- Every reachable directory has at most one row per canonical subscriber, through
renewals, removal, all reply and retry branches, sampling, restart and reset. -/
theorem reachable_keys (p : Policy) (es : List Event) :
    ((run p es).holders.map Holder.uri).Nodup := by
  have go (s : State) (hs : (s.holders.map Holder.uri).Nodup) :
      (((es.foldl (step p) s).holders).map Holder.uri).Nodup := by
    induction es generalizing s with
    | nil => exact hs
    | cons e es ih => exact ih _ (keys_step _ _ _ hs)
  exact go {} List.nodup_nil

/-- Filtering for v3's confirmed-subscriber list cannot introduce duplicates. -/
theorem listed_keys (p : Policy) (es : List Event) :
    (((run p es).holders.filter (·.status == .active)).map Holder.uri).Nodup :=
  (reachable_keys p es).sublist (List.filter_sublist.map Holder.uri)

private def v3 : Policy := { version := .v3 }
private def dflt : Policy := {}
private def shared : List Event := [.join 1 {}, .peer 0, .join 2 {}]
private def overlap : List Event :=
  [.join 1 {}, .reply 0 (Reply.ok dflt .active), .leave 1, .join 2 {}, .join 3 {}]

/-- Exact tags for every v4 method and combination of optional arguments. -/
theorem v4_fields (u : Uri) (k : Kind) (o : Options) :
    (fields .v4 u k o).map UPProtocol.Basics.Field.tag =
      if k == .stop then [1] else
        [1] ++ (if o.expiry.isSome then [2] else []) ++
          (if o.period.isSome then [3] else []) := by
  cases o with
  | mk e p => cases k <;> cases e <;> cases p <;> rfl

/-- A current reply updates the peer-dependent rows and preserves all local rows. -/
theorem applicable_success (p : Policy) (s : State) (c : Call) (id : Nat)
    (field : Option Nat) (r : Relation) (found : s.calls.find? (·.id == id) = some c)
    (live : c.phase = .live) (sent : c.kind = .start) (time : s.now ≤ c.due)
    (deadline : s.now ≤ c.rpcDue)
    (same : c.episode = s.episode) (rows : s.demand p ≠ [])
    (accepted : id ∉ s.rejected) (valid : decode p.version field = some r) :
    (reply p s id (.success field (some p.topic))).holders =
      s.holders.map fun h => { h with status := if p.usesPeer h.uri then r else h.status } := by
  simp [reply, found, live, sent, time, deadline, same, rows, accepted, valid, fanout,
    setAll, persist]

/-- A complete removal cancels every queued start of this episode, never resurrecting it. -/
theorem ended_episode (p : Policy) (s : State) (empty : s.demand p = []) (c : Call)
    (h : c ∈ (retire p s).calls) : c.kind = .stop := by
  simp [retire, empty] at h
  exact h.2

/-- Normative action constraints allow silence or a single optional v4 failure resend. -/
def permittedRecovery (p : Policy) (s : State) (sent : Nat) : Prop :=
  sent = 0 ∨ (p.version = .v4 ∧ s.failed = true ∧ s.demand p ≠ [] ∧ sent = 1)

/-- Both waiting and the modeled recovery action satisfy the independent MAY relation. -/
theorem recovery_simulates (p : Policy) (s : State) (recover : Bool) :
    permittedRecovery p s (if recover then (step p s .recover).next - s.next else 0) := by
  unfold permittedRecovery
  cases recover
  · exact Or.inl rfl
  · simp only [step, ite_true]
    split
    · rename_i h
      cases he : encodeCall p (newCall p s .start (aggregate p (s.demand p))) with
      | none => left; simp [issue, he]
      | some r => right; simp_all [issue]
    · left; omega

/-- Different subscriber identities change the source, never v3 payload field 2. -/
theorem identity_is_source (u : Uri) (k : Kind) (o : Options) (x y : Relay)
    (a b dst : UInt16) (distinct : a ≠ b)
    (first : relay .v3 "a" a dst u k o = some x)
    (second : relay .v3 "a" b dst u k o = some y) :
    x.source ≠ y.source ∧ x.body = y.body := by
  obtain ⟨hx, _, bx, _⟩ := relay_exact _ _ _ _ _ _ _ _ _ first
  obtain ⟨hy, _, by', _⟩ := relay_exact _ _ _ _ _ _ _ _ _ second
  simp [hx, hy, distinct, bx, by']

/-- A superseded start is inert on ordered peers and in v3. Covers the whole
state, including retry eligibility, and does not require membership in live calls. -/
theorem stale_episode (p : Policy) (s : State) (id : Nat) (c : Call) (r : Reply)
    (inactive : s.calls.find? (·.id == id) = none)
    (noStop : s.stopRecords.find? (·.id == id) = none)
    (found : s.supersededStarts.find? (·.id == id) = some c)
    (ord : p.orderedPeer = true ∨ p.version = .v3) :
    reply p s id r = s := by
  rcases ord with h | h <;> simp [reply, inactive, noStop, found, handleSupersededStart, h]

/-- Even an incoming success cannot turn a rejected start into new coverage. -/
theorem rejected_reply (p : Policy) (s : State) (id : Nat) (field : Option Nat)
    (echoed : Option Uri) (bad : id ∈ s.rejected) :
    (reply p s id (.success field echoed)).status = s.status := by
  unfold reply
  cases hf : s.calls.find? (·.id == id) with
  | some c =>
    have hcid : c.id = id := by simpa using List.find?_some hf
    simp [handleSupersededStart, settleStop, hcid, bad]
    repeat' first | rfl | split
  | none =>
    cases hsr : s.stopRecords.find? (·.id == id) with
    | some rec =>
      simp [settleStop]
      repeat' first | rfl | split
    | none =>
      cases hss : s.supersededStarts.find? (·.id == id) with
      | none => rfl
      | some c =>
        have hcid : c.id = id := by simpa using List.find?_some hss
        simp [handleSupersededStart, hcid, bad]
        repeat' first | rfl | split

/-- A checked transmission binds the duration on the envelope to both deadline uses. -/
theorem issue_transmits (p : Policy) (s : State) (k : Kind) (o : Options)
    (ok : p.endpointsValid) (valid : o.validFor k) :
    ∃ c r, (issue p s k o).log.drop ((issue p s k o).log.length - 2) =
      [.sent c, .transmitted s.next r] ∧ c.id = s.next ∧
      c.rpcDue = s.now + r.ttl ∧ r.ttl = p.rpcDeadline ∧ validTTL r.ttl := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (encode_total p ok (newCall p s k o) valid)
  obtain ⟨_, _, _, ttl, good, _⟩ := relay_exact _ _ _ _ _ _ _ _ _ hr
  refine ⟨newCall p s k o, r, ?_, rfl, ?_, ttl, ttl.symm ▸ good⟩
  · simp [issue, hr, newCall] at *
  · simp [newCall, ttl]

/-- A failed encoding records only an error. No counter, call or packet changes. -/
theorem issue_invalid (p : Policy) (s : State) (k : Kind) (o : Options)
    (bad : encodeCall p (newCall p s k o) = none) :
    issue p s k o = invalid s := by simp [issue, bad, invalid]

/-- The two relay methods share all endpoint checks. Invalid endpoints therefore
reject either command without even allocating its logical identifier. -/
theorem issue_bad_endpoints (p : Policy) (s : State) (k : Kind) (o : Options)
    (bad : p.endpointsValid = false) : issue p s k o = invalid s := by
  apply issue_invalid
  cases h : encodeCall p (newCall p s k o) with
  | none => rfl
  | some r =>
    have eq : p.endpointsValid = true := by
      cases k <;>
        simp [encodeCall, newCall, Policy.endpointsValid, relay, Uri.method, Uri.concrete,
          Uri.valid, Options.validFor] at h ⊢ <;> grind
    simp [eq] at bad

/-- An invalid remote endpoint policy is refused at activation. -/
theorem activate_refuses (p : Policy) (remote : p.remote) (bad : p.endpointsValid = false) :
    p.activate = .error .invalidArgument := by
  simp [Policy.activate, remote, bad]

/-- Reject an invalid v3 topic selector. Subscriber selectors have different rules. -/
theorem v3_selector_checked (p : Policy) (u : Uri) (h : Holder) (v3 : p.version = .v3)
    (bad : validTopic .v3 u = false) : (Query.v3 (.topic u)).select p h = none := by
  simp [Query.select, Query.selectIn, Query.predicate, v3, bad]

/-- A query shaped for one version is refused by the other. -/
theorem query_version_checked (p : Policy) (f : V4Filter) (sel : V3Selector) (h : Holder) :
    (p.version = .v3 → (Query.v4 f).select p h = none) ∧
      (p.version = .v4 → (Query.v3 sel).select p h = none) := by
  constructor <;> intro hv <;> cases sel <;>
    simp [Query.select, Query.selectIn, Query.predicate, hv]

/-- An exact valid v3 subscriber selector need not be a topic address. -/
theorem v3_subscriber_checked (p : Policy) (u : Uri) (h : Holder) (v : p.version = .v3)
    (ok : validV3SubscriberUri u) :
    (Query.v3 (.subscriberUri u)).select p h = some (p.normalizeUri u == h.uri) := by
  simp [Query.select, Query.selectIn, Query.predicate, v, ok]

/-- V3 alone checks the observer topic. -/
theorem watch_checked (p : Policy) (s : State) (id : Nat) (u : Uri)
    (v : p.version = .v3) (bad : validTopic .v3 p.topic = false) :
    step p s (.watch id) = invalid s ∧ step p s (.unwatch id) = invalid s ∧
    step p s (.watchUri u) = invalid s ∧ step p s (.unwatchUri u) = invalid s := by
  simp [step, register, v, bad]

/-- Changing the topic cannot affect v4 observer operations. -/
theorem watch_topic_independent (p : Policy) (s : State) (id : Nat) (u topic : Uri)
    (v : p.version = .v4) :
    let q := { p with topic }
    step p s (.watch id) = step q s (.watch id) ∧
    step p s (.unwatch id) = step q s (.unwatch id) ∧
    step p s (.watchUri u) = step q s (.watchUri u) ∧
    step p s (.unwatchUri u) = step q s (.unwatchUri u) := by
  simp [step, register, v, State.resolveHandleUri, Policy.canonicalCallerUri,
    Policy.subscriberUri, Policy.normalizeUri]

private theorem umin (a b : UInt32) : min a b ≤ a ∧ min a b ≤ b := by
  constructor <;> simp only [min] <;> split <;> grind

private theorem covers_refl (x : Options) : covers x x := by
  rcases x with ⟨e, q⟩
  cases e <;> cases q <;> simp [covers] <;> grind

private theorem covers_merge_keep (o : Options) (h : Holder) (x : Options) (c : covers o x) :
    covers (mergeOptions o h) x := by
  rcases o with ⟨oe, op⟩
  rcases h with ⟨_, _, _, ⟨he, hp⟩, _⟩
  rcases x with ⟨xe, xp⟩
  cases oe <;> cases he <;> cases op <;> cases hp <;> cases xe <;> cases xp <;>
    simp_all [covers, mergeOptions] <;> first | omega | grind [umin]

private theorem covers_merge_new (o : Options) (h : Holder) :
    covers (mergeOptions o h) h.options := by
  rcases o with ⟨oe, op⟩
  rcases h with ⟨_, _, _, ⟨he, hp⟩, _⟩
  cases oe <;> cases he <;> cases op <;> cases hp <;> simp_all [covers, mergeOptions] <;>
    first | omega | grind [umin]

private theorem fold_keeps (hs : List Holder) (o x : Options) (c : covers o x) :
    covers (hs.foldl mergeOptions o) x := by
  induction hs generalizing o with
  | nil => exact c
  | cons h t ih => exact ih _ (covers_merge_keep o h x c)

private theorem fold_covers (hs : List Holder) (o : Options) :
    ∀ h ∈ hs, covers (hs.foldl mergeOptions o) h.options := by
  induction hs generalizing o with
  | nil => simp
  | cons h t ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact fold_keeps t _ _ (covers_merge_new o x)
    · exact ih _ x m

private theorem drop_expiry (o x : Options) (c : covers o x) :
    covers { o with expiry := none } x := by
  rcases o with ⟨oe, op⟩
  simp_all [covers]

/-- Coverage invariant: the aggregate upstream demand covers every surviving holder's
lifetime and sampling period, including omitted periods and changing expirations. -/
theorem aggregate_covers (p : Policy) (rows : List Holder) :
    ∀ h ∈ rows, covers (aggregate p rows) h.options := by
  cases rows with
  | nil => simp
  | cons h hs =>
    intro x mem
    have base : covers (hs.foldl mergeOptions h.options) x.options := by
      rcases List.mem_cons.mp mem with rfl | m
      · exact fold_keeps hs _ _ (covers_refl _)
      · exact fold_covers hs _ x m
    simp only [aggregate]
    split
    · exact drop_expiry _ _ base
    · exact base

/-- A live sufficient replacement excludes direct grant reuse. Every row participates
in the coverage test, even when the new caller would fit an older grant. -/
theorem replacement_decides (p : Policy) (s : State) (c : Call) (rows : List Holder)
    (nonempty : rows ≠ []) (remote : p.remote) (clear : s.debt = false)
    (cur : currentStart s = some c) :
    needsStart p s rows = false ↔ alive s.now c.options = true ∧
      ∀ h ∈ rows, covers c.options h.options = true := by
  simp [needsStart, nonempty, remote, clear, cur]

/-- A retry of a start never reissues stale options: it requests the aggregate of the
holders surviving at the retry point. -/
theorem retry_recomputes (p : Policy) (ok : p.endpointsValid) (s : State) (id : Nat) (c : Call)
    (found : s.calls.find? (·.id == id) = some c) (queued : c.phase = .queued)
    (need : required p s c = true) (start : c.kind = .start)
    (cal : (aggregate p (s.demand p)).validFor .start) :
    (retry p s id).promised = aggregate p (s.demand p) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (encode_total p ok (newCall p s .start (aggregate p (s.demand p))) cal)
  simp only [newCall] at hr
  simp [retry, found, queued, need, start, issue, newCall, hr]

/-- Under an ordered peer, an obsolete command (including across resets!)
has no peer effect, so a delayed stop cannot delete a newer subscription. -/
theorem stale_ignored (p : Policy) (ord : p.orderedPeer = true) (s : State) (id : Nat) (c : Call)
    (q : Nat) (found : s.transit.find? (·.id == id) = some c) (applied : s.peerSeq = some q)
    (older : c.seq ≤ q) :
    (applyPeer p s id).peer = s.peer ∧ (applyPeer p s id).peerSeq = s.peerSeq := by
  unfold applyPeer
  simp only [found]
  split
  · simp
  · simp [ord, applied, older]

/-- `reset` clears all local subscription state while preserving external transport
ordering (`seq`, `peerSeq`), so pre-reset in-transit packets remain strictly older than
post-reset commands. -/
theorem reset_preserves_transport_order (p : Policy) (s : State) :
    (reset p s).seq = s.seq ∧ (reset p s).peerSeq = s.peerSeq ∧
    (reset p s).holders = [] ∧ (reset p s).calls = [] := by
  simp [reset]

/-! ## Boundary Theorems -/



/-! ## Remote replies, retries and subscription state -/

/-! ## Subscription regressions -/

/-! ## Overlap, late replies and teardown -/

private def unordered : Policy := { orderedPeer := false }

/-! ## Checked wire inputs and canonical output identities -/

/-- Invalid mathematical TTL rejects activation and either direct issue, with no
state transition except the diagnostic. -/
theorem ttl_rejected (p : Policy) (s : State) (k : Kind) (o : Options)
    (bad : validTTL p.rpcDeadline = false) :
    p.activate = .error .invalidArgument ∧ issue p s k o = invalid s ∧
    join p s 1 o = invalid s := by
  refine ⟨by simp [Policy.activate, bad], issue_invalid p s k o ?_, ?_⟩
  · simp [encodeCall, relay, bad]
  · simp [join, joinWithUri, bad]

/-- The malformed raw-input and invalid normalized-input branches both preserve all state
except the error, even on renewal. An out-of-calendar expiration cannot enter a relay. -/
theorem calendar_rejected (p : Policy) (s : State) (id : Nat) (u : Option Uri)
    (t : Int × Int) (q : Option UInt32) (o : Options)
    (bad : decodeTimestamp t.1 t.2 = none) (high : o.validFor .start = false) :
    step p s (.joinWire id u (some t) q) = invalid s ∧ joinWithUri p s id u o = invalid s ∧
    encodeCall p (newCall p s .start o) = none := by
  cases t
  simp [step, decodeOptions, bad, joinWithUri, high, encodeCall, newCall, relay]

private def oldEpisode (p : Policy) := run p [.join 1 {}, .leave 1, .join 2 {}]

/-- Instantiate the retained-record lemma on real traces with arbitrary replies
(def~usubscription-v3-positive-confirmation~2,
req~usubscription-v4-subscribe-remote-stale-reply-ignored~2,
req~usubscription-v4-subscribe-remote-stale-reply-no-retry-change~2). -/
theorem retained_witness (r : Reply) :
    reply v3 (oldEpisode v3) 0 r = oldEpisode v3 ∧
    reply dflt (oldEpisode dflt) 0 r = oldEpisode dflt := by
  constructor
  · apply stale_episode _ _ _ ⟨0, 1, .start, 300000, {}, .superseded, 0, 300000⟩ <;> decide
  · apply stale_episode _ _ _ ⟨0, 1, .start, 300000, {}, .superseded, 0, 300000⟩ <;> decide

/-! ## Reordering across replacement, service queries and mixed demand -/
private def longer : Options := { expiry := some 100, period := some 100 }

/-- An unordered command cannot retire a live possible lease if its reply was not
observed before that command was sent. This holds even for identical options. -/
theorem outstanding_lease (s : State) (p : Policy) (v : p.version = .v4)
    (unorderedPeer : p.orderedPeer = false) (id : Nat) (l : Lease) (mem : l ∈ s.leases)
    (openAtSend : l.before.any (· ≤ id) = false) :
    l ∈ s.afterCommand p id := by
  simp [State.afterCommand, mem, openAtSend, v, unorderedPeer]

/-! ### The v4 expiry stop waits for the last tracked client -/

/-- Exact v4 expiry-stop decision: v4, remote, some tracked client, no tracked client of
either kind surviving `now`, some residual lease alive, and no required stop outstanding
(`req~usubscription-v4-remote-last-expiry-release~1`). -/
theorem expiryStopDue_iff (p : Policy) (s : State) (now : Nat) :
    expiryStopDue p s now = true ↔
      p.version = .v4 ∧ p.remote = true ∧ s.holders ≠ [] ∧
      (∀ h ∈ s.holders, alive now h.options = false) ∧
      (∃ l ∈ s.leases, alive now l.options = true) ∧
      (∀ c ∈ s.calls, c.kind = .stop → c.phase = .superseded) := by
  simp [expiryStopDue, List.isEmpty_iff, List.filter_eq_nil_iff, and_assoc]

/-- A surviving tracked client of either kind (peer or direct) blocks the expiry stop, so
`advance` only ages (`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`). -/
theorem advance_survivor_no_stop (p : Policy) (s : State) (now : Nat) (h : Holder)
    (mem : h ∈ s.holders) (survives : alive now h.options = true) :
    expiryStopDue p s now = false ∧ advance p s now = ageAll p s now := by
  have due : expiryStopDue p s now = false := by
    cases hd : expiryStopDue p s now with
    | false => rfl
    | true =>
      have := ((expiryStopDue_iff p s now).mp hd).2.2.2.1 h mem
      rw [survives] at this
      cases this
  exact ⟨due, by simp [advance, due]⟩

/-- When the decision holds, `advance` issues exactly one stop on the aged state. -/
theorem advance_last_expiry_stop (p : Policy) (s : State) (now : Nat)
    (due : expiryStopDue p s now = true) :
    advance p s now = issue p (ageAll p s now) .stop {} := by
  simp [advance, due]

/-- Boundary pair: a lease expiring at `t` still counts as residual interest at `now = t` and
no longer at `now = t + 1`. -/
theorem alive_boundary (t : Nat) :
    alive t { expiry := some t } = true ∧ alive (t + 1) { expiry := some t } = false := by
  simp [alive]

/-! ### `supersede` -/

/-- Only a live stop is superseded, and only its phase changes. -/
theorem supersede_live_stop (c : Call) (hk : c.kind = .stop) (hp : c.phase = .live) :
    supersede c = { c with phase := .superseded } := by
  simp [supersede, hk, hp]

/-- A start call is never superseded by `supersede`, whatever its phase. -/
theorem supersede_start (c : Call) (hk : c.kind = .start) : supersede c = c := by
  simp [supersede, hk]

/-- A stop that is no longer live keeps its phase. -/
theorem supersede_not_live (c : Call) (hp : c.phase ≠ .live) : supersede c = c := by
  simp [supersede, hp]

end UPProtocol.Execution.Subscription

namespace UPProtocol.Execution.Subscription.Causal

/-- A tracked survivor of either kind prevents v4 cancellation. -/
theorem surviving_peer (p : Policy) (st : State) (who : Uri) (h : Holder)
    (v4 : p.version = .v4) (mem : h ∈ st.holders) (other : h.uri ≠ who) :
    peerDeparture p st (some who) = false := by
  have nonempty : (st.holders.filter (·.uri != who)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem,by simp [other]⟩))
  simp only [peerDeparture, nonempty, remaining_prevents_stop p _ _ v4]
  split
  · rfl
  · cases hp : p.usesPeer who <;> simp

/-- Cancellation agrees with the actual send decision, including validation failures.
The counter can advance only when encoding the authorized stop succeeds. -/
theorem departure_agrees (p : Policy) (st : State) (id : Nat) :
    let key := st.resolveHandleUri p id
    let rows := st.holders.filter fun h => key.any (fun k => h.uri != k)
    let t := retire p (persist p st rows true)
    (leave p st id).next =
      if peerDeparture p st key then (issue p t .stop {}).next else st.next := by
  simp only [leave,leaveKey,peerDeparture]
  split
  · rfl
  cases st.resolveHandleUri p id with
  | none => rfl
  | some k =>
    simp only [Option.any_some]
    by_cases hp : p.usesPeer k <;> simp only [hp, ↓reduceIte]
    · cases hdue : stopDue p ((st.holders.find? (·.uri == k)).map Holder.status |>.getD .off)
          (st.holders.find? (·.uri == k)).isSome (st.holders.filter (·.uri != k)).isEmpty with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold retire persist; split <;> rfl
    · cases hdue : (p.version == .v4 && p.remote && (st.holders.find? (·.uri == k)).isSome &&
          (st.holders.filter (·.uri != k)).isEmpty && st.leases.any (alive st.now ·.options) &&
          !st.calls.any (fun c => c.kind == .stop && c.phase != .superseded)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold retire persist; split <;> rfl

/-- No speculative handoff when the journal is full. -/
theorem full_journal (p : Policy) (s : Journal) (now j h : Nat) (k : Kind)
    (full : j ≤ s.pending.length) : reserveRelay p s now j h k = none := by
  simp [reserveRelay, guard, Nat.not_lt.mpr full]

/-- An empty peer aggregate on its own is insufficient authorization. -/
theorem no_stop_without_debt (p : Policy) (s : Journal) (now j h : Nat)
    (no : s.debt ≠ some .stop) : reserveRelay p s now j h .stop = none := by
  simp [reserveRelay,guard,no]

/-- A successful stop always reopens unmet demand. -/
theorem repair_stop (o g : Options) : repairFor (some o) .stop g = some .start := rfl

/-- Terminal attribution is consumed. Duplicate evidence has no further effect. -/
theorem unmatched (s : Journal) (p : Peer) (t id : Nat) (e : Option Uri) (g : Options)
    (h : s.pending.filter (·.id == id) = []) :
    confirmEffect s p t id e g = s := by simp [confirmEffect, h]

/-- No retry extends the original deadline. -/
theorem retry_deadline (t d n i cap k : Nat) (h : backoff t d n i cap = some k) : k ≤ d := by
  unfold backoff at h
  split at h <;> simp_all

/-- A stale boot image cannot regress the transmission counter. -/
theorem stale_boot (s : Journal) (auth clockTrusted : Bool) (b n f : Nat) (h : s.next < f) :
    restoreBoot s auth clockTrusted b n f = none := by
  simp [restoreBoot, guard, Nat.not_le.mpr h]

/-- A concurrent update invalidates even a completed empty fetch. -/
theorem concurrent_change (s x : Snapshot) (r cap : Nat) (n c : Bool) (h : s.revision ≠ r) :
    replaceSnapshot s x r n c cap = none := by simp [replaceSnapshot, guard, h]

/-- Closing the listener revokes all pending dynamic routes. -/
theorem closed_observer (s : Snapshot) (o : Uri) (b : Nat) (a : Bool) (xs : List Uri) :
    noticesFor s o b a false xs = [] := by simp [noticesFor]

/-- Method identity cannot authenticate a reset. -/
theorem reset_fence (p : Policy) (t : Option (Int × Int)) : methodGate p 9 false t = false := by
  cases hv : p.version <;> simp [methodGate,hv]

private def topic : Uri := ⟨"b",1,1,1,32768⟩
private def a : Attempt := ⟨0,0,1,topic,.start,{},10⟩
private def success (s : Journal) (id : Nat) :=
  confirmEffect s .unordered 10 id (some topic) {}
private def later := { a with id := 1, command := 1, kind := .stop }

/-- A regressive tick (below `st.now` or below `s.clock`) cannot age holders or create a stop. -/
theorem age_order (p : Policy) (s : Journal) (st : State) (now : Nat)
    (h : now < st.now) : ageIntent p s st now = (s,st) := by
  have hlt : now < max st.now s.clock := by omega
  simp [ageIntent, updateIntent, hlt]

private theorem leaseBound_retire_activeAt (b : LeaseBound) (now : Nat) :
    (b.retire now).activeAt now = b.activeAt now := by
  cases b with
  | none => rfl
  | indefinite => rfl
  | finite e =>
    by_cases h : e < now
    · simp [LeaseBound.retire, LeaseBound.activeAt, h, Nat.not_le.mpr h]
    · simp [LeaseBound.retire, LeaseBound.activeAt, h, Nat.le_of_not_lt h]

private theorem residualRelease_retire (p : Policy) (s : Journal) (before after : State)
    (now : Nat) (cond : Bool) :
    residualRelease p
      { s with leaseBound := if cond then s.leaseBound.retire now else s.leaseBound }
      before after now =
    residualRelease p s before after now := by
  cases cond <;> simp [residualRelease, leaseBound_retire_activeAt]

private theorem reconcileState_holders (p : Policy) (s : Journal) (st : State) :
    (reconcileState p s st).holders =
      if s.untrustedFinite then st.holders.filter (·.options.expiry.isNone) else st.holders := by
  unfold reconcileState
  split <;> simp [retire_rows, persist]

private theorem advance_holders (p : Policy) (st : State) (now : Nat) :
    (advance p st now).holders = st.holders.filter (alive now ·.options) := by
  unfold advance
  split
  · simp only [issue, ageAll, retire_rows, persist]
    split <;> simp
  · simp [ageAll, retire_rows, persist]

private theorem advance_reconcile_empty (p : Policy) (s : Journal) (st : State) (now : Nat)
    (drained : (advance p st now).holders = []) :
    (advance p (reconcileState p s st) now).holders = [] := by
  rw [advance_holders, reconcileState_holders]
  rw [advance_holders] at drained
  split
  · exact List.filter_eq_nil_iff.mpr fun h hm =>
      (List.filter_eq_nil_iff.mp drained) h (List.mem_filter.mp hm).1
  · exact drained

private theorem ageIntent_fields (p : Policy) (s : Journal) (st : State) (now : Nat)
    (h : st.now ≤ now) (hclk : s.clock ≤ now) :
    let after := advance p (reconcileState p s st) now
    let wanted := (after.demand p).filter (·.status != .off)
    (ageIntent p s st now).1.untrustedFinite = false ∧
    (ageIntent p s st now).1.tracked = !after.holders.isEmpty ∧
    (ageIntent p s st now).1.demand =
      if wanted.isEmpty then none else some (aggregate p wanted) := by
  have hle : max st.now s.clock ≤ now := Nat.max_le.mpr ⟨h, hclk⟩
  unfold ageIntent updateIntent
  simp only [Nat.not_lt.mpr hle, ↓reduceIte]
  split <;> split <;> split <;> simp

/-- Aging carries prior debt, reconciles unvalidated pre-boot finite holders after an
untrusted restart, and clears reusable coverage whenever a stop is owed. -/
theorem age_agrees (p : Policy) (s : Journal) (st : State) (now : Nat)
    (h : st.now ≤ now) (hclk : s.clock ≤ now) :
    let base := reconcileState p s st
    let adv := advance p base now
    (ageIntent p s st now).2 =
      (if s.debt == some .stop || (expiryStopDue p base now || residualRelease p s st adv now)
       then { adv with established := none, remoteStatus := .off } else adv) ∧
    ((ageIntent p s st now).1.debt = some .stop ↔
      s.debt = some .stop ∨ (expiryStopDue p base now || residualRelease p s st adv now)) := by
  have hle : max st.now s.clock ≤ now := Nat.max_le.mpr ⟨h, hclk⟩
  unfold ageIntent updateIntent
  simp only [Nat.not_lt.mpr hle, ↓reduceIte]
  rw [residualRelease_retire]
  refine ⟨rfl, ?_⟩
  by_cases owed : s.debt = some .stop
  · simp [owed]
  · cases due : (expiryStopDue p (reconcileState p s st) now ||
        residualRelease p s st (advance p (reconcileState p s st) now) now)
    · by_cases hw :
          (((advance p (reconcileState p s st) now).demand p).filter
            (·.status != .off)).isEmpty = true <;>
        simp [hw, owed] <;> split <;> simp [owed]
    · simp [owed]

/-- Without active remote lease or residual evidence, aging agrees with `expiryStopDue`. -/
theorem age_ordered_agrees (p : Policy) (s : Journal) (st : State) (now : Nat)
    (noLease : s.leaseBound.activeAt now = false) (noDemand : s.demand.any (alive now) = false)
    (noResidual : st.leases.any (alive now ·.options) = false)
    (h : st.now ≤ now) (hclk : s.clock ≤ now) :
    let base := reconcileState p s st
    let adv := advance p base now
    (ageIntent p s st now).2 =
      (if s.debt == some .stop || expiryStopDue p base now then
        { adv with established := none, remoteStatus := .off } else adv) ∧
    ((ageIntent p s st now).1.debt = some .stop ↔
      s.debt = some .stop ∨ expiryStopDue p base now) := by
  simpa [residualRelease, noLease, noDemand, noResidual] using age_agrees p s st now h hclk

/-- If the RPC expires first, an unexpired request still needs release at
final holder expiry on either peer ordering, even if the service has no copy of its lease. -/
theorem pruned_start_needs_stop (p : Policy) (s : Journal) (st : State) (t now : Nat)
    (remote : p.remote = true) (sent : s.next ≠ 0) (live : s.demand.any (alive now) = true)
    (pruned : (expireCommands s t).pending = []) (forward : st.now ≤ now)
    (hclk : s.clock ≤ now) (ht : t ≤ now)
    (holders : st.holders.isEmpty = false) (last : (advance p st now).holders.isEmpty = true) :
    (ageIntent p (expireCommands s t) st now).1.debt = some .stop := by
  have hclk' : (expireCommands s t).clock ≤ now := by
    simp only [expireCommands]
    exact Nat.max_le.mpr ⟨hclk, ht⟩
  apply (age_agrees p _ st now forward hclk').2.mpr
  right
  have next : (expireCommands s t).next ≠ 0 := sent
  have active : (expireCommands s t).demand.any (alive now) = true := live
  have hlast :
      (advance p (reconcileState p (expireCommands s t) st) now).holders.isEmpty = true := by
    rw [advance_reconcile_empty p _ st now (List.isEmpty_iff.mp last)]
    rfl
  simp [residualRelease, remote, next, active, pruned, holders, hlast]

private theorem reconcileState_now (p : Policy) (s : Journal) (st : State) :
    (reconcileState p s st).now = st.now := by
  unfold reconcileState
  dsimp only
  split
  · unfold retire persist; split <;> rfl
  · rfl

/-- A departure retains a required stop even if no second stop is due, and clears
reusable coverage whenever a stop is owed. -/
theorem leave_agrees (p : Policy) (s : Journal) (st : State) (id : Nat)
    (hclk : s.clock ≤ st.now) :
    let base := reconcileState p s st
    let lv := leave p base id
    (leaveIntent p s st id).2 =
      (if s.debt == some .stop ||
          (peerDeparture p base (base.resolveHandleUri p id) || residualRelease p s st lv st.now)
       then { lv with established := none, remoteStatus := .off } else lv) ∧
    ((leaveIntent p s st id).1.debt = some .stop ↔ s.debt = some .stop ∨
      (peerDeparture p base (base.resolveHandleUri p id) || residualRelease p s st lv st.now)) := by
  have hmax : max st.now s.clock = st.now := Nat.max_eq_left hclk
  have hnow : ¬ (reconcileState p s st).now < st.now := by rw [reconcileState_now]; exact Nat.lt_irrefl _
  unfold leaveIntent updateIntent
  simp only [hmax, Nat.lt_irrefl, hnow, ↓reduceIte]
  rw [residualRelease_retire]
  refine ⟨rfl, ?_⟩
  by_cases owed : s.debt = some .stop
  · simp [owed]
  · cases due :
        (peerDeparture p (reconcileState p s st)
          ((reconcileState p s st).resolveHandleUri p id) ||
        residualRelease p s st (leave p (reconcileState p s st) id) st.now)
    · by_cases hw :
          (((leave p (reconcileState p s st) id).demand p).filter
            (·.status != .off)).isEmpty = true <;>
        simp [hw, owed] <;> split <;> simp [owed]
    · simp [owed]

/-- Without active remote lease or residual evidence, departure agrees with `peerDeparture`. -/
theorem leave_ordered_agrees (p : Policy) (s : Journal) (st : State) (id : Nat)
    (hclk : s.clock ≤ st.now)
    (noLease : s.leaseBound.activeAt st.now = false) (noDemand : s.demand.any (alive st.now) = false)
    (noResidual : st.leases.any (alive st.now ·.options) = false) :
    let base := reconcileState p s st
    let lv := leave p base id
    (leaveIntent p s st id).2 =
      (if s.debt == some .stop || peerDeparture p base (base.resolveHandleUri p id) then
        { lv with established := none, remoteStatus := .off } else lv) ∧
    ((leaveIntent p s st id).1.debt = some .stop ↔
      s.debt = some .stop ∨ peerDeparture p base (base.resolveHandleUri p id)) := by
  simpa [residualRelease, noLease, noDemand, noResidual] using leave_agrees p s st id hclk

/-- Both aging and departure keep the same unconfirmed command and all its handoffs. -/
theorem intent_keeps_stop (p : Policy) (s : Journal) (st : State) (id : Option Nat) (now : Nat)
    (owed : s.debt = some .stop) :
    let t := (updateIntent p s st id now).1
    t.debt = some .stop ∧ t.command = s.command ∧ t.outbox = s.outbox ∧ t.pending = s.pending := by
  unfold updateIntent
  by_cases h : now < max st.now s.clock
  · simp [h, owed]
  · simp only [h, ↓reduceIte, owed, beq_self_eq_true, Bool.true_or]
    cases id <;> simp

private theorem retire_next (p : Policy) (s : State) : (retire p s).next = s.next := by
  unfold retire; split <;> rfl

private theorem retire_seq (p : Policy) (s : State) : (retire p s).seq = s.seq := by
  unfold retire; split <;> rfl

private theorem issue_counters_of (p : Policy) (s t : State) (k : Kind) (o : Options)
    (hn : t.next = s.next) (hs : t.seq = s.seq) :
    s.next ≤ (issue p t k o).next ∧ s.seq ≤ (issue p t k o).seq ∧
      (s.seq = s.next → (issue p t k o).seq = (issue p t k o).next) := by
  rw [← hn, ← hs]
  cases h : encodeCall p (newCall p t k o) <;> simp [issue, h]

private theorem advance_counters (p : Policy) (t : State) (now : Nat) :
    t.next ≤ (advance p t now).next ∧ t.seq ≤ (advance p t now).seq ∧
      (t.seq = t.next → (advance p t now).seq = (advance p t now).next) := by
  unfold advance; split
  · exact issue_counters_of p _ _ .stop {}
      (by simp [ageAll, retire_next, persist]) (by simp [ageAll, retire_seq, persist])
  · simp [ageAll, retire_next, retire_seq, persist]

private theorem leave_branch_counters (p : Policy) (t : State) (rows : List Holder) (due : Bool) :
    let u := if due then issue p (retire p (persist p t rows true)) .stop {}
             else retire p (persist p t rows true)
    t.next ≤ u.next ∧ t.seq ≤ u.seq ∧ (t.seq = t.next → u.seq = u.next) := by
  cases due with
  | true =>
    exact issue_counters_of p t _ .stop {}
      (by simp [retire_next, persist]) (by simp [retire_seq, persist])
  | false =>
    simp [retire_next, retire_seq, persist]

private theorem leave_counters (p : Policy) (t : State) (i : Nat) :
    t.next ≤ (leave p t i).next ∧ t.seq ≤ (leave p t i).seq ∧
      (t.seq = t.next → (leave p t i).seq = (leave p t i).next) := by
  unfold leave leaveKey; split
  · simp [invalid]
  · cases hk : t.resolveHandleUri p i with
    | none => simp [invalid]
    | some k => exact leave_branch_counters p t _ _

/-- Reconciling a directory carries the durable counter floor `s.next` onto both `next` and `seq`
without lowering a higher service counter, and preserves `seq = next` across `updateIntent`
(covering both `ageIntent` and `leaveIntent`). -/
theorem updateIntent_next_ge (p : Policy) (s : Journal) (st : State) (id : Option Nat)
    (now : Nat) (h : st.now ≤ now) (hclk : s.clock ≤ now) :
    let out := (updateIntent p s st id now).2
    s.next ≤ out.next ∧ st.next ≤ out.next ∧
      s.next ≤ out.seq ∧ st.seq ≤ out.seq ∧
      (st.seq = st.next → out.seq = out.next) := by
  have hle : max st.now s.clock ≤ now := Nat.max_le.mpr ⟨h, hclk⟩
  have hrec : (reconcileState p s st).next = max st.next s.next ∧
      (reconcileState p s st).seq = max st.seq s.next := by
    unfold reconcileState; dsimp only; split <;> simp [retire_next, retire_seq, persist]
  suffices hstep :
      (reconcileState p s st).next ≤ (updateIntent p s st id now).2.next ∧
      (reconcileState p s st).seq ≤ (updateIntent p s st id now).2.seq ∧
      ((reconcileState p s st).seq = (reconcileState p s st).next →
        (updateIntent p s st id now).2.seq = (updateIntent p s st id now).2.next) by
    rcases hrec with ⟨hn, hs⟩
    rcases hstep with ⟨hgn, hgs, heq⟩
    refine ⟨Nat.le_trans (Nat.le_max_right _ _) (hn ▸ hgn),
      Nat.le_trans (Nat.le_max_left _ _) (hn ▸ hgn),
      Nat.le_trans (Nat.le_max_right _ _) (hs ▸ hgs),
      Nat.le_trans (Nat.le_max_left _ _) (hs ▸ hgs), fun hst => heq ?_⟩
    rw [hs, hn, hst]
  have hclr : ∀ (cond : Bool) (u : State),
      (if cond = true then ({ u with established := none, remoteStatus := .off } : State) else u).next = u.next ∧
      (if cond = true then ({ u with established := none, remoteStatus := .off } : State) else u).seq = u.seq := by
    intro cond u; cases cond <;> exact ⟨rfl, rfl⟩
  unfold updateIntent; simp only [Nat.not_lt.mpr hle, ↓reduceIte]
  cases id with
  | none =>
    dsimp only
    rw [(hclr _ _).1, (hclr _ _).2]
    exact advance_counters p (reconcileState p s st) now
  | some i =>
    dsimp only
    by_cases hlt : (reconcileState p s st).now < now
    · simp only [hlt, ↓reduceIte]
      rw [(hclr _ _).1, (hclr _ _).2]
      have ha := advance_counters p (reconcileState p s st) now
      have hl := leave_counters p (advance p (reconcileState p s st) now) i
      exact ⟨Nat.le_trans ha.1 hl.1, Nat.le_trans ha.2.1 hl.2.1, fun hsq => hl.2.2 (ha.2.2 hsq)⟩
    · simp only [hlt, ↓reduceIte]
      rw [(hclr _ _).1, (hclr _ _).2]
      exact leave_counters p (reconcileState p s st) i

/-- Expiry preserves the stop. Only losing a competing start or clearing a pre-reboot start barrier
changes its command. -/
theorem expire_keeps_stop (s : Journal) (t : Nat) (owed : s.debt = some .stop) :
    (expireCommands s t).debt = some .stop ∧ (expireCommands s t).command =
      if s.quiesceUntil.any (· < t) ||
          s.pending.any (fun a => a.kind == .start && !(a.boot == s.boot && t ≤ a.due))
      then s.command + 1 else s.command := by
  simp [expireCommands, owed]

/-- Pruning even a superseded start fences stops issued while it was unsettled. -/
theorem expired_start_fences_stop (s : Journal) (now : Nat) (owed : s.debt = some .stop)
    (lost : ∃ a ∈ s.pending, a.kind = .start ∧ (a.boot ≠ s.boot ∨ a.due < now)) :
    let t := expireCommands s now
    t.debt = some .stop ∧ t.command = s.command + 1 ∧ t.outbox = [] := by
  simp [expireCommands, owed, lost]

/-- Once no holder remains, losing the last evidence of a start requires cleanup
unless a current stop has already settled. -/
theorem expired_start_needs_stop (s : Journal) (now : Nat) (empty : s.demand = none)
    (untracked : s.tracked = false) (openCmd : s.command ∉ s.settled)
    (lost : ∃ a ∈ s.pending, a.kind = .start ∧ (a.boot ≠ s.boot ∨ a.due < now)) :
    let t := expireCommands s now
    t.debt = some .stop ∧ t.command = s.command + 1 ∧ t.outbox = [] ∧
      finishShutdown t 0 0 none = none := by
  simp [expireCommands, empty, untracked, openCmd, lost, finishShutdown, Journal.needsOwner, guard]

/-- No older start or stop can displace a required stop, for either peer ordering. -/
theorem superseded_keeps_stop (s : Journal) (peer : Peer) (now id : Nat) (echo : Option Uri)
    (g : Options) (a : Attempt) (hit : s.pending.filter (·.id == id) = [a])
    (stale : a.command ≠ s.command) (owed : s.debt = some .stop) :
    let t := confirmEffect s peer now id echo g
    t.debt = some .stop ∧
      ((peer ≠ .unordered ∨ a.kind ≠ .start) → t.command = s.command ∧ t.outbox = s.outbox) := by
  cases peer <;> simp [confirmEffect,hit,stale,owed] <;> split <;> (try split) <;> simp_all

/-- An attributable unordered start fences every stop issued before its reply. -/
theorem unordered_start_fences_stop (s : Journal) (now id : Nat) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (start : a.kind = .start) (owed : s.debt = some .stop) :
    let t := confirmEffect s .unordered now id (some a.topic) g
    t.debt = some .stop ∧ t.command = s.command + 1 ∧ t.outbox = [] := by
  simp [confirmEffect,hit,boot,Nat.not_lt.mpr fresh,start,owed]

/-- Authenticated recovery fences all prior attempts. An unsettled stop takes precedence over
both finite and indefinite demand, even with only a queued record. -/
theorem restore_keeps_stop (s t : Journal) (auth clockTrusted : Bool) (b n f : Nat)
    (owed : s.debt = some .stop ∨
      (∃ a ∈ s.pending, a.kind = .stop ∧ a.command ∉ s.settled) ∨
      (∃ a ∈ s.outbox, a.kind = .stop ∧ a.command ∉ s.settled))
    (ok : restoreBoot s auth clockTrusted b n f = some t) :
    t.debt = some .stop ∧ t.boot = b ∧ t.command = s.command + 1 ∧
      t.pending = [] ∧ t.outbox = [] ∧ t.next = s.next := by
  have stop : (s.debt == some .stop ||
      s.pending.any (fun a => a.kind == .stop && !s.settled.contains a.command) ||
      s.outbox.any (fun a => a.kind == .stop && !s.settled.contains a.command)) = true := by
    simpa [or_assoc] using owed
  simp only [restoreBoot, stop, ↓reduceIte, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  subst t
  simp

/-- New starts wait until the stop is actually confirmed. -/
theorem stop_blocks_start (p : Policy) (s : Journal) (now j h : Nat)
    (owed : s.debt = some .stop) : reserveRelay p s now j h .start = none := by
  simp [reserveRelay, guard, owed]

/-- An ownerless shutdown cannot discard a stop, even after listeners and callbacks drain. -/
theorem stop_blocks_shutdown (s : Journal) (l c : Nat) (owed : s.debt = some .stop) :
    finishShutdown s l c none = none := by
  simp [finishShutdown, Journal.needsOwner, guard, owed, bind, Option.bind]
  split <;> rfl

/-- Even an attributable current stop cannot settle across an unsettled unordered start. -/
theorem unordered_stop_waits_for_start (s : Journal) (now id : Nat) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (current : a.command = s.command) (stop : a.kind = .stop) (owed : s.debt = some .stop)
    (pending : (s.pending.filter (·.id != id)).any (·.kind == .start) = true) :
    let t := confirmEffect s .unordered now id (some a.topic) g
    t.debt = some .stop ∧ t.command = s.command + 1 ∧ t.outbox = [] ∧
      t.pending = s.pending.filter (·.id != id) ∧ finishShutdown t 0 0 none = none := by
  simp [confirmEffect, hit, boot, Nat.not_lt.mpr fresh, current, stop, owed, pending,
    finishShutdown, Journal.needsOwner, guard]

/-- A surviving direct client protects against both premature release and
ownerless shutdown after the last attempt expired. -/
theorem tracked_needs_owner (s : Journal) (tracked : s.tracked = true)
    (sent : s.next ≠ 0) (openCmd : s.command ∉ s.settled) :
    finishShutdown s 0 0 none = none := by
  simp [finishShutdown, Journal.needsOwner, guard, tracked, sent, openCmd]

/-- Retained StopRecords correspond to real transmitted attempts. -/
theorem stop_witness (s : Journal) (r : StopRecord) (h : r ∈ stopRecords s) :
    ∃ a ∈ s.pending, a.kind = .stop ∧ a.id = r.id ∧ a.due = r.rpcDue := by
  simp [stopRecords] at h
  obtain ⟨a,mem,eq⟩ := h
  refine ⟨a,mem,?_⟩
  obtain ⟨hk,rfl⟩ := eq
  exact ⟨hk,rfl,rfl⟩

/-- The current boot and deadline fence every retained attempt. -/
theorem retained_until (s : Journal) (t : Nat) (a : Attempt)
    (h : a ∈ (expireCommands s t).pending) : a.boot = s.boot ∧ t ≤ a.due := by
  simp [expireCommands] at h
  exact h.2

/-- When an unsettled command expires, retry live demand as a start.
An otherwise tracked client prevents a missing demand from manufacturing a stop. -/
theorem tracked_expiry (s : Journal) (now : Nat) (tracked : s.tracked = true)
    (clear : s.debt = none)
    (expired : ∃ a ∈ s.pending, a.command = s.command ∧ (a.boot ≠ s.boot ∨ a.due < now) ∧
      a.command ∉ s.settled) :
    (expireCommands s now).debt = if s.demand.isSome then some .start else none := by
  have ex : s.pending.any (fun a => a.command == s.command &&
      !(a.boot == s.boot && now ≤ a.due) && !s.settled.contains a.command) = true := by
    obtain ⟨a,mem,cmd,late,unsettled⟩ := expired
    refine List.any_eq_true.mpr ⟨a,mem,?_⟩
    rcases late with h | h <;> simp_all
  simp only [expireCommands, ex, clear, tracked]
  cases s.demand <;> simp

/-- No unauthenticated command reaches the method table. -/
theorem authentication (p : Policy) (s : State) (u : Uri) (id h o b : Nat) (e : Event) :
    handleMethod p s false u id h o b e = none := by simp [handleMethod,guard]

/-- Caller-visible relay and storage identities coincide. -/
theorem pending_id (p : Policy) (s : Journal) (a : Attempt) (c : Call) (r : Relay)
    (ok : pendingCall p s a = some (c,r)) : c.id = a.id ∧ c.rpcDue = a.due := by
  simp [pendingCall,guard,bind,Option.bind] at ok
  split at ok <;> simp_all
  split at ok <;> simp_all
  obtain ⟨rfl,rfl⟩ := ok
  exact ⟨rfl,rfl⟩

/-- Neither disconnect nor listener removal constitutes a positive stop. -/
theorem unresolved (s : Journal) (k : Kind) (h : s.debt = some k) :
    finishShutdown s 0 0 none = none := by simp [finishShutdown,Journal.needsOwner,guard,h]

/-- A stale recovery image cannot be installed, even with an empty history. -/
theorem monotone_boot (n f t c : Nat) (d : Option Nat) (xs : List (Nat × Nat)) (h : n ≤ f) :
    recoverDedup n f t d c xs = none := by simp [recoverDedup,guard,Nat.not_lt.mpr h]

/-- One attributable attempt cannot settle twice or cause a second repair. -/
theorem duplicate_no_effect (s : Journal) (p : Peer) (now id : Nat) (echo : Option Uri)
    (g : Options) :
    let next := confirmEffect s p now id echo g
    confirmEffect next p now id echo g = next := by
  have cleared : (s.pending.filter (·.id != id)).filter (·.id == id) = [] := by
    simp [List.filter_filter,List.filter_eq_nil_iff]
  generalize h : confirmEffect s p now id echo g = next
  by_cases same : next = s
  · rw [same]
    exact h.trans same
  have moved : next.pending = s.pending.filter (·.id != id) := by
    unfold confirmEffect at h
    split at h
    · cases p <;> dsimp only at h <;> split at h
      all_goals first | exact False.elim (same h.symm) |
                          split at h <;> split at h <;> rw [← h]
    · exact False.elim (same h.symm)
  simp only [confirmEffect,moved,cleared]

/-- A notification cannot race ahead of or lag behind its page. -/
theorem notice_revision (s n : Snapshot) (start rev cap : Nat) (x done a l : Bool)
    (ts : List Uri) (bad : rev ≠ n.revision) :
    installRevision s n start rev cap x done a l ts = none := by
  simp [installRevision, guard, bad]

/-- Even an empty page needs negotiated, comparable revisions. -/
theorem unversioned_page (s n : Snapshot) (start rev cap : Nat) (done a l : Bool)
    (ts : List Uri) : installRevision s n start rev cap false done a l ts = none := by
  have no : replaceSnapshot s n start false done cap = none := by simp [replaceSnapshot, guard]
  simp [installRevision, no, guard]

/-! ### Pre-reboot quiescence barrier and settled-stop sibling deduplication -/

/-- Exact case split for `quiesceAt` on the shared monotonic Unix-millisecond clock. -/
theorem quiesceAt_cases (lastClock now d : Nat) :
    (d < now → quiesceAt lastClock now true (some d) = none) ∧
    (now ≤ d → quiesceAt lastClock now true (some d) = some d) ∧
    (d < lastClock → quiesceAt lastClock now false (some d) = none) ∧
    (lastClock ≤ d → quiesceAt lastClock now false (some d) = some (now + (d - lastClock))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [quiesceAt, guard, Nat.not_le.mpr h]
  · simp [quiesceAt, guard, h]
  · simp [quiesceAt, guard, Nat.not_le.mpr h]
  · simp [quiesceAt, guard, h]

/-- Physical lower bound, ceiling, and clearing characterization of `quiesceAt` when
`lastClock ≤ now`. -/
theorem quiesceAt_upper_bound (lastClock now d : Nat) (clockTrusted : Bool)
    (mono : lastClock ≤ now) :
    (d < lastClock → quiesceAt lastClock now clockTrusted (some d) = none) ∧
    (clockTrusted = true → d < now → quiesceAt lastClock now clockTrusted (some d) = none) ∧
    (∀ q, quiesceAt lastClock now clockTrusted (some d) = some q →
      d ≤ q ∧ q ≤ now + (d - lastClock)) := by
  refine ⟨fun h => ?_, fun ht h => ?_, fun q hq => ?_⟩
  · cases clockTrusted
    · simp [quiesceAt, guard, Nat.not_le.mpr h]
    · simp [quiesceAt, guard, Nat.not_le.mpr (Nat.lt_of_lt_of_le h mono)]
  · subst ht
    simp [quiesceAt, guard, Nat.not_le.mpr h]
  · cases clockTrusted with
    | false =>
      by_cases hcd : lastClock ≤ d
      · simp only [(quiesceAt_cases lastClock now d).2.2.2 hcd, Option.some.injEq] at hq
        omega
      · simp [(quiesceAt_cases lastClock now d).2.2.1 (Nat.lt_of_not_le hcd)] at hq
    | true =>
      by_cases hnd : now ≤ d
      · simp only [(quiesceAt_cases lastClock now d).2.1 hnd, Option.some.injEq] at hq
        omega
      · simp [(quiesceAt_cases lastClock now d).1 (Nat.lt_of_not_le hnd)] at hq

private theorem foldl_maxDue_ge (xs : List Attempt) (init : Option Nat) (b : Nat)
    (hinit : ∃ m, init = some m ∧ b ≤ m) :
    ∃ m, xs.foldl (fun acc a => some (acc.elim a.due (max · a.due))) init = some m ∧ b ≤ m := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    obtain ⟨m, rfl, hbm⟩ := hinit
    exact ih (some (max m x.due)) ⟨max m x.due, rfl, Nat.le_trans hbm (Nat.le_max_left m x.due)⟩

private theorem foldl_maxDue_mem (xs : List Attempt) (init : Option Nat) (a : Attempt)
    (hmem : a ∈ xs) :
    ∃ m, xs.foldl (fun acc x => some (acc.elim x.due (max · x.due))) init = some m ∧ a.due ≤ m := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons x xs ih =>
    cases hmem with
    | head =>
      cases init with
      | none => exact foldl_maxDue_ge xs (some a.due) a.due ⟨a.due, rfl, Nat.le_refl _⟩
      | some v =>
        exact foldl_maxDue_ge xs (some (max v a.due)) a.due
          ⟨max v a.due, rfl, Nat.le_max_right v a.due⟩
    | tail _ h => exact ih _ h

private theorem foldl_maxDue_le (xs : List Attempt) (init : Option Nat) (bound : Nat)
    (hinit : init.all (· ≤ bound) = true) (hxs : ∀ a ∈ xs, a.due ≤ bound) :
    ∀ m, xs.foldl (fun acc x => some (acc.elim x.due (max · x.due))) init = some m → m ≤ bound := by
  induction xs generalizing init with
  | nil =>
    intro m hm
    simp at hm
    rw [hm] at hinit
    simpa using hinit
  | cons x xs ih =>
    intro m hm
    have hx : x.due ≤ bound := hxs x (List.mem_cons_self ..)
    have hnext : (some (init.elim x.due (max · x.due))).all (· ≤ bound) = true := by
      cases init with
      | none => simpa using hx
      | some v =>
        have hv : v ≤ bound := by simpa using hinit
        simpa [Nat.max_le] using ⟨hv, hx⟩
    exact ih _ hnext (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) m hm

/-- Any pending or queued attempt of kind `k`, or any prior barrier of kind `k`, establishes a lower
bound on `maxDue s k`. -/
theorem maxDue_bounds (s : Journal) (k : Kind) :
    (∀ a ∈ s.pending ++ s.outbox, a.kind = k → ∃ m, maxDue s k = some m ∧ a.due ≤ m) ∧
    (∀ b, (match k with | .start => s.quiesceUntil | .stop => s.quiesceStopUntil) = some b →
      ∃ m, maxDue s k = some m ∧ b ≤ m) := by
  constructor
  · intro a hmem hkind
    exact foldl_maxDue_mem _ _ a (List.mem_filter.mpr ⟨hmem, by simp [hkind]⟩)
  · intro b hb
    cases k <;> exact foldl_maxDue_ge _ _ b ⟨b, hb, Nat.le_refl _⟩

/-- Upper bound on `maxDue s k` when every attempt and carried barrier of kind `k` is bounded. -/
theorem maxDue_le (s : Journal) (k : Kind) (bound : Nat)
    (hPrior : (match k with | .start => s.quiesceUntil | .stop => s.quiesceStopUntil).all
      (· ≤ bound) = true)
    (hAttempts : ∀ a ∈ s.pending ++ s.outbox, a.kind = k → a.due ≤ bound) :
    ∀ m, maxDue s k = some m → m ≤ bound := by
  apply foldl_maxDue_le _ _ bound hPrior
  intro a ha
  obtain ⟨hmem, hkind⟩ := List.mem_filter.mp ha
  exact hAttempts a hmem (by simpa using hkind)

/-- An active pre-reboot start barrier blocks ownerless shutdown even after listeners drain. -/
theorem barrier_blocks_shutdown (s : Journal) (l c b : Nat) (hb : s.quiesceUntil = some b) :
    finishShutdown s l c none = none := by
  simp [finishShutdown, Journal.needsOwner, guard, hb, bind, Option.bind]
  split <;> rfl

/-- On an unordered peer, a current stop cannot settle while a pre-reboot start barrier is active:
debt stays `.stop`, the command advances, outbox clears, and ownerless shutdown stays blocked. -/
theorem barrier_blocks_unordered_stop (s : Journal) (now id b : Nat) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (current : a.command = s.command) (stop : a.kind = .stop) (owed : s.debt = some .stop)
    (barrier : s.quiesceUntil = some b) :
    let t := confirmEffect s .unordered now id (some a.topic) g
    t.debt = some .stop ∧ t.command = s.command + 1 ∧ t.outbox = [] ∧
      t.quiesceUntil = some b ∧ finishShutdown t 0 0 none = none := by
  simp [confirmEffect, hit, boot, Nat.not_lt.mpr fresh, current, stop, owed, barrier,
    finishShutdown, Journal.needsOwner, guard]

/-- Clearing an expired pre-reboot start barrier while stop debt is owed fences every
pre-quiescence stop and still requires a causally later post-quiescence stop before shutdown. -/
theorem expired_barrier_fences_stop (s : Journal) (now b : Nat) (owed : s.debt = some .stop)
    (barrier : s.quiesceUntil = some b) (past : b < now) :
    let t := expireCommands s now
    t.quiesceUntil = none ∧ t.debt = some .stop ∧ t.command = s.command + 1 ∧ t.outbox = [] ∧
      finishShutdown t 0 0 none = none := by
  simp [expireCommands, owed, barrier, past, finishShutdown, Journal.needsOwner, guard]

/-- Rebooting with an in-flight attempt or prior barrier of kind `k` whose deadline `d` is still
live (`now ≤ d` when `clockTrusted = true`, or `s.clock ≤ d` when `clockTrusted = false`) retains
a durable barrier `q ≥ d` on the new boot (and blocks ownerless shutdown when `k = .start`). -/
theorem restore_retains_barrier (s t : Journal) (auth clockTrusted : Bool) (b now f d : Nat)
    (k : Kind)
    (witness : (∃ a ∈ s.pending ++ s.outbox, a.kind = k ∧ d ≤ a.due) ∨
      ∃ prior, (match k with | .start => s.quiesceUntil | .stop => s.quiesceStopUntil) =
        some prior ∧ d ≤ prior)
    (live : if clockTrusted then now ≤ d else s.clock ≤ d)
    (ok : restoreBoot s auth clockTrusted b now f = some t) :
    ∃ q, (match k with | .start => t.quiesceUntil | .stop => t.quiesceStopUntil) = some q ∧
      d ≤ q ∧ (clockTrusted = false → now + (d - s.clock) ≤ q) ∧
      (k = .start → finishShutdown t 0 0 none = none) := by
  have hm : ∃ m, maxDue s k = some m ∧ d ≤ m := by
    rcases witness with ⟨a, hmem, hkind, hda⟩ | ⟨prior, hprior, hdp⟩
    · obtain ⟨m, hm, ham⟩ := (maxDue_bounds s k).1 a hmem hkind
      exact ⟨m, hm, Nat.le_trans hda ham⟩
    · obtain ⟨m, hm, hpm⟩ := (maxDue_bounds s k).2 prior hprior
      exact ⟨m, hm, Nat.le_trans hdp hpm⟩
  obtain ⟨m, hmax, hdm⟩ := hm
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  have hmono : s.clock ≤ now := by
    rename_i hg
    exact hg.2.2.1
  subst t
  cases clockTrusted with
  | true =>
    have hnm : now ≤ m := Nat.le_trans live hdm
    refine ⟨m, ?_, hdm, fun h => by simp at h, ?_⟩
    · cases k <;> simp [hmax, quiesceAt, guard, hnm]
    · rintro rfl
      simp [finishShutdown, Journal.needsOwner, guard, hmax, quiesceAt, hnm]
  | false =>
    have hcm : s.clock ≤ m := Nat.le_trans live hdm
    have hsub : d - s.clock ≤ m - s.clock := Nat.sub_le_sub_right hdm s.clock
    refine ⟨now + (m - s.clock), ?_, by omega, fun _ => Nat.add_le_add_left hsub now, ?_⟩
    · cases k <;> simp [hmax, quiesceAt, guard, hcm]
    · rintro rfl
      simp [finishShutdown, Journal.needsOwner, guard, hmax, quiesceAt, hcm]

/-- Upper-bound, physical lower-bound, and clearing theorem for `quiesceUntil`/`quiesceStopUntil`
across `restoreBoot` on the shared monotonic Unix-millisecond clock. -/
theorem restore_barrier_upper_bound (s t : Journal) (auth clockTrusted : Bool)
    (b now f rawMax : Nat) (k : Kind) (hmax : maxDue s k = some rawMax)
    (ok : restoreBoot s auth clockTrusted b now f = some t) :
    let bar := match k with | .start => t.quiesceUntil | .stop => t.quiesceStopUntil
    (rawMax < s.clock → bar = none) ∧
    (clockTrusted = true → rawMax < now → bar = none) ∧
    (∀ q, bar = some q → rawMax ≤ q ∧ q ≤ now + (rawMax - s.clock)) := by
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  have hmono : s.clock ≤ now := by
    rename_i hg
    exact hg.2.2.1
  subst t
  cases k <;> simpa [hmax] using quiesceAt_upper_bound s.clock now rawMax clockTrusted hmono

/-- Deadline-bounded corollary for `quiesceUntil`/`quiesceStopUntil`: when every pre-reboot attempt
and carried barrier of kind `k` lies within `s.clock + D`, any restored barrier stays within
`now + D` and drops immediately when `clockTrusted = true` and `s.clock + D < now`. -/
theorem restore_barrier_le_deadline (s t : Journal) (auth clockTrusted : Bool)
    (b now f D : Nat) (k : Kind)
    (hPrior : (match k with | .start => s.quiesceUntil | .stop => s.quiesceStopUntil).all
      (· ≤ s.clock + D) = true)
    (hAttempts : ∀ a ∈ s.pending ++ s.outbox, a.kind = k → a.due ≤ s.clock + D)
    (ok : restoreBoot s auth clockTrusted b now f = some t) :
    let bar := match k with | .start => t.quiesceUntil | .stop => t.quiesceStopUntil
    (∀ q, bar = some q → q ≤ now + D) ∧
    (clockTrusted = true → s.clock + D < now → bar = none) := by
  cases hm : maxDue s k with
  | none =>
    simp only [restoreBoot, guard, bind, Option.bind] at ok
    split at ok <;> simp_all
    subst t
    cases k <;> simp [hm, quiesceAt]
  | some m =>
    have hle : m ≤ s.clock + D := maxDue_le s k (s.clock + D) hPrior hAttempts m hm
    have hrem : m - s.clock ≤ D := by omega
    obtain ⟨_, hclear, hub⟩ := restore_barrier_upper_bound s t auth clockTrusted b now f m k hm ok
    cases k with
    | start =>
      exact ⟨fun q hq => Nat.le_trans (hub q hq).2 (Nat.add_le_add_left hrem now),
        fun ht hgt => hclear ht (by omega)⟩
    | stop =>
      exact ⟨fun q hq => Nat.le_trans (hub q hq).2 (Nat.add_le_add_left hrem now),
        fun ht hgt => hclear ht (by omega)⟩

/-- Monotonic Unix-millisecond recovery rejects any clock rewind (`now < s.clock`). -/
theorem restore_rejects_clock_rewind (s : Journal) (auth clockTrusted : Bool) (b now f : Nat)
    (h : now < s.clock) : restoreBoot s auth clockTrusted b now f = none := by
  simp [restoreBoot, guard, Nat.not_le.mpr h]

/-- End-to-end transit quiescence soundness across `restoreBoot`: for any pre-reboot packet `c`
whose `rpcDue` is bounded by `maxDue s c.kind`, once the shared monotonic clock advances strictly
past the restored barrier (`t' ≥ now`), `applyPeer` drops `c` with zero peer or log mutation. -/
theorem restore_transit_quiescence_sound (p : Policy) (s t : Journal) (st' : State)
    (auth clockTrusted : Bool) (b now f d t' : Nat) (c : Call)
    (ok : restoreBoot s auth clockTrusted b now f = some t)
    (hmax : maxDue s c.kind = some d) (hdue : c.rpcDue ≤ d) (hnow : now ≤ t')
    (cleared : (if c.kind == .start then t.quiesceUntil else t.quiesceStopUntil).all (· < t') = true)
    (htime : t' ≤ st'.now) (hfind : st'.transit.find? (·.id == c.id) = some c) :
    c.rpcDue < st'.now ∧
      (applyPeer p st' c.id).peer = st'.peer ∧
      (applyPeer p st' c.id).log = st'.log := by
  have hbar : (match c.kind with | .start => t.quiesceUntil | .stop => t.quiesceStopUntil).all
      (· < t') = true := by
    cases hk : c.kind <;> simpa [hk] using cleared
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  have hmono : s.clock ≤ now := by
    rename_i hg
    exact hg.2.2.1
  subst t
  have hlt : c.rpcDue < st'.now := by
    cases clockTrusted with
    | true =>
      by_cases hnd : now ≤ d
      · have hdlt : d < t' := by
          cases hk : c.kind <;> rw [hk] at hmax
          · simpa [hk, hmax, (quiesceAt_cases s.clock now d).2.1 hnd] using hbar
          · simpa [hk, hmax, (quiesceAt_cases s.clock now d).2.1 hnd] using hbar
        omega
      · omega
    | false =>
      by_cases hcd : s.clock ≤ d
      · have hqlt : now + (d - s.clock) < t' := by
          cases hk : c.kind <;> rw [hk] at hmax
          · simpa [hk, hmax, (quiesceAt_cases s.clock now d).2.2.2 hcd] using hbar
          · simpa [hk, hmax, (quiesceAt_cases s.clock now d).2.2.2 hcd] using hbar
        omega
      · omega
  exact ⟨hlt, by simp [applyPeer, hfind, hlt], by simp [applyPeer, hfind, hlt]⟩

/-- Monotonic Unix-millisecond recovery preserves live wire expiries bit-for-bit when
`clockTrusted = true` and fails closed on finite demand when `clockTrusted = false`. -/
theorem restore_preserves_wire_expiry (s t : Journal) (auth clockTrusted : Bool)
    (b now f : Nat) (o' : Options)
    (ok : restoreBoot s auth clockTrusted b now f = some t)
    (want : t.demand = some o') :
    s.demand = some o' ∧ alive now o' = true ∧ (clockTrusted = false → o'.expiry = none) := by
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok
  · contradiction
  · injection ok with ht
    subst ht
    dsimp only at want
    cases hs : s.demand with
    | none => simp [hs] at want
    | some o =>
      cases hct : clockTrusted <;> cases hu : s.untrustedFinite
      all_goals
        simp only [hs, hct, hu, Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Option.filter_some] at want
        split at want
        · cases want
          rename_i hcond
          first
          | exact ⟨rfl, hcond, fun h => by cases h⟩
          | exact ⟨rfl, by simp [alive, Option.isNone_iff_eq_none.mp hcond],
              fun _ => Option.isNone_iff_eq_none.mp hcond⟩
        · cases want

/-- Already-expired finite demand (`e < now`, including `e < s.clock ≤ now`) is never revived by
`restoreBoot` regardless of `clockTrusted`. -/
theorem restore_retires_expired_demand (s t : Journal) (auth clockTrusted : Bool)
    (b now f e : Nat) (o : Options)
    (want : s.demand = some o) (fin : o.expiry = some e) (expired : e < now)
    (ok : restoreBoot s auth clockTrusted b now f = some t) :
    t.demand = none := by
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  subst t
  cases clockTrusted <;> cases s.untrustedFinite <;> simp [alive, fin, Nat.not_le.mpr expired]

/-- Clearing an expired pre-reboot stop barrier while demand survives and no stop is owed clears
the barrier, bumps `command`, drops stale outbox work, and opens `.start` debt so a fresh
post-quiescence start is authorized. -/
theorem expired_stop_barrier_refreshes_demand (s : Journal) (now b : Nat) (o : Options)
    (want : s.demand = some o) (noStop : s.debt ≠ some .stop)
    (barrier : s.quiesceStopUntil = some b) (past : b < now) :
    let t := expireCommands s now
    t.quiesceStopUntil = none ∧ t.debt = some .start ∧ t.command = s.command + 1 ∧
      t.outbox = [] := by
  simp [expireCommands, want, noStop, barrier, past]

/-- Pruning an expired unsettled `.stop` attempt (whose reply was lost) while demand survives and
no stop is owed also fences prior starts and opens `.start` debt. -/
theorem expired_unsettled_stop_refreshes_demand (s : Journal) (now : Nat) (o : Options)
    (want : s.demand = some o) (noStop : s.debt ≠ some .stop)
    (lost : ∃ a ∈ s.pending, a.kind = .stop ∧ (a.boot ≠ s.boot ∨ a.due < now) ∧
      a.command ∉ s.settled) :
    let t := expireCommands s now
    t.debt = some .start ∧ t.command = s.command + 1 ∧ t.outbox = [] := by
  obtain ⟨a, hmem, hkind, hlate, hunset⟩ := lost
  have hstop : s.pending.any (fun x => x.kind == .stop && !(x.boot == s.boot && now ≤ x.due) &&
      !s.settled.contains x.command) = true := by
    refine List.any_eq_true.mpr ⟨a, hmem, ?_⟩
    rcases hlate with h | h <;> simp_all
  simp only [expireCommands, hstop, want]
  simp [noStop]

/-- Clearing an expired pre-reboot stop barrier with no demand, no start barrier, no pending
attempts, and no debt creates zero spurious start or stop debt. -/
theorem expired_stop_barrier_no_spurious_start (s : Journal) (now b : Nat)
    (empty : s.demand = none) (noDebt : s.debt = none) (noStartBarrier : s.quiesceUntil = none)
    (noPending : s.pending = []) (barrier : s.quiesceStopUntil = some b) (past : b < now) :
    let t := expireCommands s now
    t.quiesceStopUntil = none ∧ t.debt = none ∧ t.command = s.command := by
  simp [expireCommands, empty, noDebt, noStartBarrier, noPending, barrier, past]

/-- Confirming an attributable superseded `.stop` attempt while newer stop debt is owed records
its logical command receipt in `settled` while preserving the newer stop debt, command fence,
and outbox (`req~usubscription-v4-remote-stale-stop-duplicate-no-repair-send~1`). -/
theorem superseded_stop_under_debt_records_settled (s : Journal) (peer : Peer) (now id : Nat)
    (echo : Option Uri) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (stale : a.command ≠ s.command) (stop : a.kind = .stop) (owed : s.debt = some .stop)
    (attr : match peer with
      | .unordered => echo = some a.topic
      | .ordered v => v = true ∧ echo.all (· == a.topic) = true) :
    let t := confirmEffect s peer now id echo g
    a.command ∈ t.settled ∧ t.debt = some .stop ∧ t.command = s.command ∧
      t.outbox = s.outbox ∧ t.pending = s.pending.filter (·.id != id) := by
  cases peer with
  | unordered =>
    by_cases hmem : a.command ∈ s.settled <;>
      simp [confirmEffect, hit, attr, boot, Nat.not_lt.mpr fresh, stale, stop, owed, hmem]
  | ordered v =>
    obtain ⟨rfl, hall⟩ := attr
    by_cases hmem : a.command ∈ s.settled <;>
      simp [confirmEffect, hit, hall, boot, Nat.not_lt.mpr fresh, stale, stop, owed, hmem]

/-- Confirming an attributable raced current `.stop` on an unordered peer records its logical
command receipt in `settled` while keeping stop debt, advancing `command`, and clearing the
outbox so a delayed retry sibling cannot trigger a duplicate repair later. -/
theorem raced_stop_under_debt_records_settled (s : Journal) (now id : Nat) (g : Options)
    (a : Attempt) (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot)
    (fresh : now ≤ a.due) (current : a.command = s.command) (stop : a.kind = .stop)
    (owed : s.debt = some .stop)
    (race : (s.pending.filter (·.id != id)).any (·.kind == .start) = true ∨
      s.quiesceUntil.isSome = true) :
    let t := confirmEffect s .unordered now id (some a.topic) g
    a.command ∈ t.settled ∧ t.debt = some .stop ∧ t.command = s.command + 1 ∧
      t.outbox = [] ∧ t.pending = s.pending.filter (·.id != id) := by
  rcases race with hpend | hbar
  · by_cases hmem : s.command ∈ s.settled <;>
      simp [confirmEffect, hit, boot, Nat.not_lt.mpr fresh, current, stop, owed, hpend, hmem]
  · by_cases hmem : s.command ∈ s.settled <;>
      simp [confirmEffect, hit, boot, Nat.not_lt.mpr fresh, current, stop, owed, hbar, hmem]

/-- No start relay may be reserved unless `.start` debt is actively owed. -/
theorem no_start_without_debt (p : Policy) (s : Journal) (now j h : Nat)
    (no : s.debt ≠ some .start) : reserveRelay p s now j h .start = none := by
  simp [reserveRelay, guard, no]

/-- Confirming a sibling attempt of an already-settled logical stop consumes only that attempt
from `pending` and `outbox` (retaining any remaining physical stop sibling's deadline in
`quiesceStopUntil` on an unordered peer), advancing `clock` while preserving `command`, `debt`,
`settled`, `leaseBound`, and unrelated outbox work
(`req~usubscription-v4-remote-stale-stop-duplicate-no-repair-send~1`). -/
theorem settled_stop_sibling_no_repair (s : Journal) (peer : Peer) (now id : Nat)
    (echo : Option Uri) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (stop : a.kind = .stop) (done : a.command ∈ s.settled) (noStop : s.debt ≠ some .stop)
    (attr : match peer with
      | .unordered => echo = some a.topic
      | .ordered v => v = true ∧ echo.all (· == a.topic) = true) :
    confirmEffect s peer now id echo g =
      { s with pending := s.pending.filter (·.id != id),
               outbox := s.outbox.filter (·.id != id),
               quiesceStopUntil :=
                 if peer == .unordered then
                   maxDue { s with pending := s.pending.filter (·.id != id), outbox := [] } .stop
                 else s.quiesceStopUntil,
               clock := max s.clock now } := by
  cases peer with
  | unordered =>
    simp [confirmEffect, hit, attr, boot, Nat.not_lt.mpr fresh, stop, done, noStop]
  | ordered v =>
    obtain ⟨rfl, hall⟩ := attr
    simp [confirmEffect, hit, hall, boot, Nat.not_lt.mpr fresh, stop, done, noStop]

/-- An unsettled stale stop on an unordered peer still repairs renewed demand once and marks its
logical command settled so any later sibling triggers zero additional repairs. -/
theorem unsettled_stale_stop_repairs_once (s : Journal) (now id : Nat) (g opts : Options)
    (a : Attempt) (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot)
    (fresh : now ≤ a.due) (stop : a.kind = .stop) (unsettled : a.command ∉ s.settled)
    (noStop : s.debt ≠ some .stop) (want : s.demand = some opts) :
    let z := confirmEffect s .unordered now id (some a.topic) g
    z.debt = some .start ∧ z.command = s.command + 1 ∧ z.outbox = [] ∧
      z.settled = a.command :: s.settled := by
  simp [confirmEffect, hit, boot, Nat.not_lt.mpr fresh, stop, unsettled, noStop, want, repairFor,
    Option.filter, Option.or]

/-! ### Stop-sibling quiescence, weaker-start expiry, and lease ownership -/

/-- Confirming any attributable `.stop` attempt on an unordered peer records a stop quiescence
barrier at least as late as every remaining pending `.stop` attempt, across all settlement and
debt branches. -/
theorem unordered_stop_records_sibling_barrier (s : Journal) (now id : Nat) (g : Options)
    (a b : Attempt) (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot)
    (fresh : now ≤ a.due) (stopA : a.kind = .stop)
    (memB : b ∈ s.pending) (neB : b.id ≠ id) (stopB : b.kind = .stop) :
    ∃ q, (confirmEffect s .unordered now id (some a.topic) g).quiesceStopUntil = some q ∧
      b.due ≤ q := by
  have hrest : b ∈ s.pending.filter (·.id != id) := List.mem_filter.mpr ⟨memB, by simp [neB]⟩
  have hmem : b ∈ ({ s with pending := s.pending.filter (·.id != id), outbox := [] } : Journal).pending ++
      ({ s with pending := s.pending.filter (·.id != id), outbox := [] } : Journal).outbox := by
    simp [hrest]
  obtain ⟨q, hq, hle⟩ := (maxDue_bounds
    { s with pending := s.pending.filter (·.id != id), outbox := [] } .stop).1 b hmem stopB
  refine ⟨q, ?_, hle⟩
  simp only [confirmEffect, hit, boot, Nat.not_lt.mpr fresh, stopA, beq_self_eq_true,
    bne_self_eq_false, decide_false, Bool.not_true, Bool.false_or, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte]
  split
  · split <;> exact hq
  · split <;> exact hq

/-- Settling a lone `.stop` attempt with no other pending stops and no prior stop barrier leaves
`quiesceStopUntil = none` (zero spurious post-quiescence refresh). -/
theorem single_stop_no_spurious_barrier (s : Journal) (now id : Nat) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (stopA : a.kind = .stop) (noPrior : s.quiesceStopUntil = none)
    (noOther : ∀ b ∈ s.pending, b.id ≠ id → b.kind ≠ .stop) :
    (confirmEffect s .unordered now id (some a.topic) g).quiesceStopUntil = none := by
  have hnil : (s.pending.filter (·.id != id)).filter (·.kind == .stop) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp hb
    simp [noOther b hmem (by simpa using hne)]
  have hbar : maxDue { s with pending := s.pending.filter (·.id != id), outbox := [] } .stop =
      none := by
    simp [maxDue, hnil, noPrior]
  simp only [confirmEffect, hit, boot, Nat.not_lt.mpr fresh, stopA, beq_self_eq_true,
    bne_self_eq_false, decide_false, Bool.not_true, Bool.false_or, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte]
  split
  · split <;> exact hbar
  · split <;> exact hbar

/-- Pruning an expired superseded `.start` attempt whose grant does not cover live demand
reopens `.start` debt, advances `command`, and clears the outbox when no stop is owed. -/
theorem expired_weaker_start_refreshes_demand (s : Journal) (now : Nat) (d : Options)
    (want : s.demand = some d) (noStop : s.debt ≠ some .stop)
    (lost : ∃ a ∈ s.pending, a.kind = .start ∧ (a.boot ≠ s.boot ∨ a.due < now) ∧
      covers a.grant d = false) :
    let t := expireCommands s now
    t.debt = some .start ∧ t.command = s.command + 1 ∧ t.outbox = [] := by
  obtain ⟨a, hmem, hkind, hlate, hweak⟩ := lost
  simp [expireCommands, want, noStop]
  refine ⟨fun _ _ _ hall => by simp [hall a hmem hkind hlate] at hweak,
    fun _ _ _ => ⟨a, hmem, hkind, hlate, hweak⟩,
    fun _ _ _ hall => by simp [hall a hmem hkind hlate] at hweak⟩

/-- Control: an expired superseded `.start` whose grant already covers live demand creates no
spurious refresh when no barrier, unsettled current command, or unsettled stop expired. -/
theorem expired_covering_start_no_spurious_refresh (s : Journal) (now : Nat) (d : Options)
    (want : s.demand = some d) (clear : s.debt = none)
    (noStartBarrier : s.quiesceUntil = none) (noStopBarrier : s.quiesceStopUntil = none)
    (noCurrentExpired : ∀ a ∈ s.pending, a.command = s.command → a.command ∉ s.settled →
      a.boot = s.boot ∧ now ≤ a.due)
    (noUnsettledStop : ∀ a ∈ s.pending, a.kind = .stop → a.command ∉ s.settled →
      a.boot = s.boot ∧ now ≤ a.due)
    (allCovering : ∀ a ∈ s.pending, a.kind = .start → (a.boot ≠ s.boot ∨ a.due < now) →
      covers a.grant d = true) :
    let t := expireCommands s now
    t.debt = none ∧ t.command = s.command := by
  have h1 : ∀ x ∈ s.pending, x.kind = .stop → (¬x.boot = s.boot ∨ x.due < now) →
      x.command ∈ s.settled := by
    intro x hx hk hlate
    by_cases hns : x.command ∈ s.settled
    · exact hns
    · obtain ⟨hb, hd⟩ := noUnsettledStop x hx hk hns
      rcases hlate with h | h <;> omega
  have h2 : ∀ x ∈ s.pending, x.command = s.command → (¬x.boot = s.boot ∨ x.due < now) →
      x.command ∈ s.settled := by
    intro x hx hc hlate
    by_cases hns : x.command ∈ s.settled
    · exact hns
    · obtain ⟨hb, hd⟩ := noCurrentExpired x hx hc hns
      rcases hlate with h | h <;> omega
  simp [expireCommands, want, clear, noStartBarrier, noStopBarrier]
  refine ⟨?_, h1, allCovering⟩
  split
  · rename_i h
    rcases h with ⟨x, hx, ⟨hk, hlate⟩, hns⟩ | ⟨x, hx, ⟨hk, hlate⟩, hcov⟩
    · exact False.elim (hns (h1 x hx hk hlate))
    · simp [allCovering x hx hk hlate] at hcov
  · split
    · rename_i h
      obtain ⟨x, hx, ⟨hc, hlate⟩, hns⟩ := h
      exact False.elim (hns (h2 x hx hc hlate))
    · rfl

/-- Stop-priority control: an expired weaker `.start` never displaces active `.stop` debt; it
fences the stop command and preserves `debt = some .stop`. -/
theorem expired_weaker_start_keeps_stop (s : Journal) (now : Nat) (d : Options)
    (owed : s.debt = some .stop)
    (lost : ∃ a ∈ s.pending, a.kind = .start ∧ (a.boot ≠ s.boot ∨ a.due < now) ∧
      covers a.grant d = false) :
    let t := expireCommands s now
    t.debt = some .stop ∧ t.command = s.command + 1 ∧ t.outbox = [] := by
  obtain ⟨a, hmem, hkind, hlate, _⟩ := lost
  exact expired_start_fences_stop s now owed ⟨a, hmem, hkind, hlate⟩

/-- Any non-empty remote lease bound blocks ownerless shutdown even after listeners drain. -/
theorem leaseBound_blocks_shutdown (s : Journal) (l c : Nat) (held : s.leaseBound ≠ .none) :
    finishShutdown s l c none = none := by
  simp [finishShutdown, Journal.needsOwner, guard, held, bind, Option.bind]
  split <;> rfl

/-- Reserving a remote `.start` retains the pending attempt and blocks ownerless shutdown. -/
theorem reserve_start_blocks_shutdown (p : Policy) (s t : Journal) (now j h : Nat)
    (ok : reserveRelay p s now j h .start = some t) :
    finishShutdown t 0 0 none = none := by
  simp only [reserveRelay, guard, bind, Option.bind] at ok
  split at ok
  · cases ok
  · cases hr : relay p.version p.host p.localInstance p.peerInstance p.topic .start
      (s.demand.getD {}) p.rpcDeadline with
    | none => simp [hr] at ok
    | some r =>
      simp [hr] at ok
      subst t
      simp [finishShutdown, Journal.needsOwner, guard]

/-- Confirming an attributable `.start` attempt joins the confirmed grant's expiry into
`leaseBound` across both stop-debt and normal branches. -/
theorem confirm_start_joins_leaseBound (s : Journal) (peer : Peer) (now id : Nat)
    (echo : Option Uri) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (start : a.kind = .start)
    (attr : match peer with
      | .unordered => echo = some a.topic
      | .ordered v => v = true ∧ echo.all (· == a.topic) = true) :
    (confirmEffect s peer now id echo g).leaseBound =
      s.leaseBound.join (LeaseBound.ofOptions g) := by
  cases peer with
  | unordered =>
    simp only [confirmEffect, hit, attr, boot, Nat.not_lt.mpr fresh, start, beq_self_eq_true,
      bne_self_eq_false, decide_false, Bool.not_true, Bool.false_or, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte]
    split
    · split <;> rfl
    · split
      · contradiction
      · rfl
  | ordered v =>
    obtain ⟨rfl, hall⟩ := attr
    simp only [confirmEffect, hit, hall, boot, Nat.not_lt.mpr fresh, start, beq_self_eq_true,
      bne_self_eq_false, decide_false, Bool.not_true, Bool.false_or, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte]
    split
    · split <;> rfl
    · split
      · contradiction
      · rfl

/-- Confirming a shorter finite grant never lowers an older longer confirmed finite lease bound. -/
theorem confirm_finite_preserves_longer_grant (s : Journal) (peer : Peer) (now id e1 e2 : Nat)
    (echo : Option Uri) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (start : a.kind = .start) (prior : s.leaseBound = .finite e1) (short : g.expiry = some e2)
    (longer : e2 ≤ e1)
    (attr : match peer with
      | .unordered => echo = some a.topic
      | .ordered v => v = true ∧ echo.all (· == a.topic) = true) :
    (confirmEffect s peer now id echo g).leaseBound = .finite e1 := by
  rw [confirm_start_joins_leaseBound s peer now id echo g a hit boot fresh start attr,
    prior, LeaseBound.ofOptions, short]
  simp [LeaseBound.join, Nat.max_eq_left longer]

/-- Losing an unconfirmed `.start` attempt or clearing a pre-reboot start barrier promotes
`leaseBound` to `.indefinite` until a post-quiescence stop confirms. -/
theorem expire_start_sets_indefinite_leaseBound (s : Journal) (now : Nat)
    (lost : s.quiesceUntil.any (· < now) = true ∨
      ∃ a ∈ s.pending, a.kind = .start ∧ (a.boot ≠ s.boot ∨ a.due < now)) :
    (expireCommands s now).leaseBound = .indefinite := by
  have hex : (s.quiesceUntil.any (· < now) ||
      s.pending.any (fun a => a.kind == .start && !(a.boot == s.boot && now ≤ a.due))) = true := by
    rcases lost with h | ⟨a, hmem, hk, hlate⟩
    · simp [h]
    · simp only [Bool.or_eq_true]
      right
      refine List.any_eq_true.mpr ⟨a, hmem, ?_⟩
      rcases hlate with h | h <;> simp_all
  simp only [expireCommands, hex, ↓reduceIte]

private theorem needsOwner_settled_stops (s : Journal) (noDebt : s.debt = none)
    (noDemand : s.demand = none) (noBar : s.quiesceUntil = none) (noLease : s.leaseBound = .none)
    (untracked : s.tracked = false)
    (hp : ∀ a ∈ s.pending, a.kind = .stop ∧ a.command ∈ s.settled)
    (ho : ∀ a ∈ s.outbox, a.kind = .stop ∧ a.command ∈ s.settled) :
    s.needsOwner = false := by
  simp [Journal.needsOwner, noDebt, noDemand, noBar, noLease, untracked]
  exact ⟨fun a ha => ⟨by simp [(hp a ha).1], (hp a ha).2⟩,
    fun a ha => ⟨by simp [(ho a ha).1], (ho a ha).2⟩⟩

/-- Aging strictly past a proven finite lease bound with no pending starts, no start barrier, no
prior stop debt, no surviving holders or service leases, and no unsettled stops retires
`leaseBound` to `.none` and permits ownerless shutdown. -/
theorem finite_lease_expires_cleanly (p : Policy) (s : Journal) (st : State) (now e : Nat)
    (bound : s.leaseBound = .finite e) (past : e < now)
    (noStarts : s.pending.any (·.kind == .start) = false) (noBar : s.quiesceUntil = none)
    (noStop : s.debt ≠ some .stop) (consistent : s.demand = none → s.debt = none)
    (noDemand : s.demand.any (alive now) = false)
    (noResidual : st.leases.any (alive now ·.options) = false)
    (forward : st.now ≤ now) (hclk : s.clock ≤ now)
    (drained : (advance p st now).holders = [])
    (settledPend : ∀ a ∈ s.pending, a.kind = .stop ∧ a.command ∈ s.settled)
    (settledOut : ∀ a ∈ s.outbox, a.kind = .stop ∧ a.command ∈ s.settled) :
    let t := (ageIntent p s st now).1
    t.leaseBound = .none ∧ t.debt = none ∧ finishShutdown t 0 0 none = some none := by
  have hle : max st.now s.clock ≤ now := Nat.max_le.mpr ⟨forward, hclk⟩
  have hret : s.leaseBound.retire now = .none := by simp [bound, LeaseBound.retire, past]
  have hdrain : (advance p (reconcileState p s st) now).holders = [] :=
    advance_reconcile_empty p s st now drained
  have hexp : expiryStopDue p (reconcileState p s st) now = false := by
    have hleases : (reconcileState p s st).leases = st.leases := by
      unfold reconcileState
      dsimp only
      split
      · unfold retire persist
        split <;> rfl
      · rfl
    simp [expiryStopDue, hleases, noResidual]
  have hres : residualRelease p s st (advance p (reconcileState p s st) now) now = false := by
    simp [residualRelease, bound, LeaseBound.activeAt, Nat.not_le.mpr past, noDemand, noResidual]
  have hdem :
      ((advance p (reconcileState p s st) now).demand p).filter (·.status != .off) = [] := by
    simp [State.demand, hdrain]
  have hstep : (ageIntent p s st now).1 =
      if s.debt == some .stop || none == s.demand then
        { s with demand := none, tracked := false, trackedIndefinite := false,
                 untrustedFinite := false, leaseBound := .none, clock := max s.clock now }
      else
        { s with command := s.command + 1, demand := none, tracked := false,
                 trackedIndefinite := false, untrustedFinite := false, outbox := [],
                 leaseBound := .none, clock := max s.clock now, debt := none } := by
    unfold ageIntent updateIntent
    simp only [Nat.not_lt.mpr hle, ↓reduceIte]
    rw [residualRelease_retire]
    simp only [noStarts, Bool.not_false, noBar, Option.isNone_none, Bool.and_self, ↓reduceIte,
      hret, hexp, hres, Bool.or_self, hdem, List.isEmpty_nil, hdrain, Bool.not_true,
      Bool.true_and, Bool.false_eq_true, Option.map_none, List.any_nil]
  by_cases hnone : s.demand = none
  · have hd : s.debt = none := consistent hnone
    have ht : (ageIntent p s st now).1 =
        { s with demand := none, tracked := false, trackedIndefinite := false,
                 untrustedFinite := false, leaseBound := .none, clock := max s.clock now } := by
      simpa [hnone] using hstep
    have hown : (ageIntent p s st now).1.needsOwner = false := by
      rw [ht]
      exact needsOwner_settled_stops _ hd rfl noBar rfl rfl settledPend settledOut
    exact ⟨by simp [ht], by simp [ht, hd], by simp [finishShutdown, guard, hown]⟩
  · have hne : (none == s.demand) = false := by
      cases hs : s.demand with
      | none => exact absurd hs hnone
      | some _ => rfl
    have hns : (s.debt == some .stop) = false := by simp [noStop]
    have ht : (ageIntent p s st now).1 =
        { s with command := s.command + 1, demand := none, tracked := false,
                 trackedIndefinite := false, untrustedFinite := false, outbox := [],
                 leaseBound := .none, clock := max s.clock now, debt := none } := by
      simpa [hns, hne] using hstep
    have hown : (ageIntent p s st now).1.needsOwner = false := by
      rw [ht]
      exact needsOwner_settled_stops _ rfl rfl noBar rfl rfl settledPend (by simp)
    exact ⟨by simp [ht], by simp [ht], by simp [finishShutdown, guard, hown]⟩

/-- Authenticated recovery never forgets an uncertain start, an indefinite lease, or a live
finite lease bound across reboot, and blocks ownerless shutdown on the new boot. -/
theorem restore_preserves_leaseBound (s t : Journal) (auth clockTrusted : Bool) (b now f : Nat)
    (possible : (∃ a ∈ s.pending, a.kind = .start) ∨ (∃ a ∈ s.outbox, a.kind = .start) ∨
      s.quiesceUntil.isSome = true ∨ s.leaseBound = .indefinite ∨
      (∃ e, s.leaseBound = .finite e ∧ (if clockTrusted then now ≤ e else s.clock ≤ e)))
    (ok : restoreBoot s auth clockTrusted b now f = some t) :
    t.leaseBound ≠ .none ∧ finishShutdown t 0 0 none = none := by
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  subst t
  rcases possible with hp | ho | hb | hind | ⟨e, hfin, hlive⟩
  · have hP : ((∃ x, x ∈ s.pending ∧ x.kind = .start) ∨ ∃ x, x ∈ s.outbox ∧ x.kind = .start) ∨
        s.quiesceUntil.isSome = true := Or.inl (Or.inl hp)
    simp [hP, finishShutdown, Journal.needsOwner, guard]
  · have hP : ((∃ x, x ∈ s.pending ∧ x.kind = .start) ∨ ∃ x, x ∈ s.outbox ∧ x.kind = .start) ∨
        s.quiesceUntil.isSome = true := Or.inl (Or.inr ho)
    simp [hP, finishShutdown, Journal.needsOwner, guard]
  · have hP : ((∃ x, x ∈ s.pending ∧ x.kind = .start) ∨ ∃ x, x ∈ s.outbox ∧ x.kind = .start) ∨
        s.quiesceUntil.isSome = true := Or.inr hb
    simp [hP, finishShutdown, Journal.needsOwner, guard]
  · by_cases hP : ((∃ x, x ∈ s.pending ∧ x.kind = .start) ∨ ∃ x, x ∈ s.outbox ∧ x.kind = .start) ∨
        s.quiesceUntil.isSome = true
    · simp [hP, finishShutdown, Journal.needsOwner, guard]
    · simp [hP, hind, finishShutdown, Journal.needsOwner, guard]
  · by_cases hP : ((∃ x, x ∈ s.pending ∧ x.kind = .start) ∨ ∃ x, x ∈ s.outbox ∧ x.kind = .start) ∨
        s.quiesceUntil.isSome = true
    · simp [hP, finishShutdown, Journal.needsOwner, guard]
    · cases clockTrusted with
      | true =>
        simp only [↓reduceIte] at hlive
        simp [hP, hfin, (quiesceAt_cases s.clock now e).2.1 hlive, finishShutdown,
          Journal.needsOwner, guard]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hlive
        simp [hP, hfin, (quiesceAt_cases s.clock now e).2.2.2 hlive, finishShutdown,
          Journal.needsOwner, guard]

/-- Rebooting after a confirmed finite lease with no uncertain starts retires `leaseBound` to
`.none` whenever the finite lease expired before crash (`e < s.clock`) or before a trusted boot
clock (`clockTrusted = true` and `e < now`). -/
theorem restore_retires_expired_finite_lease (s t : Journal) (auth clockTrusted : Bool)
    (b now f e : Nat)
    (noPendStart : s.pending.any (·.kind == .start) = false)
    (noOutStart : s.outbox.any (·.kind == .start) = false)
    (noBar : s.quiesceUntil = none)
    (fin : s.leaseBound = .finite e)
    (expired : e < s.clock ∨ (clockTrusted = true ∧ e < now))
    (ok : restoreBoot s auth clockTrusted b now f = some t) :
    t.leaseBound = .none := by
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  have hmono : s.clock ≤ now := by
    rename_i hg
    exact hg.2.2.1
  have hnoSt : ¬((∃ x, x ∈ s.pending ∧ x.kind = .start) ∨
      ∃ x, x ∈ s.outbox ∧ x.kind = .start) := by
    rintro (⟨x, hx, hk⟩ | ⟨x, hx, hk⟩)
    · exact noPendStart x hx hk
    · exact noOutStart x hx hk
  subst t
  rcases expired with hlt | ⟨rfl, hlt⟩
  · cases clockTrusted with
    | true =>
      simp [hnoSt, (quiesceAt_cases s.clock now e).1 (Nat.lt_of_lt_of_le hlt hmono)]
    | false =>
      simp [hnoSt, (quiesceAt_cases s.clock now e).2.2.1 hlt]
  · simp [hnoSt, (quiesceAt_cases s.clock now e).1 hlt]

/-- Rebooting with surviving indefinite demand and only already-settled stop siblings does NOT
resurrect logical `.stop` debt; it opens `.start` debt instead so active coverage is not revoked. -/
theorem restore_settled_stop_no_revocation (s t : Journal) (auth clockTrusted : Bool)
    (b now f : Nat) (o : Options)
    (noStop : s.debt ≠ some .stop)
    (indef : s.demand = some o) (noExp : o.expiry = none)
    (settledPend : ∀ a ∈ s.pending, a.kind = .stop → a.command ∈ s.settled)
    (settledOut : ∀ a ∈ s.outbox, a.kind = .stop → a.command ∈ s.settled)
    (ok : restoreBoot s auth clockTrusted b now f = some t) :
    t.debt = some .start := by
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  subst t
  cases clockTrusted <;> cases s.untrustedFinite <;> simp [alive, noExp] <;>
    exact ⟨settledPend, settledOut⟩

/-- Settled stop retry siblings with no demand, no lease bound, no start barrier, and no active
debt allow ownerless shutdown both before and after reboot. -/
theorem settled_stop_no_demand_allows_shutdown (s t : Journal) (auth clockTrusted : Bool)
    (b now f : Nat)
    (noDebt : s.debt = none) (noDemand : s.demand = none) (noBar : s.quiesceUntil = none)
    (noLease : s.leaseBound = .none) (untracked : s.tracked = false)
    (settledPend : ∀ a ∈ s.pending, a.kind = .stop ∧ a.command ∈ s.settled)
    (settledOut : ∀ a ∈ s.outbox, a.kind = .stop ∧ a.command ∈ s.settled)
    (ok : restoreBoot s auth clockTrusted b now f = some t) :
    finishShutdown s 0 0 none = some none ∧
      t.debt = none ∧ finishShutdown t 0 0 none = some none := by
  have hS : finishShutdown s 0 0 none = some none := by
    have hown := needsOwner_settled_stops s noDebt noDemand noBar noLease untracked
      settledPend settledOut
    simp [finishShutdown, guard, hown]
  refine ⟨hS, ?_⟩
  have hmax : maxDue s .start = none := by
    have hnil : (s.pending ++ s.outbox).filter (·.kind == .start) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · simp [(settledPend a h).1]
      · simp [(settledOut a h).1]
    simp [maxDue, hnil, noBar]
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  subst t
  have hnoU : ¬((∃ x, x ∈ s.pending ∧ x.kind = .stop ∧ x.command ∉ s.settled) ∨
      ∃ x, x ∈ s.outbox ∧ x.kind = .stop ∧ x.command ∉ s.settled) := by
    rintro (⟨x, hx, _, hns⟩ | ⟨x, hx, _, hns⟩)
    · exact hns (settledPend x hx).2
    · exact hns (settledOut x hx).2
  have hnoSt : ¬((∃ x, x ∈ s.pending ∧ x.kind = .start) ∨
      ∃ x, x ∈ s.outbox ∧ x.kind = .start) := by
    rintro (⟨x, hx, hk⟩ | ⟨x, hx, hk⟩)
    · exact absurd hk (by simp [(settledPend x hx).1])
    · exact absurd hk (by simp [(settledOut x hx).1])
  exact ⟨by simp [quiesceAt, hnoU],
    by simp [finishShutdown, Journal.needsOwner, guard, quiesceAt, hnoU, hnoSt]⟩

/-- A conclusive current `.stop` confirmation clears `leaseBound` to `.none`, allowing ownerless
shutdown once no other recovery obligations remain. -/
theorem conclusive_stop_clears_leaseBound (s : Journal) (peer : Peer) (now id : Nat)
    (echo : Option Uri) (g : Options) (a : Attempt)
    (hit : s.pending.filter (·.id == id) = [a]) (boot : a.boot = s.boot) (fresh : now ≤ a.due)
    (current : a.command = s.command) (stop : a.kind = .stop) (owed : s.debt = some .stop)
    (unsettled : a.command ∉ s.settled)
    (noStart : (s.pending.filter (·.id != id)).any (·.kind == .start) = false)
    (noBar : s.quiesceUntil = none)
    (attr : match peer with
      | .unordered => echo = some a.topic
      | .ordered v => v = true ∧ echo.all (· == a.topic) = true) :
    (confirmEffect s peer now id echo g).leaseBound = .none := by
  rw [current] at unsettled
  cases peer with
  | unordered =>
    simp [confirmEffect, hit, attr, boot, Nat.not_lt.mpr fresh, current, stop, owed, unsettled,
      noStart, noBar]
  | ordered v =>
    obtain ⟨rfl, hall⟩ := attr
    simp [confirmEffect, hit, hall, boot, Nat.not_lt.mpr fresh, current, stop, owed, unsettled,
      noStart, noBar]

/-- When holders drain (including after a direct survivor leaves or expires, or after a reset
clears holders while restored demand remains), an active remote lease bound triggers residual
release on either ordered or unordered peers. -/
theorem leaseBound_residual_release (p : Policy) (s : Journal) (before after : State)
    (now : Nat) (remote : p.remote = true) (sent : s.next ≠ 0)
    (noStart : s.pending.any (·.kind == .start) = false)
    (hadHolder : before.holders.isEmpty = false ∨ s.demand.isSome = true ∨ s.tracked = true)
    (empty : after.holders.isEmpty = true) (held : s.leaseBound.activeAt now = true) :
    residualRelease p s before after now = true := by
  rcases hadHolder with h | h | h <;>
    simp [residualRelease, remote, sent, noStart, h, empty, held]

/-- After `restoreBoot` carries an active remote lease bound with restored demand or a tracked
holder onto an empty `reset` service state, `ageIntent` opens `.stop` debt and blocks ownerless
shutdown rather than silently dropping the lease. -/
theorem restore_reset_age_owes_stop (p : Policy) (s : Journal) (st : State) (now : Nat)
    (remote : p.remote = true) (sent : s.next ≠ 0)
    (held : s.leaseBound.activeAt now = true)
    (had : s.demand.isSome = true ∨ s.tracked = true) (noPend : s.pending = [])
    (cleared : st.holders = []) (forward : st.now ≤ now) (hclk : s.clock ≤ now) :
    let t := (ageIntent p s st now).1
    t.debt = some .stop ∧ finishShutdown t 0 0 none = none := by
  have hEmpty : (advance p (reconcileState p s st) now).holders.isEmpty = true := by
    rw [advance_holders, reconcileState_holders]
    simp [cleared]
  have hRes : residualRelease p s st (advance p (reconcileState p s st) now) now = true := by
    rcases had with h | h <;> simp [residualRelease, remote, sent, noPend, h, hEmpty, held]
  have hDebt : (ageIntent p s st now).1.debt = some .stop :=
    (age_agrees p s st now forward hclk).2.mpr (Or.inr (by simp [hRes]))
  exact ⟨hDebt, stop_blocks_shutdown _ 0 0 hDebt⟩

/-- Direct-only control: a journal that never issued a remote relay owes no residual stop and
permits ownerless shutdown once idle. -/
theorem direct_only_no_stop (p : Policy) (s : Journal) (before after : State) (now : Nat)
    (unsent : s.next = 0) (noLease : s.leaseBound = .none) (noDebt : s.debt = none)
    (noDemand : s.demand = none) (noPend : s.pending = []) (noOut : s.outbox = [])
    (noBar : s.quiesceUntil = none) :
    residualRelease p s before after now = false ∧ finishShutdown s 0 0 none = some none := by
  simp [residualRelease, finishShutdown, Journal.needsOwner, guard, unsent, noLease, noDebt,
    noDemand, noPend, noOut, noBar]

/-! ### Restart survivor preservation and untrusted finite-demand reconciliation -/

/-- A trusted reboot (or untrusted reboot with an indefinite tracked holder) without prior stop
debt or live peer demand never fabricates a `.stop`, while keeping `tracked = true` and recovery
ownership whenever residual upstream coverage remains. -/
theorem restore_tracked_no_spurious_stop (p : Policy) (s t : Journal) (auth clockTrusted : Bool)
    (b now now' f j h : Nat) (noStop : s.debt ≠ some .stop)
    (settledPend : ∀ a ∈ s.pending, a.kind = .stop → a.command ∈ s.settled)
    (settledOut : ∀ a ∈ s.outbox, a.kind = .stop → a.command ∈ s.settled)
    (tracked : s.tracked = true)
    (survives : (clockTrusted = true ∧ s.untrustedFinite = false) ∨ s.trackedIndefinite = true)
    (noDemand : t.demand = none) (ok : restoreBoot s auth clockTrusted b now f = some t) :
    t.debt = none ∧ reserveRelay p t now' j h .stop = none ∧
      (t.quiesceUntil.isSome = true ∨ t.leaseBound ≠ .none →
        t.tracked = true ∧ finishShutdown t 0 0 none = none) := by
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok
  · contradiction
  · injection ok with ht
    subst ht
    dsimp only at noDemand ⊢
    have hstop : (s.debt == some .stop ||
        s.pending.any (fun a => a.kind == .stop && !s.settled.contains a.command) ||
        s.outbox.any (fun a => a.kind == .stop && !s.settled.contains a.command)) = false := by
      simp [noStop]
      exact ⟨settledPend, settledOut⟩
    have hkeep : (if !(s.untrustedFinite || !clockTrusted) then s.tracked
        else s.tracked && s.trackedIndefinite) = true := by
      rcases survives with ⟨hct, hu⟩ | hind <;> simp_all
    generalize quiesceAt s.clock now clockTrusted (maxDue s .start) = q at *
    generalize (if (s.pending.any (·.kind == .start) || s.outbox.any (·.kind == .start) ||
        s.quiesceUntil.isSome) = true then LeaseBound.indefinite
      else match s.leaseBound with
      | .finite e => (quiesceAt s.clock now clockTrusted (some e)).elim .none .finite
      | b => b) = lb at *
    simp only [hstop, noDemand, hkeep, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
      Bool.false_or, Bool.true_and, Bool.not_and_self]
    refine ⟨trivial, by simp [reserveRelay, guard], fun hcov => ?_⟩
    rcases hcov with hq | hl
    · exact ⟨by simp [hq], by simp [finishShutdown, Journal.needsOwner, guard, hq]⟩
    · exact ⟨by simp [hl], by simp [finishShutdown, Journal.needsOwner, guard, hl]⟩

/-- Aging after a restart without prior stop debt never fabricates a `.stop` while any
reconciled holder survives at `now`. -/
theorem age_surviving_holder_no_stop (p : Policy) (s : Journal) (st : State) (now j cap : Nat)
    (noStop : s.debt ≠ some .stop) (forward : st.now ≤ now) (hclk : s.clock ≤ now)
    (survives : ∃ h ∈ (reconcileState p s st).holders, alive now h.options = true) :
    let t := (ageIntent p s st now).1
    t.debt ≠ some .stop ∧ t.tracked = true ∧ reserveRelay p t now j cap .stop = none := by
  obtain ⟨h, hmem, hal⟩ := survives
  have hne : ((reconcileState p s st).holders.filter (alive now ·.options)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hmem, hal⟩))
  have hadv : (advance p (reconcileState p s st) now).holders.isEmpty = false := by
    rw [advance_holders]
    exact hne
  have hnd : (ageIntent p s st now).1.debt ≠ some .stop := fun hd =>
    (age_agrees p s st now forward hclk).2.mp hd |>.elim noStop
      (by simp [expiryStopDue, residualRelease, hne, hadv])
  exact ⟨hnd, by simpa [hadv] using (ageIntent_fields p s st now forward hclk).2.1,
    no_stop_without_debt p _ now j cap hnd⟩

/-- An untrusted reboot marks `untrustedFinite = true` and refuses any `.start` relay until
directory reconciliation drops unvalidated pre-boot finite rows. -/
theorem restore_untrusted_blocks_start (p : Policy) (s t : Journal) (auth : Bool)
    (b now now' f j h : Nat) (ok : restoreBoot s auth false b now f = some t) :
    t.untrustedFinite = true ∧ reserveRelay p t now' j h .start = none := by
  simp only [restoreBoot, guard, bind, Option.bind] at ok
  split at ok <;> simp_all
  subst t
  exact ⟨rfl, by simp [reserveRelay, guard]⟩

/-- Reconciling after an untrusted reboot drops pre-boot finite holders from `State.holders`,
clears `untrustedFinite`, and when only finite holders were stored drains the directory and
invalidates reusable coverage and active starts. -/
theorem age_untrusted_drops_finite (p : Policy) (s : Journal) (st : State) (now : Nat)
    (untrusted : s.untrustedFinite = true) (forward : st.now ≤ now) (hclk : s.clock ≤ now) :
    let r := ageIntent p s st now
    r.1.untrustedFinite = false ∧ (∀ h ∈ r.2.holders, h.options.expiry = none) ∧
      ((∀ h ∈ st.holders, h.options.expiry.isSome = true) →
        r.2.holders = [] ∧ r.2.established = none ∧ r.2.remoteStatus = .off ∧
          currentStart r.2 = none ∧ r.1.demand = none ∧ r.1.tracked = false) := by
  have hf := ageIntent_fields p s st now forward hclk
  have hst := (age_agrees p s st now forward hclk).1
  have hadvHold : (ageIntent p s st now).2.holders = (advance p (reconcileState p s st) now).holders := by
    rw [hst]; split <;> rfl
  have hhold : (ageIntent p s st now).2.holders =
      (st.holders.filter (·.options.expiry.isNone)).filter (alive now ·.options) := by
    rw [hadvHold, advance_holders, reconcileState_holders, untrusted]; rfl
  refine ⟨hf.1, fun h hm => by
    rw [hhold] at hm
    exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp (List.mem_filter.mp hm).1).2, fun hfin => ?_⟩
  have hnil : st.holders.filter (·.options.expiry.isNone) = [] :=
    List.filter_eq_nil_iff.mpr fun h hm => by
      cases he : h.options.expiry with
      | none => exact absurd (hfin h hm) (by simp [he])
      | some _ => simp
  have ha : (ageIntent p s st now).2.holders = [] := by simp [hhold, hnil]
  have ha' : (advance p (reconcileState p s st) now).holders = [] := by rwa [← hadvHold]
  have hbase : (reconcileState p s st).holders = [] ∧ (reconcileState p s st).established = none ∧
      (reconcileState p s st).remoteStatus = .off ∧ ∀ c ∈ (reconcileState p s st).calls, c.kind = .stop := by
    simp [reconcileState, untrusted, hnil, retire, persist, State.demand]
  have hadv : (advance p (reconcileState p s st) now).established = none ∧
      (advance p (reconcileState p s st) now).remoteStatus = .off ∧
      currentStart (advance p (reconcileState p s st) now) = none := by
    simp [advance, expiryStopDue, ageAll, hbase.1, hbase.2.1, hbase.2.2.1, retire, persist,
      State.demand, currentStart, List.find?_eq_none]
    intro c hc _
    simp [hbase.2.2.2 c hc]
  have hout : (ageIntent p s st now).2.established = none ∧
      (ageIntent p s st now).2.remoteStatus = .off ∧ currentStart (ageIntent p s st now).2 = none := by
    rw [hst]
    split
    · exact ⟨rfl, rfl, hadv.2.2⟩
    · exact hadv
  exact ⟨ha, hout.1, hout.2.1, hout.2.2, by simpa [State.demand, ha'] using hf.2.2,
    by simpa [ha'] using hf.2.1⟩

/-- On an empty directory with cleared coverage, a valid remote `joinWithUri` (including via
`handleMethod`) emits a fresh wire `.start`, returns `.pending`, and suppresses `sample`. -/
theorem drained_without_grant_joins_pending (p : Policy) (s : State) (id : Nat)
    (who key : Uri) (o : Options) (bs : List (Nat × Uri))
    (empty : s.holders = []) (noEst : s.established = none) (noCur : currentStart s = none)
    (remote : p.remote = true) (topic : validTopic p.version p.topic = true)
    (cal : o.validFor .start = true) (ttl : validTTL p.rpcDeadline = true)
    (ok : p.endpointsValid = true) (caller : p.canonicalCallerUri who = some key)
    (peer : p.usesPeer key = true) (bound : s.bindHandle id key = some bs)
    (live : alive s.now o = true) :
    let u := joinWithUri p s id (some who) o
    u.read id = .pending ∧ u.log.getLast? = some (.subscribed p.topic .pending) ∧
      wireSends u = wireSends s ++ [s.next] ∧ (step p u .sample).log = u.log := by
  let h := renewal s id key o
  let t : State := { s with handleBindings := bs }
  let b := persist p t [{ h with status := .pending }]
  let t' := { b with episode := t.episode + 1 }
  have hagg : (aggregate p [h]).validFor .start = true := by
    cases hi : p.indefinite
    · simpa [aggregate, hi, h, renewal] using cal
    · simp [aggregate, hi, Options.validFor]
  have hneed : needsStart p t [h] = true := by
    have hcur : currentStart t = none := noCur
    have hest : t.established = none := noEst
    simp [needsStart, remote, hcur, hest]
  have hdem : t.demand p = [] := by simp [State.demand, t, empty]
  have hjoin : joinWithUri p s id (some who) o =
      { issue p t' .start (aggregate p [h]) with
        log := (issue p t' .start (aggregate p [h])).log ++ [.subscribed p.topic .pending] } := by
    have hstep : joinWithUri p s id (some who) o = acceptJoin p t h [] := by
      simp [joinWithUri, State.caller, topic, cal, ttl, ok, caller, bound, empty, live, t, h]
    rw [hstep]
    have huri : h.uri = key := rfl
    simp [acceptJoin, huri, peer, hneed, hdem, b, t']
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (encode_total p ok (newCall p t' .start (aggregate p [h])) hagg)
  have hset : setAll p t' .pending = t' := by
    simp [setAll, persist, t', b, t, empty, h, renewal, peer]
  have hnotices (st : State) (c : Change) :
      (notices p st c false false).filterMap
        (fun e => match e with | .transmitted n _ => some n | _ => none) = [] := by
    unfold notices
    split <;> simp [List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [hjoin]
  unfold issue
  dsimp only
  rw [hr]
  simp only [beq_self_eq_true, ↓reduceIte, hset]
  refine ⟨by simp [State.read, t', b, persist, t, empty, h, renewal], by simp, ?_,
    by simp [step, sample, t', b, persist, t, empty]⟩
  simp [wireSends, newCall, t', b, persist, t, empty, List.filterMap_append]
  rw [← List.filterMap_eq_nil_iff]
  exact hnotices _ _

/-! ### Compact single-clock smoke checks -/

/-- `handleSupersededStart` never issues a no-client withdrawal `.stop` while any
tracked holder (direct or peer) remains in `s.holders`. -/
theorem handleSupersededStart_direct_holder_no_stop (p : Policy) (s : State) (c : Call)
    (field : Nat) (h : Holder) (mem : h ∈ s.holders) (noPeer : s.demand p = []) :
    (handleSupersededStart p s c (.success field (some p.topic))).next = s.next := by
  have hne : s.holders.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)
  unfold handleSupersededStart
  split
  · rfl
  split
  · rfl
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases decode .v4 field with
  | none => rfl
  | some r =>
    cases r with
    | active => simp [hne, noPeer]
    | pending | off =>
      cases s.answeredSuperseded.contains c.id <;> simp

/-- When the last tracked holder is a direct client (`!p.usesPeer k`) departing in v4
while a residual live peer lease exists and no stop is outstanding, `leaveKey` issues a `.stop`
matching `expiryStopDue`. -/
theorem leaveKey_direct_last_releases_lease (p : Policy) (s : State) (k : Uri) (h : Holder)
    (v4 : p.version = .v4) (rem : p.remote = true)
    (validT : validTopic .v4 p.topic = true) (ep : p.endpointsValid = true)
    (direct : p.usesPeer k = false) (only : s.holders = [h]) (hk : h.uri = k)
    (leaseLive : s.leases.any (alive s.now ·.options) = true)
    (noStop : s.calls.any (fun c => c.kind == .stop && c.phase != .superseded) = false) :
    let t := retire p (persist p s [] true)
    leaveKey p s (some k) = { issue p t .stop {} with log := (issue p t .stop {}).log ++ [.ok] } := by
  simp [leaveKey, v4, rem, validT, ep, direct, only, hk, leaseLive, noStop]

/-- `updateIntent` rejects any timestamp strictly below `s.clock` (preserving journal and
service state untouched), and `leaveIntent` never evaluates below `s.clock`. -/
theorem updateIntent_clock_floor (p : Policy) (s : Journal) (st : State) (id : Option Nat)
    (now : Nat) (h : now < s.clock) :
    updateIntent p s st id now = (s, st) := by
  have hlt : now < max st.now s.clock := by omega
  simp [updateIntent, hlt]

private theorem ite_journal_uf_clock (c : Bool) (a b : Journal) (clk : Nat)
    (ha : a.untrustedFinite = false ∧ a.clock = clk)
    (hb : b.untrustedFinite = false ∧ b.clock = clk) :
    (if c then a else b).untrustedFinite = false ∧ (if c then a else b).clock = clk := by
  cases c <;> assumption

private theorem updateIntent_clock_uf (p : Policy) (s : Journal) (st : State) (now : Nat)
    (h : max st.now s.clock ≤ now) :
    (updateIntent p s st none now).1.untrustedFinite = false ∧
      (updateIntent p s st none now).1.clock = max s.clock now := by
  unfold updateIntent
  simp only [Nat.not_lt.mpr h, ↓reduceIte]
  exact ite_journal_uf_clock _ _ _ (max s.clock now) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

private theorem updateIntent_keeps_clear_mono (p : Policy) (s : Journal) (st : State) (now : Nat)
    (huf : s.untrustedFinite = false) :
    (updateIntent p s st none now).1.untrustedFinite = false ∧
      s.clock ≤ (updateIntent p s st none now).1.clock := by
  by_cases hlt : now < max st.now s.clock
  · unfold updateIntent
    simp only [hlt, ↓reduceIte]
    exact ⟨huf, Nat.le_refl _⟩
  · obtain ⟨huf', hclk'⟩ := updateIntent_clock_uf p s st now (Nat.le_of_not_lt hlt)
    exact ⟨huf', hclk' ▸ Nat.le_max_left _ _⟩

/-- `joinMethod` rejects timestamps below `max st.now s.clock`, clears `untrustedFinite`,
preserves clock monotonicity, and enforces the end-to-end `effects` budget against `st.log`. -/
theorem joinMethod_clock_and_reconcile (p : Policy) (s : Journal) (st : State) (now : Nat)
    (auth : Bool) (who : Uri) (method holders observers effects : Nat) (event : Event) :
    (now < max st.now s.clock →
      joinMethod p s st now auth who method holders observers effects event = none) ∧
    (∀ j' st',
      joinMethod p s st now auth who method holders observers effects event = some (j', st') →
      j'.untrustedFinite = false ∧ s.clock ≤ j'.clock ∧
        st'.log.length ≤ st.log.length + effects) := by
  constructor
  · intro hlt; simp [joinMethod, guard, Nat.not_le.mpr hlt]
  · intro j' st' hok
    unfold joinMethod at hok
    by_cases hle : max st.now s.clock ≤ now
    · simp only [guard, hle, ↓reduceIte, bind, Option.bind, pure] at hok
      have ⟨huf0, hclk0⟩ := updateIntent_clock_uf p s st now hle
      generalize updateIntent p s st none now = p0 at hok huf0 hclk0
      rcases p0 with ⟨j0, s0⟩
      cases hm : handleMethod p s0 auth who method holders observers effects event with
      | none => simp [hm] at hok
      | some s1 =>
        simp only [hm] at hok
        have ⟨huf1, hclk1⟩ := updateIntent_keeps_clear_mono p j0 s1 now huf0
        generalize updateIntent p j0 s1 none now = p1 at hok huf1 hclk1
        rcases p1 with ⟨j1, s2⟩
        have hclk := Nat.le_trans (hclk0 ▸ Nat.le_max_left _ _) hclk1
        by_cases hbud : s2.log.length ≤ st.log.length + effects
        · simp only [hbud, ↓reduceIte] at hok
          split at hok <;> split at hok <;>
            (rcases Prod.mk.inj (Option.some.inj hok) with ⟨rfl, rfl⟩; exact ⟨huf1, hclk, hbud⟩)
        · simp [hbud, failure, Alternative.failure] at hok
    · simp [guard, hle, failure, Alternative.failure, bind, Option.bind] at hok

end UPProtocol.Execution.Subscription.Causal
