import UPProtocol.Spec.Execution.Subscription

/-!
# Remote fanout, cancellation, expiry, supersession and unordered-peer repairs

## Main theorems
`run_executes` checks the retry rule for supplied events. It does not schedule timers,
queues or retries. Conditional progress under an explicit schedule is proved in Service.
The concrete traces below check selected boundary cases. RTFIX-A `CL-3B`: the v4 expiry stop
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

/-- Only client states round-trip through the versioned scalar projection. -/
theorem client_round_trip (v : Version) (r : Relation) : decode v (some (tag v r)) = some r := by
  cases v <;> cases r <;> decide

/-- Default decoding and confirmation-only code points follow the descriptor. -/
theorem invalid_status_witness :
    decode .v3 none = some .off ∧ decode .v4 none = none ∧
    decode .v3 (some 3) = none ∧ decode .v4 (some 4) = none := by decide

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
  simp only [leaveKey, kept, remaining_prevents_stop p _ _ v4, Bool.and_false]
  split
  · exact ⟨rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold retire
    split <;> exact ⟨rfl, rfl⟩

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
private def cancel : List Event := shared ++ [.leave 1, .peer 1, .reply 0 (Reply.ok v3 .active)]
private def overlap : List Event :=
  [.join 1 {}, .reply 0 (Reply.ok dflt .active), .leave 1, .join 2 {}, .join 3 {}]

/-- Both orderings ignore the superseded reply. A repeat restores coverage. -/
theorem shared_teardown :
    let early := shared ++ [.leave 1, .reply 0 (Reply.ok v3 .active), .peer 1]
    let again := [Event.reply 1 .confirmed, .join 2 {}, .peer 2, .reply 2 (Reply.ok v3 .active)]
    (run v3 cancel).read 2 = .pending ∧ (run v3 cancel).peer = none ∧
    (run v3 early).read 2 = .pending ∧ (run v3 (cancel ++ again)).read 2 = .active ∧
    (run v3 (early ++ again)).peer = some {} := by decide

/-- A nonmember NEVER stops a pending v3 subscription, while a genuine pending member
still sends one stop even with survivors. -/
theorem nonmember_stop :
    sends (run v3 [.join 1 {}, .leave 9]) = [(.start, 0)] ∧
    sends (run v3 (shared ++ [.leave 9])) = [(.start, 0)] ∧
    sends (run v3 [.join 1 {}, .join 2 {}, .leave 1]) = [(.start, 0), (.stop, 1)] := by decide

/-- The v4 operational guard protects a second pending client. -/
theorem shared_v4 :
    (run {} (shared ++ [.leave 1])).next = 1 ∧
    (run {} (shared ++ [.leave 1])).read 2 = .pending := by decide

/-- Only the single current Subscribe attempt is live; a superseded start NEVER
decides status or retries. -/
theorem single_current_attempt :
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    let tr : List Event := [.join 1 slow, .join 2 fast]
    (run {} tr).calls.map Call.id = [1] ∧
    (run {} (tr ++ [.reply 1 (Reply.ok dflt .off), .reply 0 (Reply.ok dflt .active)])).read 2 =
      .off := by decide

/-- A new demand restarts an idle attempt after failure. Malformed success grants no resend. -/
theorem idle_pending :
    let s := run {} [.join 1 {}, .reply 0 .failure, .join 2 {}]
    s.status = .pending ∧ s.next = 2 ∧
      (run {} [.join 1 {}, .reply 0 (.success none (some dflt.topic)), .recover]).next = 1 := by
  decide

/-- Refusal keeps a row; removing it under the established-only policy sends no stop. -/
theorem refused_last :
    let es := [Event.join 1 {}, .reply 0 (Reply.ok dflt .off)]
    (run {} es).holders.length = 1 ∧ (run {} (es ++ [.leave 1])).next = 1 := by decide

/-- Two subscribers share the faster upstream rate beyond the first local expiry. -/
theorem mixed_expiry :
    let es := [Event.join 1 { expiry := some 4, period := some 20 }, .peer 0,
      .reply 0 (Reply.ok dflt .active), .join 2 { expiry := some 8, period := some 50 }, .tick 5]
    (run {} es).peer = some { period := some 20 } ∧ (run {} es).next = 1 ∧
    (run {} es).read 1 = .off ∧ (run {} es).read 2 = .active := by decide

/-- Same-host bridging is local unless deployment selects a distinct peer instance. -/
theorem shared_service :
    let p : Policy := { host := "b", sameNetwork := false }
    (run p [.join 1 {}]).next = 0 ∧
    (run { p with peerInstance := 2 } [.join 1 {}]).next = 1 ∧
    relay .v4 "b" 1 1 p.topic .start {} = none := by decide

/-- An explicit leave ends holder traffic but retaining the observer role still emits. -/
theorem dual_role :
    let s := run {} [.watch 1, .join 1 {}, .leave 1]
    let key : Uri := ⟨"a", 1, 1, 1, 0⟩
    let c : Change := ⟨({} : Policy).topic, ⟨1, key, {}⟩, .off⟩
    ((logical s).reverse.take 4).reverse =
      [.publish c, .observeUri key c, .sent ⟨1, 1, .stop, 300000, {}, .live, 1, 300000⟩,
      .ok] ∧ wireSends s = [0, 1] := by decide

/-- A valid subscription cannot put subscriber identity in either v3 request payload. -/
theorem subscriber_comment_witness :
    let u := v3.topic
    (fields .v3 u .start {}).map UPProtocol.Basics.Field.tag = [1] ∧
    (fields .v3 u .stop {}).map UPProtocol.Basics.Field.tag = [1] ∧
    (relay .v3 "a" 1 2 u .start {}).map Relay.source = some ⟨"a", 0, 1, 3, 0⟩ := by
  decide

/-- Exact tags for every v4 method and combination of optional arguments. -/
theorem v4_fields (u : Uri) (k : Kind) (o : Options) :
    (fields .v4 u k o).map UPProtocol.Basics.Field.tag =
      if k == .stop then [1] else
        [1] ++ (if o.expiry.isSome then [2] else []) ++
          (if o.period.isSome then [3] else []) := by
  cases o with
  | mk e p => cases k <;> cases e <;> cases p <;> rfl

/-- An additional ordinary holder goes directly from absent to active, with no extra send. -/
theorem diagram_witness :
    let s := run {} [.join 1 {}, .reply 0 (Reply.ok dflt .active)]
    s.read 2 = .off ∧ (join {} s 2 {}).read 2 = .active ∧ (join {} s 2 {}).next = 1 := by
  decide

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

/-- The retained older episode is inert on ordered peers and in v3. Covers the whole
state, including retry eligibility, and does not require membership in live calls. -/
theorem stale_episode (p : Policy) (s : State) (id : Nat) (c : Call) (r : Reply)
    (inactive : s.calls.find? (·.id == id) = none)
    (noStop : s.stopRecords.find? (·.id == id) = none)
    (found : s.supersededStarts.find? (·.id == id) = some c)
    (_old : c.episode ≠ s.episode) (ord : p.orderedPeer = true ∨ p.version = .v3) :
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

/-- A holder joining while a sufficient current Subscribe attempt is live
and within its due time is told pending, never off, and no extra Subscribe is sent. -/
theorem join_live_attempt :
    let tr : List Event := [.join 1 {}, .leave 1, .join 1 {}, .join 2 {}, .reply 1 .confirmed]
    (run {} tr).status = .pending ∧ (run {} (tr ++ [.join 3 {}])).read 3 = .pending ∧
      (sends (run {} (tr ++ [.join 3 {}]))).length = (sends (run {} tr)).length := by
  decide

/-! ## Boundary Theorems -/

/--  (`nonMember`, `leftMember`):
a nonmember `leave 9` sends NO stop and does not supersede start 0, while a genuine pending v3
member `leave 1` still sends one stop even with surviving holder 2. -/
theorem nonmember_cannot_stop_v3 :
    sends (run v3 [.join 1 {}, .leave 9]) = [(.start, 0)] ∧
    sends (run v3 [.join 1 {}, .join 2 {}, .leave 1]) = [(.start, 0), (.stop, 1)] := by decide

/--  (`oldStatus`, `currentOnly`, `oldRetry`, `oldV3`, `expiredJoin`):
1. Superseded v4 start 0 cannot activate holder 2 after current start 1 was refused.
2. Superseded start 0 cannot trigger a retry (`next = 2`, not `3`).
3. Superseded v3 finite-grant start 0 cannot activate holder 2.
4. A join strictly past `due` (`300001 > 300000`) cannot reuse the expired live start and issues
   a fresh start (`next = 2`). -/
theorem superseded_starts_and_expired_join :
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    let two : List Event := [.join 1 slow, .join 2 fast]
    let sweep : List Event := [.tick 300001, .timer 0, .queue 0, .retry 0]
    (run {} (two ++ [.reply 1 (Reply.ok dflt .off), .reply 0 (Reply.ok dflt .active)])).read 2 =
      .off ∧
    (run {} (two ++ [.reply 1 (Reply.ok dflt .active)] ++ sweep)).next = 2 ∧
    (run { v3 with indefinite := false }
      [.join 1 { expiry := some 20 }, .join 2 {}, .reply 0 (Reply.ok v3 .active)]).read 2 =
      .pending ∧
    (run {} [.join 1 {}, .tick 300001, .join 2 {}]).next = 2 := by decide

/--  (`lastExpired`, `pendingExpired`, `remaining`, plus v3 & finite
upstream controls):
1. When the last v4 holder expires with an active indefinite upstream grant, ONE stop is sent
   and applying it closes peer interest (`peer = none`).
2. When the last v4 holder expires while a start is pending, ONE stop is sent.
3. When a surviving holder remains (or in v3, or when upstream finite expiry already ended),
   no stop is sent. -/
theorem last_v4_expiry_sends_stop :
    let expAct := run {} [.join 1 { expiry := some 5 }, .peer 0,
      .reply 0 (Reply.ok dflt .active), .tick 6]
    let expPend := run {} [.join 1 { expiry := some 5 }, .tick 6]
    let expRem := run {} [.join 1 { expiry := some 5 }, .join 2 {}, .tick 6]
    let expFinite := run { indefinite := false } [.join 1 { expiry := some 5 }, .peer 0,
      .reply 0 (Reply.ok dflt .active), .tick 6]
    expAct.holders = [] ∧ sends expAct = [(.start, 0), (.stop, 1)] ∧
    (step {} expAct (.peer 1)).peer = none ∧
    sends expPend = [(.start, 0), (.stop, 1)] ∧
    sends expRem = [(.start, 0)] ∧
    sends expFinite = [(.start, 0)] := by decide

/--  (`resetOrder` + all three v4 unordered-peer repairs):
1. Under `orderedPeer = true`, transport ordering survives `reset`, so pre-reset stop 1 CANNOT
   delete post-reset confirmed grant 2 (`peer = some {}`).
2. Under `orderedPeer = false`:
   Repair 1: confirmation of superseded stop 1 while holder 2 remains triggers fresh start 3.
   Repair 2: late attributable `SUBSCRIBED` to superseded start 0 after confirmed stop 1 with
     no holders triggers repair stop 2.
   Repair 3: first attributable `SUBSCRIBED` to superseded weaker start 0 triggers ONE repair
     start 2; a duplicate reply to start 0 triggers NO second repair; a mismatched echoed topic
     triggers NO repair. -/
theorem reset_transport_order_and_unordered_repairs :
    let crossed := run {} [.join 1 {}, .leave 1, .reset 0, .join 2 {}, .peer 2,
      .reply 2 (Reply.ok dflt .active), .peer 1]
    let unord : Policy := { orderedPeer := false }
    let rep1 := run unord [.join 1 {}, .leave 1, .join 2 {}, .reply 1 .confirmed]
    let rep2 := run unord [.join 1 {}, .leave 1, .reply 1 .confirmed,
      .reply 0 (Reply.ok unord .active)]
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    let rep3 := run unord [.join 1 slow, .join 2 fast,
      .reply 0 (Reply.ok unord .active), .reply 0 (Reply.ok unord .active)]
    let badEcho := run unord [.join 1 slow, .join 2 fast,
      .reply 0 (.success (some (tag .v4 .active)) none)]
    crossed.peer = some {} ∧ crossed.read 2 = .active ∧
    sends rep1 = [(.start, 0), (.stop, 1), (.start, 2), (.start, 3)] ∧
    sends rep2 = [(.start, 0), (.stop, 1), (.stop, 2)] ∧
    sends rep3 = [(.start, 0), (.start, 1), (.start, 2)] ∧
    sends badEcho = [(.start, 0), (.start, 1)] := by decide

/--  (`invalidPolicy`, echoed topic validation, off-grid timestamp):
1. With `peerInstance:= 0`, `issue` refuses encoding, queues NO transit packet, leaves
   `peer = none`, emits `wireSends = []` and `sends = []`, and `runChecked` returns
   `.error.invalidArgument`.
2. A reply with omitted or mismatched `echoedTopic` logs `.protocolError` and does not activate.
3. `decodeTimestamp` accepts whole-millisecond timestamps and rejects off-grid nanos (`500`). -/
theorem relay_gated_echo_and_timestamp :
    let badPol : Policy := { peerInstance := 0 }
    let sBad := run badPol [.join 1 {}, .peer 0]
    let sNoEcho := run {} [.join 1 {}, .reply 0 (.success (some (tag .v4 .active)) none)]
    sBad.peer = none ∧ wireSends sBad = [] ∧ sends sBad = [] ∧
    (match runChecked badPol [.join 1 {}] with
     | .error .invalidArgument => true
     | _ => false) = true ∧
    sNoEcho.read 1 = .pending ∧ sNoEcho.log.getLast? = some .protocolError ∧
    decodeTimestamp 1 5000000 = some 1005 ∧
    decodeTimestamp 1 500 = none ∧ decodeTimestamp (-1) 0 = none := by decide

/--  (`sharedRate`):
on a shared-instance cross-transport topic (`host = "b"`, `sameNetwork = false`,
`localInstance = peerInstance = 1`), `remote = false` (zero self-RPCs!) while
`remoteForwarding = true`, so sampling honors the 100 ms period (`count = 1`, not `2`). -/
theorem shared_instance_cross_transport_sampling :
    let p : Policy := { host := "b", sameNetwork := false }
    let slow : Options := { period := some 100 }
    let s := run p [.join 1 slow, .sample, .tick 1, .sample]
    p.remote = false ∧ p.remoteForwarding ⟨"b", 1, 1, 1, 0⟩ = true ∧
    s.next = 0 ∧ s.log.count (.sampled 1) = 1 := by decide

/-! ## Stage 5 Alignment & Defect Closure Theorems -/

/-- LRC-17 / `04:SUB-07` (`req~usubscription-v3-subscribe-remote-response~2`,
`req~usubscription-v3-subscribe-remote-topic-mismatch-ignored~2`,
`req~usubscription-v3-malformed-remote-reply-no-retry-change~1`):
1. Matching-topic `SUBSCRIBED` confirms; matching-topic present empty `status: {}` (`none`)
   is an admissible v3 refusal (`UNSUBSCRIBED`) that stops retry.
2. Absent `status` (`.malformed`), absent `topic`, wrong `topic`, `UNSUBSCRIBE_PENDING` (`3`),
   and unrecognized enum (`99`) log `.protocolError`, apply no status, and leave the v3
   timeout-retry decision unchanged. -/
theorem v3_remote_response_and_malformed_retry_preserved :
    let other : Uri := { v3.topic with resource := 32769 }
    let retryTail : List Event := [.tick 300001, .timer 0, .queue 0, .retry 0]
    let okSub := run v3 [.join 1 {}, .reply 0 (Reply.ok v3 .active)]
    let okRef := run v3 ([.join 1 {}, .reply 0 (.success none (some v3.topic))] ++ retryTail)
    let malAbsentStatus := run v3 ([.join 1 {}, .reply 0 .malformed] ++ retryTail)
    let malAbsentTopic := run v3
      ([.join 1 {}, .reply 0 (.success (some (tag .v3 .active)) none)] ++ retryTail)
    let malWrongTopic := run v3
      ([.join 1 {}, .reply 0 (.success (some (tag .v3 .active)) (some other))] ++ retryTail)
    let malCmdState := run v3
      ([.join 1 {}, .reply 0 (.success (some 3) (some v3.topic))] ++ retryTail)
    let malUnknown := run v3
      ([.join 1 {}, .reply 0 (.success (some 99) (some v3.topic))] ++ retryTail)
    okSub.read 1 = .active ∧
    okRef.read 1 = .off ∧ sends okRef = [(.start, 0)] ∧
    malAbsentStatus.read 1 = .pending ∧ malAbsentStatus.log.contains .protocolError ∧
      sends malAbsentStatus = [(.start, 0), (.start, 1)] ∧
    malAbsentTopic.read 1 = .pending ∧ malAbsentTopic.log.contains .protocolError ∧
      sends malAbsentTopic = [(.start, 0), (.start, 1)] ∧
    malWrongTopic.read 1 = .pending ∧ malWrongTopic.log.contains .protocolError ∧
      sends malWrongTopic = [(.start, 0), (.start, 1)] ∧
    malCmdState.read 1 = .pending ∧ sends malCmdState = [(.start, 0), (.start, 1)] ∧
    malUnknown.read 1 = .pending ∧ sends malUnknown = [(.start, 0), (.start, 1)] := by decide

#guard (run v3 [.join 1 {}, .reply 0 (.success (some (tag .v3 .active)) none)]).read 1 = .pending
#guard sends (run v3 [.join 1 {}, .reply 0 (.success (some (tag .v3 .active)) none),
  .tick 300001, .timer 0, .queue 0, .retry 0]) = [(.start, 0), (.start, 1)]

/-- LRC-69 / `04:SUB-01` (`req~usubscription-v3-pending-cancel-stop-required-with-survivor~1`):
When a pending v3 holder cancels while another pending holder survives silently, the resulting
remote `Unsubscribe` retries on every unanswered timeout until positively confirmed, superseded
by a newer command, or cleared by `Reset()`, while an answered failure neither confirms nor
triggers timeout retry. -/
theorem v3_pending_cancel_stop_retries_with_survivor :
    let base : List Event := [.join 1 {}, .join 2 {}, .leave 1]
    let r1 : List Event := base ++ [.tick 300001, .timer 1, .queue 1, .retry 1]
    let r2 : List Event := r1 ++ [.tick 600002, .timer 2, .queue 2, .retry 2]
    let confirmed := run v3 (r2 ++ [.reply 3 .confirmed,
        .tick 900003, .timer 3, .queue 3, .retry 3])
    let superseded := run v3 (r1 ++ [.join 2 {}, .tick 600002, .timer 2, .queue 2, .retry 2])
    let resetDone := run v3 (r1 ++ [.reset 0, .tick 600002, .timer 2, .queue 2, .retry 2])
    let failed := run v3 (base ++ [.reply 1 .failure, .tick 300001, .timer 1, .queue 1, .retry 1])
    sends (run v3 r1) = [(.start, 0), (.stop, 1), (.stop, 2)] ∧
    (run v3 r1).read 2 = .pending ∧
    sends (run v3 r2) = [(.start, 0), (.stop, 1), (.stop, 2), (.stop, 3)] ∧
    confirmed.debt = false ∧ confirmed.read 2 = .pending ∧
      sends confirmed = [(.start, 0), (.stop, 1), (.stop, 2), (.stop, 3)] ∧
    sends superseded = [(.start, 0), (.stop, 1), (.stop, 2), (.start, 3)] ∧
    resetDone.debt = false ∧ resetDone.calls = [] ∧
    failed.debt = true ∧ sends failed = [(.start, 0), (.stop, 1)] := by decide

#guard sends (run v3 [.join 1 {}, .join 2 {}, .leave 1,
  .tick 300001, .timer 1, .queue 1, .retry 1]) = [(.start, 0), (.stop, 1), (.stop, 2)]

/-- LRC-70 / `04:SUB-02` (`req~usubscription-v3-subscribe-remote-no-duplicate~1`,
`dsn~usubscription-v3-state-machine-remote-subscribe-reused~2`,
`req~usubscription-v3-remote-coverage-extend~2`):
1. After a finite v3 holder expires under a confirmed indefinite peer grant (`holders = []`), a
   subsequent join reuses the confirmed grant directly to `.active` with zero duplicate send.
2. When a finite peer grant itself has expired, a subsequent join sends a fresh `Subscribe`.
3. While a covering replacement `Subscribe` is in flight, a joiner covered by the replacement
   joins in `.pending` without duplicating the replacement or directly reusing the superseded
   shorter grant. -/
theorem v3_confirmed_grant_reused_after_empty_holders :
    let v3Fin : Policy := { v3 with indefinite := false }
    let reused := run v3 [.join 1 { expiry := some 5 }, .peer 0,
      .reply 0 (Reply.ok v3 .active), .tick 6, .join 2 { expiry := some 20 }]
    let expiredPeer := run v3Fin [.join 1 { expiry := some 5 }, .peer 0,
      .reply 0 (Reply.ok v3Fin .active), .tick 6, .join 2 { expiry := some 20 }]
    let run1 := run v3Fin [.join 1 { expiry := some 5 }, .reply 0 (Reply.ok v3Fin .active),
      .join 2 { expiry := some 15 }, .join 3 { expiry := some 12 }]
    reused.read 2 = .active ∧ sends reused = [(.start, 0)] ∧ reused.peer = some {} ∧
    expiredPeer.read 2 = .pending ∧ sends expiredPeer = [(.start, 0), (.start, 1)] ∧
    run1.read 3 = .pending ∧ sends run1 = [(.start, 0), (.start, 1)] := by decide

#guard (run v3 [.join 1 { expiry := some 5 }, .peer 0, .reply 0 (Reply.ok v3 .active),
  .tick 6, .join 2 {}]).read 2 = .active
#guard sends (run v3 [.join 1 { expiry := some 5 }, .peer 0, .reply 0 (Reply.ok v3 .active),
  .tick 6, .join 2 {}]) = [(.start, 0)]

/-- LRC-71 / `04:SUB-03` (`req~usubscription-v4-remote-stale-start-repair~3`,
`req~usubscription-v4-remote-stale-weaker-start-repair~2`,
`req~usubscription-v4-remote-stale-nonqualifying-no-repair-send~2`):
1. `answeredSuperseded` gates duplicate Repair 3 weaker-start sends ONLY and NEVER suppresses
   Repair 2 no-client withdrawal — including after prior Repair 3, after current-attempt
   completion, or on repeated duplicate `SUBSCRIBED` replies within `D`.
2. Non-qualifying replies (wrong topic, omitted topic, failure, inadmissible status) trigger zero
   repairs and do not prevent a subsequent first qualifying weaker-start repair.
3. Unattributable replies (omitted/wrong topic, `t > D`, post-`Reset()`)
   trigger zero withdrawals. -/
theorem v4_unordered_withdrawal_not_suppressed_by_answered_superseded :
    let unord : Policy := { orderedPeer := false }
    let other : Uri := { unord.topic with resource := 32769 }
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    -- S0 triggers Repair 3 while tracked, duplicate suppressed; then all cancel + stop confirms,
    -- and duplicate S0 SUBSCRIBED within D MUST still trigger Repair 2 withdrawal!
    let r3ThenR2 := run unord [.join 1 slow, .join 2 fast, .reply 1 (Reply.ok unord .active),
      .reply 0 (Reply.ok unord .active), .reply 0 (Reply.ok unord .active),
      .reply 2 (Reply.ok unord .active), .leave 1, .leave 2, .reply 3 .confirmed,
      .reply 0 (Reply.ok unord .active)]
    -- Repeated duplicate S0 SUBSCRIBED after withdrawal stop confirms withdraws again.
    let dupR2 := run unord [.join 1 {}, .leave 1, .reply 1 .confirmed,
      .reply 0 (Reply.ok unord .active), .reply 2 .confirmed, .reply 0 (Reply.ok unord .active)]
    -- S0 answered as current, then cancel + confirm, then duplicate S0 SUBSCRIBED withdraws.
    let answeredThenR2 := run unord [.join 1 {}, .reply 0 (Reply.ok unord .active), .leave 1,
      .reply 1 .confirmed, .reply 0 (Reply.ok unord .active)]
    -- Non-qualifying replies do not pollute `answeredSuperseded` before first qualifying Repair 3.
    let nonQualThenR3 := run unord [.join 1 slow, .join 2 fast, .reply 1 (Reply.ok unord .active),
      .reply 0 (.success (some (tag .v4 .active)) none),
      .reply 0 (.success (some (tag .v4 .active)) (some other)),
      .reply 0 .failure,
      .reply 0 (.success (some 0) (some unord.topic)),
      .reply 0 (Reply.ok unord .active),
      .reply 0 (Reply.ok unord .active)]
    -- Unattributable withdrawal controls: wrong topic, omitted topic, t > D, post-Reset.
    let ctrlBase : List Event := [.join 1 {}, .leave 1, .reply 1 .confirmed]
    let ctrlWrong := run unord
      (ctrlBase ++ [.reply 0 (.success (some (tag .v4 .active)) (some other))])
    let ctrlOmit := run unord
      (ctrlBase ++ [.reply 0 (.success (some (tag .v4 .active)) none)])
    let ctrlLate := run unord
      (ctrlBase ++ [.tick 300001, .reply 0 (Reply.ok unord .active)])
    let ctrlReset := run unord
      (ctrlBase ++ [.reset 0, .reply 0 (Reply.ok unord .active)])
    sends r3ThenR2 = [(.start, 0), (.start, 1), (.start, 2), (.stop, 3), (.stop, 4)] ∧
    sends dupR2 = [(.start, 0), (.stop, 1), (.stop, 2), (.stop, 3)] ∧
    sends answeredThenR2 = [(.start, 0), (.stop, 1), (.stop, 2)] ∧
    sends nonQualThenR3 = [(.start, 0), (.start, 1), (.start, 2)] ∧
    sends ctrlWrong = [(.start, 0), (.stop, 1)] ∧
    sends ctrlOmit = [(.start, 0), (.stop, 1)] ∧
    sends ctrlLate = [(.start, 0), (.stop, 1)] ∧
    sends ctrlReset = [(.start, 0), (.stop, 1)] := by decide

#guard sends (run { orderedPeer := false } [.join 1 {}, .leave 1, .reply 1 .confirmed,
  .reply 0 (Reply.ok { orderedPeer := false } .active), .reply 2 .confirmed,
  .reply 0 (Reply.ok { orderedPeer := false } .active)]) =
  [(.start, 0), (.stop, 1), (.stop, 2), (.stop, 3)]

/-- LRC-72 / `04:SUB-04` / `eval-04:SPEC-03`
(`def~usubscription-v4-remote-reply-correlation-retention~2`,
`req~usubscription-v4-remote-correlation-record-retained~1`,
`req~usubscription-v4-remote-unattributable-reply-ignored~1`,
`def~usubscription-v4-unsubscribe-positive-confirmation~3`,
`req~usubscription-v4-remote-stop-settled-once~1`,
`req~usubscription-v4-remote-stop-pending-marker~1`,
`req~usubscription-v4-remote-stale-stop-duplicate-no-repair-send~1`,
`req~usubscription-v4-remote-unsubscribe-late-expired-no-settle~2`):
1. Stop retry `U2` retains `U1`'s logical stop command identity `cmdId`.
2. With `D1 = 360000` (6 min) and 5-min retry timer (`300000`), eligible `U1`-first `OK` at
   `t = 330000` or at exact boundary `t = 360000` settles `L1` once, clears `debt`, cancels `U2`,
   triggers ONE stale-stop repair if superseded on an unordered peer,
   and suppresses duplicate `U2` `OK`.
3. `U2`-first `OK` settles `L1` once and suppresses a timely `U1` duplicate at `t ≤ D1`.
4. Wire `OK` for `U1` strictly past `D1` (`360001`), after an earlier terminal `.failure` on `U1`,
   or after authorized `Reset()` cannot settle `L1` and triggers zero repairs.
5. Two distinct logical stops keep `debt = true` until BOTH settle.
6. Post-timeout weaker start `S0` retains attribution through `D0 = 360000` inclusive (repair once
   at `360000`, ignored at `360001`). -/
theorem v4_stop_logical_identity_and_retention_bound :
    let p : Policy := { orderedPeer := false, rpcTimeout := some 360000 }
    let retryStop : List Event :=
      [.join 1 {}, .leave 1, .tick 300001, .timer 1, .queue 1, .retry 1]
    let stRetry := run p retryStop
    -- Eligible U1-first at exact boundary t = D1 = 360000 after S_new (id 3), then duplicate U2 OK.
    let u1First := run p (retryStop ++ [.join 2 {}, .tick 360000, .reply 1 .confirmed,
      .reply 2 .confirmed])
    -- U2-first, then timely U1 duplicate at t = 350000 <= D1.
    let u2First := run p (retryStop ++ [.join 2 {}, .tick 350000, .reply 2 .confirmed,
      .reply 1 .confirmed])
    -- Expired U1 wire OK at t = 360001 > D1 cannot settle L1; U2 then settles once.
    let u1Expired := run p (retryStop ++ [.tick 360001, .reply 1 .confirmed])
    -- Earlier terminal failure on U1 before D1 precludes later U1 wire OK before D1 from settling.
    let u1TermFail := run p [.join 1 {}, .leave 1, .tick 100000, .reply 1 .failure,
      .tick 200000, .reply 1 .confirmed]
    -- Authorized Reset clears debt and makes both U1 and U2 OKs unattributable.
    let afterReset := run p (retryStop ++ [.reset 0, .join 2 {}, .reply 1 .confirmed,
      .reply 2 .confirmed])
    -- Two distinct logical stops L1 (id 1) and L2 (id 3): settling L1 leaves L2 pending.
    let twoStopsMid := run p [.join 1 {}, .leave 1, .join 2 {}, .leave 2, .reply 1 .confirmed]
    let twoStopsAll := run p [.join 1 {}, .leave 1, .join 2 {}, .leave 2, .reply 1 .confirmed,
      .reply 3 .confirmed]
    -- Post-timeout weaker start S0 retains attribution at t = D0 = 360000, ignored at 360001.
    let slow : Options := { period := some 100 }
    let fast : Options := { period := some 10 }
    let postTimeoutBase : List Event := [.join 1 slow, .tick 300001, .timer 0, .queue 0, .retry 0,
      .join 2 fast, .reply 2 (Reply.ok p .active)]
    let postTimeoutAtD := run p (postTimeoutBase ++ [.tick 360000,
      .reply 0 (Reply.ok p .active), .reply 0 (Reply.ok p .active)])
    let postTimeoutPastD := run p (postTimeoutBase ++ [.tick 360001,
      .reply 0 (Reply.ok p .active)])
    stRetry.stopCmdOf 1 = some 0 ∧ stRetry.stopCmdOf 2 = some 0 ∧
    u1First.debt = false ∧
      sends u1First = [(.start, 0), (.stop, 1), (.stop, 2), (.start, 3), (.start, 4)] ∧
    u2First.debt = false ∧
      sends u2First = [(.start, 0), (.stop, 1), (.stop, 2), (.start, 3), (.start, 4)] ∧
    u1Expired.debt = true ∧
    u1TermFail.debt = true ∧
    afterReset.debt = false ∧
      sends afterReset = [(.start, 0), (.stop, 1), (.stop, 2), (.start, 3)] ∧
    twoStopsMid.debt = true ∧ twoStopsMid.lastStopConfirmed = false ∧
    twoStopsAll.debt = false ∧ twoStopsAll.lastStopConfirmed = true ∧
    sends postTimeoutAtD = [(.start, 0), (.start, 1), (.start, 2), (.start, 3)] ∧
    sends postTimeoutPastD = [(.start, 0), (.start, 1), (.start, 2)] := by decide

#guard (run { orderedPeer := false, rpcTimeout := some 360000 }
  [.join 1 {}, .leave 1, .tick 300001, .timer 1, .queue 1, .retry 1,
   .tick 360000, .reply 1 .confirmed]).debt = false
#guard (run { orderedPeer := false, rpcTimeout := some 360000 }
  [.join 1 {}, .leave 1, .tick 300001, .timer 1, .queue 1, .retry 1,
   .tick 360001, .reply 1 .confirmed]).debt = true

/-- LRC-73 / `04:SUB-05` (`req~usubscription-v4-remote-last-expiry-release~1`):
When a confirmed upstream grant survives a failed or malformed replacement `Subscribe`, expiring
the last holder still issues ONE remote `Unsubscribe` that clears peer interest, whereas an
explicit refusal (`UNSUBSCRIBED`) sends no stop. -/
theorem v4_failed_replacement_releases_residual_peer_grant :
    let slow : Options := { expiry := some 10, period := some 100 }
    let fast : Options := { expiry := some 10, period := some 10 }
    let failRep := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 .failure, .tick 11]
    let malRep := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 .malformed, .tick 11]
    let finPol : Policy := { indefinite := false }
    let finFail := run finPol [.join 1 { expiry := some 20, period := some 100 }, .peer 0,
      .reply 0 (Reply.ok finPol .active), .join 2 { expiry := some 10, period := some 100 },
      .leave 1, .join 2 { expiry := some 10, period := some 10 }, .reply 1 .failure, .tick 11]
    let refRep := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 (Reply.ok dflt .off), .tick 11]
    sends failRep = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    (step {} failRep (.peer 2)).peer = none ∧
    sends malRep = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    (step {} malRep (.peer 2)).peer = none ∧
    sends finFail = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    (step finPol finFail (.peer 2)).peer = none ∧
    sends refRep = [(.start, 0), (.start, 1)] := by decide

#guard sends (run {} [.join 1 { expiry := some 10, period := some 100 }, .peer 0,
  .reply 0 (Reply.ok dflt .active), .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .tick 11]) = [(.start, 0), (.start, 1), (.stop, 2)]

/-- LRC-74 / `04:SUB-06` (`req~usubscription-v3-fetch-subscribers~2`,
`dsn~usubscription-v3-fetch-subscriptions-unset-request~1`,
`dsn~usubscription-v3-fetch-subscriptions-invalid-subscriber-wildcard~1`,
`req~usubscription-v4-subscriber-filter-normalization~1`,
`req~usubscription-v4-fetch-subscriptions-subscriber-filter~2`):
1. V3 `FetchSubscribers` returns only confirmed `SUBSCRIBED` subscriber URIs (excluding pending
   and tracked refusals, which `FetchSubscriptions` still includes), and rejects invalid/wildcard
   topics and v4 calls.
2. V3 `FetchSubscriptions` rejects `.unset`, invalid subscriber URIs, and wildcard subscriber URIs.
3. V4 `FetchSubscriptions` normalizes empty authority (`""` → `p.host`) on admission and
   `subscriberFilter`, supports wildcard `subscriberFilter` patterns, and rejects invalid URIs. -/
theorem subscriber_uri_queries_and_v3_fetch_subscribers :
    let localShorthand : Uri := ⟨"", 80, 1, 2, 0⟩
    let localCanon : Uri := ⟨"a", 80, 1, 2, 0⟩
    let peerSub : Uri := ⟨"peer", 0, 1, 4, 0⟩
    let anySub : Uri := ⟨"*", 65535, 65535, 255, 65535⟩
    let peerWild : Uri := ⟨"peer", 65535, 65535, 255, 65535⟩
    let invalidSub : Uri := ⟨"a", 80, 0, 2, 0⟩
    let wildAuthSub : Uri := ⟨"*", 80, 1, 2, 0⟩
    let wildTopic : Uri := { v3.topic with instanceId := 65535 }
    let nonTopic : Uri := { v3.topic with resource := 32767 }
    -- V3 FetchSubscribers: pending excluded, refusal excluded, active included, bad topic rejected.
    let v3Pend := run v3 [.joinUri 1 localCanon {}, .fetchSubscribers v3.topic]
    let v3Ref := run v3 [.joinUri 1 localCanon {}, .reply 0 (Reply.ok v3 .off),
      .fetchSubscribers v3.topic]
    let v3Act := run v3 [.joinUri 1 localCanon {}, .reply 0 (Reply.ok v3 .active),
      .fetchSubscribers v3.topic]
    let v3BadTopic := run v3 [.fetchSubscribers wildTopic]
    let v3NonTopic := run v3 [.fetchSubscribers nonTopic]
    let v4FetchSubs := run {} [.fetchSubscribers dflt.topic]
    -- V3 FetchSubscriptions: unset, invalid subscriber, wildcard subscriber rejected;
    -- exact matches.
    let v3Unset := run v3 [.joinUri 1 localCanon {}, .query (.v3 .unset)]
    let v3BadSub := run v3 [.joinUri 1 localCanon {}, .query (.v3 (.subscriberUri invalidSub))]
    let v3WildSub := run v3 [.joinUri 1 localCanon {}, .query (.v3 (.subscriberUri wildAuthSub))]
    let v3MatchSub := run v3 [.joinUri 1 localCanon {}, .query (.v3 (.subscriberUri localCanon))]
    -- V4 FetchSubscriptions: empty-authority normalization, wildcard matching,
    -- invalid filter rejection.
    let v4Setup : List Event := [.joinUri 1 localShorthand {}, .joinUri 2 peerSub {}]
    let v4Norm := run {} (v4Setup ++ [.query (.v4 { subscriberUri := some localShorthand })])
    let v4WildAll := run {} (v4Setup ++ [.query (.v4 { subscriberUri := some anySub })])
    let v4WildPeer := run {} (v4Setup ++ [.query (.v4 { subscriberUri := some peerWild })])
    let v4BadSub := run {} (v4Setup ++ [.query (.v4 { subscriberUri := some invalidSub })])
    v3Pend.log.getLast? = some (.fetchedSubscribers []) ∧
    v3Ref.log.getLast? = some (.fetchedSubscribers []) ∧
    v3Act.log.getLast? = some (.fetchedSubscribers [localCanon]) ∧
    v3BadTopic.log.getLast? = some (.error .invalidArgument) ∧
    v3NonTopic.log.getLast? = some (.error .invalidArgument) ∧
    v4FetchSubs.log.getLast? = some (.error .invalidArgument) ∧
    v3Unset.log.getLast? = some (.error .invalidArgument) ∧
    v3BadSub.log.getLast? = some (.error .invalidArgument) ∧
    v3WildSub.log.getLast? = some (.error .invalidArgument) ∧
    v3MatchSub.log.getLast? = some (.fetched [⟨v3.topic, ⟨1, localCanon, {}⟩, .pending⟩]) ∧
    v4Norm.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, ⟨"a", 80, 1, 2, 0⟩, {}⟩, .pending⟩]) ∧
    (match v4WildAll.log.getLast? with | some (.fetched rs) => rs.length | _ => 0) = 2 ∧
    v4WildPeer.log.getLast? = some (.fetched [⟨dflt.topic, ⟨2, peerSub, {}⟩, .pending⟩]) ∧
    v4BadSub.log.getLast? = some (.error .invalidArgument) := by decide

#guard (run v3 [.joinUri 1 ⟨"a", 80, 1, 2, 0⟩ {}, .reply 0 (Reply.ok v3 .active),
  .fetchSubscribers v3.topic]).log.getLast? = some (.fetchedSubscribers [⟨"a", 80, 1, 2, 0⟩])
#guard (run v3 [.join 1 {}, .query (.v3 .unset)]).log.getLast? = some (.error .invalidArgument)
#guard (run {} [.joinUri 1 ⟨"", 80, 1, 2, 0⟩ {},
  .query (.v4 { subscriberUri := some ⟨"", 80, 1, 2, 0⟩ })]).log.getLast? =
  some (.fetched [⟨dflt.topic, ⟨1, ⟨"a", 80, 1, 2, 0⟩, {}⟩, .pending⟩])

/-! ## Wave TB-3 Regressions (`E05`, `E06`) -/

/-- Canonical v4 caller mutation key (`E05` / `B11` / `ODD-B-B05`,
`def~usubscription-v4-caller-identity~2`, `req~usubscription-v4-caller-identity-source~2`,
`req~usubscription-v4-subscribe~3`, `req~usubscription-v4-unsubscribe~3`):
1. Alias renewal in BOTH spelling orders (`/80/1/2/0` as 1 ↔ `//a/80/1/2/0` as 2) produces ONE
   holder, preserves the prior sampling cursor (`last`), and alias leave leaves zero holders with
   idempotent repeat leave.
2. Distinct authorities with identical local fields (`//a/80/1/2/0` vs `//other/80/1/2/0`) stay
   separate; cancelling `/80/1/2/0` removes only `//a/80/1/2/0`.
3. Reusing numeric handle `1` for `//other/80/1/2/0` is rejected with `InvalidArgument` without
   collapsing distinct callers.
4. Observer registration/unregistration and `FetchSubscriptions` filters honor canonical keys. -/
theorem v4_canonical_caller_key_regression :
    let shortUri : Uri := ⟨"", 80, 1, 2, 0⟩
    let canonUri : Uri := ⟨"a", 80, 1, 2, 0⟩
    let otherUri : Uri := ⟨"other", 80, 1, 2, 0⟩
    let paced : Options := { period := some 100 }
    -- Order 1: shorthand as 1, sample cursor set, then qualified as 2 -> 1 holder, cursor kept.
    let ord1 := run {} [.joinUri 1 shortUri paced, .reply 0 (Reply.ok dflt .active),
      .sample, .tick 1, .joinUri 2 canonUri paced]
    let ord1Left := step {} ord1 (.leaveUri canonUri)
    let ord1Idem := step {} ord1Left (.leaveUri shortUri)
    -- Order 2: qualified as 2, sample cursor set, then shorthand as 1 -> 1 holder, cursor kept.
    let ord2 := run {} [.joinUri 2 canonUri paced, .reply 0 (Reply.ok dflt .active),
      .sample, .tick 1, .joinUri 1 shortUri paced]
    let ord2Left := step {} ord2 (.leaveUri shortUri)
    let ord2Idem := step {} ord2Left (.leave 2)
    -- Distinct authorities with identical local fields stay separate; shorthand cancels local only.
    let twoAuth := run {} [.joinUri 1 canonUri {}, .joinUri 2 otherUri {}]
    let afterLocalLeave := step {} twoAuth (.leaveUri shortUri)
    -- Reusing numeric handle 1 for distinct authority `other` is rejected.
    let rebind := run {} [.joinUri 1 canonUri {}, .joinUri 1 otherUri {}]
    -- Observer aliases deduplicate and cancel across spellings; filters match canonical key.
    let obs := run {} [.watchUri shortUri, .watchUri canonUri, .joinUri 1 canonUri {}]
    let obsOff := step {} obs (.unwatchUri shortUri)
    let qAlias := step {} ord1 (.query (.v4 { subscriber := some 2 }))
    let qShort := step {} ord1 (.query (.v4 { subscriberUri := some shortUri }))
    let qOther := step {} twoAuth (.query (.v4 { subscriberUri := some otherUri }))
    ord1.holders.length = 1 ∧ (ord1.holders.head?.bind Holder.last) = some 0 ∧
    ord1.readUri dflt shortUri = .active ∧ ord1.readUri dflt canonUri = .active ∧
    ord1.read 1 = .active ∧ ord1.read 2 = .active ∧
    ord1Left.holders = [] ∧ ord1Left.read 1 = .off ∧ ord1Left.read 2 = .off ∧
    ord1Idem.holders = [] ∧ sends ord1Idem = [(.start, 0), (.stop, 1)] ∧
    ord2.holders.length = 1 ∧ (ord2.holders.head?.bind Holder.last) = some 0 ∧
    ord2Left.holders = [] ∧ sends ord2Idem = [(.start, 0), (.stop, 1)] ∧
    twoAuth.holders.length = 2 ∧
    afterLocalLeave.holders.length = 1 ∧
    afterLocalLeave.readUri dflt canonUri = .off ∧
    afterLocalLeave.readUri dflt otherUri = .pending ∧
    rebind.holders.length = 1 ∧ rebind.log.getLast? = some (.error .invalidArgument) ∧
    rebind.readUri dflt canonUri = .pending ∧ rebind.readUri dflt otherUri = .off ∧
    obs.observerUris = [canonUri] ∧
    obs.log.any (fun o => match o with | .observeUri u _ => u == canonUri | _ => false) = true ∧
    obsOff.observerUris = [] ∧
    qAlias.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, canonUri, paced⟩, .active⟩]) ∧
    qShort.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, canonUri, paced⟩, .active⟩]) ∧
    qOther.log.getLast? = some (.fetched [⟨dflt.topic, ⟨2, otherUri, {}⟩, .pending⟩]) := by decide

/-- Pending peer interest and established grant reuse across replacement (`E06` / `ODD-B-B03` /
`ODD-B-B04`, `req~usubscription-v4-remote-last-expiry-release~1`,
`req~usubscription-v4-subscribe-remote~3`,
`req~usubscription-v4-subscribe-remote-no-duplicate-send~2`):
1. Pending first reply (`SUBSCRIBE_PENDING`) + failed replacement + final expiry sends ONE stop 2;
   duplicate tick sends no extra stop.
2. Active first reply + failed replacement + final expiry sends ONE stop 2.
3. Finite expired interest (`indefinite := false`) sends ZERO stop on both pending and active paths.
4. `100 → 10 (fail) → 100` with an active first grant restores `.active` and sends ONLY starts 0, 1.
5. `100 → 10 (fail) → 100` with a pending-only first reply does NOT treat pending as `.active`.
6. Stronger surviving demand (`holder 2` at period 10) prevents reusing period 100.
7. Outstanding stop debt forces a new start even when an earlier grant would have covered.
8. v3 controls preserve v3 behavior (no v4 auto-stop on last expiry). -/
theorem v4_peer_coverage_and_residual_interest_regression :
    let slow : Options := { expiry := some 10, period := some 100 }
    let fast : Options := { expiry := some 10, period := some 10 }
    let finPol : Policy := { indefinite := false }
    -- 1. Pending first reply + failed replacement + final expiry (+ duplicate tick).
    let pendFail := run {} [.join 1 slow, .reply 0 (Reply.ok dflt .pending),
      .join 1 fast, .reply 1 .failure, .tick 11]
    let pendFailDup := step {} pendFail (.tick 11)
    -- 2. Active first reply + failed replacement + final expiry.
    let actFail := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 .failure, .tick 11]
    -- 3. Finite expired interest needs no stop (both pending and active first replies).
    let finPend := run finPol [.join 1 slow, .reply 0 (Reply.ok finPol .pending),
      .join 1 fast, .reply 1 .failure, .tick 11]
    let finAct := run finPol [.join 1 slow, .peer 0, .reply 0 (Reply.ok finPol .active),
      .join 1 fast, .reply 1 .failure, .tick 11]
    -- 4. 100 -> 10 (fail) -> 100 with active first grant sends only starts 0, 1; restores active.
    let restore100 := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 1 fast, .reply 1 .failure, .join 1 slow]
    -- 5. Pending-only first reply must NOT be treated as active on restoring 100.
    let pendOnly100 := run {} [.join 1 slow, .reply 0 (Reply.ok dflt .pending),
      .join 1 fast, .reply 1 .failure, .join 1 slow]
    -- 6. Surviving stronger demand (holder 2 at period 10) blocks period-100 reuse.
    let strongerSurv := run {} [.join 1 slow, .peer 0, .reply 0 (Reply.ok dflt .active),
      .join 2 fast, .reply 1 .failure, .join 1 slow]
    -- 7. Outstanding stop debt forces a new start.
    let debtJoin := run {} [.join 1 slow, .reply 0 (Reply.ok dflt .active),
      .leave 1, .join 1 slow]
    -- 8. v3 control: last expiry does not emit v4 auto-stop.
    let v3Ctrl := run v3 [.join 1 slow, .reply 0 (Reply.ok v3 .pending),
      .join 1 fast, .reply 1 .failure, .tick 11]
    sends pendFail = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    sends pendFailDup = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    sends actFail = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    sends finPend = [(.start, 0), (.start, 1)] ∧
    sends finAct = [(.start, 0), (.start, 1)] ∧
    sends restore100 = [(.start, 0), (.start, 1)] ∧ restore100.read 1 = .active ∧
    pendOnly100.read 1 = .pending ∧
    sends strongerSurv = [(.start, 0), (.start, 1), (.start, 2)] ∧
    strongerSurv.read 1 = .pending ∧
    sends debtJoin = [(.start, 0), (.stop, 1), (.start, 2)] ∧
    sends v3Ctrl = [(.start, 0), (.start, 1)] := by decide

-- Concrete E06 `#guard` witnesses.
#guard sends (run {} [.join 1 { expiry := some 10, period := some 100 },
  .reply 0 (Reply.ok dflt .pending),
  .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .tick 11]) = [(.start, 0), (.start, 1), (.stop, 2)]
#guard sends (run {} [.join 1 { expiry := some 10, period := some 100 },
  .peer 0, .reply 0 (Reply.ok dflt .active),
  .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .join 1 { expiry := some 10, period := some 100 }]) =
  [(.start, 0), (.start, 1)]
#guard (run {} [.join 1 { expiry := some 10, period := some 100 },
  .peer 0, .reply 0 (Reply.ok dflt .active),
  .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .join 1 { expiry := some 10, period := some 100 }]).read 1 = .active
#guard sends (run { indefinite := false } [.join 1 { expiry := some 10, period := some 100 },
  .reply 0 (Reply.ok { indefinite := false } .pending),
  .join 1 { expiry := some 10, period := some 10 },
  .reply 1 .failure, .tick 11]) = [(.start, 0), (.start, 1)]

/-! ## Overlap, late replies and teardown -/

private def shortLease : Options := { expiry := some 5 }
private def longLease : Options := { expiry := some 15 }
private def bounded3 : Policy := { version := .v3, indefinite := false }
private def bounded4 : Policy := { indefinite := false }
private def strengthening (p : Policy) : List Event :=
  [.join 1 shortLease, .peer 0, .reply 0 (Reply.ok p .active), .join 2 longLease]

/-- A third 5 ms client joins the live 15 ms replacement pending. Failure leaves
insufficient coverage, even though the 5 ms grant would cover the new client alone.
See req~usubscription-v3-subscribe-remote~2 and
dsn~usubscription-v3-state-machine-remote-subscribe-pending~3. -/
theorem v3_overlap :
    let xs := strengthening bounded3
    let a := run bounded3 (xs ++ [.join 3 shortLease])
    let b := run bounded3 (xs ++ [.reply 1 .failure, .join 3 shortLease])
    let c := run bounded3 (xs ++ [.join 3 {}])
    a.calls.map Call.id = [1] ∧ a.holders.map Holder.status = [.pending, .pending, .pending] ∧
    a.next = 2 ∧ b.next = 3 ∧ b.calls.map Call.options = [longLease] ∧
    b.read 2 = .pending ∧ b.read 3 = .pending ∧
    c.next = 3 ∧ c.calls.map Call.options = [{}] := by decide

#guard (run bounded3 (strengthening bounded3 ++ [.join 3 shortLease])).read 3 = .pending
#guard (run bounded3 (strengthening bounded3 ++ [.reply 1 .failure, .join 3 shortLease])).next = 3

private def relaxed (r : Reply) : State :=
  run bounded4 (strengthening bounded4 ++ [.reply 1 r, .leave 2, .join 3 shortLease])

/-- Caller-only reuse and the two distinct answered cases. Mixed status survives
fetch, sampling and unrelated removal. See
dsn~usubscription-v4-state-machine-remote-subscribe-pending~2
and req~usubscription-v4-fetch-subscriptions~3. -/
theorem v4_overlap :
    let openCall := run bounded4 (strengthening bounded4 ++ [.leave 2, .join 3 shortLease])
    let reuse := relaxed .failure
    let pending := relaxed (Reply.ok bounded4 .pending)
    let bad := relaxed .malformed
    let refused := relaxed (Reply.ok bounded4 .off)
    let rec1 : Subscriber := ⟨1, ⟨"a", 1, 1, 1, 0⟩, shortLease⟩
    let rec3 : Subscriber := ⟨3, ⟨"a", 3, 1, 1, 0⟩, shortLease⟩
    openCall.calls.map Call.id = [1] ∧ openCall.next = 2 ∧ openCall.read 3 = .pending ∧
    reuse.next = 2 ∧ reuse.read 1 = .pending ∧ reuse.read 3 = .active ∧
    reuse.readUri bounded4 rec1.uri = .pending ∧
    reuse.log.count (.publish ⟨bounded4.topic, rec1, .active⟩) = 1 ∧
    (step bounded4 reuse .fetch).log.getLast? =
      some (.fetched [⟨bounded4.topic, rec3, .active⟩, ⟨bounded4.topic, rec1, .pending⟩]) ∧
    (step bounded4 reuse .sample).log.count (.sampled 1) = 0 ∧
    (step bounded4 reuse .sample).log.count (.sampled 3) = 1 ∧
    (step bounded4 reuse (.leave 3)).read 1 = .pending ∧
    pending.next = 3 ∧ pending.read 3 = .pending ∧ bad.next = 3 ∧ bad.read 3 = .pending ∧
    refused.next = 3 ∧ refused.read 1 = .pending := by decide

#guard (relaxed .failure).holders.map Holder.status = [.active, .pending]
#guard (relaxed (Reply.ok bounded4 .pending)).calls.map Call.id = [2]

private def six : Policy := { rpcTimeout := some 360000 }
private def dispatch (id : Nat) : List Event := [.timer id, .queue id, .retry id]

/-- At equal time, acceptance before the timer can activate, acceptance after it cannot.
Stop OK remains eligible after a timer, including between queue and resend. -/
theorem timer_orders :
    let a := [Event.join 1 {}, .tick 300000]
    let b := [Event.join 1 {}, .leave 1, .tick 300000]
    let win := run six (a ++ [.reply 0 (Reply.ok six .active)] ++ dispatch 0)
    let lose := run six (a ++ [.timer 0, .reply 0 (Reply.ok six .active)])
    let retryA := run six (a ++ dispatch 0 ++ [.reply 0 (Reply.ok six .active)])
    let winB := run six (b ++ [.reply 1 .confirmed] ++ dispatch 1)
    let lateB := run six (b ++ [.timer 1, .queue 1, .reply 1 .confirmed, .retry 1])
    let retryB := run six (b ++ dispatch 1)
    let atD := step six (step six retryB (.tick 360000)) (.reply 1 .confirmed)
    let pastD := step six (step six retryB (.tick 360001)) (.reply 1 .confirmed)
    win.read 1 = .active ∧ win.next = 1 ∧ lose.read 1 = .pending ∧
    lose.calls.map Call.phase = [.timedOut] ∧
    (step six (step six lose (.queue 0)) (.retry 0)).next = 2 ∧
    retryA.next = 2 ∧ retryA.read 1 = .pending ∧ retryA.calls.map Call.due = [600000] ∧
    winB.next = 2 ∧ !winB.debt ∧ lateB.next = 2 ∧ !lateB.debt ∧
    retryB.next = 3 ∧ retryB.stopCmdOf 2 = some 0 ∧ retryB.calls.map Call.due = [600000] ∧
    atD.calls = [] ∧ !atD.debt ∧ pastD.debt ∧ pastD.calls.map Call.id = [2] := by decide

#guard (run six ([.join 1 {}, .tick 300000] ++ dispatch 0)).next = 2
#guard (run six ([.join 1 {}, .leave 1, .tick 300000] ++ dispatch 1)).next = 3
#guard (run six [.join 1 {}, .tick 299999, .timer 0]).calls.map Call.phase = [.live]
#guard (run {} [.join 1 {}, .tick 300000, .reply 0 (Reply.ok dflt .active), .timer 0]).read 1 =
  .active
#guard (run {} [.join 1 {}, .tick 300000, .timer 0, .reply 0 (Reply.ok dflt .active)]).read 1 =
  .pending

private def expireAfter (p : Policy) (r : Reply) : State :=
  run p [.join 1 shortLease, .peer 0, .reply 0 r, .tick 6, .tick 7]

/-- A malformed terminal success stops ordinary retry but cannot rule out peer interest.
An explicit refusal or a finite already-ended lease does rule it out. -/
theorem malformed_release :
    let m := expireAfter {} .malformed
    let withdrawn := step {} (step {} m (.peer 1)) (.reply 1 .confirmed)
    let omitted := expireAfter {} (.success (some 3) none)
    m.holders = [] ∧ m.peer = some {} ∧ sends m = [(.start, 0), (.stop, 1)] ∧
    m.log.contains .protocolError ∧ withdrawn.peer = none ∧ withdrawn.residual = [] ∧
    withdrawn.lastStopConfirmed ∧ sends omitted = sends m ∧
    (expireAfter bounded4 .malformed).next = 1 ∧
    (run {} [.join 1 shortLease, .reply 0 (Reply.ok dflt .off), .tick 6]).next = 1 := by decide

#guard (expireAfter {} .malformed).calls.map Call.kind = [.stop]

private def unordered : Policy := { orderedPeer := false }
private def refusedAfterStop : State :=
  run unordered [.join 1 {}, .leave 1, .peer 1, .reply 1 .confirmed, .join 2 {},
    .reply 2 (Reply.ok unordered .off), .leave 2, .peer 0]

/-- The latest confirmed stop survives an intervening refused start. Departure itself
sends nothing (req~usubscription-v4-unsubscribe-refusal-no-remote~1). The stale active
answer separately requires withdrawal, and a new logical stop replaces the identity. -/
theorem latest_stop_repair :
    let s := refusedAfterStop
    let t := step unordered s (.reply 0 (Reply.ok unordered .active))
    let afterPeer := step unordered t (.peer 3)
    s.peer = some {} ∧ s.holders = [] ∧ s.next = 3 ∧ s.lastStopConfirmed ∧
    s.latestStopCmd = some 0 ∧ t.latestStopCmd = some 1 ∧ !t.lastStopConfirmed ∧
    sends t = [(.start, 0), (.stop, 1), (.start, 2), (.stop, 3)] ∧ afterPeer.peer = none ∧
    !(step unordered t (.reset 0)).lastStopConfirmed := by decide

#guard (step unordered refusedAfterStop (.reply 0 (Reply.ok unordered .active))).next = 4

private def firstEmpty : State :=
  run unordered [.join 1 { period := some 100 }, .leave 1, .reply 0 (Reply.ok unordered .active)]

/-- Record the first answer even without holders. A duplicate cannot repair weaker
demand, but still withdraws after confirmation when nobody is tracked. -/
theorem empty_first_answer :
    let reply0 := Event.reply 0 (Reply.ok unordered .active)
    let stronger := step unordered firstEmpty (.join 2 { period := some 10 })
    let settled := step unordered firstEmpty (.reply 1 .confirmed)
    firstEmpty.answeredSuperseded = [0] ∧ firstEmpty.next = 2 ∧
    stronger.next = 3 ∧ (step unordered stronger reply0).next = 3 ∧
    (step unordered stronger reply0).calls = stronger.calls ∧
    sends (step unordered settled reply0) = [(.start, 0), (.stop, 1), (.stop, 2)] := by decide

#guard firstEmpty.answeredSuperseded = [0]

/-- Reset erases attribution, never the packet's original deadline. -/
theorem reset_rpc_deadlines :
    let p : Policy := { rpcTimeout := some 2 }
    let pre := [Event.join 1 {}, .reset 0]
    let atTwo := run p (pre ++ [.tick 2, .peer 0])
    let afterTwo := run p (pre ++ [.tick 3, .peer 0])
    let later := run six (pre ++ [.tick 310000, .peer 0, .reply 0 (Reply.ok six .active)])
    let stop := run six [.join 1 {}, .peer 0, .leave 1, .reset 0, .tick 360000, .peer 1]
    atTwo.peer = some {} ∧ afterTwo.peer = none ∧ later.peer = some {} ∧
    later.calls = [] ∧ later.supersededStarts = [] ∧ later.read 1 = .off ∧ later.next = 1 ∧
    stop.peer = none ∧ stop.stopRecords = [] ∧ stop.pendingStops = [] := by decide

#guard (run { rpcTimeout := some 2 } [.join 1 {}, .reset 0, .tick 3, .peer 0]).peer = none
#guard (run six [.join 1 {}, .reset 0, .tick 310000, .peer 0]).peer = some {}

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

private def blockedTTL (p : Policy) : Bool :=
  let s := run p [.join 1 {}]
  (p.activate matches .error .invalidArgument) && s.next == 0 && s.holders.isEmpty &&
    s.transit.isEmpty && s.handleBindings.isEmpty && s.log == [.error .invalidArgument]

private def timedCall (ms : Nat) : Bool :=
  let p : Policy := { rpcTimeout := some ms }
  let s := run p [.tick 20, .join 1 {}]
  match s.log.reverse with
  | .subscribed _ .pending :: .transmitted 0 r :: .sent c :: _ =>
    r.ttl == ms && c.rpcDue == 20 + ms && c.due == 300020 &&
      r.body == fields .v4 p.topic .start {}
  | _ => false

/-- Check both ends of the uint32 interval, the v3 fallback and an independent override. -/
theorem ttl_edges :
    blockedTTL { rpcTimeout := some 0 } ∧ blockedTTL { rpcTimeout := some 4294967296 } ∧
    blockedTTL { v3 with v3Timeout := 4294967296 } ∧ timedCall 1 ∧ timedCall 4294967295 ∧
    (run { v3 with v3Timeout := 4294967295 } [.join 1 {}]).calls.map Call.rpcDue =
      [4294967295] ∧
    (run { v3 with v3Timeout := 4294967296, rpcTimeout := some 1 }
      [.join 1 {}]).calls.map Call.rpcDue = [1] := by decide

#guard blockedTTL { rpcTimeout := some 0 } && blockedTTL { rpcTimeout := some 4294967296 }
#guard timedCall 1 && timedCall 4294967295

/-- The malformed raw-input and invalid normalized-input branches both preserve all state
except the error, even on renewal. An out-of-calendar expiration cannot enter a relay. -/
theorem calendar_rejected (p : Policy) (s : State) (id : Nat) (u : Option Uri)
    (t : Int × Int) (q : Option UInt32) (o : Options)
    (bad : decodeTimestamp t.1 t.2 = none) (high : o.validFor .start = false) :
    step p s (.joinWire id u (some t) q) = invalid s ∧ joinWithUri p s id u o = invalid s ∧
    encodeCall p (newCall p s .start o) = none := by
  cases t
  simp [step, decodeOptions, bad, joinWithUri, high, encodeCall, newCall, relay]

private def deniedTime (e : Event) : Bool :=
  (runChecked bounded4 [.join 1 shortLease, e]).toOption.any fun s =>
    s.log.getLast? == some (.error .invalidArgument) && s.holders.map Holder.options ==
      [shortLease] && wireSends s == [0] && s.handleBindings.length == 1

/-- Last legal second, off-grid nanoseconds, overflow, omission and past renewals use
the actual event path, including checked activation. -/
theorem timestamp_edges :
    let valid := Event.joinWire 1 none (some (253402300799, 999000000)) (some 0)
    let last : Options := { expiry := some 253402300799999, period := some 0 }
    decodeTimestamp 253402300799 999000000 = some 253402300799999 ∧
    decodeTimestamp 253402300800 0 = none ∧ decodeTimestamp 0 1000000000 = none ∧
    (run bounded4 [valid]).calls.map Call.options = [last] ∧
    (run bounded4 [.joinWire 1 none none none]).calls.map Call.options = [{}] ∧
    deniedTime (.joinWire 1 none (some (0, 500)) none) ∧
    deniedTime (.joinWire 1 none (some (253402300800, 0)) none) ∧
    deniedTime (.join 1 { expiry := some 253402300800000 }) ∧
    (run bounded4 [.tick 5, .joinWire 1 none (some (0, 5000000)) none]).next = 1 ∧
    (run bounded4 [.tick 6, .joinWire 1 none (some (0, 5000000)) none]).next = 0 := by decide

#guard deniedTime (.joinWire 1 none (some (0, 1)) none)
#guard deniedTime (.join 2 { expiry := some 253402300800000 })
#guard (relay .v4 "a" 1 1 dflt.topic .start { expiry := some 253402300800000 }).isNone

private def localKey : Uri := ⟨"a", 80, 1, 2, 0⟩
private def shortKey : Uri := { localKey with host := "" }
private def otherKey : Uri := { localKey with host := "other" }
private def seen (u : Uri) : State :=
  run {} [.watchUri otherKey, .joinUri 1 u {}, .query (.v4 {}), .reset 0]

/-- Fully qualified holder and observer sinks survive binding removal. The two roles
carry the same change payload (req~usubscription-v4-change-message-type~1). Explicit
leave retains req~usubscription-v4-unsubscribe-last-remote-change-context-subscriber~1. -/
theorem durable_keys :
    let s := seen shortKey
    let c : Change := ⟨dflt.topic, ⟨1, localKey, {}⟩, .off⟩
    let a := run {} [.joinUri 1 shortKey {}, .leaveUri localKey]
    s.log = (seen localKey).log ∧ s.log ≠ (seen otherKey).log ∧ s.handleBindings = [] ∧
    s.log.contains (.fetched [{ c with status := .pending }]) ∧
    s.log.reverse.take 4 = [.ok, .observeUri otherKey c, .notify c, .cleared] ∧
    (s.log.reverse.take 4).filterMap Output.sink? = [otherKey, localKey] ∧
    a.log.contains (.publish c) ∧ !a.log.contains (.notify c) := by decide

#guard (seen localKey).log != (seen otherKey).log
#guard (seen shortKey).log == (seen localKey).log

private def terminal : Policy := { host := "b" }
private def local3 : Policy := { terminal with version := .v3 }

/-- Numeric wraparound, wildcard service, nonconcrete authority and invalid source resource
are rejected before mutating holders, registrations or bindings. -/
theorem shorthand_checked :
    let s := run terminal [.join 1 {}, .leave 65537, .join 65535 {}, .watch 65536,
      .query (.v4 { subscriber := some 65537 })]
    s.read 1 = .active ∧ s.holders.length = 1 ∧ s.handleBindings.length = 1 ∧
    s.observerUris = [] ∧ s.log.count (.error .invalidArgument) = 4 ∧
    (run { host := "*" } [.join 1 {}]).holders = [] ∧
    (run {} [.joinUri 1 { localKey with resource := 1 } {}]).holders = [] ∧
    (run local3 [.join 1 {}, .leave 65537, .query (.v3 (.subscriber 65537))]).read 1 =
      .active ∧ (run terminal [.join 65534 {}]).read 65534 = .active := by decide

#guard (run terminal [.join 1 {}, .leave 65537]).read 1 = .active
#guard (run terminal [.join 65535 {}]).holders.isEmpty

private def alias3 : State :=
  run local3 [.joinUri 1 localKey shortLease, .joinUri 2 localKey longLease,
    .fetchSubscribers local3.topic]

/-- A v3 renewal replaces the same subscriber regardless of handle. Both aliases read,
query and remove that single identity. -/
theorem v3_aliases :
    let c : Change := ⟨local3.topic, ⟨1, localKey, longLease⟩, .active⟩
    let query := fun sel => (step local3 alias3 (.query (.v3 sel))).log.getLast?
    alias3.holders.length = 1 ∧ alias3.read 1 = .active ∧ alias3.read 2 = .active ∧
    alias3.log.getLast? = some (.fetchedSubscribers [localKey]) ∧
    query (.subscriber 2) = some (.fetched [c]) ∧
    query (.subscriberUri localKey) = some (.fetched [c]) ∧
    query (.topic local3.topic) = some (.fetched [c]) ∧
    (step local3 alias3 (.leave 2)).holders = [] ∧
    (step local3 alias3 (.leaveUri localKey)).holders = [] := by decide

#guard alias3.log.getLast? = some (.fetchedSubscribers [localKey])

private def noTopic : Policy := { dflt with topic := { dflt.topic with resource := 0 } }
private def secondTopic : Policy := { dflt with topic := { dflt.topic with resource := 32769 } }

/-- Empty registration requests share a registry across projections, even at a non-topic
resource. See req~usubscription-v4-register-notifications-request-signature~1,
req~usubscription-v4-unregister-notifications-request-signature~1,
req~usubscription-v4-register-notifications~1, req~usubscription-v4-unregister-notifications~1.
The v3 topic guard remains under dsn~usubscription-v3-register-notifications-invalid-topic~1
and dsn~usubscription-v3-unregister-notifications-invalid-topic~1. -/
theorem observer_scope :
    let d := ({} : Directory).stepV4 noTopic (.watchUri shortKey)
    let a := d.stepV4 dflt (.join 1 {})
    let b := a.stepV4 secondTopic (.join 2 {})
    let c := b.stepV4 noTopic (.unwatchUri localKey)
    let e := c.stepV4 secondTopic (.reply 0 (Reply.ok secondTopic .active))
    let noticesFor := fun (x : Directory) u =>
      ((x.project u).log.filterMap Output.sink?).count localKey
    let cleared := b.stepV4 noTopic (.reset 0)
    let legacy := { noTopic with version := .v3 }
    d.observers = [localKey] ∧ noticesFor b dflt.topic = 1 ∧ noticesFor b secondTopic.topic = 1 ∧
    c.observers = [] ∧ noticesFor e secondTopic.topic = 1 ∧
    cleared.observers = [] ∧ noticesFor cleared dflt.topic = 2 ∧
    noticesFor cleared secondTopic.topic = 2 ∧
    (runChecked noTopic [.watchUri shortKey]).toOption.map State.observerUris = some [localKey] ∧
    (run noTopic [.watch 1, .unwatch 1]).log = [] ∧
    (run legacy [.watch 1, .unwatch 1, .watchUri localKey, .unwatchUri localKey]).log =
      List.replicate 4 (.error .invalidArgument) := by decide

#guard (run noTopic [.watchUri shortKey]).observerUris = [localKey]
#guard (run noTopic [.watch 1, .unwatchUri ⟨"a", 1, 1, 1, 0⟩]).observerUris = []

private def peerKey : Uri := ⟨"other", 0, 1, 4, 0⟩
private def mixed : List Event :=
  [.join 1 { period := some 100 }, .joinUri 2 peerKey { period := some 100 },
    .joinUri 3 otherKey {}]

/-- A terminal peer has no onward RPC (dsn~usubscription-v4-state-subscribe-terminal-peer~1).
The same publisher can sample a local client every time and pace an incoming peer. Omitted
periods retain the publisher rate (req~usubscription-v4-sample-period-omitted-default~1). -/
theorem terminal_sampling :
    let samples := [Event.sample, .tick 1, .sample]
    let localRun := run terminal (mixed ++ samples)
    let relayRun := run dflt (mixed ++ [.reply 1 (Reply.ok dflt .active)] ++ samples)
    let bridged := { terminal with sameImplementation := false, peerInstance := 2 }
    let across := run bridged (mixed ++ [.reply 1 (Reply.ok bridged .active)] ++ samples)
    localRun.next = 0 ∧ localRun.read 2 = .active ∧ localRun.log.count (.sampled 1) = 2 ∧
    localRun.log.count (.sampled 2) = 1 ∧ localRun.log.count (.sampled 3) = 2 ∧
    relayRun.next = 2 ∧ relayRun.log.count (.sampled 1) = 1 ∧
    relayRun.log.count (.sampled 2) = 1 ∧ relayRun.log.count (.sampled 3) = 2 ∧
    across.next = 2 ∧ across.log.count (.sampled 1) = 1 ∧ across.log.count (.sampled 2) = 1 := by
  decide

#guard (run terminal (mixed ++ [.sample, .tick 1, .sample])).log.count (.sampled 2) = 1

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

#guard (oldEpisode v3).calls.map Call.id = [2]
#guard (oldEpisode v3).supersededStarts.map Call.id = [0]
#guard (step dflt (oldEpisode dflt) (.reply 0 (Reply.ok dflt .active))).read 2 = .pending
#guard (issue { peerInstance := 0 } {} .start {}).log = [.error .invalidArgument]
#guard (run v3 [.query (.v3 (.subscriberUri localKey))]).log = [.fetched []]

/-! ## Reordering across replacement, service queries and mixed demand -/

private def finitePeer : Policy := { unordered with indefinite := false }
private def longer : Options := { expiry := some 100, period := some 100 }
private def faster : Options := { expiry := some 5, period := some 10 }
private def eased : Options := { expiry := some 5, period := some 100 }
private def reordered (p : Policy) (r : Reply) :=
  run p [.join 1 longer, .join 1 faster, .join 1 eased, .peer 1,
    .reply 1 (Reply.ok p .active), .peer 0, .reply 0 r]

/-- A late matching answer cannot establish the long lease for reuse. It can still
leave actual interest after the shorter grant ends, requiring exactly one withdrawal. -/
theorem unordered_last_expiry :
    let s := reordered finitePeer (Reply.ok finitePeer .active)
    let t := step finitePeer s (.tick 6)
    let u := step finitePeer (step finitePeer t (.tick 7)) (.peer 2)
    s.read 1 = .active ∧ s.holders.map Holder.options = [eased] ∧
    s.established = some faster ∧ s.peer = some longer ∧ s.residual.contains longer ∧
    s.answeredSuperseded.contains 0 ∧ s.calls = [] ∧
    t.holders = [] ∧ t.peer = some longer ∧ t.established = none ∧
    t.pendingStops = [0] ∧ t.calls.map Call.kind = [.stop] ∧
    sends t = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    wireSends u = [0, 1, 2] ∧ u.peer = none := by decide

/-- No start repair follows malformed traffic. Withdrawal at last expiry depends on
possible exposure and also works if the older request has not yet reached the peer. -/
theorem unordered_malformed_expiry :
    let s := reordered finitePeer .malformed
    let t := step finitePeer s (.tick 6)
    let queued := run finitePeer [.join 1 longer, .join 1 faster, .join 1 eased, .peer 1,
      .reply 1 (Reply.ok finitePeer .active), .tick 6]
    s.read 1 = .active ∧ s.established = some faster ∧ s.next = 2 ∧ s.calls = [] ∧
    t.holders = [] ∧ t.peer = some longer ∧ t.residual = [longer] ∧
    sends t = [(.start, 0), (.start, 1), (.stop, 2)] ∧
    queued.peer = none ∧ sends queued = sends t ∧
    (step finitePeer (step finitePeer t (.peer 2)) (.reply 2 .confirmed)).residual = [] := by
  decide

/-- Ordered replacement, the end of all finite coverage and a sole refusal need no stop. -/
theorem no_residual_controls :
    let ordered := step bounded4 (reordered bounded4 (Reply.ok bounded4 .active)) (.tick 6)
    let ended := step finitePeer (reordered finitePeer .malformed) (.tick 101)
    let refused := run unordered [.join 1 shortLease, .reply 0 (Reply.ok unordered .off), .tick 6]
    ordered.peer = none ∧ ordered.next = 2 ∧ ended.peer = none ∧ ended.next = 2 ∧
    refused.residual = [] ∧ refused.next = 1 := by decide

#guard (step finitePeer (reordered finitePeer .malformed) (.tick 6)).pendingStops == [0]

/-- An unordered command cannot retire a live possible lease if its reply was not
observed before that command was sent. This holds even for identical options. -/
theorem outstanding_lease (s : State) (p : Policy) (v : p.version = .v4)
    (unorderedPeer : p.orderedPeer = false) (id : Nat) (l : Lease) (mem : l ∈ s.leases)
    (openAtSend : l.before.any (· ≤ id) = false) :
    l ∈ s.afterCommand p id := by
  simp [State.afterCommand, mem, openAtSend, v, unorderedPeer]

/-- A confirmed stop cannot cover an older request which executes after it. A later
grant does cover a response known to precede its send. A stale refusal is per attempt. -/
theorem lease_order_evidence :
    let p := finitePeer
    let a := run p [.join 1 longer, .leave 1, .peer 1, .reply 1 .confirmed,
      .join 1 faster, .peer 2, .reply 2 (Reply.ok p .active), .peer 0, .reply 0 .malformed,
      .tick 6]
    let b := run p [.join 1 longer, .peer 0, .reply 0 (Reply.ok p .active), .join 1 faster,
      .peer 1, .reply 1 (Reply.ok p .active), .tick 6]
    let c := run p [.join 1 longer, .join 1 faster, .reply 1 (Reply.ok p .active),
      .reply 0 (Reply.ok p .off), .tick 6]
    a.peer = some longer ∧ a.pendingStops = [1] ∧ a.settledStops = [0] ∧
    sends a = [(.start, 0), (.stop, 1), (.start, 2), (.stop, 3)] ∧
    b.next = 2 ∧ b.peer = none ∧ b.residual = [] ∧ c.next = 2 ∧ c.residual = [] := by
  decide

private def secondLocal : Policy := { terminal with topic := secondTopic.topic }
private def bothTopics := (({} : Directory).stepV4 terminal (.join 1 {})).stepV4 secondLocal
  (.join 2 {})
private def firstEntry : Change := ⟨terminal.topic, ⟨1, ⟨"b", 1, 1, 1, 0⟩, {}⟩, .active⟩
private def secondEntry : Change := ⟨secondLocal.topic, ⟨2, ⟨"b", 2, 1, 1, 0⟩, {}⟩, .active⟩
private def fetchedAt (d : Directory) (p : Policy) (f : V4Filter) :=
  ((d.stepV4 p (.query (.v4 f))).project p.topic).log.getLast?

/-- Neither the projection nor the order of admission can suppress a service result. -/
theorem directory_both_topics :
    let d := bothTopics
    let rev := (({} : Directory).stepV4 secondLocal (.join 2 {})).stepV4 terminal (.join 1 {})
    let e := d.stepV4 terminal .fetch
    let f := d.stepV4 terminal (.query (.v4 {}))
    fetchedAt d terminal {} = some (.fetched [secondEntry, firstEntry]) ∧
    fetchedAt d terminal { topic := some secondLocal.topic } = some (.fetched [secondEntry]) ∧
    fetchedAt rev secondLocal {} = some (.fetched [firstEntry, secondEntry]) ∧
    fetchedAt rev secondLocal { topic := some terminal.topic } = some (.fetched [firstEntry]) ∧
    (e.project terminal.topic).log = (d.project terminal.topic).log ++
      [.fetched [secondEntry, firstEntry]] ∧
    (f.project terminal.topic).log = (e.project terminal.topic).log ∧
    (f.project secondLocal.topic).log = (d.project secondLocal.topic).log ∧
    (f.project terminal.topic).read 1 = .active ∧ (f.project secondLocal.topic).read 2 = .active ∧
    fetchedAt {} terminal {} = some (.fetched []) := by decide

/-- The two URI patterns match in conjunction, once per canonical row. Alias lookup
uses the shared service bindings. Bad filters fail even with no stored topics. -/
theorem directory_patterns :
    let wildcard := { terminal.topic with host := "*", resource := 65535 }
    let caller := { secondEntry.holder.uri with host := "" }
    let anyCaller := { caller with host := "*", service := 65535 }
    let bad := { caller with instanceId := 0 }
    let d := bothTopics
    let aliases := d.stepV4 secondLocal (.joinUri 9 caller {})
    fetchedAt d terminal { topic := some wildcard, subscriberUri := some anyCaller } =
      some (.fetched [secondEntry, firstEntry]) ∧
    fetchedAt d terminal { topic := some wildcard, subscriberUri := some caller } =
      some (.fetched [secondEntry]) ∧
    fetchedAt d terminal { topic := some terminal.topic, subscriberUri := some caller } =
      some (.fetched []) ∧
    fetchedAt aliases terminal { subscriber := some 9 } = some (.fetched [secondEntry]) ∧
    fetchedAt d terminal { subscriber := some 65535 } = some (.error .invalidArgument) ∧
    fetchedAt {} terminal { topic := some bad } = some (.error .invalidArgument) ∧
    fetchedAt {} terminal { subscriberUri := some bad } = some (.error .invalidArgument) := by
  decide

#guard fetchedAt bothTopics terminal { subscriber := some 2 } == some (.fetched [secondEntry])

private def publisherKey : Uri := ⟨"b", 80, 1, 2, 0⟩

/-- Even a receiver elsewhere must serve a caller on the publisher's system and
transport directly. Crossing the transport domain still changes the classification. -/
theorem local_no_peer :
    let s := run dflt [.joinUri 7 publisherKey {}]
    let t := step dflt s (.leaveUri publisherKey)
    let p := { dflt with sameNetwork := false }
    dflt.remote ∧ dflt.host = "a" ∧ dflt.topic.host = publisherKey.host ∧
    dflt.canonicalCallerUri publisherKey = some publisherKey ∧ !dflt.remoteForwarding publisherKey ∧
    s.readUri dflt publisherKey = .active ∧ s.demand dflt = [] ∧ !needsStart dflt s ∧
    s.log.getLast? = some (.subscribed dflt.topic .active) ∧
    t.holders = [] ∧ sends t = [] ∧ wireSends t = [] ∧ t.transit = [] ∧
    (run p [.joinUri 7 publisherKey {}]).read 7 = .pending := by decide

/-- A local holder neither widens the relay options nor joins a pending attempt.
Peer replies, failures, optional recovery and last remote removal leave it active. While it
stays tracked that removal sends no stop
(`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`). Its own later removal uses no
peer and sends none either. -/
theorem mixed_peer_rows :
    let a := run bounded4 [.joinUri 7 publisherKey {}, .join 1 faster]
    let b := run bounded4 [.join 1 faster, .joinUri 7 publisherKey {}]
    let c := step bounded4 b (.reply 0 (Reply.ok bounded4 .off))
    let d := step bounded4 a (.leave 1)
    let e := step bounded4 (step bounded4 a (.reply 0 .failure)) (.leave 1)
    let f := step bounded4 b (.leaveUri publisherKey)
    a.read 7 = .active ∧ b.read 7 = .active ∧ a.read 1 = .pending ∧ b.read 1 = .pending ∧
    a.calls.map Call.options = [faster] ∧ b.calls.map Call.options = [faster] ∧
    c.read 7 = .active ∧ c.read 1 = .off ∧ d.read 7 = .active ∧
    sends d = [(.start, 0)] ∧ (step bounded4 d (.leave 7)).next = 1 ∧
    (step bounded4 e .recover).next = 1 ∧ f.read 1 = .pending ∧ f.next = 1 := by decide

/-- A tracked direct client blocks the call-caused v4 stop of a pending and of a confirmed
peer client, as a peer survivor does. The same departures leaving nobody behind still send
one stop. A nonmember sends none and v3 keeps its pending stop with a survivor
(`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`,
`req~usubscription-v4-unsubscribe-subscribe-pending~2`,
`req~usubscription-v4-unsubscribe-last-remote~2`,
`req~usubscription-v3-pending-cancel-stop-required-with-survivor~1`). -/
theorem direct_survivor_blocks_stop :
    let direct := Event.joinUri 7 publisherKey {}
    let grant := [Event.peer 0, .reply 0 (Reply.ok bounded4 .active)]
    let pendingMixed := run bounded4 [direct, .join 1 faster]
    let activeMixed := run bounded4 ([direct, .join 1 faster] ++ grant)
    let activeAlone := run bounded4 (.join 1 faster :: grant)
    let left := step bounded4 pendingMixed (.leave 1)
    pendingMixed.read 1 = .pending ∧ pendingMixed.read 7 = .active ∧
    !bounded4.usesPeer publisherKey ∧ pendingMixed.demand bounded4 ≠ [] ∧
    sends left = [(.start, 0)] ∧ left.next = 1 ∧ left.transit.map Call.kind = [.start] ∧
    left.read 1 = .off ∧ left.read 7 = .active ∧ left.demand bounded4 = [] ∧
    sends (run bounded4 [.join 1 faster, .leave 1]) = [(.start, 0), (.stop, 1)] ∧
    activeMixed.read 1 = .active ∧ activeAlone.read 1 = .active ∧
    sends (step bounded4 activeMixed (.leave 1)) = [(.start, 0)] ∧
    sends (step bounded4 activeAlone (.leave 1)) = [(.start, 0), (.stop, 1)] ∧
    sends (run bounded4 [.join 1 faster, .join 2 faster, .leave 1]) = [(.start, 0)] ∧
    sends (step bounded4 pendingMixed (.leave 9)) = [(.start, 0)] ∧
    sends (run bounded3 [.join 2 faster, .join 1 faster, .leave 1]) =
      [(.start, 0), (.stop, 1)] := by decide

-- An empty remainder owes the stop. A remainder of one direct client does not.
#guard sends (run bounded4 [.join 1 faster, .leave 1]) == [(.start, 0), (.stop, 1)] &&
  sends (run bounded4 [.joinUri 7 publisherKey {}, .join 1 faster, .leave 1]) == [(.start, 0)]

/-- Only the last tracked client's expiry releases remote demand: a peer client's expiry while
a direct client is still tracked sends nothing (RTFIX-A `CL-3B`,
`req~usubscription-v4-unsubscribe-no-remote-while-tracked~1`). Once both have expired the one
stop is owed, local renewal cannot supersede it or trigger a stale stop repair, and local expiry
alone cannot release remote demand. -/
theorem mixed_peer_expiry :
    let m := run unordered [.joinUri 7 publisherKey {}, .join 1 shortLease, .tick 6]
    let a := run unordered [.joinUri 7 publisherKey shortLease, .join 1 shortLease, .tick 6]
    let b := step unordered a (.joinUri 7 publisherKey {})
    let c := step unordered b (.reply 1 .confirmed)
    let d := run unordered [.join 1 {}, .joinUri 7 publisherKey shortLease, .tick 6]
    let e := run unordered [.joinUri 7 publisherKey {}, .join 1 {}, .tick 300000,
      .timer 0, .queue 0, .retry 0]
    m.read 7 = .active ∧ m.read 1 = .off ∧ m.demand unordered = [] ∧
    sends m = [(.start, 0)] ∧
    a.read 7 = .off ∧ a.read 1 = .off ∧ a.holders = [] ∧
    sends a = [(.start, 0), (.stop, 1)] ∧ b.calls.map Call.kind = [.stop] ∧
    c.next = 2 ∧ c.lastStopConfirmed ∧ c.read 7 = .active ∧
    d.next = 1 ∧ d.read 1 = .pending ∧ d.read 7 = .off ∧
    e.next = 2 ∧ e.read 7 = .active ∧ e.read 1 = .pending := by decide

/-- RTFIX-A `CL-3B`: whichever kind of client expires last releases the residual peer
interest exactly once, and never while another client survives
(`req~usubscription-v4-remote-last-expiry-release~1`). The direct client outliving the peer
client sends the stop at its own expiry, so the upstream lease is not orphaned. -/
theorem mixed_peer_expiry_last_releases :
    let m := run unordered [.joinUri 7 publisherKey { expiry := some 9 }, .join 1 shortLease,
      .tick 6]
    let n := step unordered m (.tick 10)
    m.holders.map Holder.uri = [publisherKey] ∧ sends m = [(.start, 0)] ∧
    n.holders = [] ∧ sends n = [(.start, 0), (.stop, 1)] ∧
    sends (step unordered n (.tick 11)) = [(.start, 0), (.stop, 1)] := by decide

#guard (run dflt [.joinUri 7 publisherKey {}, .leave 7]).next == 0

/-! ### RTFIX-A `CL-3B`: the v4 expiry stop waits for the last tracked client -/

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

/-- Remote v4 topic on `"b"` seen from host `"a"` (red-team `CL-3B` policy). -/
private def rtMixed : Policy :=
  { version := .v4, host := "a", topic := ⟨"b", 1, 1, 1, 32768⟩,
    sameNetwork := true, sameImplementation := true }

/-- Active peer client (expires at 10) and direct client (expires at 100) sharing one lease. -/
private def rtMixedState : State :=
  { holders :=
      [⟨10, ⟨"a", 10, 1, 1, 0⟩, .active, { expiry := some 10 }, none⟩,
       ⟨20, ⟨"b", 20, 1, 1, 0⟩, .active, { expiry := some 100 }, none⟩]
    leases := [⟨1, {}, none⟩]
    established := some {}
    remoteStatus := .active }

/-- RTFIX-A `CL-3B` flipped on the red-team state: the peer client's expiry at 11 leaves the
direct client tracked and sends no stop; the direct client's expiry at 101 sends exactly one. -/
theorem cl3b_mixed_expiry_regression :
    let s1 := advance rtMixed rtMixedState 11
    let s2 := advance rtMixed s1 101
    rtMixed.usesPeer ⟨"a", 10, 1, 1, 0⟩ = true ∧ rtMixed.usesPeer ⟨"b", 20, 1, 1, 0⟩ = false ∧
    s1.holders.map Holder.uri = [⟨"b", 20, 1, 1, 0⟩] ∧
    s1.calls.any (fun c => c.kind == .stop) = false ∧
    s2.holders = [] ∧ (s2.calls.filter (fun c => c.kind == .stop)).length = 1 := by
  decide

/-! ### `supersede` (v0.9.0, HOLD-058) -/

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
