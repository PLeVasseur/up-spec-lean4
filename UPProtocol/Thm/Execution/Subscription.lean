import UPProtocol.Spec.Execution.Subscription

/-!
# Remote fanout, cancellation and expiry

## Main theorems
`run_executes` checks ordered traces. `retry_simulates` checks an independent retry rule.
The witnesses use wire ids 2 and 3 for simultaneous renewals.

## up-spec References
* up-l3/usubscription/v3/README.adoc:189-204,281-291,687-710
* req~usubscription-v3-subscribe-remote-response~1
* up-l3/usubscription/v4/overview-and-subscriber.adoc:99-112,271-405,495-619
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:35-112,152-214,307-356
* up-l3/usubscription/v4/topics-states-and-notifications.adoc:166-258,274-315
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
    (fields .v3 u k o).map Prod.fst =
      if k == .start && (o.expiry.isSome || o.period.isSome) then [1, 3] else [1] := by
  cases k <;> cases o with
  | mk expiry period => cases expiry <;> cases period <;> rfl

/-- Successful relays select both exact endpoints, method and complete payload. -/
theorem relay_exact (v : Version) (h : String) (a b : UInt16) (u : Uri) (k : Kind)
    (o : Options) (r : Relay) (ok : relay v h a b u k o = some r) :
    let m : UInt8 := if v == .v3 then 3 else 4
    r.source = ⟨h, 0, a, m, 0⟩ ∧ r.sink = ⟨u.host, 0, b, m, if k == .start then 1 else 2⟩ ∧
    r.body = fields v u k o := by
  cases v <;> cases k <;> simp [relay] at ok <;> obtain ⟨_, rfl⟩ := ok <;>
    exact ⟨rfl, rfl, rfl⟩

/-- Under v4 a remaining holder excludes every early stop. -/
theorem remaining_prevents_stop (p : Policy) (r : Relation) (member : Bool)
    (guarded : p.version = .v4) :
    stopDue p r member false = false := by
  cases r <;> simp [stopDue, guarded]

/-- A refused relationship does not require a stop in the established-only reading. -/
theorem refusal_no_stop (p : Policy) (m last : Bool) : stopDue p .off m last = false := by
  simp [stopDue]

/-- Nonempty episodes propagate any applicable status to each remaining row. -/
theorem fanout_all (p : Policy) (s : State) (r : Relation) (id : Nat)
    (member : s.holders.any (·.client == id) = true) : (fanout p s r).read id = r := by
  cases h : s.holders with
  | nil => simp [h] at member
  | cons a rest =>
    simp only [State.read, fanout, persist, member, ite_true]
    simp [h]

/-- On remote topics unconfirmed stop evidence always forces another send. -/
theorem renewal_exception (p : Policy) (s : State) (remote : p.remote = true)
    (debt : s.debt = true) : needsStart p s = true := by
  simp [needsStart, remote, debt]

/-- A fresh demand restarts stranded pending work in the absence of confirmation. -/
theorem restart_idle (p : Policy) (s : State) (remote : p.remote = true)
    (pending : s.status = .pending) (idle : s.calls = []) :
    needsStart p s = true := by
  simp [needsStart, remote, pending, idle]

/-- A covered new holder gets the established status without a new request. -/
theorem covered_join (p : Policy) (s : State) (id : Nat) (o : Options)
    (valid : validTopic p.version p.topic = true) (live : alive s.now o = true)
    (established : s.status = .active) (rows : s.holders.isEmpty = false)
    (clear : s.debt = false) (enough : covers s.promised o) :
    (join p s id o).read id = .active ∧ (join p s id o).next = s.next := by
  simp [join, needsStart, valid, live, established, rows, clear, enough, State.read, persist]

/-- No timeout at equality. The first strictly late sample marks a live attempt. -/
theorem timeout_boundary (c : Call) (live : c.phase = .live) :
    timeout c.due c.id c = c ∧ (timeout (c.due + 1) c.id c).phase = .timedOut := by
  simp [timeout, live]

/-- The independent retry obligation counts new transmissions, ignoring journal layout. -/
def retryDue (s : State) (id : Nat) : Prop :=
  ∃ c, s.calls.find? (·.id == id) = some c ∧ c.phase = .queued ∧
    ((c.kind = .start ∧ c.episode = s.episode ∧ s.holders ≠ []) ∨
     (c.kind = .stop ∧ s.holders = []))

/-- Simulation of the retry decision in both directions for a queued command. -/
theorem retry_simulates (p : Policy) (s : State) (id : Nat) :
    (step p s (.retry id)).next = s.next + 1 ↔ retryDue s id := by
  simp only [step, retry, retryDue]
  cases h : s.calls.find? (·.id == id) with
  | none => simp
  | some c =>
    cases k : c.kind <;> cases ph : c.phase <;>
      simp [required, k, ph, issue] <;> split <;> simp_all

/-- Finite traces satisfying the retry rule, with explicit witnesses for each prefix. -/
inductive Executes (p : Policy) : State → List Event → State → Prop where
  /-- Empty suffix. -/
  | done (s : State) : Executes p s [] s
  /-- A transition with a separately checked action obligation. -/
  | more {s t u : State} {e : Event} {es : List Event}
      (transition : step p s e = t)
      (law : ∀ id, e = .retry id → (t.next = s.next + 1 ↔ retryDue s id))
      (tail : Executes p t es u) : Executes p s (e :: es) u

/-- Every input list has an execution satisfying the independent retry obligation. -/
theorem run_executes (p : Policy) (es : List Event) (s : State) :
    Executes p s es (es.foldl (step p) s) := by
  induction es generalizing s with
  | nil => exact .done s
  | cons e es ih =>
    apply Executes.more rfl _ (ih _)
    intro id he
    subst e
    exact retry_simulates p s id

/-- Indefinite lifetime and full rate cover every per-holder option. -/
theorem full_coverage (o : Options) : covers {} o = true := by
  simp [covers]

/-- A holder notification can cease while an observer notice for that client remains due. -/
theorem observer_survives (p : Policy) (s : State) (c : Change) (id : Nat)
    (v : p.version = .v4) (registered : id ∈ s.observers) :
    .observe id c ∈ notices p s c true false ∧ .notify c ∉ notices p s c true false := by
  simp [notices, v, registered]

/-- A rejected v4 renewal consumes its packet without touching prior coverage. -/
theorem past_renewal (p : Policy) (s : State) (id : Nat) (c : Call)
    (found : s.transit.find? (·.id == id) = some c) (v : p.version = .v4)
    (start : c.kind = .start) (due : s.now ≤ c.due) (past : alive s.now c.options = false) :
    (applyPeer p s id).peer = s.peer ∧ id ∈ (applyPeer p s id).rejected ∧
    (applyPeer p s id).transit = s.transit.filter (·.id != id) := by
  simp [applyPeer, found, v, start, Nat.not_lt.mpr due, past]

/-- A v3 join past its end neither issues a start nor leaves that client in storage. -/
theorem expired_v3 (p : Policy) (s : State) (id : Nat) (o : Options)
    (v : p.version = .v3) (topic : validTopic .v3 p.topic) (past : alive s.now o = false) :
    let t := join p s id o
    t.next = s.next ∧ ∀ h ∈ t.holders, h.client ≠ id := by
  simp [join, v, topic, past, retire, persist]
  split <;> simp

/-- A covered active rejoin carries the previous sampling time into the new row. -/
theorem rejoin_cursor (p : Policy) (s : State) (id : Nat) (o : Options)
    (valid : validTopic p.version p.topic) (live : alive s.now o)
    (same : needsStart p s = false) (enough : covers s.promised o) :
    (join p s id o).holders.head? =
      some ⟨id, o, (s.holders.find? (·.client == id)).bind Holder.last⟩ := by
  simp [join, valid, live, same, enough, persist]

/-- A cursor change alone cannot affect the subscription carried by a notice. -/
theorem cursor_hidden (h : Holder) (t : Option Nat) :
    ({ h with last := t } : Holder).visible = h.visible := rfl

private def v3 : Policy := { version := .v3 }
private def shared : List Event := [.join 1 {}, .peer 0, .join 2 {}]
private def cancel : List Event := shared ++ [.leave 1, .peer 1, .reply 0 (.success (some 2))]
private def overlap : List Event :=
  [.join 1 {}, .reply 0 (.success (some 3)), .leave 1, .join 2 {}, .join 3 {}]

/-- W637's two orderings both ignore the superseded reply. A repeat restores coverage. -/
theorem shared_teardown :
    let early := shared ++ [.leave 1, .reply 0 (.success (some 2)), .peer 1]
    let again := [Event.reply 1 .confirmed, .join 2 {}, .peer 2, .reply 2 (.success (some 2))]
    (run v3 cancel).read 2 = .pending ∧ (run v3 cancel).peer = none ∧
    (run v3 early).read 2 = .pending ∧ (run v3 (cancel ++ again)).read 2 = .active ∧
    (run v3 (early ++ again)).peer = some {} := by decide

/-- Topic-level v3 even permits a stranger to trigger that stop. -/
theorem nonmember_stop :
    (run v3 (shared ++ [.leave 9])).next = 2 ∧
    (run { v3 with memberOnly := true } (shared ++ [.leave 9])).next = 1 := by decide

/-- The v4 operational guard protects a second pending client despite the short table. -/
theorem shared_v4 :
    (run {} (shared ++ [.leave 1])).next = 1 ∧
    (run {} (shared ++ [.leave 1])).read 2 = .pending := by decide

/-- Both renewals are live. First success matters, even while the later one is waiting. -/
theorem earlier_success :
    (run {} overlap).calls.map Call.id = [3, 2, 1] ∧
    (run {} (overlap ++ [.reply 2 (.success (some 3))])).read 3 = .active ∧
    (run { newestOnly := true } (overlap ++ [.reply 2 (.success (some 3))])).read 3 =
      .pending := by decide

/-- Opposite live replies have opposite final outcomes when arrival order changes. -/
theorem renewal_order :
    let yes := Event.reply 2 (.success (some 3))
    let no := Event.reply 3 (.success (some 1))
    (run {} (overlap ++ [yes, no])).read 2 = .off ∧
    (run {} (overlap ++ [no, yes])).read 2 = .active := by decide

/-- The earlier timeout still requires a retry, and an ended attempt cannot win later. -/
theorem earlier_retry :
    let tail := [Event.tick 300001, .timer 2, .queue 2, .retry 2, .reply 2 (.success (some 3))]
    (run {} (overlap ++ tail)).calls.map Call.id = [4, 3] ∧
    (run {} (overlap ++ tail)).read 2 = .pending := by decide

/-- A new demand restarts an idle attempt after failure. Malformed success grants no resend. -/
theorem idle_pending :
    let s := run {} [.join 1 {}, .reply 0 .failure, .join 2 {}]
    s.status = .pending ∧ s.next = 2 ∧
      (run {} [.join 1 {}, .reply 0 (.success none), .recover]).next = 1 := by decide

/-- Refusal keeps a row but removing it under the established-only policy sends no stop. -/
theorem refused_last :
    let es := [Event.join 1 {}, .reply 0 (.success (some 1))]
    (run {} es).holders.length = 1 ∧ (run {} (es ++ [.leave 1])).next = 1 := by decide

/-- Two subscribers share the faster upstream rate beyond the first local expiry. -/
theorem mixed_expiry :
    let es := [Event.join 1 { expiry := some 4, period := some 20 }, .peer 0,
      .reply 0 (.success (some 3)), .join 2 { expiry := some 8, period := some 50 }, .tick 5]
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
    let c : Change := ⟨({} : Policy).topic, { client := 1 }, .off⟩
    (s.log.reverse.take 4).reverse =
      [.publish c, .observe 1 c, .sent ⟨1, 1, .stop, 300000, {}, .live⟩,
      .ok] := by decide

/-- A valid subscription cannot put subscriber identity in either v3 request payload. -/
theorem subscriber_comment_witness :
    let u := v3.topic
    (fields .v3 u .start {}).map Prod.fst = [1] ∧
    (fields .v3 u .stop {}).map Prod.fst = [1] ∧
    (relay .v3 "a" 1 2 u .start {}).map Relay.source = some ⟨"a", 0, 1, 3, 0⟩ := by
  decide

/-- Exact tags for every v4 method and combination of optional arguments. -/
theorem v4_fields (u : Uri) (k : Kind) (o : Options) :
    (fields .v4 u k o).map Prod.fst =
      if k == .stop then [1] else
        [1] ++ (if o.expiry.isSome then [2] else []) ++
          (if o.period.isSome then [3] else []) := by
  cases o with
  | mk e p => cases k <;> cases e <;> cases p <;> rfl

/-- An additional ordinary holder goes directly from absent to active, with no extra send. -/
theorem diagram_witness :
    let s := run {} [.join 1 {}, .reply 0 (.success (some 3))]
    s.read 2 = .off ∧ (join {} s 2 {}).read 2 = .active ∧ (join {} s 2 {}).next = 1 := by
  decide

/-- Every valid reply to a live Subscribe in this episode updates the entire remaining set. -/
theorem applicable_success (p : Policy) (s : State) (c : Call) (id : Nat)
    (field : Option Nat) (r : Relation) (found : s.calls.find? (·.id == id) = some c)
    (live : c.phase = .live) (sent : c.kind = .start) (time : s.now ≤ c.due)
    (same : c.episode = s.episode) (rows : s.holders ≠ [])
    (accepted : id ∉ s.rejected) (valid : decode p.version field = some r) :
    (reply p s id (.success field)).status = r := by
  simp [reply, found, live, sent, Nat.not_lt.mpr time, same, rows, accepted, valid, fanout, persist]

/-- A complete removal cancels every queued start of this episode, never resurrecting it. -/
theorem ended_episode (s : State) (empty : s.holders = []) (c : Call)
    (h : c ∈ (retire s).calls) : c.kind = .stop := by
  simp [retire, empty] at h
  exact h.2

/-- Normative action constraints allow silence or a single optional v4 failure resend. -/
def permittedRecovery (p : Policy) (s : State) (sent : Nat) : Prop :=
  sent = 0 ∨ (p.version = .v4 ∧ s.failed = true ∧ s.holders ≠ [] ∧ sent = 1)

/-- Both waiting and the modeled recovery action satisfy the independent MAY relation. -/
theorem recovery_simulates (p : Policy) (s : State) (recover : Bool) :
    permittedRecovery p s (if recover then (step p s .recover).next - s.next else 0) := by
  unfold permittedRecovery
  cases recover
  · exact Or.inl rfl
  · simp only [step, ite_true]
    split <;> simp_all [issue]

/-- Insert-or-update keeps each client identity unique, including repeated renewals. -/
theorem join_unique (p : Policy) (s : State) (id : Nat) (o : Options)
    (unique : (s.holders.map Holder.client).Nodup) :
    ((join p s id o).holders.map Holder.client).Nodup := by
  have keep := List.Pairwise.filter (fun n => n != id) unique
  rw [List.filter_map] at keep
  unfold join
  split
  · exact unique
  · have rows : ((s.holders.filter (·.client != id)).map Holder.client).Nodup := keep
    dsimp only
    split
    · unfold retire
      split <;> exact rows
    · split <;> simp [issue, persist, rows]

/-- The membership-qualified v3 interpretation never stops on a stranger's request. -/
theorem member_guard (p : Policy) (r : Relation) (last : Bool) (guarded : p.memberOnly) :
    stopDue p r false last = false := by cases r <;> simp [stopDue, guarded]

/-- Different subscriber identities change the source, never v3 payload field 2. -/
theorem identity_is_source (u : Uri) (k : Kind) (o : Options) (x y : Relay)
    (a b dst : UInt16) (distinct : a ≠ b)
    (first : relay .v3 "a" a dst u k o = some x)
    (second : relay .v3 "a" b dst u k o = some y) :
    x.source ≠ y.source ∧ x.bytes = y.bytes := by
  obtain ⟨hx, _, bx⟩ := relay_exact _ _ _ _ _ _ _ _ first
  obtain ⟨hy, _, by'⟩ := relay_exact _ _ _ _ _ _ _ _ second
  simp [hx, hy, distinct, Relay.bytes, bx, by']

/-- A stale success from another membership episode does not affect current holders. -/
theorem stale_episode (p : Policy) (s : State) (id : Nat) (c : Call) (field : Option Nat)
    (found : s.calls.find? (·.id == id) = some c) (old : c.episode ≠ s.episode) :
    (reply p s id (.success field)).status = s.status := by
  simp [reply, found, old]
  repeat' first | rfl | split

/-- Even an incoming success cannot turn a rejected start into new coverage. -/
theorem rejected_reply (p : Policy) (s : State) (id : Nat) (field : Option Nat)
    (bad : id ∈ s.rejected) :
    (reply p s id (.success field)).status = s.status := by
  unfold reply
  split
  · rfl
  · simp [bad]
    repeat' first | rfl | split

end UPProtocol.Execution.Subscription
