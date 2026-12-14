import UPProtocol.Spec.Execution.Subscription

/-!
# Remote fanout, cancellation, expiry, supersession and unordered-peer repairs

## Main theorems
`run_executes` checks ordered traces. `retry_simulates` checks an independent retry rule.
Explicit regression theorems defeat all counterexample witnesses.

## up-spec References
* up-l3/usubscription/v3/README.adoc:187-205,275-321,543,681-704
* req~usubscription-v3-subscribe-remote-response~1
* up-l3/usubscription/v4/overview-and-subscriber.adoc:88-124,271-525,670-712
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:35-112,152-236,312-361,423-429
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

/-- Relay success depends only on the endpoints, never on kind-specific options. -/
theorem relay_options (v : Version) (h : String) (a b : UInt16) (u : Uri) (k : Kind)
    (o : Options) : (relay v h a b u k o).isSome = (relay v h a b u k {}).isSome := by
  simp only [relay, apply_ite Option.isSome, Option.isSome_some, Option.isSome_none]

/-- With endpoints validated at activation, every logical attempt is encodable. -/
theorem encode_total (p : Policy) (ok : p.endpointsValid) (c : Call) :
    (encodeCall p c).isSome := by
  simp only [Policy.endpointsValid, Bool.and_eq_true] at ok
  unfold encodeCall
  rw [relay_options]
  cases hk : c.kind
  · exact ok.1
  · exact ok.2

/-- A nonmember NEVER triggers a stop in either v3 or v4. -/
theorem member_guard (p : Policy) (r : Relation) (last : Bool) :
    stopDue p r false last = false := by cases r <;> simp [stopDue]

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

/-- A holder covered by positively confirmed coverage gets active without a new request. -/
theorem covered_join (p : Policy) (s : State) (id : Nat) (o : Options)
    (valid : validTopic p.version p.topic = true) (live : alive s.now o = true)
    (established : s.status = .active) (confirmed : s.remoteStatus = .active)
    (rows : s.holders.isEmpty = false) (clear : s.debt = false) (enough : covers s.promised o) :
    (join p s id o).read id = .active ∧ (join p s id o).next = s.next := by
  simp [join, needsStart, valid, live, established, confirmed, rows, clear, enough, State.read,
    persist]

/-- No timeout at equality. The first strictly late sample marks a live attempt. -/
theorem timeout_boundary (c : Call) (live : c.phase = .live) :
    timeout c.due c.id c = c ∧ (timeout (c.due + 1) c.id c).phase = .timedOut := by
  simp [timeout, live]

/-- The independent retry obligation counts new transmissions, ignoring journal layout. -/
def retryDue (s : State) (id : Nat) : Prop :=
  ∃ c, s.calls.find? (·.id == id) = some c ∧ c.phase = .queued ∧
    ((c.kind = .start ∧ c.episode = s.episode ∧ s.holders ≠ []) ∨
     (c.kind = .stop ∧ s.holders = []))

/-- Simulation of the retry decision in both directions for a queued command under valid
activated endpoints. -/
theorem retry_simulates (p : Policy) (ok : p.endpointsValid) (s : State) (id : Nat) :
    (step p s (.retry id)).next = s.next + 1 ↔ retryDue s id := by
  simp only [step, retry, retryDue]
  cases h : s.calls.find? (·.id == id) with
  | none => simp
  | some c =>
    cases k : c.kind <;> cases ph : c.phase <;> simp [required, k, ph]
    · by_cases hcond : c.episode = s.episode ∧ s.holders ≠ []
      · rcases hcond with ⟨hep, hne⟩
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
          (encode_total p ok ⟨s.next, s.episode, .start, s.now + p.timeout,
            aggregate p s.holders, .live, s.seq⟩)
        simp [hep, hne, issue, hr]
      · simp only [hcond, iff_false]
        cases hh : s.holders with
        | nil => simp
        | cons _ _ =>
          have : c.episode ≠ s.episode := fun heq => hcond ⟨heq, by simp [hh]⟩
          simp_all
    · by_cases hne : s.holders = []
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
          (encode_total p ok ⟨s.next, s.episode, .stop, s.now + p.timeout, c.options,
            .live, s.seq⟩)
        simp [hne, issue, hr]
      · simp [hne]

/-- Finite traces satisfying the retry rule, with explicit witnesses for each prefix. -/
inductive Executes (p : Policy) : State → List Event → State → Prop where
  /-- Empty suffix. -/
  | done (s : State) : Executes p s [] s
  /-- A transition with a separately checked action obligation. -/
  | more {s t u : State} {e : Event} {es : List Event}
      (transition : step p s e = t)
      (law : ∀ id, e = .retry id → (t.next = s.next + 1 ↔ retryDue s id))
      (tail : Executes p t es u) : Executes p s (e :: es) u

/-- Every input list on activated endpoints has an execution satisfying the retry obligation. -/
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
theorem observer_survives (p : Policy) (s : State) (c : Change) (id : Nat)
    (v : p.version = .v4) (registered : id ∈ s.observers) :
    .observe id c ∈ notices p s c true false ∧ .notify c ∉ notices p s c true false := by
  simp [notices, v, registered]

/-- A rejected v4 renewal consumes its packet without touching prior coverage. -/
theorem past_renewal (p : Policy) (s : State) (id : Nat) (c : Call)
    (found : s.transit.find? (·.id == id) = some c) (v : p.version = .v4)
    (start : c.kind = .start) (due : s.now ≤ c.due) (past : alive s.now c.options = false)
    (newer : p.orderedPeer = false ∨ s.peerSeq.any (c.seq ≤ ·) = false) :
    (applyPeer p s id).peer = s.peer ∧ id ∈ (applyPeer p s id).rejected ∧
    (applyPeer p s id).transit = s.transit.filter (·.id != id) := by
  rcases newer with h | h <;>
    simp [applyPeer, found, v, start, Nat.not_lt.mpr due, past, h]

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
    (same : needsStart p s = false) (confirmed : s.remoteStatus = .active)
    (enough : covers s.promised o) :
    (join p s id o).holders.head? =
      some ⟨id, o, (s.holders.find? (·.client == id)).bind Holder.last⟩ := by
  simp [join, valid, live, same, confirmed, enough, persist]

/-- A cursor change alone cannot affect the subscription carried by a notice. -/
theorem cursor_hidden (h : Holder) (t : Option Nat) :
    ({ h with last := t } : Holder).visible = h.visible := rfl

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
    let c : Change := ⟨({} : Policy).topic, { client := 1 }, .off⟩
    ((logical s).reverse.take 4).reverse =
      [.publish c, .observe 1 c, .sent ⟨1, 1, .stop, 300000, {}, .live, 1⟩,
      .ok] ∧ wireSends s = [0, 1] := by decide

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
    let s := run {} [.join 1 {}, .reply 0 (Reply.ok dflt .active)]
    s.read 2 = .off ∧ (join {} s 2 {}).read 2 = .active ∧ (join {} s 2 {}).next = 1 := by
  decide

/-- Every valid echoed reply to a live current Subscribe updates the entire remaining set. -/
theorem applicable_success (p : Policy) (s : State) (c : Call) (id : Nat)
    (field : Option Nat) (r : Relation) (found : s.calls.find? (·.id == id) = some c)
    (live : c.phase = .live) (sent : c.kind = .start) (time : s.now ≤ c.due)
    (same : c.episode = s.episode) (rows : s.holders ≠ [])
    (accepted : id ∉ s.rejected) (valid : decode p.version field = some r) :
    (reply p s id (.success field (some p.topic))).status = r := by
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
theorem recovery_simulates (p : Policy) (ok : p.endpointsValid) (s : State) (recover : Bool) :
    permittedRecovery p s (if recover then (step p s .recover).next - s.next else 0) := by
  unfold permittedRecovery
  cases recover
  · exact Or.inl rfl
  · simp only [step, ite_true]
    split
    · rename_i h
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
        (encode_total p ok ⟨s.next, s.episode, .start, s.now + p.timeout,
          aggregate p s.holders, .live, s.seq⟩)
      right
      simp [issue, hr]
      simp_all
    · left; omega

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
    · split
      · unfold issue
        dsimp only
        split <;> simp [persist, rows]
      · simp [persist, rows]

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
    (echoed : Option Uri) (found : s.calls.find? (·.id == id) = some c)
    (old : c.episode ≠ s.episode) :
    (reply p s id (.success field echoed)).status = s.status := by
  simp [reply, found, old]
  repeat' first | rfl | split

/-- Even an incoming success cannot turn a rejected start into new coverage. -/
theorem rejected_reply (p : Policy) (s : State) (id : Nat) (field : Option Nat)
    (echoed : Option Uri) (bad : id ∈ s.rejected) :
    (reply p s id (.success field echoed)).status = s.status := by
  unfold reply
  split
  · simp [bad]
    repeat' first | rfl | split
  · split
    · rfl
    · simp [bad]
      repeat' first | rfl | split

/-- Each issued attempt with valid endpoints is logged as one logical `sent`
and one wire `transmitted` record for the same attempt number; invalid endpoints emit neither. -/
theorem issue_transmits (p : Policy) (s : State) (k : Kind) (o : Options)
    (ok : p.endpointsValid) :
    ∃ c r, (issue p s k o).log.drop ((issue p s k o).log.length - 2) =
      [.sent c, .transmitted s.next r] ∧ c.id = s.next := by
  have total := encode_total p ok ⟨s.next, s.episode, k, s.now + p.timeout, o, .live, s.seq⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp total
  refine ⟨⟨s.next, s.episode, k, s.now + p.timeout, o, .live, s.seq⟩, r, ?_, rfl⟩
  simp [issue, hr]

/-- An invalid remote endpoint policy is refused at activation. -/
theorem activate_refuses (p : Policy) (remote : p.remote) (bad : p.endpointsValid = false) :
    p.activate = .error .invalidArgument := by
  simp [Policy.activate, remote, bad]

/-- Every v3 query with a non-topic selector (for example a wildcard major) is
refused with InvalidArgument and tracks no record. -/
theorem v3_selector_checked (p : Policy) (u : Uri) (h : Holder) (v3 : p.version = .v3)
    (bad : validTopic .v3 u = false) : (Query.v3 (.topic u)).select p h = none := by
  simp [Query.select, v3, bad]

/-- A query shaped for one version is refused by the other. -/
theorem query_version_checked (p : Policy) (f : V4Filter) (sel : V3Selector) (h : Holder) :
    (p.version = .v3 → (Query.v4 f).select p h = none) ∧
      (p.version = .v4 → (Query.v3 sel).select p h = none) := by
  constructor <;> intro hv <;> cases sel <;> simp [Query.select, hv]

/-- Observer registration validates the topic like every other applicable call. -/
theorem watch_checked (p : Policy) (s : State) (id : Nat)
    (bad : validTopic p.version p.topic = false) :
    step p s (.watch id) = { s with log := s.log ++ [.error .invalidArgument] } ∧
      step p s (.unwatch id) = { s with log := s.log ++ [.error .invalidArgument] } := by
  simp [step, bad]

private theorem umin (a b : UInt32) : min a b ≤ a ∧ min a b ≤ b := by
  constructor <;> simp only [min] <;> split <;> grind

private theorem covers_refl (x : Options) : covers x x := by
  rcases x with ⟨e, q⟩
  cases e <;> cases q <;> simp [covers] <;> grind

private theorem covers_merge_keep (o : Options) (h : Holder) (x : Options) (c : covers o x) :
    covers (mergeOptions o h) x := by
  rcases o with ⟨oe, op⟩
  rcases h with ⟨_, ⟨he, hp⟩, _⟩
  rcases x with ⟨xe, xp⟩
  cases oe <;> cases he <;> cases op <;> cases hp <;> cases xe <;> cases xp <;>
    simp_all [covers, mergeOptions] <;> first | omega | grind [umin]

private theorem covers_merge_new (o : Options) (h : Holder) :
    covers (mergeOptions o h) h.options := by
  rcases o with ⟨oe, op⟩
  rcases h with ⟨_, ⟨he, hp⟩, _⟩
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

/-- A retry of a start never reissues stale options: it requests the aggregate of the
holders surviving at the retry point. -/
theorem retry_recomputes (p : Policy) (ok : p.endpointsValid) (s : State) (id : Nat) (c : Call)
    (found : s.calls.find? (·.id == id) = some c) (queued : c.phase = .queued)
    (need : required s c = true) (start : c.kind = .start) :
    (retry p s id).promised = aggregate p s.holders := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (encode_total p ok ⟨s.next, s.episode, .start, s.now + p.timeout,
      aggregate p s.holders, .live, s.seq⟩)
  simp [retry, found, queued, need, start, issue, hr]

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
    p.remote = false ∧ p.remoteForwarding = true ∧
    s.next = 0 ∧ s.log.count (.sampled 1) = 1 := by decide

end UPProtocol.Execution.Subscription
