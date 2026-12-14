import UPProtocol.Spec.Execution.Subscription

/-!
# Remote fanout, cancellation, expiry, supersession and unordered-peer repairs

## Main theorems
`run_executes` checks ordered traces. `retry_simulates` checks an independent retry rule.
Explicit regression theorems defeat all counterexample witnesses.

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
  have hmem : ∃ h ∈ s.holders, h.client = id := by
    simpa [List.any_eq_true, beq_iff_eq] using member
  obtain ⟨h0, h0mem, h0id⟩ := hmem
  cases h : s.holders with
  | nil => simp [h] at h0mem
  | cons a rest =>
    have hany : (a :: rest).any (fun x => (x.client == id) ||
        match s.boundUri id, x.uri with
        | some k, some hu => k == hu
        | _, _ => false) = true := by
      rw [List.any_eq_true]
      exact ⟨h0, by simpa [h] using h0mem, by simp [h0id]⟩
    simp only [State.read, State.boundUri, fanout, persist, h, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte]
    change (if (a :: rest).any (fun x => (x.client == id) ||
        match s.boundUri id, x.uri with
        | some k, some hu => k == hu
        | _, _ => false) then r else .off) = r
    rw [hany]; rfl

/-- On remote topics unconfirmed stop evidence always forces another send. -/
theorem renewal_exception (p : Policy) (s : State) (remote : p.remote = true)
    (debt : s.debt = true) : needsStart p s = true := by
  simp [needsStart, remote, debt]

/-- A fresh demand restarts stranded pending work in the absence of confirmation. -/
theorem restart_idle (p : Policy) (s : State) (remote : p.remote = true)
    (pending : s.status = .pending) (idle : s.calls = [])
    (noEst : s.established = none) (notActive : s.remoteStatus ≠ .active) :
    needsStart p s = true := by
  have hna : (s.remoteStatus == .active) = false := beq_false_of_ne notActive
  simp [needsStart, remote, pending, idle, noEst, hna]

/-- Coverage of a live local option implies the shared upstream contract is itself live. -/
private theorem covers_alive (now : Nat) (shared o : Options) (live : alive now o = true)
    (enough : covers shared o = true) : alive now shared = true := by
  rcases shared with ⟨se, sp⟩
  rcases o with ⟨oe, op⟩
  cases se <;> cases oe <;> simp_all [alive, covers]
  omega

private theorem bindHandle_boundUri (p : Policy) (s : State) (id : Nat) (key : Uri)
    (bs : List (Nat × Uri)) (h : s.bindHandle p id key = some bs) :
    ({ s with handleBindings := bs } : State).boundUri id = some key := by
  unfold State.bindHandle at h
  cases hf : ((s.holders.find? (·.client == id)).map (·.canonicalUri p)).any (· != key) with
  | true => simp [hf] at h
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    cases hb : s.boundUri id with
    | none =>
      simp only [hb, Option.some.injEq] at h
      rw [← h]; simp [State.boundUri]
    | some old =>
      simp only [hb] at h
      cases heq : (old == key) with
      | false => simp [heq] at h
      | true =>
        simp only [heq, ↓reduceIte, Option.some.injEq] at h
        have hok : old = key := beq_iff_eq.mp heq
        rw [← h, ← hok]
        exact hb

private theorem persist_holders (p : Policy) (s : State) (rows : List Holder) (r : Relation)
    (leaving : Bool) : (persist p s rows r leaving).holders = rows := rfl

private theorem persist_status (p : Policy) (s : State) (rows : List Holder) (r : Relation)
    (leaving : Bool) :
    (persist p s rows r leaving).status = if rows.isEmpty then .off else r := rfl

private theorem persist_next (p : Policy) (s : State) (rows : List Holder) (r : Relation)
    (leaving : Bool) : (persist p s rows r leaving).next = s.next := rfl

private theorem persist_handleBindings (p : Policy) (s : State) (rows : List Holder)
    (r : Relation) (leaving : Bool) :
    (persist p s rows r leaving).handleBindings = s.handleBindings := rfl

private theorem retire_holders (s : State) : (retire s).holders = s.holders := by
  unfold retire
  split <;> rfl

private theorem issue_holders (p : Policy) (s : State) (k : Kind) (o : Options) :
    (issue p s k o).holders = s.holders := by
  unfold issue
  cases he : encodeCall p ⟨s.next, s.episode, k, s.now + p.timeout, o, .live, s.seq⟩ with
  | none => simp [he]
  | some _ => cases k <;> simp [he, persist_holders]

private theorem ite_issue_holders (p : Policy) (b : Bool) (t : State) (k : Kind) (o : Options) :
    (if b then issue p t k o else t).holders = t.holders := by
  cases b <;> simp [issue_holders]

private theorem join_v4_grant_holders (cg : Option Options) (b : Bool) (t0 : State) :
    (match cg with
      | some est =>
        if b then
          { t0 with
            remoteStatus := .active, promised := est, failed := false, remotePending := false }
        else t0
      | none => t0).holders = t0.holders := by
  cases cg with
  | none => rfl
  | some est => cases b <;> rfl

private theorem join_v4_holders (p : Policy) (s : State) (id : Nat) (o : Options)
    (bs : List (Nat × Uri))
    (valid : validTopic p.version p.topic = true) (hv : p.version = .v4)
    (live : alive s.now o = true)
    (hbs : s.bindHandle p id (s.resolveHandleUri p id) = some bs) :
    (join p s id o).holders =
      { client := (s.holders.find? (fun h => h.canonicalUri p == s.resolveHandleUri p id)).map
          Holder.client |>.getD id,
        options := o,
        last := (s.holders.find? (fun h => h.canonicalUri p == s.resolveHandleUri p id)).bind
          Holder.last,
        uri := some (s.resolveHandleUri p id) } ::
      s.holders.filter (fun h => h.canonicalUri p != s.resolveHandleUri p id) := by
  unfold join joinWithUri
  rw [hv] at valid
  simp only [hv, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, live, hbs,
    ite_issue_holders]
  exact join_v4_grant_holders _ _ _

/-- A holder covered by positively confirmed coverage gets active without a new request. -/
theorem covered_join (p : Policy) (s : State) (id : Nat) (o : Options)
    (valid : validTopic p.version p.topic = true) (live : alive s.now o = true)
    (established : s.status = .active) (confirmed : s.remoteStatus = .active)
    (hEst : s.established = some s.promised)
    (hBind : (s.bindHandle p id (s.resolveHandleUri p id)).isSome = true)
    (rows : s.holders.isEmpty = false) (clear : s.debt = false)
    (enough : covers s.promised o)
    (covAll : ∀ h ∈ s.holders, covers s.promised h.options = true) :
    (join p s id o).read id = .active ∧ (join p s id o).next = s.next := by
  have palive : alive s.now s.promised = true := covers_alive s.now s.promised o live enough
  have _ := established; have _ := confirmed; have _ := rows
  cases hv : p.version with
  | v3 =>
    have hneed : needsStart p s = false := by
      simp [needsStart, hEst, palive, clear]
    have hgrant : (if s.debt then none else
        (s.established.orElse fun _ => if s.remoteStatus == .active then some s.promised else none)
          |>.filter fun est => alive s.now est && covers est o) = some s.promised := by
      simp [clear, hEst, Option.orElse, Option.filter, palive, enough]
    unfold join joinWithUri
    rw [hv] at valid
    simp only [hv, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.all_none, live, hneed, hgrant, Option.isSome_some, Bool.and_false]
    cases p.remote <;>
      simp [State.read, persist_holders, persist_status, persist_next]
  | v4 =>
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hBind
    have hall : (s.holders.filter (fun h => h.canonicalUri p != s.resolveHandleUri p id)).all
        (fun h => covers s.promised h.options) = true := by
      rw [List.all_eq_true]
      intro h hm
      exact covAll h (List.mem_filter.mp hm).1
    have hkey := bindHandle_boundUri p s id (s.resolveHandleUri p id) bs hbs
    have hfilt : ((s.established.orElse fun _ =>
        if s.remoteStatus == .active then some s.promised else none).filter fun est =>
          alive s.now est &&
            ({ client := (s.holders.find? (fun h => h.canonicalUri p ==
                  s.resolveHandleUri p id)).map Holder.client |>.getD id,
               options := o,
               last := (s.holders.find? (fun h => h.canonicalUri p ==
                  s.resolveHandleUri p id)).bind Holder.last,
               uri := some (s.resolveHandleUri p id) } ::
              s.holders.filter (fun h => h.canonicalUri p != s.resolveHandleUri p id)).all
              (fun h => covers est h.options)) = some s.promised := by
      simp [hEst, Option.orElse, Option.filter, palive, enough, hall]
    unfold join joinWithUri
    rw [hv] at valid
    simp only [hv, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      live, hbs, clear, hfilt, Option.isSome_some, Bool.false_and, Bool.or_self, Bool.and_false]
    cases p.remote <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
        ↓reduceIte, State.read, persist_holders, persist_status, persist_next,
        persist_handleBindings, List.isEmpty_cons, List.any_cons] <;>
      exact ⟨by simp only [State.boundUri] at hkey ⊢; simp [hkey], by simp⟩

/-- No timeout at equality. The first strictly late sample marks a live attempt. -/
theorem timeout_boundary (c : Call) (live : c.phase = .live) :
    timeout c.due c.id c = c ∧ (timeout (c.due + 1) c.id c).phase = .timedOut := by
  simp [timeout, live]

/-- The independent retry obligation counts new transmissions, ignoring journal layout. -/
def retryDue (s : State) (id : Nat) : Prop :=
  ∃ c, s.calls.find? (·.id == id) = some c ∧ c.phase = .queued ∧
    ((c.kind = .start ∧ c.episode = s.episode ∧ s.holders ≠ []) ∨
     c.kind = .stop)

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
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
        (encode_total p ok ⟨s.next, s.episode, .stop, s.now + p.timeout, c.options,
          .live, s.seq⟩)
      simp [issue, hr]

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
    (start : c.kind = .start) (due : s.now ≤ s.attemptDeadline c)
    (past : alive s.now c.options = false)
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
  simp [join, joinWithUri, v, topic, past, retire, persist]
  split <;> simp

/-- A covered active rejoin carries the previous sampling time into the new row. -/
theorem rejoin_cursor (p : Policy) (s : State) (id : Nat) (o : Options)
    (valid : validTopic p.version p.topic) (live : alive s.now o)
    (same : needsStart p s = false) (confirmed : s.remoteStatus = .active)
    (hEst : s.established = some s.promised)
    (hBind : (s.bindHandle p id (s.resolveHandleUri p id)).isSome = true)
    (clear : s.debt = false) (enough : covers s.promised o)
    (covAll : ∀ h ∈ s.holders, covers s.promised h.options = true) :
    ((join p s id o).holders.head?).bind Holder.last =
      (if p.version == .v4 then
        (s.holders.find? (fun h => h.canonicalUri p == s.resolveHandleUri p id)).bind Holder.last
      else (s.holders.find? (·.client == id)).bind Holder.last) := by
  have palive : alive s.now s.promised = true := covers_alive s.now s.promised o live enough
  have _ := confirmed; have _ := covAll
  cases hv : p.version with
  | v3 =>
    have hgrant : (if s.debt then none else
        (s.established.orElse fun _ => if s.remoteStatus == .active then some s.promised else none)
          |>.filter fun est => alive s.now est && covers est o) = some s.promised := by
      simp [clear, hEst, Option.orElse, Option.filter, palive, enough]
    unfold join joinWithUri
    rw [hv] at valid
    simp only [hv, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.all_none, live, same, hgrant, Option.isSome_some, Bool.and_false,
      persist_holders]
    rfl
  | v4 =>
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hBind
    rw [join_v4_holders p s id o bs valid hv live hbs]
    simp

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
    (deadline : s.now ≤ s.attemptDeadline c)
    (same : c.episode = s.episode) (rows : s.holders ≠ [])
    (accepted : id ∉ s.rejected) (valid : decode p.version field = some r) :
    (reply p s id (.success field (some p.topic))).status = r := by
  simp [reply, found, live, sent, time, deadline, same, rows, accepted, valid, fanout, persist]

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
  by_cases hval : validTopic p.version p.topic = true
  · cases hv : p.version with
    | v3 =>
      unfold join joinWithUri
      rw [hv] at hval
      simp only [hv, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.all_none]
      have keep := List.Pairwise.filter (fun n => n != id) unique
      rw [List.filter_map] at keep
      have rows : ((s.holders.filter (·.client != id)).map Holder.client).Nodup := keep
      have hNotIn : id ∉ (s.holders.filter (·.client != id)).map Holder.client := by
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨h, hhf, hcid⟩ := hm
        have hne := (List.mem_filter.mp hhf).2
        simp [hcid] at hne
      have hcons : (id :: (s.holders.filter (·.client != id)).map Holder.client).Nodup :=
        List.nodup_cons.mpr ⟨hNotIn, rows⟩
      cases hal : alive s.now o with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, retire_holders, persist_holders]
        exact rows
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hSend : ∀ (send : Bool) (t : State) (o' : Options),
            t.holders.map Holder.client =
              id :: (s.holders.filter (·.client != id)).map Holder.client →
            ((if send then issue p t .start o' else t).holders.map Holder.client).Nodup := by
          intro send t o' ht
          cases send
          · simpa [ht] using hcons
          · simp only [↓reduceIte, issue_holders, ht]; exact hcons
        apply hSend
        rfl
    | v4 =>
      by_cases hlive : alive s.now o = true
      · cases hbs : s.bindHandle p id (s.resolveHandleUri p id) with
        | none =>
          unfold join joinWithUri
          rw [hv] at hval
          simp only [hv, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            hlive, hbs]
          exact unique
        | some bs =>
          rw [join_v4_holders p s id o bs hval hv hlive hbs]
          generalize s.resolveHandleUri p id = key at hbs ⊢
          have hOthers : ((s.holders.filter (fun h => h.canonicalUri p != key)).map
              Holder.client).Nodup := by
            have hsub : List.Sublist (s.holders.filter (fun h => h.canonicalUri p != key))
                s.holders := List.filter_sublist
            exact unique.sublist (hsub.map Holder.client)
          have hNotIn : ∀ (l : List Holder) (x y : Holder),
              (l.map Holder.client).Nodup → x ∈ l → y ∈ l → x.client = y.client → x = y := by
            intro l
            induction l with
            | nil => intro _ _ _ hx; cases hx
            | cons a tl ih =>
              intro x y hnd hx hy hEq
              rw [List.map_cons, List.nodup_cons] at hnd
              rcases List.mem_cons.mp hx with rfl | hx' <;>
                rcases List.mem_cons.mp hy with rfl | hy'
              · rfl
              · exact absurd (hEq ▸ List.mem_map_of_mem hy') hnd.1
              · exact absurd (hEq.symm ▸ List.mem_map_of_mem hx') hnd.1
              · exact ih x y hnd.2 hx' hy' hEq
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hOthers⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨h, hhm, hcid⟩ := hmem
          rw [List.mem_filter] at hhm
          obtain ⟨hIn, hNeKey⟩ := hhm
          cases hex : s.holders.find? (fun h => h.canonicalUri p == key) with
          | none =>
            simp only [hex, Option.map_none, Option.getD_none] at hcid
            unfold State.bindHandle at hbs
            have hFind : (s.holders.find? (·.client == id)).isSome = true := by
              rw [List.find?_isSome]
              exact ⟨h, hIn, by simp [hcid]⟩
            obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.mp hFind
            have hh'In : h' ∈ s.holders := List.mem_of_find?_eq_some hh'
            have hh'Id : h'.client = id := by simpa using List.find?_some hh'
            have hSame : h' = h := hNotIn s.holders h' h unique hh'In hIn (hh'Id.trans hcid.symm)
            subst hSame
            simp only [hh', Option.map_some, Option.any_some] at hbs
            simp only [hNeKey, ↓reduceIte, reduceCtorEq] at hbs
          | some h0 =>
            simp only [hex, Option.map_some, Option.getD_some] at hcid
            have h0In : h0 ∈ s.holders := List.mem_of_find?_eq_some hex
            have h0Key : h0.canonicalUri p = key := by simpa using List.find?_some hex
            have hEq : h = h0 := hNotIn s.holders h h0 unique hIn h0In hcid
            subst hEq
            exact absurd h0Key (by simpa [bne_iff_ne] using hNeKey)
      · unfold join joinWithUri
        have hlf : alive s.now o = false := Bool.eq_false_iff.mpr hlive
        rw [hv] at hval
        simp only [hv, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          hlf, Bool.not_false]
        exact unique
  · unfold join joinWithUri
    have hvf : validTopic p.version p.topic = false := Bool.eq_false_iff.mpr hval
    simp only [hvf, Bool.not_false, ↓reduceIte]
    exact unique

/-- Different subscriber identities change the source, never v3 payload field 2. -/
theorem identity_is_source (u : Uri) (k : Kind) (o : Options) (x y : Relay)
    (a b dst : UInt16) (distinct : a ≠ b)
    (first : relay .v3 "a" a dst u k o = some x)
    (second : relay .v3 "a" b dst u k o = some y) :
    x.source ≠ y.source ∧ x.bytes = y.bytes := by
  obtain ⟨hx, _, bx⟩ := relay_exact _ _ _ _ _ _ _ _ first
  obtain ⟨hy, _, by'⟩ := relay_exact _ _ _ _ _ _ _ _ second
  simp [hx, hy, distinct, Relay.bytes, bx, by']

/-- A stale success from another membership episode does not affect current holders under an
ordered peer (or v3). -/
theorem stale_episode (p : Policy) (s : State) (id : Nat) (c : Call) (field : Option Nat)
    (echoed : Option Uri) (found : s.calls.find? (·.id == id) = some c)
    (old : c.episode ≠ s.episode) (ord : p.orderedPeer = true ∨ p.version = .v3) :
    (reply p s id (.success field echoed)).status = s.status := by
  rcases ord with h | h <;>
    simp [reply, found, old, handleSupersededStart, settleStop, h] <;>
    repeat' first | rfl | split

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
  rcases h with ⟨_, ⟨he, hp⟩, _, _⟩
  rcases x with ⟨xe, xp⟩
  cases oe <;> cases he <;> cases op <;> cases hp <;> cases xe <;> cases xp <;>
    simp_all [covers, mergeOptions] <;> first | omega | grind [umin]

private theorem covers_merge_new (o : Options) (h : Holder) :
    covers (mergeOptions o h) h.options := by
  rcases o with ⟨oe, op⟩
  rcases h with ⟨_, ⟨he, hp⟩, _, _⟩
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
    v3MatchSub.log.getLast? = some (.fetched [⟨v3.topic, ⟨1, {}⟩, .pending⟩]) ∧
    v4Norm.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, {}⟩, .pending⟩]) ∧
    (match v4WildAll.log.getLast? with | some (.fetched rs) => rs.length | _ => 0) = 2 ∧
    v4WildPeer.log.getLast? = some (.fetched [⟨dflt.topic, ⟨2, {}⟩, .pending⟩]) ∧
    v4BadSub.log.getLast? = some (.error .invalidArgument) := by decide

#guard (run v3 [.joinUri 1 ⟨"a", 80, 1, 2, 0⟩ {}, .reply 0 (Reply.ok v3 .active),
  .fetchSubscribers v3.topic]).log.getLast? = some (.fetchedSubscribers [⟨"a", 80, 1, 2, 0⟩])
#guard (run v3 [.join 1 {}, .query (.v3 .unset)]).log.getLast? = some (.error .invalidArgument)
#guard (run {} [.joinUri 1 ⟨"", 80, 1, 2, 0⟩ {},
  .query (.v4 { subscriberUri := some ⟨"", 80, 1, 2, 0⟩ })]).log.getLast? =
  some (.fetched [⟨dflt.topic, ⟨1, {}⟩, .pending⟩])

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
    qAlias.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, paced⟩, .active⟩]) ∧
    qShort.log.getLast? = some (.fetched [⟨dflt.topic, ⟨1, paced⟩, .active⟩]) ∧
    qOther.log.getLast? = some (.fetched [⟨dflt.topic, ⟨2, {}⟩, .pending⟩]) := by decide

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

end UPProtocol.Execution.Subscription
