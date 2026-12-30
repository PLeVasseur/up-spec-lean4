import UPProtocol.Spec.Wires.Rpc
import UPProtocol.Thm.Wires.Slots

/-!
# Response admission, call tenure and server refusal classes

## Main definitions
`answer` classifies wire refusals. `correlate`, `step` and `postOnce` model live calls and
single-use frame accounting.

## Main theorems
`final_excludes_delivery` and `advisory_precedes` separate server and client decisions.
a refusal keeps a call pending only at a timely readable instant
(`frame_only_pending`); a late or unreadable reading records the refusal and expires the call
(`late_frame_refusal_expires`, `unreadable_frame_refusal_expires`, `untimely_refusal_closes`,
`frame_refusal_deadline_boundary`).

## up-spec References
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc
  (req~wire-e2e-data-id-undeclared-source-response-membership-after-tenure-tie~1)
* up-l1/wires/xcdrv2/identity-versioning-and-examples.adoc
  (req~wire-xcdr2-identifier-not-other-format~2): `deployment_private_exclusive`,
  `deployment_private_version_unique`
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~4, req~wire-native-clock-failure-fail-closed~1)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  (req~wire-e2e-refusal-without-proof-advisory~1): `answer_final_undeliverable`,
  `final_excludes_delivery_of`, `final_never_delivered_of`
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-refusal-named~1):
  `e2e_causes_share_total`
-/

namespace UPProtocol.Wires.Rpc

open E2E

open Replay

/-- The release caused by a membership refusal preserves tenure, advisory and pending status. -/
theorem refuse_releases {c : Client} (token : Claim c) :
    let next := refuse token .membership
    next.tenure = c.tenure ∧ next.openCall = true ∧ next.claimed = false ∧
      next.last = some .membership ∧ next.advisory = c.advisory :=
  ⟨rfl, token.pending, rfl, rfl, rfl⟩

/-- The reserved route excludes every overlapping claim until release. -/
theorem claim_exclusive {c : Client} (token : Claim c) (t : Tenure) :
    (correlate (claimed token) t).isNone = true := by simp [correlate, claimed]

/-- A later refusal never masks the last advisory when the call expires strictly after its
logical TTL. -/
theorem advisory_precedes {c : Client} (token : Claim c) (k : Nat)
    (got : c.advisory = some k) (why : Failure) :
    (expire (refuse token why) (c.deadline + 1)).timeout = some (.advisory k) := by
  simp [expire, step, timeoutName, refuse, claimed, token.pending, got]

/-- A deferred owner remains charged until its actual return, with one route debit. -/
theorem return_credit (k : RouteKey) :
    debit k .membership = ⟨k,.membership,.membership,1,.deferred⟩ ∧
    returnOwner .deferred true = .returned ∧
    returnOwner .returned false = .returned := by exact ⟨rfl,rfl,rfl⟩

/-- Return completes once: a deferred owner stays deferred (no repeated handoff) until an
immediate completion returns it, and every later completion leaves it returned. -/
theorem return_owner_once (later : Bool) :
    returnOwner .deferred false = .deferred ∧
    returnOwner (returnOwner .deferred true) later = .returned ∧
    (∀ o b, returnOwner o b = .returned → ∀ c, returnOwner (returnOwner o b) c = .returned) := by
  refine ⟨rfl, by cases later <;> rfl, fun o b h c => ?_⟩
  rw [h]
  cases c <;> rfl

/-- A failed raw membership check excludes even the time gate, for arbitrary continuations. -/
theorem stops_at_membership {α : Type} (p : Plan) (s : RawSource) (t id : Unit → Bool)
    (k : Unit → α) (h : member p s = false) :
    (screen p s t id k).trace = [.membership] := by simp [screen,h,Screen.trace]

/-- Two exact E2E refusal names stay distinct on the charge while sharing one `e2e` route total:
posting both adds two to that total and leaves the membership bin unchanged. -/
theorem e2e_causes_share_total (k : RouteKey) (counts : Counters)
    (small : counts k .e2e + 2 < 2^32 - 1) :
    (debit k (.wire .corrupt)).cause ≠ (debit k .wrongCall).cause ∧
    (debit k (.wire .corrupt)).counter = .e2e ∧ (debit k .wrongCall).counter = .e2e ∧
    post (post counts (debit k (.wire .corrupt))) (debit k .wrongCall) k .e2e =
      counts k .e2e + 2 ∧
    post (post counts (debit k (.wire .corrupt))) (debit k .wrongCall) k .membership =
      counts k .membership := by
  have fits : counts k .e2e + 1 ≤ 4294967295 := by omega
  refine ⟨by simp [debit], rfl, rfl, ?_, by simp [post, debit, counterFor]⟩
  simp [post, debit, counterFor, returnOwner, sat]
  rw [Nat.min_eq_left fits, Nat.min_eq_left (by omega)]

/-- A debit changes the designated route total by one up to saturation, and no other. -/
theorem one_route (k q : RouteKey) (why : Failure) (counts : Counters) (bin : Counter) :
    post counts (debit k why) k (counterFor why) = sat (counts k (counterFor why) + 1) ∧
      (q ≠ k ∨ bin ≠ counterFor why → post counts (debit k why) q bin = counts q bin) := by
  simp [post,debit]
  grind

/-- Echo and status checks succeed iff the response echoes the call stamp and status. -/
theorem echo_success (call : Call) (bs : Bytes) :
    checkEcho call bs = none ↔ echoes call bs = true := by
  simp [checkEcho,echoes]
  cases call
  cases stamp bs
  simp
  grind [Stamp]

/-- Unit-delta lemma: `debit` builds a single-count charge with deferred owner
and dedicated unprotected bin. See `post_once_idempotent` for single-use history posting. -/
theorem charge_once (k : RouteKey) (why : Failure) :
    (debit k why).count = 1 ∧ (debit k why).owner = .deferred ∧
    ((debit k why).counter = .unprotected ↔ why = .unprotected) := by
  cases why <;> simp [debit,counterFor,returnOwner]

/-- A tied response at equality completes unless it is advice. No timeout can also win. -/
theorem at_deadline {α : Type} {c : Client} (token : Claim c) (r : Outcome α) :
    let u := step c (some c.deadline) (.arrival token (.ok r))
    u.timeout = none ∧ (u.call.openCall = true ↔ ∃ k, r = .advisory k) := by
  cases r <;> simp [step,accept,claimed,token.pending]

/-- At every on-time instant the call closes exactly when an outcome has a completion status. -/
theorem completes_iff {α : Type} {c : Client} (token : Claim c) (r : Outcome α)
    (now : Nat) (time : now ≤ c.deadline) :
    (step c (some now) (.arrival token (.ok r))).call.openCall = false ↔
      r.completionStatus.isSome = true := by
  cases r <;> simp [step,accept,claimed,token.pending,Outcome.completionStatus,time]

/-- Advice has no application payload and retains the most recent kind. -/
theorem advice_no_value {α : Type} {c : Client} (token : Claim c) (k : Nat) :
    let r := Outcome.advisory (α := α) k
    r.application = none ∧ (accept token r).advisory = some k ∧
      (accept token r).openCall = true := ⟨rfl,rfl,token.pending⟩

/-- Terminal calls reject subsequent timers and ties. -/
theorem closed_terminal (c : Client) (t : Tenure) (n : Nat) (closed : c.openCall = false) :
    (expire c n).timeout = none ∧ correlate c t = none := by
  simp [expire,step,correlate,closed]

/-- Summary of a delivered tag relative to a later strict reference and its predecessor. -/
def StrictPast (r : Reference) (high : Option Nat) (d : Stamp) : Prop :=
  d.incarnation = r.incarnation ∨
  ∃ i, r.retired = some i ∧
    (d.incarnation < i ∨ (d.incarnation = i ∧ ∃ h, high = some h ∧ d.counter ≤ h))

/-- On strict restart an old in-epoch delivery moves under the saved high-water bound. -/
theorem restart_history (r : Reference) (d s : Stamp)
    (here : d.incarnation = r.incarnation) (seen : Remembered r.window d.counter) :
    StrictPast ⟨s.incarnation,start s.counter,s.incarnation,some r.incarnation⟩
      (some r.window.high) d :=
  Or.inr ⟨_,rfl,Or.inr ⟨here,_,rfl,seen.1⟩⟩

/-- In non-increasing mode every adoption starts at or above the threshold. -/
theorem adoption_floor (p : Policy) (r : Reference) (u : Run) (s : Stamp)
    (ok : RunOK p r u) (event : (track p.limit r (some u) s).event = .resync) :
    p.limit.value ≤ s.counter := by
  obtain ⟨_,_,bound,_,_⟩ := ok
  rw [track] at event
  split at event
  · contradiction
  split at event
  · contradiction
  split at event
  · omega
  · contradiction

/-- Possible past and future deliveries under the stored epoch summaries. -/
def DeliveryRange (p : Policy) (x : Slot) (r : Reference) (d : Stamp) : Prop :=
  if p.increasing then
    StrictPast r x.retiredHigh d ∨ r.incarnation ≤ d.incarnation
  else x.first = some d.incarnation ∨ p.limit.value ≤ d.counter

/-- The classifier guards every rule: a final answer under any supplied rule carries the shared
non-delivery proof (`req~wire-e2e-refusal-without-proof-advisory~1`). -/
theorem answer_final_undeliverable (rule : FinalityRule) (p : Policy) (x : Slot) (s : Stamp)
    (why : Cause) (k : Nat) (final : answer rule p x s why = .control true k) :
    undeliverable p x s why = true := by
  unfold answer at final
  split at final
  · contradiction
  split at final
  · contradiction
  · contradiction
  · have h := (Answer.control.inj final).1
    simp only [Bool.and_eq_true] at h
    exact h.2

/-- Undeliverability excludes the tag from both prior and future delivery ranges. -/
theorem undeliverable_excludes (p : Policy) (x : Slot) (r : Reference) (s : Stamp)
    (why : Cause) (ref : reference x.state = some r)
    (ok : ReferenceOK p r) (flag : undeliverable p x s why = true) :
    ¬DeliveryRange p x r s := by
  have valid := ok.retired
  have newest := ok.strict
  unfold DeliveryRange StrictPast
  cases why <;> simp [undeliverable, ref] at flag
  all_goals
    simp only [Option.any_eq_true_iff_get, Option.all_eq_true_iff_get] at flag
    grind

/-- A final answer under any finality rule excludes the tag from both delivery ranges. -/
theorem final_excludes_delivery_of (rule : FinalityRule) (p : Policy) (x : Slot)
    (r : Reference) (s : Stamp) (why : Cause) (k : Nat) (ref : reference x.state = some r)
    (ok : ReferenceOK p r) (final : answer rule p x s why = .control true k) :
    ¬DeliveryRange p x r s :=
  undeliverable_excludes p x r s why ref ok (answer_final_undeliverable rule p x s why k final)

/-- A final answer excludes the tag from both prior and future delivery ranges. -/
theorem final_excludes_delivery (p : Policy) (x : Slot) (r : Reference) (s : Stamp)
    (why : Cause) (k : Nat) (ref : reference x.state = some r)
    (ok : ReferenceOK p r) (final : answer undeliverable p x s why = .control true k) :
    ¬DeliveryRange p x r s :=
  final_excludes_delivery_of undeliverable p x r s why k ref ok final

/-- Forget mask details while preserving the bounds relevant to final answers. -/
def InEpoch (r : Reference) (s : Stamp) : Prop :=
  s.incarnation = r.incarnation ∧ r.window.floor ≤ s.counter ∧ s.counter ≤ r.window.high

/-- In-epoch processing always retains the join floor. -/
theorem unchanged_floor (route : Route) (w : Window) (c : Nat) :
    (judge route w c).window.floor = w.floor := by
  unfold judge
  split
  · simp [slide]
  split
  · rfl
  split
  · rfl
  split <;> simp [mark]

/-- In-window and forward deliveries fall within the resulting floor and high water. -/
theorem delivered_bounds (p : Policy) (r : Reference) (s : Stamp) (ok : WindowOK r.window)
    (same : s.incarnation = r.incarnation)
    (h : (judge p.route r.window s.counter).refusal = none) :
    InEpoch {r with window := (judge p.route r.window s.counter).window} s := by
  have lo := ok.ordered
  refine ⟨same,?_,(delivery_marks _ _ _ h).1⟩
  change (judge p.route r.window s.counter).window.floor ≤ s.counter
  rw [unchanged_floor]
  apply Decidable.byContradiction
  intro below
  have := below_floor_first p.route r.window s.counter lo (by omega)
  rw [h] at this
  contradiction

/-- Stored history update on one successful restart, including the retired high water. -/
def Moves (p : Policy) (x y : Slot) (r t : Reference) : Prop :=
  y.first = x.first ∧
  ((t.incarnation = r.incarnation ∧ t.retired = r.retired ∧ y.retiredHigh = x.retiredHigh ∧
      t.window.floor = r.window.floor ∧ r.window.high ≤ t.window.high) ∨
    (p.increasing = true ∧ r.incarnation < t.incarnation ∧ t.retired = some r.incarnation ∧
      y.retiredHigh = some r.window.high) ∨
    (p.strict = false ∧ p.limit.value ≤ t.window.floor))

/-- A strict route cannot take the resynchronization branch. -/
theorem candidate_not_strict (p : Policy) (r : Reference) (i : Nat)
    (pol : eligible p = true) (ok : ReferenceOK p r) (cand : classify p r i = .candidate) :
    p.strict = false := by
  have := ok.strict
  unfold classify at cand
  simp [eligible] at pol
  grind

/-- All non-initial commits obey the epoch rules used for server-side finality. -/
theorem epoch_move (p : Policy) (x : Slot) (r : Reference) (o : Option Run) (s : Stamp)
    (pol : eligible p = true) (ok : ReferenceOK p r) (prior : ∀ u, o = some u → RunOK p r u) :
    let j := against p r o s
    let y := account {x with state := retain r o} s j
    ∃ t, reference y.state = some t ∧ Moves p x y r t ∧ (j.refusal = none → InEpoch t s) := by
  have retained : reference (retain r o) = some r := by cases o <;> rfl
  unfold against
  cases h : classify p r s.incarnation with
  | current =>
    have eq : s.incarnation = r.incarnation := by unfold classify at h; grind
    let j := judge p.route r.window s.counter
    have floor := unchanged_floor p.route r.window s.counter
    refine ⟨{r with window := j.window},?_,⟨rfl,Or.inl ⟨rfl,rfl,rfl,floor,?_⟩⟩,
      delivered_bounds p r s ok.window eq⟩
    · let updated := {r with window := j.window}
      change reference (if j.refusal.isSome then retain updated o else .synced updated) = _
      cases o <;> split <;> rfl
    · change r.window.high ≤ (judge p.route r.window s.counter).window.high
      rw [high_after]
      exact Nat.le_max_left _ _
  | newer =>
    have := ok.bounded
    have next : p.increasing = true ∧ r.incarnation < s.incarnation := by
      unfold classify at h
      grind
    exact ⟨_,rfl,⟨rfl,Or.inr (Or.inl ⟨next.1,next.2,rfl,by
      simp [account,retained]⟩)⟩,fun _ => ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩⟩
  | blocked why =>
    exact ⟨r,retained,⟨rfl,Or.inl ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩⟩,by simp⟩
  | candidate =>
    have loose := candidate_not_strict p r _ pol ok h
    cases o with
    | none => exact ⟨r,rfl,⟨rfl,Or.inl ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩⟩,by simp [track]⟩
    | some u =>
      have threshold := adoption_floor p r u s (prior u rfl)
      simp only [track] at threshold ⊢
      split
      · exact ⟨r,rfl,⟨rfl,Or.inl ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩⟩,by simp⟩
      split
      · exact ⟨r,rfl,⟨rfl,Or.inl ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩⟩,by simp⟩
      split
      · have bound : p.limit.value ≤ s.counter := threshold (by grind [adopt])
        exact ⟨_,rfl,⟨rfl,Or.inr (Or.inr ⟨loose,bound⟩)⟩,
          fun _ => ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩⟩
      · exact ⟨r,rfl,⟨rfl,Or.inl ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩⟩,by simp⟩

/-- A non-increasing sender outside its join incarnation has a floor at least N. -/
def Joined (p : Policy) (x : Slot) (r : Reference) : Prop :=
  p.increasing = false → x.first = some r.incarnation ∨ p.limit.value ≤ r.window.floor

/-- Server history starts with the first delivered incarnation, including nonzero joins. -/
theorem initial_history (p : Policy) (s : Stamp) :
    let x : Slot := {}
    let y := account x s (dispatch p x.state s)
    Joined p y ⟨s.incarnation,start s.counter,s.incarnation,none⟩ :=
  fun _ => Or.inl rfl

/-- Epoch steps preserve the lower bound on every readopted incarnation. -/
theorem joined_step (p : Policy) (x y : Slot) (r t : Reference)
    (first : Joined p x r) (step : Moves p x y r t) : Joined p y t := by
  unfold Joined at *
  unfold Moves at step
  grind

/-- Strict past includes the saved high-water bound for the current epoch as well. -/
def Past (x : Slot) (r : Reference) (d : Stamp) : Prop :=
  StrictPast r x.retiredHigh d ∧
    (d.incarnation = r.incarnation → d.counter ≤ r.window.high)

/-- A strict restart archives the whole previous delivery interval without losing older tags. -/
theorem past_step (p : Policy) (x y : Slot) (r t : Reference) (d : Stamp)
    (strict : p.strict = true) (ok : ReferenceOK p r)
    (step : Moves p x y r t) (past : Past x r d) : Past y t d := by
  have history := ok.retired
  have eq := ok.strict strict
  unfold Moves at step
  unfold Past StrictPast at *
  rcases step.2 with same | newer | loose
  · obtain ⟨inc,old,high,_,ge⟩ := same
    rw [inc,old,high]
    exact ⟨past.1,fun h => Nat.le_trans (past.2 h) ge⟩
  · obtain ⟨_,lt,old,high⟩ := newer
    have prev : d.incarnation ≤ r.incarnation := by
      rcases past.1 with same | ⟨i,h,other⟩
      · omega
      · have bound := (history i h).1
        grind
    refine ⟨Or.inr ⟨r.incarnation,old,?_⟩,by omega⟩
    rcases Nat.lt_or_eq_of_le prev with older | same
    · exact Or.inl older
    · exact Or.inr ⟨same,_,high,past.2 same⟩
  · simp [strict] at loose

/-- Any number of the proved commit steps, in order, under one eligible policy. -/
inductive Chain (p : Policy) : Slot → Reference → Slot → Reference → Prop where
  /-- No intervening judgments. -/
  | nil (x : Slot) (r : Reference) : Chain p x r x r
  /-- Append a step with the epoch invariants and history update above. -/
  | snoc {x y z : Slot} {r t u : Reference} (before : Chain p x r y t)
      (valid : ReferenceOK p t) (step : Moves p y z t u) : Chain p x r z u

/-- Any earlier or later delivery falls in the range excluded by a final refusal. -/
theorem range_covers (p : Policy) (x y : Slot) (r t : Reference) (d : Stamp)
    (mode : p.increasing = true → p.strict = true)
    (joined : Joined p y t) (tag : InEpoch t d)
    (order : Chain p y t x r ∨ Chain p x r y t) : DeliveryRange p x r d := by
  have initial (a b : Slot) (i j : Reference) (c : Chain p a i b j) : b.first = a.first := by
    induction c with
    | nil => rfl
    | snoc _ _ step ih => exact step.1.trans ih
  unfold DeliveryRange
  split
  · rename_i inc
    have strict := mode inc
    cases order with
    | inl before =>
      left
      have aux (a : Slot) (i : Reference) (c : Chain p y t a i) : Past a i d := by
        induction c with
        | nil => exact ⟨Or.inl tag.1,fun _ => tag.2.2⟩
        | snoc _ ok step ih =>
          exact past_step p _ _ _ _ d strict ok step (ih joined tag before)
      exact (aux x r before).1
    | inr after =>
      right
      rw [tag.1]
      clear joined tag
      induction after with
      | nil => exact Nat.le_refl _
      | snoc _ _ step ih =>
        unfold Moves at step
        grind
  · have first : x.first = y.first :=
      order.elim (initial _ _ _ _) (fun h => (initial _ _ _ _ h).symm)
    have bound := joined (by simp_all)
    unfold InEpoch at tag
    grind

/-- Under any finality rule, no tag delivered in an earlier or later reachable epoch can receive
a final answer. The premise `order` connects both epochs by a chain of proved commit steps. -/
theorem final_never_delivered_of (rule : FinalityRule) (p : Policy) (x y : Slot)
    (r t : Reference) (s : Stamp) (why : Cause) (k : Nat) (ref : reference x.state = some r)
    (ok : ReferenceOK p r) (final : answer rule p x s why = .control true k)
    (joined : Joined p y t) (order : Chain p y t x r ∨ Chain p x r y t) : ¬ InEpoch t s := by
  have flag := answer_final_undeliverable rule p x s why k final
  have mode : p.increasing = true → p.strict = true := by
    intro inc
    cases why <;> simp [undeliverable,ref,inc] at flag
    all_goals grind
  exact fun tag => undeliverable_excludes p x r s why ref ok flag
    (range_covers p x y r t s mode joined tag order)

/-- No tag delivered in an earlier or later reachable epoch can receive a final answer. -/
theorem final_never_delivered (p : Policy) (x y : Slot) (r t : Reference) (s : Stamp)
    (why : Cause) (k : Nat) (ref : reference x.state = some r)
    (ok : ReferenceOK p r) (final : answer undeliverable p x s why = .control true k)
    (joined : Joined p y t) (order : Chain p y t x r ∨ Chain p x r y t) : ¬ InEpoch t s :=
  final_never_delivered_of undeliverable p x y r t s why k ref ok final joined order

/-- Posting for one receiving route leaves every other route's store unchanged, even when both
plans share one key projection. A response key omits service identity, so two services share it
only when method and every remaining key field, locality included, agree. -/
theorem post_to_isolated (l : Ledger) (p q : Plan) (d : Charge) (other : q ≠ p) :
    postTo l p d q = l q := by
  unfold postTo
  split <;> simp [other]

/-- A debit derived from the tied plan increments exactly that plan's bin. -/
theorem post_to_tied (l : Ledger) (p : Plan) (why : Failure) :
    postTo l p (debit p.key why) p p.key (counterFor why) =
      sat (l p p.key (counterFor why) + 1) := by
  simp [postTo, post, debit]

/-- A charge that names another key cannot be posted into this plan's store. -/
theorem post_to_foreign (l : Ledger) (p : Plan) (d : Charge) (foreign : d.route ≠ p.key) :
    postTo l p d = l := by
  simp [postTo, foreign]

/-- Under the premise `p.key = q.key` (same kind, method, sink and locality), posting both
plans' debits into one key-indexed `Counters` merges them into the same bin. Keys that differ in
any field, locality included, never merge; the plan-indexed `Ledger` isolates even equal keys. -/
theorem shared_key_merges (counts : Counters) (p q : Plan) (same : p.key = q.key)
    (small : counts p.key .membership + 2 < 2^32 - 1) :
    post (post counts (debit p.key .membership)) (debit q.key .membership) p.key .membership =
      counts p.key .membership + 2 := by
  rw [same] at small ⊢
  have fits : counts q.key .membership + 1 ≤ 4294967295 := by omega
  simp [post, debit, counterFor, returnOwner, sat]
  rw [Nat.min_eq_left fits, Nat.min_eq_left (by omega)]

/-- Reposting an already-debited frame identity into `ChargeHistory` is a no-op,
preventing double-counting of one refused frame. -/
theorem post_once_idempotent (h : ChargeHistory) (frameId : Nat) (p : Plan) (d : Charge)
    (matchKey : d.route = p.key) :
    let h1 := postOnce h frameId p d
    postOnce h1 frameId p d = h1 := by
  by_cases hMem : frameId ∈ h.chargedFrames
  · simp [postOnce, hMem]
  · cases ok : d.unitEligible <;> simp [postOnce, hMem, matchKey, ok]

/-- A charge that is not a single-frame debit (a cause not charged to the
frame, a bin other than `counterFor` of its cause, or a count other than `1`) is refused before
the frame is recorded and leaves the history unchanged. -/
theorem postOnce_rejects_ineligible (h : ChargeHistory) (frameId : Nat) (p : Plan) (d : Charge)
    (bad : d.unitEligible = false) : postOnce h frameId p d = h := by
  simp [postOnce, bad]

/-- A failed deadline-clock read is call expiry, never a frame debit: whatever bin or count it
names, `postOnce` refuses it. -/
theorem postOnce_clock_failure_refused (h : ChargeHistory) (frameId : Nat) (p : Plan)
    (k : RouteKey) (bin : Counter) (n : Nat) (o : Owner) :
    postOnce h frameId p ⟨k, .clockFailure, bin, n, o⟩ = h :=
  postOnce_rejects_ineligible h frameId p _ (by simp [Charge.unitEligible, Failure.chargesFrame])

/-- (`req~wire-e2e-data-id-undeclared-source-counted-once~1`,
`req~wire-e2e-data-id-undeclared-source-counted-on-route~1`): an unseen frame with an eligible
unit charge naming the tied plan's key records the frame and adds one saturating increment to
the designated bin of that plan only; every other bin and every other plan is unchanged. -/
theorem postOnce_unit_eligible (h : ChargeHistory) (frameId : Nat) (p : Plan) (d : Charge)
    (fresh : frameId ∉ h.chargedFrames) (matchKey : d.route = p.key)
    (ok : d.unitEligible = true) :
    let h1 := postOnce h frameId p d
    h1.ledger p p.key d.counter = sat (h.ledger p p.key d.counter + 1) ∧
    h1.chargedFrames = frameId :: h.chargedFrames ∧
    (∀ k bin, ¬(k = p.key ∧ bin = d.counter) → h1.ledger p k bin = h.ledger p k bin) ∧
    (∀ q, q ≠ p → h1.ledger q = h.ledger q) := by
  have unit : d.count = 1 := by
    simp only [Charge.unitEligible, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [postOnce, fresh, matchKey, ok, postTo, post, unit]
  · simp [postOnce, fresh, matchKey, ok]
  · intro k bin other
    have skip : ¬(k = d.route ∧ bin = d.counter) := by rw [matchKey]; exact other
    simp [postOnce, fresh, matchKey, ok, postTo]
    simp [post, skip]
  · intro q ne
    simp [postOnce, fresh, matchKey, ok, postTo, ne]

/-- With headroom below the 32-bit ceiling, an eligible post adds exactly one. -/
theorem postOnce_unit_headroom (h : ChargeHistory) (frameId : Nat) (p : Plan) (d : Charge)
    (fresh : frameId ∉ h.chargedFrames) (matchKey : d.route = p.key)
    (ok : d.unitEligible = true) (room : h.ledger p p.key d.counter < 2^32 - 1) :
    (postOnce h frameId p d).ledger p p.key d.counter = h.ledger p p.key d.counter + 1 := by
  rw [(postOnce_unit_eligible h frameId p d fresh matchKey ok).1, sat]
  omega

/-- A refused ineligible attempt does not consume the frame: a later eligible charge for the
same frame is judged as if the invalid attempt had never happened. -/
theorem postOnce_correction_after_invalid (h : ChargeHistory) (frameId : Nat) (p : Plan)
    (bad good : Charge) (invalid : bad.unitEligible = false) :
    postOnce (postOnce h frameId p bad) frameId p good = postOnce h frameId p good := by
  rw [postOnce_rejects_ineligible h frameId p bad invalid]

/-- The time judgements are separate: at wall 20 with call deadline 30 and matched TTL
15, a response created at 3 is aged while one created at 17 is on time; an unreadable clock, wall
31 and a missed operation bound are three further, distinct verdicts. -/
theorem verdicts_distinct :
    timeVerdict 30 ⟨some 20, some 3, some 15, true⟩ = .responseAged ∧
    timeVerdict 30 ⟨some 20, some 17, some 15, true⟩ = .onTime ∧
    timeVerdict 30 ⟨none, some 17, some 15, true⟩ = .clockFailed ∧
    timeVerdict 30 ⟨some 31, some 17, some 15, true⟩ = .callExpired ∧
    timeVerdict 30 ⟨some 20, none, none, false⟩ = .operationExpired := by decide

/-- A frame-only refusal (aged response, missed operation bound, or any other refusal
that does not end the call) at a timely readable instant (`t ≤ D`) keeps the call pending and
releases the claim. -/
theorem frame_only_pending {α : Type} (c : Client) (now : Option Nat) (token : Claim c)
    (why : Failure) (keeps : why.endsCall = false)
    (timely : now.any (fun t => t ≤ c.deadline) = true) :
    let u := step (α := α) c now (.arrival token (.error why))
    u.call.openCall = c.openCall ∧ u.call.claimed = false ∧ u.timeout = none ∧
      u.call.last = some why := by
  cases why <;> simp_all [step, refuse, claimed, Failure.endsCall]

/-- A frame-only refusal delivered with a reading strictly after `D` is
recorded and expires the call at that instant; the refusal cannot keep it open. -/
theorem late_frame_refusal_expires {α : Type} (c : Client) (t : Nat) (token : Claim c)
    (why : Failure) (keeps : why.endsCall = false) (late : c.deadline < t) :
    let u := step (α := α) c (some t) (.arrival token (.error why))
    u.call.openCall = false ∧ u.call.claimed = false ∧ u.call.last = some why ∧
      u.timeout = some (timeoutName (refuse token why)) := by
  have nl : ¬ t ≤ c.deadline := Nat.not_le.mpr late
  cases why <;> simp [Failure.endsCall] at keeps <;> simp [step, refuse, claimed, nl]

/-- A frame-only refusal delivered with a failed wall read (`now = none`) is
recorded and expires the call; it is never a pending frame refusal. -/
theorem unreadable_frame_refusal_expires {α : Type} (c : Client) (token : Claim c)
    (why : Failure) (keeps : why.endsCall = false) :
    let u := step (α := α) c none (.arrival token (.error why))
    u.call.openCall = false ∧ u.call.claimed = false ∧ u.call.last = some why ∧
      u.timeout = some (timeoutName (refuse token why)) := by
  cases why <;> simp [Failure.endsCall] at keeps <;> simp [step, refuse, claimed]

/-- Every refusal of a tied arrival, whatever its cause, leaves the call
closed whenever the instant's reading is late or unreadable. -/
theorem untimely_refusal_closes {α : Type} (c : Client) (now : Option Nat) (token : Claim c)
    (why : Failure) (untimely : now.any (fun t => t ≤ c.deadline) = false) :
    (step (α := α) c now (.arrival token (.error why))).call.openCall = false := by
  cases why <;> simp_all [step, refuse, claimed]

/-- Boundary pair: at `t = D` the frame-only refusal keeps the call pending
with the refusal recorded; at `t = D + 1` the same refusal expires it. -/
theorem frame_refusal_deadline_boundary {α : Type} (c : Client) (token : Claim c)
    (why : Failure) (keeps : why.endsCall = false) :
    (step (α := α) c (some c.deadline) (.arrival token (.error why))).call.openCall =
        c.openCall ∧
      (step (α := α) c (some (c.deadline + 1)) (.arrival token (.error why))).call.openCall =
        false := by
  refine ⟨(frame_only_pending c (some c.deadline) token why keeps (by simp)).1,
    (late_frame_refusal_expires c (c.deadline + 1) token why keeps (Nat.lt_succ_self _)).1⟩

/-- A failed wall-clock read ends the call as expired. It is call expiry with no frame debit
(`chargesFrame` is `false`), whereas the call-deadline refusal `ttl` is charged to the frame. -/
theorem clock_failure_ends {α : Type} (c : Client) (now : Option Nat) (token : Claim c) :
    (step (α := α) c now (.arrival token (.error .clockFailure))).call.openCall = false ∧
      Failure.chargesFrame .clockFailure = false ∧ Failure.chargesFrame .ttl = true := by
  simp [step, Failure.chargesFrame]

/-- Acceptance is judged at the completion instant: a successful decision closes the
call only at `t ≤ D`; at `t > D` the call expires instead. -/
theorem completion_checked {α : Type} (c : Client) (t : Nat) (token : Claim c) (o : Outcome α)
    (late : c.deadline < t) :
    (step c (some t) (.arrival token (.ok o))).timeout =
      some (timeoutName {c with claimed := false})
    := by
  simp [step, Nat.not_le.mpr late]

/-- The neutral rule never classes an answer as final. -/
theorem advisory_only_never_final (p : Policy) (x : Slot) (s : Stamp) (why : Cause) (k : Nat) :
    answer advisoryOnly p x s why ≠ .control true k := by
  unfold answer advisoryOnly
  split
  · simp
  · split <;> simp

/-- An idle observation at exactly `t = D` commits nothing. -/
theorem timer_at_deadline_pending (c : Client) :
    step (α := Unit) c (some c.deadline) .timer = {call := c} := by
  simp [step]

/-- The first idle decision strictly after `D` ends a pending call. -/
theorem timer_after_deadline_ends (c : Client) (t : Nat) (late : c.deadline < t)
    (live : c.openCall = true) :
    (step (α := Unit) c (some t) .timer).call.openCall = false := by
  simp [step, live, late]

/-- A tied CRC refusal is recorded on the tenure, so with no admitted advisory and
no later refusal, expiry names that wire refusal. -/
theorem tied_crc_named {c : Client} (token : Claim c) (noAdvice : c.advisory = none) :
    timeoutName (refuse token (.wire .corrupt)) = .refusal (.wire .corrupt) := by
  simp [timeoutName, refuse, claimed, noAdvice]

/-- Neither a failed tie nor a tied CRC refusal establishes advisory history. -/
theorem crc_no_advisory {c : Client} (token : Claim c) :
    (refuse token (.wire .corrupt)).advisory = c.advisory := by
  simp [refuse, claimed]

/-- Only absence defaults the effective outer status to zero. -/
theorem absent_status_zero (p : Packet) (h : p.status = none) : p.outer = 0 := by
  simp [Packet.outer, h]

/-- A present raw outer status keeps its exact signed number. -/
theorem raw_status_kept (p : Packet) (n : Int32) (h : p.status = some n) :
    p.outer = n.toInt := by
  simp [Packet.outer, h]

/-- An effective outer status outside the protected domain (`17`, `65536` or any
negative value) never matches a protected status in `0` through `16`. -/
theorem unrecognized_status_refused (call : Call) (bs : Bytes)
    (id : field bs 24 4 = call.clientID) (inc : (stamp bs).incarnation = call.sent.incarnation)
    (ctr : (stamp bs).counter = call.sent.counter) (inDomain : field bs 30 2 ≤ 16)
    (outside : call.commstatus < 0 ∨ 16 < call.commstatus) :
    checkEcho call bs = some .outerStatus := by
  have differ : (field bs 30 2 : Int) ≠ call.commstatus := by omega
  simp [checkEcho, id, inc, ctr, differ]

/-- A failed wall-clock read (`now = none`) on a pending call expires it
(`req~wire-native-deadline-acceptance-events~4`, `req~wire-native-clock-failure-fail-closed~1`). -/
theorem timer_clock_failure_expires (c : Client) (live : c.openCall = true) :
    let u := step (α := Unit) c none .timer
    u.call.openCall = false ∧ u.timeout = some (timeoutName c) := by
  simp [step, live, timeoutName]

/-- Once a call has committed (`openCall = false`), no subsequent timer delivery or failed
clock read changes the committed state or emits a duplicate timeout
(`req~wire-native-deadline-acceptance-events~4`). -/
theorem closed_committed_immutable (c : Client) (now : Option Nat) (closed : c.openCall = false) :
    step (α := Unit) c now .timer = {call := c} := by
  simp [step, closed]

/-- (`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`):
A provisional arrival claim never delays expiry. Caller-signalled expiry strictly after
`D` revokes the claim and closes the call once, naming the same timeout as an unclaimed call. -/
theorem expire_revokes_provisional_claim (c : Client) (t : Nat) (late : c.deadline < t)
    (live : c.openCall = true) :
    let u := expire c t
    u.call.openCall = false ∧ u.call.claimed = false ∧ u.timeout = some (timeoutName c) := by
  simp [expire, step, live, late, timeoutName]

/-- A failed required wall-clock read expires a pending call even while an arrival holds a
provisional claim, and revokes that claim. -/
theorem timer_clock_failure_revokes_claim (c : Client) (live : c.openCall = true) :
    let u := step (α := Unit) c none .timer
    u.call.openCall = false ∧ u.call.claimed = false ∧ u.timeout = some (timeoutName c) := by
  simp [step, live, timeoutName]

/-- At exactly `t = D` the call stays pending, claimed or not. -/
theorem expire_at_deadline_keeps_claim (c : Client) : expire c c.deadline = {call := c} :=
  timer_at_deadline_pending c

/-- After expiry has closed a claimed call, a repeated expiry or failed read reports nothing. -/
theorem expire_claimed_once (c : Client) (t : Nat) (late : c.deadline < t)
    (live : c.openCall = true) (now : Option Nat) :
    (step (α := Unit) (expire c t).call now .timer).timeout = none := by
  rw [closed_committed_immutable _ now (expire_revokes_provisional_claim c t late live).1]

/-- The common gates hand a frame to its check exactly when membership, time and protection
all passed, and then return that check's own result. -/
theorem screen_eq_checked {α : Type} (plan : Plan) (sender : RawSource)
    (timed protectedID : Unit → Bool) (check : Unit → α) (r : α) :
    screen plan sender timed protectedID check = .checked r ↔
      member plan sender = true ∧ timed () = true ∧ protectedID () = true ∧ r = check () := by
  unfold screen
  cases member plan sender <;> cases timed () <;> cases protectedID () <;> simp [eq_comm]

/-! ## Shared private-grammar exclusivity of the deployment registry -/

/-- A valid deployment registry is privately consistent: the exclusivity check is part of the
one shared validity predicate consulted by both the native and the serialized setup. -/
theorem deployment_valid_consistent (d : Deployment) (ok : d.valid = true) :
    privateGrammarsConsistent d = true := by
  simp only [Deployment.valid, Bool.and_eq_true] at ok
  exact ok.2

/-- `req~wire-xcdr2-identifier-not-other-format~2`, `req~wire-serialized-identifier-originatable~1`:
in a valid deployment every inner, error or control grammar identifier is an originatable
private-use value and equals neither the native identifier nor any outer serialized identifier. -/
theorem deployment_private_exclusive (d : Deployment) (ok : d.valid = true) (g : Grammar)
    (hg : g ∈ deploymentGrammars d) :
    idClass g.encoding = .privateUse ∧
      d.native ≠ some g.encoding ∧ g.encoding ∉ d.serialized.map (·.1) := by
  have hcons := deployment_valid_consistent d ok
  unfold privateGrammarsConsistent at hcons
  have h := List.all_eq_true.mp hcons g (by simpa using hg)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- A conflicting private version cannot be assigned: in a valid deployment two grammars with one
identifier have the same grammar identity and version. -/
theorem deployment_private_version_unique (d : Deployment) (ok : d.valid = true)
    (g₁ g₂ : Grammar) (h₁ : g₁ ∈ deploymentGrammars d) (h₂ : g₂ ∈ deploymentGrammars d)
    (same : g₁.encoding = g₂.encoding) :
    g₁.grammar = g₂.grammar ∧ g₁.version = g₂.version := by
  have hcons := deployment_valid_consistent d ok
  unfold privateGrammarsConsistent at hcons
  have h := List.all_eq_true.mp hcons g₁ (by simpa using h₁)
  simp only [Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.2 g₂ (by simpa using h₂)
  simp only [decide_eq_true_eq] at h'
  have := h' same.symm
  exact ⟨this.1.symm, this.2.symm⟩

-- Inner and detail identifiers must be originatable private-use values.
-- Contract-defined `0`, registry `0x1234`, reserved `0xE001` and `0xFFFF`, and `65536` are refused.
#guard idClass 0 == .contract && idClass 0x1234 == .registry && idClass 0xe001 == .reserved &&
  idClass 0xffff == .reserved && idClass 0xf001 == .privateUse && idClass 65536 == .outOfRange
#guard [0, 0x1234, 0xe001, 0xffff, 65536].all fun i =>
  !(Deployment.valid ⟨none, [(0xf006, ⟨i, 3, 2, none, none⟩)]⟩) &&
  !(Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, some ⟨i, 2, 1⟩, none⟩)]⟩) &&
  !(Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, none, some ⟨i, 2, 1⟩⟩)]⟩)
#guard Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, some ⟨0xf002, 2, 1⟩, none⟩)]⟩

-- Native `0xF0E2` reused as the XCDR2 inner identifier under outer `0xF006`
-- fails the shared registry check; a consistent unrelated registry passes it.
private def p12Registry : Deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf0e2, 3, 2, none, none⟩)]⟩
private def unrelatedRegistry : Deployment := ⟨some 0xf0e2, [(0xf006, ⟨0xf001, 3, 2, none, none⟩)]⟩
#guard !p12Registry.valid
#guard unrelatedRegistry.valid
-- An error or control detail grammar reusing the native identifier is refused as well.
#guard !(Deployment.valid ⟨some 0xf0e2,
  [(0xf006, ⟨0xf001, 3, 2, some ⟨0xf0e2, 2, 1⟩, none⟩)]⟩)
#guard !(Deployment.valid ⟨some 0xf0e2,
  [(0xf006, ⟨0xf001, 3, 2, none, some ⟨0xf0e2, 2, 1⟩⟩)]⟩)
-- Two versions of one private identifier cannot both be assigned.
#guard !(Deployment.valid ⟨none,
  [(0xf006, ⟨0xf001, 3, 2, none, none⟩), (0xf007, ⟨0xf001, 3, 1, none, none⟩)]⟩)

/-! ## Executable verification checks (`req~wire-native-deadline-acceptance-events~4`) -/

private def sampleRpcKey : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def sampleRpcPlan : Plan := ⟨sampleRpcKey, [], .unconfigured⟩
private def sampleClient : Client :=
  { tenure := ⟨1, 7, 0⟩, plan := sampleRpcPlan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20 }

-- Idle observation at exact deadline `t = 20` commits nothing; first decision strictly after
-- `D` (`t = 21`) or a failed clock read (`none`) commits expiry.
#guard (step (α := Unit) sampleClient (some 20) .timer).call.openCall == true
#guard (step (α := Unit) sampleClient (some 20) .timer).timeout == none
#guard (step (α := Unit) sampleClient (some 21) .timer).call.openCall == false
#guard (step (α := Unit) sampleClient (some 21) .timer).timeout == some .deadline
#guard (step (α := Unit) sampleClient none .timer).call.openCall == false
#guard (step (α := Unit) sampleClient none .timer).timeout == some .deadline

-- Once committed, later timer deliveries and failed clock reads leave the outcome unchanged.
#guard (step (α := Unit) {sampleClient with openCall := false} (some 25) .timer).timeout == none
#guard (step (α := Unit) {sampleClient with openCall := false} none .timer).timeout == none

-- A provisional claim never delays expiry. At `D = 20` the claimed
-- call stays pending; at `21` or on a failed read it closes once, revoking the claim and
-- keeping the advisory name; a repeat after closure reports nothing.
private def claimedClient : Client := {sampleClient with claimed := true, advisory := some 4}
#guard (expire claimedClient 20).call.openCall && (expire claimedClient 20).call.claimed
#guard (expire claimedClient 20).timeout == none
#guard !(expire claimedClient 21).call.openCall && !(expire claimedClient 21).call.claimed
#guard (expire claimedClient 21).timeout == some (.advisory 4)
#guard (step (α := Unit) claimedClient none .timer).timeout == some (.advisory 4)
#guard !(step (α := Unit) claimedClient none .timer).call.claimed
#guard (expire (expire claimedClient 21).call 22).timeout == none
#guard (step (α := Unit) (expire claimedClient 21).call none .timer).timeout == none

-- The tied token of the pending sample call, refused for encoding with a late
-- reading (`21`) or a failed read, now closes the call with the refusal recorded, so a later
-- rolled-back reading of `20` can no longer correlate the tenure. At exactly `20` the same
-- refusal keeps the call pending.
#guard (correlate sampleClient sampleClient.tenure).any fun tok =>
  let late := step (α := Unit) sampleClient (some 21) (.arrival tok (.error .encoding))
  let blind := step (α := Unit) sampleClient none (.arrival tok (.error .encoding))
  let edge := step (α := Unit) sampleClient (some 20) (.arrival tok (.error .encoding))
  !late.call.openCall && late.call.last == some .encoding &&
    late.timeout == some (.refusal .encoding) &&
    !blind.call.openCall && blind.timeout == some (.refusal .encoding) &&
    edge.call.openCall && edge.timeout == none && edge.call.last == some .encoding &&
    (correlate late.call late.call.tenure).isNone && (correlate blind.call blind.call.tenure).isNone

-- `postOnce` posts only a single-frame debit (eligible cause, `counterFor`
-- bin, count 1). Rejection changes nothing and leaves the frame unrecorded, so a corrected
-- charge for the same frame then posts exactly once.
private def wh0 : ChargeHistory := {}
private def twoCount : Charge := {debit sampleRpcKey .ttl with count := 2}
private def wrongBin : Charge := {debit sampleRpcKey .ttl with counter := .membership}
private def clockCharge : Charge := ⟨sampleRpcKey, .clockFailure, .element .clockFailure, 1, .held⟩
#guard (debit sampleRpcKey .ttl).unitEligible
#guard !twoCount.unitEligible && !wrongBin.unitEligible && !clockCharge.unitEligible
#guard (postOnce wh0 9 sampleRpcPlan twoCount).chargedFrames == []
#guard (postOnce wh0 9 sampleRpcPlan twoCount).ledger sampleRpcPlan sampleRpcKey
  (.element .ttl) == 0
#guard (postOnce wh0 9 sampleRpcPlan wrongBin).ledger sampleRpcPlan sampleRpcKey .membership == 0
#guard (postOnce wh0 9 sampleRpcPlan clockCharge).chargedFrames == []
#guard (postOnce (postOnce wh0 9 sampleRpcPlan twoCount) 9 sampleRpcPlan (debit sampleRpcKey .ttl)
  ).ledger sampleRpcPlan sampleRpcKey (.element .ttl) == 1
#guard (postOnce (postOnce wh0 9 sampleRpcPlan (debit sampleRpcKey .ttl)) 9 sampleRpcPlan
  (debit sampleRpcKey .ttl)).ledger sampleRpcPlan sampleRpcKey (.element .ttl) == 1

/-! ## Finality controls (`req~wire-e2e-refusal-without-proof-advisory~1`) -/

private def b01Policy : Policy := ⟨.request, false, false, ⟨2, by decide, by decide⟩⟩
private def b01Stamp : Stamp := ⟨1, 1⟩
private def b01Slot : Slot := account {} b01Stamp (dispatch b01Policy .init b01Stamp)
private def alwaysFinal : FinalityRule := fun _ _ _ _ => true
-- The first dispatch delivers `(1,1)`; the repeat is a duplicate of a delivered tag.
#guard eligible b01Policy
#guard (dispatch b01Policy .init b01Stamp).refusal == none
#guard (dispatch b01Policy b01Slot.state b01Stamp).refusal == some .duplicate
#guard !undeliverable b01Policy b01Slot b01Stamp .duplicate
#guard answer advisoryOnly b01Policy b01Slot b01Stamp .duplicate == .control false 2
#guard answer undeliverable b01Policy b01Slot b01Stamp .duplicate == .control false 2
-- An unconstrained constant-true rule cannot make the delivered duplicate final.
#guard answer alwaysFinal b01Policy b01Slot b01Stamp .duplicate == .control false 2
#guard (toReply 1 2 b01Stamp (answer alwaysFinal b01Policy b01Slot b01Stamp .duplicate)).map
  Reply.result == some 3

/-! ## Exact cause versus shared counter (`req~wire-e2e-refusal-named~1`) -/

#guard (debit sampleRpcKey (.wire .corrupt)).cause != (debit sampleRpcKey .wrongCall).cause
#guard post (post (fun _ _ => 0) (debit sampleRpcKey (.wire .corrupt))) (debit sampleRpcKey
  .wrongCall) sampleRpcKey .e2e == 2
#guard post (post (fun _ _ => 0) (debit sampleRpcKey (.wire .corrupt))) (debit sampleRpcKey
  .wrongCall) sampleRpcKey .membership == 0

/-! ## Response key locality: equal method, different locality, separate totals -/

private def otherLocalityKey : RouteKey := ⟨.response, 1, none, .named "zone.example"⟩
#guard sampleRpcKey != otherLocalityKey
#guard post (fun _ _ => 0) (debit sampleRpcKey .membership) otherLocalityKey .membership == 0

/-! ## Explicit age evidence -/

-- Wall 99 with `D = 100`: removing the creation time or the matched TTL removes the evidence.
#guard Clocks.ageDecided ⟨some 99, some 90, some 20, true⟩
#guard !Clocks.ageDecided ⟨some 99, none, some 20, true⟩
#guard !Clocks.ageDecided ⟨some 99, some 90, none, true⟩
#guard Clocks.ageDecided ⟨some 99, none, some 0, true⟩
-- A positive matched TTL without a creation time fails closed.
#guard timeVerdict 100 ⟨some 99, none, some 20, true⟩ == .responseAged
#guard timeVerdict 100 ⟨some 99, none, some 0, true⟩ == .onTime
#guard timeVerdict 100 ⟨some 101, some 90, some 20, true⟩ == .callExpired


/-! ## A positive TTL without a creation time fails closed -/

/-- Within the call deadline, a positive matched TTL whose creation time is missing is refused as
`.responseAged`, never admitted as `.onTime` (`dsn~up-attributes-ttl-timeout~3`). -/
theorem timeVerdict_missing_created_fails_closed (d : Nat) (k : Clocks) (now ttl : Nat)
    (hw : k.wall = some now) (hd : now ≤ d) (ht : k.ttl = some ttl) (hp : 0 < ttl)
    (hc : k.created = none) : timeVerdict d k = .responseAged := by
  simp [timeVerdict, hw, ht, hc, hp, isWithinDeadline, hd]

/-- An `.onTime` verdict under a positive matched TTL always had a creation time. -/
theorem timeVerdict_onTime_has_creation (d : Nat) (k : Clocks) (ttl : Nat)
    (h : timeVerdict d k = .onTime) (ht : k.ttl = some ttl) (hp : 0 < ttl) :
    k.created.isSome = true := by
  cases hc : k.created with
  | some _ => rfl
  | none =>
    unfold timeVerdict at h
    split at h
    · cases h
    · rename_i now _
      by_cases hd : isWithinDeadline now d = true
      · simp [hd, ht, hc, hp] at h
      · simp [hd] at h

/-- Regression: the sample clocks (`ttl = 100`, no creation time) are refused, while an
explicit zero TTL still needs no creation time. -/
theorem h2_04a_missing_created_regression :
    timeVerdict 1000 { wall := some 500, created := none, ttl := some 100 } = .responseAged ∧
    timeVerdict 1000 { wall := some 500, created := none, ttl := some 0 } = .onTime := by
  decide

/-! ## The atomic arrival claim is threaded through the reply pipelines -/

/-- The claimed state publishes the reservation and keeps every other call field. -/
theorem claimed_publishes {c : Client} (token : Claim c) :
    (claimed token).claimed = true ∧ (claimed token).tenure = c.tenure ∧
      (claimed token).deadline = c.deadline ∧ (claimed token).plan = c.plan ∧
      (claimed token).openCall = true :=
  ⟨rfl, rfl, rfl, rfl, token.pending⟩

/-- While a claim is held, every concurrent correlation is refused. -/
theorem correlate_held_none {c : Client} (held : HeldClaim c) (t : Tenure) :
    correlate c t = none := by
  simp [correlate, held.busy]

/-- Acquisition succeeds exactly when correlation does. -/
theorem acquireClaim_isSome (c : Client) (t : Tenure) :
    (acquireClaim c t).isSome = (correlate c t).isSome := by
  simp [acquireClaim]

/-- An acquired claim is exclusive: on the returned claimed state every concurrent arrival is
refused by correlation and by acquisition. -/
theorem acquireClaim_exclusive (p : (c' : Client) × HeldClaim c') (t' : Tenure) :
    correlate p.1 t' = none ∧ acquireClaim p.1 t' = none := by
  have hc := correlate_held_none p.2 t'
  exact ⟨hc, by simp [acquireClaim, hc]⟩

/-- Acquisition returns exactly the claimed state of the correlation token. -/
theorem acquireClaim_eq {c : Client} {t : Tenure} {token : Claim c}
    (h : correlate c t = some token) :
    acquireClaim c t = some ⟨claimed token, token.held⟩ := by
  simp [acquireClaim, h]

/-- Committing the held claim on the claimed state is the one-step `step` on the free state:
the two-phase claim refines the serialized decision exactly. -/
theorem commitHeld_refines_step {α : Type} {c : Client} (token : Claim c) (now : Option Nat)
    (d : Except Failure (Outcome α)) :
    commitHeld (claimed token) now (.arrival token.held d) = step c now (.arrival token d) := by
  cases d with
  | error why => cases why <;> rfl
  | ok r => rfl

/-- Due-first commit of the held claim is the due-first arbitration of the free state. -/
theorem commitHeldDueFirst_refines {α : Type} {c : Client} (token : Claim c)
    (now : Option Nat) (d : Except Failure (Outcome α)) :
    commitHeldDueFirst (claimed token) now (.arrival token.held d) =
      if c.openCall && now.all (fun t => c.deadline < t) then step (α := Unit) c now .timer
      else step c now (.arrival token d) := by
  unfold commitHeldDueFirst
  by_cases hd : (c.openCall && now.all (fun t => c.deadline < t)) = true
  · have hd' : ((claimed token).openCall && now.all (fun t => (claimed token).deadline < t))
        = true := hd
    simp only [hd', hd, ↓reduceIte, commitHeld, step]
    rfl
  · have hd' : ¬ ((claimed token).openCall && now.all (fun t => (claimed token).deadline < t))
        = true := hd
    simp only [hd', hd, Bool.false_eq_true, ↓reduceIte]
    exact commitHeld_refines_step token now d

/-- Due-first commit of the held claim equals `stepDueFirst` on the free state. -/
theorem commitHeldDueFirst_eq_stepDueFirst {α : Type} {c : Client} (token : Claim c)
    (now : Option Nat) (d : Except Failure (Outcome α)) :
    commitHeldDueFirst (claimed token) now (.arrival token.held d) =
      stepDueFirst c now (.arrival token d) := by
  rw [commitHeldDueFirst_refines]
  rfl

/-- Every arrival commit releases the reservation, on refusal, advisory, terminal and expiry. -/
theorem commitHeld_arrival_releases {α : Type} {c : Client} (held : HeldClaim c)
    (now : Option Nat) (d : Except Failure (Outcome α)) :
    (commitHeld c now (.arrival held d)).call.claimed = false := by
  cases d with
  | error why =>
    cases why <;> simp only [commitHeld, HeldClaim.refuse] <;> split <;> rfl
  | ok r =>
    simp only [commitHeld]
    split
    · cases r <;> rfl
    · rfl

/-- Due-first arrival commit also releases the reservation on every path (including due timer). -/
theorem commitHeldDueFirst_arrival_releases {α : Type} {c : Client} (held : HeldClaim c)
    (now : Option Nat) (d : Except Failure (Outcome α)) :
    (commitHeldDueFirst c now (.arrival held d)).call.claimed = false := by
  unfold commitHeldDueFirst
  split
  · next hd =>
    cases now with
    | none =>
      simp only [Bool.and_eq_true] at hd
      simp [commitHeld, hd.1]
    | some t =>
      simp only [Bool.and_eq_true, Option.all_some, decide_eq_true_eq] at hd
      simp [commitHeld, hd.1, hd.2]
  · exact commitHeld_arrival_releases held now d

/-- When the open call is already past its deadline (`deadline < t`) or wall clock fails (`none`),
`stepDueFirst` commits timeout/clock-failure via `.timer` before processing any arrival,
leaving `last` untouched. -/
theorem stepDueFirst_due_preserves_last {α : Type} {c : Client} (token : Claim c)
    (now : Option Nat) (d : Except Failure (Outcome α))
    (hopen : c.openCall = true) (hdue : now.all (fun t => c.deadline < t) = true) :
    (stepDueFirst c now (.arrival token d)).call.last = c.last ∧
      (stepDueFirst c now (.arrival token d)).call.openCall = false := by
  simp only [stepDueFirst, hopen, hdue, Bool.and_self, ↓reduceIte]
  cases now with
  | none => simp [step, hopen]
  | some t =>
    simp only [Option.all_some, decide_eq_true_eq] at hdue
    simp [step, hopen, hdue]

/-- An expiring timer on the claimed state revokes the provisional claim and closes the call
once. -/
theorem commitHeld_timer_revokes (c : Client) (t : Nat) (live : c.openCall = true)
    (late : c.deadline < t) :
    (commitHeld (α := Unit) c (some t) .timer).call.claimed = false ∧
      (commitHeld (α := Unit) c (some t) .timer).call.openCall = false ∧
      (commitHeld (α := Unit) c (some t) .timer).timeout = some (timeoutName c) := by
  simp [commitHeld, live, late, timeoutName]

/-- A consumed claim cannot be re-validated: after the commit no held token for the returned
state exists, so a stale token never commits twice. -/
theorem check_after_commit_none {α : Type} {c : Client} (held : HeldClaim c)
    (now : Option Nat) (d : Except Failure (Outcome α)) (t : Tenure) :
    HeldClaim.check (commitHeld c now (.arrival held d)).call t = none := by
  have r := commitHeld_arrival_releases held now d
  simp [HeldClaim.check, r]

/-- Re-validation succeeds only on a pending, claimed state of the observed tenure. -/
theorem check_some {c : Client} {t : Tenure} {h : HeldClaim c} (ok : HeldClaim.check c t = some h) :
    c.claimed = true ∧ c.openCall = true ∧ t = c.tenure := by
  unfold HeldClaim.check at ok
  split at ok
  · rename_i hh
    exact ⟨hh.2.2.2.2, hh.2.2.2.1, hh.1⟩
  · cases ok

/-- Serial second arrival: after a terminal first commit the call is closed, so any later
arrival on the returned state is refused at the tie. -/
theorem commitHeld_terminal_second_refused {α : Type} {c : Client} (held : HeldClaim c)
    (now : Option Nat) (d : Except Failure (Outcome α))
    (closed : (commitHeld c now (.arrival held d)).call.openCall = false) (t : Tenure) :
    acquireClaim (commitHeld c now (.arrival held d)).call t = none ∧
      correlate (commitHeld c now (.arrival held d)).call t = none := by
  have hc : correlate (commitHeld c now (.arrival held d)).call t = none := by
    simp [correlate, closed]
  exact ⟨by simp [acquireClaim, hc], hc⟩

/-- A call-expiry arrival (`.ttl`) on the claimed state closes the call and releases the claim,
naming the timeout. -/
theorem commitHeld_ttl_closes {α : Type} {c : Client} (held : HeldClaim c) (now : Option Nat) :
    (commitHeld (α := α) c now (.arrival held (.error .ttl))).call.openCall = false ∧
      (commitHeld (α := α) c now (.arrival held (.error .ttl))).call.claimed = false := by
  simp [commitHeld]

/-- A failed clock read (`.clockFailure`) on the claimed state closes the call and releases the
claim, without a frame refusal record. -/
theorem commitHeld_clock_closes {α : Type} {c : Client} (held : HeldClaim c) (now : Option Nat) :
    (commitHeld (α := α) c now (.arrival held (.error .clockFailure))).call.openCall = false ∧
      (commitHeld (α := α) c now (.arrival held (.error .clockFailure))).call.last = c.last := by
  simp [commitHeld]

namespace W0DClaim


/-- Concrete regression: the first arrival acquires the claim; a second arrival racing on the
claimed state is refused, and after a terminal value the call is closed and refuses again. -/
theorem two_arrivals_regression :
    (acquireClaim sampleClient ⟨1, 7, 0⟩).isSome = true ∧
    ((acquireClaim sampleClient ⟨1, 7, 0⟩).bind fun p => acquireClaim p.1 ⟨1, 7, 0⟩).isNone = true ∧
    ((acquireClaim sampleClient ⟨1, 7, 0⟩).map fun p =>
      (commitHeld (α := Unit) p.1 (some 10) (.arrival p.2 (.ok (.value ())))).call.openCall) =
        some false := by
  decide

end W0DClaim

end UPProtocol.Wires.Rpc
