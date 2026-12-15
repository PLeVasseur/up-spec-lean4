import UPProtocol.Spec.Wires.Rpc
import UPProtocol.Thm.Wires.Slots

/-!
# Response admission, call tenure and server refusal classes

## Main definitions
`answer` classifies wire refusals. `correlate`, `step` and `postOnce` model live calls and
single-use frame accounting.

## Main theorems
`final_excludes_delivery` and `advisory_precedes` separate server and client decisions.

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
  · simp [postOnce, hMem, matchKey]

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
that does not end the call) keeps the call pending and releases the claim. -/
theorem frame_only_pending {α : Type} (c : Client) (now : Option Nat) (token : Claim c)
    (why : Failure) (keeps : why.endsCall = false) :
    let u := step (α := α) c now (.arrival token (.error why))
    u.call.openCall = c.openCall ∧ u.call.claimed = false ∧ u.timeout = none := by
  cases why <;> simp_all [step, refuse, claimed, Failure.endsCall]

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
    (live : c.openCall = true) (free : c.claimed = false) :
    (step (α := Unit) c (some t) .timer).call.openCall = false := by
  simp [step, live, free, late]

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

/-- A failed wall-clock read (`now = none`) on a pending unclaimed call expires it
(`req~wire-native-deadline-acceptance-events~4`, `req~wire-native-clock-failure-fail-closed~1`). -/
theorem timer_clock_failure_expires (c : Client) (live : c.openCall = true)
    (free : c.claimed = false) :
    let u := step (α := Unit) c none .timer
    u.call.openCall = false ∧ u.timeout = some (timeoutName c) := by
  simp [step, live, free]

/-- Once a call has committed (`openCall = false`), no subsequent timer delivery or failed
clock read changes the committed state or emits a duplicate timeout
(`req~wire-native-deadline-acceptance-events~4`). -/
theorem closed_committed_immutable (c : Client) (now : Option Nat) (closed : c.openCall = false) :
    step (α := Unit) c now .timer = {call := c} := by
  simp [step, closed]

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

-- CA-09:B12 / P38: inner and detail identifiers must be originatable private-use values.
-- Contract-defined `0`, registry `0x1234`, reserved `0xE001` and `0xFFFF`, and `65536` are refused.
#guard idClass 0 == .contract && idClass 0x1234 == .registry && idClass 0xe001 == .reserved &&
  idClass 0xffff == .reserved && idClass 0xf001 == .privateUse && idClass 65536 == .outOfRange
#guard [0, 0x1234, 0xe001, 0xffff, 65536].all fun i =>
  !(Deployment.valid ⟨none, [(0xf006, ⟨i, 3, 2, none, none⟩)]⟩) &&
  !(Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, some ⟨i, 2, 1⟩, none⟩)]⟩) &&
  !(Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, none, some ⟨i, 2, 1⟩⟩)]⟩)
#guard Deployment.valid ⟨none, [(0xf006, ⟨0xf001, 3, 2, some ⟨0xf002, 2, 1⟩, none⟩)]⟩

-- ODD-B-B10 / P12: native `0xF0E2` reused as the XCDR2 inner identifier under outer `0xF006`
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

/-! ## Finality controls (`req~wire-e2e-refusal-without-proof-advisory~1`, CA-09:B01 / P07) -/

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

/-! ## Exact cause versus shared counter (`req~wire-e2e-refusal-named~1`, CA-09:B15 / P48) -/

#guard (debit sampleRpcKey (.wire .corrupt)).cause != (debit sampleRpcKey .wrongCall).cause
#guard post (post (fun _ _ => 0) (debit sampleRpcKey (.wire .corrupt))) (debit sampleRpcKey
  .wrongCall) sampleRpcKey .e2e == 2
#guard post (post (fun _ _ => 0) (debit sampleRpcKey (.wire .corrupt))) (debit sampleRpcKey
  .wrongCall) sampleRpcKey .membership == 0

/-! ## Response key locality (CA-09:B13): equal method, different locality, separate totals -/

private def otherLocalityKey : RouteKey := ⟨.response, 1, none, .named "zone.example"⟩
#guard sampleRpcKey != otherLocalityKey
#guard post (fun _ _ => 0) (debit sampleRpcKey .membership) otherLocalityKey .membership == 0

/-! ## Explicit age evidence (CA-07:B14 prerequisite) -/

-- Wall 99 with `D = 100`: removing the creation time or the matched TTL removes the evidence.
#guard Clocks.ageDecided ⟨some 99, some 90, some 20, true⟩
#guard !Clocks.ageDecided ⟨some 99, none, some 20, true⟩
#guard !Clocks.ageDecided ⟨some 99, some 90, none, true⟩
#guard Clocks.ageDecided ⟨some 99, none, some 0, true⟩
#guard timeVerdict 100 ⟨some 99, none, some 20, true⟩ == .onTime
#guard timeVerdict 100 ⟨some 101, some 90, some 20, true⟩ == .callExpired

end UPProtocol.Wires.Rpc
