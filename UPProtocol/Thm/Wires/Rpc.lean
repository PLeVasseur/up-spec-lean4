import UPProtocol.Spec.Wires.Rpc
import UPProtocol.Thm.Wires.Slots

/-!
# Response admission, call tenure and server refusal classes

## Main definitions
answer implements the Rust finality specialization. correlate and step model live calls.

## Main theorems
final_excludes_delivery and advisory_precedes separate server and client decisions.

## up-spec References
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc
  (req~wire-e2e-data-id-undeclared-source-response-membership-after-tenure-tie~1)
* safety/requirements/up-rust/up-l1/wires/e2e/server-refusal-answers.adoc
  (req~ssr-e2e-final-advisory-class~1)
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

/-- A later refusal never masks the last advisory at logical TTL. -/
theorem advisory_precedes {c : Client} (token : Claim c) (k : Nat)
    (got : c.advisory = some k) (why : Failure) :
    (expire (refuse token why) c.deadline).timeout = some (.advisory k) := by
  simp [expire, step, timeoutName, refuse, claimed, token.pending, got]

/-- A deferred owner remains charged until its actual return, with one route debit. -/
theorem return_credit (k : RouteKey) :
    debit k .membership = ⟨k,.membership,.membership,1,.deferred⟩ ∧
    returnOwner .deferred true = .returned ∧
    returnOwner .returned false = .returned := by exact ⟨rfl,rfl,rfl⟩

/-- A failed raw membership check excludes even the time gate, for arbitrary continuations. -/
theorem stops_at_membership {α : Type} (p : Plan) (s : RawSource) (t id : Unit → Bool)
    (k : Unit → α) (h : member p s = false) :
    (screen p s t id k).trace = [.membership] := by simp [screen,h,Screen.trace]

/-- A debit changes the designated route total by one up to saturation, and no other. -/
theorem one_route (k q : RouteKey) (why : Failure) (counts : Counters) (bin : Counter) :
    post counts (debit k why) k (counterFor why) = sat (counts k (counterFor why) + 1) ∧
      (q ≠ k ∨ bin ≠ counterFor why → post counts (debit k why) q bin = counts q bin) := by
  simp [post,debit]
  grind

/-- Echo and status checks follow the order in req~ssr-e2e-client-refusal-named~1. -/
theorem echo_success (call : Call) (bs : Bytes) :
    checkEcho call bs = none ↔ echoes call bs = true := by
  simp [checkEcho,echoes]
  cases call
  cases stamp bs
  simp
  grind [Stamp]

/-- Exactly one transfer with a dedicated unprotected bin, never an E2E debit. -/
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

/-- A final answer excludes the tag from both prior and future delivery ranges. -/
theorem final_excludes_delivery (p : Policy) (x : Slot) (r : Reference) (s : Stamp)
    (why : Cause) (k : Nat) (ref : reference x.state = some r)
    (ok : ReferenceOK p r) (final : answer p x s why = .control true k) :
    ¬DeliveryRange p x r s := by
  have valid := ok.retired
  have newest := ok.strict
  have flag : finalCase p x s why = true := by
    unfold answer at final
    split at final
    · contradiction
    split at final
    · contradiction
    · contradiction
    · exact (Answer.control.inj final).1
  unfold DeliveryRange StrictPast
  cases why <;> simp [finalCase, ref] at flag
  all_goals
    simp only [Option.any_eq_true_iff_get, Option.all_eq_true_iff_get] at flag
    grind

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

/-- No tag delivered in an earlier or later reachable epoch can receive a final answer. -/
theorem final_never_delivered (p : Policy) (x y : Slot) (r t : Reference) (s : Stamp)
    (why : Cause) (k : Nat) (ref : reference x.state = some r)
    (ok : ReferenceOK p r) (final : answer p x s why = .control true k)
    (joined : Joined p y t) (order : Chain p y t x r ∨ Chain p x r y t) : ¬ InEpoch t s := by
  have mode : p.increasing = true → p.strict = true := by
    intro inc
    cases why <;> simp [answer,refusalKind] at final <;> simp [finalCase,ref,inc] at final
    all_goals grind
  exact fun tag => final_excludes_delivery p x r s why k ref ok final
    (range_covers p x y r t s mode joined tag order)

end UPProtocol.Wires.Rpc
