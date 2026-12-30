import UPProtocol.Spec.Wires.Slots
import UPProtocol.Thm.Wires.Epoch
import UPProtocol.Thm.Wires.Identity

/-!
# One fixed sender table and serialized receive order

## Main definitions
acquire, commit and receive model try-lock contention and one committed transition.

## Main theorems
contention_preserves and epoch_replay distinguish acquisition from counter judgment.

## up-spec References
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-first-frame-delivered~2)
* up-l1/wires/e2e/incarnations-and-resync.adoc (req~wire-e2e-run-adopted~2)
* up-l1/wires/e2e/replay-window.adoc (req~wire-e2e-replay-window~1)
* The neutral `Cumulative` never-arrived figure keeps its floor and both sticky indications
  under any optional ceiling (`cumulative_fold_monotone`); a deploying profile supplies the
  ceiling and its own requirement citations.
-/

namespace UPProtocol.Wires.Replay

open E2E

/-- The selected cell is the only observable table change. -/
theorem put_other (t : Table) (i k : Nat) (x : Slot) (different : k ≠ i) :
    (put t i x).cells k = t.cells k := by simp [put, different]

/-- Contention preserves replay and marks any missing evidence. -/
theorem contention_preserves (t : Table) (i : Nat) (s : Stamp)
    (busy : (t.cells i).held.isSome = true) :
    transact t i s =
      ⟨put t i (contend (t.cells i) s),
        .contended⟩ := by simp [transact, acquire, busy]

/-- A winning attempt consumes its own exact stamp and releases the lock on every result. -/
theorem linearized (t : Table) (i : Nat) (s : Stamp) (free : (t.cells i).held = none) :
    transact t i s =
      let j := dispatch (t.policy i) (t.cells i).state s
      ⟨put t i (account (t.cells i) s j), .committed j⟩ := by
  simp [transact, acquire, free, commit, put, account, observe]
  congr
  funext k
  split <;> simp_all

/-- No committed stamp can be committed twice. -/
theorem commit_once (t : Table) (i : Nat) (r : Receipt) (ok : commit t i = some r) :
    commit r.table i = none := by
  cases h : (t.cells i).held with
  | none => simp [commit, h] at ok
  | some s =>
    simp [commit, h] at ok
    subst r
    simp [commit, put, account]

/-- Missing source beats expiry, storage and lock effects. -/
theorem source_precedes (t : Table) (a : Arrival) (h : member t.plan a.sender = false) :
    receive t a = ⟨t,.membership⟩ := by
  simp [receive, preflight, h]
  rfl

/-- Successful serialized preflight selects exactly the declared, recomputed sender slot. -/
theorem selected_slot (t : Table) (a : Arrival) (i : Nat)
    (h : preflight t a = .ok i) :
    ∃ ids, configureRoute t.plan = some ids ∧ ids.Nodup ∧ i ∈ ids ∧
      deriveID t.plan.key a.sender = some i ∧ field a.payload 0 4 = i ∧
      onRoute t.plan.key (t.policy i).route = true ∧ eligible (t.policy i) = true := by
  unfold preflight at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  cases hb : bindSource t.plan a.sender with
  | setup | undeclaredSource | invalidMetadata => rw [hb] at h; contradiction
  | bound n =>
    rw [hb] at h
    simp only at h
    cases check : verifySerialized (incoming t.plan.key) n a.payload with
    | some why => rw [check] at h; contradiction
    | none =>
      rw [check] at h
      simp only at h
      split at h
      · contradiction
      rename_i policy
      cases h
      unfold verifySerialized at check
      split at check
      · obtain ⟨_,id,config,mem,distinct⟩ := bound_id _ _ _ _ hb check
        have eq := ((numerical_sound _ _).mp check).2
        rw [eq] at mem id
        simp at policy
        exact ⟨_, config, distinct, mem, id, eq, policy.2, policy.1⟩
      · contradiction

/-- Equal policies on declared IDs suffice. Arbitrary defaults elsewhere cannot change
even the cause selected for corrupt, undeclared or mismatched incoming frames. -/
theorem outside_policy_irrelevant (t : Table) (a : Arrival) (q : Nat → Policy)
    (same : ∀ ids, configureRoute t.plan = some ids → ∀ i ∈ ids, q i = t.policy i) :
    preflight {t with policy := q} a = preflight t a := by
  unfold preflight
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  cases hb : bindSource t.plan a.sender with
  | setup | undeclaredSource | invalidMetadata => rfl
  | bound n =>
    cases check : verifySerialized (incoming t.plan.key) n a.payload with
    | some why => simp [check]
    | none =>
      have numerical : classifyID n (field a.payload 0 4) = none := by
        unfold verifySerialized at check
        split at check
        · exact check
        · contradiction
      obtain ⟨_,_,config,mem,_⟩ := bound_id _ _ _ _ hb numerical
      rw [((numerical_sound _ _).mp numerical).2] at mem
      simp [check,same _ config _ mem]

/-- Independent window outcome including every refusal, lost delta and late-topic write. -/
def windowRule (p : Policy) (r : Reference) (o : Option Run) (c : Nat) : Result :=
  let w := r.window
  let refuse := fun why => Result.mk (retain r o) (some why) .ordinary 0 false
  if w.high < c then
    let d := c - w.high
    { next := .synced {r with window := slide w c}
      lost := evicted w d + (d - 64), gap := decide (1 < d) }
  else if c < w.floor then refuse .belowFloor
  else if 64 ≤ w.high - c then refuse .outOfWindow
  else if bit w (w.high - c) then refuse .duplicate
  else
    let updated := {r with window := mark w c}
    if p.route = .topic then {next := retain updated o, refusal := some .lateTopic}
    else {next := .synced updated}

/-- Explicit candidate rules count only record highs and adopt exactly at the threshold. -/
def candidateRule (p : Policy) (r : Reference) (o : Option Run) (s : Stamp) : Result :=
  let pendingRun := fun u => Result.mk (.resyncing r u) (some .stale) .ordinary 0 false
  let fresh := pendingRun ⟨s.incarnation,0,s.counter⟩
  match o with
  | none => fresh
  | some u =>
    if s.incarnation ≠ u.candidate then fresh
    else if s.counter ≤ u.last then pendingRun u
    else if u.count + 1 = p.limit.value then
      { next := .synced {r with incarnation := s.incarnation, window := start s.counter}
        event := .resync, lost := evicted r.window 64 }
    else pendingRun ⟨u.candidate,u.count+1,s.counter⟩

/-- Reference rule separates window updates, restart, policy blocking and candidate growth. -/
def refRule (p : Policy) (r : Reference) (o : Option Run) (s : Stamp) : Result :=
  match classify p r s.incarnation with
  | .current => windowRule p r o s.counter
  | .newer =>
    { next := .synced ⟨s.incarnation,start s.counter,s.incarnation,some r.incarnation⟩
      event := .restart, lost := evicted r.window 64 }
  | .blocked reason => {next := retain r o, refusal := some reason}
  | .candidate => candidateRule p r o s

/-- The reference dispatcher refines each independent state and diagnostic branch. -/
theorem against_rule (p : Policy) (r : Reference) (o : Option Run) (s : Stamp) :
    against p r o s = refRule p r o s := by
  unfold against refRule
  cases classify p r s.incarnation with
  | current =>
    simp only [windowRule, judge]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split <;> rfl
  | candidate => cases o <;> rfl
  | _ => rfl

/-- First acceptance initializes floor and high together, including a nonzero counter. -/
def slotRule (p : Policy) (st : State) (s : Stamp) : Result :=
  match st with
  | .init => {next := .synced ⟨s.incarnation,start s.counter,s.incarnation,none⟩, event := .join}
  | .synced r => refRule p r none s
  | .resyncing r u => refRule p r (some u) s

/-- Byte-driven refinement includes the exact cell update on success, refusal and contention. -/
theorem receive_rule (t : Table) (a : Arrival) :
    receive t a = match preflight t a with
    | .error why => ⟨t,why⟩
    | .ok i =>
      let x := t.cells i
      if x.held.isSome then
        ⟨put t i (contend x (stamp a.payload)), .contended⟩
      else
        let s := stamp a.payload
        let j := slotRule (t.policy i) x.state s
        ⟨put t i (account x s j), .committed j⟩ := by
  unfold receive
  cases preflight t a with
  | error => rfl
  | ok i =>
    cases free : (t.cells i).held with
    | some s => simp [contention_preserves t i _ (by simp [free]), free]
    | none =>
      have rule (p : Policy) (st : State) (s : Stamp) : dispatch p st s = slotRule p st s := by
        cases st with
        | init => rfl
        | _ => exact against_rule _ _ _ _
      simp [linearized _ _ _ free, free, rule]

/-- Control for `req~wire-e2e-first-frame-delivered~2` (`frame-checks-and-refusals.adoc`): first
delivery is ordered by successful acquisition of the unset sender slot's try-lock, not physical
arrival or Stage 1–3 completion order. A later winner holding the lock causes a checked contender
to be refused as `.contended` without joining or disturbing the winner. -/
theorem initial_race (t : Table) (i : Nat) (a b : Stamp)
    (free : (t.cells i).held = none) (empty : (t.cells i).state = .init) :
    let locked := (acquire t i b).table
    (transact locked i a).stage = .contended ∧
      ((transact locked i a).table.cells i).state = .init ∧
      ((transact locked i a).table.cells i).held = some b := by
  simp [transact, acquire, put, free, empty, contend]

/-- Conditional first delivery is in slot order, after preflight and a successful lock. -/
theorem first_winner (t : Table) (a : Arrival) (i : Nat) (ok : preflight t a = .ok i)
    (free : (t.cells i).held = none) (empty : (t.cells i).state = .init) :
    (receive t a).stage = .committed (slotRule (t.policy i) .init (stamp a.payload)) := by
  simp [receive_rule, ok, free, empty]

/-- The losing arrival leaves the winner's own join intact, through actual commit. -/
theorem race_join (t : Table) (i : Nat) (a b : Stamp) (free : (t.cells i).held = none)
    (empty : (t.cells i).state = .init) :
    let locked := (acquire t i b).table
    let loser := transact locked i a
    loser.stage = .contended ∧
      (commit loser.table i).bind (fun r => (r.table.cells i).figures.join) = some b := by
  simp [acquire,transact,put,free,empty,contend,commit,dispatch,account,observe]

/-- Commit the checked byte stamps of an uninterrupted reference stream in acquisition order. -/
def epochCounters (frames : List Arrival) : List Nat :=
  frames.map (fun a => (stamp a.payload).counter)

/-- Prior verified deliveries cannot recur in any byte-driven history in that epoch. -/
theorem epoch_replay (p : Policy) (r : Reference) (a : Arrival) (frames : List Arrival)
    (ok : (judge p.route r.window (stamp a.payload).counter).refusal = none) :
    let c := (stamp a.payload).counter
    let w := history p.route (judge p.route r.window c).window (epochCounters frames)
    (judge p.route w c).refusal ≠ none :=
  zero_replay p.route r.window _ _ ok

/-- Judgment of the current incarnation has exactly the RW1 output, even during a run. -/
theorem current_step (p : Policy) (st : State) (r : Reference) (s : Stamp)
    (here : reference st = some r) (same : s.incarnation = r.incarnation) :
    let j := judge p.route r.window s.counter
    reference (dispatch p st s).next = some {r with window := j.window} ∧
    (dispatch p st s).refusal = j.refusal := by
  cases st with
  | init => contradiction
  | synced ref | resyncing ref _ =>
    cases here
    simp only [dispatch, against, classify, same, ite_true]
    split <;> exact ⟨rfl,trivial⟩

/-- Derived byte-driven transition at the selected slot. Refusals may still update its mask. -/
theorem current_commit (t : Table) (a : Arrival) (id : Nat) (r : Reference)
    (pass : preflight t a = .ok id) (free : (t.cells id).held = none)
    (here : reference (t.cells id).state = some r)
    (same : (stamp a.payload).incarnation = r.incarnation) :
    let j := judge (t.policy id).route r.window (stamp a.payload).counter
    let cell := ((receive t a).table.cells id)
    reference cell.state = some {r with window := j.window} ∧ cell.held = none ∧
    ∃ result, (receive t a).stage = .committed result ∧ result.refusal = j.refusal := by
  obtain ⟨window,verdict⟩ := current_step (t.policy id) _ _ _ here same
  simp only [receive,pass,linearized t id _ free,put,ite_true]
  exact ⟨window,rfl,_,rfl,verdict⟩

/-- Each step is a verified frame for this incarnation and uses the preceding committed table. -/
inductive SameEpoch (id inc : Nat) : Table → List Arrival → Table → Prop where
  /-- The empty history changes nothing. -/
  | stop (t : Table) : SameEpoch id inc t [] t
  /-- All frames are checked on the same keyed route in actual acquisition order. -/
  | step {t u : Table} {a : Arrival} {rest : List Arrival}
      (pass : preflight t a = .ok id) (same : (stamp a.payload).incarnation = inc)
      (more : SameEpoch id inc (receive t a).table rest u) : SameEpoch id inc t (a :: rest) u

/-- End-to-end history induction transports remembered arrivals through actual commits. -/
theorem remembered_commits (t u : Table) (id inc c : Nat) (r : Reference)
    (xs : List Arrival) (steps : SameEpoch id inc t xs u) (free : (t.cells id).held = none)
    (here : reference (t.cells id).state = some r) (same : inc = r.incarnation)
    (old : Remembered r.window c) :
    (u.cells id).held = none ∧ ∃ next, reference (u.cells id).state = some next ∧
      inc = next.incarnation ∧ Remembered next.window c := by
  induction steps generalizing r with
  | stop => exact ⟨free,r,here,same,old⟩
  | @step t u a rest pass eq _ ih =>
    obtain ⟨ref,unlocked,_⟩ := current_commit t a id r pass free here (eq.trans same)
    exact ih _ unlocked ref same (remembers_step _ _ _ _ old)

/-- A second verified copy cannot deliver after any checked history within this epoch. -/
theorem byte_replay (t u : Table) (id : Nat) (r : Reference) (a : Arrival) (xs : List Arrival)
    (first : preflight t a = .ok id) (free : (t.cells id).held = none)
    (here : reference (t.cells id).state = some r)
    (same : (stamp a.payload).incarnation = r.incarnation)
    (j : Result) (delivered : (receive t a).stage = .committed j) (ok : j.refusal = none)
    (steps : SameEpoch id r.incarnation (receive t a).table xs u)
    (again : preflight u a = .ok id) :
    ∃ out, (receive u a).stage = .committed out ∧ out.refusal ≠ none := by
  obtain ⟨updated,held,q,hq,verdict⟩ := current_commit t a id r first free here same
  rw [delivered] at hq
  cases hq
  have marked := delivery_marks _ _ _ (verdict.symm.trans ok)
  obtain ⟨unlocked,next,hnext,epoch,bound,seen⟩ :=
    remembered_commits _ _ _ _ _ _ _ steps held updated rfl marked
  obtain ⟨_,_,out,stage,outcome⟩ := current_commit u a id next again unlocked hnext
    (same.trans epoch)
  refine ⟨out,stage,?_⟩
  rw [outcome,judge,ite_eq_right (Nat.not_lt.mpr bound)]
  split
  · simp
  split
  · simp
  rw [ite_eq_left (seen (by omega))]
  simp

/-- Evidence cannot grow beyond the configured per-list budget. -/
def Bounded (e : Evidence) : Prop :=
  e.seen.Nodup ∧ e.seen.length ≤ e.budget ∧ e.uncertain.length ≤ e.budget

/-- A contended arrival leaves the distinct set unchanged and respects the marker budget. -/
theorem missed_bounded (e : Evidence) (s : Stamp) (ok : Bounded e) :
    Bounded (missed e s) := by
  unfold missed
  split
  · exact ok
  split
  · exact ⟨ok.1,ok.2.1,by simp; omega⟩
  · exact ok

/-- Committing never double-counts an arrival or exceeds either evidence bound. -/
theorem remember_bounded (e : Evidence) (s : Stamp) (ok : Bounded e) :
    Bounded (remember e s) := by
  unfold remember
  split
  · exact ok
  rename_i new
  have fits : Bounded {e with
      seen := (s :: e.seen).take e.budget
      uncertain := e.uncertain.erase s} :=
    ⟨List.Nodup.sublist (List.take_sublist _ _) (List.nodup_cons.mpr ⟨new,ok.1⟩),
      by simp; omega, Nat.le_trans List.length_erase_le ok.2.2⟩
  dsimp only
  split
  · exact missed_bounded _ _ fits
  · exact fits

/-- An already recorded stamp is idempotent even when the redundant copy loses the lock. -/
theorem redundant_copy (e : Evidence) (s : Stamp) (seen : s ∈ e.seen) :
    missed e s = e ∧ remember e s = e := by simp [missed,remember,seen]

/-- Any history budget or completeness flag leaves the state and verdict identical. -/
theorem evidence_independent (x : Slot) (s : Stamp) (p : Policy) (e : Evidence) :
    let step := fun y : Slot =>
      let j := dispatch p y.state s
      (j,(account y s j).state)
    step {x with evidence := e} = step x := rfl

/-- The cumulative floor respects the ceiling: with ceiling `c` it never exceeds `c`. -/
def Cumulative.Within (c : Option Nat) (x : Cumulative) : Prop := c.all (x.value ≤ ·) = true

/-- One contribution keeps the floor within the ceiling, never decreases it, and never clears
either sticky indication. -/
theorem cumulative_add_monotone (c : Option Nat) (x : Cumulative) (k : Count)
    (w : Cumulative.Within c x) :
    let y := x.add c k
    Cumulative.Within c y ∧ x.value ≤ y.value ∧
      (x.saturated = true → y.saturated = true) ∧ (x.incomplete = true → y.incomplete = true) := by
  cases c with
  | none => cases k <;> simp [Cumulative.add, Cumulative.Within, satAt]
  | some cap =>
    simp only [Cumulative.Within, Option.all_some, decide_eq_true_eq] at w
    cases k with
    | exact n =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact decide_eq_true (Nat.min_le_right _ _)
      · simp only [Cumulative.add, satAt]; omega
      · intro h; simp [Cumulative.add, h]
      · intro h; simp [Cumulative.add, h]
    | saturated => simp [Cumulative.add, Cumulative.Within, w]
    | unknown => simp [Cumulative.add, Cumulative.Within, w]

/-- An unknown contribution marks the figure incomplete and keeps its floor and saturation. -/
theorem cumulative_unknown_keeps_floor (c : Option Nat) (x : Cumulative) :
    x.add c .unknown = { x with incomplete := true } := rfl

/-- Over any sequence of contributions the floor never decreases and neither indication
clears. -/
theorem cumulative_fold_monotone (c : Option Nat) (x : Cumulative) (ks : List Count)
    (w : Cumulative.Within c x) :
    let y := ks.foldl (Cumulative.add c) x
    Cumulative.Within c y ∧ x.value ≤ y.value ∧
      (x.saturated = true → y.saturated = true) ∧ (x.incomplete = true → y.incomplete = true) := by
  induction ks generalizing x with
  | nil => exact ⟨w, Nat.le_refl _, id, id⟩
  | cons k ks ih =>
    obtain ⟨w1, l1, s1, i1⟩ := cumulative_add_monotone c x k w
    obtain ⟨w2, l2, s2, i2⟩ := ih (x.add c k) w1
    exact ⟨w2, Nat.le_trans l1 l2, fun h => s2 (s1 h), fun h => i2 (i1 h)⟩

/-- A later complete contribution cannot repair the published cumulative figure, nor lower or
lose its floor or saturation. -/
theorem sticky_unknown (x : Slot) (s : Stamp) (j : Result)
    (h : x.figures.cumulative.incomplete = true)
    (w : Cumulative.Within x.figures.ceiling x.figures.cumulative) :
    let y := (account x s j).figures.cumulative
    y.incomplete = true ∧ x.figures.cumulative.value ≤ y.value ∧
      (x.figures.cumulative.saturated = true → y.saturated = true) := by
  cases hj : j.event <;> simp only [account, observe, charge, hj] <;>
    first
    | exact ⟨h, Nat.le_refl _, id⟩
    | (obtain ⟨_, l, sa, i⟩ := cumulative_add_monotone x.figures.ceiling x.figures.cumulative
          (absent x.figures.ceiling x.evidence s) w
       exact ⟨i h, l, sa⟩)

/-- The last adoption's publication is independent of the cumulative figure: seeding any
cumulative value leaves the never-arrived publication of a run adoption unchanged. -/
theorem last_adoption_independent (x : Slot) (s : Stamp) (j : Result) (k : Cumulative) :
    (account {x with figures := {x.figures with cumulative := k}} s j).figures.neverArrived =
      (account x s j).figures.neverArrived := by
  cases hj : j.event <;> simp [account, observe, charge, hj]

/-- Every publication at a non-join transition preserves both join coordinates. -/
theorem join_retained (x : Slot) (s : Stamp) (j : Result) (h : j.event ≠ .join) :
    (account x s j).figures.join = x.figures.join := by
  cases hj : j.event <;> simp_all [account,observe,charge]

/-- A join records its coordinates and changes neither adoption figure. -/
theorem join_no_adoption (x : Slot) (s : Stamp) (j : Result) (hj : j.event = .join) :
    let f := (account x s j).figures
    f.join = some s ∧ f.notDelivered = x.figures.notDelivered ∧
      f.neverArrived = x.figures.neverArrived ∧ f.cumulative = x.figures.cumulative := by
  simp [account,observe,charge,hj]

/-- An immediate restart changes neither adoption figure. -/
theorem restart_no_adoption (x : Slot) (s : Stamp) (j : Result) (hj : j.event = .restart) :
    let f := (account x s j).figures
    f.notDelivered = x.figures.notDelivered ∧ f.neverArrived = x.figures.neverArrived ∧
      f.cumulative = x.figures.cumulative := by
  simp [account,observe,charge,hj]

/-- A run adoption at counter `c` adds `c` to not-delivered and reports
never-arrived as `c` less the evidenced distinct prior counters. -/
theorem resync_adoption (x : Slot) (s : Stamp) (j : Result) (hj : j.event = .resync) :
    let f := (account x s j).figures
    let c := x.figures.ceiling
    f.notDelivered = accumulateAt c x.figures.notDelivered (readingAt c s.counter) ∧
      f.neverArrived = some (absent c x.evidence s) := by
  simp [account,observe,charge,hj]

/-- Every transition keeps the slot's publication ceiling. -/
theorem account_ceiling (x : Slot) (s : Stamp) (j : Result) :
    (account x s j).figures.ceiling = x.figures.ceiling := by
  cases hj : j.event <;> simp [account,observe,charge,hj]

/-- Full prefix coverage proves zero even after earlier marker overflow
(exact parity with `Safety.full_prefix_zero`). -/
theorem absent_full_prefix_zero (c : Option Nat) (e : Evidence) (s : Stamp)
    (full : (e.seen.filter (before s)).length = s.counter) :
    absent c e s = .exact 0 := by
  simp only [absent, full, ↓reduceIte]

/-- A lost sole observation in a distinct nonempty prefix rules out an exact contribution. -/
theorem lost_evidence (c : Option Nat) (e : Evidence) (x s : Stamp) (distinct : e.seen.Nodup)
    (prior : before s x = true) (missing : x ∉ e.seen) :
    absent c (missed e x) s = .unknown := by
  let kept := e.seen.filter (before s)
  have clean : (x :: kept).Nodup := List.nodup_cons.mpr
    ⟨fun hx => missing (List.mem_filter.mp hx).1, distinct.sublist List.filter_sublist⟩
  have subset : x :: kept ⊆ (List.range s.counter).map (fun n => Stamp.mk n s.incarnation) := by
    intro y hy
    have inside : before s y = true := by
      rcases List.mem_cons.mp hy with rfl | rest
      · exact prior
      · exact (List.mem_filter.mp rest).2
    have hlt : y.incarnation = s.incarnation ∧ y.counter < s.counter := of_decide_eq_true inside
    exact List.mem_map.mpr ⟨y.counter, List.mem_range.mpr hlt.2, by cases y; cases hlt.1; rfl⟩
  have short : kept.length < s.counter := by
    simpa only [List.length_cons, List.length_map, List.length_range, kept,
      Nat.lt_iff_add_one_le] using clean.length_le_of_subset subset
  have hseen : (e.seen.filter (before s)).length ≠ s.counter := Nat.ne_of_lt short
  have hmSeen : (missed e x).seen = e.seen := by
    unfold missed
    split
    · rfl
    · split <;> rfl
  unfold absent
  rw [hmSeen, ite_eq_right hseen]
  unfold missed
  simp only [missing, false_or]
  split
  · rename_i hm
    have hany : e.uncertain.any (before s) = true := List.any_eq_true.mpr ⟨x, hm, prior⟩
    simp [hany]
  · split
    · simp [prior]
    · simp

-- Overflow parity control: when all `s.counter` prefix stamps are witnessed in `e.seen`,
-- `absent` returns `.exact 0` even when `e.overflow = true`.
#guard absent none { seen := [⟨0, 2⟩, ⟨1, 2⟩], overflow := true } ⟨2, 2⟩ == .exact 0

private def diagnosticCase (joinCounter initial : Nat) : Slot :=
  let p : Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩
  let arrivals : List Stamp := [⟨joinCounter,8⟩,⟨initial,9⟩,⟨0,9⟩,⟨2,9⟩,⟨3,9⟩]
  arrivals.foldl (fun x s => account x s (dispatch p x.state s)) {}

/-- Distinguish both pairs of formerly indistinguishable histories by public projections. -/
theorem distinguish_histories :
    diagnosticCase 4 0 ≠ diagnosticCase 5 0 ∧ diagnosticCase 4 0 ≠ diagnosticCase 4 1 := by
  constructor
  · intro h
    have same := congrArg (fun x : Slot => x.figures.join) h
    exact absurd same (by decide)
  · intro h
    have same := congrArg (fun x : Slot => x.figures.neverArrived) h
    exact absurd same (by decide)

-- The sealed worked sequence (seed `M - 2`, then `5`, unknown, `2`) under ceiling
-- `M = 2^32 - 1`, and an uncapped control with the same contributions.
private def sealedSeq : List Count := [.exact 5, .unknown, .exact 2]
private def seed : Cumulative := {value := 2^32 - 3}
#guard (seed.add (some (2^32 - 1)) (.exact 5)) == {value := 2^32 - 1, saturated := true}
#guard ((sealedSeq.take 2).foldl (Cumulative.add (some (2^32 - 1))) seed) ==
  {value := 2^32 - 1, saturated := true, incomplete := true}
#guard (sealedSeq.foldl (Cumulative.add (some (2^32 - 1))) seed) ==
  {value := 2^32 - 1, saturated := true, incomplete := true}
#guard (sealedSeq.foldl (Cumulative.add none) seed) ==
  {value := 2^32 + 4, saturated := false, incomplete := true}
-- The `M` boundary: `M - 1` stays exact, reaching `M` saturates.
#guard ((Cumulative.add (some (2^32 - 1)) {} (.exact (2^32 - 2))).reading) == .exact (2^32 - 2)
#guard ((Cumulative.add (some (2^32 - 1)) {} (.exact (2^32 - 1))).reading) == .saturated
-- Join and restart leave the cumulative figure untouched; a resync folds the contribution.
private def seeded : Slot := {figures := {ceiling := some (2^32 - 1), cumulative := seed}}
private def evt (e : Event) : Result := {next := .init, event := e}
#guard (account seeded ⟨5, 1⟩ (evt .join)).figures.cumulative == seed
#guard (account seeded ⟨5, 1⟩ (evt .restart)).figures.cumulative == seed
#guard (account seeded ⟨0, 1⟩ (evt .resync)).figures.cumulative == seed.add (some (2^32 - 1))
  (.exact 0)

/-- `account` captures the displaced reference window's `window.high` into `retiredHigh` on
`Event.restart` and leaves `retiredHigh` unchanged on all other events (including `.resync`). -/
theorem retired_high_captures_displaced_window (x : Slot) (s : Stamp) (j : Result) :
    (account x s j).retiredHigh =
      if j.event = .restart then (reference x.state).map (·.window.high) else x.retiredHigh :=
  rfl

private def nonStrictInc : Policy := ⟨.request, true, false, ⟨2, by decide, by decide⟩⟩
private def runHistory (ss : List Stamp) : Slot :=
  ss.foldl (fun x s => account x s (dispatch nonStrictInc x.state s)) {}
private def readoptHistory : List Stamp :=
  [⟨100, 10⟩, ⟨0, 8⟩, ⟨1, 8⟩, ⟨2, 8⟩, ⟨0, 10⟩, ⟨1, 10⟩, ⟨2, 10⟩, ⟨0, 11⟩]

/-- Control for `Slot.retiredHigh` epoch boundary (`req~wire-e2e-run-adopted~2`,
`req~wire-e2e-replay-window~1`): on a declared-increasing non-strict request route, joining
incarnation `10` at counter `100`, adopting `8` via `0,1,2`, re-adopting `10` via `0,1,2`, and
restarting at `11` retires `10` with `retiredHigh = some 2` (the displaced re-adopted window's
high, not the earlier epoch's `100`). A lifetime-high interpretation requires strict history
(`strict_no_candidate`). -/
theorem retired_high_readoption_epoch_boundary :
    let x := runHistory readoptHistory
    x.figures.join = some ⟨100, 10⟩ ∧ x.figures.resyncs = 2 ∧ x.figures.restarts = 1 ∧
      (reference x.state).bind Reference.retired = some 10 ∧ x.retiredHigh = some 2 := by
  decide

/-- Single-retirement control on a non-strict increasing route: run adoption preserves `newest`
and `retired`, and a retired incarnation frame after immediate restart is refused as `.stale`. -/
theorem retired_single_slot_non_strict_control :
    let q := runHistory (readoptHistory.take 4)
    let x := runHistory (readoptHistory ++ [⟨1, 10⟩])
    (reference q.state).map Reference.newest = some 10 ∧
      (reference q.state).bind Reference.retired = none ∧
      x.figures.refused .stale = 5 ∧ x.figures.resyncs = 2 := by
  decide

/-- Bounded `Evidence` controls: losing a redundant duplicate leaves exact prefix evidence intact
while losing an unrecorded prefix arrival yields `.unknown`, and evicting an unrelated
incarnation's stamps preserves exact prefix evidence for the adopting incarnation. -/
theorem evidence_prefix_controls :
    let kHist := remember (remember {} ⟨1, 9⟩) ⟨3, 9⟩
    let dupLost := missed kHist ⟨1, 9⟩
    let soleLost := missed kHist ⟨2, 9⟩
    let aFull := (List.range 4).foldl (fun e c => remember e ⟨c, 1⟩) {budget := 4}
    let bHist := remember (remember aFull ⟨0, 2⟩) ⟨1, 2⟩
    absent none dupLost ⟨5, 9⟩ = .exact 3 ∧
      absent none soleLost ⟨5, 9⟩ = .unknown ∧
      absent none bHist ⟨2, 2⟩ = .exact 0 := by
  decide

-- Default 64-entry budget unrelated-eviction control (A:0..63 then B:0, B:1 -> B:2 exact 0).
#guard
  let aFull := (List.range 64).foldl (fun e c => remember e ⟨c, 1⟩) {}
  let bHist := remember (remember aFull ⟨0, 2⟩) ⟨1, 2⟩
  absent none bHist ⟨2, 2⟩ == .exact 0 && bHist.uncertain.length == 2 && !bHist.overflow

/-! ## Cumulative reading and named preflight refusals -/

/-- An incomplete figure publishes `unknown`, even when it is also saturated. -/
theorem reading_incomplete (x : Cumulative) (h : x.incomplete = true) :
    x.reading = .unknown := by
  simp [Cumulative.reading, h]

/-- A complete saturated figure publishes `saturated`, never its clamped value. -/
theorem reading_saturated (x : Cumulative) (complete : x.incomplete = false)
    (h : x.saturated = true) : x.reading = .saturated := by
  simp [Cumulative.reading, complete, h]

/-- A complete unsaturated figure publishes its exact value. -/
theorem reading_exact (x : Cumulative) (complete : x.incomplete = false)
    (below : x.saturated = false) : x.reading = .exact x.value := by
  simp [Cumulative.reading, complete, below]

/-- `unknown` is published for exactly an incomplete figure. -/
theorem reading_unknown_iff (x : Cumulative) : x.reading = .unknown ↔ x.incomplete = true := by
  cases hi : x.incomplete <;> cases hs : x.saturated <;> simp [Cumulative.reading, hi, hs]

/-- `saturated` is published for exactly a complete saturated figure. -/
theorem reading_saturated_iff (x : Cumulative) :
    x.reading = .saturated ↔ x.incomplete = false ∧ x.saturated = true := by
  cases hi : x.incomplete <;> cases hs : x.saturated <;> simp [Cumulative.reading, hi, hs]

/-- An exact count is published for exactly a complete, unsaturated figure of that value. -/
theorem reading_exact_iff (x : Cumulative) (n : Nat) :
    x.reading = .exact n ↔ x.incomplete = false ∧ x.saturated = false ∧ x.value = n := by
  cases hi : x.incomplete <;> cases hs : x.saturated <;> simp [Cumulative.reading, hi, hs]

/-- One unknown contribution makes the published figure `unknown`, whatever the ceiling. -/
theorem reading_after_unknown (c : Option Nat) (x : Cumulative) :
    (Cumulative.add c x .unknown).reading = .unknown :=
  reading_incomplete _ rfl

/-- A raw source outside the declaration is refused as `membership` before any other check. -/
theorem preflight_membership (t : Table) (a : Arrival) (h : member t.plan a.sender = false) :
    preflight t a = .error .membership := by
  simp [preflight, h]
  rfl

/-- A declared but expired arrival is refused as `ttl`. -/
theorem preflight_ttl (t : Table) (a : Arrival) (known : member t.plan a.sender = true)
    (h : a.onTime = false) : preflight t a = .error .ttl := by
  simp [preflight, known, h]
  rfl

/-- A declared, timely arrival in the wrong outer format is refused as `encoding`. -/
theorem preflight_encoding (t : Table) (a : Arrival) (known : member t.plan a.sender = true)
    (timely : a.onTime = true) (h : a.formatOK = false) : preflight t a = .error .encoding := by
  simp [preflight, known, timely, h]
  rfl

/-- An invalid route configuration is refused as `setup`. -/
theorem preflight_setup (t : Table) (a : Arrival) (known : member t.plan a.sender = true)
    (timely : a.onTime = true) (format : a.formatOK = true)
    (h : bindSource t.plan a.sender = .setup) : preflight t a = .error .setup := by
  simp [preflight, known, timely, format, h]
  rfl

/-- A source outside the derivation domain is refused as `metadata`. -/
theorem preflight_metadata (t : Table) (a : Arrival) (known : member t.plan a.sender = true)
    (timely : a.onTime = true) (format : a.formatOK = true)
    (h : bindSource t.plan a.sender = .invalidMetadata) : preflight t a = .error .metadata := by
  simp [preflight, known, timely, format, h]
  rfl

/-- A bound source whose frame fails serialized verification is refused as `integrity` with
that exact fault. -/
theorem preflight_integrity (t : Table) (a : Arrival) (n : Numbers) (why : Fault)
    (known : member t.plan a.sender = true) (timely : a.onTime = true)
    (format : a.formatOK = true) (hb : bindSource t.plan a.sender = .bound n)
    (h : verifySerialized (incoming t.plan.key) n a.payload = some why) :
    preflight t a = .error (.integrity why) := by
  simp [preflight, known, timely, format, hb, h]
  rfl

/-- A verified frame under an ineligible sender policy, or one for another route kind, is
refused as `setup`. -/
theorem preflight_policy (t : Table) (a : Arrival) (n : Numbers)
    (known : member t.plan a.sender = true) (timely : a.onTime = true)
    (format : a.formatOK = true) (hb : bindSource t.plan a.sender = .bound n)
    (verified : verifySerialized (incoming t.plan.key) n a.payload = none)
    (bad : eligible (t.policy n.expected) = false ∨
      onRoute t.plan.key (t.policy n.expected).route = false) :
    preflight t a = .error .setup := by
  rcases bad with bad | bad <;>
    simp [preflight, known, timely, format, hb, verified, bad] <;> rfl

/-- When every check passes the selected slot is exactly the recomputed expected Data-ID. -/
theorem preflight_selects (t : Table) (a : Arrival) (n : Numbers)
    (known : member t.plan a.sender = true) (timely : a.onTime = true)
    (format : a.formatOK = true) (hb : bindSource t.plan a.sender = .bound n)
    (verified : verifySerialized (incoming t.plan.key) n a.payload = none)
    (ok : eligible (t.policy n.expected) = true)
    (routed : onRoute t.plan.key (t.policy n.expected).route = true) :
    preflight t a = .ok n.expected := by
  simp [preflight, known, timely, format, hb, verified, ok, routed]
  rfl

end UPProtocol.Wires.Replay

namespace UPProtocol.Wires.Replay.Checked

open E2E

/-- A short frame is corrupt once the outer gates have passed. -/
theorem below_minimum (p : AdmissionPolicy) (bus enc : Nat) (t : Table) (a : Arrival)
    (outer : screenTopic p bus enc t a = none) (small : a.payload.length < 32) :
    topicEntry p bus enc t a = ⟨t,.integrity .corrupt⟩ := by
  simp [topicEntry, outer, extentOK, Nat.not_le.mpr small]

/-- Physical and policy bounds are simultaneous prerequisites. -/
theorem feasible (p : AdmissionPolicy) (n : Nat) (ok : policyOK p) (h : extentOK p n) :
    32 ≤ n ∧ n ≤ p.maxFrame ∧ 2 ≤ p.confirmations ∧ p.confirmations ≤ 255 := by
  simp [extentOK, policyOK] at h ok
  omega

/-- The guarded entry preserves the entire window invariant for the selected cell. -/
theorem windowWF (rules : Policy) (st : State) (s : Stamp) (hp : eligible rules)
    (valid : Valid rules st) (ok : stampWF s) :
    Valid rules (dispatch rules st s).next := by
  simp [stampWF] at ok
  exact dispatch_preserves rules st s hp valid ok.1 ok.2

/-- Even a forged direct claim cannot decrease the committed epoch. -/
theorem monotone_floor (s : Ledger) (x : Stamp) (ok : Bool) (n : Nat) :
    s.floor ≤ (finishJoin s x ok n).floor := by
  unfold finishJoin
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · rename_i h
      simp at h
      exact h.1.2

/-- An aborted join never overwrites accepted state. -/
theorem abort_preserves (s : Ledger) (x : Stamp) (n : Nat) :
    (finishJoin s x false n).high = s.high := by
  simp [finishJoin]
  split <;> rfl

/-- Even a successful sample cannot erase a stall observed before its completion. -/
theorem late_latches (s r : Watch) (a t d n hi lo : Nat) (v : Option Bool)
    (h : observeSample s a t d n hi lo v = some r) (late : s.lastGood + d < t) :
    r.stalled = true := by
  simp [observeSample, guard, bind, Option.bind, late] at h
  split at h <;> simp_all
  subst r
  rfl

private def testPolicy : AdmissionPolicy := ⟨1,true,1,2,1,32,64,2⟩
private def testSource : RawSource := ⟨"a",1,1,1,32769⟩
private def testKey : RouteKey := ⟨.publish,32769,none,.explicitNone⟩
private def testPlan : Plan :=
  ⟨testKey,[⟨"a",testSource,testKey,.unconfigured⟩],.unconfigured⟩
private def testTable : Table :=
  ⟨testPlan,fun _ => ⟨.topic,true,false,⟨2,by decide,by decide⟩⟩,fun _ => {}⟩
private def front : Bytes :=
  originHeader ⟨.ofNat 32 ((deriveID testKey testSource).getD 0),0,1,0⟩ 32 false
private def sample : Arrival := ⟨testSource,front ++ writeBE 8 (crc front).toNat,true,true⟩

#guard !extentOK testPolicy 31 && extentOK testPolicy 32
#guard !policyOK { testPolicy with confirmations := 1 }
#guard !policyOK { testPolicy with confirmations := 256 }
#guard policyOK { testPolicy with confirmations := 255 }
#guard stampWF ⟨2^48-1,2^80-1⟩ && !stampWF ⟨2^48,0⟩ && !stampWF ⟨0,2^80⟩
#guard (topicEntry testPolicy 1 2 testTable { sample with payload := [] }).stage ==
  .integrity .corrupt
#guard (topicEntry testPolicy 1 2 testTable sample).stage ==
  .committed (dispatch (testTable.policy 0) .init (stamp sample.payload))
#guard (topicEntry { testPolicy with profile := 2 } 1 2 testTable sample).stage == .unprotected
#guard (topicEntry { testPolicy with isolated := false } 1 2 testTable sample).stage == .unprotected
#guard (topicEntry testPolicy 1 2 testTable { sample with payload := List.replicate 32 0 }).stage ==
  .integrity .corrupt
#guard (finishJoin ⟨7,some 5,some ⟨6,6⟩,[]⟩ ⟨6,6⟩ true 1).floor == 7
#guard observeSample ⟨0,0,[],false,false⟩ 11 11 10 4 3 1 (some true) ==
  some ⟨11,11,[false],true,false⟩
#guard observeSample ⟨0,0,[],false,false⟩ 11 10 10 4 3 1 none == none

/-- A malformed high-water mark cannot reach the replay transition. -/
theorem high_width (p : Policy) (r : Reference) (ok : historyOK p r) :
    r.window.floor ≤ r.window.high ∧ r.window.high < 2^48 := by
  simp [historyOK] at ok
  omega

/-- The resynchronization run cannot exceed its configured threshold. -/
theorem run_limit (p : Policy) (r : Reference) (u : Run) (h : stateOK p (.resyncing r u)) :
    u.count < p.limit.value ∧ u.last < 2^48 ∧ u.candidate < 2^80 := by
  simp [stateOK] at h
  omega

/-- No second joiner may overwrite another stamp, even with the same identity. -/
theorem exclusive_join (s : Ledger) (x y : Stamp) (h : s.held = some y) :
    beginJoin s x = none := by simp [beginJoin,h,guard]

/-- Admission, abort and commit preserve the durable monotone floor. -/
theorem durable_floor (s : Ledger) (x : Stamp) (v : Bool) (n : Nat) :
    s.floor ≤ (recordJoin s x v n).floor := by
  unfold recordJoin
  split
  · exact Nat.le_refl _
  · rename_i a eq
    have same : s.floor = a.floor := by
      simp [beginJoin,guard,bind,Option.bind] at eq
      split at eq <;> simp_all
      subst a
      rfl
    exact same ▸ monotone_floor a x v n

private def freshLedger : Ledger := ⟨5,none,none,[]⟩
#guard recordJoin freshLedger ⟨1,5⟩ false 1 == freshLedger
#guard (recordJoin freshLedger ⟨1,6⟩ true 1).retired == [5]
#guard (beginJoin ⟨5,some 4,none,[]⟩ ⟨4,5⟩).isNone
private def broken : Reference := ⟨1,start (2^48),1,none⟩
#guard (topicEntry testPolicy 1 2 {testTable with cells := fun _ => {state := .synced broken}}
    sample).stage == .setup
#guard (topicEntry testPolicy 1 2 {testTable with policy := fun _ =>
    ⟨.topic,true,false,⟨1,by decide,by decide⟩⟩} sample).stage == .setup
#guard (topicEntry {testPolicy with slots := 0} 1 2 testTable sample).stage == .setup
#guard (topicEntry testPolicy 1 2 testTable {sample with onTime := false}).stage == .ttl
#guard (topicEntry testPolicy 2 2 testTable sample).stage == .unprotected

/-- Once the new outer checks pass, both paths return the exact first preflight failure.
Neither path runs a replay transaction or changes any sender's cell. -/
theorem paired_refusal (p : AdmissionPolicy) (t : Table) (a : Arrival) (why : Stage)
    (size : extentOK p a.payload.length) (outer : screenTopic p p.bus p.encoding t a = none)
    (fault : preflight t a = .error why) :
    topicEntry p p.bus p.encoding t a = ⟨t,why⟩ ∧ receive t a = ⟨t,why⟩ := by
  simp [topicEntry, outer, size, fault, receive]

/-- Every screened refusal leaves the whole table unchanged. -/
theorem outer_preserves (p : AdmissionPolicy) (b e : Nat) (t : Table) (a : Arrival)
    (why : Stage) (h : screenTopic p b e t a = some why) :
    topicEntry p b e t a = ⟨t,why⟩ := by simp [topicEntry,h]

/-- The four leading stages have priority over any encoding or integrity fault. -/
theorem screen_order (p : AdmissionPolicy) (t : Table) (a : Arrival) :
    (¬member t.plan a.sender → screenTopic p p.bus p.encoding t a = some .membership) ∧
    (member t.plan a.sender → ¬a.onTime → screenTopic p p.bus p.encoding t a = some .ttl) ∧
    (member t.plan a.sender → a.onTime → ¬p.isolated →
      screenTopic p p.bus p.encoding t a = some .unprotected) ∧
    (member t.plan a.sender → a.onTime → p.isolated → p.profile = 1 → ¬topicInstalled p t →
      screenTopic p p.bus p.encoding t a = some .setup) := by
  simp [screenTopic]
  grind

end UPProtocol.Wires.Replay.Checked
