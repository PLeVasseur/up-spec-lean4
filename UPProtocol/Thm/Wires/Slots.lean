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
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-first-frame-delivered~1)
* up-l1/wires/e2e/replay-window.adoc (req~wire-e2e-replay-window~1)
* safety/requirements/up-rust/up-l1/wires/e2e/receiving-slots-and-refusals.adoc
  (req~ssr-e2e-slot-under-lock~1, req~ssr-e2e-contended-refused~1)
-/

namespace UPProtocol.Wires.Replay

open E2E

/-- The selected cell is the only observable table change. -/
theorem put_other (t : Table) (i k : Nat) (x : Slot) (different : k ≠ i) :
    (put t i x).cells k = t.cells k := by simp [put, different]

/-- A losing attempt leaves the winner, the reference and every other counter intact. -/
theorem contention_preserves (t : Table) (i : Nat) (s : Stamp)
    (busy : (t.cells i).held.isSome = true) :
    transact t i s =
      ⟨put t i {t.cells i with figures := charge (t.cells i).figures (some .contended)},
        .contended⟩ := by simp [transact, acquire, busy]

/-- A winning attempt consumes its own exact stamp and releases the lock on every result. -/
theorem linearized (t : Table) (i : Nat) (s : Stamp) (free : (t.cells i).held = none) :
    transact t i s =
      let j := dispatch (t.policy i) (t.cells i).state s
      ⟨put t i (account (t.cells i) s j), .committed j⟩ := by
  simp [transact, acquire, free, commit, put, account]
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
    split at h
    · contradiction
    rename_i policy
    cases check : verifySerialized (t.policy n.expected).route.kind n a.payload with
    | some why => rw [check] at h; contradiction
    | none =>
      rw [check] at h
      cases h
      unfold verifySerialized at check
      split at check
      · obtain ⟨_,id,config,mem,distinct⟩ := bound_id _ _ _ _ hb check
        have eq := ((numerical_sound _ _).mp check).2
        rw [eq] at mem id
        simp at policy
        exact ⟨_, config, distinct, mem, id, eq, policy.2, policy.1⟩
      · contradiction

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
        ⟨put t i {x with figures := charge x.figures (some .contended)}, .contended⟩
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

-- SPEC-GAP [A03-S05]: a checked frame may lose an initial race.
/-- A later winner owns the empty slot. The earlier arrival is contended, never joined. -/
theorem initial_race (t : Table) (i : Nat) (a b : Stamp)
    (free : (t.cells i).held = none) (empty : (t.cells i).state = .init) :
    let locked := (acquire t i b).table
    (transact locked i a).stage = .contended ∧
      ((transact locked i a).table.cells i).state = .init ∧
      ((transact locked i a).table.cells i).held = some b := by
  simp [transact, acquire, put, free, empty]

/-- Conditional first delivery is in slot order, after preflight and a successful lock. -/
theorem first_winner (t : Table) (a : Arrival) (i : Nat) (ok : preflight t a = .ok i)
    (free : (t.cells i).held = none) (empty : (t.cells i).state = .init) :
    (receive t a).stage = .committed (slotRule (t.policy i) .init (stamp a.payload)) := by
  simp [receive_rule, ok, free, empty]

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

end UPProtocol.Wires.Replay
