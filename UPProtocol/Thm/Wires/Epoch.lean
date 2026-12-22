import UPProtocol.Spec.Wires.Epoch
import UPProtocol.Thm.Wires.Window

/-!
# Representable traces and reference invariants

## Main definitions
wireTrace rejects out-of-range counters and ineligible policies.

## Main theorems
dispatch_preserves handles all reference changes. recovery needs representable record highs.

## up-spec References
* up-l1/wires/e2e/incarnations-and-resync.adoc (req~wire-e2e-run-extended~1,
  req~wire-e2e-other-restart-cost~2, req~wire-e2e-run-adopted~2)
* up-l1/wires/e2e/replay-window.adoc (req~wire-e2e-window-lost-counted~1)
-/

namespace UPProtocol.Wires.Replay

open E2E

/-- Window bounds, high bit and sentinel mask. -/
structure WindowOK (w : Window) : Prop where
  /-- Floor does not exceed H. -/
  ordered : w.floor ≤ w.high
  /-- H fits the counter. -/
  width : w.high < 2^48
  /-- H is marked. -/
  highBit : bit w 0 = true
  /-- Offsets below the floor remain set. -/
  sentinels : ∀ i < 64, w.high < w.floor + i → bit w i = true

/-- Fixed-policy history facts, including the strict route's monotone reference. -/
structure ReferenceOK (p : Policy) (r : Reference) : Prop where
  /-- Valid reference mask. -/
  window : WindowOK r.window
  /-- Reference fits 80 bits. -/
  width : r.incarnation < 2^80
  /-- Historical high fits 80 bits. -/
  newest : r.newest < 2^80
  /-- Increasing reference bounded by newest. -/
  bounded : p.increasing = true → r.incarnation ≤ r.newest
  /-- Strict reference is newest. -/
  strict : p.strict = true → r.incarnation = r.newest
  /-- Only a different older increasing epoch can be retired. -/
  retired : ∀ i, r.retired = some i → i < r.newest ∧ i ≠ r.incarnation ∧ p.increasing = true

/-- Run eligibility and the invariant that adoption occurs before a stored count reaches N. -/
def RunOK (p : Policy) (r : Reference) (u : Run) : Prop :=
  classify p r u.candidate = .candidate ∧ u.count < p.limit.value ∧ u.count ≤ u.last ∧
    u.last < 2^48 ∧ u.candidate < 2^80

/-- Invariant of an initially empty sender slot, with one fixed deployment policy. -/
def Valid (p : Policy) : State → Prop
  | .init => True
  | .synced r => ReferenceOK p r
  | .resyncing r u => ReferenceOK p r ∧ RunOK p r u

/-- Joining marks the floor and every sentinel. -/
theorem start_valid (c : Nat) (h : c < 2^48) : WindowOK (start c) := by
  refine ⟨Nat.le_refl _, h, rfl, ?_⟩
  intro i bound _
  simp [bit, start, bound]

/-- Sliding by any positive amount preserves the sentinels, including shifts beyond 64. -/
theorem slide_valid (w : Window) (ok : WindowOK w) (c : Nat) (h : c < 2^48)
    (ahead : w.high < c) : WindowOK (slide w c) := by
  have lo := ok.ordered
  refine ⟨Nat.le_trans lo (Nat.le_of_lt ahead), h, by simp [bit, slide], ?_⟩
  intro i bound below
  change c < w.floor + i at below
  have le : ¬i < c - w.high := by omega
  simp only [bit, dite_eq_left bound, slide, Vector.getElem_ofFn, ite_eq_right le]
  split
  · rfl
  · exact ok.sentinels _ (by omega) (by omega)

/-- Recording a late arrival only sets bits. -/
theorem mark_valid (w : Window) (ok : WindowOK w) (c : Nat) : WindowOK (mark w c) := by
  rw [mark]
  constructor
  · exact ok.ordered
  · exact ok.width
  · simp only [bit, Nat.zero_lt_succ, dite_true, Vector.getElem_ofFn]
    split
    · rfl
    · simpa only [bit, Nat.zero_lt_succ, dite_true] using ok.highBit
  · intro i hi below
    simp only [bit, dite_eq_left hi, Vector.getElem_ofFn]
    split
    · rfl
    · simpa only [bit, dite_eq_left hi] using ok.sentinels i hi below

/-- Every in-epoch judgment preserves the window invariant. -/
theorem judge_valid (route : Route) (w : Window) (ok : WindowOK w) (c : Nat)
    (h : c < 2^48) : WindowOK (judge route w c).window := by
  unfold judge
  split
  · exact slide_valid w ok c h ‹_›
  split
  · exact ok
  split
  · exact ok
  split
  · exact ok
  · exact mark_valid w ok c

/-- A run cannot adopt a retired incarnation or move a strict reference backward. -/
theorem adoption_valid (p : Policy) (r : Reference) (s : Stamp) (policy : eligible p = true)
    (ok : ReferenceOK p r) (hc : s.counter < 2^48) (hi : s.incarnation < 2^80)
    (cand : classify p r s.incarnation = .candidate) :
    Valid p (adopt r s).next := by
  have casesI := ok.strict
  have hist := ok.retired
  simp only [eligible, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq] at policy
  unfold classify at cand
  refine ⟨start_valid _ hc, hi, ok.newest, ?_, ?_, ?_⟩
  · change p.increasing = true → s.incarnation ≤ r.newest
    grind
  · change p.strict = true → s.incarnation = r.newest
    grind
  · change ∀ i, r.retired = some i → i < r.newest ∧ i ≠ s.incarnation ∧ p.increasing = true
    intro i h
    have prev := hist i h
    refine ⟨prev.1, ?_, prev.2.2⟩
    intro he
    subst i
    grind

/-- The retained candidate still qualifies when only the window changes. -/
theorem retain_valid (p : Policy) (r : Reference) (o : Option Run) (ok : ReferenceOK p r)
    (prior : ∀ u, o = some u → RunOK p r u) : Valid p (retain r o) := by
  cases o with
  | none => exact ok
  | some u => exact ⟨ok, prior u rfl⟩

/-- Starting, ignoring, replacing, extending and completing runs respect the threshold. -/
theorem track_valid (p : Policy) (r : Reference) (o : Option Run) (s : Stamp)
    (policy : eligible p = true) (ok : ReferenceOK p r) (prior : ∀ u, o = some u → RunOK p r u)
    (hc : s.counter < 2^48) (hi : s.incarnation < 2^80)
    (cand : classify p r s.incarnation = .candidate) : Valid p (track p.limit r o s).next := by
  have fresh : Valid p (.resyncing r ⟨s.incarnation,0,s.counter⟩) :=
    ⟨ok, cand, p.limit.positive, Nat.zero_le _, hc, hi⟩
  cases o with
  | none => exact fresh
  | some u =>
    rw [track]
    split
    · exact fresh
    split
    · exact ⟨ok, prior u rfl⟩
    split
    · exact adoption_valid p r s policy ok hc hi cand
    · obtain ⟨old,less,bound,_,width⟩ := prior u rfl
      exact ⟨ok, old, show u.count + 1 < p.limit.value by omega,
        show u.count + 1 ≤ s.counter by omega, hc, width⟩

/-- Same-reference refusals retain eligible runs. Verified restarts retire just the old head. -/
theorem against_valid (p : Policy) (r : Reference) (o : Option Run) (s : Stamp)
    (policy : eligible p = true) (ok : ReferenceOK p r) (prior : ∀ u, o = some u → RunOK p r u)
    (hc : s.counter < 2^48) (hi : s.incarnation < 2^80) : Valid p (against p r o s).next := by
  unfold against
  cases kind : classify p r s.incarnation with
  | current =>
    let w := (judge p.route r.window s.counter).window
    have updated : ReferenceOK p {r with window := w} :=
      {ok with window := judge_valid _ _ ok.window _ hc}
    simp only
    split
    · exact retain_valid _ _ _ updated prior
    · exact updated
  | newer =>
    have older := ok.bounded
    unfold classify at kind
    have lt : r.incarnation < s.incarnation := by grind
    refine ⟨start_valid _ hc, hi, hi, fun _ => Nat.le_refl _, fun _ => rfl, ?_⟩
    intro i h
    cases h
    exact ⟨lt, Nat.ne_of_lt lt, by grind⟩
  | blocked why => exact retain_valid _ _ _ ok prior
  | candidate => exact track_valid p r o s policy ok prior hc hi kind

/-- Induction step for arbitrary representable arrivals across arbitrarily many epochs. -/
theorem dispatch_preserves (p : Policy) (st : State) (s : Stamp) (policy : eligible p = true)
    (ok : Valid p st) (hc : s.counter < 2^48) (hi : s.incarnation < 2^80) :
    Valid p (dispatch p st s).next := by
  cases st with
  | init =>
    exact ⟨start_valid _ hc, hi, hi, fun _ => Nat.le_refl _, fun _ => rfl, by simp⟩
  | synced r => exact against_valid p r none s policy ok (by simp) hc hi
  | resyncing r u =>
    exact against_valid p r (some u) s policy ok.1 (by simpa using ok.2) hc hi

/-- From init, any number of valid-width arrivals preserves the entire slot invariant. -/
theorem trace_valid (p : Policy) (policy : eligible p = true) (xs : List Stamp)
    (bounds : ∀ s ∈ xs, s.counter < 2^48 ∧ s.incarnation < 2^80) :
    Valid p (xs.foldl (fun state s => (dispatch p state s).next) .init) := by
  suffices ∀ st, Valid p st → Valid p
      (xs.foldl (fun state s => (dispatch p state s).next) st) from this .init trivial
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro st h
    obtain ⟨lo, hi⟩ := bounds x (by simp)
    exact ih (fun s hs => bounds s (by simp [hs])) _ (dispatch_preserves p st x policy h lo hi)

/-- The remaining representable record highs suffice, even after a reordered prefix. -/
theorem recovery (p : Policy) (r : Reference) (u : Run) (more : List Nat) (last : Nat)
    (policy : eligible p = true) (ok : RunOK p r u)
    (ordered : (u.last :: (more ++ [last])).Pairwise (· < ·))
    (fits : ∀ c ∈ more ++ [last], c < 2^48)
    (count : u.count + more.length + 1 = p.limit.value) :
    wireTrace p u.candidate (.resyncing r u) (more ++ [last]) =
      some (List.replicate more.length (some .stale) ++ [none],
        (adopt r ⟨last,u.candidate⟩).next) := by
  obtain ⟨cand,_,_,_,width⟩ := ok
  cases u
  rw [wireTrace, ite_eq_left ⟨policy,width,fits⟩, run_completes _ _ _ _ _ _ _ cand ordered count]

private def requests : Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩
private def known : Reference := ⟨8,start 100,8,none⟩
private def observe (i : Nat) (cs : List Nat) :=
  (wireTrace requests i (.synced known) cs).map Prod.fst

/-- Control for `req~wire-e2e-other-restart-cost~2` (`incarnations-and-resync.adoc`): at `R = 2`,
only strictly increasing arrivals qualify. An ordered duplicate (`c = last`) is a non-qualifying
extra stale refusal that leaves the active run unchanged, so `0,0,1,2` produces three raw stale
refusals containing exactly two qualifying refusals before adoption on `2`, against misreading
the rule as capping raw stale refusals. -/
theorem restart_cost_counterexample :
    observe 9 [0,1,2] = some [some .stale,some .stale,none] ∧
    observe 9 [0,0,1,2] = some [some .stale,some .stale,some .stale,none] := by decide

/-- Control for `req~wire-e2e-other-restart-cost~2` (`incarnations-and-resync.adoc`): both a
duplicate (`0,0`) and a decrease (`2,1`) are non-qualifying stale refusals, so `0,0,2,1,3` at
`R = 2` produces four raw stale refusals containing exactly two qualifying refusals (`0` and `2`)
before adoption on `3`. -/
theorem restart_cost_raw_vs_qualifying :
    observe 9 [0,0,2,1,3] = some [some .stale,some .stale,some .stale,some .stale,none] := by
  decide

/-- Control for `req~wire-e2e-other-restart-cost~2` (`incarnations-and-resync.adoc`): a refused
old-reference arrival (duplicate at `100`) leaves an already active run `(9, 0, 0)` intact rather
than resetting it, so from that surviving partial run (`k = 0`) adoption takes `R - 0 = 2`
further qualifying record highs (`1`, then `2`), costing `R - 0 - 1 = 1` further stale refusal
(outside the fresh-run premise). -/
theorem active_restart_counterexample :
    let active := (dispatch requests (.synced known) ⟨0,9⟩).next
    let old := dispatch requests active ⟨100,8⟩
    old.refusal = some .duplicate ∧ old.next = active ∧
      (wireTrace requests 9 old.next [1,2,3]).map Prod.fst =
        some [some .stale,none,none] := by decide

/-- RR7 checks exact prefixes. Only the next record high completes either reordered run. -/
theorem reordered_recovery :
    wireTrace requests 9 (.synced known) [0,2,1] =
      some (List.replicate 3 (some .stale),.resyncing known ⟨9,1,2⟩) ∧
    observe 9 [0,2,1,3] = some [some .stale,some .stale,some .stale,none] ∧
    observe 9 [1,0,2] = some (List.replicate 3 (some .stale)) ∧
    observe 9 [1,0,2,3] = some [some .stale,some .stale,some .stale,none] := by decide

/-- Repeating Start and Entropy is outside the new-incarnation premise. -/
theorem same_pair_below_floor :
    observe 8 [0,1,2] = some (List.replicate 3 (some .belowFloor)) ∧
    observe 9 [0,1,2] = some [some .stale,some .stale,none] := by decide

/-- The same counter may be delivered across readoption, never twice within one epoch. -/
theorem readoption_counterexample :
    let a := (dispatch requests .init ⟨2,8⟩)
    let b := trace requests 9 a.next [0,1,2]
    a.refusal = none ∧ b.1 = [some .stale,some .stale,none] ∧
      (trace requests 8 b.2 [0,1,2]).1 = [some .stale,some .stale,none] := by decide

/-- NI4 gives retired byte 6 for strict RPC and stale byte 1 otherwise. -/
theorem retired_by_policy :
    let ref := {known with retired := some 7}
    let answer := fun strict =>
      (against {requests with increasing := true, strict} ref none ⟨0,7⟩).refusal
    answer true = some .retired ∧ (answer true).bind refusalKind = some 6 ∧
    answer false = some .stale ∧ (answer false).bind refusalKind = some 1 := by decide

/-- With a prior retirement, neither policy lets that incarnation start or advance a run. -/
theorem retirement_blocks (p : Policy) (r : Reference) (o : Option Run) (s : Stamp)
    (inc : p.increasing = true) (ok : ReferenceOK p r) (old : r.retired = some s.incarnation) :
    against p r o s = { next := retain r o
                        refusal :=
                          some (if p.strict && decide (p.route = .request) then .retired
                            else .stale)} := by
  obtain ⟨lt,ne,_⟩ := ok.retired _ old
  simp [against, classify, ne, inc, old, Nat.not_lt.mpr (Nat.le_of_lt lt)]

/-- An unseen counter one below a new join is below floor, even at age one. -/
theorem join_floor_control :
    (judge .request (start 100) 99).refusal = some .belowFloor := by decide

/-- Exactly an eligible hole is marked and delivered late on the request path. -/
theorem fill_hole (w : Window) (c : Nat) (hole : missing w c = true) :
    (judge .request w c).refusal = none ∧ (judge .request w c).window = mark w c ∧
    (judge .request w c).lost = 0 := by
  simp [missing] at hole
  obtain ⟨⟨lo,hi,inside⟩,clear⟩ := hole
  simp [judge, Nat.not_lt.mpr hi, Nat.not_lt.mpr lo, Nat.not_le.mpr inside, clear]

/-- The finite missing set loses exactly the marked counter on a late fill. -/
theorem missing_mark (w : Window) (c x : Nat) (hi : c ≤ w.high) :
    missing (mark w c) x = true ↔ missing w x = true ∧ x ≠ c := by
  simp only [missing, mark, bit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  by_cases h : w.high - x < 64
  · simp only [dite_eq_left h, Vector.getElem_ofFn]
    grind
  · simp [h]

/-- After a forward step only surviving holes and newly skipped in-window counters remain. -/
theorem missing_slide (w : Window) (c x : Nat) (ok : WindowOK w) (ahead : w.high < c) :
    missing (slide w c) x = true ↔
      c - x < 64 ∧ (missing w x = true ∨ (w.high < x ∧ x < c)) := by
  have lo := ok.ordered
  simp only [missing, slide, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  by_cases h : c - x < 64
  · rw [bit, dite_eq_left h, Vector.getElem_ofFn]
    by_cases old : x ≤ w.high
    · have sub : c - x - (c - w.high) = w.high - x := by omega
      simp only [ite_eq_right (show c - x ≠ 0 by omega),
        ite_eq_right (show ¬c - x < c - w.high by omega), sub]
      grind
    · grind
  · simp [h]

/-- Eviction counts just the old holes crossing age 64. Each index names one counter. -/
theorem evicted_exact (w : Window) (d : Nat) :
    evicted w d = (List.finRange 64).countP (fun i =>
      decide (i.val ≤ w.high ∧ 64 ≤ i.val + d) && missing w (w.high - i.val)) := by
  unfold evicted
  congr 1
  funext i
  by_cases h : i.val ≤ w.high
  · have idx : w.high - (w.high - i.val) = i.val := by omega
    simp only [missing, idx, bit, dite_eq_left i.isLt]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have := i.isLt
    grind
  · simp [h, show ¬w.floor + i.val ≤ w.high by omega]

/-- The bulk loss term counts exactly the new skipped counters already too old to store. -/
theorem bulk_loss (w : Window) (c : Nat) (ahead : w.high < c) :
    (judge .request w c).lost =
      evicted w (c - w.high) + (List.range' (w.high + 1) (c - 63 - (w.high + 1))).length := by
  simp [judge, ahead]
  omega

/-- Skipped 5 after H=4 remains pending until H=69. Before joining at 6 it never counts. -/
theorem retry_gap_lifetime :
    let gap := judge .request (start 4) 6
    let later := history .request gap.window [68]
    gap.gap = true ∧ gap.lost = 0 ∧ missing gap.window 5 = true ∧
    (judge .request later 69).lost = 1 ∧ evicted (start 6) 64 = 0 := by decide

/-- Replacing a reference posts exactly its remaining holes. -/
theorem flush_pending (r : Reference) (s : Stamp) :
    (adopt r s).lost = pending (.synced r) := rfl

/-- With space for N record highs, an eligible distinct restart costs exactly N stale arrivals. -/
theorem wire_restart_cost (p : Policy) (r : Reference) (i first last : Nat) (middle : List Nat)
    (pol : eligible p = true) (width : i < 2^80) (cand : classify p r i = .candidate)
    (ordered : (first :: (middle ++ [last])).Pairwise (· < ·))
    (fits : ∀ c ∈ first :: (middle ++ [last]), c < 2^48)
    (count : middle.length + 1 = p.limit.value) :
    wireTrace p i (.synced r) (first :: (middle ++ [last])) =
      some (List.replicate p.limit.value (some .stale) ++ [none],
        .synced {r with incarnation := i, window := start last}) := by
  rw [wireTrace, ite_eq_left ⟨pol,width,fits⟩, (bounded_resync p r i first last middle
    cand ordered count).2]

/-- Under an eligible strict policy (`p.strict = true`), `classify` never yields `.candidate`, so
no resync run or re-adoption can occur and every retired reference reflects a single monotone
epoch (`req~wire-e2e-run-adopted~2`). -/
theorem strict_no_candidate (p : Policy) (r : Reference) (i : Nat) (pol : eligible p = true)
    (hStrict : p.strict = true) (ok : ReferenceOK p r) : classify p r i ≠ .candidate := by
  simp only [eligible, hStrict, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at pol
  have hEq := ok.strict hStrict
  unfold classify
  simp only [pol.1, pol.2, hStrict, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_true, Bool.and_self, Bool.true_and, decide_eq_true_eq]
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  · omega

-- ============================================================================
-- SPW-3: Universal branch and boundary theorems for wireTrace
-- ============================================================================

/-- An ineligible policy always causes `wireTrace` to return `none`. -/
theorem wireTrace_none_of_ineligible (p : Policy) (i : Nat) (s : State) (cs : List Nat)
    (h : eligible p = false) :
    wireTrace p i s cs = none := by
  simp [wireTrace, h]

/-- Exact incarnation overflow boundary (`i ≥ 2^80`): `wireTrace` returns `none`. -/
theorem wireTrace_none_of_incarnation_ge_limit (p : Policy) (i : Nat) (s : State)
    (cs : List Nat) (h : 2^80 ≤ i) :
    wireTrace p i s cs = none := by
  have hlt : ¬i < 2^80 := by omega
  simp [wireTrace, hlt]

/-- Exact counter overflow boundary (`c ≥ 2^48` for some `c ∈ cs`): `wireTrace` returns `none`. -/
theorem wireTrace_none_of_counter_ge_limit (p : Policy) (i c : Nat) (s : State)
    (cs : List Nat) (hmem : c ∈ cs) (hge : 2^48 ≤ c) :
    wireTrace p i s cs = none := by
  have hnot : ¬∀ x ∈ cs, x < 2^48 := fun hall => by
    have := hall c hmem
    omega
  simp [wireTrace, hnot]

/-- When policy, incarnation width (`< 2^80`), and all counters (`< 2^48`) hold, `wireTrace`
returns `some (trace p i s cs)`. -/
theorem wireTrace_some_of_valid (p : Policy) (i : Nat) (s : State) (cs : List Nat)
    (hp : eligible p = true) (hi : i < 2^80) (hc : ∀ c ∈ cs, c < 2^48) :
    wireTrace p i s cs = some (trace p i s cs) := by
  rw [wireTrace, ite_eq_left ⟨hp, hi, hc⟩]

/-- Exact upper representable boundary (`i = 2^80 - 1`, `c = 2^48 - 1`) is accepted by
`wireTrace`. -/
theorem wireTrace_max_representable_singleton (p : Policy) (s : State)
    (hp : eligible p = true) :
    wireTrace p (2^80 - 1) s [2^48 - 1] = some (trace p (2^80 - 1) s [2^48 - 1]) := by
  apply wireTrace_some_of_valid p (2^80 - 1) s [2^48 - 1] hp (by omega)
  intro c hc
  simp only [List.mem_singleton] at hc
  omega

end UPProtocol.Wires.Replay
