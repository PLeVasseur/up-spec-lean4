import UPProtocol.Wires.E2EProfile

/-!
# RW1 — one sender slot on a topic or request route

* up-l1/wires/e2e/replay-window.adoc (oft-sid req~wire-e2e-replay-window~1,
  req~wire-e2e-window-below-floor-refused~1, req~wire-e2e-window-out-of-window-refused~1,
  req~wire-e2e-window-repeat-refused~1, req~wire-e2e-window-late-request-delivered~1,
  req~wire-e2e-window-late-topic-refused~1, req~wire-e2e-window-lost-counted~1).
* up-l1/wires/e2e/incarnations-and-resync.adoc (req~wire-e2e-run-started~1,
  req~wire-e2e-run-extended~1, req~wire-e2e-run-ended~1, req~wire-e2e-run-adopted~1,
  req~wire-e2e-other-restart-cost~1, req~wire-e2e-run-rule-subject-to-older-refusal~1).
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-first-frame-delivered~1,
  req~wire-e2e-early-refusal-no-state~1, req~wire-e2e-mismatch-no-lock~1).
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc (req~wire-e2e-common-refusal-kind-range~1).

Indices count backwards from H. All arithmetic is mathematical, with no unsigned wrap.
-/

namespace UPProtocol.Wires.Replay
open E2E

/-- Topics refuse late holes. Requests deliver them once. Responses bypass replay. -/
inductive Route where
  | topic | request
  deriving DecidableEq, Repr

/-- The header interpretation is fixed by the route. -/
def Route.kind : Route → Kind
  | .topic => .topic
  | .request => .request

/-- A precise local refusal. Pending resync is reported as stale on RPC. -/
inductive Cause where
  | undeclaredSource | early (why : Fault) | contended
  | belowFloor | outOfWindow | duplicate | lateTopic
  | stale | resyncPending | retired | older
  deriving DecidableEq, Repr

/-- Byte 32 for a refused request. Undeclared numerical ID gets ordinary InvalidArgument.
Missing source membership, corruption and identity mismatch receive no answer. -/
def refusalKind : Cause → Option Nat
  | .stale | .resyncPending => some 1
  | .duplicate => some 2
  | .outOfWindow => some 3
  | .belowFloor => some 4
  | .contended => some 5
  | .retired => some 6
  | .older => some 7
  | .early .undeclaredID => some 0
  | _ => none

/-- Sliding mask. A starting window marks all positions below its floor as sentinels. -/
structure Window where
  floor : Nat
  high : Nat
  seenBitmap : Vector Bool 64
  deriving DecidableEq, Repr

/-- First delivery in a reference epoch, including the adopting delivery. -/
def start (c : Nat) : Window := ⟨c, c, Vector.replicate 64 true⟩

/-- Look back a bounded distance. Positions outside the mask are handled by age first. -/
def bit (w : Window) (i : Nat) : Bool :=
  if h : i < 64 then w.seenBitmap[i] else false

/-- One bulk slide, even when the distance is much greater than 64. -/
def slide (w : Window) (c : Nat) : Window :=
  let d := c - w.high
  { w with high := c, seenBitmap := Vector.ofFn fun i =>
      if i.val = 0 then true
      else if i.val < d then false
      else bit w (i.val - d) }

/-- Record an in-window hole without moving the high-water mark. -/
def mark (w : Window) (c : Nat) : Window :=
  { w with seenBitmap := Vector.ofFn fun i =>
      if i.val = w.high - c then true else bit w i.val }

/-- Count evicted eligible clear bits. A shift of 64 flushes the whole old window. -/
def evicted (w : Window) (d : Nat) : Nat :=
  (List.finRange 64).countP fun i =>
    decide (64 ≤ i.val + d ∧ w.floor + i.val ≤ w.high) && !w.seenBitmap[i.val]

/-- A counter judgment and its diagnostic increments. No refusal means delivery. -/
structure Judgment where
  window : Window
  refusal : Option Cause := none
  lost : Nat := 0
  gap : Bool := false
  deriving DecidableEq, Repr

/-- RW1 in order. Test above H before subtraction and below F before age or mask. -/
def judge (route : Route) (w : Window) (c : Nat) : Judgment :=
  if c > w.high then
    let d := c - w.high
    { window := slide w c, lost := evicted w d + (d - 64), gap := decide (d > 1) }
  else if c < w.floor then {window := w, refusal := some .belowFloor}
  else if w.high - c ≥ 64 then {window := w, refusal := some .outOfWindow}
  else if bit w (w.high - c) then {window := w, refusal := some .duplicate}
  else {window := mark w c, refusal := if route = .topic then some .lateTopic else none}

/-- The floor wins over age and repeat classification even at distance 64 or more. -/
theorem below_floor_first (route : Route) (w : Window) (c : Nat)
    (ordered : w.floor ≤ w.high) (below : c < w.floor) :
    (judge route w c).refusal = some .belowFloor := by
  simp [judge, below, show ¬ c > w.high by omega]

/-- A recorded in-window arrival always yields repeat, on both routes. -/
theorem seen_refused (route : Route) (w : Window) (c : Nat)
    (lo : w.floor ≤ c) (hi : c ≤ w.high) (inside : w.high - c < 64)
    (seen : bit w (w.high - c) = true) :
    (judge route w c).refusal = some .duplicate := by
  simp [judge, seen, Nat.not_lt.mpr lo, Nat.not_lt.mpr hi, Nat.not_le.mpr inside]

-- SPEC-GAP [L03-GAP-02]: strict growth holds on forward deliveries only.
-- An accepted request hole leaves H fixed. Adopting a reference resets H.
/-- Exact high-water update for every arrival within a single reference epoch. -/
theorem high_after (r : Route) (w : Window) (c : Nat) :
    (judge r w c).window.high = max w.high c := by
  unfold judge
  split
  · change c = max w.high c
    omega
  · rw [Nat.max_eq_left (by omega)]
    split
    · rfl
    split
    · rfl
    split <;> simp [mark]

/-- Every forward arrival is delivered and strictly raises H. -/
theorem forward_strict (r : Route) (w : Window) (c : Nat) (ahead : w.high < c) :
    (judge r w c).refusal = none ∧ w.high < (judge r w c).window.high := by
  rw [high_after]
  exact ⟨by simp [judge, ahead], by omega⟩

/-- An arrival is remembered by a set bit until it is too old to need one. -/
def Remembered (w : Window) (c : Nat) : Prop :=
  c ≤ w.high ∧ (w.high - c < 64 → bit w (w.high - c) = true)

/-- No accepted counter is left unmarked, including an out-of-order request. -/
theorem delivery_marks (r : Route) (w : Window) (c : Nat)
    (ok : (judge r w c).refusal = none) : Remembered (judge r w c).window c := by
  unfold judge at ok ⊢
  split
  · simp [Remembered, slide, bit]
  · split <;> simp_all
    split <;> simp_all
    split <;> simp_all [Remembered, mark, bit]

/-- A later slide or late arrival cannot erase evidence while it still matters. -/
theorem remembers_step (r : Route) (w : Window) (c x : Nat) (old : Remembered w c) :
    Remembered (judge r w x).window c := by
  obtain ⟨bound, seen⟩ := old
  unfold judge
  split
  · refine ⟨Nat.le_trans bound (by change w.high ≤ x; omega), ?_⟩
    change x - c < 64 → bit (slide w x) (x - c) = true
    intro inside
    have pos : x - c ≠ 0 := by omega
    have shift : ¬ x - c < x - w.high := by omega
    have offset : x - c - (x - w.high) = w.high - c := by omega
    unfold bit
    rw [dite_eq_left inside]
    simp only [slide, Vector.getElem_ofFn, ite_eq_right pos, ite_eq_right shift, offset]
    exact seen (by omega)
  · split
    · exact ⟨bound, seen⟩
    split
    · exact ⟨bound, seen⟩
    split
    · exact ⟨bound, seen⟩
    · simp only [Remembered, mark]
      refine ⟨bound, fun inside => ?_⟩
      simp only [bit, dite_eq_left inside, Vector.getElem_ofFn]
      split
      · rfl
      · simpa only [bit, dite_eq_left inside] using seen inside

/-- Fold all intervening reference-incarnation judgments, including refused topics. -/
def history (r : Route) (w : Window) (xs : List Nat) : Window :=
  xs.foldl (fun old x => (judge r old x).window) w

/-- An arbitrary intervening reference history preserves the no-replay invariant. -/
theorem remembers_history (r : Route) (w : Window) (c : Nat) (xs : List Nat)
    (old : Remembered w c) : Remembered (history r w xs) c := by
  induction xs generalizing w with
  | nil => exact old
  | cons x _ ih => exact ih _ (remembers_step r w c x old)

/-- No second delivery within the same epoch, even across many slides and evictions. -/
theorem zero_replay (r : Route) (w : Window) (c : Nat) (xs : List Nat)
    (ok : (judge r w c).refusal = none) :
    (judge r (history r (judge r w c).window xs) c).refusal ≠ none := by
  let later := history r (judge r w c).window xs
  have h : Remembered later c := remembers_history r _ c xs (delivery_marks r w c ok)
  change (judge r later c).refusal ≠ none
  unfold judge
  rw [ite_eq_right (Nat.not_lt.mpr h.1)]
  split
  · simp
  split
  · simp
  rw [ite_eq_left (h.2 (by omega))]
  simp

/-- An admitted threshold is always in the deployment range. -/
structure Limit where
  value : Nat
  positive : 1 ≤ value
  bounded : value ≤ 255
  deriving DecidableEq, Repr

/-- Default to two refusals and reject out-of-range explicit settings. -/
def configure (setting : Option Nat) : Option Limit :=
  let n := setting.getD 2
  if h : 1 ≤ n ∧ n ≤ 255 then some ⟨n,h.1,h.2⟩ else none

/-- Strict refusal is effective only for an increasing sender on a request route. -/
structure Policy where
  route : Route
  increasing : Bool
  strict : Bool
  limit : Limit := ⟨2, by decide, by decide⟩
  deriving Repr

/-- The two historical registers are consulted only for increasing senders. -/
structure Reference where
  incarnation : Nat
  window : Window
  newest : Nat
  retired : Option Nat := none
  deriving DecidableEq, Repr

/-- A run counts strict increases after its initial observation at count zero. -/
structure Run where
  candidate : Nat
  count : Nat
  last : Nat
  deriving DecidableEq, Repr

/-- One sender slot. Resynchronization retains the live reference and its entire window. -/
inductive State where
  | init
  | synced (ref : Reference)
  | resyncing (ref : Reference) (run : Run)
  deriving DecidableEq, Repr

/-- Per-transition increments. A restart and a resync are distinct events. -/
inductive Event where
  | ordinary | join | restart | resync
  deriving DecidableEq, Repr

/-- One outcome includes the next state even on a late-topic or pending-run refusal. -/
structure Result where
  next : State
  refusal : Option Cause := none
  event : Event := .ordinary
  lost : Nat := 0
  gap : Bool := false
  deriving DecidableEq, Repr

/-- Distinguish strict policy from ordinary stale and run-eligible cases. -/
inductive Relation where
  | current | newer | blocked (why : Cause) | candidate
  deriving DecidableEq, Repr

/-- Compare unsigned packed Start/Entropy values, testing the reference first. -/
def classify (p : Policy) (ref : Reference) (i : Nat) : Relation :=
  let strict := p.strict && decide (p.route = .request)
  if i = ref.incarnation then .current
  else if !p.increasing then .candidate
  else if i > ref.newest then .newer
  else if ref.retired = some i then .blocked (if strict then .retired else .stale)
  else if strict && decide (i < ref.newest) then .blocked .older
  else .candidate

/-- Adoption flushes outstanding holes and keeps the newest and retired registers intact. -/
def adopt (ref : Reference) (s : Stamp) : Result :=
  { next := .synced {ref with incarnation := s.incarnation, window := start s.counter}
    event := .resync, lost := evicted ref.window 64 }

/-- Start, replace, extend, ignore or complete a run. Duplicates never advance it. -/
def track (limit : Limit) (ref : Reference) (prior : Option Run) (s : Stamp) : Result :=
  let pending := fun run => Result.mk (.resyncing ref run) (some .resyncPending) .ordinary 0 false
  let beginRun := pending ⟨s.incarnation, 0, s.counter⟩
  match prior with
  | none => beginRun
  | some run =>
    if s.incarnation ≠ run.candidate then beginRun
    else if s.counter ≤ run.last then pending run
    else if run.count + 1 = limit.value then adopt ref s
    else pending {run with last := s.counter, count := run.count + 1}

/-- Retain the active run only across non-delivery outcomes. -/
def retain (ref : Reference) : Option Run → State
  | none => .synced ref
  | some r => .resyncing ref r

/-- Judge a checked frame while holding its declared sender's slot. -/
def against (p : Policy) (ref : Reference) (prior : Option Run) (s : Stamp) : Result :=
  match classify p ref s.incarnation with
  | .current =>
    let j := judge p.route ref.window s.counter
    let updated := {ref with window := j.window}
    { next := if j.refusal.isSome then retain updated prior else .synced updated
      refusal := j.refusal, lost := j.lost, gap := j.gap }
  | .newer =>
    { next := .synced ⟨s.incarnation, start s.counter, s.incarnation, some ref.incarnation⟩
      event := .restart, lost := evicted ref.window 64 }
  | .blocked why => {next := retain ref prior, refusal := some why}
  | .candidate => track p.limit ref prior s

/-- First lock-admitted frame joins immediately. Later frames share the same dispatcher. -/
def dispatch (p : Policy) (state : State) (s : Stamp) : Result :=
  match state with
  | .init => {next := .synced ⟨s.incarnation, start s.counter, s.incarnation, none⟩, event := .join}
  | .synced ref => against p ref none s
  | .resyncing ref run => against p ref (some run) s

/-- Membership and integrity failures precede contention. The stamp comes from these bytes. -/
def receive (p : Policy) (state : State) (b : Binding) (inner : Bytes → Bytes)
    (f : Bytes) (slotFree : Bool) : Result :=
  if !member b then {next := state, refusal := some .undeclaredSource}
  else match verify p.route.kind b inner f with
    | some why => {next := state, refusal := some (.early why)}
    | none =>
      if slotFree then dispatch p state (stamp f)
      else {next := state, refusal := some .contended}

/-- Independent description of the four disjoint receive paths. -/
def ReceiveCase (p : Policy) (state : State) (b : Binding) (inner : Bytes → Bytes)
    (f : Bytes) (free : Bool) (out : Result) : Prop :=
  let checked := verify p.route.kind b inner f
  (member b = false ∧ out = {next := state, refusal := some .undeclaredSource}) ∨
  (member b = true ∧ ∃ why, checked = some why ∧
    out = {next := state, refusal := some (.early why)}) ∨
  (member b = true ∧ checked = none ∧ free = false ∧
    out = {next := state, refusal := some .contended}) ∨
  (member b = true ∧ checked = none ∧ free = true ∧ out = dispatch p state (stamp f))

/-- The byte-driven implementation matches the disjoint precedence relation in both directions. -/
theorem receive_iff (p : Policy) (state : State) (b : Binding) (inner : Bytes → Bytes)
    (f : Bytes) (free : Bool) (out : Result) :
    ReceiveCase p state b inner f free out ↔ out = receive p state b inner f free := by
  cases hm : member b with
  | false => simp [ReceiveCase, receive, hm]
  | true =>
    cases hv : verify p.route.kind b inner f with
    | some why => simp [ReceiveCase, receive, hm, hv]
    | none => cases free <;> simp [ReceiveCase, receive, hm, hv]

/-- Exactly one result satisfies the precedence rules, with one refusal or one delivery. -/
theorem total_deterministic (p : Policy) (state : State) (b : Binding)
    (inner : Bytes → Bytes) (f : Bytes) (free : Bool) :
    ∃ out, ReceiveCase p state b inner f free out ∧
      (out.refusal = none ∨ ∃ why, out.refusal = some why) ∧
      ∀ other, ReceiveCase p state b inner f free other → other = out := by
  simp only [receive_iff]
  refine ⟨_, rfl, ?_, fun _ h => h⟩
  cases (receive p state b inner f free).refusal with
  | none => exact .inl rfl
  | some why => exact .inr ⟨why, rfl⟩

/-- Early refusal cannot acquire a slot or mutate the state, even under contention. -/
theorem early_precedence (p : Policy) (state : State) (b : Binding) (inner : Bytes → Bytes)
    (f : Bytes) (free : Bool) (why : Fault) (declared : member b = true)
    (fault : verify p.route.kind b inner f = some why) :
    receive p state b inner f free = {next := state, refusal := some (.early why)} := by
  simp [receive, declared, fault]

/-- Every delivered frame was verified for this route and judged with the slot available. -/
theorem delivery_checked (p : Policy) (state : State) (b : Binding) (inner : Bytes → Bytes)
    (f : Bytes) (free : Bool) (ok : (receive p state b inner f free).refusal = none) :
    member b = true ∧ verify p.route.kind b inner f = none ∧ free = true ∧
    (dispatch p state (stamp f)).refusal = none := by
  unfold receive at ok
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok <;> simp_all

/-- An in-window repeat cannot be delivered even with a candidate run open. -/
theorem repeat_during_run (p : Policy) (ref : Reference) (prior : Option Run) (c : Nat)
    (lo : ref.window.floor ≤ c) (hi : c ≤ ref.window.high)
    (inside : ref.window.high - c < 64) (seen : bit ref.window (ref.window.high - c) = true) :
    (against p ref prior ⟨c, ref.incarnation⟩).refusal = some .duplicate := by
  simpa [against, classify] using seen_refused p.route ref.window c lo hi inside seen

/-- End-to-end replay exclusion. Even if a higher-priority check masks the repeat code,
a frame carrying an already marked reference counter never reaches delivery. -/
theorem replay_never_delivered (p : Policy) (ref : Reference) (prior : Option Run)
    (b : Binding) (inner : Bytes → Bytes) (f : Bytes) (free : Bool) (c : Nat)
    (observed : stamp f = ⟨c,ref.incarnation⟩)
    (lo : ref.window.floor ≤ c) (hi : c ≤ ref.window.high)
    (inside : ref.window.high - c < 64) (seen : bit ref.window (ref.window.high - c) = true) :
    (receive p (retain ref prior) b inner f free).refusal ≠ none := by
  intro accepted
  have delivered := (delivery_checked _ _ _ _ _ _ accepted).2.2.2
  rw [observed] at delivered
  have repeatCode := repeat_during_run p ref prior c lo hi inside seen
  cases prior <;> simp only [retain, dispatch] at delivered <;>
    rw [repeatCode] at delivered <;> contradiction

/-- Run a checked same-incarnation sequence through the real slot dispatcher. -/
def trace (p : Policy) (i : Nat) (state : State) : List Nat → List (Option Cause) × State
  | [] => ([], state)
  | c :: cs =>
    let step := dispatch p state ⟨c, i⟩
    let rest := trace p i step.next cs
    (step.refusal :: rest.1, rest.2)

-- SPEC-GAP [L03-GAP-03]: count increasing slot-admitted arrivals, not sends.
-- A lost, contended or duplicated frame need not extend a run.
/-- Exactly the remaining strict increases complete a run. Arbitrary forward gaps work. -/
theorem run_completes (p : Policy) (ref : Reference) (i k last final : Nat) (middle : List Nat)
    (eligible : classify p ref i = .candidate)
    (ordered : (last :: (middle ++ [final])).Pairwise (· < ·))
    (budget : k + middle.length + 1 = p.limit.value) :
    trace p i (.resyncing ref ⟨i,k,last⟩) (middle ++ [final]) =
      (List.replicate middle.length (some .resyncPending) ++ [none], (adopt ref ⟨final,i⟩).next) := by
  induction middle generalizing k last with
  | nil =>
    have rising : ¬ final ≤ last := by simp at ordered; omega
    simp only [List.length_nil, Nat.add_zero] at budget
    simp [trace, dispatch, against, eligible, track, rising, budget, adopt]
  | cons c cs ih =>
    rw [List.cons_append, List.pairwise_cons] at ordered
    have rising : ¬ c ≤ last := Nat.not_le.mpr (ordered.1 c (by simp))
    rw [List.length_cons] at budget
    have pending : k + 1 ≠ p.limit.value := by omega
    have tail := ih (k + 1) c ordered.2 (by omega)
    rw [List.cons_append, trace]
    simp only [dispatch, against, eligible, track, ne_eq, not_true_eq_false,
      ite_false, ite_eq_right rising, ite_eq_right pending, tail, List.length_cons,
      List.replicate_succ, List.cons_append]

/-- From a synchronized state, exactly N stale refusals precede delivery N+1.
N is deployment-bounded by 255. The new reference starts at the final counter. -/
theorem bounded_resync (p : Policy) (ref : Reference) (i first final : Nat) (middle : List Nat)
    (eligible : classify p ref i = .candidate)
    (ordered : (first :: (middle ++ [final])).Pairwise (· < ·))
    (count : middle.length + 1 = p.limit.value) :
    p.limit.value ≤ 255 ∧
    trace p i (.synced ref) (first :: (middle ++ [final])) =
      (List.replicate p.limit.value (some .resyncPending) ++ [none],
        .synced {ref with incarnation := i, window := start final}) := by
  refine ⟨p.limit.bounded, ?_⟩
  have tail := run_completes p ref i 0 first final middle eligible ordered (by omega)
  rw [trace]
  simp only [dispatch, against, eligible, track, tail, ← count, List.replicate_succ,
    List.cons_append, adopt]

/-- Joining or adopting also protects its initial counter over an arbitrary history. -/
theorem start_no_replay (r : Route) (c : Nat) (xs : List Nat) :
    (judge r (history r (start c) xs) c).refusal ≠ none := by
  have first : Remembered (start c) c := by simp [Remembered, start, bit]
  have h := remembers_history r _ _ xs first
  unfold judge
  rw [ite_eq_right (Nat.not_lt.mpr h.1)]
  split
  · simp
  split
  · simp
  rw [ite_eq_left (h.2 (by omega))]
  simp

/-- A sender ahead of every adopted incarnation restarts immediately, retiring its reference. -/
theorem restart_immediate (p : Policy) (ref : Reference) (run : Option Run) (s : Stamp)
    (inc : p.increasing = true) (newer : s.incarnation > ref.newest)
    (consistent : ref.incarnation ≤ ref.newest) :
    (against p ref run s).event = .restart ∧
    (against p ref run s).refusal = none ∧
    (against p ref run s).next =
      .synced ⟨s.incarnation, start s.counter, s.incarnation, some ref.incarnation⟩ := by
  simp [against, classify, inc, newer, show s.incarnation ≠ ref.incarnation by omega]

private def requests : Policy := ⟨.request, false, false, ⟨2, by decide, by decide⟩⟩
private def strictRPC := {requests with increasing := true, strict := true}
private def base : Reference := ⟨8, start 100, 8, some 7⟩
private def gapWindow := (judge .request (start 100) 164).window
private def demo : Binding := ⟨⟨"client",1,1,1,0⟩, [], none, 17, [17]⟩
private def packet : Bytes := (sealFrame ⟨17,4,0,8⟩ true [1,2]).getD []

#guard (configure none).map Limit.value == some 2
#guard (configure (some 0)).isNone && (configure (some 256)).isNone
#guard (configure (some 255)).isSome
#guard (judge .request gapWindow 99).refusal == some .belowFloor
#guard (judge .request gapWindow 100).refusal == some .outOfWindow
#guard (judge .request gapWindow 101).refusal == none
#guard (judge .request gapWindow 101).window.high == 164
#guard (judge .topic gapWindow 101).refusal == some .lateTopic
#guard (judge .topic (judge .topic gapWindow 101).window 101).refusal == some .duplicate
#guard (judge .request (start 100) 200).lost == 36
#guard evicted (judge .topic (start 100) 200).window 64 == 63
#guard (dispatch strictRPC (.synced base) ⟨99,7⟩).refusal == some .retired
#guard (dispatch strictRPC (.synced base) ⟨99,6⟩).refusal == some .older
#guard (dispatch strictRPC (.synced base) ⟨0,9⟩).event == .restart
#guard (dispatch {strictRPC with strict := false} (.synced base) ⟨0,7⟩).refusal == some .stale
#guard (trace requests 9 (.synced base) [2,2,1,4,7]).1 ==
  [some .resyncPending, some .resyncPending, some .resyncPending, some .resyncPending, none]
#guard (trace requests 9 (.synced base) [2,4,7,7]).1 ==
  [some .resyncPending, some .resyncPending, none, some .duplicate]
#guard (receive requests .init demo id packet true).event == .join
#guard (receive requests .init demo id packet false).refusal == some .contended
#guard (receive requests .init {demo with expected := 0} id packet false).refusal ==
  some (.early .identityMismatch)
#guard (receive requests .init {demo with declaredIDs := []} id [] false).refusal ==
  some (.early .corrupt)
#guard (receive requests .init {demo with rawSource := {demo.rawSource with authority := ""}} id [] false).refusal ==
  some .undeclaredSource
#guard (receive requests (receive requests .init demo id packet true).next demo id packet true).refusal ==
  some .duplicate

-- SPEC-GAP [L03-GAP-04]: a new epoch forgets prior counters. Non-strict resync
-- may readopt an old incarnation, so zero replay is scoped to one reference epoch.
private def away := (trace requests 9 (.synced base) [0,1,2]).2
#guard (trace requests 8 away [98,99,100]).1 == [some .resyncPending, some .resyncPending, none]

-- SPEC-GAP [L03-GAP-05]: no-lockout requires a progress assumption. A finite
-- descending permutation cannot supply the required strict increases.
#guard (trace requests 9 (.synced base) [3,2,1,0]).1 == List.replicate 4 (some .resyncPending)

end UPProtocol.Wires.Replay
