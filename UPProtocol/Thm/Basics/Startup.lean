import UPProtocol.Spec.Basics.Startup

/-!
# Placement, sealing and outstanding backing

## Main definitions
`step` orders events for one memory. `report` separates linked storage and retained bytes.

## Main theorems
`placement_fits`, `admission_cutoff`, `permanent`, `late_retained` and `cap_lower_bound`.
From `Memory.initial`: `initial_reachable_separate` and `initial_budget`.
Target layout: `fitsOn_bounds`, `layout_trace`, `reachable_within_layout` and
`sufficient_outside_layout`.

## up-spec References
basics/resources/startup-memory.adoc:88–100,174–196,335–350,400–403,
`req~sdk-memory-static~2`, `req~sdk-memory-minimal-origin~1`,
`req~sdk-memory-within-region~1`, `req~sdk-memory-region-checked~1`,
`req~sdk-memory-region-resident~1`, `req~sdk-memory-heap-origin~1`,
`req~sdk-memory-placement-arithmetic-checked~2`,
basics/resources/startup-sealing.adoc:95–98,282,577–590,689–769,
`req~sdk-memory-sealing-found-refused~1`, `req~sdk-memory-sealing-unlinked-retained~1`,
`req~sdk-memory-sealing-fixed-figures-reported~1`,
basics/resources/startup-capacities.adoc:291–304,553–555,589–605,678–680,
`req~sdk-memory-placement-within-computation~1`, `def~sdk-memory-capacity-sufficiency~1`,
`req~sdk-memory-computed-storage-from-load~2`, `req~sdk-memory-figures-unestablished~1`.
-/

namespace UPProtocol.Basics.Startup

/-- A successful reservation fits a particular region and overlaps no earlier object. -/
theorem placement_fits (f g : Figures) (o : Object) (h : reserve? f o = some g) :
    (∃ r ∈ f.regions, fits o r) ∧ (∀ p ∈ f.objects, separate o p) ∧ o ∈ g.objects := by
  simp [reserve?] at h
  obtain ⟨⟨⟨fit, free⟩, _⟩, rfl⟩ := h
  exact ⟨fit, free, List.mem_cons_self⟩

/-- A layout-checked reservation is a `reserve?` reservation in a region that the figures'
target layout can address. -/
theorem reserveOn_some (f g : Figures) (o : Object) (h : reserveOn? f o = some g) :
    reserve? f o = some g ∧ ∃ r ∈ f.regions, fitsOn f.layout o r := by
  unfold reserveOn? at h
  split at h
  · rename_i hit
    obtain ⟨r, hr, fit⟩ := List.any_eq_true.mp hit
    exact ⟨h, r, hr, of_decide_eq_true fit⟩
  · cases h

/-- Whatever `reserve?` refuses, the layout-checked reservation refuses too. -/
theorem reserveOn_none (f : Figures) (o : Object) (h : reserve? f o = none) :
    reserveOn? f o = none := by
  unfold reserveOn?
  split
  · exact h
  · rfl

/-- Retaining a region outside the target layout leaves the linked figures untouched. -/
theorem retainOutside_linked (s : Memory) (id : Nat) (q : Request) (r : Region) (abort : Bool) :
    (retainOutside s id q r abort).linked = s.linked := rfl

/-- A refused or uninitialized object cannot be exposed. -/
theorem no_exposure (s : Memory) (p : Nat) (h : s.stage p ≠ some .ready) :
    reachable s p = false := by simp [reachable, h]

/-- Observing sealing before the deciding step forces refusal without a reservation. -/
theorem observed_refusal (s : Memory) (o : Object) (h : s.stage o.id = some .active)
    (seen : o.id ∈ s.seen) :
    decidePlacement s o = mark s o.id .sealed := by simp [decidePlacement, h, seen]

/-- Once sealing starts, no provider admission can change any state. -/
theorem admission_cutoff (s : Memory) (p id src : Nat) (h : s.phase ≠ .openMemory) :
    admitRequest s p id src = s := by simp [admitRequest, h]

/-- A completed request cannot be handled twice or discharge a distinct outstanding request. -/
theorem handled_once (s : Memory) (i : Nat) (abort : Bool) (h : i ∈ s.handled) :
    handle s i abort = s := by
  unfold handle
  split <;> simp [h]

/-- A second return for the same unresolved request cannot overwrite its first region. -/
theorem no_replay (s : Memory) (i p provider src : Nat) (r : Region) (orig : Origin)
    (contract : Option BackingSource) (a : Arrival)
    (h : s.pending.lookup i = some ⟨p, provider, .region r, orig, contract⟩) :
    arrive s i src a = s := by simp [arrive, h]

/-- Handling an unlinked result after completion retains bytes, names the refused placement, and
preserves the originating provider, origin, contract and grant metadata in `history`. -/
theorem late_retained (s : Memory) (i p provider : Nat) (r : Region) (orig : Origin)
    (contract : Option BackingSource) (fin : s.phase = .frozen)
    (arrival : s.pending.lookup i = some ⟨p, provider, .region r, orig, contract⟩)
    (live : i ∉ s.handled) (owner : s.stage p = some (.waiting i)) :
    let t := handle s i false
    t.stage p = some .unlinked ∧ t.linked = s.linked ∧
    t.retained = (i, r) :: s.retained ∧ i ∈ t.handled ∧
    ⟨i, p, provider, orig, contract, some r, .retained r.id⟩ ∈ t.history := by
  simp [handle, arrival, live, owner, resolve, retainOutside, fin, mark, retire]

/-- A saturated reading, even at exact equality, certifies only a lower bound. -/
theorem cap_lower_bound (s : Memory) (cap : Nat)
    (h : cap ≤ (s.retained.map (·.2.size)).sum) :
    (report s cap).lowerBound ∧ (report s cap).bytes = cap := by
  simp [report, h, Nat.min_eq_right h]

/-- Finality requires both sealing and completion of every outstanding handler. -/
theorem final_observation (s : Memory) (cap : Nat) :
    (report s cap).final ↔ s.phase ≠ .openMemory ∧ s.pending = [] := by simp [report]

/-- Every event, including a callback already in progress, preserves sealed figures. -/
theorem frozen_step (s : Memory) (e : Event) (h : s.phase = .frozen) :
    (advance s e).phase = .frozen ∧ (advance s e).linked = s.linked := by
  cases e <;>
    simp [advance, step, beginResult, outcome, beginPlacement, admitRequest, arrive,
      handle, decidePlacement, h]
  all_goals
    repeat' first | split | (simp [resolve, retainOutside, mark, retire, h]; done)
    all_goals simp [resolve, mark, retire, h] <;> split <;> grind

/-- Arbitrarily long finite suffixes can change retention but never reopen or relink. -/
theorem permanent (s : Memory) (events : List Event) (h : s.phase = .frozen) :
    (events.foldl advance s).phase = .frozen ∧ (events.foldl advance s).linked = s.linked := by
  induction events generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons e es ih =>
    obtain ⟨phase, same⟩ := frozen_step s e h
    obtain ⟨last, rest⟩ := ih _ phase
    exact ⟨last, rest.trans same⟩

/-- A decision that cannot fit refuses by name and creates no reachable value. -/
theorem failed_fit (s : Memory) (o : Object) (active : s.stage o.id = some .active)
    (before : s.phase ≠ .frozen) (unseen : o.id ∉ s.seen) (miss : reserve? s.linked o = none) :
    let u := decidePlacement s o
    u.stage o.id = some .noSpace ∧ u.linked = s.linked ∧ reachable u o.id = false := by
  simp [decidePlacement, active, before, unseen, reserveOn_none _ _ miss, mark, reachable]

/-- A successful layout-checked decision followed by initialization exposes a fitting, disjoint
object. -/
theorem initialized_fit (s : Memory) (o : Object) (f : Figures)
    (active : s.stage o.id = some .active) (before : s.phase ≠ .frozen) (unseen : o.id ∉ s.seen)
    (fit : reserveOn? s.linked o = some f) :
    let u := decidePlacement s o
    reachable u o.id = false ∧ reachable (advance u (.initialize o.id)) o.id ∧
    (∃ r ∈ s.linked.regions, fits o r) ∧ ∀ p ∈ s.linked.objects, separate o p := by
  obtain ⟨region, disjoint, recorded⟩ := placement_fits _ _ _ (reserveOn_some _ _ _ fit).1
  have found : f.objects.any (·.id == o.id) := List.any_eq_true.mpr ⟨o, recorded, by simp⟩
  simp [decidePlacement, active, before, unseen, fit, mark, reachable, advance, step,
    outcome, found]
  exact ⟨region, disjoint⟩

/-- Named results and the state projection describe the same execution. -/
theorem run_state (s : Memory) (es : List Event) : (run s es).1 = es.foldl advance s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (advance s e)

/-- Any ordered call beginning after the cut is refused with zero state changes. -/
theorem ordered_begin (s : Memory) (p : Nat) (h : s.phase ≠ .openMemory) :
    step s (.beginOp p) = (s, some .sealed) := by
  cases hp : s.phase <;> simp_all [step, beginResult, beginPlacement]

/-- Even a concurrent begin cannot pass a completed cut. -/
theorem frozen_begin (s : Memory) (p : Nat) (h : s.phase = .frozen) :
    step s (.raceBegin p) = (s, some .sealed) := by
  simp [step, beginResult, beginPlacement, h]

/-- An unordered, fresh begin can still proceed during sealing. -/
theorem concurrent_begin (s : Memory) (p : Nat) (h : s.phase = .sealing)
    (fresh : s.stage p = none) : step s (.raceBegin p) = (mark s p .active, some .active) := by
  simp [step, beginResult, beginPlacement, h, fresh]

/-- A pre-decision observation affects only call history, even on the refusal step. -/
theorem observation_preserves (s : Memory) (o : Object) (h : s.phase ≠ .openMemory)
    (active : s.stage o.id = some .active) :
    let t := step (advance s (.observe o.id)) (.place o)
    recorded t.1 = recorded s ∧ t.2 = some .sealed := by
  simp [advance, step, outcome, decidePlacement, h, active, mark, recorded]

/-- An in-progress cut withholds linked figures, even if the retained total is already final. -/
theorem report_pending (s : Memory) (cap : Nat) (h : s.phase = .sealing) :
    (report s cap).linked = none ∧ ((report s cap).final ↔ s.pending = []) := by
  simp [report, h]

/-- A linked report observing start is either pending or agrees with every later report. -/
theorem report_stable (s : Memory) (cap : Nat) (es : List Event) (begun : s.phase ≠ .openMemory)
    (f : Figures) (shown : (report s cap).linked = some f) :
    (report (run s es).1 cap).linked = some f ∧ (run s es).1.linked = f := by
  have frozen : s.phase = .frozen := by
    cases h : s.phase <;> simp_all [report]
  obtain ⟨phase, same⟩ := permanent s es frozen
  simp [report, frozen] at shown
  simp [report, run_state, phase, same, shown]

/-- Every recorded reservation has backing which passed intake and object checks. -/
def Backed (f : Figures) : Prop :=
  ∀ o ∈ f.objects, ∃ r ∈ f.regions, fits o r

private theorem decide_backed (s : Memory) (o : Object) (h : Backed s.linked) :
    Backed (decidePlacement s o).linked := by
  unfold decidePlacement
  split
  · exact h
  split
  · exact h
  split
  · exact h
  · rename_i f ok
    replace ok := (reserveOn_some _ _ _ ok).1
    have fit := (placement_fits _ _ _ ok).1
    unfold reserve? at ok
    split at ok <;> cases ok
    exact List.forall_mem_cons.mpr ⟨fit, h⟩

private theorem resolve_backed (s : Memory) (i : Nat) (q : Request) (abort : Bool)
    (h : Backed s.linked) : Backed (resolve s i q abort).linked := by
  unfold resolve
  dsimp only
  split
  · split <;> exact h
  · exact h
  · split
    · exact h
    · intro o mem
      obtain ⟨r, hr, fit⟩ := h o mem
      exact ⟨r, List.mem_cons_of_mem _ hr, fit⟩

/-- Reordering returns, observations and initialization preserves the backing invariant. -/
theorem backed_step (s : Memory) (e : Event) (h : Backed s.linked) :
    Backed (advance s e).linked := by
  cases e with
  | place o => exact decide_backed s o h
  | finish i abort =>
    change Backed (handle s i abort).linked
    unfold handle
    repeat' first
      | exact h
      | exact resolve_backed _ _ _ _ h
      | split
  | _ =>
    simp only [advance, step, outcome, beginResult, beginPlacement, admitRequest, arrive]
    all_goals repeat' first | exact h | split

/-- From checked initial backing, every reachable object fits a non-null admitted region. -/
theorem reachable_intake (s : Memory) (es : List Event) (p : Nat) (h : Backed s.linked)
    (ready : reachable (run s es).1 p) :
    ∃ o ∈ (run s es).1.linked.objects, o.id = p ∧
      ∃ r ∈ (run s es).1.linked.regions, admitted r ∧ fits o r := by
  rw [run_state] at ready ⊢
  have safe : Backed (es.foldl advance s).linked := by
    clear ready
    induction es generalizing s with
    | nil => exact h
    | cons e _ ih => exact ih _ (backed_step _ _ h)
  simp [reachable] at ready
  obtain ⟨o, mem, id⟩ := ready.2
  obtain ⟨r, hr, fit⟩ := safe o mem
  exact ⟨o, mem, id, r, hr, fit.1, fit⟩

/-- Any unknown deployment factor precludes a numeric upper bound. -/
theorem unbounded_forecast (xs : List (Option Nat)) (h : none ∈ xs) :
    retainedForecast xs = none := by
  have bad : xs.mapM id = none := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      cases x
      · rfl
      · simp at h
        rw [List.mapM_cons, ih h]
        rfl
  simp [retainedForecast, bad]

/-- A successful reservation preserves the original ceiling, including earlier bookkeeping. -/
theorem reserve_bounded (f g : Figures) (o : Object) (ok : reserve? f o = some g) :
    g.budget = f.budget ∧ reservedBytes g ≤ f.budget := by
  simp [reserve?] at ok
  obtain ⟨⟨_, bound⟩, rfl⟩ := ok
  simp [reservedBytes] at bound ⊢
  omega

/-- Even region bookkeeping must fit the same placement ceiling. -/
theorem link_bounded (f : Figures) (r : Region) (h : linkable f r) :
    reservedBytes { f with regions := r :: f.regions } ≤ f.budget := by
  simp [linkable] at h
  have bound := h.1.2
  simp [reservedBytes] at bound ⊢
  omega

private theorem placement_budget (s : Memory) (o : Object)
    (h : reservedBytes s.linked ≤ s.linked.budget) :
    let f := (decidePlacement s o).linked
    f.budget = s.linked.budget ∧ reservedBytes f ≤ s.linked.budget := by
  unfold decidePlacement
  repeat' first | exact ⟨rfl, h⟩ | split
  exact reserve_bounded _ _ _ (reserveOn_some _ _ _ (by assumption)).1

private theorem handler_budget (s : Memory) (i : Nat) (q : Request) (abort : Bool)
    (h : reservedBytes s.linked ≤ s.linked.budget) :
    let f := (resolve s i q abort).linked
    f.budget = s.linked.budget ∧ reservedBytes f ≤ s.linked.budget := by
  unfold resolve
  dsimp only
  repeat' first | exact ⟨rfl, h⟩ | split
  exact ⟨rfl, link_bounded _ _ (by grind)⟩

/-- Every interleaving preserves the original deployment ceiling. -/
theorem budget_trace (s : Memory) (es : List Event) (h : reservedBytes s.linked ≤ s.linked.budget) :
    let f := (run s es).1.linked
    f.budget = s.linked.budget ∧ reservedBytes f ≤ s.linked.budget := by
  induction es generalizing s with
  | nil => exact ⟨rfl, h⟩
  | cons e es ih =>
    have ok : (advance s e).linked.budget = s.linked.budget ∧
        reservedBytes (advance s e).linked ≤ s.linked.budget := by
      cases e with
      | place o => exact placement_budget s o h
      | finish i abort =>
        simp only [advance, step, handle]
        repeat' first | exact ⟨rfl, h⟩ | exact handler_budget _ _ _ _ h | split
      | _ =>
        simp only [advance, step, outcome, beginResult, beginPlacement, admitRequest, arrive]
        all_goals repeat' first | exact ⟨rfl, h⟩ | split
    have tail := ih (advance s e) (ok.1.symm ▸ ok.2)
    exact ⟨tail.1.trans ok.1, Nat.le_trans tail.2 (Nat.le_of_eq ok.1)⟩

/-- Separation is symmetric in its two objects. -/
theorem separate_symm {o p : Object} (h : separate o p) : separate p o :=
  ⟨Ne.symm h.1, h.2.symm⟩

/-- Two distinct members of a pairwise separate list are separate. -/
private theorem pairwise_members {xs : List Object} (h : xs.Pairwise separate) {o o' : Object}
    (mo : o ∈ xs) (mo' : o' ∈ xs) (diff : o ≠ o') : separate o o' := by
  induction xs with
  | nil => cases mo
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp mo with eo | ro <;> rcases List.mem_cons.mp mo' with eo' | ro'
    · exact absurd (eo.trans eo'.symm) diff
    · rw [eo]; exact head _ ro'
    · rw [eo']; exact separate_symm (head _ ro)
    · exact ih tail ro ro'

/-- Pairwise disjoint reservations with unique identities. -/
def Disjoint (f : Figures) : Prop := f.objects.Pairwise separate

/-- Handling a provider result never changes the recorded reservations. -/
private theorem resolve_objects (s : Memory) (i : Nat) (q : Request) (abort : Bool) :
    (resolve s i q abort).linked.objects = s.linked.objects := by
  unfold resolve
  dsimp only
  split
  · split <;> rfl
  · rfl
  · split <;> rfl

private theorem decide_disjoint (s : Memory) (o : Object) (h : Disjoint s.linked) :
    Disjoint (decidePlacement s o).linked := by
  unfold decidePlacement
  split
  · exact h
  split
  · exact h
  split
  · exact h
  · rename_i f ok
    replace ok := (reserveOn_some _ _ _ ok).1
    have free := (placement_fits _ _ _ ok).2.1
    unfold reserve? at ok
    split at ok <;> cases ok
    exact List.pairwise_cons.mpr ⟨free, h⟩

/-- Every event preserves pairwise separation of recorded reservations. -/
theorem disjoint_step (s : Memory) (e : Event) (h : Disjoint s.linked) :
    Disjoint (advance s e).linked := by
  cases e with
  | place o => exact decide_disjoint s o h
  | finish i abort =>
    change Disjoint (handle s i abort).linked
    unfold handle
    repeat' first
      | exact h
      | (unfold Disjoint; rw [resolve_objects]; exact h)
      | split
  | _ =>
    simp only [advance, step, outcome, beginResult, beginPlacement, admitRequest, arrive]
    all_goals repeat' first | exact h | split

/-- The checked initializer satisfies backing, separation and the computed ceiling. -/
theorem initial_well_formed (load : Load)
    (pol : OriginPolicy) (sources : List BackingSource) :
    Backed (Memory.initial load pol sources).linked ∧
      Disjoint (Memory.initial load pol sources).linked ∧
      reservedBytes (Memory.initial load pol sources).linked ≤
        (Memory.initial load pol sources).linked.budget := by
  refine ⟨fun _ mem => by simp [Memory.initial] at mem, by simp [Disjoint, Memory.initial], ?_⟩
  simp [reservedBytes, Memory.initial]

/-- Separation holds along every trace from a disjoint start. -/
theorem disjoint_trace (s : Memory) (es : List Event) (h : Disjoint s.linked) :
    Disjoint (run s es).1.linked := by
  rw [run_state]
  induction es generalizing s with
  | nil => exact h
  | cons e _ ih => exact ih _ (disjoint_step _ _ h)

/-- From the well-formed initializer, two distinct reachable objects occupy
separate extents with distinct identities, whatever the interleaving. -/
theorem initial_reachable_separate (load : Load)
    (pol : OriginPolicy) (sources : List BackingSource) (es : List Event) (p q : Nat) (ne : p ≠ q)
    (hp : reachable (run (Memory.initial load pol sources) es).1 p)
    (hq : reachable (run (Memory.initial load pol sources) es).1 q) :
    ∃ o ∈ (run (Memory.initial load pol sources) es).1.linked.objects,
      ∃ o' ∈ (run (Memory.initial load pol sources) es).1.linked.objects,
        o.id = p ∧ o'.id = q ∧ separate o o' := by
  have dis := disjoint_trace _ es (initial_well_formed load pol sources).2.1
  simp [reachable] at hp hq
  obtain ⟨o, mo, io⟩ := hp.2
  obtain ⟨o', mo', io'⟩ := hq.2
  have diff : o ≠ o' := by
    intro eq
    subst eq
    exact ne (io.symm.trans io')
  exact ⟨o, mo, o', mo', io, io', pairwise_members dis mo mo' diff⟩

/-- Along every trace from the initializer, reserved bytes stay within the computed
deployment budget `placedBudget load`, never a caller-chosen ceiling. -/
theorem initial_budget (load : Load)
    (pol : OriginPolicy) (sources : List BackingSource) (es : List Event) :
    reservedBytes (run (Memory.initial load pol sources) es).1.linked ≤ placedBudget load := by
  have h := budget_trace (Memory.initial load pol sources) es
    (initial_well_formed load pol sources).2.2
  simpa [Memory.initial] using h.2

/-- Every reachable object from the initializer fits an admitted region. -/
theorem initial_reachable_intake (load : Load)
    (pol : OriginPolicy) (sources : List BackingSource) (es : List Event) (p : Nat)
    (ready : reachable (run (Memory.initial load pol sources) es).1 p) :
    ∃ o ∈ (run (Memory.initial load pol sources) es).1.linked.objects, o.id = p ∧
      ∃ r ∈ (run (Memory.initial load pol sources) es).1.linked.regions, admitted r ∧ fits o r :=
  reachable_intake _ es p (initial_well_formed load pol sources).1 ready

/-- `Load.add` is commutative, so simultaneous joint demand does not depend on setup order. -/
theorem load_add_comm (a b : Load) : Load.add a b = Load.add b a := by
  cases a; cases b
  simp [Load.add, Nat.add_comm]

/-- `Load.add` is associative. -/
theorem load_add_assoc (a b c : Load) : Load.add (Load.add a b) c = Load.add a (Load.add b c) := by
  cases a; cases b; cases c
  simp [Load.add, Nat.add_assoc]

/-- `Load.zero` is a left identity for `Load.add`. -/
theorem load_zero_add (a : Load) : Load.add Load.zero a = a := by
  cases a; simp [Load.zero, Load.add]

/-- Folding `Load.add` shifts an initial accumulator to the outside. -/
private theorem foldl_load_add (acc : Load) (ls : List Load) :
    ls.foldl Load.add acc = Load.add acc (Load.sum ls) := by
  induction ls generalizing acc with
  | nil =>
    cases acc
    simp [Load.sum, Load.zero, Load.add]
  | cons x xs ih =>
    simp only [Load.sum, List.foldl_cons] at *
    rw [ih (Load.add acc x), ih (Load.add Load.zero x), load_zero_add, load_add_assoc]

/-- Simultaneous joint demand is invariant under any permutation of setups sharing a memory.
-/
theorem load_sum_perm {xs ys : List Load} (h : xs.Perm ys) : Load.sum xs = Load.sum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [Load.sum, List.foldl_cons, load_zero_add]
    rw [foldl_load_add, foldl_load_add, ih]
  | swap x y zs =>
    simp only [Load.sum, List.foldl_cons, load_zero_add]
    rw [foldl_load_add, foldl_load_add, load_add_comm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Empty storage (such as `Memory.initial load`) never satisfies `coversLoad`, regardless of its
computed budget (`req~sdk-memory-static~2`). -/
theorem empty_not_coversLoad (budget : Nat) (load : Load) :
    coversLoad { budget, regions := [], objects := [] } load = false := by
  simp [coversLoad, bytesKind]

/-- `Memory.initial` is empty and therefore never passes `coversLoad` on its own. -/
theorem initial_not_coversLoad (load : Load) :
    coversLoad (Memory.initial load).linked load = false :=
  empty_not_coversLoad (placedBudget load) load

/-- Static-only startup rejects every heap-origin source, declared provider, and undeclared heap
(`req~sdk-memory-minimal-origin~1`). -/
theorem static_only_rejects_heap (pol : OriginPolicy) (h : pol.staticOnly = true) (id : Nat) :
    pol.permits .staticNonHeap = true ∧
    pol.permits (.heapSource id) = false ∧
    pol.permits (.declaredProvider id) = false ∧
    pol.permits .undeclaredHeap = false := by
  simp [OriginPolicy.permits, h]

/-- Heap-backed startup admits only static/caller non-heap memory, configured heap sources, and
configuration-declared providers; undeclared heap suppliers are always refused (
`req~sdk-memory-heap-origin~1`). -/
theorem heap_origin_policy_exact (pol : OriginPolicy) (id : Nat) :
    pol.permits .undeclaredHeap = false ∧
    (pol.permits (.declaredProvider id) = true ↔
      pol.staticOnly = false ∧ id ∈ pol.declaredProviders) ∧
    (pol.permits (.heapSource id) = true ↔
      pol.staticOnly = false ∧ id ∈ pol.heapSources) := by
  simp [OriginPolicy.permits]

/-- Unconfigured or forbidden-origin sources are refused at `admitRequest` without modifying state.
-/
theorem unpermitted_source_refused (s : Memory) (p id source : Nat)
    (h : ∀ src ∈ s.sources, src.id = source → s.originPolicy.permits src.origin = false) :
    admitRequest s p id source = s := by
  unfold admitRequest
  split
  · cases hf : s.sources.find? (fun src => src.id == source) with
    | none => rfl
    | some src =>
      have hm := List.mem_of_find?_eq_some hf
      have hid : src.id = source := by simpa using List.find?_some hf
      simp [Memory.selects, h src hm hid]
  · rfl

/-- The same initialization event works before or after sealing, including on an already
ready placement. An interrupted reservation cannot satisfy the filter. -/
theorem usable_completion (m : Memory) (o : Object) (h : o ∈ (usable m).objects) :
    reachable (advance m (.initialize o.id)) o.id := by
  obtain ⟨mem, stage⟩ := List.mem_filter.mp h
  have present : m.linked.objects.any (·.id == o.id) :=
    List.any_eq_true.mpr ⟨o, mem, by simp⟩
  simp at stage
  rcases stage with h | h <;> simp [reachable, advance, step, outcome, h, mark, present]

/-- Starting and completing the seal before initialization preserves the completion path. -/
theorem usable_after_cut (m : Memory) (o : Object) (h : o ∈ (usable m).objects) :
    reachable (advance (advance (advance m .startSeal) .complete) (.initialize o.id)) o.id := by
  apply usable_completion
  cases phase : m.phase <;> simpa [advance, step, phase, usable] using h

/-- Request admission fixes the selected contract, key and origin in the pending entry. -/
theorem admitted_request (m : Memory) (p id key : Nat) (ok : admitRequest m p id key ≠ m) :
    ∃ src, m.selects key src.origin src ∧
      (admitRequest m p id key).pending.lookup id =
        some ⟨p, key, .outstanding, src.origin, some src⟩ := by
  unfold admitRequest at ok ⊢
  split at ok
  · rename_i eligible
    split at ok
    · split at ok
      · rename_i src _ selected
        exact ⟨src, selected, by simp [eligible, selected]⟩
      · contradiction
    · contradiction
  · contradiction

/-- A selected contract cannot be attributed to another source or a disallowed origin. -/
theorem selected_identity (m : Memory) (id : Nat) (orig : Origin) (src : BackingSource)
    (h : m.selects id orig src) :
    src.id = id ∧ src.origin = orig ∧ orig.matchesKey id ∧ m.originPolicy.permits orig ∧
      m.sources.filter (·.id == id) = [src] := by
  simp [Memory.selects] at h
  exact ⟨h.1.1.2, h.1.2, h.1.1.1.2, h.1.1.1.1, h.2⟩

/-- A non-static linked grant must match the exact handled region, not just its identifier. -/
theorem heap_grant_witness (m : Memory) (r : Region) (heap : r.origin ≠ .staticNonHeap)
    (h : grantBacked m r) :
    ∃ rec ∈ m.history, rec.outcome = .linked r.id ∧ rec.grant = some r ∧
      rec.origin = r.origin ∧
        ∃ src, rec.contract = some src ∧ m.selects rec.provider r.origin src := by
    simp [grantBacked, heap, List.any_eq_true, and_assoc] at h
    obtain ⟨rec, mem, outcome, grant, orig, src⟩ := h.2
    refine ⟨rec, mem, outcome, grant, orig, ?_⟩
    cases hk : rec.contract with
    | none => simp [hk] at src
    | some x => exact ⟨x, rfl, by simpa [hk] using src⟩

/-- Helper placing `count` consecutive aligned disjoint objects of resource kind `k`. -/
def placeSeries (regionId startId offset size align count : Nat) (k : ResourceKind) :
    List Object × Nat × Nat :=
  let objs := (List.range count).map fun i =>
    ⟨startId + i, regionId, offset + i * size, size, align, k⟩
  (objs, startId + count, offset + count * size)

/-- Construct genuinely backed, 16-byte-aligned disjoint physical `Figures` covering `load` inside
one admitted region of size `placedBudget load + extraBudget` (when `base` is positive and
16-byte aligned and `load.destructionBytes` is 16-byte aligned). -/
def backedFigures (load : Load) (base : Nat := 4096) (extraBudget : Nat := 0)
    (origin : Origin := .staticNonHeap) : Figures :=
  let regId := 1
  let (qObjs, id1, off1) := placeSeries regId 1 base 256 16 load.queued .queuedFrame
  let (rObjs, id2, off2) := placeSeries regId id1 off1 256 16 load.retained .retainedFrame
  let (aObjs, id3, off3) := placeSeries regId id2 off2 64 16 load.registrations .registrationEntry
  let (cObjs, id4, off4) := placeSeries regId id3 off3 48 16 load.calls .callEntry
  let (pObjs, id5, off5) := placeSeries regId id4 off4 32 16 load.peers .peerEntry
  let (dObjs, id6, off6) := placeSeries regId id5 off5 32 16 load.releases .releaseEntry
  let (destObjs, id7, off7) :=
    if 0 < load.destructionBytes then
      let alignedDest := ((load.destructionBytes + 15) / 16) * 16
      ([⟨id6, regId, off6, load.destructionBytes, 16, .destructionBacklog⟩],
        id6 + 1, off6 + alignedDest)
    else ([], id6, off6)
  let hdrObj : Object := ⟨id7, regId, off7, 72, 16, .tableHeader⟩
  let endOff := off7 + 72
  let minSize := max (placedBudget load + extraBudget) (((endOff - base + 15) / 16) * 16)
  let reg : Region :=
    ⟨regId, base, minSize, 0, ⟨minSize, minSize, 16, true, false, true⟩, origin⟩
  { budget := placedBudget load + extraBudget
    regions := [reg]
    objects := qObjs ++ rObjs ++ aObjs ++ cObjs ++ pObjs ++ dObjs ++ destObjs ++ [hdrObj] }

/-- A prelinked test layout whose actual objects have completed initialization. -/
def backedMemory (l : Load) : Memory :=
  let f := backedFigures l
  { linked := f, stage := fun id =>
      if f.objects.any (·.id == id) then some .ready else none }

section OriginRegressions

private def calmEnd : Heap.Ending := ⟨some false, some false⟩
private def calmPol : Heap.Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    calmEnd, calmEnd, calmEnd, some [1]⟩
private def regIntake : Intake := ⟨32, 4096, 16, true, false, true⟩
private def src998 : BackingSource := ⟨998, .declaredProvider 998, calmPol, calmPol⟩
private def src999 : BackingSource := ⟨999, .declaredProvider 999, calmPol, calmPol⟩
private def heapPol : OriginPolicy :=
  { staticOnly := false, heapSources := [], declaredProviders := [998, 999] }
private def regFrom (orig : Origin) : Region := ⟨1, 4096, 2048, 0, regIntake, orig⟩

-- Two traces requesting identical backing from providers 998 and 999 retain distinct
-- provenance in `recorded`; static-only rejects both; undeclared provider 777 is refused; a
-- returned region claiming an undeclared heap origin is never linked.
#guard
  let m998 := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ heapPol [src998, src999])
    [.beginOp 1, .request 1 10 998, .returned 10 998 (.region (regFrom (.declaredProvider 998))),
     .finish 10 false]).1
  let m999 := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ heapPol [src998, src999])
    [.beginOp 1, .request 1 10 999, .returned 10 999 (.region (regFrom (.declaredProvider 999))),
     .finish 10 false]).1
  let mStatic := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ { staticOnly := true } [src998])
    [.beginOp 1, .request 1 10 998]).1
  let mUndecl := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ heapPol [src998])
    [.beginOp 1, .request 1 10 777]).1
  let mSpoof := (run (Memory.initial ⟨4, 0, 0, 0, 0, 0, 0⟩ heapPol [src998])
    [.beginOp 1, .request 1 10 998, .returned 10 998 (.region (regFrom .undeclaredHeap)),
     .finish 10 false]).1
  recorded m998 != recorded m999 &&
    m998.history == [⟨10, 1, 998, .declaredProvider 998, some src998,
      some (regFrom (.declaredProvider 998)), .linked 1⟩] &&
    m999.history == [⟨10, 1, 999, .declaredProvider 999, some src999,
      some (regFrom (.declaredProvider 999)), .linked 1⟩] &&
    mStatic.pending.isEmpty && mUndecl.pending.isEmpty &&
    mSpoof.linked.regions.isEmpty && mSpoof.stage 1 == some .unlinked

private def demandOne : Load := { Load.zero with queued := 1 }
private def setupTrace : List Event :=
  [.beginOp 1, .request 1 10 998, .returned 10 998 (.region (regFrom (.declaredProvider 998))),
   .finish 10 false, .place ⟨1, 1, 4096, 256, 16, .queuedFrame⟩, .initialize 1,
   .beginOp 2, .place ⟨2, 1, 4352, 72, 16, .tableHeader⟩, .startSeal, .complete, .initialize 2]

/-- A configured initializer attains both reachability premises with a nonzero charge. -/
theorem configured_reachable :
    let m := (run (Memory.initial demandOne heapPol [src998]) setupTrace).1
    reachable m 1 ∧ reachable m 2 ∧ reservedBytes m.linked = 328 ∧ sufficient m demandOne := by
  decide

/-- Instantiate all three initializer theorems with two reachable placements after sealing. -/
theorem configured_intake_and_separation :
    let m := (run (Memory.initial demandOne heapPol [src998]) setupTrace).1
    (∃ o ∈ m.linked.objects, ∃ p ∈ m.linked.objects, o.id = 1 ∧ p.id = 2 ∧ separate o p) ∧
    (∃ o ∈ m.linked.objects, o.id = 1 ∧ ∃ r ∈ m.linked.regions, admitted r ∧ fits o r) ∧
    0 < reservedBytes m.linked ∧ reservedBytes m.linked ≤ placedBudget demandOne := by
  have h := configured_reachable
  exact ⟨initial_reachable_separate _ _ _ _ 1 2 (by decide) h.1 h.2.1,
    initial_reachable_intake _ _ _ _ 1 h.1, by rw [h.2.2.1]; decide,
    initial_budget demandOne heapPol [src998] setupTrace⟩

#guard let m := (run (Memory.initial demandOne) setupTrace).1
       !reachable m 1 && !reachable m 2 && reservedBytes m.linked == 0

-- A forbidden alias or ambiguous key cannot even create a pending intake.
#guard let start := fun sources => (run (Memory.initial demandOne heapPol sources)
         [.beginOp 1, .request 1 10 999]).1
       (start [{src998 with id := 999}]).pending.isEmpty &&
         (start [src999, {src999 with acquisition :=
           {calmPol with exhaustion := none}}]).pending.isEmpty

end OriginRegressions

/-! ## Region and placement checks, request intake and step arms -/

/-- One-step characterization of the region check: the head is admitted, it has a fresh identity
and a disjoint extent against every later region, and the tail is valid. -/
theorem regionsValid_cons (r : Region) (rs : List Region) :
    regionsValid (r :: rs) = true ↔
      admitted r ∧
      (∀ t ∈ rs, r.id ≠ t.id ∧ (r.base + r.size ≤ t.base ∨ t.base + t.size ≤ r.base)) ∧
      regionsValid rs = true := by
  simp [regionsValid, and_assoc]

/-- A valid region list is exactly an all-admitted list that is pairwise distinct and disjoint. -/
theorem regionsValid_iff (rs : List Region) :
    regionsValid rs = true ↔
      (∀ r ∈ rs, admitted r) ∧
      rs.Pairwise (fun r t => r.id ≠ t.id ∧
        (r.base + r.size ≤ t.base ∨ t.base + t.size ≤ r.base)) := by
  induction rs with
  | nil => simp [regionsValid]
  | cons r rs ih =>
    rw [regionsValid_cons, ih, List.pairwise_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨a, b, c, d⟩
      exact ⟨⟨a, c⟩, b, d⟩
    · rintro ⟨⟨a, c⟩, b, d⟩
      exact ⟨a, b, c, d⟩

/-- A head region failing intake invalidates the list, whatever follows. -/
theorem regionsValid_unadmitted (r : Region) (rs : List Region) (bad : ¬ admitted r) :
    regionsValid (r :: rs) = false := by
  simp [regionsValid, bad]

/-- A reused region identity invalidates the list even when the extents are disjoint. -/
theorem regionsValid_duplicate_id (r t : Region) (rs : List Region) (mem : t ∈ rs)
    (dup : r.id = t.id) : regionsValid (r :: rs) = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact ((regionsValid_cons r rs).mp h).2.1 t mem |>.1 dup

/-- Two regions sharing any address invalidate the list even with distinct identities. -/
theorem regionsValid_overlap (r t : Region) (rs : List Region) (mem : t ∈ rs)
    (lo : t.base < r.base + r.size) (hi : r.base < t.base + t.size) :
    regionsValid (r :: rs) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := ((regionsValid_cons r rs).mp h).2.1 t mem |>.2
  omega

/-- An invalid tail is never repaired by a later-linked head. -/
theorem regionsValid_tail (r : Region) (rs : List Region) (bad : regionsValid rs = false) :
    regionsValid (r :: rs) = false := by
  simp [regionsValid, bad]

/-- Half-open boundary: a region ending exactly where the next begins is accepted. -/
theorem regionsValid_abutting (r t : Region) (hr : admitted r) (ht : admitted t)
    (ids : r.id ≠ t.id) (touch : r.base + r.size = t.base) : regionsValid [r, t] = true := by
  rw [regionsValid_iff]
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
    false_imp_iff, implies_true, List.Pairwise.nil, and_true]
  exact ⟨ids, Or.inl (by omega)⟩

/-- Half-open boundary: one shared byte past the abutting position is refused. -/
theorem regionsValid_one_byte_overlap (r t : Region) (hr : admitted r) (ht : admitted t)
    (lap : r.base + r.size = t.base + 1) : regionsValid [r, t] = false := by
  obtain ⟨_, hrs, _⟩ := hr
  obtain ⟨_, hts, _⟩ := ht
  exact regionsValid_overlap r t [t] (by simp) (by omega) (by omega)

/-- One-step characterization of the placement check: the head is separate from every later
placement and the tail is pairwise separate. -/
theorem pairwiseSeparate_cons (o : Object) (os : List Object) :
    pairwiseSeparate (o :: os) = true ↔
      (∀ p ∈ os, separate o p) ∧ pairwiseSeparate os = true := by
  simp [pairwiseSeparate]

/-- The executable placement check decides exactly pairwise separation. -/
theorem pairwiseSeparate_iff (os : List Object) :
    pairwiseSeparate os = true ↔ os.Pairwise separate := by
  induction os with
  | nil => simp [pairwiseSeparate]
  | cons o os ih => rw [pairwiseSeparate_cons, ih, List.pairwise_cons]

/-- The executable check agrees with the `Disjoint` trace invariant on linked figures. -/
theorem pairwiseSeparate_disjoint (f : Figures) :
    pairwiseSeparate f.objects = true ↔ Disjoint f :=
  pairwiseSeparate_iff f.objects

/-- A reused placement identity is refused even when the extents are disjoint. -/
theorem pairwiseSeparate_shared_id (o p : Object) (os : List Object) (mem : p ∈ os)
    (dup : o.id = p.id) : pairwiseSeparate (o :: os) = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact ((pairwiseSeparate_cons o os).mp h).1 p mem |>.1 dup

/-- Two placements sharing any byte are refused even with distinct identities. -/
theorem pairwiseSeparate_overlap (o p : Object) (os : List Object) (mem : p ∈ os)
    (lo : p.start < o.start + o.size) (hi : o.start < p.start + p.size) :
    pairwiseSeparate (o :: os) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := ((pairwiseSeparate_cons o os).mp h).1 p mem |>.2
  omega

/-- An overlapping tail is never repaired by a new head placement. -/
theorem pairwiseSeparate_tail (o : Object) (os : List Object)
    (bad : pairwiseSeparate os = false) : pairwiseSeparate (o :: os) = false := by
  simp [pairwiseSeparate, bad]

/-- Half-open boundary: a placement ending exactly where the next starts is accepted. -/
theorem pairwiseSeparate_abutting (o p : Object) (ids : o.id ≠ p.id)
    (touch : o.start + o.size = p.start) : pairwiseSeparate [o, p] = true := by
  rw [pairwiseSeparate_iff]
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
    false_imp_iff, implies_true, List.Pairwise.nil, and_true]
  exact ⟨ids, Or.inl (by omega)⟩

/-- Half-open boundary: one shared byte past the abutting position is refused. -/
theorem pairwiseSeparate_one_byte_overlap (o p : Object) (wide : 0 < o.size) (live : 0 < p.size)
    (lap : o.start + o.size = p.start + 1) : pairwiseSeparate [o, p] = false :=
  pairwiseSeparate_overlap o p [p] (by simp) (by omega) (by omega)

/-- Exact admitted intake: an open memory, an active placement, a fresh request identity and a
uniquely selected configured source record one outstanding request and a `waiting` stage. -/
theorem admitRequest_admits (s : Memory) (p id source : Nat) (src : BackingSource)
    (opened : s.phase = .openMemory) (active : s.stage p = some .active)
    (fresh : s.pending.lookup id = none) (unhandled : id ∉ s.handled)
    (found : s.sources.find? (fun x => x.id == source) = some src)
    (selected : s.selects source src.origin src = true) :
    admitRequest s p id source =
      { mark s p (.waiting id) with
        pending := (id, ⟨p, source, .outstanding, src.origin, some src⟩) :: s.pending } := by
  simp [admitRequest, opened, active, fresh, unhandled, found, selected]

/-- A placement in any stage other than `active` cannot request backing. -/
theorem admitRequest_inactive (s : Memory) (p id source : Nat)
    (h : s.stage p ≠ some .active) : admitRequest s p id source = s := by
  simp [admitRequest, h]

/-- A request identity that is still pending cannot be admitted again. -/
theorem admitRequest_pending_id (s : Memory) (p id source : Nat)
    (h : s.pending.lookup id ≠ none) : admitRequest s p id source = s := by
  simp [admitRequest, h]

/-- A handled request identity is never reissued. -/
theorem admitRequest_handled_id (s : Memory) (p id source : Nat) (h : id ∈ s.handled) :
    admitRequest s p id source = s := by
  simp [admitRequest, h]

/-- A source absent from the configuration admits nothing. -/
theorem admitRequest_unknown_source (s : Memory) (p id source : Nat)
    (h : s.sources.find? (fun src => src.id == source) = none) :
    admitRequest s p id source = s := by
  simp only [admitRequest, h]
  split <;> rfl

/-- A configured source that the memory does not select admits nothing. -/
theorem admitRequest_unselected (s : Memory) (p id source : Nat) (src : BackingSource)
    (found : s.sources.find? (fun x => x.id == source) = some src)
    (h : s.selects source src.origin src = false) : admitRequest s p id source = s := by
  simp only [admitRequest, found, h]
  split <;> simp

/-- An admitted request moves exactly its placement from `active` to `waiting` on that request. -/
theorem admitRequest_stage (s : Memory) (p id source : Nat) (h : admitRequest s p id source ≠ s) :
    s.stage p = some .active ∧ (admitRequest s p id source).stage p = some (.waiting id) := by
  unfold admitRequest at h ⊢
  split at h
  · rename_i c
    split at h
    · split at h
      · rename_i src found sel
        simp [c.2.1, sel, c, mark]
      · exact absurd rfl h
    · exact absurd rfl h
  · exact absurd rfl h

/-- Starting a seal closes an open memory and reports no placement stage. -/
theorem step_startSeal_open (s : Memory) (h : s.phase = .openMemory) :
    step s .startSeal = ({ s with phase := .sealing }, none) := by
  simp [step, h]

/-- A repeated or late seal start changes nothing. -/
theorem step_startSeal_closed (s : Memory) (h : s.phase ≠ .openMemory) :
    step s .startSeal = (s, none) := by
  simp [step, h]

/-- Completion freezes a sealing memory and reports no placement stage. -/
theorem step_complete_sealing (s : Memory) (h : s.phase = .sealing) :
    step s .complete = ({ s with phase := .frozen }, none) := by
  simp [step, h]

/-- Completion without a started seal, or after freezing, changes nothing. -/
theorem step_complete_other (s : Memory) (h : s.phase ≠ .sealing) :
    step s .complete = (s, none) := by
  simp [step, h]

/-- An ordered begin on an open memory records a fresh placement as `active`. -/
theorem step_beginOp_fresh (s : Memory) (p : Nat) (h : s.phase = .openMemory)
    (fresh : s.stage p = none) : step s (.beginOp p) = (mark s p .active, some .active) := by
  simp [step, beginResult, beginPlacement, h, fresh]

/-- A begin that reuses a placement identity is refused with `noSpace` and writes nothing. -/
theorem step_beginOp_reused (s : Memory) (p : Nat) (h : s.phase = .openMemory)
    (used : (s.stage p).isSome = true) : step s (.beginOp p) = (s, some .noSpace) := by
  simp [step, beginResult, beginPlacement, h, used]

/-- A sealing observation on an open memory records nothing. -/
theorem step_observe_open (s : Memory) (p : Nat) (h : s.phase = .openMemory) :
    step s (.observe p) = (s, none) := by
  simp [step, h]

/-- After the seal starts, an observation is appended to the per-call history only. -/
theorem step_observe_closed (s : Memory) (p : Nat) (h : s.phase ≠ .openMemory) :
    step s (.observe p) = ({ s with seen := p :: s.seen }, none) := by
  simp [step, h]

/-- A request step is intake followed by the requesting placement's recorded stage. -/
theorem step_request (s : Memory) (p id source : Nat) :
    step s (.request p id source) =
      (admitRequest s p id source, (admitRequest s p id source).stage p) := rfl

/-- A returned result is recorded without reporting a placement stage. -/
theorem step_returned (s : Memory) (id source : Nat) (a : Arrival) :
    step s (.returned id source a) = (arrive s id source a, none) := rfl

/-- Finishing a request that is not pending changes nothing and reports no stage. -/
theorem step_finish_unknown (s : Memory) (id : Nat) (abort : Bool)
    (h : s.pending.lookup id = none) : step s (.finish id abort) = (s, none) := by
  simp [step, handle, h]

/-- Finishing a pending request reports the owner's stage after handling. -/
theorem step_finish_pending (s : Memory) (id : Nat) (abort : Bool) (q : Request)
    (h : s.pending.lookup id = some q) :
    step s (.finish id abort) = (handle s id abort, (handle s id abort).stage q.owner) := by
  simp [step, h]

/-- A placement step is the placement decision followed by that object's recorded stage. -/
theorem step_place (s : Memory) (o : Object) :
    step s (.place o) = (decidePlacement s o, (decidePlacement s o).stage o.id) := rfl

/-- Initialization exposes exactly a `reserved` placement as `ready`. -/
theorem step_initialize_reserved (s : Memory) (p : Nat) (h : s.stage p = some .reserved) :
    step s (.initialize p) = (mark s p .ready, some .ready) := by
  simp [step, outcome, h, mark]

/-- Initialization of a placement in any other stage changes nothing and exposes nothing. -/
theorem step_initialize_unreserved (s : Memory) (p : Nat) (h : s.stage p ≠ some .reserved) :
    step s (.initialize p) = (s, s.stage p) := by
  simp [step, outcome, h]

/-- Interrupting an `active` placement records `abnormal` without exposing it. -/
theorem step_interrupt_active (s : Memory) (p : Nat) (h : s.stage p = some .active) :
    step s (.interrupt p) = (mark s p .abnormal, some .abnormal) := by
  simp [step, outcome, h, mark]

/-- Interrupting a `reserved` placement records `abnormal` without exposing it. -/
theorem step_interrupt_reserved (s : Memory) (p : Nat) (h : s.stage p = some .reserved) :
    step s (.interrupt p) = (mark s p .abnormal, some .abnormal) := by
  simp [step, outcome, h, mark]

/-- An interrupt reaches no other stage: waiting, ready and terminal placements are unchanged. -/
theorem step_interrupt_other (s : Memory) (p : Nat) (active : s.stage p ≠ some .active)
    (reserved : s.stage p ≠ some .reserved) : step s (.interrupt p) = (s, s.stage p) := by
  simp [step, outcome, active, reserved]

/-- Only the two sealing events report no placement stage and leave placements untouched. -/
theorem step_stage_preserved (s : Memory) (e : Event) (p : Nat)
    (h : e = .startSeal ∨ e = .complete) :
    (step s e).1.stage p = s.stage p ∧ (step s e).2 = none := by
  rcases h with h | h <;> subst h <;> simp only [step] <;> split <;> simp

/-! ## Observable startup memory (`recorded`) -/

/-- Marking a placement's control stage leaves the observable startup memory unchanged. -/
theorem recorded_mark (s : Memory) (p : Nat) (status : Stage) :
    recorded (mark s p status) = recorded s := rfl

/-- Beginning a placement, admitted or refused, never changes the observable startup memory. -/
theorem recorded_beginPlacement (s : Memory) (p : Nat) (unordered : Bool) :
    recorded (beginPlacement s p unordered).1 = recorded s := by
  unfold beginPlacement
  split
  · rfl
  · split <;> rfl

/-- Per-call observations lie outside the observable startup memory. -/
theorem recorded_seen (s : Memory) (seen : List Nat) :
    recorded { s with seen } = recorded s := rfl

/-- Two memories record the same observable state exactly when their phase, storage, pending
requests, handled IDs, retained backing and handled history agree. -/
theorem recorded_eq_iff (s t : Memory) :
    recorded s = recorded t ↔ s.phase = t.phase ∧ s.linked = t.linked ∧
      s.pending = t.pending ∧ s.handled = t.handled ∧ s.retained = t.retained ∧
      s.history = t.history := by
  simp [recorded]

/-! ## Target layout (pointer width and largest single extent)

The governed `admitted` and `fits` keep their 64-bit address ceiling. `admittedOn` and `fitsOn`
add the target's own address limit and its largest single extent, and the placement decision,
region handling and the runtime-entry check all read the layout stored in the figures. -/

/-- The default layout is a 64-bit target. -/
theorem layout_default : ({} : TargetLayout).ptrBits = 64 ∧
    ({} : TargetLayout).addressLimit = 2 ^ 64 ∧ ({} : TargetLayout).objectMax = 2 ^ 63 - 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The address limit is the full range of the pointer width. -/
theorem addressLimit_eq (t : TargetLayout) : t.addressLimit = 2 ^ t.ptrBits := rfl

/-- The largest single extent is the signed displacement maximum of the pointer width. -/
theorem objectMax_eq (t : TargetLayout) : t.objectMax = 2 ^ (t.ptrBits - 1) - 1 := rfl

/-- One object never spans the whole address space: the extent cap is below the limit. -/
theorem objectMax_lt_addressLimit (t : TargetLayout) : t.objectMax < t.addressLimit := by
  have pos : 0 < 2 ^ (t.ptrBits - 1) := Nat.pow_pos (by decide)
  have mono : 2 ^ (t.ptrBits - 1) ≤ 2 ^ t.ptrBits :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  simp only [TargetLayout.objectMax, TargetLayout.addressLimit]
  omega

/-- A wider pointer never lowers the address limit. -/
theorem addressLimit_mono (t u : TargetLayout) (h : t.ptrBits ≤ u.ptrBits) :
    t.addressLimit ≤ u.addressLimit :=
  Nat.pow_le_pow_right (by decide) h

/-- A wider pointer never lowers the largest single extent. -/
theorem objectMax_mono (t u : TargetLayout) (h : t.ptrBits ≤ u.ptrBits) :
    t.objectMax ≤ u.objectMax := by
  have mono : 2 ^ (t.ptrBits - 1) ≤ 2 ^ (u.ptrBits - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  simp only [TargetLayout.objectMax]
  omega

/-- Layout intake is the governed intake plus the two target bounds. -/
theorem admittedOn_iff (t : TargetLayout) (r : Region) :
    admittedOn t r ↔ admitted r ∧ r.base + r.size ≤ t.addressLimit ∧ r.size ≤ t.objectMax :=
  Iff.rfl

/-- Every theorem about a governed admitted region applies to a layout-admitted one. -/
theorem admittedOn_admitted (t : TargetLayout) (r : Region) (h : admittedOn t r) : admitted r :=
  h.1

/-- A region ending beyond the target's address limit is refused at intake. -/
theorem admittedOn_beyond_limit (t : TargetLayout) (r : Region)
    (beyond : t.addressLimit < r.base + r.size) : ¬ admittedOn t r :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le beyond h.2.1)

/-- A region longer than the target's largest single extent is refused at intake. -/
theorem admittedOn_oversized (t : TargetLayout) (r : Region) (big : t.objectMax < r.size) :
    ¬ admittedOn t r :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le big h.2.2)

/-- On the default 64-bit layout, intake is the governed intake plus the signed extent cap. -/
theorem admittedOn_default (r : Region) :
    admittedOn {} r ↔ admitted r ∧ r.size ≤ 2 ^ 63 - 1 := by
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, h.1.2.2.1, h.2⟩

/-- A region admitted on a narrower target is admitted on every wider one. -/
theorem admittedOn_mono (t u : TargetLayout) (r : Region) (wide : t.ptrBits ≤ u.ptrBits)
    (h : admittedOn t r) : admittedOn u r :=
  ⟨h.1, Nat.le_trans h.2.1 (addressLimit_mono t u wide),
    Nat.le_trans h.2.2 (objectMax_mono t u wide)⟩

/-- A layout fit is the governed fit plus the two target bounds on its region. -/
theorem fitsOn_iff (t : TargetLayout) (o : Object) (r : Region) :
    fitsOn t o r ↔ fits o r ∧ r.base + r.size ≤ t.addressLimit ∧ r.size ≤ t.objectMax :=
  Iff.rfl

/-- Every theorem about a governed fit applies to a layout fit, and its region is
layout-admitted. -/
theorem fitsOn_fits (t : TargetLayout) (o : Object) (r : Region) (h : fitsOn t o r) :
    fits o r ∧ admittedOn t r :=
  ⟨h.1, h.1.1, h.2.1, h.2.2⟩

/-- A layout fit keeps the whole object addressable: it ends within the target's address limit
and is no longer than the target's largest single extent. -/
theorem fitsOn_bounds (t : TargetLayout) (o : Object) (r : Region) (h : fitsOn t o r) :
    o.start + o.size ≤ t.addressLimit ∧ o.size ≤ t.objectMax := by
  obtain ⟨⟨_, _, _, _, _, low, high, _⟩, lim, cap⟩ := h
  constructor <;> omega

/-- No object fits a region that ends beyond the target's address limit. -/
theorem fitsOn_beyond_limit (t : TargetLayout) (o : Object) (r : Region)
    (beyond : t.addressLimit < r.base + r.size) : ¬ fitsOn t o r :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le beyond h.2.1)

/-- No object fits a region longer than the target's largest single extent. -/
theorem fitsOn_oversized (t : TargetLayout) (o : Object) (r : Region)
    (big : t.objectMax < r.size) : ¬ fitsOn t o r :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le big h.2.2)

/-- Exact characterization of the layout-checked reservation: it succeeds with `g` exactly when
some region fits on the layout and the governed reservation succeeds with `g`. -/
theorem reserveOn_iff (f g : Figures) (o : Object) :
    reserveOn? f o = some g ↔
      (∃ r ∈ f.regions, fitsOn f.layout o r) ∧ reserve? f o = some g := by
  constructor
  · exact fun h => ⟨(reserveOn_some f g o h).2, (reserveOn_some f g o h).1⟩
  · rintro ⟨⟨r, hr, fit⟩, ok⟩
    unfold reserveOn?
    split
    · exact ok
    · rename_i miss
      exact absurd (List.any_eq_true.mpr ⟨r, hr, decide_eq_true fit⟩) miss

/-- With no region that the layout can address, the reservation is refused, whatever the
governed 64-bit check would say. -/
theorem reserveOn_outside (f : Figures) (o : Object)
    (outside : ∀ r ∈ f.regions, ¬ fitsOn f.layout o r) : reserveOn? f o = none := by
  unfold reserveOn?
  split
  · rename_i hit
    obtain ⟨r, hr, fit⟩ := List.any_eq_true.mp hit
    exact absurd (of_decide_eq_true fit) (outside r hr)
  · rfl

/-- A layout-checked reservation never changes the layout, the regions or the ceiling. -/
theorem reserveOn_layout (f g : Figures) (o : Object) (h : reserveOn? f o = some g) :
    g.layout = f.layout ∧ g.regions = f.regions ∧ g.budget = f.budget ∧
      g.objects = o :: f.objects := by
  have ok := (reserveOn_some f g o h).1
  unfold reserve? at ok
  split at ok <;> cases ok
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The retained record is exactly the one `resolve` writes for a region failing its link
check: same stage, same history entry, same retained bytes and unchanged linked figures. -/
theorem retainOutside_eq_resolve (s : Memory) (id : Nat) (q : Request) (r : Region)
    (abort : Bool) (region : q.arrival = .region r) (bad : linkable s.linked r = false) :
    resolve s id q abort = retainOutside s id q r abort := by
  simp [resolve, retainOutside, region, bad]

/-- Retention names the refused placement, keeps the bytes apart and records the provenance. -/
theorem retainOutside_spec (s : Memory) (id : Nat) (q : Request) (r : Region) (abort : Bool) :
    let t := retainOutside s id q r abort
    t.stage q.owner = some (if abort then .abnormal else .unlinked) ∧
      t.retained = (id, r) :: s.retained ∧ id ∈ t.handled ∧ t.phase = s.phase ∧
      ⟨id, q.owner, q.provider, q.origin, q.contract, some r, .retained r.id⟩ ∈ t.history := by
  simp [retainOutside, mark, retire]

/-- A returned region the target layout cannot address is never linked: handling retains it
unlinked, names the refused placement and leaves every linked figure as it was. -/
theorem handle_outside_retained (s : Memory) (i : Nat) (q : Request) (r : Region) (abort : Bool)
    (pending : s.pending.lookup i = some q) (region : q.arrival = .region r)
    (live : i ∉ s.handled) (owner : s.stage q.owner = some (.waiting i))
    (outside : ¬ admittedOn s.linked.layout r) :
    handle s i abort = retainOutside s i q r abort ∧ (handle s i abort).linked = s.linked := by
  have eq : handle s i abort = retainOutside s i q r abort := by
    unfold handle
    simp only [pending, live, owner, not_false_eq_true, and_self, ite_true]
    split
    · rename_i r' hreg
      have same : r' = r := Arrival.region.inj (hreg.symm.trans region)
      subst same
      simp [outside]
    · rename_i other
      exact absurd region (other r)
  exact ⟨eq, eq ▸ retainOutside_linked s i q r abort⟩

/-- A returned region that the layout admits is handled by the governed `resolve`. -/
theorem handle_inside_resolved (s : Memory) (i : Nat) (q : Request) (r : Region) (abort : Bool)
    (pending : s.pending.lookup i = some q) (region : q.arrival = .region r)
    (live : i ∉ s.handled) (owner : s.stage q.owner = some (.waiting i))
    (inside : admittedOn s.linked.layout r) : handle s i abort = resolve s i q abort := by
  unfold handle
  simp only [pending, live, owner, not_false_eq_true, and_self, ite_true]
  split
  · rename_i r' hreg
    have same : r' = r := Arrival.region.inj (hreg.symm.trans region)
    subst same
    simp [inside]
  · rfl

/-- A placement that only fits regions outside the layout is refused by name and exposes
nothing, even when the governed 64-bit reservation would succeed. -/
theorem outside_layout_refused (s : Memory) (o : Object) (active : s.stage o.id = some .active)
    (before : s.phase ≠ .frozen) (unseen : o.id ∉ s.seen)
    (outside : ∀ r ∈ s.linked.regions, ¬ fitsOn s.linked.layout o r) :
    let u := decidePlacement s o
    u.stage o.id = some .noSpace ∧ u.linked = s.linked ∧ reachable u o.id = false := by
  simp [decidePlacement, active, before, unseen, reserveOn_outside _ _ outside, mark, reachable]

/-- A successful decision placed the object in a region the layout can address. -/
theorem initialized_within_layout (s : Memory) (o : Object) (f : Figures)
    (fit : reserveOn? s.linked o = some f) :
    ∃ r ∈ s.linked.regions, fitsOn s.linked.layout o r ∧
      o.start + o.size ≤ s.linked.layout.addressLimit ∧ o.size ≤ s.linked.layout.objectMax := by
  obtain ⟨r, hr, on⟩ := (reserveOn_some _ _ _ fit).2
  exact ⟨r, hr, on, fitsOn_bounds _ _ _ on⟩

private theorem resolve_layout (s : Memory) (i : Nat) (q : Request) (abort : Bool) :
    (resolve s i q abort).linked.layout = s.linked.layout := by
  unfold resolve
  dsimp only
  split
  · split <;> rfl
  · rfl
  · split <;> rfl

/-- No event changes the target layout. -/
theorem layout_step (s : Memory) (e : Event) :
    (advance s e).linked.layout = s.linked.layout := by
  cases e with
  | place o =>
    change (decidePlacement s o).linked.layout = s.linked.layout
    unfold decidePlacement
    repeat' first | rfl | split
    exact (reserveOn_layout _ _ _ (by assumption)).1
  | finish i abort =>
    change (handle s i abort).linked.layout = s.linked.layout
    unfold handle
    repeat' first | rfl | exact resolve_layout _ _ _ _ | split
  | _ =>
    simp only [advance, step, outcome, beginResult, beginPlacement, admitRequest, arrive]
    all_goals repeat' first | rfl | split

/-- The target layout is fixed along every trace. -/
theorem layout_trace (s : Memory) (es : List Event) :
    (run s es).1.linked.layout = s.linked.layout := by
  rw [run_state]
  induction es generalizing s with
  | nil => rfl
  | cons e _ ih => exact (ih _).trans (layout_step s e)

/-- Every recorded reservation lies in a region that the figures' layout can address. -/
def BackedOn (f : Figures) : Prop :=
  ∀ o ∈ f.objects, ∃ r ∈ f.regions, fitsOn f.layout o r

/-- Layout backing implies the governed backing invariant. -/
theorem backedOn_backed (f : Figures) (h : BackedOn f) : Backed f :=
  fun o mem => (h o mem).imp fun _ hr => ⟨hr.1, hr.2.1⟩

private theorem resolve_backedOn (s : Memory) (i : Nat) (q : Request) (abort : Bool)
    (h : BackedOn s.linked) : BackedOn (resolve s i q abort).linked := by
  unfold resolve
  dsimp only
  split
  · split <;> exact h
  · exact h
  · split
    · exact h
    · intro o mem
      obtain ⟨r, hr, fit⟩ := h o mem
      exact ⟨r, List.mem_cons_of_mem _ hr, fit⟩

/-- Every event preserves layout backing. -/
theorem backedOn_step (s : Memory) (e : Event) (h : BackedOn s.linked) :
    BackedOn (advance s e).linked := by
  cases e with
  | place o =>
    change BackedOn (decidePlacement s o).linked
    unfold decidePlacement
    repeat' first | exact h | split
    rename_i f ok
    obtain ⟨hl, hr, _, ho⟩ := reserveOn_layout _ _ _ ok
    obtain ⟨r, mem, fit⟩ := (reserveOn_some _ _ _ ok).2
    intro p hp
    simp only [hl, hr, ho] at hp ⊢
    rcases List.mem_cons.mp hp with rfl | old
    · exact ⟨r, mem, fit⟩
    · exact h p old
  | finish i abort =>
    change BackedOn (handle s i abort).linked
    unfold handle
    repeat' first
      | exact h
      | exact resolve_backedOn _ _ _ _ h
      | split
  | _ =>
    simp only [advance, step, outcome, beginResult, beginPlacement, admitRequest, arrive]
    all_goals repeat' first | exact h | split

/-- From layout-backed figures, every reachable object of every trace ends within the target's
address limit and is no longer than its largest single extent. A 32-bit target therefore never
exposes an object in a region ending beyond `2 ^ 32` or longer than `2 ^ 31 - 1` bytes. -/
theorem reachable_within_layout (s : Memory) (es : List Event) (p : Nat)
    (h : BackedOn s.linked) (ready : reachable (run s es).1 p) :
    ∃ o ∈ (run s es).1.linked.objects, o.id = p ∧
      o.start + o.size ≤ s.linked.layout.addressLimit ∧ o.size ≤ s.linked.layout.objectMax ∧
      ∃ r ∈ (run s es).1.linked.regions, fitsOn s.linked.layout o r := by
  have fixed := layout_trace s es
  rw [run_state] at ready fixed ⊢
  have safe : BackedOn (es.foldl advance s).linked := by
    clear ready fixed
    induction es generalizing s with
    | nil => exact h
    | cons e _ ih => exact ih _ (backedOn_step _ _ h)
  simp [reachable] at ready
  obtain ⟨o, mem, id⟩ := ready.2
  obtain ⟨r, hr, fit⟩ := safe o mem
  rw [fixed] at fit
  exact ⟨o, mem, id, (fitsOn_bounds _ _ _ fit).1, (fitsOn_bounds _ _ _ fit).2, r, hr, fit⟩

/-- The initializer carries the stated layout and is layout-backed. -/
theorem initial_layout (load : Load) (pol : OriginPolicy) (sources : List BackingSource)
    (layout : TargetLayout) :
    (Memory.initial load pol sources layout).linked.layout = layout ∧
      BackedOn (Memory.initial load pol sources layout).linked :=
  ⟨rfl, fun _ mem => by simp [Memory.initial] at mem⟩

/-- From the initializer on a stated target, every reachable object is addressable there. -/
theorem initial_reachable_within_layout (load : Load) (pol : OriginPolicy)
    (sources : List BackingSource) (layout : TargetLayout) (es : List Event) (p : Nat)
    (ready : reachable (run (Memory.initial load pol sources layout) es).1 p) :
    ∃ o ∈ (run (Memory.initial load pol sources layout) es).1.linked.objects, o.id = p ∧
      o.start + o.size ≤ layout.addressLimit ∧ o.size ≤ layout.objectMax := by
  obtain ⟨o, mem, id, lim, cap, _⟩ :=
    reachable_within_layout _ es p (initial_layout load pol sources layout).2 ready
  exact ⟨o, mem, id, lim, cap⟩

/-- Well-backed figures hold only regions admitted on their own layout. -/
theorem wellBacked_layout (f : Figures) (ok : wellBacked f = true) :
    ∀ r ∈ f.regions, admittedOn f.layout r := by
  simp only [wellBacked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1.1.1

/-- Well-backed figures place every object in a region that their layout can address. -/
theorem wellBacked_backedOn (f : Figures) (ok : wellBacked f = true) : BackedOn f := by
  have regs := wellBacked_layout f ok
  simp only [wellBacked, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at ok
  intro o mem
  obtain ⟨r, hr, fit⟩ := ok.1.1.2 o mem
  exact ⟨r, hr, fit, (regs r hr).2.1, (regs r hr).2.2⟩

/-- One linked region outside the layout fails the physical backing check. -/
theorem wellBacked_outside (f : Figures) (r : Region) (mem : r ∈ f.regions)
    (outside : ¬ admittedOn f.layout r) : wellBacked f = false := by
  rw [Bool.eq_false_iff]
  exact fun ok => outside (wellBacked_layout f ok r mem)

/-- Runtime entry refuses a memory holding any linked region outside its target layout, also
when the region was linked before the trace began. -/
theorem sufficient_outside_layout (m : Memory) (l : Load) (r : Region)
    (mem : r ∈ m.linked.regions) (outside : ¬ admittedOn m.linked.layout r) :
    sufficient m l = false := by
  simp [sufficient, wellBacked_outside m.linked r mem outside]

/-- On well-backed figures the governed region check still holds. -/
theorem wellBacked_regionsValid (f : Figures) (ok : wellBacked f = true) :
    regionsValid f.regions = true ∧ reservedBytes f ≤ f.budget := by
  simp only [wellBacked, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.2, ok.2⟩

private def grant32 : Intake := ⟨16, 4096, 16, true, false, true⟩
private def layout32 : TargetLayout := { ptrBits := 32 }
/-- 32 bytes at `0xfffffff0`: the exclusive end `0x100000010` is beyond a 32-bit target. -/
private def beyond32 : Region := ⟨1, 0xfffffff0, 32, 0, grant32, .staticNonHeap⟩
/-- 16 bytes at `0xfffffff0`: the exclusive end is exactly `2 ^ 32`. -/
private def edge32 : Region := ⟨1, 0xfffffff0, 16, 0, grant32, .staticNonHeap⟩
private def tail16 : Object := ⟨7, 1, 0xfffffff0, 16, 16, .other⟩

/-- Witness. The governed 64-bit checks accept a region and a placement whose end lies
beyond a 32-bit address space. The 32-bit layout refuses both, and still accepts the control
region ending exactly at `2 ^ 32`. -/
theorem bm04_32bit_witness :
    admitted beyond32 ∧ fits tail16 beyond32 ∧
      ¬ admittedOn layout32 beyond32 ∧ ¬ fitsOn layout32 tail16 beyond32 ∧
      admittedOn layout32 edge32 ∧ fitsOn layout32 tail16 edge32 ∧
      admittedOn {} beyond32 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The 32-bit single-extent cap is `2 ^ 31 - 1` bytes: a region one byte longer is refused
although it lies wholly below `2 ^ 32`. -/
theorem bm04_32bit_extent_cap :
    layout32.objectMax = 2147483647 ∧ layout32.addressLimit = 4294967296 ∧
      ¬ admittedOn layout32 ⟨1, 4096, 2147483648, 0, ⟨16, 2147483648, 16, true, false, true⟩,
        .staticNonHeap⟩ ∧
      admittedOn layout32 ⟨1, 4096, 2147483647, 0, ⟨16, 2147483648, 16, true, false, true⟩,
        .staticNonHeap⟩ :=
  ⟨by decide, by decide, by decide, by decide⟩

-- End to end on a 32-bit memory: a placement in the out-of-range region is refused as
-- `noSpace` and never becomes reachable; the same trace on the in-range control region is ready;
-- a returned out-of-range region is retained unlinked; entry refuses prelinked out-of-range
-- backing; the default 64-bit layout keeps every one of these traces as before.
#guard
  let start := fun (layout : TargetLayout) (r : Region) =>
    ({ linked := { budget := 64, regions := [r], layout } } : Memory)
  let place := [Event.beginOp 7, .place tail16, .initialize 7]
  let bad := (run (start layout32 beyond32) place).1
  let good := (run (start layout32 edge32) place).1
  let wide := (run (start {} beyond32) place).1
  bad.stage 7 == some .noSpace && !reachable bad 7 && bad.linked.objects.isEmpty &&
    reachable good 7 && reachable wide 7 &&
    !wellBacked (start layout32 beyond32).linked && wellBacked (start layout32 edge32).linked &&
    !sufficient (start layout32 beyond32) Load.zero

#guard
  let src : BackingSource := ⟨5, .staticNonHeap, calmPol, calmPol⟩
  let intake := fun (layout : TargetLayout) (r : Region) =>
    (run (Memory.initial ⟨1, 0, 0, 0, 0, 0, 0⟩ {} [src] layout)
      [.beginOp 1, .request 1 10 5, .returned 10 5 (.region r), .finish 10 false]).1
  let bad := intake layout32 beyond32
  let good := intake layout32 edge32
  let wide := intake {} beyond32
  bad.linked.regions.isEmpty && bad.stage 1 == some .unlinked &&
    bad.retained == [(10, beyond32)] &&
    bad.history.map (·.outcome) == [.retained 1] &&
    good.linked.regions == [edge32] && good.stage 1 == some .active &&
    wide.linked.regions == [beyond32] && bad.linked.layout == layout32

theorem static_prohibits_heap (pol : OriginPolicy) (id : Nat) (h : pol.staticOnly) :
    pol.permits (.heapSource id) = false := by simp [OriginPolicy.permits, h]

#guard OriginPolicy.permits {} .staticNonHeap
#guard !OriginPolicy.permits {} .undeclaredHeap
#guard OriginPolicy.permits { staticOnly := false, heapSources := [9] } (.heapSource 9)

end UPProtocol.Basics.Startup
