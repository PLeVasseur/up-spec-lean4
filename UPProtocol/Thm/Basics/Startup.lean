import UPProtocol.Spec.Basics.Startup

/-!
# Placement, sealing and outstanding backing

## Main definitions
`step` orders events for one memory. `report` separates linked storage and retained bytes.

## Main theorems
`placement_fits`, `admission_cutoff`, `permanent`, `late_retained` and `cap_lower_bound`.
From `Memory.initial`: `initial_reachable_separate` and `initial_budget`.

## up-spec References
basics/resources/startup-memory.adoc:105–211,294–307,479–492,559–582,
`req~sdk-memory-within-region~1`, `req~sdk-memory-region-resident~1`,
basics/resources/startup-sealing.adoc:95–98,689–769,
`req~sdk-memory-sealing-found-refused~1`, `req~sdk-memory-sealing-unlinked-retained~1`,
`req~sdk-memory-sealing-fixed-figures-reported~1`,
basics/resources/startup-capacities.adoc:416–546,702–716,
`req~sdk-memory-placement-within-computation~1`, `req~sdk-memory-figures-unestablished~1`.
-/

namespace UPProtocol.Basics.Startup

/-- A successful reservation fits a particular region and overlaps no earlier object. -/
theorem placement_fits (f g : Figures) (o : Object) (h : reserve? f o = some g) :
    (∃ r ∈ f.regions, fits o r) ∧ (∀ p ∈ f.objects, separate o p) ∧ o ∈ g.objects := by
  simp [reserve?] at h
  obtain ⟨⟨⟨fit, free⟩, _⟩, rfl⟩ := h
  exact ⟨fit, free, List.mem_cons_self⟩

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
theorem no_replay (s : Memory) (i p provider src : Nat) (r : Region) (a : Arrival)
    (h : s.pending.lookup i = some ⟨p, provider, .region r⟩) :
    arrive s i src a = s := by simp [arrive, h]

/-- Handling an unlinked result after completion retains bytes and names the refused placement. -/
theorem late_retained (s : Memory) (i p provider : Nat) (r : Region)
    (fin : s.phase = .frozen) (arrival : s.pending.lookup i = some ⟨p, provider, .region r⟩)
    (live : i ∉ s.handled) (owner : s.stage p = some (.waiting i)) :
    let t := handle s i false
    t.stage p = some .unlinked ∧ t.linked = s.linked ∧
    t.retained = (i, r) :: s.retained ∧ i ∈ t.handled := by
  simp [handle, arrival, live, owner, resolve, fin, mark, retire]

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
    repeat' first | split | (simp [resolve, mark, retire, h]; done)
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
  simp [decidePlacement, active, before, unseen, miss, mark, reachable]

/-- A successful decision followed by initialization exposes a fitting, disjoint object. -/
theorem initialized_fit (s : Memory) (o : Object) (f : Figures)
    (active : s.stage o.id = some .active) (before : s.phase ≠ .frozen) (unseen : o.id ∉ s.seen)
    (fit : reserve? s.linked o = some f) :
    let u := decidePlacement s o
    reachable u o.id = false ∧ reachable (advance u (.initialize o.id)) o.id ∧
    (∃ r ∈ s.linked.regions, fits o r) ∧ ∀ p ∈ s.linked.objects, separate o p := by
  obtain ⟨region, disjoint, recorded⟩ := placement_fits _ _ _ fit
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
    split
    · exact h
    · split
      · exact resolve_backed _ _ _ _ h
      · exact h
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
  exact reserve_bounded _ _ _ (by assumption)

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
        repeat' first | exact ⟨rfl, h⟩ | split
        exact handler_budget _ _ _ _ h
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
    split
    · exact h
    · split
      · unfold Disjoint; rw [resolve_objects]; exact h
      · exact h
  | _ =>
    simp only [advance, step, outcome, beginResult, beginPlacement, admitRequest, arrive]
    all_goals repeat' first | exact h | split

/-- The checked initializer satisfies backing, separation and the computed ceiling. -/
theorem initial_well_formed (load : Load) :
    Backed (Memory.initial load).linked ∧ Disjoint (Memory.initial load).linked ∧
      reservedBytes (Memory.initial load).linked ≤ (Memory.initial load).linked.budget := by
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
theorem initial_reachable_separate (load : Load) (es : List Event) (p q : Nat) (ne : p ≠ q)
    (hp : reachable (run (Memory.initial load) es).1 p)
    (hq : reachable (run (Memory.initial load) es).1 q) :
    ∃ o ∈ (run (Memory.initial load) es).1.linked.objects,
      ∃ o' ∈ (run (Memory.initial load) es).1.linked.objects,
        o.id = p ∧ o'.id = q ∧ separate o o' := by
  have dis := disjoint_trace _ es (initial_well_formed load).2.1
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
theorem initial_budget (load : Load) (es : List Event) :
    reservedBytes (run (Memory.initial load) es).1.linked ≤ placedBudget load := by
  have h := budget_trace (Memory.initial load) es (initial_well_formed load).2.2
  simpa [Memory.initial] using h.2

/-- Every reachable object from the initializer fits an admitted region. -/
theorem initial_reachable_intake (load : Load) (es : List Event) (p : Nat)
    (ready : reachable (run (Memory.initial load) es).1 p) :
    ∃ o ∈ (run (Memory.initial load) es).1.linked.objects, o.id = p ∧
      ∃ r ∈ (run (Memory.initial load) es).1.linked.regions, admitted r ∧ fits o r :=
  reachable_intake _ es p (initial_well_formed load).1 ready

end UPProtocol.Basics.Startup
