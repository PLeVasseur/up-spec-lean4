import UPProtocol.Spec.Basics.Startup

/-!
# Placement, sealing and outstanding backing

## Main definitions
`step` orders events for one memory. `report` separates linked storage and retained bytes.

## Main theorems
`placement_fits`, `admission_cutoff`, `permanent`, `late_retained` and `cap_lower_bound`.

## up-spec References
basics/resources/startup-memory.adoc:108–213,296–307,434–575, `req~sdk-memory-within-region~1`,
basics/resources/startup-sealing.adoc:42–85,104–251,365–497,590–727,
`req~sdk-memory-sealing-found-refused~1`, `req~sdk-memory-sealing-unlinked-retained~1`,
basics/resources/startup-capacities.adoc:49–145,418–504.
-/

namespace UPProtocol.Basics.Startup

/-- A successful reservation fits a particular region and overlaps no earlier object. -/
theorem placement_fits (f g : Figures) (o : Object) (h : reserve? f o = some g) :
    (∃ r ∈ f.regions, fits o r) ∧ (∀ p ∈ f.objects, separate o p) ∧ o ∈ g.objects := by
  simp [reserve?] at h
  obtain ⟨⟨fit, free⟩, rfl⟩ := h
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
    (step s e).phase = .frozen ∧ (step s e).linked = s.linked := by
  cases e <;>
    simp [step, beginPlacement, admitRequest, arrive, handle, decidePlacement, h]
  all_goals
    repeat' first | split | (simp [resolve, mark, retire, h]; done)
    all_goals simp [resolve, mark, retire, h] <;> split <;> grind

/-- Arbitrarily long finite suffixes can change retention but never reopen or relink. -/
theorem permanent (s : Memory) (events : List Event) (h : s.phase = .frozen) :
    (events.foldl step s).phase = .frozen ∧ (events.foldl step s).linked = s.linked := by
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
    reachable u o.id = false ∧ reachable (step u (.initialize o.id)) o.id ∧
    (∃ r ∈ s.linked.regions, fits o r) ∧ ∀ p ∈ s.linked.objects, separate o p := by
  obtain ⟨region, disjoint, recorded⟩ := placement_fits _ _ _ fit
  have found : f.objects.any (·.id == o.id) := List.any_eq_true.mpr ⟨o, recorded, by simp⟩
  simp [decidePlacement, active, before, unseen, fit, mark, reachable, step, found]
  exact ⟨region, disjoint⟩

end UPProtocol.Basics.Startup
