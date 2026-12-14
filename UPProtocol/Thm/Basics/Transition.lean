import UPProtocol.Spec.Basics.Transition

/-!
# Per-transport handles and shared startup memories

## Main definitions
`prepare` takes only a setup handle. `start?`, `complete` and `return?` delimit a call.

## Main theorems
`cut_progress`, `earlier_survive`, `untouched_memory`, `stale_alias` and `return_order`.
`failed_retired` and `register_fresh` establish permanent identity uniqueness.
`refused_route_unchanged`, `route_recorded`, `admitted_evidence`, `runtime_handles_admitted` and
`admissible_heap` refine the transition to heap admission, load sufficiency and placement.

## up-spec References
basics/resources/modes-and-lifetimes.adoc:444–472, `req~sdk-mode-no-setup-at-runtime~1`,
`req~sdk-mode-stale-init-setup-refusal-named~1`,
`req~sdk-mode-stale-init-setup-refusal-no-change~1`,
basics/resources/startup-memory.adoc, `req~sdk-memory-sealed-on-enter-runtime-all-failure~1`,
basics/resources/startup-capacities.adoc, `req~sdk-memory-sealed-earlier-survive~1`,
basics/resources/startup-sealing.adoc, `req~sdk-memory-sealing-late-setup-refused~1`,
`req~sdk-memory-sealing-completes-in-time~1`,
basics/resources/heap-refusals-and-reports.adoc, `req~sdk-heap-missing-class-refused~3`,
basics/resources/startup-capacities.adoc, `def~sdk-memory-capacity-sufficiency~1`,
`req~sdk-memory-placement-within-computation~1`.
-/

namespace UPProtocol.Basics.Transition

open Startup

/-- Retaining a setup alias cannot modify an entered transport or its memory. -/
theorem stale_alias (f : Fleet) (h : Handle .setup) (route : Nat) (old : h.input ∈ f.entered) :
    prepare f h route = (f, .stale) := by simp [prepare, old]

/-- Even a fresh identity cannot register after sealing begins. -/
theorem sealed_registration (f : Fleet) (x : Input) (h : (f.memory x.memory).phase ≠ .openMemory) :
    register f x = (f, .sealed) := by simp [register, h]

/-- Every named registration failure preserves every field. -/
theorem registration_unchanged (f : Fleet) (x : Input) (h : (register f x).2 ≠ .recorded) :
    (register f x).1 = f := by
  unfold register at *
  repeat' split at *
  all_goals simp_all

/-- Every named preparation failure preserves every field. -/
theorem preparation_unchanged (f : Fleet) (x : Handle .setup) (route : Nat)
    (h : (prepare f x route).2 ≠ .recorded) : (prepare f x route).1 = f := by
  unfold prepare at *
  repeat' split at *
  all_goals simp_all

/-- A consumed failure leaves earlier successes and previously running transports in runtime. -/
theorem earlier_survive (f : Fleet) (p : Plan) (x : Input) (h : x ∈ p.succeeded ∨ x ∈ f.entered) :
    x ∈ (complete (start f p)).fleet.entered := by simpa [complete, start] using h

/-- Every untaken setup stays live with its original identity. -/
theorem later_survives (f : Fleet) (p : Plan) (x : Input) (h : x ∈ f.live) (later : x ∉ taken p) :
    x ∈ (complete (start f p)).fleet.live := by simp [complete, start, h, later]

/-- Memory used solely by later inputs remains bit-for-bit unchanged. -/
theorem untouched_memory (f : Fleet) (p : Plan) (m : Nat)
    (h : ∀ x ∈ taken p, x.memory ≠ m) : (complete (start f p)).fleet.memory m = f.memory m := by
  have absent : m ∉ targets f p := by simp [targets]; grind
  simp [complete, start, absent]

/-- A return witnesses completed sealing for every required memory. -/
theorem return_order (c : Call) (ok : (return? c).isSome) (m : Nat) (h : m ∈ c.required) :
    (c.fleet.memory m).phase = .frozen := by
  simp [return?, apply_ite Option.isSome] at ok
  exact ok _ h

/-- One completion step suffices, even with outstanding callbacks and setup losers. This is an
enabledness result only: it assumes the completion step is eventually scheduled and states no
scheduling or timing guarantee. -/
theorem cut_progress (f : Fleet) (p : Plan) : (return? (complete (start f p))).isSome := by
  have done (m : Nat) (h : m ∈ targets f p) :
      ((complete (start f p)).fleet.memory m).phase = .frozen := by
    cases hm : (f.memory m).phase <;> simp [complete, start, advance, step, h, hm]
  simp only [return?, apply_ite Option.isSome, Option.isSome_some, Option.isSome_none]
  have all : (complete (start f p)).required.all (fun m =>
      decide (((complete (start f p)).fleet.memory m).phase = .frozen)) = true :=
    List.all_eq_true.mpr fun m h => decide_eq_true (done m h)
  rw [ite_eq_left all]

/-- Every consumed input of a multi-call triggers its own memory's cut, even on failure. -/
theorem multi_target (f : Fleet) (p : Plan) (x : Input) (multi : p.multi) (h : x ∈ taken p) :
    x.memory ∈ targets f p := by
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, h, rfl⟩, by simp [multi]⟩

/-- Without any consumed setup there is no transition call. -/
theorem empty_refused (f : Fleet) (p : Plan) (empty : taken p = []) :
    start? f p = none := by simp [start?, empty]

/-- A single entry leaves that memory's phase unchanged while a different live setup still needs
it. The memory stays open only if it was open before the call. -/
theorem shared_memory (f : Fleet) (p : Plan) (x : Input) (single : p.multi = false)
    (h : x ∈ f.live) (other : x ∉ taken p) :
    (start f p).fleet.memory x.memory = f.memory x.memory := by
  have absent : x.memory ∉ targets f p := by
    intro mem
    have test := (List.mem_filter.mp mem).2
    simp [single] at test
    exact other (test x h rfl)
  simp [start, absent]

/-- A successful registration is fresh against every identity ever registered,
including setups consumed by an earlier failed transition. -/
theorem register_fresh (f : Fleet) (x : Input) (ok : (register f x).2 = .recorded) :
    ∀ y ∈ known f, y.transport ≠ x.transport ∧ y.setup ≠ x.setup := by
  intro y mem
  unfold register at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i h
  have := (List.any_eq_false.mp (Bool.eq_false_iff.mpr h)) y mem
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at this
  exact this

/-- A consumed failed setup is retired permanently by the transition. -/
theorem failed_retired (f : Fleet) (p : Plan) (x : Input) (failed : p.failed = some x) :
    x ∈ known (start f p).fleet := by
  simp [known, start, failed]

/-- Any later registration reusing a retired setup number is refused by name. -/
theorem retired_not_reused (f : Fleet) (p : Plan) (x y : Input) (failed : p.failed = some x)
    (same : y.setup = x.setup) : (register (start f p).fleet y).2 ≠ .recorded := by
  intro ok
  exact (register_fresh _ y ok x (failed_retired f p x failed)).2 same.symm

/-- A refused heap route, like every other preparation failure, changes nothing. -/
theorem refused_route_unchanged (f : Fleet) (h : Handle .setup) (r : Heap.Route)
    (bad : (prepareRoute f h r).2 ≠ .recorded) : (prepareRoute f h r).1 = f := by
  have base := preparation_unchanged f h r.id
  unfold prepareRoute at bad ⊢
  rcases hp : prepare f h r.id with ⟨g, res⟩
  simp only [hp] at base bad ⊢
  by_cases hr : res = .recorded
  · subst hr
    by_cases hk : heapOk r = true
    · simp [hk] at bad
    · simp [hk]
  · simp only [hr, ↓reduceIte] at bad ⊢
    exact base hr

/-- A recorded route identity always carries its admitted heap record. -/
theorem route_recorded (f : Fleet) (h : Handle .setup) (r : Heap.Route)
    (ok : (prepareRoute f h r).2 = .recorded) :
    heapOk r ∧ (h.input.setup, r) ∈ (prepareRoute f h r).1.routes ∧
      (h.input.setup, r.id) ∈ (prepareRoute f h r).1.prepared := by
  unfold prepareRoute at ok ⊢
  rcases hp : prepare f h r.id with ⟨g, res⟩
  simp only [hp] at ok ⊢
  by_cases hr : res = .recorded
  · subst hr
    have pr : (h.input.setup, r.id) ∈ g.prepared := by
      unfold prepare at hp
      repeat' split at hp
      all_goals simp only [Prod.mk.injEq, reduceCtorEq, and_false] at hp
      obtain ⟨rfl, -⟩ := hp
      exact List.mem_cons_self ..
    by_cases hk : heapOk r = true
    · simp [hk, pr]
    · simp [hk] at ok
  · simp [hr] at ok

/-- Admission evidence decomposes into heap admission of every prepared route, sufficiency of the
computed placement ceiling for the declared load, and placement within that ceiling. -/
theorem admissible_heap (f : Fleet) (load : Nat → Load) (x : Input) (ok : admissible f load x)
    (id : Nat) (mem : (x.setup, id) ∈ f.prepared) :
    (∃ r, (x.setup, r) ∈ f.routes ∧ r.id = id ∧ Nonempty (Heap.Prepared r)) ∧
      placedBudget (load x.setup) ≤ (f.memory x.memory).linked.budget ∧
      reservedBytes (f.memory x.memory).linked ≤ (f.memory x.memory).linked.budget := by
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_map, List.mem_filter] at ok
  obtain ⟨⟨ids, budget⟩, placed⟩ := ok
  refine ⟨?_, budget, placed⟩
  obtain ⟨r, ⟨⟨s, r'⟩, ⟨hm, hs⟩, hr⟩, hid, hok⟩ :=
    ids id ⟨(x.setup, id), ⟨mem, by simp⟩, rfl⟩
  simp only [beq_iff_eq] at hs hid hr
  subst hs hr
  refine ⟨r', hm, hid, ?_⟩
  cases hp : Heap.prepare r' with
  | ok w => exact ⟨w⟩
  | error e => rw [heapOk, hp] at hok; simp [Except.toOption] at hok

/-- An admitted call is an ordinary call whose every successful entry carries admission evidence. -/
theorem admitted_evidence (f : Fleet) (load : Nat → Load) (p : Plan) (c : Call)
    (h : startAdmitted? f load p = some c) :
    start? f p = some c ∧ c.plan = p ∧ ∀ x ∈ p.succeeded, admissible f load x := by
  unfold startAdmitted? at h
  split at h
  · rename_i all
    refine ⟨h, ?_, fun x mem => List.all_eq_true.mp all x mem⟩
    dsimp only [start?] at h
    split at h
    · cases h; rfl
    · cases h
  · cases h

/-- Every runtime handle returned by an admitted transition carries the composed evidence: heap
admission of each prepared route, load sufficiency and placement within the computed bound. -/
theorem runtime_handles_admitted (f : Fleet) (load : Nat → Load) (p : Plan) (c : Call)
    (h : startAdmitted? f load p = some c)
    (hs : List (Handle .runtime)) (rest : Option Input × List Input × List Input)
    (ret : return? (complete c) = some (hs, rest)) :
    ∀ hd ∈ hs, admissible f load hd.input := by
  obtain ⟨-, plan, adm⟩ := admitted_evidence f load p c h
  unfold return? at ret
  split at ret
  · cases ret
    intro hd mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact adm x (by simpa [complete, plan] using hx)
  · cases ret

namespace Regression

/-- A route with no used wire, which `Heap.prepare` refuses. -/
def disconnected : Heap.Route :=
  { id := 5, native := false, declared := some .class1NoHeap,
    transport := (1, { declaration := { stated := some .class1NoHeap } }), wires := [],
    allocating := [] }
/-- A nonallocating route with one used wire, which `Heap.prepare` admits. -/
def connected : Heap.Route :=
  { disconnected with
    id := 6
    wires := [⟨2, { declaration := { stated := some .class1NoHeap } },
      { declaration := { stated := some .class1NoHeap } }, true, false⟩] }
/-- One live setup on memory 0. -/
def x : Input := ⟨1, 1, 0⟩
/-- Memory 0 is open with a placement ceiling of 4096 bytes and nothing placed. -/
def fleet : Fleet := { live := [x], memory := fun _ => { linked := { budget := 4096 } } }
/-- A declared load that the 4096-byte ceiling covers. -/
def light : Load := ⟨1, 1, 1, 1, 1, 1, 0⟩
/-- The single-entry plan for `x`. -/
def one : Plan := { succeeded := [x], multi := false }

-- LRC-28 / L13: recording only the identifier of a refused route still lets `start?` return a
-- runtime handle, but the admitted transition refuses it; a heap-admitted route passes.
#guard !heapOk disconnected && heapOk connected
#guard (prepareRoute fleet ⟨x⟩ disconnected).2 = .refused
#guard (start? (prepare fleet ⟨x⟩ disconnected.id).1 one).isSome
#guard (startAdmitted? (prepare fleet ⟨x⟩ disconnected.id).1 (fun _ => light) one).isNone
#guard (startAdmitted? (prepareRoute fleet ⟨x⟩ connected).1 (fun _ => light) one).isSome
#guard ((startAdmitted? (prepareRoute fleet ⟨x⟩ connected).1 (fun _ => light) one).bind
  (return? ∘ complete)).any fun ret => ret.1.length == 1
-- Load beyond the computed ceiling is not admitted.
#guard (startAdmitted? (prepareRoute fleet ⟨x⟩ connected).1 (fun _ => ⟨100, 0, 0, 0, 0, 0, 0⟩)
  one).isNone

end Regression

end UPProtocol.Basics.Transition
