import UPProtocol.Spec.Basics.Transition

/-!
# Per-transport handles and shared startup memories

## Main definitions
`prepare` takes only a setup handle. `start?`, `complete` and `return?` delimit a call.

## Main theorems
`cut_progress`, `earlier_survive`, `untouched_memory`, `stale_alias` and `return_order`.
`failed_retired` and `register_fresh` establish permanent identity uniqueness.

## up-spec References
basics/resources/modes-and-lifetimes.adoc:444–472, `req~sdk-mode-no-setup-at-runtime~1`,
`req~sdk-mode-stale-init-setup-refusal-named~1`,
`req~sdk-mode-stale-init-setup-refusal-no-change~1`,
basics/resources/startup-memory.adoc, `req~sdk-memory-sealed-on-enter-runtime-all-failure~1`,
basics/resources/startup-capacities.adoc, `req~sdk-memory-sealed-earlier-survive~1`,
basics/resources/startup-sealing.adoc, `req~sdk-memory-sealing-late-setup-refused~1`.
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

/-- One completion step suffices, even with outstanding callbacks and setup losers. -/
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

end UPProtocol.Basics.Transition
