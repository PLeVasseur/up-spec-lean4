import UPProtocol.Spec.Basics.Transition

/-!
# Per-transport handles and shared startup memories

## Main definitions
`prepare` takes only a setup handle. `start?`, `complete` and `return?` delimit a call.

## Main theorems
`cut_progress`, `earlier_survive`, `untouched_memory`, `stale_alias` and `return_order`.

## up-spec References
basics/resources/modes-and-lifetimes.adoc:331–419,447–472, `req~sdk-mode-no-setup-at-runtime~1`,
basics/resources/startup-memory.adoc:434–467,
`req~sdk-memory-sealed-on-enter-runtime-all-failure~1`,
basics/resources/startup-capacities.adoc:49–145,273–350, `req~sdk-memory-sealed-earlier-survive~1`,
basics/resources/startup-sealing.adoc:42–85,104–152.
-/

namespace UPProtocol.Basics.Transition

open Startup

/-- Retaining a setup alias cannot modify an entered transport or its memory. -/
theorem stale_alias (f : Fleet) (h : Handle .setup) (route : Nat) (old : h.input ∈ f.entered) :
    prepare f h route = (f, false) := by simp [prepare, old]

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
    cases hm : (f.memory m).phase <;> simp [complete, start, step, h, hm]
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

/-- A single entry leaves the memory open while a different live setup still needs it. -/
theorem shared_memory (f : Fleet) (p : Plan) (x : Input) (single : p.multi = false)
    (h : x ∈ f.live) (other : x ∉ taken p) :
    (start f p).fleet.memory x.memory = f.memory x.memory := by
  have absent : x.memory ∉ targets f p := by
    intro mem
    have test := (List.mem_filter.mp mem).2
    simp [single] at test
    exact other (test x h rfl)
  simp [start, absent]

end UPProtocol.Basics.Transition
