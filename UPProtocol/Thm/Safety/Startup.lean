import UPProtocol.Spec.Safety.Startup

/-!
# Startup evidence, fresh retry and runtime immutability

## Main definitions
`prepare` returns the route decisions used at `advance`.

## Main theorems
`entry_admits_all`, `retry_from_scratch`, `runtime_frozen` and `partial_group`.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/mode-entry.adoc `req~ssr-mode-entry~1`
* safety/requirements/up-rust/up-l1/runtime/mode-one-way-and-init-failure.adoc
  `req~ssr-mode-one-way~1`, `req~ssr-mode-fresh-checks-again~1`
* safety/elements/up-rust/build/build-checks-and-classic-routes.adoc
  `req~ssr-asil-build-check-refuses-unwind~1`
* safety/elements/up-rust/assumptions-of-use/build-configuration.adoc
  `aou~seooc-asil-profile-overflow-checks~1`
-/

namespace UPProtocol.Safety

/-- Release implies both compilation checks and matching complete-image provenance. -/
theorem release_evidence (i : Image) (ds : List Source) (ok : releaseGate i ds = true) :
    buildGate i = true ∧ i.abort = true ∧ i.linked = ds ∧ i.testLinked = false := by
  simp [releaseGate] at ok
  grind

/-- No failed route is lost on a short sink. -/
theorem emit_complete (bs : List RouteResult) (es : List (Subject × Cause)) (r : Report)
    (n : Nat) : (emitReport bs es r n).report.isSome = true ∧
      ((emitReport bs es r n).errors = [] → es = []) := by
  unfold emitReport
  split <;> simp

/-- Active modes always produce a report. Off never emits it. -/
theorem report_total (s : Setup) : (prepare s).report.isSome = decide (s.mode ≠ .off) := by
  dsimp only [prepare]
  by_cases h : s.mode = .off
  · simp [h]
  · simp only [h, ite_false]
    rw [(emit_complete ..).1]
    simp [h]

/-- A complete entry requires each route to pass independently, in every mode. -/
theorem entry_admits_all (s : Setup) (ok : (prepare s).errors = []) (r : Route)
    (mem : r ∈ s.routes) : (buildRoute s.mode r s.evidence).error = none := by
  have clear : (s.routes.map fun q => buildRoute s.mode q s.evidence).filterMap
      (fun b => b.error.map fun c => (Subject.route b.route.key, c)) = [] := by
    dsimp only [prepare] at ok
    by_cases h : s.mode = .off
    · simp only [h, ite_true, List.append_eq_nil_iff] at ok
      rw [h]
      exact ok.1.1.1.1
    simp only [h, ite_false] at ok
    have empty := (emit_complete ..).2 ok
    simp only [List.append_eq_nil_iff] at empty
    exact empty.1.1.1.1
  cases h : (buildRoute s.mode r s.evidence).error with
  | none => rfl
  | some c =>
    have present : (Subject.route (buildRoute s.mode r s.evidence).route.key, c) ∈
        (s.routes.map fun q => buildRoute s.mode q s.evidence).filterMap
          (fun b => b.error.map fun cause => (Subject.route b.route.key, cause)) :=
      List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨r, mem, rfl⟩, by simp [h]⟩
    simp [clear] at present

/-- Refusal consumes the handle. Fresh data must pass its own checks for a retry. -/
theorem retry_from_scratch (n : Nat) (s fresh : Setup) (err : Subject × Cause)
    (rest : List (Subject × Cause)) (fail : (prepare s).errors = err :: rest) :
    let after := (advance (.init n) (.enter n s)).1
    advance after (.enter n fresh) = (after, some .consumed) ∧
    ((advance after (.enter (n + 1) fresh)).1 = .running fresh.routes ↔
      (prepare fresh).errors = []) := by
  simp [advance, fail]
  cases (prepare fresh).errors <;> simp

/-- A single successful entry freezes exactly the requested route settings. -/
theorem enter_success (s : Setup) (n : Nat) (ok : (prepare s).errors = []) :
    advance (.init n) (.enter n s) = (.running s.routes, none) := by
  simp [advance, ok]

/-- No action sequence can reopen an instance or silently downgrade its admitted settings. -/
theorem runtime_frozen (p : Phase) (rs : List Route) (xs : List Action)
    (live : frozen p = some rs) :
    frozen (xs.foldl (fun state a => (advance state a).1) p) = some rs := by
  induction xs generalizing p with
  | nil => exact live
  | cons a xs ih =>
    apply ih
    cases p <;> cases a <;> simp_all [frozen, advance]

/-- Failure on the second transport cannot undo the first transport's entry. -/
theorem partial_group (s t : Setup) (n : Nat) (ok : (prepare s).errors = [])
    (err : Subject × Cause) (rest : List (Subject × Cause))
    (fail : (prepare t).errors = err :: rest) :
    enterGroup [(.init n, .enter n s), (.init n, .enter n t)] =
      [.running s.routes, .init (n + 1)] := by
  simp [enterGroup, advance, ok, fail]

/-- Only Locked is selectable in a strict-build image, including on a retry. -/
theorem image_locked (i : Image) (m : Mode) (fixed : i.locked = true)
    (allowed : imageMode i m = true) : m = .locked := by
  cases m <;> simp_all [imageMode, selectMode]

/-- Successful entry implements the one-way Basics placement cut for a single transport. -/
theorem startup_projection (s : Setup) (token : Nat) (xs : List Action)
    (pass : (prepare s).errors = []) :
    let next := (advance (.init token) (.enter token s)).1
    startupSealed (.init token) = false ∧
    startupSealed (xs.foldl (fun p a => (advance p a).1) next) = true := by
  simp only [enter_success s token pass, startupSealed]
  rw [runtime_frozen _ s.routes _ (by rfl)]
  exact ⟨rfl, rfl⟩

end UPProtocol.Safety
