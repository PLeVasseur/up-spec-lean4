import UPProtocol.Spec.Safety.Startup
import UPProtocol.Thm.Safety.StrictMode

/-!
# Startup evidence, fresh retry and runtime immutability

## Main definitions
`prepare` returns the route decisions used at `advance`.

## Main theorems
`entry_admits_all`, `retry_from_scratch`, `runtime_frozen` and `partial_group`.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/qos-conflicts.adoc
  `req~ssr-qos-consistent-declarations~1`, `req~ssr-qos-consistent-overflow~1`,
  `req~ssr-qos-consistent-history~1`
* safety/elements/up-rust/strict-mode/report-claims-and-packages.adoc
  `req~ssr-strict-report-claims-evidence-state~1`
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

/-- Fitting caller storage gets exactly the complete report, even on refusal. -/
theorem report_written (s : Setup) (active : s.mode ≠ .off)
    (fits : rows (reportFor s) ≤ s.capacity) :
    (prepare s).stored = some (reportFor s) ∧ (prepare s).report = some (reportFor s) ∧
      (prepare s).errors = (reportFor s).refusals := by
  simp [prepare, active, emitReport, fits]
  rfl

/-- Every logical report retains all active findings and requested claim details. -/
theorem report_content (s : Setup) (r : Report) (out : (prepare s).report = some r) :
    r.findings = (buildsFor s).flatMap RouteResult.findings ++ transition s.mode s.evidence ∧
    r.claims = (buildsFor s).flatMap claimRows ∧ r.refusals = (prepare s).errors ∧
    r.acknowledgements = ackRows s.routes s.evidence ∧
    r.failures = failureRows s.routes s.evidence ∧
    r.deviations = deviationRows s.routes s.evidence ∧
    r.packages = s.evidence.packages ∧ r.records = s.evidence.issues := by
  unfold prepare at *
  split at out
  · contradiction
  next active =>
    rw [ite_eq_right active]
    unfold emitReport at *
    split <;> rename_i h
    · rw [ite_eq_left h] at out
      cases out
      simp [reportFor]
    · rw [ite_eq_right h] at out
      cases out
      simp [reportFor]

/-- An undersized report cannot silently succeed or erase the computed findings. -/
theorem short_sink (s : Setup) (active : s.mode ≠ .off)
    (short : s.capacity < rows (reportFor s)) :
    (prepare s).stored = none ∧ (.setup, .storage) ∈ (prepare s).errors ∧
      (prepare s).report.map Report.findings = some (reportFor s).findings := by
  simp [prepare, active, emitReport, Nat.not_le.mpr short]

/-- Successful entry entails all three families of checks passed. -/
theorem entry_clear (s : Setup) (ok : (prepare s).errors = []) :
    coreErrors s = [] ∧
      (buildsFor s).filterMap (fun b => b.error.map fun c =>
        (Subject.route b.route.routeId, c)) = [] ∧
      (transition s.mode s.evidence).filterMap (fun f =>
        (dispatch s.mode f).map fun sub => (sub, Cause.policy f)) = [] := by
  have cleared : setupErrors s = [] := by
    unfold prepare at ok
    split at ok
    · exact ok
    · exact (emit_complete ..).2 ok
  simp only [setupErrors, List.append_eq_nil_iff] at cleared
  exact ⟨cleared.1.1, cleared.1.2, cleared.2⟩

/-- No installed transport can reuse a provider check under a different identity. -/
theorem entry_clock (s : Setup) (ok : (prepare s).errors = []) :
    s.readable = true ∧ s.check = ⟨s.provider, s.contract, true⟩ := by
  have clear := (entry_clear s ok).1
  simp [coreErrors] at clear
  grind

/-- Every shared-setting disagreement is fatal, in all four modes. -/
theorem entry_consistent (s : Setup) (ok : (prepare s).errors = []) :
    conflicts s.routes = [] ∧ normalized s.routes = true := by
  have clear := (entry_clear s ok).1
  simp [coreErrors] at clear
  grind

/-- In a successful setup, every pair on the same route agrees on all shared settings. -/
theorem entry_shared (s : Setup) (ok : (prepare s).errors = []) :
    s.routes.Pairwise (fun a b => a.routeId = b.routeId →
      a.requested.reliable = b.requested.reliable ∧
      a.requested.dropOldest = b.requested.dropOldest ∧
      a.requested.history = b.requested.history) := by
  have empty (xs : List (Nat × Shared)) (h : xs.eraseDups = []) : xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mem
    have kept := List.mem_eraseDups.mpr mem
    simp [h] at kept
  have clear := (entry_consistent s ok).1
  generalize s.routes = rs at clear ⊢
  induction rs with
  | nil => exact .nil
  | cons a rs ih =>
    rw [conflicts] at clear
    obtain ⟨head, tail⟩ := List.append_eq_nil_iff.mp (empty _ clear)
    refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
    intro b mem same
    apply (route_agreement a b same).mp
    exact List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp head b mem)

/-- A complete entry requires each route to pass independently, in every mode. -/
theorem entry_admits_all (s : Setup) (ok : (prepare s).errors = []) (r : Route)
    (mem : r ∈ s.routes) : (buildRoute s.mode r s.evidence).error = none := by
  have clear := (entry_clear s ok).2.1
  cases h : (buildRoute s.mode r s.evidence).error with
  | none => rfl
  | some c =>
    have present : (Subject.route (buildRoute s.mode r s.evidence).route.routeId, c) ∈
        (buildsFor s).filterMap
          (fun b => b.error.map fun cause => (Subject.route b.route.routeId, cause)) :=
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
