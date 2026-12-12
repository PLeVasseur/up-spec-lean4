import UPProtocol.Spec.Safety.EndToEndFFI
import UPProtocol.Thm.Safety.Isolation
import UPProtocol.Thm.Safety.PendingCleanup
import UPProtocol.Thm.Safety.Startup
import UPProtocol.Thm.Safety.StrictMode
import UPProtocol.Thm.Safety.Timing

/-!
# Conditional freedom from interference

## Main definitions
`Guarantee` scopes the results to one package and one opportunity.

## Main theorems
`freedom_from_interference`, `installation_refuses_short` and `enabled_delivery`.

## up-spec References
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~1`
* safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc `req~ssr-peer-fault-model~1`
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-peer-independent~1`, `req~ssr-no-drain-until-silent~1`
* safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc
  `aou~seooc-deployment-within-timing-package~1`
-/

namespace UPProtocol.Safety

/-- Admitted input always fits the configured outer extent. -/
theorem preflight_fits (c : Channel) (e : Envelope) (h : preflight c e = none) :
    e.outer.size ≤ 32 + c.maxInner := by
  unfold preflight at h
  split at h <;> first | contradiction | omega

/-- At most two slot probes and a single bounded sample per dispatch. -/
theorem bounded_plan (p : Package) (s : Receiver p) (x : Input) :
    let w := (planStep p s x).work
    w.slots ≤ 2 ∧ w.bytes ≤ 32 + p.channel.maxInner := by
  cases x with
  | offer writer e =>
    dsimp only [planStep, offerPlan]
    split
    · simp
    split
    · simp
    next ok =>
      have bound := preflight_fits _ _ ok
      split <;> simp [bound]
  | take i wall busy =>
    dsimp only [planStep, takePlan]
    split
    · simp
    split
    · simp
    split <;> simp_all
  | _ => simp [planStep]

/-- All operations pay fixed and dispatch costs, including retries and refusals. -/
theorem bounded_step (p : Package) (s : Receiver p) (x : Input) :
    p.costs.dispatch + p.costs.fixed ≤ (step p s x).cost ∧
      (step p s x).cost ≤ worst p := by
  have limits := bounded_plan p s x
  have slots := Nat.mul_le_mul_right p.costs.slot limits.1
  have bytes := Nat.mul_le_mul_right p.costs.perByte limits.2
  change _ ≤ charge p.costs (planStep p s x).work ∧ charge p.costs (planStep p s x).work ≤ _
  dsimp only [worst, charge]
  omega

/-- Arbitrary input and arbitrary cleanup interleaving preserve the owner ledger. -/
theorem run_balanced (p : Package) (s : Receiver p) (xs : List Input)
    (h : ∀ i, balanced (s.cells i)) : ∀ i, balanced ((run p s xs).cells i) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    change ∀ i, balanced ((run p (step p s x).next xs).cells i)
    apply ih
    change ∀ i, balanced ((applyUpdate p s.cells (planStep p s x).update).1 i)
    unfold applyUpdate
    split
    · exact h
    · exact update_balanced _ _ _ _ _ h

/-- An unauthorized writer cannot affect the queue, replay state or owner table. -/
theorem excluded_preserves (p : Package) (s : Receiver p) (writer : Nat) (e : Envelope)
    (outside : writer ≠ p.writer) :
    let after := (step p s (.offer writer e)).next
    after.queued = s.queued ∧ after.history = s.history ∧ after.cells = s.cells := by
  simp [step, planStep, offerPlan, outside, commit, applyUpdate]

/-- A scheduled first sample with good primitive checks gets a real application cell. -/
theorem enabled_delivery (p : Package) (s : Receiver p) (i : Nat) (e : Envelope)
    (b : Block) (wall : Option Nat) (v : UInt8) (slot : i < p.slots)
    (free : (s.cells i).stage = .free) (queued : s.queued = some e)
    (fresh : s.history.ref = none) (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (valid : expiry e wall = none) (format : e.encoding = p.channel.encoding)
    (parsed : parseBlock e.outer = some b) (check : checkBlock p.channel e b = none)
    (inner : decode b.payload = some v) :
    let out := step p s (.take i wall false)
    out.delivered = some v ∧ (out.next.cells i).bytes = [v] ∧
      (out.next.cells i).stage = .held := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    takeSample, valid, format, parsed, check, deliver, fresh, replay, inner, commit,
    applyUpdate, updatePool, slot, stepCell]

/-- Fair dispatch followed by a normal physical return frees the receiver's own cell. -/
theorem service_completion (p : Package) (s : Receiver p) (j : Nat)
    (slot : j < p.slots) (pending : (s.cells j).stage = .pending) :
    let t := token (poolId p) j (s.cells j)
    let out := run p s [.service j, .complete t .returned]
    (out.cells j).stage = .free ∧ (out.cells j).physical = (s.cells j).physical + 1 := by
  have result := normal_completion (poolId p) p.slots j s.cells slot pending
  exact ⟨result.2.1, result.2.2.1⟩

/-- The actual package must match, entry must succeed and the entire receiver starts fresh. -/
theorem installed_evidence (b : Boundaries) (p actual : Package) (s : Setup) (r : Receiver p)
    (ok : install b p actual s = some r) :
    p = actual ∧ boundaryChecks p b = true ∧ qualified p s = true ∧
    (prepare s).errors = [] ∧ r = {} := by
  unfold install at ok
  split at ok
  · cases ok
    grind
  · contradiction

/-- No policy or apparently fitting budget can override D below L at installation. -/
theorem installation_refuses_short (b : Boundaries) (p actual : Package) (s : Setup)
    (bad : p.timing.deadline < p.timing.latency) : install b p actual s = none := by
  cases ok : install b p actual s with
  | none => rfl
  | some r =>
    obtain ⟨_, _, ready, clear, _⟩ := installed_evidence _ _ _ _ _ ok
    simp [qualified] at ready
    have routes : s.routes = [p.route] := by grind
    have timing : p.route.requested.timing = some p.timing := by grind
    have pass := entry_admits_all s clear p.route (by simp [routes])
    rw [below_latency_all_modes _ _ _ _ timing bad] at pass
    contradiction

/-- Operational invariants under the stated platform contracts. -/
structure Guarantee (p : Package) (s : Setup) (state : Receiver p) (x : Input) : Prop where
  /-- Final binary passed both review phases. -/
  released : releaseGate p.image p.route.sources = true
  /-- The named route passed admission. -/
  admitted : (buildRoute s.mode p.route s.evidence).error = none
  /-- Deferred return paths are disjoint. -/
  isolation : ∀ path ∈ p.graph.paths, ∀ other ∈ p.graph.paths, ∀ o,
    path.operation = .release o → path ≠ other →
    ∀ resource ∈ closure p.graph path, resource ∉ closure p.graph other
  /-- Cell charges are conserved. -/
  conserved : ∀ j, balanced ((step p state x).next.cells j)
  /-- One opportunity fits the interval. -/
  bounded : (step p state x).cost ≤ p.budget.ftti
  /-- The configured reaction budget fits. -/
  reaction : reactionFits p.timing p.budget = true

/-- Any mixed trace from installation preserves accounting and bounds the next operation. -/
theorem freedom_from_interference (b : Boundaries) (p actual : Package) (s : Setup)
    (r : Receiver p) (xs : List Input) (x : Input) (ok : install b p actual s = some r) :
    Guarantee p s (run p r xs) x := by
  obtain ⟨_, _, ready, clear, rfl⟩ := installed_evidence _ _ _ _ _ ok
  simp [qualified] at ready
  have routes : s.routes = [p.route] := by grind
  have iso : servicesReady p.graph = true := by grind
  have fit : reactionFits p.timing p.budget = true := by grind
  have limit : worst p ≤ p.budget.routeLimit := by grind
  constructor
  · grind
  · exact entry_admits_all s clear p.route (by simp [routes])
  · intro path hp other hq o rel ne resource occupied
    exact release_disjoint _ _ _ _ iso hp hq rel ne _ occupied
  · exact run_balanced p (run p {} xs) [x] (run_balanced p {} xs (fun _ => by
      simp [balanced]))
  · apply Nat.le_trans (bounded_step p _ _).2
    apply Nat.le_trans limit
    unfold reactionFits at fit
    split at fit <;> simp_all
  · exact fit

/-- A matching setup has actual dispatch reservations for every owner at every slot. -/
theorem installed_service (b : Boundaries) (p actual : Package) (s : Setup)
    (r : Receiver p) (j : Nat) (o : Owner) (ok : install b p actual s = some r)
    (bound : j < p.slots) :
    ∃ path ∈ p.graph.paths, path.operation = .release o ∧ path.index = j := by
  obtain ⟨_, _, ready, _, _⟩ := installed_evidence _ _ _ _ _ ok
  simp [qualified] at ready
  exact slot_service p.graph p.slots j o (by grind) bound

/-- Every excluded-writer prefix preserves the exact delivery opportunity. -/
theorem excluded_prefix (p : Package) (s : Receiver p) (xs : List (Nat × Envelope))
    (outside : ∀ a ∈ xs, a.1 ≠ p.writer) :
    let after := run p s (xs.map fun a => .offer a.1 a.2)
    after.queued = s.queued ∧ after.history = s.history ∧ after.cells = s.cells := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a xs ih =>
    have first := excluded_preserves p s a.1 a.2 (outside a (by simp))
    have rest := ih (step p s (.offer a.1 a.2)).next (fun b hb => outside b (by simp [hb]))
    exact ⟨rest.1.trans first.1, rest.2.1.trans first.2.1, rest.2.2.trans first.2.2⟩

/-- A fresh authorized offer is delivered after any excluded prefix and a scheduled take. -/
theorem enabled_after_prefix (p : Package) (xs : List (Nat × Envelope))
    (outside : ∀ a ∈ xs, a.1 ≠ p.writer) (e : Envelope) (b : Block) (v : UInt8)
    (slot : 0 < p.slots) (metaOk : preflight p.channel e = none)
    (timeOk : expiry e (some e.idTimeMs) = none) (format : e.encoding = p.channel.encoding)
    (parsed : parseBlock e.outer = some b) (body : checkBlock p.channel e b = none)
    (inner : decode b.payload = some v) :
    let before := run p {} (xs.map fun a => .offer a.1 a.2)
    let queued := (step p before (.offer p.writer e)).next
    (step p queued (.take 0 (some e.idTimeMs) false)).delivered = some v := by
  let before := run p {} (xs.map fun a => .offer a.1 a.2)
  let queued := (step p before (.offer p.writer e)).next
  have kept := excluded_prefix p {} xs outside
  have empty : before.queued = none := kept.1
  have hist : before.history.ref = none := congrArg History.ref kept.2.1
  have free : (before.cells 0).stage = .free :=
    congrArg (fun pool : Pool => (pool 0).stage) kept.2.2
  have cell : (queued.cells 0).stage = .free := by
    simp [queued, step, planStep, offerPlan, metaOk, empty, commit, applyUpdate, free]
  have arrived : queued.queued = some e := by
    simp [queued, step, planStep, offerPlan, metaOk, empty, commit]
  have fresh : queued.history.ref = none := by
    simp [queued, step, planStep, offerPlan, metaOk, empty, commit, hist]
  exact (enabled_delivery p queued 0 e b _ v slot cell arrived fresh
    (preflight_fits _ _ metaOk) timeOk format parsed body inner).1

/-- Installation supplies the budget for every scheduled winning path in a silent interval. -/
theorem installed_reaction (b : Boundaries) (p actual : Package) (s : Setup)
    (r : Receiver p) (ok : install b p actual s = some r)
    (monitor : Monitor) (xs : List Probe) (actualTime n j : Nat)
    (paths : Service → Prop) (winner : Service) (finite : p.timing.publication = some j)
    (report : monitor.origin ≤ actualTime + p.timing.latency)
    (fresh : monitor.credited = false)
    (contract : ∀ q, paths q → scheduled p.timing p.budget monitor.origin j q)
    (chosen : paths winner) (order : (silent p.timing n monitor xs).now ≤ winner.check) :
    ∃ done, (serve p.timing n (silent p.timing n monitor xs) winner).reacted = some done ∧
      done ≤ actualTime + p.budget.ftti := by
  have fit := (freedom_from_interference b p actual s r [] (.service 0) ok).reaction
  exact silence_progress p.timing p.budget n j actualTime monitor xs paths winner
    finite fit report fresh contract chosen order

/-- From entry through every subsequent operation, the offered QoS remains unchanged. -/
theorem installed_settings (b : Boundaries) (p actual : Package) (s : Setup)
    (r : Receiver p) (ok : install b p actual s = some r) (xs : List Action) :
    let started := (advance (.init 0) (.enter 0 s)).1
    frozen (xs.foldl (fun state a => (advance state a).1) started) = some [p.route] ∧
      p.route.requested = p.route.offered := by
  obtain ⟨_, _, ready, pass, _⟩ := installed_evidence _ _ _ _ _ ok
  simp [qualified] at ready
  have routes : s.routes = [p.route] := by grind
  constructor
  · apply runtime_frozen
    simp [enter_success s 0 pass, frozen, routes]
  · exact no_downgrade s.mode p.route s.evidence
      (entry_admits_all s pass p.route (by simp [routes]))

end UPProtocol.Safety
