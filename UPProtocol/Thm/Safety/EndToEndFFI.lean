import UPProtocol.Spec.Safety.EndToEndFFI
import UPProtocol.Thm.Safety.Isolation
import UPProtocol.Thm.Safety.PendingCleanup
import UPProtocol.Thm.Safety.ProtectedTopic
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

/-- An admitted offer on either binding fits the configured private sample. -/
theorem arrival_fits (p : Package) (e : Envelope) (wall : Option Nat)
    (h : arrivalCheck p e wall = none) : e.outer.size ≤ 32 + p.channel.maxInner := by
  unfold arrivalCheck at h
  split at h
  · unfold pushCheck at h
    cases pre : preflight p.channel e with
    | none => exact preflight_fits _ _ pre
    | some why => simp [pre] at h
  · split at h <;> first | contradiction | omega

/-- At most two logical probes and a single bounded sample per dispatch. -/
theorem bounded_plan (p : Package) (s : Receiver p) (x : Input) :
    let w := (planStep p s x).work
    w.slots ≤ 2 ∧ w.bytes ≤ 32 + p.channel.maxInner := by
  cases x with
  | offer writer e wall a =>
    dsimp only [planStep, offerPlan]
    split
    · simp [Plan.work]
    split
    · simp [Plan.work]
    next ok =>
      have bound := arrival_fits _ _ _ ok
      split
      · simp [Plan.work]
      split <;> simp [Plan.work, bound]
  | take i wall busy =>
    dsimp only [planStep, takePlan]
    split
    · simp [Plan.work]
    split
    · simp [Plan.work]
    split <;> simp_all [Plan.work]
  | _ => simp [planStep, Plan.work]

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
    change ∀ i, balanced ((applyUpdate p s (planStep p s x).update).1 i)
    unfold applyUpdate
    split
    · exact h
    · exact update_balanced _ _ _ _ _ h

/-- Binding tenure is exactly the number of retained snapshots, zero or one. -/
def balancedQueue (q : BindingQueue) : Prop :=
  q.acquired = q.released + q.sample.isSome.toNat

/-- Every movement conserves the binding credit, including eviction and drop-newest. -/
theorem move_balanced (q : BindingQueue) (m : Movement) (h : balancedQueue q) :
    balancedQueue (move q m) := by
  cases m <;> simp [balancedQueue, move] at * <;> omega

/-- A mixed trace conserves both the binding credit and the receiver instance. -/
theorem run_binding (p : Package) (s : Receiver p) (xs : List Input)
    (h : balancedQueue s.binding) :
    balancedQueue (run p s xs).binding ∧ (run p s xs).instanceId = s.instanceId := by
  induction xs generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons x xs ih =>
    exact ih (step p s x).next (move_balanced s.binding (planStep p s x).movement h)

/-- One route delta on the selected loss key and no increment on any other key. -/
theorem loss_accounting (p : Package) (s : Receiver p) (x : Input) (key : Loss) :
    let out := step p s x
    out.next.losses key =
      if out.loss = some key then saturating (s.losses key) 1 else s.losses key := by
  rfl

/-- No free owner slot means a failed poll. The queued sample and loss counts survive. -/
theorem poll_no_loss (p : Package) (s : Receiver p) (i : Nat) (wall : Option Nat) (busy : Bool)
    (blocked : p.slots ≤ i ∨ (s.cells i).stage ≠ .free) :
    let out := step p s (.take i wall busy)
    out.loss = none ∧ out.next.binding = s.binding ∧ out.next.losses = s.losses ∧
      out.next.blockedPolls = saturating s.blockedPolls 1 := by
  simp [step, planStep, takePlan, blocked, commit, lossEvent, refusalLoss, move]
  funext key
  simp [book]

/-- An unauthorized writer cannot affect the queue, monitor, replay state or owner table. -/
theorem excluded_preserves (p : Package) (s : Receiver p) (writer : Nat) (e : Envelope)
    (wall : Option Nat) (a : Arrival) (outside : writer ≠ p.writer) :
    let after := (step p s (.offer writer e wall a)).next
    after.binding = s.binding ∧ after.monitor = s.monitor ∧ after.history = s.history ∧
      after.cells = s.cells := by
  simp [step, planStep, offerPlan, outside, commit, applyUpdate, track, move]

/-- An ingress failure cannot evict a fresh sample or restart the silence interval. -/
theorem ingress_refused (p : Package) (s : Receiver p) (e : Envelope) (wall : Option Nat)
    (a : Arrival) (why : Fault) (bad : arrivalCheck p e wall = some why) :
    let out := step p s (.offer p.writer e wall a)
    out.refusal = some why ∧ out.next.binding = s.binding ∧ out.next.monitor = s.monitor ∧
      out.next.history = s.history ∧ out.loss = refusalLoss why := by
  simp [step, planStep, offerPlan, bad, commit, track, move, lossEvent]

/-- On push a time refusal precedes protection checks and overflow, even on a full queue. -/
theorem push_time_first (p : Package) (e : Envelope) (wall : Option Nat) (why : Fault)
    (push : p.timing.binding = .push) (admitted : preflight p.channel e = none)
    (expired : expiry e wall = some why) : arrivalCheck p e wall = some why := by
  simp [arrivalCheck, push, pushCheck, admitted, expired]

/-- A successful scheduled take transfers exactly the decoded value into a charged cell. -/
theorem enabled_delivery (p : Package) (s : Receiver p) (i : Nat) (e : Envelope)
    (wall : Option Nat) (busy : Bool) (v : UInt8) (slot : i < p.slots)
    (free : (s.cells i).stage = .free) (queued : s.binding.sample = some e)
    (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (good : (receive p.channel s.history e wall busy).value = some v) :
    let out := step p s (.take i wall busy)
    out.delivered = some v ∧ (out.next.cells i).bytes = [v] ∧
      (out.next.cells i).stage = .held ∧ out.next.binding.sample = none ∧
      out.next.binding.released = s.binding.released + 1 ∧
      (out.next.cells i).issued = (s.cells i).issued + 1 := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    good, commit, applyUpdate, updatePool, slot, stepCell, move]

/-- Fair dispatch followed by a normal physical return frees the receiver's own cell. -/
theorem service_completion (p : Package) (s : Receiver p) (j : Nat)
    (slot : j < p.slots) (pending : (s.cells j).stage = .pending) :
    let t := token (poolId p s.instanceId) j (s.cells j)
    let out := run p s [.service j, .complete t .returned]
    (out.cells j).stage = .free ∧ (out.cells j).physical = (s.cells j).physical + 1 := by
  have result := normal_completion (poolId p s.instanceId) p.slots j s.cells slot pending
  exact ⟨result.2.1, result.2.2.1⟩

/-- The actual package must match, entry must succeed and the entire receiver starts fresh. -/
theorem installed_evidence (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat} (r : Receiver p)
    (ok : install b p actual s serial = some r) :
    p = actual ∧ b.fresh p.memory.readerRegion serial = true ∧
    boundaryChecks p b = true ∧ qualified p s = true ∧
    (prepare s).errors = [] ∧ r = { instanceId := serial } := by
  unfold install at ok
  split at ok
  · cases ok
    grind
  · contradiction

/-- No policy or apparently fitting budget can override D below L at installation. -/
theorem installation_refuses_short (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat}
    (bad : p.timing.deadline < p.timing.latency) : install b p actual s serial = none := by
  cases ok : install b p actual s serial with
  | none => rfl
  | some r =>
    obtain ⟨_, _, _, ready, clear, _⟩ := installed_evidence _ _ _ _ _ ok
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
  /-- The binding's own private queue tenure is conserved. -/
  queue : balancedQueue (step p state x).next.binding
  /-- Cell charges are conserved. -/
  conserved : ∀ j, balanced ((step p state x).next.cells j)
  /-- One opportunity fits the interval. -/
  bounded : (step p state x).cost ≤ p.budget.ftti
  /-- The configured reaction budget fits. -/
  reaction : reactionFits p.timing p.budget = true

/-- Any mixed trace from installation preserves accounting and bounds the next operation. -/
theorem freedom_from_interference (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat}
    (r : Receiver p) (xs : List Input) (x : Input) (ok : install b p actual s serial = some r) :
    Guarantee p s (run p r xs) x := by
  obtain ⟨_, _, _, ready, clear, rfl⟩ := installed_evidence _ _ _ _ _ ok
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
  · exact (run_binding p (run p { instanceId := serial } xs) [x]
      (run_binding p { instanceId := serial } xs rfl).1).1
  · exact run_balanced p (run p { instanceId := serial } xs) [x]
      (run_balanced p { instanceId := serial } xs (fun _ => by simp [balanced]))
  · apply Nat.le_trans (bounded_step p _ _).2
    apply Nat.le_trans limit
    unfold reactionFits at fit
    split at fit <;> simp_all
  · exact fit

/-- A matching setup has actual dispatch reservations for every owner at every slot. -/
theorem installed_service (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat}
    (r : Receiver p) (j : Nat) (o : Owner) (ok : install b p actual s serial = some r)
    (bound : j < p.slots) :
    ∃ path ∈ p.graph.paths, path.operation = .release o ∧ path.index = j := by
  obtain ⟨_, _, _, ready, _, _⟩ := installed_evidence _ _ _ _ _ ok
  simp [qualified] at ready
  exact slot_service p.graph p.slots j o (by grind) bound

/-- From entry through every subsequent operation, the offered QoS remains unchanged. -/
theorem installed_settings (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat}
    (r : Receiver p) (ok : install b p actual s serial = some r) (xs : List Action) :
    let started := (advance (.init 0) (.enter 0 s)).1
    frozen (xs.foldl (fun state a => (advance state a).1) started) = some [p.route] ∧
      p.route.requested = p.route.offered := by
  obtain ⟨_, _, _, ready, pass, _⟩ := installed_evidence _ _ _ _ _ ok
  simp [qualified] at ready
  have routes : s.routes = [p.route] := by grind
  constructor
  · apply runtime_frozen
    simp [enter_success s 0 pass, frozen, routes]
  · exact no_downgrade s.mode p.route s.evidence
      (entry_admits_all s pass p.route (by simp [routes]))

/-- The internal plan refines independent observable billing on every dispatch. -/
theorem work_refinement (p : Package) (s : Receiver p) (x : Input) :
    (planStep p s x).work = observedWork p s x (step p s x) := by
  cases x with
  | offer writer e wall a =>
    dsimp only [step, observedWork, planStep, offerPlan]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · cases hs : s.binding.sample <;> simp [Plan.work, commit, lossEvent, hs]
  | take i wall busy =>
    dsimp only [step, observedWork, planStep, takePlan]
    split
    · cases hs : s.binding.sample <;> simp [Plan.work, commit, move, hs]
    split
    · rfl
    split
    · simp_all [Plan.work, commit, move]
    · simp_all [Plan.work, commit, move]
      rename_i bound
      rw [ite_eq_right (Nat.not_lt.mpr bound)]
  | _ => rfl

/-- The charged cost follows from the operation observed, without consulting the plan. -/
theorem observed_cost (p : Package) (s : Receiver p) (x : Input) :
    (step p s x).cost = charge p.costs (observedWork p s x (step p s x)) := by
  rw [← work_refinement]
  rfl

end UPProtocol.Safety
