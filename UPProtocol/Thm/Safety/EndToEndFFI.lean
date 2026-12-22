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
  `req~ssr-element-configurations~3`
* safety/requirements/up-rust/up-l1/route-observation/ttl-checking-and-refusal-causes.adoc
  `req~ssr-qos-ttl-checked-at-arrival~1`, `req~ssr-qos-ttl-checked-at-take~1`,
  `req~ssr-qos-ttl-one-cause~1`, `req~ssr-qos-ttl-refused-no-e2e-header-check~1`
* safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc
  `req~ssr-qos-deadline~4`
* safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc `req~ssr-peer-fault-model~1`
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-peer-independent~1`, `req~ssr-no-drain-until-silent~1`
* safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc
  `aou~seooc-deployment-within-timing-package~1`
* safety/elements/up-rust/strict-mode/how-checks-run.adoc
  `req~ssr-strict-lock~1`, `req~ssr-strict-lock-deployment-data-refused~1`
* safety/elements/up-rust/strict-mode/states.adoc
  `req~ssr-strict-default-state-locked~1`
-/

namespace UPProtocol.Safety

/-- `takeSampleTrace` produces the exact same `Receipt` as `takeSample` from one execution. -/
@[simp] theorem takeSampleTrace_fst (c : Channel) (h : History) (e : Envelope)
    (wall : Option Nat) (busy : Bool) :
    (takeSampleTrace c h e wall busy).1 = takeSample c h e wall busy := rfl

/-- `receiveTrace` produces the exact same `Receipt` as `receive` from one execution. -/
@[simp] theorem receiveTrace_fst (c : Channel) (h : History) (e : Envelope)
    (wall : Option Nat) (busy : Bool) :
    (receiveTrace c h e wall busy).1 = receive c h e wall busy := rfl

/-- Admitted input always fits both configured outer payload and raw metadata bounds. -/
theorem preflight_fits (c : Channel) (e : Envelope) (h : preflight c e = none) :
    e.outer.size ≤ 32 + c.maxInner ∧ e.metadataWorkBytes ≤ c.maxMetadataBytes := by
  unfold preflight at h
  split at h
  · contradiction
  · rename_i hNotOver
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNotOver
    exact hNotOver

/-- An admitted offer on either binding fits both outer payload and raw metadata bounds. -/
theorem arrival_fits (p : Package) (e : Envelope) (wall : Option Nat)
    (h : arrivalCheck p e wall = none) :
    e.outer.size ≤ 32 + p.channel.maxInner ∧
    e.metadataWorkBytes ≤ p.channel.maxMetadataBytes := by
  unfold arrivalCheck arrivalCheckTrace at h
  split at h
  · unfold pushCheckTrace at h
    cases pre : preflight p.channel e with
    | none => exact preflight_fits _ _ pre
    | some why => simp [pre] at h
  · split at h
    · contradiction
    · rename_i hNotOver
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNotOver
      exact hNotOver

/-- Offer metadata work is always bounded by `p.channel.maxMetadataBytes`. -/
theorem offer_meta_bounded (p : Package) (e : Envelope) :
    offerMetaBytes p e ≤ p.channel.maxMetadataBytes := by
  unfold offerMetaBytes
  split
  · split
    · exact Nat.zero_le _
    · rename_i hNotOver
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNotOver
      exact hNotOver.2
  · exact Nat.zero_le _

/-- A completed receive does the same work as the take it completes. -/
theorem received_work (p : Package) (s : Receiver p) (i t : Nat) (wall : Option Nat)
    (busy : Bool) :
    (planStep p s (.received i t wall busy)).work = (planStep p s (.take i wall busy)).work := rfl

/-- The observable billing of a completed receive is that of its take: the service point moves
no queue entry and charges no slot. -/
theorem received_observed (p : Package) (s : Receiver p) (i t : Nat) (wall : Option Nat)
    (busy : Bool) :
    observedWork p s (.received i t wall busy) (step p s (.received i t wall busy)) =
      observedWork p s (.take i wall busy) (step p s (.take i wall busy)) := rfl

/-- The Data-ID traversal uses at most the source component of the admitted metadata. -/
theorem id_bytes_fit (e : Envelope) (limit : Nat) (ok : e.metadataWorkBytes ≤ limit) :
    e.idBytes ≤ limit :=
  Nat.le_trans (text_bytes_charged e).2.2.1 ok

/-- The guarded push tariff fits even for hand-constructed receiver states. -/
theorem push_id_bound (e : Envelope) (stages : List AdmissionStage) (limit : Nat)
    (ok : e.idBytes ≤ limit) : pushIdWork e stages ≤ limit := by
  unfold pushIdWork
  split <;> omega

/-- At most two logical probes, one bounded outer sample and bounded raw metadata
validation per dispatch. -/
theorem bounded_plan (p : Package) (s : Receiver p) (x : Input) :
    let w := (planStep p s x).work
    w.slots ≤ 2 ∧ w.bytes ≤ 32 + p.channel.maxInner ∧
      w.metaBytes ≤ p.channel.maxMetadataBytes := by
  cases x with
  | offer writer e wall a =>
    dsimp only [planStep, offerPlan]
    split
    · simp [Plan.work]
    have hMeta := offer_meta_bounded p e
    split
    · simp [Plan.work, hMeta]
    next ok =>
      have bound := (arrival_fits _ _ _ ok).1
      split
      · simp [Plan.work, hMeta]
      split
      · simp [Plan.work, hMeta]
      · cases p.timing.binding <;> simp [Plan.work, QueuedSample.envelope, bound, hMeta]
  | take i wall busy =>
    dsimp only [planStep, takePlan]
    split
    · simp [Plan.work]
    cases hs : s.binding.queued with
    | none => simp [Plan.work]
    | some q =>
      cases q with
      | validatedPush e =>
        dsimp only
        split
        · simp [Plan.work]
        · rename_i hNotOver
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNotOver
          simp [Plan.work, hNotOver.1, push_id_bound e _ _ hNotOver.2]
      | rawPull e =>
        dsimp only
        split
        · simp [Plan.work]
        · rename_i hNotOver
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNotOver
          simp [Plan.work, hNotOver.1, hNotOver.2]
  | received i t wall busy =>
    rw [received_work]
    dsimp only [planStep, takePlan]
    split
    · simp [Plan.work]
    cases hs : s.binding.queued with
    | none => simp [Plan.work]
    | some q =>
      cases q with
      | validatedPush e =>
        dsimp only
        split
        · simp [Plan.work]
        · rename_i hNotOver
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNotOver
          simp [Plan.work, hNotOver.1, push_id_bound e _ _ hNotOver.2]
      | rawPull e =>
        dsimp only
        split
        · simp [Plan.work]
        · rename_i hNotOver
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNotOver
          simp [Plan.work, hNotOver.1, hNotOver.2]
  | _ => simp [planStep, Plan.work]

/-- All operations pay fixed and dispatch costs and fit within `worst p` including
bounded metadata validation. -/
theorem bounded_step (p : Package) (s : Receiver p) (x : Input) :
    p.costs.dispatch + p.costs.fixed ≤ (step p s x).cost ∧
      (step p s x).cost ≤ worst p := by
  have limits := bounded_plan p s x
  have slots := Nat.mul_le_mul_right p.costs.slot limits.1
  have bytes := Nat.mul_le_mul_right p.costs.perByte limits.2.1
  have metaB := Nat.mul_le_mul_right p.costs.perMetaByte limits.2.2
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
  q.acquired = q.released + q.queued.isSome.toNat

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
    (wall : Option Nat) (a : QueueArrival) (outside : writer ≠ p.writer) :
    let after := (step p s (.offer writer e wall a)).next
    after.binding = s.binding ∧ after.monitor = s.monitor ∧ after.history = s.history ∧
      after.cells = s.cells := by
  simp [step, planStep, offerPlan, outside, commit, applyUpdate, track, Plan.emitted,
    Movement.boundary, move]

/-- An ingress failure cannot evict a fresh sample or restart the silence interval. -/
theorem ingress_refused (p : Package) (s : Receiver p) (e : Envelope) (wall : Option Nat)
    (a : QueueArrival) (why : Fault) (bad : arrivalCheck p e wall = some why) :
    let out := step p s (.offer p.writer e wall a)
    out.refusal = some why ∧ out.next.binding = s.binding ∧ out.next.monitor = s.monitor ∧
      out.next.history = s.history ∧ out.loss = refusalLoss why := by
  have hBad : (arrivalCheckTrace p e wall).1 = some why := bad
  simp [step, planStep, offerPlan, hBad, commit, track, Plan.emitted, Movement.boundary,
    move, lossEvent]

/-- On push a time refusal precedes protection checks and overflow, even on a full queue. -/
theorem push_time_first (p : Package) (e : Envelope) (wall : Option Nat) (why : Fault)
    (push : p.timing.binding = .push) (admitted : preflight p.channel e = none)
    (expired : expiry e wall = some why) : arrivalCheck p e wall = some why := by
  simp [arrivalCheck, arrivalCheckTrace, push, pushCheckTrace, admitted, expired]

/-- A validated push snapshot calls `takeSampleTrace` directly without repeating
`preflight`. Reaching decode bills source authority bytes independently. -/
theorem push_take_skips_preflight (p : Package) (s : Receiver p) (i : Nat) (e : Envelope)
    (wall : Option Nat) (busy : Bool) (slot : i < p.slots) (free : (s.cells i).stage = .free)
    (queued : s.binding.queued = some (.validatedPush e))
    (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (idFit : e.idBytes ≤ p.channel.maxMetadataBytes) :
    let d := takePlan p s i wall busy
    d.error = (takeSample p.channel s.history e wall busy).error ∧
    d.value = (takeSample p.channel s.history e wall busy).value ∧
    d.metaExamined = pushIdWork e d.admissionStages ∧
    AdmissionStage.preflight ∉ d.admissionStages := by
  have hNoPre : AdmissionStage.preflight ∉ (takeSampleTrace p.channel s.history e wall busy).2 := by
    unfold takeSampleTrace takeSampleCore stagesOfCounts
    cases expiry e wall <;> simp
    cases protection p.channel e <;> simp
  simp [takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    Nat.not_lt.mpr idFit, hNoPre]

/-- A raw pull sample executes full `receiveTrace` (including `preflight` once) with
bounded metadata validation work. -/
theorem pull_take_runs_full_receive (p : Package) (s : Receiver p) (i : Nat) (e : Envelope)
    (wall : Option Nat) (busy : Bool) (slot : i < p.slots) (free : (s.cells i).stage = .free)
    (queued : s.binding.queued = some (.rawPull e))
    (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (metaB : e.metadataWorkBytes ≤ p.channel.maxMetadataBytes) :
    let d := takePlan p s i wall busy
    d.error = (receive p.channel s.history e wall busy).error ∧
    d.value = (receive p.channel s.history e wall busy).value ∧
    d.metaExamined = e.metadataWorkBytes ∧
    AdmissionStage.preflight ∈ d.admissionStages := by
  have hPre : AdmissionStage.preflight ∈ (receiveTrace p.channel s.history e wall busy).2 := by
    unfold receiveTrace receiveCore takeSampleCore stagesOfCounts
    cases preflight p.channel e <;> simp
    cases expiry e wall <;> simp
    cases protection p.channel e <;> simp
  simp [takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size, Nat.not_lt.mpr metaB,
    hPre]

/-- A successful scheduled take transfers exactly the decoded value into a charged cell. -/
theorem enabled_delivery (p : Package) (s : Receiver p) (i : Nat) (q : QueuedSample)
    (wall : Option Nat) (busy : Bool) (v : UInt8) (slot : i < p.slots)
    (free : (s.cells i).stage = .free) (queued : s.binding.queued = some q)
    (size : q.envelope.outer.size ≤ 32 + p.channel.maxInner)
    (metaB : q.envelope.metadataWorkBytes ≤ p.channel.maxMetadataBytes)
    (good : (match q with
      | .validatedPush e => takeSample p.channel s.history e wall busy
      | .rawPull e => receive p.channel s.history e wall busy).value = some v) :
    let out := step p s (.take i wall busy)
    out.delivered = some v ∧ (out.next.cells i).bytes = [v] ∧
      (out.next.cells i).stage = .held ∧ out.next.binding.sample = none ∧
      out.next.binding.released = s.binding.released + 1 ∧
      (out.next.cells i).issued = (s.cells i).issued + 1 := by
  cases q with
  | validatedPush e =>
    dsimp only [QueuedSample.envelope] at size metaB
    have idFit := id_bytes_fit e _ metaB
    simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
      Nat.not_lt.mpr idFit, good, commit, applyUpdate, updatePool, slot, stepCell, move,
      BindingQueue.sample]
  | rawPull e =>
    dsimp only [QueuedSample.envelope] at size metaB
    simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
      Nat.not_lt.mpr metaB, good, commit, applyUpdate, updatePool, slot, stepCell, move,
      BindingQueue.sample]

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
/-- Every installed receiver has an independently declared ending path in its report. -/
theorem installed_owned_check (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat} (r : Receiver p) (ok : install b p actual s serial = some r) :
    ∃ id, (effectiveRoute p.route s.evidence).endingPath = .given (.declared id) ∧
      (p.route.routeId, .given (.declared id)) ∈ (reportFor s).endingPaths := by
  obtain ⟨_, _, _, ready, _, _⟩ := installed_evidence _ _ _ _ _ ok
  simp [qualified] at ready
  have routes : s.routes = [p.route] := by grind
  have own : receiverReady s p.route p.memory = true := by grind
  simp only [receiverReady, Bool.and_eq_true] at own
  obtain ⟨id, _, _, _, h⟩ := owned_path_reported (effectiveRoute p.route s.evidence)
    own.1.2 own.2
  exact ⟨id, h, by simp [reportFor, routes, h]⟩

/-- A successful take on an installed package has a held cell and an applicable path. -/
theorem installed_delivery_path (b : Boundaries) (p actual : Package) (cfg : Setup)
    {serial : Nat} (initial : Receiver p) (ok : install b p actual cfg serial = some initial)
    (s : Receiver p) (i : Nat) (q : QueuedSample)
    (wall : Option Nat) (busy : Bool) (v : UInt8) (slot : i < p.slots)
    (free : (s.cells i).stage = .free) (queued : s.binding.queued = some q)
    (size : q.envelope.outer.size ≤ 32 + p.channel.maxInner)
    (metaB : q.envelope.metadataWorkBytes ≤ p.channel.maxMetadataBytes)
    (good : (match q with
      | .validatedPush e => takeSample p.channel s.history e wall busy
      | .rawPull e => receive p.channel s.history e wall busy).value = some v) :
    ((step p s (.take i wall busy)).next.cells i).stage = .held ∧
    ∃ id, (effectiveRoute p.route cfg.evidence).endingPath = .given (.declared id) ∧
      (p.route.routeId, .given (.declared id)) ∈ (reportFor cfg).endingPaths := by
  exact ⟨(enabled_delivery p s i q wall busy v slot free queued size metaB good).2.2.1,
    installed_owned_check b p actual cfg initial ok⟩

/-- Physical budget under the installed clock convention. -/
theorem installed_duration_check (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat} (r : Receiver p) (ok : install b p actual s serial = some r) :
    p.route.budgetNs = some (p.budget.routeLimit * p.timing.clock.nsPerTick) := by
  obtain ⟨_, _, _, ready, _, _⟩ := installed_evidence _ _ _ _ _ ok
  simp [qualified] at ready
  have budget : p.route.budget = some p.budget.routeLimit := by grind
  have timing : p.route.requested.timing = some p.timing := by grind
  simp [Route.budgetNs, budget, timing]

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
    simp only [Setup.resolvedRoutes, routes, List.map_cons, List.map_nil] at pass
    rw [below_latency_all_modes s.mode (s.resolve p.route) s.evidence p.timing timing bad] at pass
    contradiction

private theorem take_history_bounded (p : Package) (s : Receiver p) (i : Nat)
    (wall : Option Nat) (busy : Bool) (h : s.history.bounded) :
    (takePlan p s i wall busy).history.bounded := by
  dsimp only [takePlan]
  split
  · exact h
  split
  · exact h
  · split
    · exact h
    · exact take_bounded p.channel s.history _ wall busy {} h
  · split
    · exact h
    · exact receive_bounded p.channel s.history _ wall busy h

/-- Arbitrary steps preserve bounded, distinct replay evidence even under contention. -/
theorem step_history_bounded (p : Package) (s : Receiver p) (x : Input)
    (h : s.history.bounded) : (step p s x).next.history.bounded := by
  change (planStep p s x).history.bounded
  cases x with
  | offer writer e wall a =>
    dsimp only [planStep, offerPlan]
    repeat' first | exact h | split
  | take i wall busy | received i _ wall busy => exact take_history_bounded p s i wall busy h
  | _ => exact h

/-- Any trace starting with bounded replay evidence preserves its fixed budget. -/
theorem run_history_bounded (p : Package) (s : Receiver p) (xs : List Input)
    (h : s.history.bounded) : (run p s xs).history.bounded := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (step_history_bounded p s x h)

/-- Operational invariants under the stated platform contracts. -/
structure Guarantee (p : Package) (s : Setup) (state : Receiver p) (x : Input) : Prop where
  /-- Final binary passed both review phases. -/
  released : releaseGate p.image p.route.sources = true
  /-- The named route passed admission. -/
  admitted : (buildRoute s.mode (s.resolve p.route) s.evidence s.resolvedRoutes).error = none
  /-- The owned receiver has an applicable path from independent setup evidence. -/
  ending : ∃ id, (effectiveRoute p.route s.evidence).endingPath = .given (.declared id) ∧
    (p.route.routeId, .given (.declared id)) ∈ (reportFor s).endingPaths
  /-- Every required resource guarantee is established against this setup. -/
  resources : ∀ sc g, requiredFor s sc g = true → establishedFor s sc g = true
  /-- Deferred return paths are disjoint. -/
  isolation : ∀ path ∈ p.graph.paths, ∀ other ∈ p.graph.paths, ∀ o,
    path.operation = .release o → path ≠ other →
    ∀ resource ∈ closure p.graph path, resource ∉ closure p.graph other
  /-- Replay observations and potential losses fit their separate fixed budgets. -/
  history : (step p state x).next.history.bounded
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
  · exact installed_owned_check b p actual s _ ok
  · exact fun sc g req => (entry_guarantees_established s clear sc g req).2
  · intro path hp other hq o rel ne resource occupied
    exact release_disjoint _ _ _ _ iso hp hq rel ne _ occupied
  · exact step_history_bounded p _ x
      (run_history_bounded p { instanceId := serial } xs
        ⟨rfl, by simp [Wires.Replay.Bounded]⟩)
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
  · exact no_downgrade s.mode (s.resolve p.route) s.evidence
      (by simpa only [Setup.resolvedRoutes, routes, List.map_cons, List.map_nil] using
        entry_admits_all s pass p.route (by simp [routes]))

/-- Neither `install` nor `installChecked` admits a setup with a non-`Locked` mode when either
the binary image or the setup carries the strict-build lock
(`req~ssr-strict-lock~1`, `req~ssr-strict-lock-deployment-data-refused~1`,
`req~ssr-strict-default-state-locked~1`). -/
theorem strict_lock_no_install (b : Boundaries) (p actual : Package) (s : Setup) (serial : Nat)
    (locked : p.image.locked = true ∨ s.locked = true) (nonLocked : s.mode ≠ .locked) :
    install b p actual s serial = none ∧
    ∀ r, installChecked b p actual s serial ≠ .ok r := by
  have hEither : qualified p s = false ∨ (prepare s).errors ≠ [] := by
    rcases locked with hImg | hSetup
    · left
      have hIm : imageMode p.image s.mode = false := by
        cases hm : s.mode <;> simp_all [imageMode, selectMode]
      simp [qualified, hIm]
    · right
      exact (strict_lock_refuses_prepare s hSetup nonLocked).1
  refine ⟨?_, ?_⟩
  · unfold install
    rcases hEither with hQ | hPrep
    · simp [hQ]
    · simp [hPrep]
  · intro r hOk
    unfold installChecked at hOk
    split at hOk
    · contradiction
    split at hOk
    · contradiction
    split at hOk
    · contradiction
    cases hCh : checkChannel p.channel with
    | error ce => simp [hCh] at hOk
    | ok _ =>
      simp only [hCh] at hOk
      split at hOk
      · contradiction
      split at hOk
      · contradiction
      · rename_i hEmpty
        split at hOk
        · contradiction
        · rename_i hQual
          rcases hEither with hQ | hPrep
          · simp [hQ] at hQual
          · simp at hEmpty
            exact hPrep hEmpty

private theorem take_refines (p : Package) (s : Receiver p) (i : Nat) (wall : Option Nat)
    (busy : Bool) :
    (planStep p s (.take i wall busy)).work =
      observedWork p s (.take i wall busy) (step p s (.take i wall busy)) := by
  dsimp only [step, observedWork, planStep, takePlan]
  by_cases hBlk : p.slots ≤ i ∨ (s.cells i).stage ≠ .free
  · simp only [hBlk, ↓reduceIte]
    cases hq : s.binding.queued with
    | none => simp [Plan.work]
    | some q => cases q <;> simp [Plan.work, commit, move, hq]
  · simp only [hBlk, ↓reduceIte]
    cases hq : s.binding.queued with
    | none => simp [Plan.work]
    | some q =>
      cases q with
      | validatedPush e =>
        by_cases hSz : 32 + p.channel.maxInner < e.outer.size
        · simp [Plan.work, commit, move, hq, hSz]
        · by_cases big : p.channel.maxMetadataBytes < e.idBytes <;>
            simp [Plan.work, commit, move, hq, hSz, big]
      | rawPull e =>
        by_cases hOver : 32 + p.channel.maxInner < e.outer.size ∨
            p.channel.maxMetadataBytes < e.metadataWorkBytes
        · rcases hOver with h1 | h2
          · simp [Plan.work, commit, move, hq, h1]
          · simp [Plan.work, commit, move, hq, h2]
        · have ⟨h1, h2⟩ := not_or.mp hOver
          simp [Plan.work, commit, move, hq, h1, h2]

/-- The internal plan refines independent observable billing on every dispatch, including
bounded metadata work across acceptance and refusal paths. -/
theorem work_refinement (p : Package) (s : Receiver p) (x : Input) :
    (planStep p s x).work = observedWork p s x (step p s x) := by
  cases x with
  | offer writer e wall a =>
    dsimp only [step, observedWork, planStep, offerPlan]
    by_cases hw : writer = p.writer
    · subst hw
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      cases hArr : (arrivalCheckTrace p e wall).1 with
      | some why => simp [Plan.work, commit]
      | none =>
        by_cases hRep : boundaryOK s a = true
        · simp only [hRep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hDrop : s.binding.sample.isSome = true ∧ p.route.requested.dropOldest = false
          · simp [Plan.work, commit, lossEvent, hDrop.1, hDrop.2]
          · have hCond : (s.binding.sample.isSome && !p.route.requested.dropOldest) = false := by
              cases hs : s.binding.sample.isSome <;> cases hd : p.route.requested.dropOldest <;>
                simp_all
            simp only [hCond, Bool.false_eq_true, ↓reduceIte]
            cases p.timing.binding <;> cases hq : s.binding.queued <;>
              simp [Plan.work, commit, lossEvent, BindingQueue.sample, QueuedSample.envelope, hq]
        · simp [Plan.work, commit, hRep]
    · simp [hw, Plan.work]
  | take i wall busy => exact take_refines p s i wall busy
  | received i t wall busy =>
    rw [received_work, received_observed]
    exact take_refines p s i wall busy
  | submit _ => rfl
  | forget _ => rfl
  | service _ => rfl
  | complete _ _ => rfl
  | observe _ | report _ => rfl

/-- The charged cost follows from the operation observed, without consulting the plan. -/
theorem observed_cost (p : Package) (s : Receiver p) (x : Input) :
    (step p s x).cost = charge p.costs (observedWork p s x (step p s x)) := by
  rw [← work_refinement]
  rfl

/-- Typed installation preserves the success projection of `install`. -/
theorem install_checked_to_option (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) :
    (installChecked b p actual s serial).toOption = install b p actual s serial := by
  unfold installChecked install
  by_cases hp : p = actual
  · subst hp
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    by_cases hf : b.fresh p.memory.readerRegion serial = true
    · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases hb : boundaryChecks p b = true
      · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        cases hc : checkChannel p.channel with
        | error ce =>
          have hCh : channelReady p.channel = false := by
            simp [channelReady, hc, Except.isOk, Except.toBool]
          have hQ : qualified p s = false := by simp [qualified, hCh]
          simp [hQ, Except.toOption]
        | ok vp =>
          by_cases ha : access p.memory p.writer = true
          · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases he : (prepare s).errors = []
            · simp only [he, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                and_true]
              by_cases hq : qualified p s = true
              · simp [hq, Except.toOption]
              · simp [hq, Except.toOption]
            · have hne : (prepare s).errors.isEmpty = false := by
                cases h : (prepare s).errors <;> simp_all
              simp [hne, he, Except.toOption]
          · have hQ : qualified p s = false := by simp [qualified, ha]
            simp [ha, hQ, Except.toOption]
      · simp [hb, Except.toOption]
    · simp [hf, Except.toOption]
  · simp [hp, Except.toOption]

/-- A successful checked installation in any reporting mode has an actual stored entry
with an independent execution context and the setup path's exact identifier. -/
theorem checked_path_stored (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat} (r : Receiver p) (ok : installChecked b p actual s serial = .ok r)
    (active : s.mode ≠ .off) :
    ∃ rep id ctx, (prepare s).stored = some rep ∧ p.route.endingContext = some (id, ctx) ∧
      independentEnding ctx = true ∧ (p.route.routeId, .given (.declared id)) ∈ rep.endingPaths ∧
      ReportObligation s rep := by
  have installed : install b p actual s serial = some r := by
    rw [← install_checked_to_option, ok]; rfl
  obtain ⟨_, _, _, ready, clear, _⟩ := installed_evidence _ _ _ _ _ installed
  have stored : (prepare s).stored = some (reportFor s) := by
    unfold prepare at clear ⊢
    simp only [active, ↓reduceIte] at clear ⊢
    split at clear <;> rename_i h
    · contradiction
    · rw [ite_eq_right h]
  simp [qualified] at ready
  have routes : s.routes = [p.route] := by grind
  obtain ⟨id, ctx, origin, independent, path⟩ := receiver_path_stored s p.route p.memory _
    (by grind) (by simp [routes]) stored
  exact ⟨_, id, ctx, stored, origin, independent, path, stored_obligation s _ stored⟩

/-- Neither installation API can enable the owned-value receiver on a non-owning route
or with only a reporting fallback in place of an independent setup declaration. -/
theorem install_requires_ending (b : Boundaries) (p actual : Package) (s : Setup) (serial : Nat)
    (bad : (effectiveRoute p.route s.evidence).owns = false ∨
      p.route.hasIndependentEnding = false) :
    install b p actual s serial = none ∧ (installChecked b p actual s serial).isOk = false := by
  have rejected : receiverReady s p.route p.memory = false := by
    rcases bad with h | h <;> simp [receiverReady, h]
  have absent : install b p actual s serial = none := by simp [install, qualified, rejected]
  refine ⟨absent, ?_⟩
  rw [← install_checked_to_option] at absent
  cases result : installChecked b p actual s serial with
  | error _ => rfl
  | ok _ => simp [result, Except.toOption] at absent

/-- Channel failures propagate their typed `ChannelError` (including
`ReceivingIssue`) out of `installChecked`. -/
theorem install_checked_preserves_channel_error (b : Boundaries) (p : Package) (s : Setup)
    (serial : Nat) (ce : ChannelError)
    (hf : b.fresh p.memory.readerRegion serial = true)
    (hb : boundaryChecks p b = true)
    (hce : checkChannel p.channel = .error ce) :
    installChecked b p p s serial = .error (.channelRefused ce) := by
  simp [installChecked, hf, hb, hce]

/-- The checked API propagates the whole tagged error, including all affected senders
and the exact receiving role, without selecting just its first relation. -/
theorem install_checked_shared_senders (b : Boundaries) (p : Package) (s : Setup)
    (serial : Nat) (hf : b.fresh p.memory.readerRegion serial) (hb : boundaryChecks p b)
    (rs : List Wires.E2E.Relation) (perm : (channelPlan p.channel).senders.Perm rs)
    (bad : (Wires.E2E.context p.channel.locality).isNone) (fmt : originatable p.channel.formats)
    (endpoint : Basics.endpoint (some p.channel.source) Basics.UUri.topic)
    (iss : Profile.Wires.Identity.ReceivingIssue)
    (fail : Profile.Wires.Identity.validateReceiving (channelReceivingPlan p.channel) =
      .error iss) :
    installChecked b p p s serial = .error (.channelRefused (.receivingPlanRefused iss)) ∧
    iss.receivingRole = "protected-topic-receiver" ∧ iss.origin = .receiver ∧
    iss.sendingRole = none ∧
    ∀ u, u ∈ iss.affectedSenders ↔ ∃ r ∈ rs, r.sender = u := by
  have keep := shared_channel_coverage p.channel rs perm bad fmt endpoint iss fail
  exact ⟨install_checked_preserves_channel_error b p s serial _ hf hb keep.1, keep.2⟩

/-- (`req~ssr-element-configurations~3`): a package mismatch between declared and actual
composition package is refused by both `installChecked` and `install`. -/
theorem install_refuses_package_mismatch (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (hNe : p ≠ actual) :
    installChecked b p actual s serial = .error .packageMismatch ∧
    install b p actual s serial = none := by
  simp [installChecked, install, hNe]

/-- (`req~ssr-guarantee-unestablished-refused~1`, `req~sdk-guarantee-setup-refusal-status~4`):
in every strict-mode state, any required unestablished (including unconfigured orphan) guarantee
refuses both `install` and `installChecked`. -/
theorem install_refuses_unestablished_guarantee (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (sc : GuaranteeScope) (g : ResourceGuarantee)
    (req : requiredFor s sc g = true) (unest : establishedFor s sc g = false) :
    install b p actual s serial = none ∧ (installChecked b p actual s serial).isOk = false := by
  have hErr : (prepare s).errors ≠ [] := required_unestablished_refused s sc g req unest
  have hNone : install b p actual s serial = none := by
    simp [install, hErr]
  refine ⟨hNone, ?_⟩
  have hOpt := install_checked_to_option b p actual s serial
  rw [hNone] at hOpt
  cases hc : installChecked b p actual s serial with
  | error _ => rfl
  | ok _ => simp [hc, Except.toOption] at hOpt

/-- A missing transitive binding for a required guarantee prevents either installation
even if the declaration, message and scope fields are otherwise unchanged. -/
theorem install_requires_operation (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (sc : GuaranteeScope) (g : ResourceGuarantee) (d : GuaranteeDecl)
    (x : Reachability) (op : Nat) (req : requiredFor s sc g)
    (unique : resolveDecl s.guarantees sc g = .unique d)
    (analysis : s.reachability.filter (fun y =>
      y.scope == d.scope && y.guarantee == d.guarantee) = [x])
    (mem : op ∈ x.reached) (missing : operationBound s d x.message op = false) :
    install b p actual s serial = none ∧ (installChecked b p actual s serial).isOk = false := by
  apply install_refuses_unestablished_guarantee b p actual s serial sc g req
  simp [establishedFor, unique, DeclResolution.decl,
    missing_operation_not_established s d x op analysis mem missing]

/-- (`req~ssr-qos-ttl-checked-at-arrival~1`, `req~ssr-qos-ttl-one-cause~1`,
`req~ssr-qos-ttl-refused-no-e2e-header-check~1`, LRC-83): a push offer refused by expiry
or clock check stops its execution trace at `.ttl` and never lists `.protection`. -/
theorem push_offer_expired_stops_at_ttl (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (why : Fault)
    (hPush : p.timing.binding = .push)
    (hPre : preflight p.channel e = none)
    (hExp : expiry e wall = some why) :
    let out := step p s (.offer p.writer e wall a)
    out.refusal = some why ∧
    out.admissionStages = [.preflight, .ttl] ∧
    AdmissionStage.protection ∉ out.admissionStages := by
  simp [step, planStep, offerPlan, arrivalCheckTrace, hPush, pushCheckTrace, hPre, hExp, commit]

/-- (`req~ssr-qos-ttl-checked-at-arrival~1`, LRC-83): a push offer refused at preflight stops
its execution trace at `.preflight` and lists neither `.ttl` nor `.protection`. -/
theorem push_offer_preflight_stops_at_preflight (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (why : Fault)
    (hPush : p.timing.binding = .push)
    (hPre : preflight p.channel e = some why) :
    let out := step p s (.offer p.writer e wall a)
    out.refusal = some why ∧
    out.admissionStages = [.preflight] := by
  simp [step, planStep, offerPlan, arrivalCheckTrace, hPush, pushCheckTrace, hPre, commit]

/-- (LRC-83): a zero metadata text-byte charge (`metadataWorkBytes = 0`, e.g., an empty-authority
push with no traceparent/token/sink) is independent of whether admission checks ran: a passing
push offer still records `[.preflight, .ttl, .protection]`. -/
theorem push_offer_zero_meta_still_records_stages (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival)
    (hPush : p.timing.binding = .push)
    (hPre : preflight p.channel e = none)
    (hExp : expiry e wall = none)
    (hProt : protection p.channel e = none)
    (hZero : e.metadataWorkBytes = 0) :
    let plan := offerPlan p s p.writer e wall a
    plan.metaExamined = 0 ∧
    plan.admissionStages = [.preflight, .ttl, .protection] := by
  have hMeta : offerMetaBytes p e = 0 := by
    simp [offerMetaBytes, hPush, hZero]
  have hAdm : arrivalCheckTrace p e wall = (none, [.preflight, .ttl, .protection]) := by
    simp [arrivalCheckTrace, hPush, pushCheckTrace, hPre, hExp, hProt]
  dsimp only [offerPlan]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hMeta, hAdm]
  split
  · simp
  · split <;> simp

/-- (`req~ssr-qos-ttl-checked-at-take~1`, `req~ssr-qos-ttl-one-cause~1`,
`req~ssr-qos-ttl-refused-no-e2e-header-check~1`, LRC-83): an expired push take stops its trace
at `.ttl`, debits a single refusal loss, and lists neither `.protection` nor `.e2eDecode`. -/
theorem push_take_expired_stops_at_ttl (p : Package) (s : Receiver p) (i : Nat) (e : Envelope)
    (wall : Option Nat) (busy : Bool) (why : Fault)
    (slot : i < p.slots) (free : (s.cells i).stage = .free)
    (queued : s.binding.queued = some (.validatedPush e))
    (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (idFit : e.idBytes ≤ p.channel.maxMetadataBytes)
    (hExp : expiry e wall = some why) :
    let out := step p s (.take i wall busy)
    out.refusal = some why ∧
    out.loss = refusalLoss why ∧
    (takePlan p s i wall busy).work.metaBytes = 0 ∧
    out.admissionStages = [.ttl] ∧
    AdmissionStage.protection ∉ out.admissionStages ∧
    AdmissionStage.e2eDecode ∉ out.admissionStages := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    Nat.not_lt.mpr idFit,
    takeSampleTrace, takeSampleCore, stagesOfCounts, hExp, commit, lossEvent,
    Plan.work, pushIdWork]

/-- (LRC-83): an unprotected push take stops its trace at `.protection` without `.e2eDecode`
and debits a single refusal loss. -/
theorem push_take_unprotected_stops_at_protection (p : Package) (s : Receiver p) (i : Nat)
    (e : Envelope) (wall : Option Nat) (busy : Bool) (why : Fault)
    (slot : i < p.slots) (free : (s.cells i).stage = .free)
    (queued : s.binding.queued = some (.validatedPush e))
    (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (idFit : e.idBytes ≤ p.channel.maxMetadataBytes)
    (hExp : expiry e wall = none)
    (hProt : protection p.channel e = some why) :
    let out := step p s (.take i wall busy)
    out.refusal = some why ∧
    out.loss = refusalLoss why ∧
    (takePlan p s i wall busy).work.metaBytes = 0 ∧
    out.admissionStages = [.ttl, .protection] ∧
    AdmissionStage.e2eDecode ∉ out.admissionStages := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    Nat.not_lt.mpr idFit,
    takeSampleTrace, takeSampleCore, stagesOfCounts, hExp, hProt, commit, lossEvent,
    Plan.work, pushIdWork]

/-- (`req~ssr-qos-ttl-checked-at-take~1`, `req~ssr-qos-ttl-one-cause~1`, LRC-83): an expired
pull take stops its trace at `[.preflight, .ttl]` and lists neither `.protection` nor
`.e2eDecode`. -/
theorem pull_take_expired_stops_at_ttl (p : Package) (s : Receiver p) (i : Nat) (e : Envelope)
    (wall : Option Nat) (busy : Bool) (why : Fault)
    (slot : i < p.slots) (free : (s.cells i).stage = .free)
    (queued : s.binding.queued = some (.rawPull e))
    (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (metaB : e.metadataWorkBytes ≤ p.channel.maxMetadataBytes)
    (hPre : preflight p.channel e = none)
    (hExp : expiry e wall = some why) :
    let out := step p s (.take i wall busy)
    out.refusal = some why ∧
    out.admissionStages = [.preflight, .ttl] ∧
    AdmissionStage.protection ∉ out.admissionStages ∧
    AdmissionStage.e2eDecode ∉ out.admissionStages := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    Nat.not_lt.mpr metaB, receiveTrace, receiveCore, hPre, takeSampleCore, stagesOfCounts,
    hExp, commit]

/-- Exact stage multiplicity on a passing push take: one TTL, one protection and one decode,
with zero preflight. -/
theorem push_take_passing_stages_once (p : Package) (s : Receiver p) (i : Nat) (e : Envelope)
    (wall : Option Nat) (busy : Bool)
    (slot : i < p.slots) (free : (s.cells i).stage = .free)
    (queued : s.binding.queued = some (.validatedPush e))
    (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (idFit : e.idBytes ≤ p.channel.maxMetadataBytes)
    (hExp : expiry e wall = none)
    (hProt : protection p.channel e = none) :
    let out := step p s (.take i wall busy)
    out.admissionStages = [.ttl, .protection, .e2eDecode] ∧
    (takePlan p s i wall busy).work.metaBytes = e.idBytes ∧
    (takeSampleCore p.channel s.history e wall busy).2 = ⟨0, 1, 1, 1⟩ := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    Nat.not_lt.mpr idFit,
    takeSampleTrace, takeSampleCore, stagesOfCounts, hExp, hProt, commit, Plan.work,
    pushIdWork]

-- Concrete LRC-83 (`E05-13`) and Stage 5 SID guards on short-circuit admission traces:
private def lrc83Channel : Channel :=
  { source := { authorityName := "", typeId := 0x1234, instanceId := 1, major := 1,
                resourceId := 0x8001 },
    resource := 0x8001,
    locality := .named "publisher.example",
    peer := .named "publisher.example",
    dataId := 0x75B13AE9,
    maxInner := 8,
    formats := ⟨0xf001, 0xf002, 0xf003, [0xf004], true⟩,
    increasing := true,
    limit := 2,
    receiverConfigured := .name "publisher.example",
    peerConfigured := .name "publisher.example" }

private def lrc83ZeroTextEnv : Envelope :=
  { attributes :=
      { id := some ⟨⟨(10 <<< 16) ||| 0x7000, by decide⟩, ⟨0x8000000000000000, by decide⟩⟩,
        kind := .publish,
        source := some lrc83Channel.source,
        ttl := ⟨5, by omega⟩,
        encoding := some lrc83Channel.formats.outer },
    metadataBytes := 32,
    payload := some (Array.replicate 32 0) }

-- Zero text bytes (`metadataWorkBytes == 0`) still records all 3 stages on push arrival:
#guard lrc83ZeroTextEnv.metadataWorkBytes == 0
#guard pushCheckTrace lrc83Channel lrc83ZeroTextEnv (some 15) ==
  (none, [.preflight, .ttl, .protection])
-- Expired push offer stops at `[.preflight, .ttl]` (never lists `.protection`):
#guard pushCheckTrace lrc83Channel lrc83ZeroTextEnv (some 16) ==
  (some .expired, [.preflight, .ttl])
-- Expired push take stops at `[.ttl]` with exact stage counts `⟨0, 1, 0, 0⟩`:
#guard (takeSampleCore lrc83Channel {} lrc83ZeroTextEnv (some 16) false).2 == ⟨0, 1, 0, 0⟩
#guard (takeSampleTrace lrc83Channel {} lrc83ZeroTextEnv (some 16) false).2 == [.ttl]
-- Unprotected push take at wall 15 stops at `[.ttl, .protection]` with `⟨0, 1, 1, 0⟩` (no decode):
#guard
  let unprot := { lrc83ZeroTextEnv with
    attributes := { lrc83ZeroTextEnv.attributes with encoding := some lrc83Channel.formats.inner } }
  (takeSampleCore lrc83Channel {} unprot (some 15) false).2 == ⟨0, 1, 1, 0⟩ &&
  (takeSampleTrace lrc83Channel {} unprot (some 15) false).2 == [.ttl, .protection]
-- Passing push take at wall 15 runs TTL once, protection once and decode once (`⟨0, 1, 1, 1⟩`):
#guard (takeSampleCore lrc83Channel {} lrc83ZeroTextEnv (some 15) false).2 == ⟨0, 1, 1, 1⟩
#guard (takeSampleTrace lrc83Channel {} lrc83ZeroTextEnv (some 15) false).2 ==
  [.ttl, .protection, .e2eDecode]
-- Expired pull take stops at `[.preflight, .ttl]` with `⟨1, 1, 0, 0⟩`:
#guard (receiveCore lrc83Channel {} lrc83ZeroTextEnv (some 16) false).2 == ⟨1, 1, 0, 0⟩
#guard (receiveTrace lrc83Channel {} lrc83ZeroTextEnv (some 16) false).2 == [.preflight, .ttl]


/-! ## Image-bound strict-lock qualification and installation (`W0C-SAF-02` hardening, `CL-4A`) -/

/-- Image-bound qualification requires the setup lock to equal the image lock, on top of every
governed `qualified` gate (`req~ssr-strict-lock~1`, `CL-4A`). -/
theorem qualifiedLocked_spec (p : Package) (s : Setup) :
    qualifiedLocked p s = true ↔ s.locked = p.image.locked ∧ qualified p s = true := by
  simp [qualifiedLocked]

/-- A setup whose lock differs from the package image's lock is never image-bound qualified, even
though the governed `qualified` is invariant to `Setup.locked` (`CL-4A`). -/
theorem qualifiedLocked_rejects_drift (p : Package) (s : Setup)
    (drift : s.locked ≠ p.image.locked) :
    qualifiedLocked p s = false := by
  simp [qualifiedLocked, drift]

/-- When the setup already carries the image lock, image-bound installation is exactly the
governed `installChecked`. -/
theorem installImageBound_eq (b : Boundaries) (p actual : Package) (s : Setup) (serial : Nat)
    (bound : s.locked = p.image.locked) :
    installImageBound b p actual s serial = installChecked b p actual s serial := by
  have : ({ s with locked := p.image.locked } : Setup) = s := by
    cases s; simp only at bound; simp [bound]
  simp [installImageBound, this]

/-- On a locked image, a non-`Locked` deployment state is never installed and never masked as
`.notQualified`: once the preceding package, serial, boundary, channel and access gates pass, the
refusal is the named setup refusal carrying the strict-lock finding
(`req~ssr-strict-lock-deployment-data-refused~1`, `CL-4A`). -/
theorem installImageBound_lock_refused (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (lockedImage : p.image.locked = true) (nonLocked : s.mode ≠ .locked) :
    (∀ r, installImageBound b p actual s serial ≠ .ok r) ∧
    installImageBound b p actual s serial ≠ .error .notQualified := by
  have hc : strictLockConflict { s with locked := p.image.locked } = true := by
    cases hm : s.mode <;> simp_all [strictLockConflict, selectMode]
  have hne := prepare_lock_refused _ hc
  have hErr : (prepare { s with locked := p.image.locked }).errors.isEmpty = false := by
    cases h : (prepare { s with locked := p.image.locked }).errors with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  unfold installImageBound installChecked
  refine ⟨fun r => ?_, ?_⟩ <;>
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · split
          · simp
          · split
            · simp
            · simp [hErr]

/-! ## `HAMMER-FIX-B` `H3-01`: timely pull reports are never blocked

The governed report path (`reportOK`, `freshCredit`, `planStep`, `track`, `updateReports`;
OQ-84) stays byte-identical. `stepTimely` is the receiver step that accepts and records timely
pull reports independently of interleaved service points and later queue boundaries. -/

/-- Every report the governed `reportOK` accepts is still accepted. -/
theorem reportOK_accepted (p : Package) (s : Receiver p) (a : QueueReport)
    (ok : reportOK p s a = true) : reportAccepted p s a = true := by
  simp [reportAccepted, ok]

/-- Exact acceptance condition: a fresh credit, a stamp-valid report and an emission not before
the last recorded emission (or the governed ordering). -/
theorem reportAccepted_iff (p : Package) (s : Receiver p) (a : QueueReport) :
    reportAccepted p s a = true ↔ freshCredit s a = true ∧ a.actual ≤ a.recorded ∧
      (s.monitor.origin ≤ a.recorded ∨
        (s.monitor.now ≤ a.recorded ∧ s.lastBoundary ≤ a.recorded)) := by
  unfold reportAccepted reportOK
  cases freshCredit s a <;> simp only [Bool.false_and, Bool.or_false, Bool.true_and,
    Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_and, true_and] <;>
    constructor <;> intro h <;> omega

/-- (`H3-01` prongs A, B and C, `req~ssr-binding-arrival-reports~1`): neither any monitor state
with the same last recorded emission (service points, publications, reads, reactions) nor any
later queue boundary can make a fresh, stamp-valid report unacceptable. -/
theorem timely_report_unblocked (p : Package) (s : Receiver p) (a : QueueReport)
    (fresh : freshCredit s a = true) (stamp : a.actual ≤ a.recorded)
    (m : Monitor) (anchored : m.origin ≤ a.recorded) (boundary : Nat) :
    reportAccepted p ({ s with monitor := m, lastBoundary := boundary } : Receiver p) a = true := by
  have f : freshCredit ({ s with monitor := m, lastBoundary := boundary } : Receiver p) a =
      true := by
    simpa [freshCredit] using fresh
  exact (reportAccepted_iff _ _ a).2 ⟨f, stamp, .inl anchored⟩

/-- (`H3-01`, `req~ssr-qos-arrival-pull~2`): every pending pull credit can be discharged: the
report of its own queue tick stamped no earlier than the last recorded emission is accepted. -/
theorem pending_report_dischargeable (p : Package) (s : Receiver p) (i t : Nat)
    (pull : p.timing.binding = .pull true) (acquired : i < s.binding.acquired)
    (pending : s.pendingReport i = some t) :
    reportAccepted p s ⟨⟨t, max s.monitor.origin t⟩, s.instanceId, i⟩ = true := by
  refine (reportAccepted_iff p s _).2 ⟨?_, Nat.le_max_right _ _, .inl (Nat.le_max_left _ _)⟩
  simp [freshCredit, pull, acquired, pending]

/-- (`H3-01`, Wave 0D `P4-X10` R2): an accepted report is committed exactly once: no refusal or
loss, one monitor advance with a monotone clock, its credit spent and every other credit, the
queue, the owner table and the queue boundary unchanged. The next gap is anchored at the
report's own emission tick, so the last real emission stays the ordering key for the next
report. -/
theorem stepTimely_report_accepted (p : Package) (s : Receiver p) (a : QueueReport)
    (ok : reportAccepted p s a = true) :
    let out := stepTimely p s (.report a)
    out.refusal = none ∧ out.loss = none ∧
    out.next.monitor = recordDelayedReport p.timing ceiling s.monitor a.toArrival false ∧
    out.next.monitor.serial = s.monitor.serial + 1 ∧
    out.next.monitor.origin = a.recorded ∧
    out.next.monitor.now = max s.monitor.now a.recorded ∧
    out.next.pendingReport a.occurrence = none ∧
    (∀ i, i ≠ a.occurrence → out.next.pendingReport i = s.pendingReport i) ∧
    out.next.binding = s.binding ∧ out.next.cells = s.cells ∧
    out.next.lastBoundary = s.lastBoundary ∧ out.next.lastActual = a.actual ∧
    out.next.instanceId = s.instanceId := by
  have stamp := ((reportAccepted_iff p s a).1 ok).2.1
  have spec := recordDelayedReport_spec p.timing ceiling s.monitor a.toArrival false stamp
  simp only at spec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [stepTimely, planStepTimely, ok, commitTimely, trackTimely, Movement.boundary,
      updateReports, lossEvent, applyUpdate, move, ite_true, Option.bind_none,
      Option.getD_none] <;>
      first | rfl | exact spec.1 | exact spec.2.1 | exact spec.2.2.1 |
        (intro i hi; simp [hi]) | simp)

/-- (`H3-01`): a refused report changes no monitor, credit or queue state and is named exactly:
`.arrivalReport` for a fresh credit with invalid stamps, `.staleReport` otherwise. -/
theorem stepTimely_report_refused (p : Package) (s : Receiver p) (a : QueueReport)
    (bad : reportAccepted p s a = false) :
    let out := stepTimely p s (.report a)
    (freshCredit s a = true → out.refusal = some .arrivalReport) ∧
    (freshCredit s a = false → out.refusal = some .staleReport) ∧
    out.next.monitor = s.monitor ∧ out.next.pendingReport = s.pendingReport ∧
    out.next.binding = s.binding ∧ out.next.lastActual = s.lastActual := by
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp_all [stepTimely, planStepTimely, commitTimely, trackTimely, Movement.boundary,
      updateReports, move, track, Plan.emitted]

/-- Only a report input plans a report. -/
theorem planStep_report_none (p : Package) (s : Receiver p) (x : Input)
    (notReport : ∀ a, x ≠ .report a) : (planStep p s x).report = none := by
  cases x with
  | report a => exact absurd rfl (notReport a)
  | offer w e wall a =>
    simp only [planStep, offerPlan]
    repeat' split
    all_goals rfl
  | take i wall busy | received i _ wall busy =>
    simp only [planStep, takePlan]
    repeat' split
    all_goals rfl
  | _ => rfl

/-- (`H3-01`, conservative extension): on every input whose report, if any, is not behind the
monitor or the latest queue boundary, `stepTimely` is exactly the governed `step`. -/
theorem stepTimely_eq_step (p : Package) (s : Receiver p) (x : Input)
    (ordered : ∀ a, x = .report a → s.monitor.now ≤ a.recorded ∧ s.lastBoundary ≤ a.recorded) :
    stepTimely p s x = step p s x := by
  rcases (show (∃ a, x = .report a) ∨ ∀ a, x ≠ .report a by cases x <;> simp) with
    ⟨a, rfl⟩ | notReport
  · have o := ordered a rfl
    have same : reportAccepted p s a = reportOK p s a := by
      cases h : reportOK p s a
      · cases h' : reportAccepted p s a
        · rfl
        · have := (reportAccepted_iff p s a).1 h'
          simp only [reportOK, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
          rcases h with h | h
          · exact absurd this.1 (by simp [h])
          · omega
      · exact reportOK_accepted p s a h
    have hplan : planStepTimely p s (.report a) = planStep p s (.report a) := by
      simp only [planStepTimely, planStep, same]
    have htrack : trackTimely p s (planStep p s (.report a)) =
        track p s (planStep p s (.report a)) := by
      simp only [planStep]
      split
      · simp only [trackTimely, track, Plan.emitted, Movement.boundary, Option.map_some]
        rw [recordDelayedReport_eq_recordReport _ _ _ _ _ o.1]
      · simp [trackTimely]
    simp only [stepTimely, step, commitTimely, commit, hplan, htrack]
  · have hplan : planStepTimely p s x = planStep p s x := by
      cases x <;> first | rfl | exact absurd rfl (notReport _)
    have hr := planStep_report_none p s x notReport
    have htrack : trackTimely p s (planStep p s x) = track p s (planStep p s x) := by
      unfold trackTimely
      split
      · next h => simp [hr] at h
      · rfl
    simp only [stepTimely, step, commitTimely, commit, hplan, htrack]

/-- (`H3-01` deadlock freedom, Wave 0D `P4-X8`): from a state whose queue is empty, whose owner
cells are free and which still owes exactly one report, any accepted report makes same-backing
reinstallation exactly a fresh installation at the next serial. The typed reinstallation is the
image-bound installation. -/
theorem stepTimely_report_reinstall (b : Boundaries) (p actual : Package) (cfg : Setup)
    (s : Receiver p) (a : QueueReport) (ok : reportAccepted p s a = true)
    (empty : s.binding.queued = none)
    (free : (List.range p.slots).all (fun i => (s.cells i).stage == .free) = true)
    (owed : s.monitor.serial + 1 = s.binding.acquired) :
    reinstall b p actual cfg (stepTimely p s (.report a)).next =
      install b p actual cfg (s.instanceId + 1) ∧
    reinstallChecked b p actual cfg (stepTimely p s (.report a)).next =
      installImageBound b p actual cfg (s.instanceId + 1) := by
  obtain ⟨_, _, _, serial, _, _, _, _, binding, cells, _, _, inst⟩ :=
    stepTimely_report_accepted p s a ok
  constructor
  · simp [reinstall, serial, binding, cells, inst, empty, BindingQueue.sample, free, owed]
  · simp [reinstallChecked, serial, binding, cells, inst, empty, free, owed]

/-- (`H3-01` flipped, non-vacuous, for every pull package): on the exact deadlock shape of the
probe (one credit pending at tick `10`, monitor clock and queue boundary both at `35`), the
governed `reportOK` refuses the timely report stamped `20`, `reportAccepted` accepts it, and the
committed step brings the gap serial up to the acquisition count. -/
theorem hammer_b_h3_01_blocked (p : Package) (pull : p.timing.binding = .pull true) :
    let s : Receiver p :=
      { instanceId := 1, binding := { acquired := 1 },
        pendingReport := fun i => if i = 0 then some 10 else none,
        monitor := { origin := 0, now := 35 }, lastBoundary := 35 }
    let a : QueueReport := { actual := 10, recorded := 20, instanceId := 1, occurrence := 0 }
    reportOK p s a = false ∧ reportAccepted p s a = true ∧
    (stepTimely p s (.report a)).refusal = none ∧
    (stepTimely p s (.report a)).next.monitor.serial =
      (stepTimely p s (.report a)).next.binding.acquired := by
  intro s a
  have fresh : freshCredit s a = true := by simp [s, a, freshCredit, pull]
  have refused : reportOK p s a = false := by simp [reportOK, fresh, s, a]
  have ok : reportAccepted p s a = true :=
    (reportAccepted_iff p s a).2 ⟨fresh, by simp [a], .inl (by simp [s, a])⟩
  obtain ⟨none_, _, _, serial, _, _, _, _, binding, _⟩ := stepTimely_report_accepted p s a ok
  exact ⟨refused, ok, none_, by rw [serial, binding]⟩

/-! ## `SPW-4-SAFETY`: universal laws for `qualified`, `refusalLoss`, `lossEvent`,
`installChecked`, `pushCheck`, `arrivalCheckTrace`, `offerPlan`, `takePlan`,
`commit`, `commitTimely`, `runTimely`, and `observedWork` -/

/-- `qualified` is `false` whenever the route does not request `some .asilB` assurance. -/
theorem qualified_false_of_assurance_ne_asilB (p : Package) (s : Setup)
    (h : p.route.assurance ≠ some .asilB) :
    qualified p s = false := by
  unfold qualified
  have hd : ¬(s.provider = p.provider ∧ s.contract = Source.package p.id p.revision ∧
      s.evidence.asil = true ∧ s.evidence.unwinding = !p.image.abort ∧
      s.evidence.members = some p.image.linked ∧
      s.routes = [p.route] ∧ p.route.requested.timing = some p.timing ∧
      s.evidence = p.records ∧ p.route.requested.depth = 1 ∧ p.route.assurance = some .asilB ∧
      p.route.budget = some p.budget.routeLimit ∧ p.route.responseBound = some (worst p) ∧
      p.route.finite = some (.response (worst p)) ∧ p.route.sources = s.evidence.declared ∧
      Source.package p.id p.revision ∈ p.route.sources ∧ p.context ∈ p.route.contexts ∧
      reader p.memory = .b ∧ receiverReady s p.route p.memory = true ∧
      0 < p.slots ∧ 0 < p.costs.dispatch ∧ 0 < p.costs.fixed ∧ 0 < p.costs.slot ∧
      0 < p.costs.perByte ∧ 0 < p.costs.perMetaByte ∧
      worst p ≤ p.budget.routeLimit ∧ p.epoch < 2^80) :=
    fun hc => h hc.2.2.2.2.2.2.2.2.2.1
  simp [decide_eq_false hd]

/-- Every `qualified` package pins `assurance = some .asilB`, depth `1`, positive slots,
`worst p ≤ routeLimit`, and `epoch < 2^80`. -/
theorem qualified_implies_assurance_asilB_and_bounds (p : Package) (s : Setup)
    (h : qualified p s = true) :
    p.route.assurance = some .asilB ∧ p.route.requested.depth = 1 ∧ 0 < p.slots ∧
      worst p ≤ p.budget.routeLimit ∧ p.epoch < 2^80 := by
  unfold qualified at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h.1.1.1.1.1.1.1.1 with
    ⟨_, _, _, _, _, _, _, _, hdepth, hasil, _, _, _, _, _, _, _, _, hslots,
     _, _, _, _, _, hbudget, hepoch⟩
  exact ⟨hasil, hdepth, hslots, hbudget, hepoch⟩

/-- `qualified` is `false` whenever `worst p` exceeds `p.budget.routeLimit` (`limit + 1`). -/
theorem qualified_false_of_budget_exceeded (p : Package) (s : Setup)
    (h : p.budget.routeLimit < worst p) :
    qualified p s = false := by
  have hnot : ¬(worst p ≤ p.budget.routeLimit) := Nat.not_le.mpr h
  unfold qualified
  have hd : ¬(s.provider = p.provider ∧ s.contract = Source.package p.id p.revision ∧
      s.evidence.asil = true ∧ s.evidence.unwinding = !p.image.abort ∧
      s.evidence.members = some p.image.linked ∧
      s.routes = [p.route] ∧ p.route.requested.timing = some p.timing ∧
      s.evidence = p.records ∧ p.route.requested.depth = 1 ∧ p.route.assurance = some .asilB ∧
      p.route.budget = some p.budget.routeLimit ∧ p.route.responseBound = some (worst p) ∧
      p.route.finite = some (.response (worst p)) ∧ p.route.sources = s.evidence.declared ∧
      Source.package p.id p.revision ∈ p.route.sources ∧ p.context ∈ p.route.contexts ∧
      reader p.memory = .b ∧ receiverReady s p.route p.memory = true ∧
      0 < p.slots ∧ 0 < p.costs.dispatch ∧ 0 < p.costs.fixed ∧ 0 < p.costs.slot ∧
      0 < p.costs.perByte ∧ 0 < p.costs.perMetaByte ∧
      worst p ≤ p.budget.routeLimit ∧ p.epoch < 2^80) :=
    fun hc => hnot hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp [decide_eq_false hd]

/-- `qualified` is `false` at or above the `2^80` epoch boundary. -/
theorem qualified_false_of_epoch_at_limit (p : Package) (s : Setup) (h : 2^80 ≤ p.epoch) :
    qualified p s = false := by
  have hnot : ¬(p.epoch < 2^80) := Nat.not_lt.mpr h
  unfold qualified
  have hd : ¬(s.provider = p.provider ∧ s.contract = Source.package p.id p.revision ∧
      s.evidence.asil = true ∧ s.evidence.unwinding = !p.image.abort ∧
      s.evidence.members = some p.image.linked ∧
      s.routes = [p.route] ∧ p.route.requested.timing = some p.timing ∧
      s.evidence = p.records ∧ p.route.requested.depth = 1 ∧ p.route.assurance = some .asilB ∧
      p.route.budget = some p.budget.routeLimit ∧ p.route.responseBound = some (worst p) ∧
      p.route.finite = some (.response (worst p)) ∧ p.route.sources = s.evidence.declared ∧
      Source.package p.id p.revision ∈ p.route.sources ∧ p.context ∈ p.route.contexts ∧
      reader p.memory = .b ∧ receiverReady s p.route p.memory = true ∧
      0 < p.slots ∧ 0 < p.costs.dispatch ∧ 0 < p.costs.fixed ∧ 0 < p.costs.slot ∧
      0 < p.costs.perByte ∧ 0 < p.costs.perMetaByte ∧
      worst p ≤ p.budget.routeLimit ∧ p.epoch < 2^80) :=
    fun hc => hnot hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp [decide_eq_false hd]

/-- Exact characterization of faults that map to `refusalLoss = none`. -/
theorem refusalLoss_none_iff (f : Fault) :
    refusalLoss f = none ↔ f = .pressure ∨ f = .staleReport ∨ f = .arrivalReport := by
  cases f <;> simp [refusalLoss]

/-- Exact characterization of `refusalLoss f = some .unprotected`. -/
theorem refusalLoss_unprotected_iff (f : Fault) :
    refusalLoss f = some .unprotected ↔ f = .unprotected := by
  cases f <;> simp [refusalLoss]

/-- Exact characterization of all nine E2E faults mapping to `refusalLoss f = some .e2e`. -/
theorem refusalLoss_e2e_iff (f : Fault) :
    refusalLoss f = some .e2e ↔
      f = .corrupt ∨ f = .undeclaredId ∨ f = .mismatch ∨ f = .busy ∨
      f = .belowFloor ∨ f = .outside ∨ f = .duplicate ∨ f = .late ∨ f = .stale := by
  cases f <;> simp [refusalLoss]

/-- Every remaining fault maps to `some (.other f)`. -/
theorem refusalLoss_other_iff (f : Fault) :
    refusalLoss f = some (.other f) ↔
      f = .metadata ∨ f = .expired ∨ f = .clock ∨ f = .oversized ∨
      f = .undeclaredSource ∨ f = .inner ∨ f = .exhausted ∨ f = .encode ∨ f = .excluded := by
  cases f <;> simp [refusalLoss]

/-- No refusal fault can produce queue-overflow loss constructors `.newest` or `.oldest`. -/
theorem refusalLoss_ne_queue_loss (f : Fault) :
    refusalLoss f ≠ some .newest ∧ refusalLoss f ≠ some .oldest := by
  cases f <;> simp [refusalLoss]

/-- Storing into an empty queue produces no loss event. -/
theorem lossEvent_store_empty (q : BindingQueue) (s : QueuedSample) (t : Nat)
    (why : Option Fault) (h : q.queued = none) :
    lossEvent q (.store s t) why = none := by
  simp [lossEvent, BindingQueue.sample, h]

/-- Storing into an occupied queue evicts the prior sample and pins `some .oldest`. -/
theorem lossEvent_store_full (q : BindingQueue) (prev s : QueuedSample) (t : Nat)
    (why : Option Fault) (h : q.queued = some prev) :
    lossEvent q (.store s t) why = some .oldest := by
  simp [lossEvent, BindingQueue.sample, h]

/-- Dropping an incoming arrival always pins `some .newest`, independently of `why`. -/
theorem lossEvent_drop (q : BindingQueue) (t : Nat) (why : Option Fault) :
    lossEvent q (.drop t) why = some .newest := rfl

/-- `lossEvent` on `.stay` delegates strictly to `why.bind refusalLoss`. -/
theorem lossEvent_stay (q : BindingQueue) (why : Option Fault) :
    lossEvent q .stay why = why.bind refusalLoss := rfl

/-- `lossEvent` on `.take` delegates strictly to `why.bind refusalLoss`. -/
theorem lossEvent_take (q : BindingQueue) (why : Option Fault) :
    lossEvent q .take why = why.bind refusalLoss := rfl

/-- `installChecked` refuses mismatched binary packages with `.error .packageMismatch`. -/
theorem installChecked_packageMismatch (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (hne : p ≠ actual) :
    installChecked b p actual s serial = .error .packageMismatch := by
  simp [installChecked, hne]

/-- `installChecked` refuses non-fresh installation serials with `.error (.staleSerial ...)`. -/
theorem installChecked_staleSerial (b : Boundaries) (p : Package) (s : Setup) (serial : Nat)
    (hstale : b.fresh p.memory.readerRegion serial = false) :
    installChecked b p p s serial = .error (.staleSerial p.memory.readerRegion serial) := by
  simp [installChecked, hstale]

/-- `installChecked` refuses failed platform boundaries with `.error .boundaryFailed`. -/
theorem installChecked_boundaryFailed (b : Boundaries) (p : Package) (s : Setup) (serial : Nat)
    (hfresh : b.fresh p.memory.readerRegion serial = true)
    (hbd : boundaryChecks p b = false) :
    installChecked b p p s serial = .error .boundaryFailed := by
  simp [installChecked, hfresh, hbd]

/-- When every installation gate succeeds, `installChecked` returns
`.ok { instanceId := serial }`. -/
theorem installChecked_ok_of_all_gates (b : Boundaries) (p : Package) (s : Setup) (serial : Nat)
    (hfresh : b.fresh p.memory.readerRegion serial = true)
    (hbd : boundaryChecks p b = true)
    (vp : Profile.Wires.Identity.ValidatedPlan (channelReceivingPlan p.channel))
    (hch : checkChannel p.channel = .ok vp)
    (hacc : access p.memory p.writer = true)
    (hprep : (prepare s).errors = [])
    (hqual : qualified p s = true) :
    installChecked b p p s serial = .ok { instanceId := serial } := by
  simp [installChecked, hfresh, hbd, hch, hacc, hprep, hqual]

/-- `pushCheck` stops at `preflight` whenever `preflight` returns `some why`. -/
theorem pushCheck_preflight_refused (c : Channel) (e : Envelope) (wall : Option Nat)
    (why : Fault) (h : preflight c e = some why) :
    pushCheck c e wall = some why := by
  simp [pushCheck, pushCheckTrace, h]

/-- `pushCheck` reports `expiry` when `preflight` succeeds and `expiry` fails. -/
theorem pushCheck_expiry_refused (c : Channel) (e : Envelope) (wall : Option Nat)
    (why : Fault) (hpre : preflight c e = none) (hexp : expiry e wall = some why) :
    pushCheck c e wall = some why := by
  simp [pushCheck, pushCheckTrace, hpre, hexp]

/-- `pushCheck` delegates to `protection` once `preflight` and `expiry` succeed. -/
theorem pushCheck_protection (c : Channel) (e : Envelope) (wall : Option Nat)
    (hpre : preflight c e = none) (hexp : expiry e wall = none) :
    pushCheck c e wall = protection c e := by
  simp [pushCheck, pushCheckTrace, hpre, hexp]

/-- `pushCheck` accepts if and only if `preflight`, `expiry`, and `protection` all pass. -/
theorem pushCheck_none_iff (c : Channel) (e : Envelope) (wall : Option Nat) :
    pushCheck c e wall = none ↔
      preflight c e = none ∧ expiry e wall = none ∧ protection c e = none := by
  unfold pushCheck pushCheckTrace
  cases hpre : preflight c e with
  | some why => simp
  | none =>
    cases hexp : expiry e wall with
    | some why => simp
    | none => simp

/-- On a push binding, `arrivalCheckTrace` delegates directly to `pushCheckTrace`. -/
theorem arrivalCheckTrace_push (p : Package) (e : Envelope) (wall : Option Nat)
    (h : p.timing.binding = .push) :
    arrivalCheckTrace p e wall = pushCheckTrace p.channel e wall := by
  simp [arrivalCheckTrace, h]

/-- On a pull binding, an outer payload strictly exceeding `32 + maxInner` yields
`(some .oversized, [])`. -/
theorem arrivalCheckTrace_pull_oversized_outer (p : Package) (e : Envelope) (wall : Option Nat)
    (rep : Bool) (h : p.timing.binding = .pull rep)
    (hov : 32 + p.channel.maxInner < e.outer.size) :
    arrivalCheckTrace p e wall = (some .oversized, []) := by
  simp [arrivalCheckTrace, h, hov]

/-- On a pull binding, raw metadata bytes strictly exceeding `maxMetadataBytes` yield
`(some .oversized, [])`. -/
theorem arrivalCheckTrace_pull_oversized_meta (p : Package) (e : Envelope) (wall : Option Nat)
    (rep : Bool) (h : p.timing.binding = .pull rep)
    (hov : p.channel.maxMetadataBytes < e.metadataWorkBytes) :
    arrivalCheckTrace p e wall = (some .oversized, []) := by
  simp [arrivalCheckTrace, h, hov]

/-- On a pull binding, an envelope within both payload and metadata bounds (including exact
equality) is accepted with `(none, [])`. -/
theorem arrivalCheckTrace_pull_accepted (p : Package) (e : Envelope) (wall : Option Nat)
    (rep : Bool) (h : p.timing.binding = .pull rep)
    (ho : e.outer.size ≤ 32 + p.channel.maxInner)
    (hm : e.metadataWorkBytes ≤ p.channel.maxMetadataBytes) :
    arrivalCheckTrace p e wall = (none, []) := by
  simp [arrivalCheckTrace, h, Nat.not_lt.mpr ho, Nat.not_lt.mpr hm]

/-- Exact pull outer-size boundary for `arrivalCheckTrace`: `32 + maxInner` is accepted while
`32 + maxInner + 1` is refused as `(some .oversized, [])`. -/
theorem arrivalCheckTrace_pull_exact_outer_boundary (p : Package) (e : Envelope)
    (wall : Option Nat) (rep : Bool) (h : p.timing.binding = .pull rep)
    (hm : e.metadataWorkBytes ≤ p.channel.maxMetadataBytes) :
    (e.outer.size = 32 + p.channel.maxInner → arrivalCheckTrace p e wall = (none, [])) ∧
      (e.outer.size = 32 + p.channel.maxInner + 1 →
        arrivalCheckTrace p e wall = (some .oversized, [])) := by
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · exact arrivalCheckTrace_pull_accepted p e wall rep h (Nat.le_of_eq heq) hm
  · exact arrivalCheckTrace_pull_oversized_outer p e wall rep h (by omega)

/-- `offerPlan` refuses any unauthorized writer with `error = some .excluded` and zero work. -/
theorem offerPlan_excluded_writer (p : Package) (s : Receiver p) (writer : Nat)
    (e : Envelope) (wall : Option Nat) (a : QueueArrival) (hne : writer ≠ p.writer) :
    offerPlan p s writer e wall a = { history := s.history, error := some .excluded } := by
  simp [offerPlan, hne]

/-- `offerPlan` propagates any arrival-check refusal without moving the queue. -/
theorem offerPlan_arrival_refused (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (why : Fault) (stages : List AdmissionStage)
    (hchk : arrivalCheckTrace p e wall = (some why, stages)) :
    (offerPlan p s p.writer e wall a).error = some why ∧
      (offerPlan p s p.writer e wall a).movement = .stay ∧
      (offerPlan p s p.writer e wall a).admissionStages = stages := by
  simp [offerPlan, hchk]

/-- When arrival checks pass but `boundaryOK` is `false`, `offerPlan` pins `.arrivalReport`
(fresh credit) or `.staleReport` (stale credit) and leaves the queue unmoved. -/
theorem offerPlan_boundary_refused (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (stages : List AdmissionStage)
    (hchk : arrivalCheckTrace p e wall = (none, stages)) (hbd : boundaryOK s a = false) :
    (offerPlan p s p.writer e wall a).error =
        some (if nextCredit s a then .arrivalReport else .staleReport) ∧
      (offerPlan p s p.writer e wall a).movement = .stay := by
  simp [offerPlan, hchk, hbd]

/-- When the queue is occupied and `dropOldest = false`, an accepted offer drops the incoming
sample (`.drop a.actual`) with no error. -/
theorem offerPlan_drop_newest_when_full (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (prev : QueuedSample) (stages : List AdmissionStage)
    (hchk : arrivalCheckTrace p e wall = (none, stages)) (hbd : boundaryOK s a = true)
    (hfull : s.binding.queued = some prev) (hdrop : p.route.requested.dropOldest = false) :
    (offerPlan p s p.writer e wall a).movement = .drop a.actual ∧
      (offerPlan p s p.writer e wall a).error = none := by
  simp [offerPlan, hchk, hbd, BindingQueue.sample, hfull, hdrop]

/-- On a push binding with an empty queue, an accepted offer stages `.validatedPush e`. -/
theorem offerPlan_store_push_empty (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (stages : List AdmissionStage)
    (hpush : p.timing.binding = .push)
    (hchk : arrivalCheckTrace p e wall = (none, stages)) (hbd : boundaryOK s a = true)
    (hempty : s.binding.queued = none) :
    (offerPlan p s p.writer e wall a).movement = .store (.validatedPush e) a.actual ∧
      (offerPlan p s p.writer e wall a).error = none := by
  simp [offerPlan, hpush, hchk, hbd, BindingQueue.sample, hempty]

/-- On a pull binding with an empty queue, an accepted offer stages `.rawPull e`. -/
theorem offerPlan_store_pull_empty (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (rep : Bool) (stages : List AdmissionStage)
    (hpull : p.timing.binding = .pull rep)
    (hchk : arrivalCheckTrace p e wall = (none, stages)) (hbd : boundaryOK s a = true)
    (hempty : s.binding.queued = none) :
    (offerPlan p s p.writer e wall a).movement = .store (.rawPull e) a.actual ∧
      (offerPlan p s p.writer e wall a).error = none := by
  simp [offerPlan, hpull, hchk, hbd, BindingQueue.sample, hempty]

/-- `takePlan` refuses any slot index `idx ≥ p.slots` (including exact boundary `idx = p.slots`)
with `error = some .pressure`. -/
theorem takePlan_pressure_out_of_bounds (p : Package) (s : Receiver p) (idx : Nat)
    (wall : Option Nat) (busy : Bool) (hge : p.slots ≤ idx) :
    takePlan p s idx wall busy =
      { history := s.history, probe := some idx, error := some .pressure } := by
  simp [takePlan, hge]

/-- `takePlan` refuses any non-free owner cell with `error = some .pressure`. -/
theorem takePlan_pressure_busy_cell (p : Package) (s : Receiver p) (idx : Nat)
    (wall : Option Nat) (busy : Bool) (hne : (s.cells idx).stage ≠ .free) :
    takePlan p s idx wall busy =
      { history := s.history, probe := some idx, error := some .pressure } := by
  simp [takePlan, hne]

/-- With an in-bounds free slot (`idx < p.slots`) and empty queue, `takePlan` returns no error
and `.stay`. -/
theorem takePlan_empty_queue (p : Package) (s : Receiver p) (idx : Nat)
    (wall : Option Nat) (busy : Bool) (hlt : idx < p.slots)
    (hfree : (s.cells idx).stage = .free) (hempty : s.binding.queued = none) :
    takePlan p s idx wall busy = { history := s.history, probe := some idx } := by
  simp [takePlan, Nat.not_le.mpr hlt, hfree, hempty]

/-- On a staged `.validatedPush` sample whose outer payload or authority bytes exceed bounds,
`takePlan` consumes the slot (`.take`) and pins `error = some .oversized`. -/
theorem takePlan_push_oversized (p : Package) (s : Receiver p) (idx : Nat)
    (e : Envelope) (wall : Option Nat) (busy : Bool) (hlt : idx < p.slots)
    (hfree : (s.cells idx).stage = .free) (hq : s.binding.queued = some (.validatedPush e))
    (hov : 32 + p.channel.maxInner < e.outer.size ∨ p.channel.maxMetadataBytes < e.idBytes) :
    (takePlan p s idx wall busy).error = some .oversized ∧
      (takePlan p s idx wall busy).movement = .take := by
  rcases hov with ho | hm
  · simp [takePlan, Nat.not_le.mpr hlt, hfree, hq, ho]
  · simp [takePlan, Nat.not_le.mpr hlt, hfree, hq, hm]

/-- On a staged `.rawPull` sample whose outer payload or metadata exceeds bounds, `takePlan`
consumes the slot with `admissionStages = [.preflight]` and `error = some .oversized`. -/
theorem takePlan_pull_oversized (p : Package) (s : Receiver p) (idx : Nat)
    (e : Envelope) (wall : Option Nat) (busy : Bool) (hlt : idx < p.slots)
    (hfree : (s.cells idx).stage = .free) (hq : s.binding.queued = some (.rawPull e))
    (hov : 32 + p.channel.maxInner < e.outer.size ∨
      p.channel.maxMetadataBytes < e.metadataWorkBytes) :
    (takePlan p s idx wall busy).error = some .oversized ∧
      (takePlan p s idx wall busy).admissionStages = [.preflight] ∧
      (takePlan p s idx wall busy).movement = .take := by
  rcases hov with ho | hm
  · simp [takePlan, Nat.not_le.mpr hlt, hfree, hq, ho]
  · simp [takePlan, Nat.not_le.mpr hlt, hfree, hq, hm]

/-- `commit` increments `blockedPolls` via `saturating` and preserves `refusal = some .pressure`
on a `.pressure` plan. -/
theorem commit_pressure_increments_blockedPolls (p : Package) (s : Receiver p) (d : Plan)
    (h : d.error = some .pressure) :
    (commit p s d).next.blockedPolls = saturating s.blockedPolls 1 ∧
      (commit p s d).refusal = some .pressure := by
  simp [commit, h]

/-- `commit` adds zero to `blockedPolls` whenever `d.error ≠ some .pressure` (leaving
`blockedPolls` unchanged whenever it is within the 32-bit saturating ceiling). -/
theorem commit_non_pressure_keeps_blockedPolls (p : Package) (s : Receiver p) (d : Plan)
    (h : d.error ≠ some .pressure) :
    (commit p s d).next.blockedPolls = saturating s.blockedPolls 0 ∧
      (s.blockedPolls ≤ 2^32 - 1 → (commit p s d).next.blockedPolls = s.blockedPolls) := by
  refine ⟨by simp [commit, h], fun hb => ?_⟩
  simp only [commit, h, decide_false, Bool.toNat_false, saturating, Nat.add_zero]
  exact Nat.min_eq_right hb

/-- `commit` computes `loss` via `lossEvent` and `cost` via `charge`. -/
theorem commit_loss_and_cost (p : Package) (s : Receiver p) (d : Plan) :
    (commit p s d).loss = lossEvent s.binding d.movement d.error ∧
      (commit p s d).cost = charge p.costs d.work := by
  simp [commit]

/-- `commit` applies `move` to `binding` and replaces `history` with `d.history`. -/
theorem commit_binding_and_history (p : Package) (s : Receiver p) (d : Plan) :
    (commit p s d).next.binding = move s.binding d.movement ∧
      (commit p s d).next.history = d.history := by
  simp [commit]

/-- `commitTimely` increments `blockedPolls` and preserves `refusal = some .pressure` on a
`.pressure` plan. -/
theorem commitTimely_pressure_increments_blockedPolls (p : Package) (s : Receiver p) (d : Plan)
    (h : d.error = some .pressure) :
    (commitTimely p s d).next.blockedPolls = saturating s.blockedPolls 1 ∧
      (commitTimely p s d).refusal = some .pressure := by
  simp [commitTimely, h]

/-- `commitTimely` adds zero to `blockedPolls` whenever `d.error ≠ some .pressure` (leaving
`blockedPolls` unchanged whenever it is within the 32-bit saturating ceiling). -/
theorem commitTimely_non_pressure_keeps_blockedPolls (p : Package) (s : Receiver p) (d : Plan)
    (h : d.error ≠ some .pressure) :
    (commitTimely p s d).next.blockedPolls = saturating s.blockedPolls 0 ∧
      (s.blockedPolls ≤ 2^32 - 1 → (commitTimely p s d).next.blockedPolls = s.blockedPolls) := by
  refine ⟨by simp [commitTimely, h], fun hb => ?_⟩
  simp only [commitTimely, h, decide_false, Bool.toNat_false, saturating, Nat.add_zero]
  exact Nat.min_eq_right hb

/-- Whenever `d.report = none`, `commitTimely` is identically equal to governed `commit`. -/
theorem commitTimely_eq_commit_of_no_report (p : Package) (s : Receiver p) (d : Plan)
    (h : d.report = none) :
    commitTimely p s d = commit p s d := by
  have htr : trackTimely p s d = track p s d := by
    unfold trackTimely
    cases d.movement.boundary <;> simp [h]
  simp only [commitTimely, commit, htr]

/-- `commitTimely` computes `loss` via `lossEvent` and `cost` via `charge`. -/
theorem commitTimely_loss_and_cost (p : Package) (s : Receiver p) (d : Plan) :
    (commitTimely p s d).loss = lossEvent s.binding d.movement d.error ∧
      (commitTimely p s d).cost = charge p.costs d.work := by
  simp [commitTimely]

/-- `runTimely` on an empty input trace leaves the receiver state unchanged. -/
theorem runTimely_nil (p : Package) (s : Receiver p) :
    runTimely p s [] = s := rfl

/-- `runTimely` unfolds one `stepTimely` at the head of a cons trace. -/
theorem runTimely_cons (p : Package) (s : Receiver p) (e : Input) (xs : List Input) :
    runTimely p s (e :: xs) = runTimely p (stepTimely p s e).next xs := rfl

/-- `runTimely` is compositional across trace concatenation (`xs ++ ys`). -/
theorem runTimely_append (p : Package) (s : Receiver p) (xs ys : List Input) :
    runTimely p s (xs ++ ys) = runTimely p (runTimely p s xs) ys := by
  simp [runTimely, List.foldl_append]

/-- On any trace containing no `.report` inputs, `runTimely` agrees identically with `run`. -/
theorem runTimely_eq_run_of_no_reports (p : Package) (s : Receiver p) (xs : List Input)
    (h : ∀ x ∈ xs, ∀ a, x ≠ .report a) :
    runTimely p s xs = run p s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    have he : ∀ a, e ≠ .report a := h e List.mem_cons_self
    have hstep : stepTimely p s e = step p s e :=
      stepTimely_eq_step p s e (fun a ha => absurd ha (he a))
    simp only [runTimely, run, List.foldl_cons, hstep]
    exact ih (step p s e).next (fun x hx => h x (List.mem_cons_of_mem e hx))

/-- `observedWork` charges zero for an offer from an unauthorized writer. -/
theorem observedWork_offer_excluded (p : Package) (s : Receiver p) (writer : Nat)
    (e : Envelope) (wall : Option Nat) (a : QueueArrival) (out : Step p)
    (hne : writer ≠ p.writer) :
    observedWork p s (.offer writer e wall a) out = {} := by
  simp [observedWork, hne]

/-- When an authorized offer drops the newest frame (`out.loss = some .newest`), `observedWork`
charges zero payload bytes and `offerMetaBytes p e`. -/
theorem observedWork_offer_loss_newest (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (out : Step p)
    (hloss : out.loss = some .newest) :
    observedWork p s (.offer p.writer e wall a) out = ⟨0, 0, offerMetaBytes p e⟩ := by
  simp [observedWork, hloss]

/-- When an authorized offer is accepted without refusal or `.newest` drop, `observedWork`
charges `e.outer.size` payload bytes and `offerMetaBytes p e`. -/
theorem observedWork_offer_accepted (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) (out : Step p)
    (href : out.refusal = none) (hloss : out.loss ≠ some .newest) :
    observedWork p s (.offer p.writer e wall a) out =
      ⟨0, e.outer.size, offerMetaBytes p e⟩ := by
  simp [observedWork, href, hloss]

/-- `observedWork` charges zero for both `.report` and `.observe` inputs. -/
theorem observedWork_report_and_observe (p : Package) (s : Receiver p) (a : QueueReport)
    (obs : Observation) (out : Step p) :
    observedWork p s (.report a) out = {} ∧ observedWork p s (.observe obs) out = {} :=
  ⟨rfl, rfl⟩

/-- `observedWork` charges one slot probe on an empty-queue `.take` and on `.service`. -/
theorem observedWork_take_empty_and_service (p : Package) (s : Receiver p) (i : Nat)
    (wall : Option Nat) (busy : Bool) (out : Step p) (hempty : s.binding.queued = none) :
    observedWork p s (.take i wall busy) out = ⟨1, 0, 0⟩ ∧
      observedWork p s (.service i) out = ⟨1, 0, 0⟩ := by
  simp [observedWork, hempty]

/-! ## Wave 0D `P4-X8`: every installer is closed against the image lock

`install` and `installChecked` keep their governed source. After the capacity correction
(`requiredCapacity_lock_drift`) neither can succeed outside the image binding: a successful
governed installation is exactly a successful image-bound installation of the same receiver.
`reinstallChecked` now installs through `installImageBound`, and a successful `reinstall` is a
successful image-bound reinstallation. -/

/-- The governed qualification never reads the setup's own lock flag. -/
theorem qualified_lock_irrelevant (p : Package) (s : Setup) (b : Bool) :
    qualified p { s with locked := b } = qualified p s := rfl

/-- A qualified setup runs a state that its package image offers. -/
theorem qualified_image_mode (p : Package) (s : Setup) (ok : qualified p s = true) :
    imageMode p.image s.mode = true := by
  simp only [qualified, Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1.2

/-- (`P4-X8`, requested by the Council): a successful governed installation on a locked image
ran the `Locked` state. -/
theorem installChecked_locked_image_mode (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (r : Receiver p) (ok : installChecked b p actual s serial = .ok r)
    (lockedImage : p.image.locked = true) : s.mode = .locked := by
  apply Classical.byContradiction
  intro nonLocked
  exact (strict_lock_no_install b p actual s serial (.inl lockedImage) nonLocked).2 r ok

/-- (`P4-X8`): a successful governed installation was prepared without refusal and qualified. -/
theorem installChecked_ok_gates (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (r : Receiver p) (ok : installChecked b p actual s serial = .ok r) :
    (prepare s).errors = [] ∧ qualified p s = true := by
  unfold installChecked at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases hCh : checkChannel p.channel with
  | error ce => simp [hCh] at ok
  | ok _ =>
    simp only [hCh] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    · rename_i hEmpty
      split at ok
      · contradiction
      · rename_i hQual
        exact ⟨by simpa using hEmpty, by simpa using hQual⟩

/-- (`P4-X8`, governed installer closed): every successful `installChecked` is a successful
image-bound installation of the same receiver. A setup whose lock flag drifted from its image
is prepared, sized and qualified exactly as the image-bound setup, so no success escapes the
binding (`req~ssr-strict-lock~1`). -/
theorem installChecked_success_image_bound (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (r : Receiver p) (ok : installChecked b p actual s serial = .ok r) :
    installImageBound b p actual s serial = .ok r := by
  obtain ⟨prepared, qual⟩ := installChecked_ok_gates b p actual s serial r ok
  have allowed := qualified_image_mode p s qual
  have honest : p.image.locked = false → s.locked = false := by
    intro unlockedImage
    cases hl : s.locked with
    | false => rfl
    | true =>
      have nonLocked : s.mode ≠ .locked := by
        intro m
        rw [m] at allowed
        simp [imageMode, selectMode, unlockedImage] at allowed
      exact absurd prepared (strict_lock_refuses_prepare s hl nonLocked).1
  have same := (prepare_image_bound s p.image allowed honest).1
  unfold installImageBound
  unfold installChecked at ok ⊢
  simp only [same, qualified_lock_irrelevant]
  exact ok

/-- (`P4-X8`): every successful `install` is a successful image-bound installation. -/
theorem install_success_image_bound (b : Boundaries) (p actual : Package) (s : Setup)
    (serial : Nat) (r : Receiver p) (ok : install b p actual s serial = some r) :
    installImageBound b p actual s serial = .ok r := by
  have opt := install_checked_to_option b p actual s serial
  rw [ok] at opt
  cases h : installChecked b p actual s serial with
  | error e => simp [h, Except.toOption] at opt
  | ok r' =>
    have same : r' = r := by simpa [h, Except.toOption] using opt
    exact installChecked_success_image_bound b p actual s serial r (same ▸ h)

/-- (`P4-X8`): a non-quiescent prior installation refuses typed reinstallation by name. -/
theorem reinstallChecked_not_quiescent (b : Boundaries) (p actual : Package) (s : Setup)
    (prior : Receiver p)
    (busy : (prior.binding.queued.isSome || prior.monitor.serial != prior.binding.acquired ||
      !(List.range p.slots).all (fun i => (prior.cells i).stage == .free)) = true) :
    reinstallChecked b p actual s prior =
      .error (.reinstallNotQuiescent prior.binding.queued.isSome) := by
  simp only [reinstallChecked, busy, ite_true]

/-- (`P4-X8`, `reinstallChecked` closed): on a quiescent prior installation, typed
reinstallation is exactly the image-bound installation at the next serial. -/
theorem reinstallChecked_image_bound (b : Boundaries) (p actual : Package) (s : Setup)
    (prior : Receiver p)
    (quiet : (prior.binding.queued.isSome || prior.monitor.serial != prior.binding.acquired ||
      !(List.range p.slots).all (fun i => (prior.cells i).stage == .free)) = false) :
    reinstallChecked b p actual s prior =
      installImageBound b p actual s (prior.instanceId + 1) := by
  simp [reinstallChecked, quiet]

/-- (`P4-X8`): a successful typed reinstallation followed a quiescent prior installation and is
an image-bound installation whose setup carried the image's own lock. -/
theorem reinstallChecked_ok (b : Boundaries) (p actual : Package) (s : Setup)
    (prior r : Receiver p) (ok : reinstallChecked b p actual s prior = .ok r) :
    prior.binding.queued = none ∧ prior.monitor.serial = prior.binding.acquired ∧
      installChecked b p actual { s with locked := p.image.locked } (prior.instanceId + 1) =
        .ok r ∧
      (p.image.locked = true → s.mode = .locked) := by
  unfold reinstallChecked at ok
  split at ok
  · contradiction
  · rename_i quiet
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or,
      Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      Decidable.not_not] at quiet
    refine ⟨quiet.1.1, quiet.1.2, ok, fun lockedImage => ?_⟩
    exact installChecked_locked_image_mode b p actual { s with locked := p.image.locked }
      (prior.instanceId + 1) r ok lockedImage

/-- (`P4-X8`, named refusal): on a locked image, typed reinstallation with a non-`Locked`
deployment state never installs and is never masked as `.notQualified`
(`req~ssr-strict-lock-deployment-data-refused~1`). -/
theorem reinstallChecked_lock_refused (b : Boundaries) (p actual : Package) (s : Setup)
    (prior : Receiver p) (lockedImage : p.image.locked = true) (nonLocked : s.mode ≠ .locked) :
    (∀ r, reinstallChecked b p actual s prior ≠ .ok r) ∧
      reinstallChecked b p actual s prior ≠ .error .notQualified := by
  have bound := installImageBound_lock_refused b p actual s (prior.instanceId + 1) lockedImage
    nonLocked
  unfold reinstallChecked
  split
  · exact ⟨fun r h => (by cases h), fun h => (by cases h)⟩
  · exact bound

/-- (`P4-X8`, `reinstall` closed): every successful `reinstall` is a successful image-bound
typed reinstallation of the same receiver. -/
theorem reinstall_success_image_bound (b : Boundaries) (p actual : Package) (s : Setup)
    (prior r : Receiver p) (ok : reinstall b p actual s prior = some r) :
    reinstallChecked b p actual s prior = .ok r := by
  unfold reinstall at ok
  split at ok
  · rename_i quiet
    have bound := install_success_image_bound b p actual s (prior.instanceId + 1) r ok
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, BindingQueue.sample,
      Option.map_eq_none_iff] at quiet
    have idle : (prior.binding.queued.isSome ||
        prior.monitor.serial != prior.binding.acquired ||
        !(List.range p.slots).all (fun i => (prior.cells i).stage == .free)) = false := by
      simp [quiet.1.1, quiet.1.2, quiet.2]
    rw [reinstallChecked_image_bound b p actual s prior idle]
    exact bound
  · contradiction

/-! ## Wave 0D `P4-X10`: reports drained before a gap check -/

/-- A probe checks the open gap at its own stamp. -/
theorem checkStamp_probe (x : Probe) : (Input.observe (.probe x)).checkStamp = some x.stamp :=
  rfl

/-- An ordered service point checks the open gap at its stamp. -/
theorem checkStamp_service (stamp : Nat) :
    (Input.observe (.service stamp)).checkStamp = some stamp := rfl

/-- A completed receive checks the open gap at its stamp. -/
theorem checkStamp_received (i stamp : Nat) (wall : Option Nat) (busy : Bool) :
    (Input.received i stamp wall busy).checkStamp = some stamp := rfl

/-- Offers, reports, takes, owner operations and the remaining observations check no gap. -/
theorem checkStamp_none (writer : Nat) (e : Envelope) (wall : Option Nat) (qa : QueueArrival)
    (a : QueueReport) (i stamp : Nat) (busy : Bool) :
    (Input.offer writer e wall qa).checkStamp = none ∧ (Input.report a).checkStamp = none ∧
      (Input.take i wall busy).checkStamp = none ∧ (Input.service i).checkStamp = none ∧
      (Input.observe (.publish stamp)).checkStamp = none ∧
      (Input.observe (.read stamp)).checkStamp = none ∧
      (Input.observe (.react stamp)).checkStamp = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An input that checks no gap is dispatched alone. -/
theorem drainedInputs_plain (emitted : List QueueReport) (e : Input)
    (plain : e.checkStamp = none) : drainedInputs emitted e = [e] := by
  simp [drainedInputs, plain]

/-- Before a checking input, exactly the reports emitted by its check tick are dispatched, in
the order given, and the checking input comes last. -/
theorem drainedInputs_check (emitted : List QueueReport) (e : Input) (stamp : Nat)
    (checks : e.checkStamp = some stamp) :
    drainedInputs emitted e =
      (emitted.filter fun a => decide (a.recorded ≤ stamp)).map Input.report ++ [e] := by
  simp [drainedInputs, checks]

/-- With nothing emitted, draining dispatches the input alone. -/
theorem drainedInputs_nil (e : Input) : drainedInputs [] e = [e] := by
  unfold drainedInputs
  split <;> rfl

/-- A report emitted after the check tick is not dispatched ahead of that check. -/
theorem drainedInputs_future (a : QueueReport) (e : Input) (stamp : Nat)
    (checks : e.checkStamp = some stamp) (later : stamp < a.recorded) :
    drainedInputs [a] e = [e] := by
  simp [drainedInputs, checks, Nat.not_le.mpr later]

/-- A report emitted by the check tick is dispatched immediately before the checking input. -/
theorem drainedInputs_emitted (a : QueueReport) (e : Input) (stamp : Nat)
    (checks : e.checkStamp = some stamp) (emitted : a.recorded ≤ stamp) :
    drainedInputs [a] e = [.report a, e] := by
  simp [drainedInputs, checks, emitted]

/-- The checking input is always dispatched, and always last. -/
theorem drainedInputs_last (emitted : List QueueReport) (e : Input) :
    (drainedInputs emitted e).getLast? = some e := by
  unfold drainedInputs
  split <;> simp

/-- A draining run is the timely run over the drained dispatch order. -/
theorem runDraining_eq (p : Package) (s : Receiver p) (xs : List (List QueueReport × Input)) :
    runDraining p s xs = runTimely p s (xs.flatMap fun x => drainedInputs x.1 x.2) := rfl

/-- With no input, a draining run changes nothing. -/
theorem runDraining_nil (p : Package) (s : Receiver p) : runDraining p s [] = s := rfl

/-- A draining run of inputs that check no gap, with nothing emitted, is the timely run. -/
theorem runDraining_plain (p : Package) (s : Receiver p) (e : Input)
    (emitted : List QueueReport) (plain : e.checkStamp = none) :
    runDraining p s [(emitted, e)] = (stepTimely p s e).next := by
  simp [runDraining, drainedInputs_plain emitted e plain, runTimely]

/-- A draining service point with one already emitted report is that report's timely step
followed by the service point's timely step. -/
theorem runDraining_report_then_service (p : Package) (s : Receiver p) (a : QueueReport)
    (stamp : Nat) (emitted : a.recorded ≤ stamp) :
    runDraining p s [([a], .observe (.service stamp))] =
      (stepTimely p (stepTimely p s (.report a)).next (.observe (.service stamp))).next := by
  simp [runDraining, drainedInputs_emitted a (.observe (.service stamp)) stamp rfl emitted,
    runTimely]

/-- A service point checks the open gap and publishes the count on the receiver's monitor. -/
theorem stepTimely_service_monitor (p : Package) (s : Receiver p) (stamp : Nat) :
    (stepTimely p s (.observe (.service stamp))).next.monitor =
      monitorStep p.timing ceiling
        (monitorStep p.timing ceiling s.monitor stamp (.check s.monitor.serial false)) stamp
        .publish := by
  simp [stepTimely, planStepTimely, planStep, commitTimely, trackTimely, track, Plan.emitted,
    Movement.boundary]

/-- (`P4-X10`, receiver level, drained): a service point that first dispatches the already
emitted report of a timely arrival charges nothing to the receiver's deadline counter. -/
theorem runDraining_timely_no_false_miss (p : Package) (s : Receiver p) (a : QueueReport)
    (stamp : Nat) (ok : reportAccepted p s a = true) (open_ : s.monitor.credited = false)
    (emitted : a.recorded ≤ stamp)
    (timely : a.actual ≤ s.monitor.origin + p.timing.deadline)
    (prompt : lateReport p.timing a.toArrival = false)
    (soon : stamp ≤ a.recorded + p.timing.bandEnd) :
    (runDraining p s [([a], .observe (.service stamp))]).monitor.count = s.monitor.count := by
  have valid := ((reportAccepted_iff p s a).1 ok).2.1
  have reported := (stepTimely_report_accepted p s a ok).2.2.1
  have closed := delayed_report_no_false_miss p.timing ceiling s.monitor a.toArrival false valid
    open_ timely prompt
  simp only at reported closed
  rw [runDraining_report_then_service p s a stamp emitted, stepTimely_service_monitor,
    monitorStep_count_fixed _ _ _ _ _ (.inl rfl), reported, check_within_band, closed.1]
  rw [closed.2.2]
  show stamp - a.recorded ≤ p.timing.bandEnd
  omega

/-- (`P4-X10` R2, receiver level, no double count): an accepted report committed after a credited
miss charges nothing and keeps its own emission tick as the next gap origin, and a service point
up to one full band past that tick charges nothing either. The published count is never
lowered. -/
theorem runTimely_late_report_no_double_count (p : Package) (s : Receiver p) (a : QueueReport)
    (stamp : Nat) (ok : reportAccepted p s a = true) (charged : s.monitor.credited = true)
    (soon : stamp ≤ a.recorded + p.timing.bandEnd) :
    let reported := (stepTimely p s (.report a)).next
    reported.monitor.count = s.monitor.count ∧ reported.monitor.visible = s.monitor.count ∧
      reported.monitor.origin = a.recorded ∧
      (stepTimely p reported (.observe (.service stamp))).next.monitor.count = s.monitor.count ∧
      (stepTimely p reported (.observe (.service stamp))).next.monitor.visible =
        s.monitor.count := by
  have valid := ((reportAccepted_iff p s a).1 ok).2.1
  have reported := (stepTimely_report_accepted p s a ok).2.2.1
  have after := recordDelayedReport_after_miss p.timing ceiling s.monitor a.toArrival false valid
    charged
  have again := late_report_no_double_count p.timing ceiling s.monitor a.toArrival false stamp
    valid charged soon
  simp only at reported after again
  intro next
  have known : next.monitor = recordDelayedReport p.timing ceiling s.monitor a.toArrival false :=
    reported
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [known]; exact after.1
  · rw [known]; exact after.2.1
  · rw [known]; exact after.2.2.1
  · rw [stepTimely_service_monitor, monitorStep_count_fixed _ _ _ _ _ (.inl rfl), known]
    exact again.1
  · rw [stepTimely_service_monitor, known]
    exact again.2

/-- (`P4-X10` R2, receiver level, Seat 1's two-report trace): two pull credits pending at ticks
`10` and `20`, a service point at `2000` that credits a miss before either report is recorded,
then the reports `(10, 10)` and `(20, 20)`. The governed `reportOK` refuses both (they are behind
the monitor clock), while `reportAccepted` accepts both because each emission is not before the
last recorded emission. The second report is ordered after the first at its own emission tick,
the gap serial reaches the acquisition count, the single published miss is charged once, and
same-backing reinstallation is exactly a fresh image-bound installation (quiescence). -/
theorem p4x10_two_report_quiescence (b : Boundaries) (p actual : Package) (cfg : Setup)
    (pull : p.timing.binding = .pull true) (band : p.timing.bandEnd = 1050)
    (inBand : p.timing.deadline + p.timing.latency = 1048) :
    let s0 : Receiver p :=
      { instanceId := 1, binding := { acquired := 2 },
        pendingReport := fun i => if i = 0 then some 10 else if i = 1 then some 20 else none,
        lastBoundary := 20 }
    let s1 := (stepTimely p s0 (.observe (.service 2000))).next
    let a0 : QueueReport := { actual := 10, recorded := 10, instanceId := 1, occurrence := 0 }
    let a1 : QueueReport := { actual := 20, recorded := 20, instanceId := 1, occurrence := 1 }
    let o2 := stepTimely p s1 (.report a0)
    let o3 := stepTimely p o2.next (.report a1)
    s1.monitor.credited = true ∧ s1.monitor.count.value = 1 ∧
      reportOK p s1 a0 = false ∧ reportAccepted p s1 a0 = true ∧ o2.refusal = none ∧
      o2.next.monitor.origin = 10 ∧ reportOK p o2.next a1 = false ∧
      reportAccepted p o2.next a1 = true ∧ o3.refusal = none ∧ o3.next.monitor.origin = 20 ∧
      o3.next.monitor.serial = o3.next.binding.acquired ∧ o3.next.monitor.count.value = 1 ∧
      o3.next.monitor.credited = true ∧
      reinstallChecked b p actual cfg o3.next = installImageBound b p actual cfg 2 := by
  intro s0 s1 a0 a1 o2 o3
  have overdue : missed p.timing 2000 false = true := by simp [missed, band]
  have quiet0 : missed p.timing 10 true = false := by simp [missed, band, inBand]
  have quiet1 : missed p.timing (20 - 10) true = false := by simp [missed, band, inBand]
  have m1 : s1.monitor =
      { origin := 0, now := 2000, credited := true, count := ⟨1, false⟩
        visible := ⟨1, false⟩ } := by
    simp only [s1, stepTimely_service_monitor]
    simp [s0, monitorStep, checkGap, enterMonitor, overdue, Count.bump, ceiling]
  have b1 : s1.binding = s0.binding ∧ s1.pendingReport = s0.pendingReport ∧
      s1.instanceId = s0.instanceId ∧ s1.lastBoundary = s0.lastBoundary ∧ s1.cells = s0.cells := by
    simp [s1, stepTimely, planStepTimely, planStep, commitTimely, trackTimely, track,
      updateReports, applyUpdate, move, Plan.emitted, Movement.boundary]
  have fresh0 : freshCredit s1 a0 = true := by
    simp [freshCredit, pull, b1.1, b1.2.1, b1.2.2.1, s0, a0]
  have ok0 : reportAccepted p s1 a0 = true :=
    (reportAccepted_iff p s1 a0).2 ⟨fresh0, by simp [a0], .inl (by simp [m1, a0])⟩
  have refused0 : reportOK p s1 a0 = false := by simp [reportOK, m1, a0]
  obtain ⟨none2, _, mon2, ser2, org2, now2, spent2, other2, bind2, cells2, lb2, _, inst2⟩ :=
    stepTimely_report_accepted p s1 a0 ok0
  have cr2 : o2.next.monitor.credited = true := by
    rw [mon2]
    have := recordDelayedReport_credit_carried p.timing ceiling s1.monitor a0.toArrival false
      (by simp [a0]) (by simp [m1]) (by simp [m1, a0]) (by simpa [m1, a0] using quiet0)
    exact this
  have fresh1 : freshCredit o2.next a1 = true := by
    have keep := other2 1 (by simp [a0])
    simp [o2, freshCredit, pull, bind2, keep, inst2, b1.1, b1.2.1, b1.2.2.1, s0, a1]
  have ok1 : reportAccepted p o2.next a1 = true :=
    (reportAccepted_iff p o2.next a1).2 ⟨fresh1, by simp [a1], .inl (by simp [o2, org2, a0, a1])⟩
  have refused1 : reportOK p o2.next a1 = false := by simp [o2, reportOK, now2, m1, a0, a1]
  obtain ⟨none3, _, mon3, ser3, org3, _, _, _, bind3, cells3, _, _, _⟩ :=
    stepTimely_report_accepted p o2.next a1 ok1
  have cnt3 : o3.next.monitor.count = s1.monitor.count := by
    simp only [o3, o2] at cr2 ⊢
    rw [mon3, (recordDelayedReport_after_miss p.timing ceiling o2.next.monitor a1.toArrival false
      (by simp [a1]) cr2).1, mon2,
      (recordDelayedReport_after_miss p.timing ceiling s1.monitor a0.toArrival false
      (by simp [a0]) (by simp [m1])).1]
  have cr3 : o3.next.monitor.credited = true := by
    rw [mon3]
    exact recordDelayedReport_credit_carried p.timing ceiling o2.next.monitor a1.toArrival false
      (by simp [a1]) cr2 (by simp [o2, now2, m1, a0, a1]) (by simpa [o2, org2, a0, a1] using quiet1)
  have serial3 : o3.next.monitor.serial = 2 := by simp [o3, o2, ser3, ser2, m1]
  have acq3 : o3.next.binding.acquired = 2 := by simp [o3, o2, bind3, bind2, b1.1, s0]
  refine ⟨by simp [m1], by simp [m1], refused0, ok0, none2,
    by simp [o2, org2, a0], refused1, ok1, none3, by simp [o3, org3, a1], by rw [serial3, acq3],
    by rw [cnt3, m1], cr3, ?_⟩
  have empty : o3.next.binding.queued = none := by simp [o3, o2, bind3, bind2, b1.1, s0]
  have free : (List.range p.slots).all (fun i => (o3.next.cells i).stage == .free) = true := by
    simp [o3, o2, cells3, cells2, b1.2.2.2.2, s0]
  have inst3 : o3.next.instanceId = 1 := by
    have same := (stepTimely_report_accepted p o2.next a1 ok1).2.2.2.2.2.2.2.2.2.2.2.2
    simp only [o3]
    rw [same]
    simp [o2, inst2, b1.2.2.1, s0]
  simp [reinstallChecked, serial3, acq3, empty, free, inst3]

end UPProtocol.Safety
