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
        · rename_i hNotLt
          simp only [Plan.work, Option.isSome_some, Bool.toNat_true, Option.map_some,
            Option.getD_some, Nat.zero_add, Nat.zero_le, and_true]
          omega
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
        · rename_i hNotLt
          simp only [Plan.work, Option.isSome_some, Bool.toNat_true, Option.map_some,
            Option.getD_some, Nat.zero_add, Nat.zero_le, and_true]
          omega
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
  have hBad : (arrivalCheckTrace p e wall).1 = some why := bad
  simp [step, planStep, offerPlan, hBad, commit, track, move, lossEvent]

/-- On push a time refusal precedes protection checks and overflow, even on a full queue. -/
theorem push_time_first (p : Package) (e : Envelope) (wall : Option Nat) (why : Fault)
    (push : p.timing.binding = .push) (admitted : preflight p.channel e = none)
    (expired : expiry e wall = some why) : arrivalCheck p e wall = some why := by
  simp [arrivalCheck, arrivalCheckTrace, push, pushCheckTrace, admitted, expired]

/-- A validated push snapshot calls `takeSampleTrace` directly without repeating
`preflight` (zero metadata re-traversal and `.preflight ∉ admissionStages`). -/
theorem push_take_skips_preflight (p : Package) (s : Receiver p) (i : Nat) (e : Envelope)
    (wall : Option Nat) (busy : Bool) (slot : i < p.slots) (free : (s.cells i).stage = .free)
    (queued : s.binding.queued = some (.validatedPush e))
    (size : e.outer.size ≤ 32 + p.channel.maxInner) :
    let d := takePlan p s i wall busy
    d.error = (takeSample p.channel s.history e wall busy).error ∧
    d.value = (takeSample p.channel s.history e wall busy).value ∧
    d.metaExamined = 0 ∧
    AdmissionStage.preflight ∉ d.admissionStages := by
  have hNoPre : AdmissionStage.preflight ∉ (takeSampleTrace p.channel s.history e wall busy).2 := by
    unfold takeSampleTrace takeSampleCore stagesOfCounts
    cases expiry e wall <;> simp
    cases protection p.channel e <;> simp
  simp [takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size, hNoPre]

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
    dsimp only [QueuedSample.envelope] at size
    simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
      good, commit, applyUpdate, updatePool, slot, stepCell, move, BindingQueue.sample]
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
        · simp [Plan.work, commit, move, hq, hSz]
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
        by_cases hRep : reportOK p s a = true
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
  | take i wall busy =>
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
          · simp [Plan.work, commit, move, hq, hSz]
        | rawPull e =>
          by_cases hOver : 32 + p.channel.maxInner < e.outer.size ∨
              p.channel.maxMetadataBytes < e.metadataWorkBytes
          · rcases hOver with h1 | h2
            · simp [Plan.work, commit, move, hq, h1]
            · simp [Plan.work, commit, move, hq, h2]
          · have ⟨h1, h2⟩ := not_or.mp hOver
            simp [Plan.work, commit, move, hq, h1, h2]
  | received i t wall busy =>
    rw [received_work, received_observed]
    exact take_refines p s i wall busy
  | submit _ => rfl
  | forget _ => rfl
  | service _ => rfl
  | complete _ _ => rfl
  | observe _ => rfl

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

/-- Channel failures propagate their typed `ChannelError` (including
`ReceivingIssue`) out of `installChecked`. -/
theorem install_checked_preserves_channel_error (b : Boundaries) (p : Package) (s : Setup)
    (serial : Nat) (ce : ChannelError)
    (hf : b.fresh p.memory.readerRegion serial = true)
    (hb : boundaryChecks p b = true)
    (hce : checkChannel p.channel = .error ce) :
    installChecked b p p s serial = .error (.channelRefused ce) := by
  simp [installChecked, hf, hb, hce]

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

/-- (`req~ssr-qos-ttl-checked-at-arrival~1`, `req~ssr-qos-ttl-one-cause~1`,
`req~ssr-qos-ttl-refused-no-e2e-header-check~1`, LRC-83): a push offer refused by expiry
or clock check stops its execution trace at `.ttl` and never lists `.protection`. -/
theorem push_offer_expired_stops_at_ttl (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : Arrival) (why : Fault)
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
    (wall : Option Nat) (a : Arrival) (why : Fault)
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
    (wall : Option Nat) (a : Arrival)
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
    (hExp : expiry e wall = some why) :
    let out := step p s (.take i wall busy)
    out.refusal = some why ∧
    out.loss = refusalLoss why ∧
    out.admissionStages = [.ttl] ∧
    AdmissionStage.protection ∉ out.admissionStages ∧
    AdmissionStage.e2eDecode ∉ out.admissionStages := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    takeSampleTrace, takeSampleCore, stagesOfCounts, hExp, commit, lossEvent]

/-- (LRC-83): an unprotected push take stops its trace at `.protection` without `.e2eDecode`
and debits a single refusal loss. -/
theorem push_take_unprotected_stops_at_protection (p : Package) (s : Receiver p) (i : Nat)
    (e : Envelope) (wall : Option Nat) (busy : Bool) (why : Fault)
    (slot : i < p.slots) (free : (s.cells i).stage = .free)
    (queued : s.binding.queued = some (.validatedPush e))
    (size : e.outer.size ≤ 32 + p.channel.maxInner)
    (hExp : expiry e wall = none)
    (hProt : protection p.channel e = some why) :
    let out := step p s (.take i wall busy)
    out.refusal = some why ∧
    out.loss = refusalLoss why ∧
    out.admissionStages = [.ttl, .protection] ∧
    AdmissionStage.e2eDecode ∉ out.admissionStages := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    takeSampleTrace, takeSampleCore, stagesOfCounts, hExp, hProt, commit, lossEvent]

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
    (hExp : expiry e wall = none)
    (hProt : protection p.channel e = none) :
    let out := step p s (.take i wall busy)
    out.admissionStages = [.ttl, .protection, .e2eDecode] ∧
    (takeSampleCore p.channel s.history e wall busy).2 = ⟨0, 1, 1, 1⟩ := by
  simp [step, planStep, takePlan, Nat.not_le.mpr slot, free, queued, Nat.not_lt.mpr size,
    takeSampleTrace, takeSampleCore, stagesOfCounts, hExp, hProt, commit]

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

end UPProtocol.Safety
