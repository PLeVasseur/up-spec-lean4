import UPProtocol.Spec.Platform.Contract
import UPProtocol.Thm.Platform.Faults
import UPProtocol.Thm.Safety.EndToEndFFI

/-! # Static admission, installation and binding refinement -/
namespace UPProtocol.Platform

/-- Family selection cannot change geometry, provider identity or any mapping. -/
theorem bound_site (id : ProfileId) (site result : PlatformContract)
    (h : bindProfile id site = some result) :
    profileMatches id site.target = true ∧ result = { site with profile := id } := by
  unfold bindProfile at h
  split at h <;> simp_all

/-- Even if other inputs are malformed, a target failure comes first. -/
theorem target_first (r : Requirements) (p : PlatformContract)
    (h : profileMatches p.profile p.target = false) :
    admitPlatform r p = some .targetAbi := by simp [admitPlatform, h]

/-- Every success checks the provider table and the deployment's ordering witness. -/
theorem admitted_checks (r : Requirements) (p : PlatformContract)
    (h : admitPlatform r p = none) : sourcesReady r p = true ∧ orderingReady r p = true := by
  unfold admitPlatform at h
  repeat' first | contradiction | split at h
  all_goals simp_all

/-- The selected reader grant carries the very key used to look it up. -/
theorem admitted_mapping (r : Requirements) (p : PlatformContract)
    (h : admitPlatform r p = none) :
    p.region r.key = some r.mapping ∧ r.mapping.mapping = r.key := by
  unfold admitPlatform at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · next accepted =>
      simp at accepted
      exact ⟨accepted.1.1.1.1.1.2, accepted.1.1.1.1.2⟩

/-- Every required source has a positive range covering its advertised duration. -/
theorem source_range (r : Requirements) (p : PlatformContract) (d : ClockDomain)
    (c : ClockSource) (ready : sourcesReady r p = true) (used : (d, c) ∈ r.clocks) :
    0 < c.scale.maxDuration ∧ 0 < c.maxReading ∧ c.scale.maxDuration ≤ c.maxReading := by
  simp only [sourcesReady, Bool.and_eq_true] at ready
  have all := ready.1
  have ok := List.all_eq_true.mp all (d, c) used
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.2, ok.1.1.2, ok.1.2⟩

/-- A stale build cannot be admitted even if all numerical checks succeed. -/
theorem stale_image (r : Requirements) (p : PlatformContract) (h : r.image ≠ p.imageRevision) :
    admitPlatform r p ≠ none := by
  simp [admitPlatform, Ne.symm h]
  split <;> simp_all
  all_goals repeat' first | contradiction | split
  all_goals simp

/-- Exact image revision, mode-lock admissibility and platform assumptions remain mandatory. -/
theorem eligible_gate (p : PlatformContract) (e : EvidenceModel)
    (request : Option Safety.Mode) (h : releaseEligible p e request) :
    e.package.imageRevision = p.imageRevision ∧
    (Safety.selectMode e.package.locked request).isSome = true ∧
    e.matches p :=
  ⟨h.1, h.2.1, h.2.2.configuration.2⟩

/-- The installation relation cannot bypass mode-lock admission, deadline checks or
qualification, at any startup `entryTick`. -/
theorem installed_gates (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (v : Safety.Receiver e.package) {entryTick : Nat}
    (h : platformInstalled p e b request v entryTick) :
    (Safety.selectMode e.package.locked request).isSome = true ∧
    Safety.deadlineError e.package.timing = none ∧
    Safety.qualified e.package = true ∧
    admitPlatform e.requirements p = none := by
  have gates := Safety.installChecked_ok_gates b e.package e.actual request p.installation v h.1
  exact ⟨gates.1, gates.2.1, gates.2.2, h.2.1⟩

/-- Any request rejected by `selectMode` (including any non-`.locked` mode on a locked
package) is refused by `platformInstalled`, even if all other platform and qualification
gates pass. -/
theorem installed_refuses_lock_conflict (p : PlatformContract) (e : EvidenceModel)
    (b : Safety.Boundaries) (request : Option Safety.Mode) (v : Safety.Receiver e.package)
    (entryTick : Nat := 0) (conflict : Safety.selectMode e.package.locked request = none) :
    ¬ platformInstalled p e b request v entryTick := by
  intro h
  have hSel := (installed_gates p e b request v h).1
  simp [conflict] at hSel

/-- A locked package refuses every non-`.locked` mode request through `platformInstalled`. -/
theorem installed_refuses_unlocked_on_locked (p : PlatformContract) (e : EvidenceModel)
    (b : Safety.Boundaries) (m : Safety.Mode) (v : Safety.Receiver e.package)
    (entryTick : Nat := 0) (hLocked : e.package.locked = true) (hWeaker : m ≠ .locked) :
    ¬ platformInstalled p e b (some m) v entryTick := by
  apply installed_refuses_lock_conflict
  rw [hLocked]
  exact Safety.selectMode_locked_rejects_weaker m hWeaker

/-- `platformInstalled` initializes the receiver's monitor and boundary clocks to `entryTick`. -/
theorem installed_entryTick (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (v : Safety.Receiver e.package) (entryTick : Nat)
    (h : platformInstalled p e b request v entryTick) :
    v.instanceId = p.installation ∧ v.monitor = Safety.enterMonitor entryTick ∧
    v.lastBoundary = entryTick ∧ v.lastActual = entryTick := by
  have ht := Safety.installChecked_entryTick b e.package e.actual request p.installation entryTick
    v h.1
  exact ⟨ht.1, ht.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-- A provider failure always agrees with the selected coordinate, even after cancellation. -/
theorem missing_observation (e : EvidenceModel) (p : PlatformContract)
    (h : e.observationsSound p) (d : ClockDomain) (c : ClockSource)
    (hc : (d, c) ∈ e.requirements.clocks) (xs : List Cut) (r : Reading) (hr : r.value = none) :
    e.observe xs (.clock d r) = .scalar none := by
  rw [(h.1 d c hc).2.1]
  simp [sample?, hr]

/-- Every owner state agrees with the pure fold, including the empty prefix. -/
theorem binding_prefix (e : EvidenceModel) (p : PlatformContract)
    (h : e.custodySound p) (xs : List Cut) :
    e.owner xs = ownerRun (.idle e.initial) xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact h.2.1
  | cons a rest ih =>
    rw [List.reverse_cons, h.2.2.1, ih]
    simp [ownerRun]

/-- Transfer the suspension invariant to every concrete execution prefix. -/
theorem binding_safe (e : EvidenceModel) (p : PlatformContract)
    (h : PlatformAssumptions p e) (xs : List Cut) : suspensionSafe (e.owner xs) := by
  rw [binding_prefix e p h.custody]
  exact prefix_safe _ _ trivial

/-- An observed publish is constrained to the installed ordering domain. -/
theorem publication_binding (e : EvidenceModel) (p : PlatformContract)
    (h : e.orderingSound p) (xs : List Cut) (trace : List (OrderScope × OrderEvent))
    (ok : e.observe xs (.publish trace) = .access true) :
    published e.requirements.scope trace = true := by
  rw [h.2.1] at ok
  exact Observation.access.inj ok

/-- An observed lease always refers to the slot chosen by the installed publication. -/
theorem view_binding (e : EvidenceModel) (p : PlatformContract) (h : e.custodySound p)
    (xs : List Cut) (l : LeaseFacts) (ok : e.observe xs (.view l) = .access true) :
    stableView e.requirements.mapping l e.requirements.scope.attempt.2.1
      e.requirements.extent = true := by
  rw [h.2.2.2.1] at ok
  have valid := Observation.access.inj ok
  simp only [packageView, Bool.and_eq_true] at valid
  exact valid.2

/-- A successful installed view identifies the package's reader grant. -/
theorem installed_reader_key (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (v : Safety.Receiver e.package)
    (h : platformInstalled p e b request v)
    (xs : List Cut) (l : LeaseFacts) (ok : e.observe xs (.view l) = .access true) :
    l.mapping = e.package.memory.readerRegion := by
  have a := h.2.2.2.2
  have view := view_binding e p a.custody xs l ok
  simp only [stableView, decide_eq_true_eq] at view
  exact view.2.1.trans ((admitted_mapping _ _ h.2.1).2.trans a.configuration.2.2.2.2.2.1)

/-- Even a fully initialized spare mapping slot has no owner in this receiver. -/
theorem spare_refused (pkg : Safety.Package) (r : Requirements) (l : LeaseFacts)
    (spare : pkg.slots ≤ r.scope.attempt.2.1) : packageView pkg r l = false := by
  simp [packageView, Nat.not_lt.mpr spare]

/-- An installed publication must select a reserved owner even in an oversized mapping. -/
theorem reserved_publication (p : PlatformContract) (e : EvidenceModel) (h : e.matches p) :
    e.requirements.scope.attempt.2.1 < e.package.slots := h.2.2.2.2.2.2.1

/-- Every successful view uses the published index and has a return path for either owner. -/
theorem installed_view (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (v : Safety.Receiver e.package)
    (h : platformInstalled p e b request v)
    (xs : List Cut) (l : LeaseFacts) (ok : e.observe xs (.view l) = .access true) :
    l.slot = e.requirements.scope.attempt.2.1 ∧ l.slot < e.package.slots ∧
    ∀ o : Safety.Owner, ∃ path ∈ e.package.graph.paths,
      path.operation = .release o ∧ path.index = l.slot := by
  have a := h.2.2.2.2
  have view := view_binding e p a.custody xs l ok
  simp only [stableView, decide_eq_true_eq] at view
  have same := view.2.2.2.1
  have bound := same.symm ▸ reserved_publication p e a.configuration.2
  have qual := (installed_gates p e b request v h).2.2.1
  simp only [Safety.qualified, Bool.and_eq_true] at qual
  exact ⟨same, bound, fun o => Safety.slot_service _ _ _ o qual.1.1.1.1.2 bound⟩

/-- The view uses an in-range pool update. A free cell and empty queue avoid take pressure. -/
theorem view_pool (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (v : Safety.Receiver e.package)
    (h : platformInstalled p e b request v)
    (xs : List Cut) (l : LeaseFacts) (ok : e.observe xs (.view l) = .access true)
    (id : Safety.PoolId) (cmd : Safety.Command) (wall : Option Nat) (busy : Bool) :
    (Safety.updatePool id e.package.slots v.cells l.slot cmd).2 =
      (Safety.stepCell id l.slot (v.cells l.slot) cmd).2 ∧
    ((v.cells l.slot).stage = .free → v.binding.queued = none →
      Safety.takePlan e.package v l.slot wall busy =
        { history := v.history, probe := some l.slot }) := by
  have bound := (installed_view p e b request v h xs l ok).2.1
  exact ⟨by simp [Safety.updatePool, bound], Safety.takePlan_empty_queue _ _ _ _ _ bound⟩

/-- Without the durable record no cut can authorize a restart. -/
theorem recovery_binding (e : EvidenceModel) (p : PlatformContract)
    (h : e.recoverySound p) (xs : List Cut) (f : RevokeFence) (next : Nat) :
    e.observe xs (.restart f none next) = .recovered none := by
  rw [h.1]
  cases e.owner xs <;> simp [restart?, recover?]

/-- The receipt at the installed cut is the one obtained by folding the actual events. -/
theorem installed_restart (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (v : Safety.Receiver e.package)
    (installed : platformInstalled p e b request v)
    (xs : List Cut) (f : RevokeFence) (saved : Option Durable) (next : Nat) (out : Durable)
    (ok : e.observe xs (.restart f saved next) = .recovered (some out)) :
    f.generation = p.installation ∧ f.quiescent ∧
    ∃ r, e.owner xs = .settled r ∧ ownerRun (.idle e.initial) xs = .settled r ∧
      r.attempt.generation = p.installation ∧ r.physicalDebt = 0 ∧ r.wakeDebt = 0 := by
  have a := installed.2.2.2.2
  rw [a.recovery.1] at ok
  obtain ⟨gen, quiet, r, actual, rest⟩ :=
    restart_settled _ _ _ _ _ _ (Observation.recovered.inj ok)
  exact ⟨gen, quiet, r, actual, (binding_prefix e p a.custody xs).symm.trans actual, rest⟩

/-- The selected descriptor narrows exactly to the installed channel's native format. -/
theorem installed_encoding (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (v : Safety.Receiver e.package)
    (h : platformInstalled p e b request v) :
    Safety.carriedId e.requirements.descriptor.encoding =
      some e.package.channel.formats.native := by
  have matched := h.2.2.2.2.configuration.2
  rw [← matched.2.2.2.1]
  have ok := h.2.1
  unfold admitPlatform at ok
  split at ok
  · contradiction
  · next accepted =>
    simp at accepted
    exact accepted.2

/-- Installation retains all four independent behavioral obligations beside static eligibility. -/
theorem installed_obligations (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (v : Safety.Receiver e.package) :
    platformInstalled p e b request v →
    releaseEligible p e request ∧
    e.observationsSound p ∧ e.custodySound p ∧ e.orderingSound p ∧ e.recoverySound p := by
  intro ok
  have assumptions := ok.2.2.2.2
  exact ⟨ok.2.2, assumptions.observations, assumptions.custody, assumptions.visibility,
    assumptions.recovery⟩

/-- Each enabled device path must allow preparation and reject early access. -/
theorem device_trials (e : EvidenceModel) (p : PlatformContract) (plan : DmaPlan)
    (h : e.requirements.dma = some plan) :
    e.orderingSound p →
    e.observe [] (.device .cpuExclusive .prepare) = .device (some .prepared) ∧
    e.observe [] (.device .deviceOwned (.expose [])) = .device none :=
  fun sound => (sound.2.2.2 plan h).2

theorem observation_preserves_refusal (r : Requirements) (p : PlatformContract)
    (e : InstallEvidence) (why : PlatformRefusal) (bad : admitPlatform r p = some why) :
    admitObserved r p e = some why := by simp [admitObserved, bad]

theorem snapshot_requires_window (r : Requirements) (p : PlatformContract)
    (e : InstallEvidence) (n : Nat) (path : r.path = .snapshot n)
    (h : admitObserved r p e = none) : e.window.isSome := by
  cases win : e.window with
  | some _ => rfl
  | none =>
    simp [admitObserved, path, win] at h
    split at h <;> simp_all
    split at h <;> contradiction

end UPProtocol.Platform
