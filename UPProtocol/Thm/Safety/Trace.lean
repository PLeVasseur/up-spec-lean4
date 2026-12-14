import UPProtocol.Thm.Safety.EndToEndFFI

/-!
# From actual queue arrivals to ownership, service and reaction

## Main theorems
`delivery_provenance`, `installed_reaction`, `reinstall_fresh` and `foreign_token`.

## up-spec References
* safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc
  `req~ssr-qos-deadline~4`
* safety/requirements/up-rust/up-l1/route-observation/servicing-period-and-ttl-admission.adoc
  `req~ssr-qos-detection-bound-stated~3`
* safety/requirements/up-rust/up-l1/runtime/ownership-passing-and-no-replay.adoc
  `req~ssr-charge-restored-on-completion~1`
* safety/requirements/up-rust/up-l1/runtime/setup-refusal-and-restart.adoc
-/

namespace UPProtocol.Safety

/-- A queued sample can enter only via an authorized offer that passed arrival admission. -/
theorem queue_source (p : Package) (s : Receiver p) (x : Input) (q : QueuedSample)
    (stored : (step p s x).next.binding.queued = some q) :
    s.binding.queued = some q ∨
      ∃ wall a, x = .offer p.writer q.envelope wall a ∧ arrivalCheck p q.envelope wall = none ∧
        reportOK p s a = true ∧
        q = (match p.timing.binding with
          | .push => .validatedPush q.envelope
          | .pull _ => .rawPull q.envelope) := by
  change (move s.binding (planStep p s x).movement).queued = some q at stored
  cases x with
  | offer writer sample wall a =>
    dsimp only [planStep, offerPlan] at stored
    split at stored
    · exact .inl stored
    split at stored
    · exact .inl stored
    split at stored
    · exact .inl stored
    split at stored
    · exact .inl stored
    · simp [move] at stored
      subst stored
      right
      cases hB : p.timing.binding <;> simp [QueuedSample.envelope, arrivalCheck] at *
      · exact ⟨wall, a, by grind, by grind, by grind⟩
      · exact ⟨wall, a, by grind, by grind, by grind⟩
  | take i time busy =>
    left
    dsimp only [planStep, takePlan] at stored
    split at stored
    · exact stored
    cases hq : s.binding.queued with
    | none => simp [hq, move] at stored
    | some qs =>
      cases qs with
      | validatedPush e =>
        simp only [hq] at stored
        split at stored <;> simp [move] at stored
      | rawPull e =>
        simp only [hq] at stored
        split at stored <;> simp [move] at stored
  | received i t time busy =>
    left
    dsimp only [planStep, takePlan] at stored
    split at stored
    · exact stored
    cases hq : s.binding.queued with
    | none => simp [hq, move] at stored
    | some qs =>
      cases qs with
      | validatedPush e =>
        simp only [hq] at stored
        split at stored <;> simp [move] at stored
      | rawPull e =>
        simp only [hq] at stored
        split at stored <;> simp [move] at stored
  | submit _ => exact .inl stored
  | forget _ => exact .inl stored
  | service _ => exact .inl stored
  | complete _ _ => exact .inl stored
  | observe _ => exact .inl stored

/-- Trace provenance uses the actual prefix of the offer, including its clock evidence. -/
theorem queued_origin (p : Package) (s : Receiver p) (xs : List Input) (q : QueuedSample)
    (stored : (run p s xs).binding.queued = some q) :
    s.binding.queued = some q ∨
    ∃ pre post wall a, xs = pre ++ .offer p.writer q.envelope wall a :: post ∧
      arrivalCheck p q.envelope wall = none ∧ reportOK p (run p s pre) a = true ∧
      q = (match p.timing.binding with
        | .push => .validatedPush q.envelope
        | .pull _ => .rawPull q.envelope) := by
  induction xs generalizing s with
  | nil => exact .inl stored
  | cons x xs ih =>
    rcases ih (step p s x).next stored with prior | later
    · rcases queue_source p s x q prior with before | ⟨wall, a, rfl, pass, ok, tag⟩
      · exact .inl before
      · exact .inr ⟨[], xs, wall, a, rfl, pass, ok, tag⟩
    · obtain ⟨pre, post, wall, a, rfl, pass, ok, tag⟩ := later
      exact .inr ⟨x :: pre, post, wall, a, rfl, pass, ok, tag⟩

/-- Any delivered octet used an actual acquired frame and one free owner cell. -/
theorem take_source (p : Package) (s : Receiver p) (i : Nat) (wall : Option Nat)
    (busy : Bool) (v : UInt8) (delivered : (step p s (.take i wall busy)).delivered = some v) :
    i < p.slots ∧ (s.cells i).stage = .free ∧ ∃ q, s.binding.queued = some q ∧
      q.envelope.outer.size ≤ 32 + p.channel.maxInner ∧
      (match q with
        | .validatedPush e => (takeSample p.channel s.history e wall busy).value = some v
        | .rawPull e => e.metadataWorkBytes ≤ p.channel.maxMetadataBytes ∧
            (receive p.channel s.history e wall busy).value = some v) := by
  change (takePlan p s i wall busy).value = some v at delivered
  dsimp only [takePlan] at delivered
  split at delivered
  · contradiction
  next hReady =>
    cases hq : s.binding.queued with
    | none => simp [hq] at delivered
    | some qs =>
      cases qs with
      | validatedPush e =>
        simp only [hq] at delivered
        split at delivered
        · contradiction
        · exact ⟨by omega, by grind, .validatedPush e, rfl, by simp [QueuedSample.envelope]; omega,
            by simpa using delivered⟩
      | rawPull e =>
        simp only [hq] at delivered
        split at delivered
        · contradiction
        next hBounds =>
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBounds
          exact ⟨by omega, by grind, .rawPull e, rfl,
            by simp [QueuedSample.envelope]; exact Nat.le_of_not_lt hBounds.1,
            Nat.le_of_not_lt hBounds.2, by simpa using delivered⟩

/-- Installation through take, including actual origin, per-frame binding and owner transfer. -/
theorem delivery_provenance (b : Boundaries) (p actual : Package) (s : Setup) {serial : Nat}
    (r : Receiver p) (installed : install b p actual s serial = some r)
    (xs : List Input) (i : Nat) (wall : Option Nat) (busy : Bool) (v : UInt8)
    (delivered : (step p (run p r xs) (.take i wall busy)).delivered = some v) :
    let state := run p r xs
    let out := step p state (.take i wall busy)
    ∃ pre post e time a block,
      xs = pre ++ .offer p.writer e time a :: post ∧ arrivalCheck p e time = none ∧
      reportOK p (run p r pre) a = true ∧ state.binding.sample = some e ∧
      preflight p.channel e = none ∧ expiry e wall = none ∧ protection p.channel e = none ∧
      expectedId p.channel e = some p.channel.dataId ∧ parseBlock e.outer = some block ∧
      checkBlock p.channel.dataId p.channel.dataId e.outer.size block = none ∧
      decode block.payload = some v ∧ (out.next.cells i).bytes = [v] ∧
      (out.next.cells i).stage = .held ∧ out.next.binding.sample = none ∧
      out.next.binding.released = state.binding.released + 1 ∧
      (out.next.cells i).issued = (state.cells i).issued + 1 := by
  obtain ⟨_, _, _, _, _, rfl⟩ := installed_evidence _ _ _ _ _ installed
  obtain ⟨slot, free, q, queued, bound, modeOk⟩ := take_source _ _ _ _ _ _ delivered
  rcases queued_origin _ _ _ _ queued with empty | origin
  · contradiction
  obtain ⟨pre, post, time, a, input, adm, recorded, tag⟩ := origin
  have hSample : (run p { instanceId := serial } xs).binding.sample = some q.envelope := by
    simp [BindingQueue.sample, queued]
  cases q with
  | validatedPush e =>
    have hPush : p.timing.binding = .push := by
      cases hB : p.timing.binding with
      | push => rfl
      | pull b => simp [hB] at tag
    have hPre : preflight p.channel e = none := by
      dsimp only [QueuedSample.envelope] at adm
      unfold arrivalCheck arrivalCheckTrace pushCheckTrace at adm
      simp only [hPush] at adm
      cases hp : preflight p.channel e with
      | none => rfl
      | some f => simp [hp] at adm
    have hMeta : e.metadataWorkBytes ≤ p.channel.maxMetadataBytes :=
      Nat.le_of_not_lt fun hGt => by
        rw [metadata_oversized_refused_first p.channel e hGt] at hPre
        contradiction
    obtain ⟨fresh, protectedFrame, _, id, block, expected, parsed, ok, decoded⟩ :=
      takeSample_accepted_checks _ _ _ _ _ _ modeOk
    obtain ⟨_, rfl⟩ := verified_identity _ _ _ _ ok
    exact ⟨pre, post, e, time, a, block, input, adm, recorded, hSample, hPre, fresh,
      protectedFrame, expected, parsed, ok, decoded,
      (enabled_delivery _ _ _ (.validatedPush e) _ _ _ slot free queued bound hMeta modeOk).2⟩
  | rawPull e =>
    obtain ⟨hMeta, hVal⟩ := modeOk
    obtain ⟨valid, fresh, protectedFrame, _, id, block, expected, parsed, ok, decoded⟩ :=
      accepted_checks _ _ _ _ _ _ hVal
    obtain ⟨_, rfl⟩ := verified_identity _ _ _ _ ok
    exact ⟨pre, post, e, time, a, block, input, adm, recorded, hSample, valid, fresh,
      protectedFrame, expected, parsed, ok, decoded,
      (enabled_delivery _ _ _ (.rawPull e) _ _ _ slot free queued bound hMeta hVal).2⟩

/-- Inspection charges reflect the actual extent and mode-appropriate metadata work on the
successful take path. -/
theorem delivery_charge (p : Package) (s : Receiver p) (i : Nat) (wall : Option Nat)
    (busy : Bool) (v : UInt8) (delivered : (step p s (.take i wall busy)).delivered = some v) :
    ∃ q, s.binding.queued = some q ∧
      (step p s (.take i wall busy)).cost = charge p.costs (match q with
        | .validatedPush e => ⟨2, e.outer.size, 0⟩
        | .rawPull e => ⟨2, e.outer.size, e.metadataWorkBytes⟩) := by
  obtain ⟨slot, free, q, held, bound, modeOk⟩ := take_source _ _ _ _ _ _ delivered
  refine ⟨q, held, ?_⟩
  cases q with
  | validatedPush e =>
    dsimp only [QueuedSample.envelope] at bound
    simp [step, planStep, commit, takePlan, Nat.not_le.mpr slot, free, held,
      Nat.not_lt.mpr bound, Plan.work]
  | rawPull e =>
    dsimp only [QueuedSample.envelope] at bound
    simp [step, planStep, commit, takePlan, Nat.not_le.mpr slot, free, held,
      Nat.not_lt.mpr bound, Nat.not_lt.mpr modeOk.1, Plan.work]

/-- A fresh acquisition with valid bytes remains possible after any excluded prefix. -/
theorem enabled_after_prefix (p : Package) (serial : Nat) (xs : List (Nat × Envelope))
    (outside : ∀ x ∈ xs, x.1 ≠ p.writer) (e : Envelope) (wall : Option Nat) (v : UInt8)
    (slot : 0 < p.slots) (pass : arrivalCheck p e wall = none)
    (valid : (receive p.channel {} e wall false).value = some v) :
    let before := run p { instanceId := serial }
      (xs.map fun x => .offer x.1 x.2 none ⟨0, 0⟩)
    let queued := (step p before (.offer p.writer e wall ⟨0, 0⟩)).next
    (step p queued (.take 0 wall false)).delivered = some v := by
  let before := run p { instanceId := serial }
    (xs.map fun x => .offer x.1 x.2 none ⟨0, 0⟩)
  have keep (ys : List (Nat × Envelope)) (s : Receiver p)
      (off : ∀ x ∈ ys, x.1 ≠ p.writer) :
      let state := run p s (ys.map fun x => .offer x.1 x.2 none ⟨0, 0⟩)
      state.binding = s.binding ∧ state.monitor = s.monitor ∧ state.lastActual = s.lastActual ∧
        state.history = s.history ∧ state.cells = s.cells := by
    induction ys generalizing s with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons a ys ih =>
      have other := off a (by simp)
      have rest := ih (step p s (.offer a.1 a.2 none ⟨0, 0⟩)).next
        (fun x hx => off x (by simp [hx]))
      simpa [run, step, planStep, offerPlan, other, commit, track, move, applyUpdate] using rest
  have unchanged := keep xs { instanceId := serial } outside
  have empty : before.binding = {} := unchanged.1
  have start : before.monitor = enterMonitor 0 := unchanged.2.1
  have origin : before.lastActual = 0 := unchanged.2.2.1
  have hist : before.history = {} := unchanged.2.2.2.1
  have free : (before.cells 0).stage = .free :=
    congrArg (fun pool : Pool => (pool 0).stage) unchanged.2.2.2.2
  have good : reportOK p before ⟨0, 0⟩ = true := by simp [reportOK, start, origin, enterMonitor]
  have hPre : preflight p.channel e = none := (accepted_checks _ _ _ _ _ _ valid).1
  have hTakeVal : (takeSample p.channel {} e wall false).value = some v := by
    have hFst : ∀ sc, (takeSampleCore p.channel {} e wall false sc).1 =
        takeSample p.channel {} e wall false := by
      intro sc; unfold takeSample takeSampleCore
      cases expiry e wall <;> try rfl
      cases protection p.channel e <;> rfl
    simpa [receive, receiveCore, hPre, hFst] using valid
  have hFits := arrival_fits p e wall pass
  have hPass : (arrivalCheckTrace p e wall).1 = none := pass
  let q := (step p before (.offer p.writer e wall ⟨0, 0⟩)).next
  cases hB : p.timing.binding with
  | push =>
    apply (enabled_delivery p q 0 (.validatedPush e) wall false v slot _ _ hFits.1 hFits.2 _).1
    · simp [q, step, planStep, offerPlan, hPass, good, empty, commit, applyUpdate, free,
        BindingQueue.sample]
    · simp [q, step, planStep, offerPlan, hPass, good, empty, commit, move, hB,
        BindingQueue.sample]
    · simp [q, step, planStep, offerPlan, hPass, good, empty, commit, hist, hTakeVal,
        BindingQueue.sample]
  | pull b =>
    apply (enabled_delivery p q 0 (.rawPull e) wall false v slot _ _ hFits.1 hFits.2 _).1
    · simp [q, step, planStep, offerPlan, hPass, good, empty, commit, applyUpdate, free,
        BindingQueue.sample]
    · simp [q, step, planStep, offerPlan, hPass, good, empty, commit, move, hB,
        BindingQueue.sample]
    · simp [q, step, planStep, offerPlan, hPass, good, empty, commit, hist, valid,
        BindingQueue.sample]

/-- An accepted queue arrival resets the gap, including a drop on a full route. -/
theorem arrival_recorded (p : Package) (s : Receiver p) (e : Envelope) (wall : Option Nat)
    (a : Arrival) (pass : arrivalCheck p e wall = none) (valid : reportOK p s a = true) :
    let after := (step p s (.offer p.writer e wall a)).next
    after.monitor.origin = a.recorded ∧ after.lastActual = a.actual ∧
      after.monitor.serial = s.monitor.serial + 1 ∧ after.monitor.credited = false := by
  have ordered := valid
  simp [reportOK] at ordered
  have time := Nat.not_lt.mpr ordered.1
  have real := Nat.not_lt.mpr ordered.2.2.1
  have hPass : (arrivalCheckTrace p e wall).1 = none := pass
  dsimp only [step, planStep, offerPlan, commit]
  simp only [hPass, valid, Bool.not_true, Bool.false_eq_true, ne_eq, not_true_eq_false, ite_false]
  split <;> simp [track, monitorStep, time, real]

/-- (`req~ssr-qos-deadline~4`): a push frame refused before reaching the queue (e.g., already
expired at route-arrival TTL check) has not arrived and leaves the deadline monitor gap origin,
serial, `lastActual` and queue unchanged; by contrast, an accepted arrival resets the gap even
when overflow (`drop-newest`) subsequently discards it (`arrival_recorded`). -/
theorem prequeue_expiry_no_arrival (p : Package) (s : Receiver p) (e : Envelope)
    (wall : Option Nat) (a : Arrival)
    (hPush : p.timing.binding = .push)
    (hPre : preflight p.channel e = none)
    (hExp : expiry e wall = some .expired) :
    let out := step p s (.offer p.writer e wall a)
    out.refusal = some .expired ∧
    out.next.monitor = s.monitor ∧
    out.next.lastActual = s.lastActual ∧
    out.next.binding = s.binding := by
  have hBad : arrivalCheck p e wall = some .expired :=
    push_time_first p e wall .expired hPush hPre hExp
  have hRef := ingress_refused p s e wall a .expired hBad
  refine ⟨hRef.1, hRef.2.2.1, ?_, hRef.2.1⟩
  have hTr : (arrivalCheckTrace p e wall).1 = some .expired := hBad
  simp [step, planStep, offerPlan, hTr, commit, track]

/-- The receiver's actual sequence of competing service opportunities realizes the gap fold. -/
theorem probes_agree (p : Package) (s : Receiver p) (xs : List Probe) :
    (run p s (xs.map fun x => .observe (.probe x))).monitor =
      silent p.timing ceiling s.monitor xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (step p s (.observe (.probe x))).next

/-- Service is an explicit sequence of actions on the same receiver. -/
theorem service_agrees (p : Package) (s : Receiver p) (xs : List Probe) (path : Service) :
    (run p s (scheduledInputs xs s.monitor.serial path)).monitor =
      serve p.timing ceiling (silent p.timing ceiling s.monitor xs) path := by
  let prior := run p s (xs.map fun x => .observe (.probe x))
  have serial := (silent_invariant p.timing ceiling s.monitor xs).2.1
  rw [← probes_agree] at serial ⊢
  unfold run scheduledInputs
  rw [List.foldl_append]
  have same : prior.monitor.serial = s.monitor.serial := serial
  rw [← same]
  rfl

/-- A genuine admitted arrival followed by bounded fair service yields the installed reaction. -/
theorem installed_reaction (b : Boundaries) (p actual : Package) (s : Setup) {serial : Nat}
    (r : Receiver p) (ok : install b p actual s serial = some r) (xs : List Input)
    (e : Envelope) (wall : Option Nat) (a : Arrival) (pass : arrivalCheck p e wall = none)
    (valid : reportOK p (run p r xs) a = true) (j : Nat) (finite : p.timing.publication = some j)
    (checks : List Probe) (paths : Service → Prop) (path : Service)
    (contract : ∀ q, paths q → scheduled p.timing p.budget a.recorded j q)
    (selected : paths path)
    (ordered : (silent p.timing ceiling
      (step p (run p r xs) (.offer p.writer e wall a)).next.monitor checks).now ≤ path.check) :
    let after := (step p (run p r xs) (.offer p.writer e wall a)).next
    ∃ done, (run p after (scheduledInputs checks after.monitor.serial path)).monitor.reacted =
      some done ∧ done ≤ a.actual + p.budget.ftti := by
  let state := run p r xs
  let after := (step p state (.offer p.writer e wall a)).next
  have fit := (freedom_from_interference b p actual s r xs (.service 0) ok).reaction
  obtain ⟨origin, _, _, fresh⟩ := arrival_recorded p state e wall a pass valid
  have start : after.monitor.origin = a.recorded := origin
  have timely : after.monitor.origin ≤ a.actual + p.timing.latency := by
    rw [start]
    simp [reportOK] at valid
    exact valid.2.2.2
  rw [← start] at contract
  dsimp only
  rw [service_agrees]
  exact silence_progress p.timing p.budget ceiling j a.actual after.monitor checks paths
    path finite fit timely fresh contract selected ordered

/-- Checked provider and versioned contract belong to this installed package. -/
theorem installed_clock (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat} (r : Receiver p) (ok : install b p actual s serial = some r) :
    s.check = ⟨p.provider, .package p.id p.revision, true⟩ := by
  obtain ⟨_, _, _, qualifiedSetup, clear, _⟩ := installed_evidence _ _ _ _ _ ok
  rw [(entry_clock s clear).2]
  simp [qualified] at qualifiedSetup
  grind

/-- Installation via either `install` or `installChecked` entails that `p.context` is a runnable
context of `p.route` and is covered (together with every runnable context and used part of
`p.route`) by a revision-bound compatibility statement from the uniquely resolved validated
releaser of `Source.package p.id p.revision` (`req~ssr-package-compatibility-contexts~1`,
`req~ssr-guarantee-when-established-context~1`). -/
theorem installed_context_covered (b : Boundaries) (p actual : Package) (s : Setup)
    {serial : Nat} (r : Receiver p)
    (ok : install b p actual s serial = some r ∨
      installChecked b p actual s serial = .ok r) :
    p.context ∈ p.route.contexts ∧
    ∃ row c,
      resolvePackage s.evidence p.id p.revision = .unique row ∧
      c ∈ s.evidence.compatRecords ∧
      c.witnesses row (routeParts p.route) (.package p.id p.revision) p.route.contexts = true ∧
      p.context ∈ c.contexts ∧ p.context ∉ row.uncovered := by
  have hInst : install b p actual s serial = some r := by
    rcases ok with h | h
    · exact h
    · rw [← install_checked_to_option, h]; rfl
  obtain ⟨_, _, _, hQual, _, _⟩ := installed_evidence _ _ _ _ _ hInst
  simp only [qualified, Bool.and_eq_true, decide_eq_true_eq] at hQual
  have hCtxMem : p.context ∈ p.route.contexts := by grind
  have hCov : packageCompatCovered s.evidence (.package p.id p.revision) (routeParts p.route)
      p.route.contexts = true := by grind
  unfold packageCompatCovered at hCov
  cases hRes : resolvePackage s.evidence p.id p.revision with
  | missing => simp [hRes] at hCov
  | ambiguous => simp [hRes] at hCov
  | unique row =>
    simp only [hRes, Bool.and_eq_true, List.any_eq_true] at hCov
    obtain ⟨⟨_, _⟩, c, hcMem, hcWit⟩ := hCov
    have hIn : p.context ∈ c.contexts ∧ p.context ∉ row.uncovered := by
      simp only [CompatRecord.witnesses, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hcWit
      exact hcWit.2 p.context hCtxMem
    exact ⟨hCtxMem, row, c, rfl, hcMem, hcWit, hIn.1, hIn.2⟩

/-- Reinstallation checks quiescence and changes the serial independently of the sender. -/
theorem reinstall_fresh (b : Boundaries) (p actual : Package) (s : Setup)
    (prior next : Receiver p) (ok : reinstall b p actual s prior = some next) :
    prior.binding.sample = none ∧ (∀ i < p.slots, (prior.cells i).stage = .free) ∧
    next.instanceId = prior.instanceId + 1 := by
  unfold reinstall at ok
  split at ok
  next quiescent =>
    obtain ⟨_, _, _, _, _, rfl⟩ := installed_evidence _ _ _ _ _ ok
    simp at quiescent
    exact ⟨quiescent.1, quiescent.2, rfl⟩
  · contradiction

/-- Even equal generation, slot and partition cannot authorize a different installation. -/
theorem foreign_token (p : Package) (s : Receiver p) (t : Token)
    (foreign : t.pool.instanceId ≠ s.instanceId) (outcome : Outcome) :
    (step p s (.submit t)).status = some .rejected ∧
    (step p s (.forget t)).status = some .rejected ∧
    (step p s (.complete t outcome)).status = some .rejected ∧
    (step p s (.submit t)).next.cells = s.cells := by
  have mismatch : token (poolId p s.instanceId) t.index (s.cells t.index) ≠ t := by
    intro eq
    exact foreign (congrArg (fun u : Token => u.pool.instanceId) eq).symm
  by_cases slot : t.index < p.slots
  · simp [step, planStep, commit, applyUpdate, updatePool, slot, stepCell, mismatch]
    funext j
    split <;> simp_all
  · simp [step, planStep, commit, applyUpdate, updatePool, slot]

/-- Only an explicit service action can initiate destruction in the matching cell. -/
theorem dispatch_source (p : Package) (s : Receiver p) (x : Input) (j : Nat)
    (requested : (planStep p s x).update = some (j, .dispatch)) : x = .service j := by
  cases x with
  | offer writer e wall a =>
    dsimp only [planStep, offerPlan] at requested
    repeat split at requested <;> try contradiction
  | take i wall busy =>
    dsimp only [planStep, takePlan] at requested
    split at requested
    · contradiction
    · cases hq : s.binding.queued with
      | none => simp [hq] at requested
      | some q =>
        cases q <;> simp only [hq] at requested <;> split at requested <;> simp at requested
  | received i t wall busy =>
    dsimp only [planStep, takePlan] at requested
    split at requested
    · contradiction
    · cases hq : s.binding.queued with
      | none => simp [hq] at requested
      | some q =>
        cases q <;> simp only [hq] at requested <;> split at requested <;> simp at requested
  | _ => simp_all [planStep]

/-- A pending submission persists through all competing operations before its first service. -/
theorem pending_preserved (p : Package) (s : Receiver p) (j : Nat) (xs : List Input)
    (pending : (s.cells j).stage = .pending) (waiting : Input.service j ∉ xs) :
    (run p s xs).cells j = s.cells j := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp at waiting
    have keep : (step p s x).next.cells j = s.cells j := by
      change (applyUpdate p s (planStep p s x).update).1 j = _
      cases op : (planStep p s x).update with
      | none => rfl
      | some pair =>
        obtain ⟨i, cmd⟩ := pair
        by_cases same : j = i
        · subst i
          have different : cmd ≠ .dispatch := by
            intro eq
            subst cmd
            exact waiting.1 (dispatch_source _ _ _ _ op).symm
          by_cases slot : j < p.slots
          · cases cmd <;> simp_all [applyUpdate, updatePool, stepCell]
          · simp [applyUpdate, updatePool, slot]
        · exact unrelated_slot _ _ _ _ _ _ same
    exact (ih _ (by rw [keep]; exact pending) waiting.2).trans keep

/-- Weak fairness supplies a finite delay before dispatch. Return still needs physical success. -/
theorem fair_release (p : Package) (s : Receiver p) (j : Nat) (xs : List Input)
    (slot : j < p.slots) (pending : (s.cells j).stage = .pending)
    (beforeFirst : Input.service j ∉ xs) :
    let ticket := token (poolId p s.instanceId) j (s.cells j)
    let after := run p s (xs ++ [.service j, .complete ticket .returned])
    (after.cells j).stage = .free ∧ (after.cells j).physical = (s.cells j).physical + 1 ∧
    (after.cells j).bindingCredits = (s.cells j).bindingCredits + 1 ∧
    (after.cells j).elementCredits = (s.cells j).elementCredits + 1 := by
  have kept := pending_preserved _ _ _ _ pending beforeFirst
  have serial : (run p s xs).instanceId = s.instanceId := by
    clear pending beforeFirst kept
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => exact ih (step p s x).next
  have result := normal_completion (poolId p (run p s xs).instanceId) p.slots j
    (run p s xs).cells slot (by rw [kept]; exact pending)
  dsimp only [run]
  rw [List.foldl_append]
  unfold run at serial kept
  rw [← serial, ← kept]
  exact result.2

end UPProtocol.Safety
