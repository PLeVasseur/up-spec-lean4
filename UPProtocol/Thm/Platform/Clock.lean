import UPProtocol.Spec.Platform.Clock

/-! # Failure, rollback and equality laws -/
namespace UPProtocol.Platform

/-- A usable scalar belongs to this provider and to its current incarnation. -/
theorem sampled (d : ClockDomain) (c : ClockSource) (r : Reading) (n : Nat)
    (h : sample? d c r = some n) :
    r.domain = d ∧ r.source = c.source ∧ r.generation = c.generation ∧
      r.value = some n ∧ n ≤ c.maxReading := by
  unfold sample? at h
  split at h
  · next ok =>
      refine ⟨ok.1, ok.2.1, ok.2.2.1, ?_⟩
      cases hv : r.value with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, Option.bind_some] at h
        split at h <;> simp_all
  · contradiction

/-- A missing wall sample cannot satisfy a positive TTL. -/
theorem unreadable_ttl (c : ClockSource) (r : Reading) (created ttl : Nat)
    (h : r.value = none) (pos : 0 < ttl) : ttlAdmitted c r created ttl = false := by
  simp [ttlAdmitted, sample?, h, Nat.ne_of_gt pos]

/-- The exact expiry instant still passes strict-past comparison. -/
theorem ttl_tie (c : ClockSource) (r : Reading) (created ttl : Nat)
    (h : sample? .unixMs c r = some (created + ttl)) :
    ttlAdmitted c r created ttl = true := by simp [ttlAdmitted, h]

/-- Refusal does not advance the subscription service time. -/
theorem service_failed (s : ServiceClock) (c : ClockSource) (r : Reading)
    (h : sample? .unixMs c r = none) :
    serviceTime s c r = (⟨s.now, s.failures + 1⟩, none) := by simp [serviceTime, h]

/-- Setup cannot bypass the existing backend gate. -/
theorem wait_backend (s : Safety.WaitSetup) (c : ClockSource) (d : ClockDomain)
    (n k : Nat) (h : Safety.admitWait s (n + k) = none) : openWait s c d n k = none := by
  simp [openWait, h]

/-- Fresh admission binds the complete source, deadline and starting sample. -/
theorem wait_admitted (s : Safety.WaitSetup) (c : ClockSource) (d : ClockDomain)
    (now duration : Nat) (w : AdmittedWait) (h : openWait s c d now duration = some w) :
    w.admitted = c ∧ w.loop.deadline = now + duration ∧ w.loop.clock.held = some now := by
  unfold openWait at h
  split at h
  · simp [Safety.admitWait] at h
    rw [← h.2]
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

/-- A failed read always preserves the entire deadline clock, even on a provider change. -/
theorem recheck_failed (w : AdmittedWait) (current : ClockSource)
    (r : Reading) (ready : Bool) (h : r.value = none) :
    (recheck w current r ready).2 = .clockFail ∧
    (recheck w current r ready).1.loop.clock = w.loop.clock := by
  simp [recheck, sample?, h, Safety.stepWait, Safety.WaitLoop.normalize,
    Safety.WaitEvent.reading, Safety.DeadlineClock.observe]

/-- No new generation, scale or range can supply a tick for an already admitted wait. -/
theorem wait_drift (w : AdmittedWait) (current : ClockSource)
    (r : Reading) (ready : Bool) (h : w.admitted ≠ current) :
    (recheck w current r ready).2 = .clockFail ∧
    (recheck w current r ready).1.loop = Safety.stepWait w.loop .clockFail := by
  simp [recheck, h]

/-- No step, including a failed observation, replaces the admitted descriptor. -/
theorem recheck_preserves (w : AdmittedWait) (current : ClockSource)
    (r : Reading) (ready : Bool) :
    (recheck w current r ready).1.admitted = w.admitted := by rfl

/-- After any prefix of rechecks, drift expires every still-active call with its clock intact. -/
theorem drift_after_open (s : Safety.WaitSetup) (c : ClockSource) (d : ClockDomain)
    (now duration : Nat) (w : AdmittedWait) (h : openWait s c d now duration = some w)
    (xs : List (ClockSource × Reading × Bool)) (current : ClockSource)
    (r : Reading) (ready : Bool) (changed : c ≠ current) :
    let v := xs.foldl (fun a x => (recheck a x.1 x.2.1 x.2.2).1) w
    let out := recheck v current r ready
    out.2 = .clockFail ∧ out.1.loop.clock = v.loop.clock ∧
      ((∀ result, v.loop.stage ≠ .done result) → out.1.loop.stage = .done .expired) := by
  have keep (a : AdmittedWait) (ys : List (ClockSource × Reading × Bool)) :
      (ys.foldl (fun b x => (recheck b x.1 x.2.1 x.2.2).1) a).admitted = a.admitted := by
    induction ys generalizing a with
    | nil => rfl
    | cons x rest ih => rw [List.foldl_cons, ih, recheck_preserves]
  let v := xs.foldl (fun a x => (recheck a x.1 x.2.1 x.2.2).1) w
  have ne : v.admitted ≠ current := by
    unfold v
    rw [keep, (wait_admitted _ _ _ _ _ _ h).1]
    exact changed
  obtain ⟨fail, step⟩ := wait_drift v current r ready ne
  refine ⟨fail, ?_, ?_⟩
  · change (recheck v current r ready).1.loop.clock = v.loop.clock
    rw [step]
    cases hs : v.loop.stage <;>
      simp [Safety.stepWait, Safety.WaitLoop.normalize, Safety.WaitEvent.reading,
        Safety.admittedDecision, hs, Safety.DeadlineClock.observe]
  · intro active
    change (recheck v current r ready).1.loop.stage = .done .expired
    rw [step]
    change ∀ result, v.loop.stage ≠ .done result at active
    cases hs : v.loop.stage <;>
      simp [Safety.stepWait, Safety.WaitLoop.normalize, Safety.WaitEvent.reading,
        Safety.decideWait, Safety.stepTimeOnly, hs] at active ⊢

/-- Neither elapsed-time rollback nor metadata drift can erase the held sample. -/
theorem rollback_held (w : AdmittedWait) (current : ClockSource) (r : Reading)
    (held n : Nat) (ready : Bool)
    (clock : w.loop.clock = ⟨w.admitted.source, .monotonic, some held⟩)
    (h : sample? w.domain current r = some n) (back : n < held) :
    (recheck w current r ready).2 = .clockFail ∧
    (recheck w current r ready).1.loop.clock = w.loop.clock := by
  simp [recheck, clock, h, Safety.DeadlineClock.rollback, back, Safety.stepWait,
    Safety.WaitLoop.normalize, Safety.WaitEvent.reading, Safety.DeadlineClock.observe]

/-- The clock cannot go backwards when aging subscriptions and checking the stop condition. -/
theorem service_held (s : ServiceClock) (c : ClockSource) (r : Reading) (n : Nat)
    (h : sample? .unixMs c r = some n) :
    serviceTime s c r = (⟨max s.now n, s.failures⟩, some (max s.now n)) := by
  simp [serviceTime, h]

theorem wait_domain (s : Safety.WaitSetup) (c : ClockSource) (d : ClockDomain)
    (n k : Nat) (w : AdmittedWait) (h : openWait s c d n k = some w) :
    w.domain = d := by
  unfold openWait at h
  split at h
  · simp [Safety.admitWait] at h
    rw [← h.2]
  · contradiction

theorem reject_wait_substitution (w : AdmittedWait) (c : ClockSource) (r : Reading)
    (ready : Bool) (diff : r.domain ≠ w.domain) : (recheck w c r ready).2 = .clockFail := by
  simp [recheck, sample?, diff]

end UPProtocol.Platform
