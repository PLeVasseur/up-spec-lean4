import UPProtocol.Spec.Platform.Dma

/-! # Device exclusion and completion -/
namespace UPProtocol.Platform

/-- Unknown cache geometry refuses a noncoherent plan. -/
theorem unknown_cache (p : DmaPlan) (hc : p.coherent = false)
    (hm : p.target.cacheLineBytes = none) : p.ready = false := by
  simp [DmaPlan.ready, hc, hm]

/-- No amount of maintenance authorizes a premature CPU read. -/
theorem device_excludes_cpu (p : DmaPlan) (xs : List (OrderScope × OrderEvent)) :
    dmaStep p .deviceOwned (.expose xs) = none := by rfl

/-- Only a confirmed predecessor may expose a device buffer. -/
theorem visible_after_completion (p : DmaPlan) (s : DmaPhase) (a : DmaAction)
    (h : dmaStep p s a = some .cpuVisible) : s = .completed := by
  cases s <;> cases a <;> simp [dmaStep] at * <;> split at h <;> contradiction

/-- Every ambiguous cut can be quarantined. -/
theorem quarantine (p : DmaPlan) (s : DmaPhase) :
    dmaStep p s .uncertain = some .quarantined := by cases s <;> rfl

/-- An ordinary completion cannot free an ambiguous grant. -/
theorem quarantine_closed (p : DmaPlan) (a : DmaAction) :
    dmaStep p .quarantined a ≠ some .cpuVisible := by cases a <;> simp [dmaStep]

/-- Placement admission is necessary and sufficient to prepare the exclusive buffer. -/
theorem prepare_iff (p : DmaPlan) :
    dmaStep p .cpuExclusive .prepare = some .prepared ↔ p.ready = true := by
  simp [dmaStep]

/-- The only entry to device ownership is an admitted arm with the exact two cleans. -/
theorem arm_covers_both (p : DmaPlan) (s : DmaPhase) (a : DmaAction)
    (nc : p.coherent = false) (h : dmaStep p s a = some .deviceOwned) :
    p.ready = true ∧ s = .prepared ∧
      a = .arm [(p.scope, .clean), (p.ringScope, .clean),
        (p.scope, .dsb), (p.scope, .doorbell)] := by
  cases s <;> cases a <;> simp [dmaStep, mmioDoorbell, nc] at *
  all_goals first | exact ⟨h.1, h.2.2⟩ | split at h <;> contradiction

/-- The cleaned scopes span both physical ranges, including each last byte. -/
theorem arm_ranges (p : DmaPlan) (xs : List (OrderScope × OrderEvent))
    (nc : p.coherent = false) (ok : dmaStep p .prepared (.arm xs) = some .deviceOwned) :
    ∃ n, p.target.cacheLineBytes = some n ∧ lineDisjoint p.data p.ring n ∧
      p.scope.backing = p.data.backing ∧ p.scope.first = p.data.offset / n ∧
      p.scope.last = (p.data.offset + p.data.bytes - 1) / n ∧
      p.ringScope.backing = p.ring.backing ∧ p.ringScope.first = p.ring.offset / n ∧
      p.ringScope.last = (p.ring.offset + p.ring.bytes - 1) / n ∧
      p.scope.attempt.2.2.1 = p.data.generation ∧
      p.ringScope.attempt.2.2.1 = p.ring.generation := by
  have h := (arm_covers_both _ _ _ nc ok).1
  cases lines : p.target.cacheLineBytes with
  | none => simp [DmaPlan.ready, nc, lines] at h
  | some n =>
    simp only [DmaPlan.ready, nc, Bool.false_eq_true, ↓reduceIte, lines,
      Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, _, _, _, apart, b, first, last, gd, gr⟩ := h.2
    refine ⟨n, rfl, apart, b, first, last, rfl, ?_, ?_, gd, gr⟩ <;>
      simp [DmaPlan.ringScope, nc, lines]

/-- Data and descriptors are invalidated before the noncoherent CPU grant. -/
theorem expose_covers_both (p : DmaPlan) (xs : List (OrderScope × OrderEvent))
    (nc : p.coherent = false) (h : dmaStep p .completed (.expose xs) = some .cpuVisible) :
    p.ready = true ∧ xs = [(p.scope, .dsb), (p.scope, .invalidate),
      (p.ringScope, .invalidate), (p.scope, .dsb)] := by
  simp [dmaStep, cpuAcquire, nc] at h
  exact ⟨h.1, h.2.2⟩

/-- Even direct calls cannot complete or expose an inadmissible plan. -/
theorem unready_refused (p : DmaPlan) (xs : List (OrderScope × OrderEvent))
    (h : p.ready = false) :
    dmaStep p .deviceOwned (.complete xs) = none ∧
    dmaStep p .completed (.expose xs) = none := by
  simp [dmaStep, h]

end UPProtocol.Platform
