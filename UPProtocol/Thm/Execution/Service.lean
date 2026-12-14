import UPProtocol.Thm.Execution.Subscription

/-!
# Conditional retry service for indefinite demand

The scheduler advances strictly past the head command's deadline, runs its timer,
queues the work and grants a retry turn. No reply or cancellation intervenes.

## up-spec References
* up-l3/usubscription/v3/README.adoc:681-704
* up-l3/usubscription/v4/reset-objects-and-sequences.adoc:152-218
-/

namespace UPProtocol.Execution.Subscription

/-- A live head command whose business need persists in the absence of other actions. -/
def continuing (s : State) : Prop :=
  (∀ h ∈ s.holders, h.options.expiry = none) ∧
    ∃ c cs, s.calls = c :: cs ∧ c.phase = .live ∧ c.episode = s.episode ∧
      (if c.kind = .start then s.holders ≠ [] else s.holders = [])

/-- Scheduled service includes the clock, timeout recognition, queue and dispatch. -/
def roundEvents (s : State) : List Event :=
  match s.calls with
  | [] => []
  | c :: _ => [.tick (c.due + 1), .timer c.id, .queue c.id, .retry c.id]

private theorem keep (s : State) (n : Nat) (h : ∀ x ∈ s.holders, x.options.expiry = none) :
    s.holders.filter (alive n ·.options) = s.holders := by
  apply List.filter_eq_self.mpr
  intro x mem
  simp [alive, h x mem]

private theorem issue_again (p : Policy) (ok : p.endpointsValid) (s : State) (k : Kind)
    (o : Options) (holders : ∀ h ∈ s.holders, h.options.expiry = none)
    (needed : if k = .start then s.holders ≠ [] else s.holders = []) :
    (issue p s k o).next = s.next + 1 ∧ continuing (issue p s k o) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (encode_total p ok ⟨s.next, s.episode, k, s.now + p.timeout, o, .live, s.seq⟩)
  cases k <;> simp [issue, hr, continuing, persist] at needed ⊢ <;> simp [needed]
  exact holders

/-- A serviced timeout sends exactly one replacement and establishes the same premise anew. -/
theorem next_attempt (p : Policy) (ok : p.endpointsValid) (s : State) (due : continuing s) :
    let t := (roundEvents s).foldl (step p) s
    t.next = s.next + 1 ∧ continuing t := by
  obtain ⟨lease, c, cs, head, live, ep, needed⟩ := due
  have late : c.due < max (c.due + 1) s.now := by omega
  cases k : c.kind <;> simp [k] at needed
  · have hne : s.holders.isEmpty = false := by cases hh : s.holders <;> simp_all
    simp [roundEvents, head, step, advance, keep s _ lease, hne, retire, persist, live, k,
      timeout, late, retry, required, ep]
    exact issue_again p ok _ .start _ lease needed
  · simp [roundEvents, head, step, advance, retire, persist, live, k,
      needed, timeout, late, retry, required, ep]
    exact issue_again p ok _ .stop _ (by simp) rfl

/-- Generate an ordinary input trace, recomputing the selected attempt after each round. -/
def schedule (p : Policy) : Nat → State → List Event
  | 0, _ => []
  | n + 1, s =>
    let es := roundEvents s
    es ++ schedule p n (es.foldl (step p) s)

/-- No fixed retry cap under persistent need and the specified service assumption. -/
theorem scheduled_attempts (p : Policy) (ok : p.endpointsValid) (s : State) (n : Nat)
    (due : continuing s) :
    ((schedule p n s).foldl (step p) s).next = s.next + n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨sent, again⟩ := next_attempt p ok s due
    rw [schedule, List.foldl_append, ih _ again, sent]
    omega

/-- Any number of read-only turns can instead leave a due retry waiting. -/
theorem idle_reads (p : Policy) (s : State) (n id : Nat) (due : retryDue s id) :
    let t := (List.replicate n Event.fetch).foldl (step p) s
    t.next = s.next ∧ retryDue t id := by
  induction n generalizing s with
  | zero => exact ⟨rfl, due⟩
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih (step p s .fetch) due

/-- Both start and stop premises arise from real directory traces. -/
theorem service_reachable :
    continuing (run {} [.join 1 {}]) ∧
    continuing (run {} [.join 1 {}, .leave 1]) := by
  constructor
  · refine ⟨by decide, ⟨0, 1, .start, 300000, {}, .live, 0⟩, [], ?_, rfl, ?_, ?_⟩ <;> decide
  · refine ⟨by decide, ⟨1, 1, .stop, 300000, {}, .live, 1⟩, [], ?_, rfl, ?_, ?_⟩ <;> decide

end UPProtocol.Execution.Subscription
