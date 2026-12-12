import UPProtocol.Spec.Basics.Ledger
import UPProtocol.Thm.Basics.Permits

/-!
# Route-indexed accounting through deferred cleanup

## Main definitions
`initial?` checks the permit. `step` and `run?` share the same indexed book.

## Main theorems
`conserved`, `grant_iff`, `pending_persists`, `no_fallback` and `peer_overlap`.

## up-spec References
basics/resources/heap-classes-and-permits.adoc:48–49,682–781,
basics/resources/heap-allocators-and-cleanup.adoc:385–507, `req~sdk-heap-pending-cleanup-charged~1`,
basics/resources/memory-provider-refusals.adoc:58–238, `req~sdk-owned-frame-provider-failure~1`,
basics/resources/memory-provider-usage.adoc:178–199,267–321, resource-guarantees.adoc:118–238.
-/

namespace UPProtocol.Basics.Heap

variable {s : Scope} {p : Permit}

/-- Local checks pass exactly for fresh in-scope requests that fit every applicable bound. -/
theorem check_iff (b : Book s p) (r : Request) :
    check b r = none ↔ duplicate b r = false ∧ authorized s r ∧
      within s.config (issue b r :: b.held) := by
  simp [check, within, Option.any_eq_true, Option.all_eq_true]
  grind

/-- A grant is possible exactly when local checks pass and the provider supplies the unit. -/
theorem grant_iff (b : Book s p) (r : Request) (d : Option UCode) :
    (step b (.reserve r d)).2 = .granted (issue b r) ↔
      duplicate b r = false ∧ authorized s r ∧ within s.config (issue b r :: b.held) ∧
        d = none := by
  have h := check_iff b r
  cases hc : check b r <;> cases d <;> simp [step, hc] <;> grind

/-- The public grant binds the exact actor, route, operation, provider and domain. -/
theorem authorized_grant (b : Book s p) (r : Request) (d : Option UCode) (t : Ticket)
    (h : (step b (.reserve r d)).2 = .granted t) :
    p.scope = s ∧ r.path ∈ p.scope.paths ∧ t.scope = s ∧ t.permit = p.name ∧ t.request = r := by
  have hp := (exact_identity s p b.license).1
  cases hc : check b r <;> cases d <;> simp [step, hc] at h
  subst t
  have path := (check_iff b r).mp hc
  simp [authorized] at path
  simp [hp, issue, path]

/-- Removing a charge cannot increase peak, live or optional transition usage. -/
theorem remove_bounded (c : Configuration) (xs : List Ticket) (t : Ticket) (h : within c xs) :
    within c (without t xs) := by
  have sub : (without t xs).Sublist xs := List.filter_sublist
  obtain ⟨peak, active, transitions⟩ := h
  refine ⟨Nat.le_trans sub.length_le peak, Nat.le_trans (sub.filter live).length_le active, ?_⟩
  simp only [Option.all_eq_true, decide_eq_true_eq] at *
  exact fun n hn => Nat.le_trans (sub.filter (fun a => !live a)).length_le (transitions n hn)

/-- Every permitted interleaving, including failed attempts and late completion, respects caps. -/
theorem step_bounded (b : Book s p) (e : Event) (h : within s.config b.held) :
    within s.config (step b e).1.held := by
  cases e with
  | reserve r d =>
    cases hc : check b r <;> cases d <;> simp [step, hc] <;> try exact h
    exact ((check_iff b r).mp hc).2.2
  | defer t => simp only [step]; split <;> exact h
  | finish t | release t =>
    simp only [step]
    split
    · exact remove_bounded _ _ _ h
    · exact h

/-- Every successful public run is charged to its matching permit and actual finite bounds. -/
theorem conserved (events : List Event) (b : Book s p) (h : run? s p events = some b) :
    p.scope = s ∧ within s.config b.held := by
  refine ⟨(exact_identity s p b.license).1, ?_⟩
  have extend (xs : List Event) (l : Book s p) (inv : within s.config l.held) :
      within s.config (xs.foldl (fun a e => (step a e).1) l).held := by
    induction xs generalizing l with
    | nil => exact inv
    | cons e _ ih => exact ih _ (step_bounded l e inv)
  unfold run? initial? at h
  split at h
  · simp only [Option.map_some, Option.some.injEq] at h
    subst b
    apply extend
    simp [within, activeCount, overlap]
  · contradiction

/-- Every trace for the worked peer configuration limits reconnects independently of peak. -/
theorem peer_overlap (events : List Event) (b : Book s p) (h : run? s p events = some b)
    (cfg : s.config = peers) :
    activeCount b.held ≤ 8 ∧ overlap b.held ≤ 2 ∧ b.held.length * 128 ≤ 1280 := by
  have bounds := (conserved events b h).2
  simp [within, cfg, peers, Configuration.limit, Option.all] at bounds
  omega

/-- Local identity violations win even when all peak units are taken. -/
theorem duplicate_first (b : Book s p) (r : Request) (d : Option UCode) (h : duplicate b r) :
    step b (.reserve r d) = (b, .refused .duplicate) := by simp [step, check, h]

/-- A fresh eligible request cannot exceed the peak. -/
theorem peak_full (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (auth : authorized s r) (full : s.config.limit ≤ b.held.length) :
    step b (.reserve r none) = (b, .refused .peak) := by
  simp [step, check, fresh, auth, Nat.lt_succ_of_le full]

/-- Live exhaustion is distinct from peak exhaustion, even with spare transient units. -/
theorem live_full (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (auth : authorized s r) (space : b.held.length < s.config.limit)
    (full : s.config.active < activeCount (issue b r :: b.held)) :
    step b (.reserve r none) = (b, .refused .liveLimit) := by
  simp [step, check, fresh, auth, Nat.not_lt.mpr space, full]

/-- A provider denial ends this operation with the unchanged caller value and entire prior book. -/
theorem no_fallback (b : Book s p) (r : Request) (c : UCode) (h : check b r = none) :
    step b (.reserve r (some c)) = (b, .refused (.provider r c)) := by simp [step, h]

/-- Successful deferral adds a pending record while preserving all charges. -/
theorem deferred_charged (b : Book s p) (t : Ticket) (held : t ∈ b.held) (new : t ∉ b.pending) :
    let after := (step b (.defer t)).1
    t ∈ after.pending ∧ t ∈ after.held ∧ (step after (.defer t)).2 = .refused .invalidTicket := by
  simp [step, held, new]

/-- No event other than matching completion can discharge a pending charge. -/
theorem pending_persists (b : Book s p) (t : Ticket) (e : Event) (pending : t ∈ b.pending)
    (held : t ∈ b.held) (other : e ≠ .finish t) :
    t ∈ (step b e).1.pending ∧ t ∈ (step b e).1.held := by
  cases e <;> simp only [step] <;> split <;>
    simp [without, pending, held] <;> grind

/-- A completion for an earlier generation cannot touch a new charge of the same object. -/
theorem stale_finish (b : Book s p) (old : Ticket)
    (h : ∀ t ∈ b.pending, old.generation ≠ t.generation) :
    step b (.finish old) = (b, .refused .invalidTicket) := by
  have gone : old ∉ b.pending := fun mem => h old mem rfl
  simp [step, gone]

/-- Updates for one route leave every other ledger and its held bytes intact. -/
theorem other_route (scopes : Nat → Scope) (permits : Nat → Permit)
    (books : (i : Nat) → Book (scopes i) (permits i)) (route i : Nat) (e : Event)
    (ne : i ≠ route) : dispatch scopes permits books route e i = books i := by
  simp [dispatch, ne]

/-- No finite sequence of unrelated work can make a pending charge disappear. -/
theorem pending_trace (b : Book s p) (t : Ticket) (es : List Event) (pending : t ∈ b.pending)
    (held : t ∈ b.held) (unmatched : Event.finish t ∉ es) :
    let after := es.foldl (fun l e => (step l e).1) b
    t ∈ after.pending ∧ t ∈ after.held := by
  induction es generalizing b with
  | nil => exact ⟨pending, held⟩
  | cons e rest ih =>
    simp only [List.mem_cons, not_or] at unmatched
    obtain ⟨stillPending, stillHeld⟩ :=
      pending_persists b t e pending held (Ne.symm unmatched.1)
    exact ih _ stillPending stillHeld unmatched.2

/-- Every held generation is older than the next grant, including pending work. -/
theorem generation_step (b : Book s p) (e : Event)
    (inv : ∀ t ∈ b.held, t.generation < b.next) :
    ∀ t ∈ (step b e).1.held, t.generation < (step b e).1.next := by
  cases e <;> simp only [step] <;> split <;> simp [without, issue] <;> grind

/-- Completion retires this generation. Its ticket no longer authorizes a second finish. -/
theorem finish_once (b : Book s p) (t : Ticket) (pending : t ∈ b.pending) :
    let after := (step b (.finish t)).1
    t ∉ after.held ∧ t ∉ after.pending ∧
      (step after (.finish t)).2 = .refused .invalidTicket := by
  simp [step, pending, without]

end UPProtocol.Basics.Heap
