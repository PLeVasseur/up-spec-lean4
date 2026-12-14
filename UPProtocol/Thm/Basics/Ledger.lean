import UPProtocol.Spec.Basics.Ledger
import UPProtocol.Thm.Basics.Permits

/-!
# Route-indexed accounting through deferred cleanup

## Main definitions
`initial?` checks the permit. `step` and `run?` share the same indexed book.

## Main theorems
`conserved`, `grant_iff`, `pending_persists`, `no_fallback` and `peer_overlap`.
`run_issued`, `hold_provenance`, `operate_in_unissued` and `operate_in_release`.

## up-spec References
basics/resources/heap-allocators-and-cleanup.adoc, `req~sdk-heap-pending-cleanup-charged~1`,
basics/resources/memory-providers.adoc:81–238, `req~sdk-owned-frame-provider-no-fallback~1`,
basics/resources/memory-provider-refusals.adoc:30–238, `req~sdk-owned-frame-provider-failure~1`,
basics/resources/memory-provider-usage.adoc:275–305,633–699,
`req~sdk-owned-frame-provider-calls-supported~1`, `req~sdk-owned-frame-provider-resize-replaces~1`.
-/

namespace UPProtocol.Basics.Heap

variable {s : Scope} {p : Permit}

/-- Local checks pass exactly for fresh in-scope requests that fit every applicable bound. -/
theorem check_iff (b : Book s p) (r : Request) :
    check b r = none ↔ duplicate b r = false ∧ b.operations.closed r = false ∧
      authorized s r ∧ callable r ∧
      within s.config (issue b r :: b.held) := by
  simp [check, within, Option.any_eq_true, Option.all_eq_true]
  grind

/-- A grant is possible exactly when local checks pass and the provider supplies the unit. -/
theorem grant_iff (b : Book s p) (r : Request) (d : Option RefusalCode) :
    (step b (.reserve r d)).2 = .granted (issue b r) ↔
      duplicate b r = false ∧ b.operations.closed r = false ∧
      authorized s r ∧ callable r ∧ within s.config (issue b r :: b.held) ∧
        d = none := by
  have h := check_iff b r
  cases hc : check b r <;> cases d <;> simp [step, hc] <;> grind

/-- The public grant binds the exact actor, route, operation, provider and domain. -/
theorem authorized_grant (b : Book s p) (r : Request) (d : Option RefusalCode) (t : Ticket)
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
    exact ((check_iff b r).mp hc).2.2.2.2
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
theorem duplicate_first (b : Book s p) (r : Request) (d : Option RefusalCode) (h : duplicate b r) :
    step b (.reserve r d) = (b, .refused .duplicate) := by simp [step, check, h]

/-- A fresh eligible request cannot exceed the peak. -/
theorem peak_full (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (openOp : b.operations.closed r = false) (auth : authorized s r) (legal : callable r)
    (full : s.config.limit ≤ b.held.length) :
    step b (.reserve r none) = (b, .refused .peak) := by
  simp [step, check, fresh, openOp, auth, legal, Nat.lt_succ_of_le full]

/-- Live exhaustion is distinct from peak exhaustion, even with spare transient units. -/
theorem live_full (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (openOp : b.operations.closed r = false) (auth : authorized s r) (legal : callable r)
    (space : b.held.length < s.config.limit)
    (full : s.config.active < activeCount (issue b r :: b.held)) :
    step b (.reserve r none) = (b, .refused .liveLimit) := by
  simp [step, check, fresh, openOp, auth, legal, Nat.not_lt.mpr space, full]

/-- An actual denial returns the original request and preserves all charge state. -/
theorem denial_preserves (b : Book s p) (r : Request) (c : RefusalCode) (h : check b r = none) :
    let (after, result) := step b (.reserve r (some c))
    result = .refused (.provider r c) ∧ after.held = b.held ∧ after.pending = b.pending ∧
    after.next = b.next ∧ (r, c) ∈ after.operations.refused := by
  simp [step, h, deny]

/-- Old denials, including the selected allocator and domain, survive every event. -/
theorem denial_persists (b : Book s p) (r : Request) (c : RefusalCode) (e : Event)
    (record : (r, c) ∈ b.operations.refused) :
    (r, c) ∈ (step b e).1.operations.refused := by
  cases e <;> simp only [step] <;> split <;> simp [deny, record]

/-- No finite suffix can reopen a denied operation, even with a different provider or domain. -/
theorem no_fallback (b : Book s p) (r q : Request) (c : RefusalCode) (es : List Event)
    (h : check b r = none) (same : q.operation = r.operation) (d : Option RefusalCode) :
    let first := (step b (.reserve r (some c))).1
    let after := es.foldl (fun l e => (step l e).1) first
    (r, c) ∈ after.operations.refused ∧
      step after (.reserve q d) =
        (after, .refused (if duplicate after q then .duplicate else .closed)) := by
  have keep (l : Book s p) (mem : (r, c) ∈ l.operations.refused) :
      (r, c) ∈ (es.foldl (fun k e => (step k e).1) l).operations.refused := by
    induction es generalizing l with
    | nil => exact mem
    | cons e _ ih => exact ih _ (denial_persists l r c e mem)
  let first := (step b (.reserve r (some c))).1
  let after := es.foldl (fun l e => (step l e).1) first
  have persist : (r, c) ∈ after.operations.refused :=
    keep first (denial_preserves b r c h).2.2.2.2
  have closed : after.operations.closed q := by
    apply Bool.or_eq_true_iff.mpr
    exact Or.inl (List.any_eq_true.mpr ⟨(r, c), persist, by simp [same]⟩)
  refine ⟨persist, ?_⟩
  change step after (.reserve q d) =
    (after, .refused (if duplicate after q then .duplicate else .closed))
  cases dup : duplicate after q <;> simp [step, check, dup, closed]

/-- A grant implies a stated context, positive call evidence and the selected provider pair. -/
theorem supported_grant (b : Book s p) (r : Request) (d : Option RefusalCode) (t : Ticket)
    (h : (step b (.reserve r d)).2 = .granted t) :
    (∃ contexts, r.path.policy.contexts = some contexts ∧ r.call.context ∈ contexts) ∧
    r.call.conditionsSupported ∧ r.call.prechecked ∧
    r.call.selected = (r.path.allocator, r.path.domain) := by
  cases hc : check b r <;> cases d <;> simp [step, hc] at h
  have pass := (check_iff b r).mp hc
  simp [authorized, callable, Option.any_eq_true] at pass
  grind

/-- A local context failure cannot be attributed to a provider or consume the request. -/
theorem local_refusal (b : Book s p) (r : Request) (d : Option RefusalCode)
    (fresh : duplicate b r = false) (openOp : b.operations.closed r = false)
    (listed : authorized s r) (illegal : callable r = false) :
    step b (.reserve r d) = (b, .refused .precheck) := by
  simp [step, check, fresh, openOp, listed, illegal]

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
    simp [without, pending, held, deny] <;> grind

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
  cases e <;> simp only [step] <;> split <;> simp [without, issue, deny] <;> grind

/-- Completion retires this generation. Its ticket no longer authorizes a second finish. -/
theorem finish_once (b : Book s p) (t : Ticket) (pending : t ∈ b.pending) :
    let after := (step b (.finish t)).1
    t ∉ after.held ∧ t ∉ after.pending ∧
      (step after (.finish t)).2 = .refused .invalidTicket := by
  simp [step, pending, without]

/-- A refused resize or release preserves the caller's access, charge and contents. -/
theorem refused_hold (h : Hold) (a : Attempt) (d : RefusalCode) (ok : mayCall h a) :
    let next := (operate h a (some d)).1
    next.ticket = h.ticket ∧ next.size = h.size ∧ current next h.owner h.revision ∧
      mayCall next a = false := by
  have live : h.released = false := by simp [mayCall, current] at ok; grind
  simp [operate, ok, current, live]
  simp [mayCall]

/-- A move invalidates the old handle and carries the same charge into the new revision. -/
theorem resize_moves (h : Hold) (a : Attempt) (n : Nat) (resize : a.action = .resize n true)
    (ok : mayCall h a) :
    let next := (operate h a none).1
    next.ticket = h.ticket ∧ next.size = n ∧ current next h.owner h.revision = false ∧
      current next h.owner (h.revision + 1) := by
  have live : h.released = false := by simp [mayCall, current] at ok; grind
  simp [operate, ok, resize, current, live]

/-- One completed release closes the hold against every caller and subsequent action. -/
theorem release_terminal (h : Hold) (a b : Attempt) (release : a.action = .release)
    (ok : mayCall h a) (d : Option RefusalCode) :
    let next := (operate h a none).1
    operate next b d = (next, some .precheck) := by
  simp only [operate, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, release]
  simp [mayCall, current]

/-- Every held charge was issued by this book for its scope, permit and a granted request. -/
def Issued (b : Book s p) : Prop :=
  ∀ t ∈ b.held, t.scope = s ∧ t.permit = p.name ∧ t.request ∈ b.operations.granted

/-- Lifecycle events keep the grant history and only shrink or keep the held charges. -/
private theorem lifecycle_step (b : Book s p) (e : Event) (life : ∀ r d, e ≠ .reserve r d) :
    (step b e).1.operations = b.operations ∧ ∀ t ∈ (step b e).1.held, t ∈ b.held := by
  cases e with
  | reserve r d => exact absurd rfl (life r d)
  | defer t' => simp only [step]; split <;> simp
  | finish t' =>
    simp only [step]; split <;> simp [without]
    all_goals intro _ h _; exact h
  | release t' =>
    simp only [step]; split <;> simp [without]
    all_goals intro _ h _; exact h

/-- Every event preserves issuance provenance of held charges. -/
theorem issued_step (b : Book s p) (e : Event) (h : Issued b) : Issued (step b e).1 := by
  intro t mem
  cases e with
  | reserve r denial =>
    simp only [step] at mem ⊢
    split at mem
    · exact h t mem
    · simp only [deny]
      obtain ⟨a, b', c⟩ := h t mem
      exact ⟨a, b', c⟩
    · rcases List.mem_cons.mp mem with eq | old
      · subst eq; exact ⟨rfl, rfl, List.mem_cons_self⟩
      · obtain ⟨a, b', c⟩ := h t old
        exact ⟨a, b', List.mem_cons_of_mem _ c⟩
  | defer t' =>
    obtain ⟨ops, sub⟩ := lifecycle_step b (.defer t') (by intro _ _ h; cases h)
    rw [ops]; exact h t (sub t mem)
  | finish t' =>
    obtain ⟨ops, sub⟩ := lifecycle_step b (.finish t') (by intro _ _ h; cases h)
    rw [ops]; exact h t (sub t mem)
  | release t' =>
    obtain ⟨ops, sub⟩ := lifecycle_step b (.release t') (by intro _ _ h; cases h)
    rw [ops]; exact h t (sub t mem)

/-- In any checked run, the book is licensed and every held charge comes from one of
its own successful grants, never from a denial or an unlicensable scope. -/
theorem run_issued (scope : Scope) (permit : Permit) (es : List Event) (b : Book scope permit)
    (ok : run? scope permit es = some b) : matchesScope scope permit ∧ Issued b := by
  refine ⟨b.license, ?_⟩
  simp only [run?] at ok
  obtain ⟨b0, init, rfl⟩ := Option.map_eq_some_iff.mp ok
  have start : Issued b0 := by
    unfold initial? at init
    split at init
    · cases init; intro t mem; cases mem
    · cases init
  clear ok init
  induction es generalizing b0 with
  | nil => exact start
  | cons e es ih => exact ih _ (issued_step _ _ start)

/-- A hold constructed through the book carries a live, undeferred charge. -/
theorem hold_provenance (b : Book s p) (owner : Nat) (t : Ticket) (h : Hold)
    (ok : b.hold? owner t = some h) : h.ticket = t ∧ t ∈ b.held ∧ t ∉ b.pending := by
  unfold Book.hold? at ok
  split at ok
  · rename_i live
    refine ⟨?_, live⟩
    split at ok
    · rename_i x hx
      split at ok
      · cases ok
        simpa using List.find?_some hx
      · cases ok
    · cases ok; rfl
  · cases ok

/-- A hold whose charge this book does not hold is refused, changing nothing. -/
theorem operate_in_unissued (b : Book s p) (h : Hold) (a : Attempt) (d : Option RefusalCode)
    (gone : h.ticket ∉ b.held) : operateIn b h a d = (b, h, some .invalidTicket) := by
  simp [operateIn, Book.hold?, gone]

/-- Once the book records a hold, any presented hold for that ticket other than the
current record (a stale revision, a forgotten spent attempt or another owner) is refused,
changing nothing. -/
theorem stale_refused (b : Book s p) (h cur : Hold) (a : Attempt) (d : Option RefusalCode)
    (rec : b.record? h.ticket = some cur) (stale : h ≠ cur) :
    operateIn b h a d = (b, h, some .invalidTicket) := by
  have : b.hold? h.owner h.ticket ≠ some h := by
    unfold Book.hold?
    rw [rec]
    by_cases o : cur.owner = h.owner <;>
      by_cases live : h.ticket ∈ b.held ∧ h.ticket ∉ b.pending <;>
      simp [o, live]
    exact fun e => stale e.symm
  simp [operateIn, this]

/-- Every attempt that changes a hold, including a refused one, is recorded as the
book's current hold for that ticket, so later reconstruction returns it. -/
theorem operate_in_records (b : Book s p) (h : Hold) (a : Attempt) (d : Option RefusalCode)
    (changed : (operate h a d).1 ≠ h) (cur : b.hold? h.owner h.ticket = some h) :
    (operateIn b h a d).1.record? h.ticket = some (operate h a d).1 := by
  have keep : (operate h a d).1.ticket = h.ticket := by
    unfold operate
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  simp only [operateIn, cur, changed, ↓reduceIte]
  split <;> simp [Book.record?, Book.store, keep]

/-- A completed release ends the hold and removes its charge in one transition. -/
theorem operate_in_release (b : Book s p) (h : Hold) (a : Attempt) (release : a.action = .release)
    (ok : mayCall h a) (cur : b.hold? h.owner h.ticket = some h) :
    let next := operateIn b h a none
    next.1.held = without h.ticket b.held ∧ next.2.1.released ∧ next.2.2 = none ∧
      h.ticket ∉ next.1.held := by
  have live : h.released = false := by simp [mayCall, current] at ok; grind
  have changed : (operate h a none).1 ≠ h := by
    simp [operate, ok, release]
    intro e
    rw [← e] at live
    simp at live
  simp only [operateIn, cur, ↓reduceIte, changed]
  simp [operate, ok, release, without, Book.store]

end UPProtocol.Basics.Heap
