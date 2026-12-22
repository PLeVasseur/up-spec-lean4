import UPProtocol.Spec.Basics.Ledger
import UPProtocol.Thm.Basics.Permits

/-!
# Route-indexed accounting through deferred cleanup

## Main definitions
`initial?` checks the permit. `step` and `run?` share the same indexed book.

## Main theorems
`conserved`, `grant_iff`, `pending_persists`, `no_fallback` and `peer_overlap`.
`run_issued`, `hold_provenance`, `hold_owner_unique`, `grant_binds_owner`,
`unsupported_release_refused`, `raw_release_marks_record_released`,
`operate_in_unissued` and `operate_in_release`.

## up-spec References
basics/resources/heap-classes-and-permits.adoc:790–805,
`req~sdk-heap-class2-permit-operations~2`, `req~sdk-heap-class2-permit-domain~2`,
`req~sdk-owned-frame-provider-selection~1`, `req~sdk-owned-frame-provider-ownership~1`,
`req~sdk-owned-frame-provider-ownership-at-most-once~1`,
basics/resources/heap-allocators-and-cleanup.adoc, `req~sdk-heap-pending-cleanup-charged~1`,
basics/resources/memory-providers.adoc:81–238,546–592,821–823,
`req~sdk-owned-frame-provider-no-fallback~1`,
`req~sdk-owned-frame-provider-contract-policy-release-wait~3`,
`req~sdk-owned-frame-provider-contract-size-zero~1`,
basics/resources/memory-provider-refusals.adoc:30–238, `req~sdk-owned-frame-provider-failure~1`,
basics/resources/memory-provider-usage.adoc:251–320,427–445,652–654,757–798,
`req~sdk-owned-frame-provider-calls-supported~1`,
`req~sdk-owned-frame-provider-calls-conditions-supported~1`,
`req~sdk-owned-frame-provider-hands-initialization~3`,
`req~sdk-owned-frame-provider-held-not-reused~2`,
`req~sdk-owned-frame-provider-resize-replaces~1`,
`req~sdk-owned-frame-provider-refused-resize-contents-kept~1`.
-/

namespace UPProtocol.Basics.Heap

variable {s : Scope} {p : Permit}

private theorem markReleased_fields (b : Book s p) (t : Ticket) :
    (b.markReleased t).held = b.held ∧ (b.markReleased t).pending = b.pending ∧
      (b.markReleased t).next = b.next ∧ (b.markReleased t).operations = b.operations := by
  unfold Book.markReleased
  split <;> simp [Book.store]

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
    p.scope = s ∧ r.path ∈ p.scope.contracts ∧ t.scope = s ∧ t.permit = p.name ∧ t.request = r := by
  have hp := (exact_identity s p b.license).1
  cases hc : check b r <;> cases d <;> simp [step, hc] at h
  subst t
  have path := ((check_iff b r).mp hc).2.2.1
  simp only [authorized, Scope.canAllocate, Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq] at path
  obtain ⟨a, ha, same, _⟩ := path.1
  rw [hp]
  exact ⟨rfl, List.mem_map.mpr ⟨a, ha, same⟩, rfl, rfl, rfl⟩

/-- Even a stand-alone resize attempt requires allocation authority for the ticket's exact
path, independent of the allocator's contractual capabilities. -/
theorem resize_operation (h : Hold) (a : Attempt) (n : Nat) (moved : Bool)
    (init : Nat → UInt8) (resize : a.action = .resize n moved init) (ok : mayCall h a) :
    ∃ op ∈ h.ticket.scope.paths, op.toPath = h.ticket.request.path ∧ op.operation ≠ .ending := by
  simp only [mayCall, resize, Bool.and_eq_true] at ok
  simpa [Scope.canAllocate, List.any_eq_true] using ok.2.1.1.2

/-- Every checked ending binds one exact ticket and a listed ending to the supplying
contract. Evidence and current revision are checked for this call, independently of the grant. -/
theorem ending_call_checked (h : Hold) (c : EndingCall) (ok : mayCall h c.attempt) :
    c.target.charge = h.ticket ∧ current h c.caller c.revision ∧ c.operation ∉ h.spent ∧
    c.evidence.selected = (h.ticket.request.path.allocator, h.ticket.request.path.domain) ∧
    c.target.path.allocator = h.ticket.request.path.allocator ∧
    c.target.path.domain = h.ticket.request.path.domain ∧
    c.target.path.contract = h.ticket.request.path.contract ∧
    c.target.path.policy.release ≠ .unsupported ∧ callPrechecked c.target.path.policy c.evidence ∧
    h.ticket.scope.canAllocate h.ticket.request.path ∧ h.ticket.scope.canEnd c.target.path := by
  simp [mayCall, EndingCall.attempt] at ok
  grind

/-- A successful return or deferral requires the exact ending tag and path in the licensed
inventory. With an explicit call, that path need not have the allocation trigger. -/
theorem release_operation (b : Book s p) (t : Ticket) (via : Option EndingCall)
    (ok : (step b (.release t via)).2 = .released ∨ (step b (.defer t via)).2 = .deferred) :
    ∃ op ∈ s.paths, op.toPath = endingPath t via ∧ op.operation ≠ .allocation := by
  have allowed : b.permitsEnding t via := by
    cases bad : b.permitsEnding t via with
    | true => rfl
    | false =>
      simp [step, bad] at ok
      grind
  have listed : s.canEnd (endingPath t via) := by
    cases via with
    | none => exact (Bool.and_eq_true_iff.mp allowed).1
    | some c =>
      simp only [Book.permitsEnding, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at allowed
      obtain ⟨scope, h, rec, call⟩ := allowed
      have same : h.ticket = t := by simpa using List.find?_some rec
      have permitted := ending_call_checked h c call
      rw [same, scope] at permitted
      change s.canEnd c.target.path = true
      obtain ⟨_, _, _, _, _, _, _, _, _, _, listed⟩ := permitted
      exact listed
  simpa [Scope.canEnd, List.any_eq_true] using listed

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
  | defer t via =>
    simp only [step]
    split
    · split <;> exact h
    · exact h
  | finish t =>
    simp only [step]
    split
    · simpa [(markReleased_fields b t).1] using remove_bounded _ _ _ h
    · exact h
  | release t via =>
    simp only [step]
    split
    · split
      · exact h
      · simpa [(markReleased_fields b t).1] using remove_bounded _ _ _ h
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
  cases e with
  | reserve req d =>
    simp only [step]
    split <;> simp [deny, record]
  | defer t via =>
    simp only [step]
    split
    · split <;> simp [record]
    · simp [record]
  | finish t =>
    simp only [step]
    split
    · simp [(markReleased_fields b t).2.2.2, record]
    · simp [record]
  | release t via =>
    simp only [step]
    split
    · split
      · simp [record]
      · simp [(markReleased_fields b t).2.2.2, record]
    · simp [record]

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
  simp [authorized, callable, callPrechecked, Option.any_eq_true] at pass
  grind

/-- A grant also requires that the provider contract does not mark acquisition unsupported. -/
theorem grant_acquisition_supported (b : Book s p) (r : Request) (d : Option RefusalCode)
    (t : Ticket) (h : (step b (.reserve r d)).2 = .granted t) :
    r.path.policy.acquisition ≠ .unsupported := by
  cases hc : check b r <;> cases d <;> simp [step, hc] at h
  have pass := ((check_iff b r).mp hc).2.2.2.1
  simp [callable] at pass
  exact pass.1

/-- A local context failure cannot be attributed to a provider or consume the request. -/
theorem local_refusal (b : Book s p) (r : Request) (d : Option RefusalCode)
    (fresh : duplicate b r = false) (openOp : b.operations.closed r = false)
    (listed : authorized s r) (illegal : callable r = false) :
    step b (.reserve r d) = (b, .refused .precheck) := by
  simp [step, check, fresh, openOp, listed, illegal]

/-- Successful deferral adds a pending record while preserving all charges. -/
theorem deferred_charged (b : Book s p) (t : Ticket) (held : t ∈ b.held) (new : t ∉ b.pending)
    (listed : s.canEnd t.request.path) (rel : t.request.path.policy.release ≠ .unsupported)
    (ret : t.request.path.policy.retirement ≠ .unsupported) :
    let after := (step b (.defer t)).1
    t ∈ after.pending ∧ t ∈ after.held ∧ (step after (.defer t)).2 = .refused .invalidTicket := by
  simp [step, Book.permitsEnding, endingPath, held, new, rel, ret, listed]

/-- No event other than matching completion can discharge a pending charge. -/
theorem pending_persists (b : Book s p) (t : Ticket) (e : Event) (pending : t ∈ b.pending)
    (held : t ∈ b.held) (other : e ≠ .finish t) :
    t ∈ (step b e).1.pending ∧ t ∈ (step b e).1.held := by
  cases e with
  | reserve r d =>
    simp only [step]
    split <;> simp [Book.store, deny, pending, held]
  | defer t' via =>
    simp only [step]
    split
    · split <;> simp [pending, held]
    · simp [pending, held]
  | finish t' =>
    simp only [step]
    split
    · have ne : t ≠ t' := fun he => other (he ▸ rfl)
      simp [without, (markReleased_fields b t').1, (markReleased_fields b t').2.1,
        pending, held, ne]
    · simp [pending, held]
  | release t' via =>
    simp only [step]
    split
    · split
      · simp [pending, held]
      · rename_i hcond _
        have ne : t ≠ t' := fun he => hcond.2 (he ▸ pending)
        simp [without, (markReleased_fields b t').1, (markReleased_fields b t').2.1,
          pending, held, ne]
    · simp [pending, held]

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
  cases e with
  | reserve r d =>
    simp only [step]
    split <;> simp [issue, deny] <;> grind
  | defer t' via =>
    simp only [step]
    split
    · split <;> exact inv
    · exact inv
  | finish t' =>
    simp only [step]
    split
    · intro t ht
      simp only [without, (markReleased_fields b t').1, (markReleased_fields b t').2.2.1,
        List.mem_filter] at ht ⊢
      exact inv t ht.1
    · exact inv
  | release t' via =>
    simp only [step]
    split
    · split
      · exact inv
      · intro t ht
        simp only [without, (markReleased_fields b t').1, (markReleased_fields b t').2.2.1,
          List.mem_filter] at ht ⊢
        exact inv t ht.1
    · exact inv

/-- Completion retires this generation. Its ticket no longer authorizes a second finish. -/
theorem finish_once (b : Book s p) (t : Ticket) (pending : t ∈ b.pending) :
    let after := (step b (.finish t)).1
    t ∉ after.held ∧ t ∉ after.pending ∧
      (step after (.finish t)).2 = .refused .invalidTicket := by
  simp [step, pending, without, (markReleased_fields b t).1, (markReleased_fields b t).2.1]

/-- A refused resize or release preserves the caller's access, charge, size and full current
block contents (`req~sdk-owned-frame-provider-refused-resize-contents-kept~1`). -/
theorem refused_hold (h : Hold) (a : Attempt) (d : RefusalCode) (ok : mayCall h a) :
    let next := (operate h a (some d)).1
    next.ticket = h.ticket ∧ next.size = h.size ∧ next.contents = h.contents ∧
      current next h.owner h.revision ∧ mayCall next a = false := by
  have live : h.released = false := by simp [mayCall, current] at ok; grind
  simp [operate, ok, current, live]
  simp [mayCall]

/-- `resizeContents` always produces a byte list of the requested target length. -/
theorem resizeContents_length (old : List UInt8) (n : Nat) (init : Nat → UInt8) :
    (resizeContents old n init).length = n := by
  simp [resizeContents]
  omega

/-- `resizeContents` preserves the leading `min(old.length, n)` bytes and initializes only the
extension beyond that retained prefix (`req~sdk-owned-frame-provider-hands-initialization~3`). -/
theorem resizeContents_prefix_and_init (old : List UInt8) (n : Nat) (init : Nat → UInt8) :
    (resizeContents old n init).take (min old.length n) = old.take (min old.length n) ∧
    (resizeContents old n init).drop (min old.length n) =
      (List.range (n - old.length)).map init := by
  have hlen : (old.take n).length = min old.length n := by simp [Nat.min_comm]
  constructor
  · rw [resizeContents, List.take_append_of_le_length (Nat.le_of_eq hlen.symm), List.take_take]
    simp [Nat.min_comm]
  · rw [resizeContents, ← hlen, List.drop_left]

/-- A move invalidates the old handle, carries the same charge into the new revision, and updates
current contents with the retained prefix and initialized extension. -/
theorem resize_moves (h : Hold) (a : Attempt) (n : Nat) (init : Nat → UInt8)
    (resize : a.action = .resize n true init) (ok : mayCall h a) :
    let next := (operate h a none).1
    next.ticket = h.ticket ∧ next.size = n ∧ next.contents = resizeContents h.contents n init ∧
      next.contents.length = n ∧ current next h.owner h.revision = false ∧
      current next h.owner (h.revision + 1) := by
  have live : h.released = false := by simp [mayCall, current] at ok; grind
  simp [operate, ok, resize, current, live, resizeContents_length]

/-- Any successful resize (in place or moving) preserves the retained prefix up to
`min(old.length, n)` and initializes only bytes beyond it
(`req~sdk-owned-frame-provider-hands-initialization~3`). -/
theorem resize_updates_contents (h : Hold) (a : Attempt) (n : Nat) (moved : Bool)
    (init : Nat → UInt8)
    (resize : a.action = .resize n moved init) (ok : mayCall h a) :
    let next := (operate h a none).1
    next.size = n ∧ next.contents.length = n ∧
      next.contents.take (min h.contents.length n) = h.contents.take (min h.contents.length n) ∧
      next.contents.drop (min h.contents.length n) =
        (List.range (n - h.contents.length)).map init := by
  have hpre := resizeContents_prefix_and_init h.contents n init
  simp [operate, ok, resize, resizeContents_length, hpre]

/-- After either resize mode, refusal of a later attempt keeps the complete initialized
extension and retained prefix, even if each initialized byte differs. -/
theorem resize_then_refusal (h : Hold) (a b : Attempt) (n : Nat) (move : Bool)
    (init : Nat → UInt8) (d : RefusalCode) (resize : a.action = .resize n move init)
    (ok : mayCall h a) (again : mayCall (operate h a none).1 b) :
    (operate (operate h a none).1 b (some d)).1.contents =
      h.contents.take n ++ (List.range (n - h.contents.length)).map init := by
  rw [(refused_hold _ b d again).2.2.1]
  simp [operate, ok, resize, resizeContents]

/-- One completed release closes the hold against every caller and subsequent action. -/
theorem release_terminal (h : Hold) (a b : Attempt) {target : Option EndingTarget}
    (release : a.action = .release target)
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
  | defer t' via =>
    simp only [step]
    split
    · split <;> simp
    · simp
  | finish t' =>
    simp only [step]
    split
    · refine ⟨(markReleased_fields b t').2.2.2, ?_⟩
      intro t ht
      simp only [without, (markReleased_fields b t').1, List.mem_filter] at ht
      exact ht.1
    · simp
  | release t' via =>
    simp only [step]
    split
    · split
      · simp
      · refine ⟨(markReleased_fields b t').2.2.2, ?_⟩
        intro t ht
        simp only [without, (markReleased_fields b t').1, List.mem_filter] at ht
        exact ht.1
    · simp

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
  | defer t' via =>
    obtain ⟨ops, sub⟩ := lifecycle_step b (.defer t' via) (by intro _ _ h; cases h)
    rw [ops]; exact h t (sub t mem)
  | finish t' =>
    obtain ⟨ops, sub⟩ := lifecycle_step b (.finish t') (by intro _ _ h; cases h)
    rw [ops]; exact h t (sub t mem)
  | release t' via =>
    obtain ⟨ops, sub⟩ := lifecycle_step b (.release t' via) (by intro _ _ h; cases h)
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
    · split at ok
      · cases ok; rfl
      · cases ok
  · cases ok

/-- A resize to size zero is refused cleanly when the contract does not support size zero, leaving
both book and hold unchanged (`req~sdk-owned-frame-provider-contract-size-zero~1`). -/
theorem zero_resize_unsupported_refused (b : Book s p) (h : Hold) (a : Attempt) (moved : Bool)
    (init : Nat → UInt8) (d : Option RefusalCode) (resize : a.action = .resize 0 moved init)
    (unsup : a.evidence.zeroResizeSupported = false) (cur : b.hold? h.owner h.ticket = some h) :
    mayCall h a = false ∧ operate h a d = (h, some .precheck) ∧
      operateIn b h a d = (b, h, some .precheck) := by
  have hm : mayCall h a = false := by simp [mayCall, resize, unsup]
  have ho : operate h a d = (h, some .precheck) := by simp [operate, hm]
  refine ⟨hm, ho, ?_⟩
  simp [operateIn, cur, ho]

/-- When a provider contract supports size-zero resize, a successful `.resize 0` replaces the block
with empty contents while continuing the same hold and owed disposition
(`req~sdk-owned-frame-provider-contract-size-zero~1`,
`req~sdk-owned-frame-provider-resize-replaces~1`). -/
theorem zero_resize_supported_continues_hold (b : Book s p) (h : Hold) (a : Attempt) (moved : Bool)
    (init : Nat → UInt8) (resize : a.action = .resize 0 moved init) (ok : mayCall h a)
    (cur : b.hold? h.owner h.ticket = some h) :
    let (b₁, h₁, err) := operateIn b h a none
    err = none ∧ h₁.ticket = h.ticket ∧ h₁.owner = h.owner ∧ h₁.size = 0 ∧ h₁.contents = [] ∧
      h₁.released = false ∧ h.ticket ∈ b₁.held ∧ b₁.hold? h.owner h.ticket = some h₁ := by
  have live : h.released = false := by simp [mayCall, current] at ok; grind
  have prov := hold_provenance b h.owner h.ticket h cur
  have changed : (operate h a none).1 ≠ h := by
    intro he
    have hsp := congrArg Hold.spent he
    simp [operate, ok, resize] at hsp
  have hop : operateIn b h a none = (b.store (operate h a none).1, (operate h a none).1, none) := by
    simp only [operateIn, cur, ↓reduceIte, changed]
    have hnr : (operate h a none).1.released = false := by simp [operate, ok, resize, live]
    have hnone : (operate h a none).2 = none := by simp [operate, ok, resize]
    simp [hnr, hnone]
  rw [hop]
  have htk : (operate h a none).1.ticket = h.ticket := by simp [operate, ok, resize]
  have hown : (operate h a none).1.owner = h.owner := by simp [operate, ok, resize]
  have hrel : (operate h a none).1.released = false := by simp [operate, ok, resize, live]
  refine ⟨rfl, htk, hown, by simp [operate, ok, resize],
    by simp [operate, ok, resize, resizeContents], hrel, prov.2.1, ?_⟩
  unfold Book.hold?
  have hrec : (b.store (operate h a none).1).record? h.ticket = some (operate h a none).1 := by
    simp [Book.record?, Book.store, htk]
  rw [hrec]
  simp [Book.store, prov.2.1, prov.2.2, hown, hrel]

/-- A hold obtained from the book is unique across all callers: no two distinct holders
can obtain a hold for the same ticket (`req~sdk-owned-frame-provider-held-not-reused~2`). -/
theorem hold_owner_unique (b : Book s p) (o₁ o₂ : Nat) (t : Ticket) (h₁ h₂ : Hold)
    (ok₁ : b.hold? o₁ t = some h₁) (ok₂ : b.hold? o₂ t = some h₂) :
    o₁ = o₂ ∧ h₁ = h₂ := by
  unfold Book.hold? at ok₁ ok₂
  split at ok₁
  · rename_i live
    simp only [live] at ok₂
    cases hr : b.record? t with
    | none =>
      simp only [hr] at ok₁ ok₂
      split at ok₁ <;> split at ok₂ <;> simp_all
    | some cur =>
      simp only [hr] at ok₁ ok₂
      split at ok₁ <;> split at ok₂ <;> simp_all
      grind
  · cases ok₁

/-- A successful grant binds the initial hold record to `r.owner` immediately, so the grantee
obtains the hold and every other caller is refused
(`req~sdk-owned-frame-provider-held-not-reused~2`). -/
theorem grant_binds_owner (b : Book s p) (r : Request) (ok : check b r = none)
    (fresh : issue b r ∉ b.pending) :
    let t := issue b r
    let b' := (step b (.reserve r none)).1
    let h0 : Hold := { owner := r.owner, ticket := t, size := r.bytes.length }
    b'.record? t = some h0 ∧ b'.hold? r.owner t = some h0 ∧
      ∀ other, other ≠ r.owner → b'.hold? other t = none := by
  dsimp only
  have hrec : ((step b (.reserve r none)).1).record? (issue b r) =
      some { owner := r.owner, ticket := issue b r, size := r.bytes.length } := by
    simp [step, ok, Book.record?, Book.store, issue]
  refine ⟨hrec, ?_, ?_⟩
  · unfold Book.hold?
    rw [hrec]
    simp [step, ok, Book.store, fresh]
  · intro other hne
    unfold Book.hold?
    rw [hrec]
    simp [step, ok, Ne.symm hne]

/-- Immediately after a grant, no holder with a different owner can execute `operateIn`
(including release) on the granted ticket. -/
theorem grant_non_owner_operate_refused (b : Book s p) (r : Request) (ok : check b r = none)
    (fresh : issue b r ∉ b.pending) (h : Hold) (a : Attempt) (d : Option RefusalCode)
    (same : h.ticket = issue b r) (other : h.owner ≠ r.owner) :
    operateIn (step b (.reserve r none)).1 h a d =
      ((step b (.reserve r none)).1, h, some .invalidTicket) := by
  have hnone := (grant_binds_owner b r ok fresh).2.2 h.owner other
  rw [← same] at hnone
  simp [operateIn, hnone]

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
    by_cases live : h.ticket ∈ b.held ∧ h.ticket ∉ b.pending
    · simp [live, Ne.symm stale]
    · simp [live]
  simp [operateIn, this]

/-- An acquisition request on a provider path whose policy marks acquisition `.unsupported`
is never callable and fails precheck locally without touching the provider. -/
theorem unsupported_acquisition_refused (b : Book s p) (r : Request) (d : Option RefusalCode)
    (unsup : r.path.policy.acquisition = .unsupported)
    (fresh : duplicate b r = false) (openOp : b.operations.closed r = false)
    (listed : authorized s r) :
    callable r = false ∧ step b (.reserve r d) = (b, .refused .precheck) := by
  have hc : callable r = false := by simp [callable, unsup]
  exact ⟨hc, local_refusal b r d fresh openOp listed hc⟩

/-- A release attempt on a provider path whose policy marks release `.unsupported` cannot pass
`mayCall`, fails precheck in `operate`, and leaves both book and hold unchanged in `operateIn`
(`req~sdk-owned-frame-provider-contract-policy-release-wait~3`,
`req~sdk-owned-frame-provider-calls-conditions-supported~1`). -/
theorem unsupported_release_refused (b : Book s p) (h : Hold) (a : Attempt)
    (d : Option RefusalCode) (release : a.action = .release)
    (unsup : h.ticket.request.path.policy.release = .unsupported)
    (cur : b.hold? h.owner h.ticket = some h) :
    mayCall h a = false ∧ operate h a d = (h, some .precheck) ∧
      operateIn b h a d = (b, h, some .precheck) := by
  have hm : mayCall h a = false := by simp [mayCall, release, unsup]
  have ho : operate h a d = (h, some .precheck) := by simp [operate, hm]
  refine ⟨hm, ho, ?_⟩
  simp [operateIn, cur, ho]

/-- A raw `step` release on a ticket whose provider policy marks release `.unsupported` is
refused with `.precheck` and preserves the ledger unchanged. -/
theorem unsupported_step_release_refused (b : Book s p) (t : Ticket)
    (held : t ∈ b.held) (notPend : t ∉ b.pending)
    (unsup : t.request.path.policy.release = .unsupported) :
    step b (.release t) = (b, .refused .precheck) := by
  simp [step, Book.permitsEnding, held, notPend, unsup]

/-- A raw `step` deferral on a ticket whose provider policy marks release or retirement
`.unsupported` is refused with `.precheck` and preserves the ledger unchanged. -/
theorem unsupported_defer_refused (b : Book s p) (t : Ticket)
    (held : t ∈ b.held) (notPend : t ∉ b.pending)
    (unsup : t.request.path.policy.release = .unsupported ∨
      t.request.path.policy.retirement = .unsupported) :
    step b (.defer t) = (b, .refused .precheck) := by
  rcases unsup with h | h <;> simp [step, Book.permitsEnding, endingPath, held, notPend, h]

/-- Raw `step (.release t)` marks any stored hold record for `t` as released, keeping `record?`
consistent with `held` (including after a moving resize). -/
theorem raw_release_marks_record_released (b : Book s p) (t : Ticket) (h : Hold)
    (held : t ∈ b.held) (notPend : t ∉ b.pending)
    (listed : s.canEnd t.request.path) (sup : t.request.path.policy.release ≠ .unsupported)
    (rec : b.record? t = some h) :
    let after := (step b (.release t)).1
    after.record? t = some { h with released := true } ∧ t ∉ after.held ∧
      ∀ o, after.hold? o t = none := by
  have ht : h.ticket = t := by
    have := List.find?_some rec
    simpa using this
  have hrec : ((step b (.release t)).1).record? t = some { h with released := true } := by
    simp [step, Book.permitsEnding, held, notPend, sup, listed, Book.markReleased, rec]
    simp [Book.record?, Book.store, ht]
  have hheld : t ∉ (step b (.release t)).1.held := by
    simp [step, Book.permitsEnding, held, notPend, sup, listed, without,
      (markReleased_fields b t).1]
  refine ⟨hrec, hheld, ?_⟩
  intro o
  simp [Book.hold?, hheld]

/-- Raw `step (.finish t)` marks any stored hold record for `t` as released, keeping `record?`
consistent with `held`. -/
theorem finish_marks_record_released (b : Book s p) (t : Ticket) (h : Hold)
    (pending : t ∈ b.pending) (rec : b.record? t = some h) :
    let after := (step b (.finish t)).1
    after.record? t = some { h with released := true } ∧ t ∉ after.held ∧
      ∀ o, after.hold? o t = none := by
  have ht : h.ticket = t := by
    have := List.find?_some rec
    simpa using this
  have hrec : ((step b (.finish t)).1).record? t = some { h with released := true } := by
    simp only [step, pending, ↓reduceIte, Book.markReleased, rec]
    simp [Book.record?, Book.store, ht]
  have hheld : t ∉ (step b (.finish t)).1.held := by
    simp [step, pending, without, (markReleased_fields b t).1]
  refine ⟨hrec, hheld, ?_⟩
  intro o
  simp [Book.hold?, hheld]

/-- After a moving resize through `operateIn`, a subsequent raw `step (.release h.ticket)`
marks the stored post-move hold record as released and invalidates its moved revision. -/
theorem move_then_raw_release_consistent (b : Book s p) (h : Hold) (a : Attempt) (n : Nat)
    (init : Nat → UInt8) (move : a.action = .resize n true init) (ok : mayCall h a)
    (cur : b.hold? h.owner h.ticket = some h)
    (listed : s.canEnd h.ticket.request.path)
    (sup : h.ticket.request.path.policy.release ≠ .unsupported) :
    let (b₁, h₁, _) := operateIn b h a none
    let b₂ := (step b₁ (.release h.ticket)).1
    b₂.record? h.ticket = some { h₁ with released := true } ∧
      current { h₁ with released := true } h.owner (h.revision + 1) = false ∧
      h.ticket ∉ b₂.held ∧ ∀ o, b₂.hold? o h.ticket = none := by
  have live : h.released = false := by simp [mayCall, current] at ok; grind
  have prov := hold_provenance b h.owner h.ticket h cur
  have changed : (operate h a none).1 ≠ h := by
    simp [operate, ok, move]
    intro e
    have hrev := congrArg Hold.revision e
    simp at hrev
  have hop : operateIn b h a none = (b.store (operate h a none).1, (operate h a none).1, none) := by
    simp only [operateIn, cur, ↓reduceIte, changed]
    have hnr : (operate h a none).1.released = false := by simp [operate, ok, move, live]
    have hnone : (operate h a none).2 = none := by simp [operate, ok, move]
    simp [hnr, hnone]
  have htk : (operate h a none).1.ticket = h.ticket := by
    simp [operate, ok, move]
  have hrec₁ : (b.store (operate h a none).1).record? h.ticket = some (operate h a none).1 := by
    simp [Book.record?, Book.store, htk]
  have hheld₁ : h.ticket ∈ (b.store (operate h a none).1).held := prov.2.1
  have hnotp₁ : h.ticket ∉ (b.store (operate h a none).1).pending := prov.2.2
  have hrel := raw_release_marks_record_released (b.store (operate h a none).1) h.ticket
    (operate h a none).1 hheld₁ hnotp₁ listed sup hrec₁
  rw [hop]
  exact ⟨hrel.1, by simp [current], hrel.2.1, hrel.2.2⟩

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
theorem operate_in_release (b : Book s p) (h : Hold) (a : Attempt) {target : Option EndingTarget}
    (release : a.action = .release target)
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

/-- Stored hold records stay consistent with live charges: every held ticket has an unreleased
record bound to `t.request.owner`, and every stored record's `released` flag agrees with `held`. -/
def HoldConsistent (b : Book s p) : Prop :=
  (∀ t ∈ b.pending, t ∈ b.held) ∧
  (∀ h ∈ b.holds, h.ticket.generation < b.next) ∧
  (∀ t ∈ b.held, ∃ h, b.record? t = some h ∧ h.ticket = t ∧ h.owner = t.request.owner ∧
    h.released = false) ∧
  (∀ t h, b.record? t = some h → (h.released = false ↔ t ∈ b.held))

private theorem record?_store_eq (b : Book s p) (h : Hold) :
    (b.store h).record? h.ticket = some h := by
  simp [Book.record?, Book.store]

private theorem find?_filter_ne {α : Type} (p q : α → Bool) (xs : List α)
    (himp : ∀ x, p x = true → q x = true) :
    (xs.filter q).find? p = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x with
    | true =>
      have hqx := himp x hpx
      simp [hqx, hpx]
    | false =>
      cases hqx : q x <;> simp [hqx, hpx, ih]

private theorem record?_store_ne (b : Book s p) (h : Hold) (t : Ticket) (hne : t ≠ h.ticket) :
    (b.store h).record? t = b.record? t := by
  simp only [Book.record?, Book.store, List.find?_cons]
  have hne' : decide (h.ticket = t) = false := by simp [Ne.symm hne]
  rw [hne']
  exact find?_filter_ne _ _ _ fun x hx => by
    simp only [decide_eq_true_eq, ne_eq] at hx ⊢
    exact hx ▸ hne

private theorem record?_markReleased_ne (b : Book s p) (t₁ t₂ : Ticket) (hne : t₂ ≠ t₁) :
    (b.markReleased t₁).record? t₂ = b.record? t₂ := by
  unfold Book.markReleased
  split
  · rename_i h hr
    have ht : h.ticket = t₁ := by simpa using List.find?_some hr
    exact record?_store_ne b { h with released := true } t₂ (ht ▸ hne)
  · rfl

/-- Every `step` transition preserves `HoldConsistent`. -/
theorem hold_consistent_step (b : Book s p) (e : Event) (inv : HoldConsistent b) :
    HoldConsistent (step b e).1 := by
  obtain ⟨hsub, hgen, hlive, hrec⟩ := inv
  have hgenHeld : ∀ t ∈ b.held, t.generation < b.next := by
    intro t ht
    obtain ⟨h, hr, htk, _, _⟩ := hlive t ht
    have hmem : h ∈ b.holds := List.mem_of_find?_eq_some hr
    exact htk ▸ hgen h hmem
  cases e with
  | reserve r denial =>
    cases hc : check b r with
    | some _ => simpa [step, hc] using ⟨hsub, hgen, hlive, hrec⟩
    | none =>
      cases denial with
      | some cause =>
        simpa [step, hc, deny] using ⟨hsub, hgen, hlive, hrec⟩
      | none =>
        have hfresh : ∀ t ∈ b.held, t ≠ issue b r := by
          intro t ht he
          have := hgenHeld t ht
          rw [he] at this
          simp [issue] at this
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro t ht
          simp only [step, hc, Book.store, List.mem_cons] at ht ⊢
          exact Or.inr (hsub t ht)
        · intro h hh
          simp only [step, hc, Book.store, List.mem_cons, List.mem_filter] at hh ⊢
          rcases hh with rfl | ⟨hm, _⟩
          · simp [issue]
          · exact Nat.lt_succ_of_lt (hgen h hm)
        · intro t ht
          simp only [step, hc, List.mem_cons] at ht
          rcases ht with rfl | ht
          · refine ⟨{ owner := r.owner, ticket := issue b r, size := r.bytes.length }, ?_,
              rfl, rfl, rfl⟩
            simp [step, hc, Book.record?, Book.store, issue]
          · obtain ⟨h, hr, htk, ho, hrel⟩ := hlive t ht
            refine ⟨h, ?_, htk, ho, hrel⟩
            have hne := hfresh t ht
            simp only [step, hc]
            change (b.store { owner := r.owner, ticket := issue b r,
                              size := r.bytes.length }).record? t = some h
            rw [record?_store_ne _ _ _ hne]
            exact hr
        · intro t h hr
          simp only [step, hc] at hr
          by_cases he : t = issue b r
          · subst he
            change (b.store { owner := r.owner, ticket := issue b r,
                              size := r.bytes.length }).record? (issue b r) = some h at hr
            rw [record?_store_eq] at hr
            cases hr
            simp [step, hc]
          · change (b.store { owner := r.owner, ticket := issue b r,
                              size := r.bytes.length }).record? t = some h at hr
            rw [record?_store_ne _ _ _ he] at hr
            have := hrec t h hr
            simp [step, hc, he, this]
  | defer t via =>
    simp only [step]
    split
    · rename_i hcond
      split
      · exact ⟨hsub, hgen, hlive, hrec⟩
      · refine ⟨?_, hgen, hlive, hrec⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hcond.1
        · exact hsub x hx
    · exact ⟨hsub, hgen, hlive, hrec⟩
  | finish t =>
    simp only [step]
    split
    · rename_i hp
      have hm := markReleased_fields b t
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [without, hm.1, hm.2.1, List.mem_filter, bne_iff_ne, ne_eq] at hx ⊢
        exact ⟨hsub x hx.1, hx.2⟩
      · intro h hh
        rw [hm.2.2.1]
        unfold Book.markReleased at hh
        split at hh
        · rename_i cur hcur
          simp only [Book.store, List.mem_cons, List.mem_filter] at hh
          rcases hh with rfl | ⟨hmem, _⟩
          · exact hgen cur (List.mem_of_find?_eq_some hcur)
          · exact hgen h hmem
        · exact hgen h hh
      · intro x hx
        simp only [without, hm.1, List.mem_filter, bne_iff_ne, ne_eq] at hx
        obtain ⟨h, hr, htk, ho, hrel⟩ := hlive x hx.1
        refine ⟨h, ?_, htk, ho, hrel⟩
        change (b.markReleased t).record? x = some h
        rw [record?_markReleased_ne b t x hx.2]
        exact hr
      · intro x h hr
        by_cases he : x = t
        · subst he
          obtain ⟨cur, hcur, htk, _, _⟩ := hlive x (hsub x hp)
          have hmr : (b.markReleased x).record? x = some { cur with released := true } := by
            unfold Book.markReleased
            rw [hcur]
            simpa [htk] using record?_store_eq b { cur with released := true }
          change (b.markReleased x).record? x = some h at hr
          rw [hmr] at hr
          cases hr
          simp [without, hm.1]
        · change (b.markReleased t).record? x = some h at hr
          rw [record?_markReleased_ne b t x he] at hr
          have := hrec x h hr
          simp [without, hm.1, he, this]
    · exact ⟨hsub, hgen, hlive, hrec⟩
  | release t via =>
    simp only [step]
    split
    · rename_i hcond
      split
      · exact ⟨hsub, hgen, hlive, hrec⟩
      · have hm := markReleased_fields b t
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [without, hm.1, hm.2.1, List.mem_filter, bne_iff_ne, ne_eq] at hx ⊢
          exact ⟨hsub x hx.1, hx.2⟩
        · intro h hh
          rw [hm.2.2.1]
          unfold Book.markReleased at hh
          split at hh
          · rename_i cur hcur
            simp only [Book.store, List.mem_cons, List.mem_filter] at hh
            rcases hh with rfl | ⟨hmem, _⟩
            · exact hgen cur (List.mem_of_find?_eq_some hcur)
            · exact hgen h hmem
          · exact hgen h hh
        · intro x hx
          simp only [without, hm.1, List.mem_filter, bne_iff_ne, ne_eq] at hx
          obtain ⟨h, hr, htk, ho, hrel⟩ := hlive x hx.1
          refine ⟨h, ?_, htk, ho, hrel⟩
          change (b.markReleased t).record? x = some h
          rw [record?_markReleased_ne b t x hx.2]
          exact hr
        · intro x h hr
          by_cases he : x = t
          · subst he
            obtain ⟨cur, hcur, htk, _, _⟩ := hlive x hcond.1
            have hmr : (b.markReleased x).record? x = some { cur with released := true } := by
              unfold Book.markReleased
              rw [hcur]
              simpa [htk] using record?_store_eq b { cur with released := true }
            change (b.markReleased x).record? x = some h at hr
            rw [hmr] at hr
            cases hr
            simp [without, hm.1]
          · change (b.markReleased t).record? x = some h at hr
            rw [record?_markReleased_ne b t x he] at hr
            have := hrec x h hr
            simp [without, hm.1, he, this]
    · exact ⟨hsub, hgen, hlive, hrec⟩

/-- Every `operateIn` transition preserves `HoldConsistent`. -/
theorem hold_consistent_operate_in (b : Book s p) (h : Hold) (a : Attempt)
    (d : Option RefusalCode) (inv : HoldConsistent b) :
    HoldConsistent (operateIn b h a d).1 := by
  obtain ⟨hsub, hgen, hlive, hrec⟩ := inv
  unfold operateIn
  split
  · rename_i hcur
    have prov := hold_provenance b h.owner h.ticket h hcur
    obtain ⟨cur, hcurRec, hcurTk, hcurOwn, hcurRel⟩ := hlive h.ticket prov.2.1
    have hEq : h = cur := by
      unfold Book.hold? at hcur
      rw [hcurRec] at hcur
      simp [prov.2.1, prov.2.2] at hcur
      exact hcur.2.symm
    have hgenH : h.ticket.generation < b.next := by
      rw [hEq, hcurTk]
      exact hcurTk ▸ hgen cur (List.mem_of_find?_eq_some hcurRec)
    dsimp only
    split
    · exact ⟨hsub, hgen, hlive, hrec⟩
    · rename_i hne
      have htk : (operate h a d).1.ticket = h.ticket := by
        unfold operate
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
      have hown : (operate h a d).1.owner = h.owner := by
        unfold operate
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
      have hgenStore : ∀ x ∈ (b.store (operate h a d).1).holds, x.ticket.generation < b.next := by
        intro x hx
        simp only [Book.store, List.mem_cons, List.mem_filter] at hx
        rcases hx with rfl | ⟨hm, _⟩
        · rw [htk]; exact hgenH
        · exact hgen x hm
      split
      · rename_i hrelDone
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hrelDone
        refine ⟨?_, hgenStore, ?_, ?_⟩
        · intro t ht
          simp only [without, Book.store, List.mem_filter, bne_iff_ne, ne_eq]
          refine ⟨hsub t ht, ?_⟩
          intro he
          exact prov.2.2 (he ▸ ht)
        · intro t ht
          simp only [without, Book.store, List.mem_filter, bne_iff_ne, ne_eq] at ht
          obtain ⟨x, hx, xtk, xown, xrel⟩ := hlive t ht.1
          refine ⟨x, ?_, xtk, xown, xrel⟩
          change (b.store (operate h a d).1).record? t = some x
          rw [record?_store_ne _ _ _ (htk ▸ ht.2)]
          exact hx
        · intro t x hx
          by_cases he : t = h.ticket
          · subst he
            change (b.store (operate h a d).1).record? h.ticket = some x at hx
            rw [← htk, record?_store_eq] at hx
            cases hx
            simp [without, hrelDone.2]
          · change (b.store (operate h a d).1).record? t = some x at hx
            rw [record?_store_ne _ _ _ (htk ▸ he)] at hx
            have := hrec t x hx
            simp [without, Book.store, he, this]
      · rename_i hnotRel
        have hrelFalse : (operate h a d).1.released = false := by
          unfold operate at hnotRel ⊢
          split
          · exact hEq ▸ hcurRel
          · rename_i hmc
            split
            · exact hEq ▸ hcurRel
            · split
              · exact hEq ▸ hcurRel
              · rename_i hact
                simp [hmc, hact] at hnotRel
        refine ⟨hsub, hgenStore, ?_, ?_⟩
        · intro t ht
          by_cases he : t = h.ticket
          · subst he
            refine ⟨(operate h a d).1, ?_, htk, ?_, hrelFalse⟩
            change (b.store (operate h a d).1).record? h.ticket = some (operate h a d).1
            rw [← htk, record?_store_eq]
            rw [hown, hEq, hcurOwn, hcurTk]
          · obtain ⟨x, hx, xtk, xown, xrel⟩ := hlive t ht
            refine ⟨x, ?_, xtk, xown, xrel⟩
            change (b.store (operate h a d).1).record? t = some x
            rw [record?_store_ne _ _ _ (htk ▸ he)]
            exact hx
        · intro t x hx
          by_cases he : t = h.ticket
          · subst he
            change (b.store (operate h a d).1).record? h.ticket = some x at hx
            rw [← htk, record?_store_eq] at hx
            cases hx
            simp [Book.store, hrelFalse, prov.2.1]
          · change (b.store (operate h a d).1).record? t = some x at hx
            rw [record?_store_ne _ _ _ (htk ▸ he)] at hx
            exact hrec t x hx
  · exact ⟨hsub, hgen, hlive, hrec⟩

/-- Every checked run from `initial?` maintains `HoldConsistent`. -/
theorem run_hold_consistent (scope : Scope) (permit : Permit) (es : List Event)
    (b : Book scope permit) (ok : run? scope permit es = some b) : HoldConsistent b := by
  simp only [run?] at ok
  obtain ⟨b0, init, rfl⟩ := Option.map_eq_some_iff.mp ok
  have start : HoldConsistent b0 := by
    unfold initial? at init
    split at init
    · cases init
      refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
      intro _ _ hr
      simp [Book.record?] at hr
    · cases init
  clear ok init
  induction es generalizing b0 with
  | nil => exact start
  | cons e es ih => exact ih _ (hold_consistent_step _ _ start)

section DefectGuards

private def gEnd : Ending := ⟨some false, some false⟩
private def gPol : Policy :=
  ⟨some .resourceExhausted, some false, some false, .immediate, .immediate, .immediate,
    gEnd, gEnd, gEnd, some [3]⟩
private def gNoRelPol : Policy := { gPol with release := .unsupported }
private def gNoAcqPol : Policy := { gPol with acquisition := .unsupported }
private def gPath : Path := ⟨3, 5, 7, 11, gPol⟩
private def gNoRelPath : Path := ⟨4, 5, 7, 12, gNoRelPol⟩
private def gNoAcqPath : Path := ⟨5, 5, 7, 13, gNoAcqPol⟩
private def gScope : Scope := ⟨1, .binding 1, peers, [gPath, gNoRelPath, gNoAcqPath], []⟩
private def gPermit : Permit := ⟨"P", gScope, .derived 1024, .derived 1280⟩
private def gEv : CallEvidence := ⟨(5, 7), 3, true, true, false⟩
private def gEvZero : CallEvidence := ⟨(5, 7), 3, true, true, true⟩
private def gReq : Request := ⟨0, 0, gPath, .active 1, [42], gEv, 9⟩
private def gNoRelReq : Request := ⟨1, 0, gNoRelPath, .active 2, [42], gEv, 9⟩
private def gNoAcqReq : Request := ⟨2, 0, gNoAcqPath, .active 3, [42], gEv, 9⟩
private def gMove : Attempt := ⟨1, 9, 0, gEv, .resize 64 true⟩
private def gRel9 : Attempt := ⟨2, 9, 0, gEv, .release⟩
private def gRel10 : Attempt := ⟨2, 10, 0, gEv, .release⟩

-- LRC-20 (`01:L02`): hold owner is bound at grant time; a second holder cannot obtain
-- or release the granted ticket immediately after grant.
#guard (run? gScope gPermit [.reserve gReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    let forged10 : Hold := { owner := 10, ticket := t, size := 1 }
    (b.hold? 9 t).isSome && (b.hold? 10 t).isNone &&
      (operateIn b forged10 gRel10 none).2.2 == some .invalidTicket &&
      !(operateIn b forged10 gRel10 none).1.held.isEmpty

-- LRC-21 (`01:L03`): unsupported acquisition is rejected by `callable`/`step`, and
-- unsupported release is rejected by `mayCall`/`operate`/`operateIn`/`step`.
#guard !callable gNoAcqReq
#guard (run? gScope gPermit []).any fun b =>
  (step b (.reserve gNoAcqReq none)).2 == .refused .precheck
#guard (run? gScope gPermit [.reserve gNoRelReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    match b.hold? 9 t with
    | none => false
    | some h =>
      !mayCall h gRel9 &&
        (operate h gRel9 none).2 == some .precheck &&
        (operateIn b h gRel9 none).2.2 == some .precheck &&
        (step b (.release t)).2 == .refused .precheck &&
        (step b (.defer t)).2 == .refused .precheck

-- LRC-22 (`01:L14`): raw `step (.release t)` after a moving resize marks the stored
-- `record?` hold as released so `record?` agrees with `held`.
#guard (run? gScope gPermit [.reserve gReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    match b.hold? 9 t with
    | none => false
    | some h =>
      let (b₁, h₁, f₁) := operateIn b h gMove none
      let (b₂, r₂) := step b₁ (.release t)
      f₁.isNone && h₁.revision == 1 && r₂ == .released &&
        b₂.held.isEmpty && (b₂.hold? 9 t).isNone &&
        b₂.record? t == some { h₁ with released := true }

-- CA-02-B12: size-zero resize succeeds when supported by the provider contract (retaining the
-- continuing hold and owed final disposition), declines cleanly on provider refusal, and is
-- refused locally when the contract does not support size zero.
private def gZeroUnsupported : Attempt := ⟨1, 9, 0, gEv, .resize 0 true⟩
private def gZeroSupported : Attempt := ⟨1, 9, 0, gEvZero, .resize 0 true⟩
private def gRelAfterZero : Attempt := ⟨2, 9, 1, gEvZero, .release⟩
private def gRelAfterZeroRefused : Attempt := ⟨2, 9, 0, gEvZero, .release⟩
private def gExhausted : RefusalCode := ⟨.resourceExhausted, by decide⟩

#guard (run? gScope gPermit [.reserve gReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    match b.hold? 9 t with
    | none => false
    | some h =>
      let (bBad, hBad, fBad) := operateIn b h gZeroUnsupported none
      let (bOk, hOk, fOk) := operateIn b h gZeroSupported none
      let (bFin, hFin, fFin) := operateIn bOk hOk gRelAfterZero none
      let (bDecl, hDecl, fDecl) := operateIn b h gZeroSupported (some gExhausted)
      let (bDeclFin, hDeclFin, fDeclFin) := operateIn bDecl hDecl gRelAfterZeroRefused none
      !mayCall h gZeroUnsupported && fBad == some .precheck && hBad == h && !bBad.held.isEmpty &&
        mayCall h gZeroSupported && fOk.isNone && hOk.size == 0 && hOk.contents == [] &&
        hOk.ticket == t && !bOk.held.isEmpty && fFin.isNone && hFin.released && bFin.held.isEmpty &&
        fDecl == some (.provider { gReq with operation := 1, call := gEvZero } gExhausted) &&
        hDecl.size == 1 && hDecl.contents == [42] && !bDecl.held.isEmpty &&
        fDeclFin.isNone && hDeclFin.released && bDeclFin.held.isEmpty

-- CA-02-B13: a 1-byte grant grown to 64 bytes tracks all 64 current bytes (retained prefix plus
-- initialized extension) separately from `ticket.request.bytes`, and a later refused 96-byte
-- resize preserves every current byte unchanged.
private def gGrow64 : Attempt := ⟨1, 9, 0, gEv, .resize 64 true (fun _ => 7)⟩
private def gGrow96 : Attempt := ⟨2, 9, 1, gEv, .resize 96 true (fun _ => 9)⟩
private def gShrink8 : Attempt := ⟨3, 9, 1, gEv, .resize 8 false (fun _ => 5)⟩

#guard (run? gScope gPermit [.reserve gReq none]).any fun b =>
  match b.held.head? with
  | none => false
  | some t =>
    match b.hold? 9 t with
    | none => false
    | some h =>
      let (b₁, h₁, f₁) := operateIn b h gGrow64 none
      let (b₂, h₂, f₂) := operateIn b₁ h₁ gGrow96 (some gExhausted)
      let (_, h₃, f₃) := operateIn b₂ h₂ gShrink8 none
      let expected64 : List UInt8 := 42 :: List.replicate 63 7
      let expected8 : List UInt8 := 42 :: List.replicate 7 7
      f₁.isNone && h₁.size == 64 && h₁.contents == expected64 &&
        h₁.ticket.request.bytes == [42] &&
        f₂.isSome && h₂.size == 64 && h₂.contents == expected64 &&
        b₂.hold? 9 t == some h₂ &&
        f₃.isNone && h₃.size == 8 && h₃.contents == expected8

-- Both replacements initialize [7,8] after [42]. A denied follow-up must keep all three
-- bytes in the authoritative book and the returned hold, including after a moving replacement.
private def mixedResize (moves : Bool) : Bool :=
  (run? gScope gPermit [.reserve gReq none]).any fun b =>
    b.held.head?.any fun t => (b.hold? 9 t).any fun h =>
      let grow : Attempt := ⟨1, 9, 0, gEv, .resize 3 moves (fun i => if i == 0 then 7 else 8)⟩
      let (b₁, h₁, e₁) := operateIn b h grow none
      let again : Attempt := ⟨2, 9, h₁.revision, gEv, .resize 4 false⟩
      let (b₂, h₂, e₂) := operateIn b₁ h₁ again (some gExhausted)
      let zero : Attempt := ⟨3, 9, h₂.revision, gEvZero, .resize 0 moves⟩
      let (b₃, h₃, e₃) := operateIn b₂ h₂ zero none
      let (b₄, h₄, e₄) := operateIn b₃ h₃ ⟨4, 9, h₃.revision, gEvZero, .release⟩ none
      e₁.isNone && h₁.contents == [42, 7, 8] && h₁.revision == (if moves then 1 else 0) &&
        (match e₂ with | some (.provider _ _) => true | _ => false) &&
        h₂.contents == h₁.contents && b₂.hold? 9 t == some h₂ && h₂.ticket == t &&
        e₃.isNone && h₃.contents.isEmpty && h₃.ticket == t && b₃.held == [t] &&
        e₄.isNone && h₄.released && b₄.held.isEmpty

#guard mixedResize false && mixedResize true

end DefectGuards

/-! ## Systemic property wave SPW-1: exact local refusal causes in check order -/

/-- A request for an object already held is refused as `duplicate` before any other check. -/
theorem check_duplicate (b : Book s p) (r : Request) (h : duplicate b r = true) :
    check b r = some .duplicate := by
  unfold check
  dsimp only
  rw [ite_eq_left h]

/-- A fresh request on a terminal or already issued operation is refused as `closed`. -/
theorem check_closed (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (h : b.operations.closed r = true) : check b r = some .closed := by
  unfold check
  dsimp only
  rw [ite_eq_right (by simp [fresh]), ite_eq_left h]

/-- An unlisted path, oversized value or mismatched selection is refused as `outside`. -/
theorem check_outside (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (openOp : b.operations.closed r = false) (h : authorized s r = false) :
    check b r = some .outside := by
  unfold check
  dsimp only
  rw [ite_eq_right (by simp [fresh]), ite_eq_right (by simp [openOp]), ite_eq_left (by simp [h])]

/-- An authorized request that is not callable is refused as `precheck`, before any bound. -/
theorem check_precheck (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (openOp : b.operations.closed r = false) (auth : authorized s r = true)
    (h : callable r = false) : check b r = some .precheck := by
  unfold check
  dsimp only
  rw [ite_eq_right (by simp [fresh]), ite_eq_right (by simp [openOp]),
    ite_eq_right (by simp [auth]), ite_eq_left (by simp [h])]

/-- Peak boundary: with the book already holding `limit` units, one more is refused as `peak`. -/
theorem check_peak (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (openOp : b.operations.closed r = false) (auth : authorized s r = true)
    (legal : callable r = true) (full : s.config.limit ≤ b.held.length) :
    check b r = some .peak := by
  unfold check
  dsimp only
  rw [ite_eq_right (by simp [fresh]), ite_eq_right (by simp [openOp]),
    ite_eq_right (by simp [auth]), ite_eq_right (by simp [legal]),
    ite_eq_left (by simpa using Nat.lt_succ_of_le full)]

/-- Peak boundary: one unit below the limit is never refused as `peak`. -/
theorem check_below_peak (b : Book s p) (r : Request) (space : b.held.length < s.config.limit) :
    check b r ≠ some .peak := by
  unfold check
  dsimp only
  repeat' split
  all_goals first | simp; done | (rename_i over; simp at over; omega)

/-- With a spare peak unit, exceeding the active-object cap is refused as `liveLimit`. -/
theorem check_liveLimit (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (openOp : b.operations.closed r = false) (auth : authorized s r = true)
    (legal : callable r = true) (space : b.held.length < s.config.limit)
    (full : s.config.active < activeCount (issue b r :: b.held)) :
    check b r = some .liveLimit := by
  unfold check
  dsimp only
  rw [ite_eq_right (by simp [fresh]), ite_eq_right (by simp [openOp]),
    ite_eq_right (by simp [auth]), ite_eq_right (by simp [legal]),
    ite_eq_right (by simp only [List.length_cons]; omega), ite_eq_left full]

/-- With every earlier bound satisfied, any configured transition cap strictly below the overlap
count refuses the request as `overlapLimit`. -/
theorem check_overlapLimit (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (openOp : b.operations.closed r = false) (auth : authorized s r = true)
    (legal : callable r = true) (space : b.held.length < s.config.limit)
    (alive : activeCount (issue b r :: b.held) ≤ s.config.active) (cap : Nat)
    (capped : s.config.reconnects = some cap) (over : cap < overlap (issue b r :: b.held)) :
    check b r = some .overlapLimit := by
  unfold check
  dsimp only
  rw [ite_eq_right (by simp [fresh]), ite_eq_right (by simp [openOp]),
    ite_eq_right (by simp [auth]), ite_eq_right (by simp [legal]),
    ite_eq_right (by simp only [List.length_cons]; omega), ite_eq_right (by omega),
    ite_eq_left (by simp [capped, over])]

/-- `overlapLimit` is reported for exactly a request that passes every earlier check and exceeds
some configured transition cap. -/
theorem check_overlapLimit_iff (b : Book s p) (r : Request) :
    check b r = some .overlapLimit ↔
      duplicate b r = false ∧ b.operations.closed r = false ∧ authorized s r = true ∧
      callable r = true ∧ b.held.length < s.config.limit ∧
      activeCount (issue b r :: b.held) ≤ s.config.active ∧
      ∃ cap, s.config.reconnects = some cap ∧ cap < overlap (issue b r :: b.held) := by
  constructor
  · intro h
    unfold check at h
    dsimp only at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i dup closed auth legal peak liveCap over
    simp only [List.length_cons] at peak
    cases capped : s.config.reconnects with
    | none => simp [capped] at over
    | some cap =>
      simp only [capped, Option.any_some, decide_eq_true_eq] at over
      exact ⟨by simpa using dup, by simpa using closed, by simpa using auth,
        by simpa using legal, by omega, by omega, cap, rfl, over⟩
  · rintro ⟨fresh, openOp, auth, legal, space, alive, cap, capped, over⟩
    exact check_overlapLimit b r fresh openOp auth legal space alive cap capped over

/-- Overlap boundary: a transition count equal to the configured cap passes the local checks,
so only a strictly greater count is refused. -/
theorem check_overlap_at_cap (b : Book s p) (r : Request) (fresh : duplicate b r = false)
    (openOp : b.operations.closed r = false) (auth : authorized s r = true)
    (legal : callable r = true) (space : b.held.length < s.config.limit)
    (alive : activeCount (issue b r :: b.held) ≤ s.config.active) (cap : Nat)
    (capped : s.config.reconnects = some cap) (tie : overlap (issue b r :: b.held) ≤ cap) :
    check b r = none := by
  unfold check
  dsimp only
  rw [ite_eq_right (by simp [fresh]), ite_eq_right (by simp [openOp]),
    ite_eq_right (by simp [auth]), ite_eq_right (by simp [legal]),
    ite_eq_right (by simp only [List.length_cons]; omega), ite_eq_right (by omega),
    ite_eq_right (by simp [capped]; omega)]

/-- A configuration without a transition cap never refuses as `overlapLimit`. -/
theorem check_uncapped (b : Book s p) (r : Request) (uncapped : s.config.reconnects = none) :
    check b r ≠ some .overlapLimit := by
  intro h
  obtain ⟨_, _, _, _, _, _, cap, capped, _⟩ := (check_overlapLimit_iff b r).mp h
  rw [uncapped] at capped
  cases capped

/-- The local refusal vocabulary is closed: `check` never reports a provider failure or an
invalid ticket. -/
theorem check_closed_vocabulary (b : Book s p) (r : Request) (f : Failure)
    (h : check b r = some f) :
    f = .duplicate ∨ f = .closed ∨ f = .outside ∨ f = .precheck ∨ f = .peak ∨
      f = .liveLimit ∨ f = .overlapLimit := by
  unfold check at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  all_goals simp

end UPProtocol.Basics.Heap
