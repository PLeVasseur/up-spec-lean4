import UPProtocol.Spec.Basics.Ownership

/-!
# Storage, leases and post-return access

## Main definitions
`ownedSend` separates storage identities. `step` updates one route and slot.

## Main theorems
`run_safe`, `lease_protects`, `release_revokes`, `other_slot` and `owned_failure`.

## up-spec References
basics/ownership.adoc:90–147, `req~sdk-owned-frame-held-not-reused~3`,
`req~sdk-owned-frame-held-not-ended~3`, up-l1/bindings/zerocopy.adoc,
up-l1/utransport-zerocopy/overview-slots-and-send.adoc:815–826,
`req~utransport-zerocopy-send-failure-slot-back~2`,
up-l1/utransport-owned/overview-and-send.adoc, `req~utransport-owned-send-no-access-after~1`.
-/

namespace UPProtocol.Basics.Ownership

/-- Neither outcome retains binding access to any original address. -/
theorem no_original_access (i j n : Nat) (m : UMessage) (ok : Bool) :
    (ownedSend i j m ok).accessible (.original n) = none := by
  cases ok <;> simp [ownedSend]

/-- Success consumes the handle and exposes the exact copy at a disjoint address. -/
theorem owned_success (i j : Nat) (m : UMessage) :
    (ownedSend i j m true).returned = none ∧
    (ownedSend i j m true).accessible (.copy j) = some m ∧
    Storage.original i ≠ .copy j := by simp [ownedSend]

/-- Failure gives back the original address, all metadata, presence and every payload byte. -/
theorem owned_failure (i j : Nat) (m : UMessage) :
    (ownedSend i j m false).returned = some (.original i, m) ∧
    ∀ a, (ownedSend i j m false).accessible a = none := by simp [ownedSend]

/-- Live handles belong to this key and generation. Writers have no competing references.
Decoded values are independent, addressed by their producing key and a past serial. -/
def safe (k : Key) (s : Slot) : Prop :=
  (∀ a, s.phase = .writing a → s.queued = 0 ∧ s.live = [] ∧ s.pending = []) ∧
  (∀ t ∈ s.live, t.key = k ∧ t.generation = s.generation ∧ t.serial < s.next) ∧
  (∀ p ∈ s.decoded, p.1.key = k ∧ p.1.serial < s.next) ∧
  (∀ t ∈ s.live, ∀ u ∈ s.live, t.serial = u.serial → t = u)

/-- Each accepted event preserves write exclusion, decoded provenance and tenure uniqueness. -/
theorem step_safe (k : Key) (s s' : Slot) (e : Event) (inv : safe k s)
    (h : apply? k s e = some s') : safe k s' := by
  obtain ⟨wr, live, cells, unique⟩ := inv
  cases e <;> simp [apply?, reusable, writer] at h
  all_goals
    obtain ⟨cond, rfl⟩ := h
    simp [safe, ticket]
    grind

/-- Execution from an empty slot preserves all four invariants for every successful prefix. -/
theorem run_safe (k : Key) (events : List Event) (s' : Slot)
    (h : run k {} events = some s') : safe k s' := by
  suffices ∀ s, safe k s → run k s events = some s' → safe k s' by
    exact this {} (by simp [safe]) h
  clear h
  induction events with
  | nil => intro s inv hs; cases hs; exact inv
  | cons e es ih =>
    intro s inv hs
    change (apply? k s e).bind (fun next => run k next es) = some s' at hs
    obtain ⟨next, ok, rest⟩ := Option.bind_eq_some_iff.mp hs
    exact ih next (step_safe k s next e inv ok) rest

/-- Any live lease, queued reference or deferred return blocks a fresh grant. -/
theorem lease_protects (k : Key) (s : Slot) (a : Nat)
    (held : s.live ≠ [] ∨ s.pending ≠ [] ∨ 0 < s.queued) :
    apply? k s (.grant a) = none := by
  simp [apply?, reusable]
  grind

/-- Resolving a send, including an error after exposure, changes no backing or lease. -/
theorem finish_preserves (k : Key) (s : Slot) (h : s.phase = .publishing) (c : UCode) :
    apply? k s (.finish s.generation c) = some { s with phase := .idle, outcome := some c } := by
  simp [apply?, h]

/-- Only grant and write can mutate the backing, and both are impossible under a live lease. -/
theorem immutable (k : Key) (s s' : Slot) (e : Event) (inv : safe k s)
    (held : s.live ≠ []) (h : apply? k s e = some s') : s'.frame = s.frame := by
  have blocked (a : Nat) : s.phase ≠ .writing a := fun hw => held ((inv.1 a hw).2.1)
  cases e <;> simp [apply?, writer, blocked, reusable, held] at h <;> grind

/-- Releasing a tenure revokes reads and repeated releases immediately, even when deferred. -/
theorem release_revokes (k : Key) (s s' : Slot) (a : Nat) (t : Token) (d : Bool)
    (h : apply? k s (.release a t d) = some s') :
    read? s' a t = none ∧ apply? k s' (.release a t d) = none := by
  simp only [apply?] at h
  split at h
  · cases h
    simp [read?, apply?]
  · contradiction

/-- A new delivery cannot revive a revoked older serial, even to the same principal. -/
theorem stale_delivery (k : Key) (s s' : Slot) (a : Nat) (t : Token) (old : t.serial < s.next)
    (gone : t ∉ s.live) (h : apply? k s (.deliver a) = some s') : t ∉ s'.live := by
  simp only [apply?] at h
  split at h
  · cases h
    simp [gone, ticket]
    grind
  · contradiction

/-- A decoded cell cannot be read under another receiver's identity. -/
theorem decoded_exclusive (s : Slot) (a : Nat) (t : Token) (h : a ≠ t.receiver) :
    decoded? s a t = none := by simp [decoded?, h]

/-- A different route or slot retains all backing and decoded cells on every event. -/
theorem other_slot (store : Store) (k j : Key) (e : Event) (h : j ≠ k) :
    step store k e j = store j := by simp [step, h]

/-- A revoked past serial remains revoked after every accepted action. -/
theorem stale_step (k : Key) (s u : Slot) (t : Token) (e : Event)
    (old : t.serial < s.next) (gone : t ∉ s.live) (h : apply? k s e = some u) :
    t.serial < u.next ∧ t ∉ u.live := by
  cases e <;> simp [apply?] at h
  all_goals
    obtain ⟨_, rfl⟩ := h
    simp [ticket, gone] <;> grind

/-- A released token can never read or release a later delivery, even after slot reuse. -/
theorem revoked_forever (k : Key) (s u : Slot) (t : Token) (es : List Event)
    (old : t.serial < s.next) (gone : t ∉ s.live) (h : run k s es = some u) :
    read? u t.receiver t = none ∧ apply? k u (.release t.receiver t false) = none := by
  induction es generalizing s with
  | nil => cases h; simp [read?, apply?, gone]
  | cons e rest ih =>
    change (apply? k s e).bind (fun a => run k a rest) = some u at h
    obtain ⟨next, ok, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨older, stillGone⟩ := stale_step k s next t e old gone ok
    exact ih next older stillGone tail

/-- With an outstanding reference the error consumes the sender but grants nobody write access. -/
theorem exposed_failure (k : Key) (s : Slot) (c : UCode) (a : Nat)
    (pub : s.phase = .publishing) (held : s.live ≠ []) :
    run k s [.finish s.generation c, .grant a] = none := by
  simp [run, List.foldlM_cons, apply?, pub, reusable, held]

/-- Once the final reference drains there is a successful next tenure. -/
theorem reuse_after_return (k : Key) (s : Slot) (a : Nat) (idle : s.phase = .idle)
    (empty : s.live = []) (returned : s.pending = []) (queue : s.queued = 0) :
    ∃ u, apply? k s (.grant a) = some u ∧ u.generation = s.generation + 1 ∧
      u.phase = .writing a ∧ u.decoded = s.decoded := by
  simp [apply?, reusable, idle, empty, returned, queue]

/-- With queues drained, permits the next grant exactly after leases and returns end. -/
theorem failed_reuse (k : Key) (s : Slot) (c : RefusalCode) (a : Nat)
    (pub : s.phase = .publishing) (drained : s.queued = 0) :
    (run k s [.finish s.generation c.val, .grant a]).isSome ↔ s.live = [] ∧ s.pending = [] := by
  simp [run, List.foldlM_cons, apply?, pub, reusable, drained, apply_ite Option.isSome]

/-- After failure no lease or return exists yet, but a queued frame still blocks reuse
(`req~utransport-zerocopy-send-failure-no-early-regrant~1`). -/
theorem queued_after_failure :
    let key : Key := ⟨1, 2⟩
    let msg : UMessage := ⟨some {
      kind := .publish, id := some ⟨28672, 2^63⟩,
      source := some ⟨"", 1, 1, 1, 32768⟩, encoding := some 0 }, some [42]⟩
    let visible := [Event.grant 2, .write 2 1 msg, .expose 2 1 1, .finish 1 .unavailable]
    canSend msg ∧
    (run key {} visible).any (fun s => s.live.isEmpty && s.pending.isEmpty && !reusable s) ∧
    (run key {} (visible ++ [.deliver 9])).any
      (fun s => decide (read? s 9 ⟨key, 1, 0, 9⟩ = some msg)) ∧
    (run key {} (visible ++ [.discard, .grant 5])).isSome := by decide

end UPProtocol.Basics.Ownership
