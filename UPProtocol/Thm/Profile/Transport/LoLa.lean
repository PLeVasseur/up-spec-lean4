import UPProtocol.Spec.Profile.Transport.LoLa

/-!
# Profile LoLa proofs: metadata admission, Rust fixed slots, budgets and completions

Preserves moved profile theorems (`fields_first`, `refusal_hides_payload`, `rust_length`,
`discard_once`) and proves (setup-fixed owner/work budgets with forgotten owners),
 (actor-specific completion observations on `complete`), and /
(setup return coverage `ownerLimit ≤ returnLimit`, bounded pending returns through `pull`
and `revisit`, and guaranteed submission on `release`/`discard`).

## Main theorems

* `fields_first`, `refusal_hides_payload`, `rust_length`, `discard_once`
* `setup_enforces_return_covers_owners`, `pull_respects_owner_limit`,
  `pull_preserves_bounds`, `revisit_preserves_bounds`, `release_always_succeeds`,
  `complete_emits_observation_once`
-/

namespace UPProtocol.Profile.Transport.LoLa

open UPProtocol.Transport
open UPProtocol.Transport.LoLa
open UPProtocol.Profile.Transport.Metadata

/-- Check two wins even when the physical length or the route also conflicts. -/
theorem fields_first (r : Route) (parse : Bytes → Option Metadata.Decoded)
    (t : Metadata.Transfer) (d : Metadata.Decoded) (parsed : parse t.metadata = some d)
    (format : d.format = r.metadataFormat) (invalid : Metadata.fields d = false) :
    handBack r parse t = .error .required := by
  simp [handBack, Metadata.admission, Metadata.admissionFor, parsed, format, invalid]

/-- Every refusal propagates without requesting a view, independently of payload bytes. -/
theorem refusal_hides_payload (d : Except Metadata.Failure Metadata.Decoded)
    (c : Metadata.Failure) (bad : d = .error c) (slice : Unit → Bytes) :
    Metadata.view d slice = .error c := by rw [bad]; rfl

/-- The Rust admission evidence forces the fixed branch and the original length. -/
theorem rust_length (cfg : ProfileSetup) (a : Acquisition cfg.core)
    (rust : cfg.profile = .rust) (ok : (encode a).isSome) :
    a.slot.length = a.request := by
  have fixed := cfg.profileChecked
  simp [rust] at fixed
  by_cases same : a.slot.length = a.request
  · exact same
  · simp [encode, agrees, fixed.1.1.1, same, guard] at ok
    contradiction

/-- Every admitted LoLa `ProfileSetup` guarantees that `returnLimit`
covers every admitted owner (`ownerLimit ≤ returnLimit`). -/
theorem setup_enforces_return_covers_owners (cfg : ProfileSetup) :
    cfg.budget.ownerLimit ≤ cfg.budget.returnLimit := by
  have h := cfg.profileChecked
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Discard removes the identity and charges the holding route, regardless of the hint. -/
theorem discard_once {cfg : ProfileSetup} (s : Receiver cfg) (id route : Nat) (bs : Bytes)
    (kept : s.retained.lookup id = some (route, bs))
    (room : s.pending.length < cfg.budget.returnLimit) :
    ∃ a, discard s id = some a ∧ a.counts = (route, .retainedLoss) :: s.counts ∧
      discard a id = none := by
  have dead : (s.retained.filter (·.1 != id)).lookup id = none := by
    simp [List.lookup_eq_none_iff]
    grind
  refine ⟨{ s with
    retained := s.retained.filter (·.1 != id)
    pending := (id, bs) :: s.pending
    counts := (route, .retainedLoss) :: s.counts }, ?_, rfl, ?_⟩
  · simp [discard, kept, room, guard]
  · simp [discard, dead]

/-- Pull refuses immediately when setup-fixed `ownerLimit` is reached (including pending
and forgotten owners). -/
theorem pull_respects_owner_limit (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (noMatch : Bool) (s : Receiver cfg) (bs : Bytes) (tail : List Bytes)
    (hq : s.queue = bs :: tail) (full : chargedOwners s ≥ cfg.budget.ownerLimit) :
    pull cfg parse noMatch s = (.ownerLimit, s) := by
  have hw : 0 < cfg.budget.workLimit := by
    have h := cfg.profileChecked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  simp [pull, hk, pullLoop, hq, full]

private theorem pullLoop_preserves_owner_bound (cfg : ProfileSetup)
    (parse : Bytes → Option Metadata.Decoded) (noMatch : Bool) :
    ∀ (steps : Nat) (s : Receiver cfg),
      chargedOwners s ≤ cfg.budget.ownerLimit →
      chargedOwners (pullLoop cfg parse noMatch s steps).2 ≤ cfg.budget.ownerLimit
  | 0, s, hs => hs
  | n + 1, s, hs => by
    unfold pullLoop
    cases hq : s.queue with
    | nil => exact hs
    | cons bs tail =>
      by_cases hfull : chargedOwners s ≥ cfg.budget.ownerLimit
      · simp [hfull, hs]
      · simp only [hfull, ↓reduceIte]
        have hlt : chargedOwners s + 1 ≤ cfg.budget.ownerLimit := by omega
        split
        · simp only [chargedOwners, List.length_cons] at hlt ⊢; omega
        · exact pullLoop_preserves_owner_bound cfg parse noMatch n _ (by
            simp only [chargedOwners, List.length_cons] at hlt ⊢; omega)
        · exact pullLoop_preserves_owner_bound cfg parse noMatch n _ (by
            simp only [chargedOwners, List.length_cons] at hlt ⊢; omega)

/-- `pull` preserves BOTH `chargedOwners ≤ ownerLimit` and
`pending.length ≤ returnLimit` across arbitrary work steps and refused samples. -/
theorem pull_preserves_bounds (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (noMatch : Bool) (s : Receiver cfg)
    (hBound : chargedOwners s ≤ cfg.budget.ownerLimit) :
    let s' := (pull cfg parse noMatch s).2
    chargedOwners s' ≤ cfg.budget.ownerLimit ∧ s'.pending.length ≤ cfg.budget.returnLimit := by
  have h1 := pullLoop_preserves_owner_bound cfg parse noMatch cfg.budget.workLimit s hBound
  have hCov := setup_enforces_return_covers_owners cfg
  refine ⟨h1, ?_⟩
  simp only [pull, chargedOwners] at h1 ⊢
  omega

private theorem filter_lookup_some_lt {α : Type} (xs : List (Nat × α)) (id : Nat) (v : α)
    (h : xs.lookup id = some v) :
    (xs.filter (·.1 != id)).length + 1 ≤ xs.length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases x with
    | mk k a =>
      by_cases hk : id = k
      · subst hk
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        have hsub := List.length_filter_le (fun p : Nat × α => p.1 != id) xs
        omega
      · have hne : (id == k) = false := beq_false_of_ne hk
        simp only [List.lookup_cons, hne] at h
        have hkeep : (k != id) = true := bne_iff_ne.mpr (Ne.symm hk)
        simp only [List.filter_cons, hkeep, ↓reduceIte, List.length_cons]
        have := ih h
        omega

/-- `revisit` carries the retained sample's pre-reserved return position
and preserves both `chargedOwners ≤ ownerLimit` and `pending.length ≤ returnLimit`. -/
theorem revisit_preserves_bounds (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (s s' : Receiver cfg) (id : Nat) (res : Result)
    (hBound : chargedOwners s ≤ cfg.budget.ownerLimit)
    (ok : revisit cfg parse s id = some (res, s')) :
    chargedOwners s' ≤ cfg.budget.ownerLimit ∧ s'.pending.length ≤ cfg.budget.returnLimit := by
  have hCov := setup_enforces_return_covers_owners cfg
  unfold revisit at ok
  simp only [Bind.bind, Option.bind, guard, pure] at ok
  cases hLook : s.retained.lookup id with
  | none => simp [hLook] at ok
  | some pair =>
    obtain ⟨route, bs⟩ := pair
    simp only [hLook] at ok
    split at ok; · contradiction
    cases hInsp : inspect cfg.core.limits cfg.core.base bs with
    | none => simp [hInsp] at ok
    | some f =>
      simp only [hInsp] at ok
      have hDec := filter_lookup_some_lt s.retained id (route, bs) hLook
      split at ok
      · simp only [Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, rfl⟩ := ok
        simp only [chargedOwners, List.length_cons] at hBound ⊢
        omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, rfl⟩ := ok
        simp only [chargedOwners, List.length_cons] at hBound ⊢
        omega

/-- Every held live owner in a bounded receiver can always submit its
deferred return via `release` without failing for lack of return room. -/
theorem release_always_succeeds {cfg : ProfileSetup} (s : Receiver cfg) (id : Nat) (bs : Bytes)
    (hBound : chargedOwners s ≤ cfg.budget.ownerLimit)
    (held : s.held.lookup id = some bs) :
    ∃ s', release s id = some s' ∧
      chargedOwners s' ≤ cfg.budget.ownerLimit ∧
      s'.pending.length ≤ cfg.budget.returnLimit := by
  have hCov := setup_enforces_return_covers_owners cfg
  have hHeldPos : 1 ≤ s.held.length := by
    have := filter_lookup_some_lt s.held id bs held
    omega
  have hRoom : s.pending.length < cfg.budget.returnLimit := by
    simp only [chargedOwners] at hBound
    omega
  have hDec := filter_lookup_some_lt s.held id bs held
  refine ⟨{ s with held := s.held.filter (·.1 != id), pending := (id, bs) :: s.pending },
    ?_, ?_, ?_⟩
  · simp [release, held, hRoom, guard]
  · simp only [chargedOwners, List.length_cons] at hBound ⊢; omega
  · simp only [List.length_cons]; omega

/-- Completing a LoLa pending return removes it and emits one identifiable completion
observation that cannot be duplicated. -/
theorem complete_emits_observation_once {cfg : ProfileSetup} (s s' : Receiver cfg) (id : Nat)
    (ok : complete s id = some s') :
    s'.completions = ⟨id, cfg.core.handle.route.number⟩ :: s.completions ∧
    complete s' id = none := by
  unfold complete at ok
  simp only [Bind.bind, Option.bind, guard, pure] at ok
  split at ok; · contradiction
  split at ok; · contradiction
  cases ok
  refine ⟨rfl, ?_⟩
  simp [complete, guard]

end UPProtocol.Profile.Transport.LoLa
