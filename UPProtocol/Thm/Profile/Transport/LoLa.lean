import UPProtocol.Spec.Profile.Transport.LoLa

/-!
# Profile LoLa proofs: metadata admission, Rust fixed slots, budgets and completions

A single pull consumes at most the setup allowance. Each queue acquisition advances
the generation once. A retained revisit consumes one inspection without allocating a
second identity. Every live owner has a return credit until completion.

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
open UPProtocol.Profile.Transport.Routes

/-- Check two wins even when the physical length or the route also conflicts. -/
theorem fields_first (r : Route) (parse : Bytes → Option Metadata.Decoded)
    (t : Metadata.Transfer) (d : Metadata.Decoded) (parsed : parse t.metadata = some d)
    (format : d.format = r.metadataFormat) (invalid : Metadata.fieldsFor .receive d = false) :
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
  have fixed : cfg.core.handle.route.fixed = true := cfg.profileChecked.2.2.2.1 rust
  by_cases same : a.slot.length = a.request
  · exact same
  · simp [encode, agrees, fixed, same, guard] at ok
    contradiction

/-- Every admitted LoLa `ProfileSetup` guarantees that `returnLimit`
covers every admitted owner (`ownerLimit ≤ returnLimit`). -/
theorem setup_enforces_return_covers_owners (cfg : ProfileSetup) :
    cfg.budget.ownerLimit ≤ cfg.budget.returnLimit := by
  exact cfg.profileChecked.2.2.2.2.2.2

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

/-- Method denial precedes even retained lookup. Neither branch consumes a sample. -/
theorem denied_unchanged (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (s : Receiver cfg) (id : Nat) (flag : Bool)
    (denied : cfg.handle.receiveStatus .zeroCopy .pull ≠ .ok) :
    let reason := Result.denied (cfg.handle.receiveStatus .zeroCopy .pull)
    pull cfg parse flag s = (reason, s) ∧ revisit cfg parse s id = some (reason, s) := by
  simp [pull, revisit, denied]

/-- Pull refuses before acquisition when owner credit is exhausted. -/
theorem pull_respects_owner_limit (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (noMatch : Bool) (s : Receiver cfg) (bs : Bytes) (tail : List Bytes)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok)
    (hq : s.queue = bs :: tail) (full : chargedOwners s ≥ cfg.budget.ownerLimit) :
    pull cfg parse noMatch s = (.ownerLimit, s) := by
  have hw := cfg.profileChecked.2.2.2.2.2.1
  have bounded : ∀ k, 0 < k → ∀ h : k ≤ cfg.budget.workLimit,
      pullLoop cfg parse noMatch allowed s k h = (.ownerLimit, s) := by
    intro k pos h
    cases k with
    | zero => contradiction
    | succ n => simp [pullLoop, hq, full]
  simp only [pull, allowed, ↓reduceDIte]
  exact bounded _ hw _

private theorem pullLoop_preserves_owner_bound (cfg : ProfileSetup)
    (parse : Bytes → Option Metadata.Decoded) (noMatch : Bool)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok)
    (n : Nat) (bound : n ≤ cfg.budget.workLimit) (s : Receiver cfg)
    (hs : chargedOwners s ≤ cfg.budget.ownerLimit) :
    let t := (pullLoop cfg parse noMatch allowed s n bound).2
    chargedOwners t ≤ cfg.budget.ownerLimit ∧ t.next ≤ s.next + n ∧ t.releases = s.releases := by
  induction n generalizing s with
  | zero => exact ⟨hs, Nat.le_refl _, rfl⟩
  | succ n ih =>
    dsimp only [pullLoop]
    cases hq : s.queue with
    | nil => exact ⟨hs, Nat.le_add_right _ _, rfl⟩
    | cons bs tail =>
      by_cases full : chargedOwners s ≥ cfg.budget.ownerLimit
      · simp [full, hs]
      simp only [full, ↓reduceIte]
      have room : chargedOwners s + 1 ≤ cfg.budget.ownerLimit := by omega
      split
      · refine ⟨?_, ?_, rfl⟩
        · simp only [chargedOwners, List.length_cons] at room ⊢
          omega
        · dsimp only
          omega
      · rw [Nat.add_comm n 1, ← Nat.add_assoc]
        apply ih
        simp only [chargedOwners, List.length_cons] at room ⊢
        omega
      · rw [Nat.add_comm n 1, ← Nat.add_assoc]
        apply ih
        simp only [chargedOwners, List.length_cons] at room ⊢
        omega

/-- Every acquisition consumes one unit (the generation advances), including refusals.
Only actual completion may change either observer count. -/
theorem pull_preserves_bounds (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (noMatch : Bool) (s : Receiver cfg)
    (hBound : chargedOwners s ≤ cfg.budget.ownerLimit) :
    let t := (pull cfg parse noMatch s).2
    chargedOwners t ≤ cfg.budget.ownerLimit ∧ t.pending.length ≤ cfg.budget.returnLimit ∧
      t.next ≤ s.next + cfg.budget.workLimit ∧ t.releases = s.releases := by
  have cov := setup_enforces_return_covers_owners cfg
  dsimp only [pull]
  split
  · rename_i ok
    obtain ⟨owners, work⟩ := pullLoop_preserves_owner_bound cfg parse noMatch ok
      cfg.budget.workLimit (Nat.le_refl _) s hBound
    refine ⟨owners, ?_, work⟩
    unfold chargedOwners at owners
    omega
  · refine ⟨hBound, ?_, Nat.le_add_right _ _, rfl⟩
    unfold chargedOwners at hBound
    dsimp only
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

/-- One retained inspection plus the number of new acquisitions fits the same budget.
A method denial consumes no work. No branch can complete a return. -/
theorem revisit_preserves_bounds (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (s s' : Receiver cfg) (id : Nat) (res : Result)
    (hBound : chargedOwners s ≤ cfg.budget.ownerLimit)
    (ok : revisit cfg parse s id = some (res, s')) :
    chargedOwners s' ≤ cfg.budget.ownerLimit ∧ s'.pending.length ≤ cfg.budget.returnLimit ∧
      s'.next + 1 ≤ s.next + cfg.budget.workLimit ∧ s'.releases = s.releases := by
  have cov := setup_enforces_return_covers_owners cfg
  have pos := cfg.profileChecked.2.2.2.2.2.1
  unfold revisit at ok
  split at ok
  · rename_i allowed
    simp only [Bind.bind, Option.bind, guard, pure] at ok
    cases hLook : s.retained.lookup id with
    | none => simp [hLook] at ok
    | some pair =>
      obtain ⟨route, bs⟩ := pair
      simp only [hLook] at ok
      split at ok <;> try contradiction
      have dec := filter_lookup_some_lt s.retained id (route, bs) hLook
      split at ok
      · cases ok
        simp only [chargedOwners, List.length_cons] at hBound ⊢
        exact ⟨by omega, by omega, by omega, trivial⟩
      · rename_i why _
        let pending : Receiver cfg := { s with
          retained := s.retained.filter (·.1 != id)
          pending := (id, bs) :: s.pending
          counts := (route, why) :: s.counts }
        have owns : chargedOwners pending ≤ cfg.budget.ownerLimit := by
          simp only [pending, chargedOwners, List.length_cons] at hBound ⊢
          omega
        have post := pullLoop_preserves_owner_bound cfg parse false allowed
          (cfg.budget.workLimit - 1) (Nat.sub_le _ _) pending owns
        have eq : pullLoop cfg parse false allowed pending (cfg.budget.workLimit - 1)
            (Nat.sub_le _ _) = (res, s') := Option.some.inj ok
        rw [eq] at post
        dsimp only [pending] at post
        refine ⟨post.1, ?_, ?_, post.2.2⟩
        · unfold chargedOwners at post
          omega
        · omega
  · cases ok
    unfold chargedOwners at hBound ⊢
    exact ⟨hBound, by omega, by omega, rfl⟩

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
    s'.releases.element = s.releases.element + 1 ∧
    s'.releases.binding = s.releases.binding + 1 ∧
    complete s' id = none := by
  unfold complete at ok
  simp only [Bind.bind, Option.bind, guard, pure] at ok
  split at ok; · contradiction
  split at ok; · contradiction
  cases ok
  refine ⟨rfl, rfl, rfl, ?_⟩
  have dead : (s.pending.filter (·.1 != id)).lookup id = none := by
    simp [List.lookup_eq_none_iff]
    grind
  simp [complete, guard, dead]

/-- Neither a voluntary release nor a discarded retained sample is a completion. -/
theorem request_not_counted {cfg : ProfileSetup} (s t : Receiver cfg) (id : Nat)
    (ok : release s id = some t ∨ discard s id = some t ∨ forget s id = some t) :
    t.releases = s.releases ∧ t.completions = s.completions := by
  rcases ok with ok | ok | ok <;>
    simp only [release, discard, forget, Bind.bind, Option.bind, guard, pure] at ok <;>
    repeat' first | contradiction | split at ok | cases ok <;> exact ⟨rfl, rfl⟩

/-- Eligibility depends on the setup-bounded pending ledger and issued generation.
Neither prior observation count nor any lifetime trace enters the decision. -/
theorem complete_eligible {cfg : ProfileSetup} (s : Receiver cfg) (id : Nat) :
    (complete s id).isSome = true ↔
      s.pending.length ≤ cfg.budget.returnLimit ∧ id < s.next ∧
      (s.pending.lookup id).isSome = true := by
  by_cases within : s.pending.length ≤ cfg.budget.returnLimit
  · by_cases issued : id < s.next
    · cases present : s.pending.lookup id <;> simp [complete, guard, within, issued, present]
    · simp [complete, guard, within, issued]
  · simp [complete, guard, within]

private def fixture : Route :=
  { number := 11, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .zeroCopy,
    maxBytes := 32, depth := 2, fixed := true, encoding := 1 }

private def sampleMsg : Message :=
  { id := ⟨0x01930000000071E6, 0x9342EF17E6C3D410⟩, kind := .publish,
    source := fixture.source, encoding := some 1, payload := some [7] }

private def rawSample (hint : Uri) (tag : UInt8) : Bytes :=
  let p := partsOf { sampleMsg with source := hint } [tag]
  assemble p (header p 64 8)

private def parseSample (bs : Bytes) : Option Metadata.Decoded :=
  if bs == [1] then some { attributes := { sampleMsg with payload := none }, present := some true }
  else none

private def trial (fuel : Nat) (delivery := Delivery.pull)
    (methods : List Delivery := [.pull]) : Option ProfileSetup := do
  let ph ← admitProfileRoute .receive { fixture with delivery }
    { storage := .zeroCopy, methods }
  rustSetup ph { metadata := 8, payload := 32, alignment := 8 } 64 [] ⟨2, fuel, 2⟩

/- A send-only admission, an explicit metadata opt-out and a zero work limit all fail. -/
#guard
  let cap : Capability := { storage := .zeroCopy }
  let r : Limits := { metadata := 1, payload := 32, alignment := 8 }
  (admitProfileRoute .sendOnly fixture cap).any (fun h =>
    (rustSetup h r 64 [] ⟨2, 1, 2⟩).isNone) &&
  (admitProfileRoute .receive fixture cap).any (fun h =>
    (rustSetup h { r with metadataRequired := false } 64 [] ⟨2, 1, 2⟩).isNone) &&
  (trial 0).isNone

/- A legal queue of depth two can spend only one inspection at this setup. -/
#guard (trial 1).any fun cfg =>
  let good := rawSample fixture.source 1
  let (res, t) := pull cfg parseSample false { queue := [[], good] }
  res == .workLimit && t.queue == [good] && t.pending == [(0, [])] && t.next == 1 &&
    (complete (cfg := cfg) { t with pending := [(0, []), (1, []), (2, [])] } 0).isNone

private def deniedTrace (methods : List Delivery) (expected : UCode) : Bool :=
  (trial 2 .retained methods).any fun cfg =>
    let s : Receiver cfg := { queue := [[0]] }
    pull cfg parseSample false s == (.denied expected, s) &&
      revisit cfg parseSample s 0 == some (.denied expected, s)

/-- Availability differs from selection. Neither denial can dequeue even a bad header. -/
theorem method_controls :
    deniedTrace [.retained] .unimplemented = true ∧
    deniedTrace [.pull, .retained] .failedPrecondition = true := by decide +kernel

private def retainedTrace (fuel : Nat) (tag : UInt8) : Bool :=
  (trial fuel).any fun cfg =>
    let bs := rawSample { fixture.source with authority := "device2" } tag
    let good := rawSample fixture.source 1
    let start : Receiver cfg := { queue := [bs] }
    let first := pull cfg parseSample true start
    first.2.retained == [(0, 11, bs)] &&
    (revisit cfg parseSample { first.2 with queue := [good] } 0).any fun (res, after) =>
      after.retained.isEmpty && after.releases == {} &&
      if tag == 1 then
        res == .frame 0 sampleMsg && after.held == [(0, bs)] && after.queue == [good]
      else
        after.pending == [(0, bs)] && after.counts == [(11, .element .decode)] &&
        if fuel == 1 then res == .workLimit && after.queue == [good] && after.next == 1
        else res == .frame 1 sampleMsg && after.held == [(1, good)] && after.next == 2 &&
          (complete after 0).any fun done =>
            done.releases == ⟨1, 1⟩ && (complete done 0).isNone && (complete done 2).isNone

/- Same decoder throughout. Revisit delivers the exact retained acquisition, or charges
its refusal once and delivers the next queued sample precisely when credit remains. -/
#guard retainedTrace 1 1
#guard retainedTrace 1 0
#guard retainedTrace 2 0

end UPProtocol.Profile.Transport.LoLa
