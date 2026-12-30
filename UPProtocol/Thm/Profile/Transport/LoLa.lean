import UPProtocol.Spec.Profile.Transport.LoLa

/-!
# Profile LoLa proofs: metadata admission, Rust fixed slots, budgets and completions

A single pull consumes at most the setup allowance. Each queue acquisition advances
the generation once. A retained revisit consumes one inspection without allocating a
second identity. Every live owner has a return credit until completion. A registered
callable without a documented no-use point can never be freed, whatever the custody state.

## Main theorems

* `fields_first`, `refusal_hides_payload`, `rust_length`, `discard_once`
* `setup_enforces_return_covers_owners`, `pull_respects_owner_limit`,
  `pull_preserves_bounds`, `revisit_preserves_bounds`, `release_always_succeeds`,
  `complete_emits_observation_once`, `complete_future_refused`, `complete_frame`
* `no_point_never_free`, `no_point_never_free_idle`, `mayFree_custody_independent`,
  `documented_point_kept_until_reached`, `documented_point_reached_frees`
* published minimum validity: `minimum_kept_until_elapsed`,
  `minimum_not_no_use_point`, `mayFree_iff`, `minimum_boundary`, `rt06_regression`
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

/-- Every admitted profile inherits the positive base requirement from neutral setup. -/
theorem profileSupported_positive (h : ProfileHandle) (r : Limits) (base : Nat)
    (others : List Nat) (p : ProfileKind) (b : LoLaBudget)
    (ok : profileSupported h r base others p b) : 0 < base := by
  have maps := ok.1
  simp only [supported, setupMaps, Bool.and_eq_true, decide_eq_true_eq] at maps
  exact maps.2.1.1

/-- Any envelope rejected by checked inspection costs one acquisition and one unit,
even when hint matching is requested. No metadata parser can turn it into a frame. -/
theorem pullLoop_checked_refusal (cfg : ProfileSetup) (bs : Bytes)
    (parse : Bytes → Option Metadata.Decoded) (noMatch : Bool)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok)
    (bad : inspectChecked cfg.core.limits cfg.core.base bs = none)
    (one : 1 ≤ cfg.budget.workLimit) :
    pullLoop cfg parse noMatch allowed { queue := [bs] } 1 one =
      (.workLimit, { queue := [], next := 1, pending := [(0, bs)],
                     counts := [(cfg.core.handle.route.number, .envelope)] }) := by
  have room := cfg.profileChecked.2.2.2.2.1
  simp [pullLoop, chargedOwners, Nat.not_le.mpr room, bad]
  rfl

/-- With exactly one work unit, the same checked refusal on revisit moves the original
charge to pending without issuing another acquisition or exposing a payload. -/
theorem revisit_checked_refusal (cfg : ProfileSetup) (bs : Bytes)
    (parse : Bytes → Option Metadata.Decoded)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok)
    (bad : inspectChecked cfg.core.limits cfg.core.base bs = none)
    (one : cfg.budget.workLimit = 1) :
    let r := cfg.core.handle.route.number
    revisit cfg parse { queue := [], next := 1, retained := [(0, r, bs)] } 0 =
      some (.workLimit, { queue := [], next := 1, pending := [(0, bs)],
                          counts := [(r, .envelope)] }) := by
  have zero : cfg.budget.workLimit - 1 = 0 := by omega
  simp [revisit, allowed, bad, zero, pullLoop, guard]

-- A wildcard source is syntactically valid but cannot pass checked inspection.
#guard
    ((trial 1).any fun cfg =>
      let bs := rawSample { fixture.source with authority := "*" } 1
      let s : Receiver cfg := { queue := [bs] }
      let held : Receiver cfg := { queue := [], next := 1, retained := [(0, 11, bs)] }
      let expected : Receiver cfg :=
        { queue := [], next := 1, pending := [(0, bs)], counts := [(11, .envelope)] }
      (inspect cfg.limits 64 bs).isSome && (inspectChecked cfg.limits 64 bs).isNone &&
        pull cfg parseSample true s == (.workLimit, expected) &&
        revisit cfg parseSample held 0 == some (.workLimit, expected))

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

/-! ### Callable lifetime -/

/-- Without a documented no-use point no receiver state permits freeing the callable or
what it uses, whatever points LoLa has passed and however long it has been registered
(`req~ssr-binding-lola-callback-no-point~1`,
`req~ssr-binding-lola-callback-no-point-uses~1`). -/
theorem no_point_never_free {cfg : ProfileSetup} (c : RegisteredCallable)
    (noPoint : c.noUsePoint = none) (s : Receiver cfg) (reached : List Nat) (elapsed : Nat) :
    mayFree s reached elapsed c = false := by
  simp [mayFree, noPoint]

/-- The drained receiver is no exception: with an empty queue and no pending, retained,
held or forgotten sample, a callable without a documented no-use point still may not be
freed. -/
theorem no_point_never_free_idle {cfg : ProfileSetup} (c : RegisteredCallable)
    (noPoint : c.noUsePoint = none) (reached : List Nat) (elapsed : Nat) :
    mayFree ({ queue := [] } : Receiver cfg) reached elapsed c = false :=
  no_point_never_free c noPoint _ reached elapsed

/-- Custody never decides the free: every pair of receiver states gives the same answer.
No transition of `Receiver`, including draining the last pending return, can make a callable
freeable. -/
theorem mayFree_custody_independent {cfg : ProfileSetup} (s s' : Receiver cfg)
    (reached : List Nat) (elapsed : Nat) (c : RegisteredCallable) :
    mayFree s reached elapsed c = mayFree s' reached elapsed c := rfl

/-- A documented no-use point that LoLa has not yet passed keeps the callable and what it
uses valid, whatever time has elapsed (`req~ssr-binding-lola-callback-documented-point~1`,
`req~ssr-binding-lola-callback-documented-point-uses~1`). -/
theorem documented_point_kept_until_reached {cfg : ProfileSetup} (c : RegisteredCallable)
    (p : Nat) (point : c.noUsePoint = some p) (s : Receiver cfg) (reached : List Nat)
    (elapsed : Nat) (pending : p ∉ reached) :
    mayFree s reached elapsed c = false := by
  simp [mayFree, point, pending]

/-- Once LoLa has passed the documented no-use point and any published minimum validity has
run out, the free is permitted. -/
theorem documented_point_reached_frees {cfg : ProfileSetup} (c : RegisteredCallable)
    (p : Nat) (point : c.noUsePoint = some p) (s : Receiver cfg) (reached : List Nat)
    (elapsed : Nat) (passed : p ∈ reached) (kept : c.minimumElapsed elapsed = true) :
    mayFree s reached elapsed c = true := by
  simp [mayFree, point, passed, kept]

/-- A passed no-use point does not free the callable, or what it uses, before
its published minimum validity has run out (`req~ssr-binding-lola-callback-minimum-kept~3`,
`req~ssr-binding-lola-callback-minimum-uses-kept~1`). -/
theorem minimum_kept_until_elapsed {cfg : ProfileSetup} (c : RegisteredCallable) (m : Nat)
    (minimum : c.minValidity = some m) (s : Receiver cfg) (reached : List Nat) (elapsed : Nat)
    (early : elapsed < m) :
    mayFree s reached elapsed c = false := by
  have : c.minimumElapsed elapsed = false := by
    simp [RegisteredCallable.minimumElapsed, minimum, Nat.not_le.mpr early]
  cases h : c.noUsePoint <;> simp [mayFree, h, this]

/-- A published minimum validity is never a no-use point: without a documented point it frees
nothing, however long the minimum has run
(`req~ssr-binding-lola-callback-minimum-not-no-use-point~1`). -/
theorem minimum_not_no_use_point {cfg : ProfileSetup} (c : RegisteredCallable)
    (noPoint : c.noUsePoint = none) (s : Receiver cfg) (reached : List Nat) (elapsed : Nat) :
    mayFree s reached elapsed c = false :=
  no_point_never_free c noPoint s reached elapsed

/-- Exact free condition: a documented point that has been passed and a minimum that has run
out, both required. -/
theorem mayFree_iff {cfg : ProfileSetup} (s : Receiver cfg) (reached : List Nat)
    (elapsed : Nat) (c : RegisteredCallable) :
    mayFree s reached elapsed c = true ↔
      (∃ p, c.noUsePoint = some p ∧ p ∈ reached) ∧ ∀ m, c.minValidity = some m → m ≤ elapsed := by
  unfold mayFree RegisteredCallable.minimumElapsed
  cases hp : c.noUsePoint <;> cases hm : c.minValidity <;> simp

/-- Boundary pair: with the documented point passed, a minimum of `m + 1` still keeps the
callable at elapsed `m` and frees it at elapsed `m + 1`. -/
theorem minimum_boundary {cfg : ProfileSetup} (s : Receiver cfg) (id p m : Nat) :
    mayFree s [p] m ⟨id, some p, some (m + 1)⟩ = false ∧
      mayFree s [p] (m + 1) ⟨id, some p, some (m + 1)⟩ = true := by
  simp [mayFree, RegisteredCallable.minimumElapsed]

/-- The timing example: no-use point 5 passed at 5 ms with a published 10 ms minimum
keeps the callable at 5 and 9 ms and frees it at 10 ms; without the minimum it frees at 5. -/
theorem rt06_regression {cfg : ProfileSetup} (s : Receiver cfg) :
    mayFree s [5] 5 ⟨2, some 5, some 10⟩ = false ∧ mayFree s [5] 9 ⟨2, some 5, some 10⟩ = false ∧
      mayFree s [5] 10 ⟨2, some 5, some 10⟩ = true ∧ mayFree s [5] 5 ⟨2, some 5, none⟩ = true ∧
      mayFree s [] 10 ⟨2, some 5, some 10⟩ = false ∧
      mayFree s [5] 100 ⟨2, none, some 10⟩ = false := by
  simp [mayFree, RegisteredCallable.minimumElapsed]

/-! ## v0.7.0: completion frame and issued-generation bound -/

/-- A generation that has not been issued yet can never complete, whatever the pending ledger
holds. -/
theorem complete_future_refused {cfg : ProfileSetup} (s : Receiver cfg) (id : Nat)
    (future : s.next ≤ id) : complete s id = none := by
  simp [complete, guard, Nat.not_lt.mpr future]

/-- Completion settles exactly one pending return and nothing else: the queue, retained, held
and forgotten samples and the issued generation are unchanged, the completed generation leaves
the pending ledger, and the live owner charge strictly drops. -/
theorem complete_frame {cfg : ProfileSetup} (s s' : Receiver cfg) (id : Nat)
    (ok : complete s id = some s') :
    s'.queue = s.queue ∧ s'.retained = s.retained ∧ s'.held = s.held ∧
      s'.forgotten = s.forgotten ∧ s'.next = s.next ∧
      s'.pending = s.pending.filter (·.1 != id) ∧ chargedOwners s' < chargedOwners s := by
  unfold complete at ok
  simp only [Bind.bind, Option.bind, guard, pure] at ok
  split at ok; · contradiction
  split at ok; · contradiction
  rename_i present
  cases ok
  cases hlk : s.pending.lookup id with
  | none => simp [hlk] at present
  | some bs =>
    have hlt := filter_lookup_some_lt s.pending id bs hlk
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [chargedOwners]
    omega

/-! ### Current-match hint filtering -/

/-- Without current-match filtering a pull never retains a sample, whatever its source hint. -/
theorem pullLoop_unfiltered_never_retains (cfg : ProfileSetup)
    (parse : Bytes → Option Metadata.Decoded)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok) :
    ∀ (n : Nat) (s : Receiver cfg) (h : n ≤ cfg.budget.workLimit),
      (pullLoop cfg parse false allowed s n h).2.retained = s.retained := by
  intro n
  induction n with
  | zero => intro s h; simp [pullLoop]
  | succ n ih =>
    intro s h
    simp only [pullLoop]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i heq
          exfalso
          revert heq
          split <;> simp [bind, Except.bind, pure, Except.pure] <;> split <;> simp
        · exact ih _ _

/-- With filtering, a checked sample whose hint names another source is retained and spends
one unit. -/
theorem pullLoop_filter_retains (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok) (s : Receiver cfg)
    (bs : Bytes) (tail : List Bytes) (f : Fields) (hq : s.queue = bs :: tail)
    (room : chargedOwners s < cfg.budget.ownerLimit)
    (hf : inspectChecked cfg.core.limits cfg.core.base bs = some f)
    (other : hintUri ((bs.drop 24).take f.sourceHint) ≠ some cfg.core.handle.route.source)
    (h : 1 ≤ cfg.budget.workLimit) :
    pullLoop cfg parse true allowed s 1 h =
      (.workLimit, { s with
        queue := tail
        next := s.next + 1
        retained := (s.next, cfg.core.handle.route.number, bs) :: s.retained }) := by
  simp [pullLoop, hq, Nat.not_le.mpr room, hf, other]
  rfl

/-- With filtering, a checked sample whose hint names the route source takes exactly the
unfiltered path. -/
theorem pullLoop_filter_match_unfiltered (cfg : ProfileSetup)
    (parse : Bytes → Option Metadata.Decoded)
    (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok) (s : Receiver cfg)
    (bs : Bytes) (tail : List Bytes) (f : Fields) (hq : s.queue = bs :: tail)
    (hf : inspectChecked cfg.core.limits cfg.core.base bs = some f)
    (same : hintUri ((bs.drop 24).take f.sourceHint) = some cfg.core.handle.route.source)
    (h : 1 ≤ cfg.budget.workLimit) :
    pullLoop cfg parse true allowed s 1 h = pullLoop cfg parse false allowed s 1 h := by
  simp [pullLoop, hq, hf, same]

/-- Static receiver setup pairs the fixed slot with its exact bound and alignment.
Every mapping must agree, and a queued return is budgeted for every possible owner. -/
theorem rustSetup_iff (h : ProfileHandle) (r : Limits) (base : Nat) (others : List Nat)
    (b : LoLaBudget) :
    (rustSetup h r base others b).isSome = true ↔
      h.core.route.storage = .zeroCopy ∧ r.alignment = h.core.route.alignment ∧
      r.payload = h.core.route.maxBytes ∧ 0 < r.metadata ∧ setupMaps r base others = true ∧
      h.direction.hasReceiver = true ∧ r.metadataRequired = true ∧
      h.core.route.fixed = true ∧ 0 < b.ownerLimit ∧ 0 < b.workLimit ∧
      b.ownerLimit ≤ b.returnLimit := by
  have iff : (rustSetup h r base others b).isSome = true ↔
      profileSupported h r base others .rust b := by
    unfold rustSetup
    split <;> simp_all <;> assumption
  rw [iff]
  cases hm : r.metadataRequired <;> simp [profileSupported, supported, hm, and_assoc]

/-- Increasing physical capacity, changing the mapping residue or offering a variable
slot cannot silently change the declared fixed route. -/
theorem static_route_controls :
    let route : Route :=
      { number := 7, source := ⟨"a", 1, 1, 1, 32768⟩, storage := .zeroCopy, fixed := true }
    let check := fun (rt : Route) (n other : Nat) =>
      (admitProfileRoute .receive rt { storage := .zeroCopy }).bind fun ph =>
        rustSetup ph { metadata := 8, payload := n, alignment := 8 } 64 [other] ⟨1, 1, 1⟩
    (check route 64 72).isSome = true ∧ (check route 65 72).isNone = true ∧
    (check route 64 73).isNone = true ∧
    (check { route with fixed := false } 64 72).isNone = true := by decide +kernel

/-- A mapping whose zero-size start is unrepresentable is refused at setup. -/
theorem stride_start (r : Limits) (h : Fields) (b n : Nat) (others : List Nat)
    (ok : strideOK r h b n others) : b + h.offset ≤ r.addressMax := by
  simp [strideOK] at ok
  exact ok.2.1.2

/-- No malformed metadata reaches the hint matcher or retained list. -/
theorem no_rejected_retention (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (matchesNow : Message → Bool) (n b d : Nat) (s t : Receiver cfg) (bs : Bytes)
    (rest : List Bytes) (h : s.queue = bs :: rest) (why : Cause)
    (bad : screenedSample cfg parse n bs = .error why)
    (step : screenedPull cfg parse matchesNow n b d s = some t) :
    t.retained = s.retained ∧ t.pending = (s.next,bs) :: s.pending ∧
    chargedOwners t = chargedOwners s + 1 := by
  simp [screenedPull, h, bad, guard, bind, Option.bind] at step
  split at step <;> simp_all
  subst t
  simp [chargedOwners]
  omega

/-- The newest-k queue has bounded size and exact overrun accounting. -/
theorem newest_loss (d : Nat) (xs ys : List Bytes) :
    (newestBatch d xs ys).1.length ≤ d ∧
    (newestBatch d xs ys).1.length + (newestBatch d xs ys).2 = xs.length + ys.length := by
  simp [newestBatch]
  omega

/-- A forgotten handle remains a destruction barrier even after listener close. -/
theorem forgotten_barrier (cfg : ProfileSetup) (s : Receiver cfg) (closed allocating : Bool)
    (h : 0 < s.forgotten.length) : canDestroy cfg s closed allocating = false := by
  have ne : chargedOwners s ≠ 0 := by unfold chargedOwners; omega
  simp [canDestroy, ne]

#guard newestBatch 2 [[1]] [[2],[3],[4]] == ([[4],[3]],2)
#guard !strideOK ⟨1,1,1,255,true⟩ ⟨1,0,32,7,0⟩ 224 32 []
#guard strideOK ⟨1,1,1,255,true⟩ ⟨1,1,31,6,0⟩ 224 32 []

/-- A physical failure is charged as an envelope error before any metadata callback. -/
theorem physical_first (c : ProfileSetup) (f : Bytes → Option Metadata.Decoded)
    (n : Nat) (bs : Bytes) (bad : inspectChecked c.limits c.base bs = none) :
    screenedSample c f n bs = .error .envelope := by
  simp [screenedSample, bad]
  rfl

/-- A second handle cannot replace the allocatee. -/
theorem single_writer (s : Channel) (g n x b : Nat) (who : SlotToken) (w : Bool)
    (h : s.permit = some who) :
    (trySlot s g n x b w).1.permit = some who ∧ (trySlot s g n x b w).2 = false := by
  simp [trySlot,h]
  split <;> simp_all

/-- Contention cannot consume the outstanding permit. -/
theorem busy_owner (s : Channel) (a : SlotToken) (x : Option Bytes) (b : Bool) :
    finishSlot s a true x b = (s,none) := by simp [finishSlot]

/-- A physical failure never releases a debt. -/
theorem no_return (s : Channel) (a : SlotToken) : returnedSlot s a false = s := by
  simp [returnedSlot]

/-- Destruction implies physical quiescence. -/
theorem closed_empty (s : Channel) (r c : Nat) (ok : deleteChannel s r c) :
    s.closing ∧ s.awaiting = [] ∧ s.permit = none ∧ r = 0 ∧ c = 0 := by
  simp [deleteChannel] at ok
  grind

/-- Once a slot has been exposed, `finishSlot` always reports publication uncertainty (`none`) and
never wipes `contents`, even if `closing` is true or `live` is false. -/
theorem finishSlot_exposed_uncertain (s : Channel) (a : SlotToken) (fill : Option Bytes)
    (hgen : a.generation = s.generation) (hperm : s.permit = some a) :
    (finishSlot s a false fill true).2 = none ∧
      (fill = none → (finishSlot s a false fill true).1.contents = s.contents) := by
  have h1 : (a.generation != s.generation) = false := by rw [hgen]; exact bne_self_eq_false _
  have h2 : (s.permit != some a) = false := by rw [hperm]; exact bne_self_eq_false _
  exact ⟨by simp [finishSlot, h1, h2], fun hf => by subst hf; simp [finishSlot, h1, h2]⟩

/-- A non-live channel never confirms publication (`some true`) before exposure. -/
theorem finishSlot_nonlive_no_publish (s : Channel) (a : SlotToken) (fill : Option Bytes)
    (dead : s.live = false) :
    (finishSlot s a false fill false).2 ≠ some true := by
  unfold finishSlot
  split
  · simp
  · simp [dead]

/-- Any outstanding physical return debt in `awaiting` blocks all owners from acquiring or
overwriting the channel's single buffer. -/
theorem trySlot_awaiting_blocks (s : Channel) (g o sz st : Nat) (w : Bool)
    (debt : s.awaiting ≠ []) :
    trySlot s g o sz st w = (s, false) := by
  have hne : (!s.awaiting.isEmpty) = true := by
    cases h : s.awaiting with
    | nil => exact absurd h debt
    | cons _ _ => rfl
  simp [trySlot, hne]

/-- `trySlot` rejects a zero stride or any stride differing from the channel's pinned `stride`. -/
theorem trySlot_stride_pinned (s : Channel) (g o sz st : Nat) (w : Bool)
    (bad : st = 0 ∨ st ≠ s.stride) :
    trySlot s g o sz st w = (s, false) := by
  rcases bad with rfl | hne
  · simp [trySlot]
  · simp [trySlot, hne]

private def readyTx : Channel := ⟨3,false,true,none,0,[],[],false,2⟩
private def heldTx := (trySlot readyTx 3 9 1 2 false).1
private def failedTx := (finishSlot {heldTx with contents := [8,9]} ⟨3,9,0⟩ false none false).1
#guard !(trySlot {readyTx with live := false} 3 9 1 2 true).2
#guard !(trySlot heldTx 3 10 1 2 true).2 && (trySlot heldTx 3 10 1 2 true).1.wake
#guard failedTx.contents == [0,0] && failedTx.awaiting == [⟨3,9,0⟩]
#guard (finishSlot heldTx ⟨3,9,0⟩ false (some [1,2]) true).2 == none
#guard returnedSlot failedTx ⟨2,9,0⟩ true == failedTx
#guard !deleteChannel {failedTx with closing := true,live := false} 0 0
#guard deleteChannel {returnedSlot failedTx ⟨3,9,0⟩ true with closing := true,live := false} 0 0
-- Channel & fixed-stride regression guards: closing+exposed preserves contents & reports `none`;
-- non-live never publishes; awaiting blocks other owners; zero/mismatched stride refused;
-- fixed-stride pull rejects unpadded frames matching `screenedSample`.
#guard
  let finCE := finishSlot { heldTx with closing := true } ⟨3,9,0⟩ false (some [0x5A, 0x5A]) true
  let finNoneExp := finishSlot { heldTx with contents := [0x5A, 0x5A] } ⟨3,9,0⟩ false none true
  let finNonLive := finishSlot { heldTx with live := false } ⟨3,9,0⟩ false (some [0x5A, 0x5A]) false
  let pub1 := (finishSlot heldTx ⟨3,9,0⟩ false (some [0x5A, 0x5A]) false).1
  finCE.2 == none && finCE.1.contents == [0x5A, 0x5A] &&
    finNoneExp.2 == none && finNoneExp.1.contents == [0x5A, 0x5A] &&
    finNonLive.2 == some false && finNonLive.1.contents == [0, 0] &&
    !(trySlot pub1 3 10 2 2 false).2 && pub1.contents == [0x5A, 0x5A] &&
    !(trySlot readyTx 3 9 0 0 false).2 && !(trySlot readyTx 3 9 2 4 false).2 &&
    ((trial 1).any fun cfg =>
      let bs := rawSample fixture.source 1
      let (res, t) := pull cfg parseSample false { queue := [bs] } (some (bs.length + 8))
      res == .workLimit && t.counts == [(11, .envelope)] &&
        match screenedSample cfg parseSample (bs.length + 8) bs with
        | .error .envelope => true
        | _ => false)

end UPProtocol.Profile.Transport.LoLa
