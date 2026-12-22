import UPProtocol.Spec.Safety.UUID
import UPProtocol.Thm.Basics.UUID

/-!
# Safety message-ID generator: one full-width UUIDv7 issuer per route

## Main definitions
`generateId` issues or refuses one message ID. `runIssuer` runs a trace of wall-clock readings.

## Main theorems
`issued_is_v7`: every issued ID is a UUIDv7 carrying the call's time.
`period_inputs_distinct` and `period_ids_distinct`: within one period no two issued inputs and
no two issued IDs are equal, whatever the clock did (readable, backward or unreadable).
`last_id_admitted` and `exhausted_refuses`: the `2 ^ 64`-th ID is admitted, and every later call
is refused without rollover and counted.
`restart_same_seed_same_id` and `shared_high_bits_collide`: the uniqueness results hold within
one period of one generator only. They give no claim across restarts or across seeds.

## up-spec References
* safety/requirements/up-rust/basics/uuid.adoc
  `def~ssr-ids-generator-input~2`, `req~ssr-ids-unique~1`,
  `req~ssr-ids-period-exhausted-refusal~1`, `req~ssr-ids-uuidv7~1`,
  `req~ssr-ids-generator-per-route~1`, `req~ssr-ids-seeded-once~1`,
  `req~ssr-ids-no-entropy-only-claim~1`, `req~ssr-ids-never-repeat-construction~1`,
  `req~ssr-ids-generate-unreadable-clock~1`,
  `req~ssr-ids-unreadable-clock-not-refusal-ground~1`, `req~ssr-ids-refusal-counted~2`
-/

namespace UPProtocol.Safety

/-! ## Carried time -/

/-- A readable reading that fits 48 bits is carried exactly as read, also when it is earlier
than the last good time. -/
theorem carriedTime_readable (g : SafetyIdIssuer) (ms : Nat) (fits : ms < 2 ^ 48) :
    (g.carriedTime (some ms)).val = ms := by
  simp [SafetyIdIssuer.carriedTime, fits]

/-- While the wall clock cannot be read, the last good time is carried. -/
theorem carriedTime_unreadable (g : SafetyIdIssuer) : g.carriedTime none = g.lastGoodTime := rfl

/-- A reading that does not fit 48 bits is not a good reading: it is never truncated into a
timestamp, and the last good time is carried instead. -/
theorem carriedTime_out_of_range (g : SafetyIdIssuer) (ms : Nat) (big : 2 ^ 48 ≤ ms) :
    g.carriedTime (some ms) = g.lastGoodTime := by
  simp [SafetyIdIssuer.carriedTime, Nat.not_lt.mpr big]

/-- The carried time is always a valid UUIDv7 millisecond value. -/
theorem carriedTime_lt (g : SafetyIdIssuer) (wall : Option Nat) :
    (g.carriedTime wall).val < 2 ^ 48 :=
  (g.carriedTime wall).isLt

/-- The carried time is either the reading of this call or the last good time. Nothing else can
be carried. -/
theorem carriedTime_cases (g : SafetyIdIssuer) (wall : Option Nat) :
    g.carriedTime wall = g.lastGoodTime ∨ wall = some (g.carriedTime wall).val := by
  cases wall with
  | none => exact .inl rfl
  | some ms =>
    by_cases fits : ms < 2 ^ 48
    · exact .inr (by simp [SafetyIdIssuer.carriedTime, fits])
    · exact .inl (by simp [SafetyIdIssuer.carriedTime, fits])

/-! ## The 74 bits beyond the millisecond -/

private theorem low_lt (seed : Fin (2 ^ 74)) (seq : Fin (2 ^ 64)) :
    seq.val ^^^ (seed.val % 2 ^ 64) < 2 ^ 64 :=
  Nat.xor_lt_two_pow seq.isLt (Nat.mod_lt _ (Nat.two_pow_pos 64))

/-- The non-timestamp value always fits 74 bits. -/
theorem nonTimestamp_lt (seed : Fin (2 ^ 74)) (seq : Fin (2 ^ 64)) :
    nonTimestamp seed seq < 2 ^ 74 := by
  have low := low_lt seed seq
  have bound := seed.isLt
  unfold nonTimestamp
  omega

/-- The upper ten bits are the seed's upper ten bits, whatever the sequence value. -/
theorem nonTimestamp_high (seed : Fin (2 ^ 74)) (seq : Fin (2 ^ 64)) :
    nonTimestamp seed seq / 2 ^ 64 = seed.val / 2 ^ 64 := by
  have low := low_lt seed seq
  unfold nonTimestamp
  omega

/-- The lower 64 bits are the sequence value exclusive-or the seed's lower 64 bits. -/
theorem nonTimestamp_low (seed : Fin (2 ^ 74)) (seq : Fin (2 ^ 64)) :
    nonTimestamp seed seq % 2 ^ 64 = seq.val ^^^ (seed.val % 2 ^ 64) := by
  have low := low_lt seed seq
  unfold nonTimestamp
  omega

/-- For one seed, different sequence values give different non-timestamp values: the mapping
of the 64-bit sequence into the 74 bits is injective. -/
theorem nonTimestamp_injective (seed : Fin (2 ^ 74)) (a b : Fin (2 ^ 64))
    (same : nonTimestamp seed a = nonTimestamp seed b) : a = b := by
  have la := nonTimestamp_low seed a
  have lb := nonTimestamp_low seed b
  rw [same] at la
  have low : a.val ^^^ (seed.val % 2 ^ 64) = b.val ^^^ (seed.val % 2 ^ 64) := la.symm.trans lb
  have undo := congrArg (· ^^^ (seed.val % 2 ^ 64)) low
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at undo
  exact Fin.ext undo

/-- (`req~ssr-ids-no-entropy-only-claim~1`): two seeds that share their upper ten bits cover
the same non-timestamp values. Every value one generator can issue is also issued by the other
at some sequence value, so distinct seeds alone do not keep two generators' IDs apart. -/
theorem shared_high_bits_cover (s₁ s₂ : Fin (2 ^ 74))
    (shared : s₁.val / 2 ^ 64 = s₂.val / 2 ^ 64) (a : Fin (2 ^ 64)) :
    ∃ b : Fin (2 ^ 64), nonTimestamp s₂ b = nonTimestamp s₁ a := by
  have fits : a.val ^^^ (s₁.val % 2 ^ 64) ^^^ (s₂.val % 2 ^ 64) < 2 ^ 64 :=
    Nat.xor_lt_two_pow (low_lt s₁ a) (Nat.mod_lt _ (Nat.two_pow_pos 64))
  refine ⟨⟨_, fits⟩, ?_⟩
  simp only [nonTimestamp, shared, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ## UUIDv7 layout -/

/-- Every packed ID has the UUIDv7 version and variant bits (`req~ssr-ids-uuidv7~1`). -/
theorem packId_v7 (time : Fin (2 ^ 48)) (bits : Nat) : (packId time bits).isV7 = true :=
  Basics.V7.valid_pack _

/-- The packed ID's timestamp is exactly the carried time. -/
theorem packId_timestamp (time : Fin (2 ^ 48)) (bits : Nat) :
    (packId time bits).timestamp = time.val :=
  Basics.V7.timestamp_pack _

/-- No non-timestamp bit is lost: the upper twelve of 74 bits are `rand_a` and the lower 62 are
`rand_b`. -/
theorem packId_payload (time : Fin (2 ^ 48)) (bits : Nat) (fits : bits < 2 ^ 74) :
    (packId time bits).msb.val % 4096 = bits / 2 ^ 62 ∧
      (packId time bits).lsb.val % 2 ^ 62 = bits % 2 ^ 62 := by
  have payload := Basics.V7.payload_pack
    ⟨time, Fin.ofNat _ (bits / 2 ^ 62), Fin.ofNat _ (bits % 2 ^ 62)⟩
  simp only [Fin.val_ofNat] at payload
  unfold packId
  omega

/-- Packing is injective on 74-bit values: equal IDs have equal carried time and equal
non-timestamp bits. -/
theorem packId_injective (t₁ t₂ : Fin (2 ^ 48)) (b₁ b₂ : Nat) (f₁ : b₁ < 2 ^ 74)
    (f₂ : b₂ < 2 ^ 74) (same : packId t₁ b₁ = packId t₂ b₂) : t₁ = t₂ ∧ b₁ = b₂ := by
  have stamp := congrArg Basics.UUID.timestamp same
  rw [packId_timestamp, packId_timestamp] at stamp
  have p₁ := packId_payload t₁ b₁ f₁
  have p₂ := packId_payload t₂ b₂ f₂
  rw [same] at p₁
  refine ⟨Fin.ext stamp, ?_⟩
  omega

/-! ## Seeding -/

/-- A freshly seeded generator starts its period at sequence value zero with the stated route,
seed and setup time, not exhausted and with no counted refusal. -/
theorem seedIssuer_fresh (route : Nat) (seed : Fin (2 ^ 74)) (setupMs : Fin (2 ^ 48)) :
    (seedIssuer route seed setupMs).route = route ∧
      (seedIssuer route seed setupMs).initSeed = seed ∧
      (seedIssuer route seed setupMs).lastGoodTime = setupMs ∧
      (seedIssuer route seed setupMs).seq64.val = 0 ∧
      (seedIssuer route seed setupMs).exhausted = false ∧
      (seedIssuer route seed setupMs).refusals.val = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The refusal counter -/

/-- Below the ceiling a refusal adds exactly one. -/
theorem countRefusal_increments (g : SafetyIdIssuer) (room : g.refusals.val + 1 < 2 ^ 64) :
    g.countRefusal.refusals.val = g.refusals.val + 1 := by
  simp [SafetyIdIssuer.countRefusal, room]

/-- At the ceiling the counter stays where it is and never wraps. -/
theorem countRefusal_saturated (g : SafetyIdIssuer) (full : g.refusals.val + 1 = 2 ^ 64) :
    g.countRefusal = g := by
  simp [SafetyIdIssuer.countRefusal, full]

/-- Counting a refusal never lowers the counter. -/
theorem countRefusal_monotone (g : SafetyIdIssuer) :
    g.refusals.val ≤ g.countRefusal.refusals.val := by
  unfold SafetyIdIssuer.countRefusal
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

/-- Counting a refusal changes nothing but the counter: no sequence value is consumed, the last
good time is kept and the exhaustion latch stays as it is. -/
theorem countRefusal_only_counter (g : SafetyIdIssuer) :
    g.countRefusal.seq64 = g.seq64 ∧ g.countRefusal.lastGoodTime = g.lastGoodTime ∧
      g.countRefusal.exhausted = g.exhausted ∧ g.countRefusal.initSeed = g.initSeed ∧
      g.countRefusal.route = g.route := by
  unfold SafetyIdIssuer.countRefusal
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## One generation call -/

/-- An exhausted generator refuses with the period-exhausted cause and only counts the
refusal (`req~ssr-ids-period-exhausted-refusal~1`, `req~ssr-ids-refusal-counted~2`). -/
theorem generateId_exhausted (g : SafetyIdIssuer) (wall : Option Nat)
    (latched : g.exhausted = true) :
    generateId g wall = (g.countRefusal, .refused .periodExhausted) := by
  simp [generateId, latched]

/-- A generator that is not exhausted always issues, whatever the wall clock reads: a
readable, backward, out-of-range or unreadable clock is never a ground for refusal
(`req~ssr-ids-unreadable-clock-not-refusal-ground~1`). The ID carries the call's time, the
current sequence value and the seed. -/
theorem generateId_issues (g : SafetyIdIssuer) (wall : Option Nat)
    (open_ : g.exhausted = false) :
    (generateId g wall).2 =
      .issued (packId (g.carriedTime wall) (nonTimestamp g.initSeed g.seq64))
        ⟨g.carriedTime wall, g.seq64, g.initSeed⟩ := by
  simp only [generateId, open_, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- Below the last sequence value an issue advances the sequence by exactly one, makes the
carried time the last good time and changes nothing else. -/
theorem generateId_advances (g : SafetyIdIssuer) (wall : Option Nat)
    (open_ : g.exhausted = false) (room : g.seq64.val + 1 < 2 ^ 64) :
    (generateId g wall).1.seq64.val = g.seq64.val + 1 ∧
      (generateId g wall).1.exhausted = false ∧
      (generateId g wall).1.lastGoodTime = g.carriedTime wall ∧
      (generateId g wall).1.refusals = g.refusals := by
  simp [generateId, open_, room]

/-- (`req~ssr-ids-period-exhausted-refusal~1`): the call that issues the last sequence value
`2 ^ 64 - 1` is admitted. It latches exhaustion and leaves the sequence where it is: no
rollover and no new period. -/
theorem last_id_admitted (g : SafetyIdIssuer) (wall : Option Nat)
    (open_ : g.exhausted = false) (last : g.seq64.val + 1 = 2 ^ 64) :
    (generateId g wall).2 =
        .issued (packId (g.carriedTime wall) (nonTimestamp g.initSeed g.seq64))
          ⟨g.carriedTime wall, g.seq64, g.initSeed⟩ ∧
      (generateId g wall).1.exhausted = true ∧ (generateId g wall).1.seq64 = g.seq64 ∧
      (generateId g wall).1.lastGoodTime = g.carriedTime wall := by
  have full : ¬ g.seq64.val + 1 < 2 ^ 64 := by omega
  refine ⟨generateId_issues g wall open_, ?_⟩
  simp [generateId, open_, full]

/-- (`req~ssr-ids-period-exhausted-refusal~1`): after exhaustion every call is refused,
whether its carried time repeats an earlier one or is fresh. The sequence, the last good time
and the latch are untouched, and the refusal is counted. -/
theorem exhausted_refuses (g : SafetyIdIssuer) (wall : Option Nat)
    (latched : g.exhausted = true) :
    (generateId g wall).2 = .refused .periodExhausted ∧
      (generateId g wall).1.exhausted = true ∧ (generateId g wall).1.seq64 = g.seq64 ∧
      (generateId g wall).1.lastGoodTime = g.lastGoodTime ∧
      g.refusals.val ≤ (generateId g wall).1.refusals.val := by
  rw [generateId_exhausted g wall latched]
  obtain ⟨seq, time, ex, _, _⟩ := countRefusal_only_counter g
  exact ⟨rfl, ex.trans latched, seq, time, countRefusal_monotone g⟩

/-- A retry after a refusal is refused again: refusing never reopens the period. -/
theorem retry_after_refusal_refused (g : SafetyIdIssuer) (first retry : Option Nat)
    (latched : g.exhausted = true) :
    (generateId (generateId g first).1 retry).2 = .refused .periodExhausted :=
  (exhausted_refuses _ retry (exhausted_refuses g first latched).2.1).1

/-- No call changes the route or the seed: a generator is seeded once. -/
theorem generateId_identity (g : SafetyIdIssuer) (wall : Option Nat) :
    (generateId g wall).1.initSeed = g.initSeed ∧ (generateId g wall).1.route = g.route := by
  unfold generateId
  split
  · exact ⟨(countRefusal_only_counter g).2.2.2.1, (countRefusal_only_counter g).2.2.2.2⟩
  · dsimp only
    split <;> exact ⟨rfl, rfl⟩

/-- The exhaustion latch is never cleared. -/
theorem generateId_latch (g : SafetyIdIssuer) (wall : Option Nat) (latched : g.exhausted = true) :
    (generateId g wall).1.exhausted = true :=
  (exhausted_refuses g wall latched).2.1

/-- The sequence never goes backward and never wraps. -/
theorem generateId_sequence_monotone (g : SafetyIdIssuer) (wall : Option Nat) :
    g.seq64.val ≤ (generateId g wall).1.seq64.val := by
  unfold generateId
  split
  · exact Nat.le_of_eq (congrArg Fin.val (countRefusal_only_counter g).1).symm
  · dsimp only
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

/-- If a call leaves the generator open, it consumed exactly one sequence value. -/
theorem generateId_open_advanced (g : SafetyIdIssuer) (wall : Option Nat)
    (still : (generateId g wall).1.exhausted = false) :
    g.exhausted = false ∧ (generateId g wall).1.seq64.val = g.seq64.val + 1 := by
  cases open_ : g.exhausted with
  | true => exact absurd (generateId_latch g wall open_) (by simp [still])
  | false =>
    by_cases room : g.seq64.val + 1 < 2 ^ 64
    · exact ⟨rfl, (generateId_advances g wall open_ room).1⟩
    · have last : g.seq64.val + 1 = 2 ^ 64 := by
        have := g.seq64.isLt
        omega
      exact absurd (last_id_admitted g wall open_ last).2.1 (by simp [still])

/-- (`req~ssr-ids-uuidv7~1`): every issued ID is a UUIDv7 whose timestamp is the carried time
of its input, built from that input's sequence value and seed. -/
theorem issued_is_v7 (g : SafetyIdIssuer) (wall : Option Nat) (id : Basics.UUID)
    (input : IdInput) (issued : (generateId g wall).2 = .issued id input) :
    id.isV7 = true ∧ id.timestamp = input.time.val ∧ input.time = g.carriedTime wall ∧
      input.sequence = g.seq64 ∧ input.seed = g.initSeed ∧
      id = packId input.time (nonTimestamp input.seed input.sequence) := by
  cases open_ : g.exhausted with
  | true =>
    rw [generateId_exhausted g wall open_] at issued
    cases issued
  | false =>
    rw [generateId_issues g wall open_] at issued
    cases issued
    exact ⟨packId_v7 _ _, packId_timestamp _ _, rfl, rfl, rfl, rfl⟩

/-- (`req~ssr-ids-generate-unreadable-clock~1`): while the wall clock cannot be read, an open
generator still issues, carrying the last good time with a fresh sequence value. -/
theorem unreadable_clock_issues (g : SafetyIdIssuer) (open_ : g.exhausted = false) :
    (generateId g none).2 =
      .issued (packId g.lastGoodTime (nonTimestamp g.initSeed g.seq64))
        ⟨g.lastGoodTime, g.seq64, g.initSeed⟩ :=
  generateId_issues g none open_

/-- The first eligible call after seeding succeeds even when the wall clock fails before it: it
carries the setup time and sequence value zero. -/
theorem first_call_unreadable (route : Nat) (seed : Fin (2 ^ 74)) (setupMs : Fin (2 ^ 48)) :
    (generateId (seedIssuer route seed setupMs) none).2 =
      .issued (packId setupMs (nonTimestamp seed 0)) ⟨setupMs, 0, seed⟩ :=
  generateId_issues (seedIssuer route seed setupMs) none rfl

/-- A good reading earlier than the last good time is carried as read and replaces the last
good time, and the next unreadable call carries that earlier reading with the next sequence
value. The last good time follows the latest good reading, not a high-water mark. -/
theorem backward_then_unreadable (g : SafetyIdIssuer) (earlier : Nat)
    (open_ : g.exhausted = false) (room : g.seq64.val + 1 < 2 ^ 64)
    (fits : earlier < 2 ^ 48) :
    ((generateId g (some earlier)).1.lastGoodTime).val = earlier ∧
      ∃ id input, (generateId (generateId g (some earlier)).1 none).2 = .issued id input ∧
        input.time.val = earlier ∧ input.sequence.val = g.seq64.val + 1 := by
  obtain ⟨seq, still, time, _⟩ := generateId_advances g (some earlier) open_ room
  have carried := carriedTime_readable g earlier fits
  refine ⟨by rw [time]; exact carried, _, _, unreadable_clock_issues _ still, ?_, seq⟩
  show ((generateId g (some earlier)).1.lastGoodTime).val = earlier
  rw [time]
  exact carried

/-! ## Traces: uniqueness within one period -/

/-- An empty trace issues nothing and leaves the generator as it is. -/
theorem runIssuer_nil (g : SafetyIdIssuer) : runIssuer g [] = (g, []) := rfl

/-- A trace is its first call followed by the rest of the trace on the resulting generator. -/
theorem runIssuer_cons (g : SafetyIdIssuer) (wall : Option Nat) (rest : List (Option Nat)) :
    runIssuer g (wall :: rest) =
      ((runIssuer (generateId g wall).1 rest).1,
        (generateId g wall).2 :: (runIssuer (generateId g wall).1 rest).2) := rfl

/-- Every call has exactly one outcome. -/
theorem runIssuer_length (g : SafetyIdIssuer) (walls : List (Option Nat)) :
    (runIssuer g walls).2.length = walls.length := by
  induction walls generalizing g with
  | nil => rfl
  | cons wall rest ih => simp [runIssuer_cons, ih]

/-- No trace changes the route or the seed. -/
theorem runIssuer_identity (g : SafetyIdIssuer) (walls : List (Option Nat)) :
    (runIssuer g walls).1.initSeed = g.initSeed ∧ (runIssuer g walls).1.route = g.route := by
  induction walls generalizing g with
  | nil => exact ⟨rfl, rfl⟩
  | cons wall rest ih =>
    rw [runIssuer_cons]
    obtain ⟨seed, route⟩ := generateId_identity g wall
    exact ⟨(ih _).1.trans seed, (ih _).2.trans route⟩

/-- Every ID issued in a trace comes from an open generator, at a sequence value not below the
starting one, with the generator's seed, in UUIDv7 layout. -/
theorem runIssuer_issued (g : SafetyIdIssuer) (walls : List (Option Nat)) (id : Basics.UUID)
    (input : IdInput) (mem : IdOutcome.issued id input ∈ (runIssuer g walls).2) :
    g.exhausted = false ∧ g.seq64.val ≤ input.sequence.val ∧ input.seed = g.initSeed ∧
      id = packId input.time (nonTimestamp input.seed input.sequence) ∧ id.isV7 = true := by
  induction walls generalizing g with
  | nil => simp [runIssuer_nil] at mem
  | cons wall rest ih =>
    rw [runIssuer_cons] at mem
    rcases List.mem_cons.mp mem with head | tail
    · have facts := issued_is_v7 g wall id input head.symm
      cases open_ : g.exhausted with
      | true =>
        rw [generateId_exhausted g wall open_] at head
        cases head
      | false =>
        exact ⟨rfl, Nat.le_of_eq (congrArg Fin.val facts.2.2.2.1).symm, facts.2.2.2.2.1,
          facts.2.2.2.2.2, facts.1⟩
    · obtain ⟨still, low, seed, shape, v7⟩ := ih _ tail
      obtain ⟨open_, step⟩ := generateId_open_advanced g wall still
      exact ⟨open_, by omega, seed.trans (generateId_identity g wall).1, shape, v7⟩

/-- Within a trace, sequence values of issued IDs strictly increase in issue order, whatever
the carried times were. -/
theorem period_sequences_increase (g : SafetyIdIssuer) (walls : List (Option Nat)) :
    (runIssuer g walls).2.Pairwise fun a b =>
      ∀ id₁ in₁ id₂ in₂, a = .issued id₁ in₁ → b = .issued id₂ in₂ →
        in₁.sequence.val < in₂.sequence.val := by
  induction walls generalizing g with
  | nil => exact List.Pairwise.nil
  | cons wall rest ih =>
    rw [runIssuer_cons]
    refine List.pairwise_cons.mpr ⟨?_, ih _⟩
    intro b later id₁ in₁ id₂ in₂ first second
    subst second
    have head := issued_is_v7 g wall id₁ in₁ first
    obtain ⟨still, low, _⟩ := runIssuer_issued _ rest id₂ in₂ later
    obtain ⟨_, step⟩ := generateId_open_advanced g wall still
    have here : in₁.sequence.val = g.seq64.val := congrArg Fin.val head.2.2.2.1
    omega

/-- (`req~ssr-ids-unique~1`, `def~ssr-ids-generator-input~2`): within one period no two issued
inputs are equal. The trace is arbitrary: readable, backward, out-of-range and unreadable
readings in any order and any number of calls in one millisecond. -/
theorem period_inputs_distinct (g : SafetyIdIssuer) (walls : List (Option Nat)) :
    (runIssuer g walls).2.Pairwise fun a b =>
      ∀ id₁ in₁ id₂ in₂, a = .issued id₁ in₁ → b = .issued id₂ in₂ → in₁ ≠ in₂ := by
  refine (period_sequences_increase g walls).imp ?_
  intro a b order id₁ in₁ id₂ in₂ first second same
  have lt := order id₁ in₁ id₂ in₂ first second
  rw [same] at lt
  exact Nat.lt_irrefl _ lt

/-- (`req~ssr-ids-unique~1`): within one period no two issued IDs are equal, under arbitrary
clock rollbacks and dropouts. Equal IDs would have equal non-timestamp bits, and for one seed
those are injective in the strictly increasing sequence value. -/
theorem period_ids_distinct (g : SafetyIdIssuer) (walls : List (Option Nat)) :
    (runIssuer g walls).2.Pairwise fun a b =>
      ∀ id₁ in₁ id₂ in₂, a = .issued id₁ in₁ → b = .issued id₂ in₂ → id₁ ≠ id₂ := by
  refine (period_sequences_increase g walls).imp_of_mem ?_
  intro a b ma mb order id₁ in₁ id₂ in₂ first second same
  subst first
  subst second
  obtain ⟨_, _, seed₁, shape₁, _⟩ := runIssuer_issued g walls id₁ in₁ ma
  obtain ⟨_, _, seed₂, shape₂, _⟩ := runIssuer_issued g walls id₂ in₂ mb
  have lt := order id₁ in₁ id₂ in₂ rfl rfl
  rw [shape₁, shape₂, seed₁, seed₂] at same
  have bits := (packId_injective _ _ _ _ (nonTimestamp_lt _ _) (nonTimestamp_lt _ _) same).2
  have seq := nonTimestamp_injective g.initSeed _ _ bits
  rw [seq] at lt
  exact Nat.lt_irrefl _ lt

/-- (`req~ssr-ids-uuidv7~1`): every ID issued anywhere in a trace is a UUIDv7. -/
theorem run_issued_v7 (g : SafetyIdIssuer) (walls : List (Option Nat)) (id : Basics.UUID)
    (input : IdInput) (mem : IdOutcome.issued id input ∈ (runIssuer g walls).2) :
    id.isV7 = true ∧ id.timestamp = input.time.val := by
  obtain ⟨_, _, _, shape, v7⟩ := runIssuer_issued g walls id input mem
  exact ⟨v7, by rw [shape]; exact packId_timestamp _ _⟩

/-- While sequence values remain, every call of a trace issues: there is no per-millisecond
bucket limit and no refusal for an unreadable or backward clock. The period is the full
`2 ^ 64` sequence values. -/
theorem run_all_issue (g : SafetyIdIssuer) (walls : List (Option Nat))
    (open_ : g.exhausted = false) (room : g.seq64.val + walls.length ≤ 2 ^ 64) :
    ∀ out ∈ (runIssuer g walls).2, ∃ id input, out = .issued id input := by
  induction walls generalizing g with
  | nil => intro out mem; simp [runIssuer_nil] at mem
  | cons wall rest ih =>
    intro out mem
    rw [runIssuer_cons] at mem
    rcases List.mem_cons.mp mem with head | tail
    · exact ⟨_, _, head.trans (generateId_issues g wall open_)⟩
    · by_cases more : g.seq64.val + 1 < 2 ^ 64
      · obtain ⟨seq, still, _, _⟩ := generateId_advances g wall open_ more
        refine ih _ still ?_ out tail
        simp only [List.length_cons] at room
        omega
      · have none : rest = [] := by
          simp only [List.length_cons] at room
          exact List.length_eq_zero_iff.mp (by omega)
        subst none
        simp [runIssuer_nil] at tail

/-- (`req~ssr-ids-period-exhausted-refusal~1`): from an exhausted generator every call of
every trace is refused, and the sequence and latch never change. -/
theorem exhausted_run_refused (g : SafetyIdIssuer) (walls : List (Option Nat))
    (latched : g.exhausted = true) :
    (∀ out ∈ (runIssuer g walls).2, out = .refused .periodExhausted) ∧
      (runIssuer g walls).1.exhausted = true ∧ (runIssuer g walls).1.seq64 = g.seq64 := by
  induction walls generalizing g with
  | nil => exact ⟨fun out mem => by simp [runIssuer_nil] at mem, latched, rfl⟩
  | cons wall rest ih =>
    obtain ⟨refused, still, seq, _, _⟩ := exhausted_refuses g wall latched
    obtain ⟨all, last, same⟩ := ih _ still
    rw [runIssuer_cons]
    refine ⟨fun out mem => ?_, last, same.trans seq⟩
    rcases List.mem_cons.mp mem with head | tail
    · exact head.trans refused
    · exact all out tail

/-- (`req~ssr-ids-refusal-counted~2`): below the ceiling, the refusals of an exhausted
generator are counted one for one. -/
theorem exhausted_run_counted (g : SafetyIdIssuer) (walls : List (Option Nat))
    (latched : g.exhausted = true) (room : g.refusals.val + walls.length < 2 ^ 64) :
    (runIssuer g walls).1.refusals.val = g.refusals.val + walls.length := by
  induction walls generalizing g with
  | nil => rfl
  | cons wall rest ih =>
    simp only [List.length_cons] at room
    have counted : (generateId g wall).1.refusals.val = g.refusals.val + 1 := by
      rw [generateId_exhausted g wall latched]
      exact countRefusal_increments g (by omega)
    rw [runIssuer_cons]
    show (runIssuer (generateId g wall).1 rest).1.refusals.val = _
    rw [ih _ (generateId_latch g wall latched) (by omega), counted, List.length_cons]
    omega

/-- From seeding, every call of a trace no longer than the period issues: the first `2 ^ 64`
calls all succeed, including the first one and any number within one millisecond. -/
theorem seeded_period_all_issue (route : Nat) (seed : Fin (2 ^ 74)) (setupMs : Fin (2 ^ 48))
    (walls : List (Option Nat)) (within : walls.length ≤ 2 ^ 64) :
    ∀ out ∈ (runIssuer (seedIssuer route seed setupMs) walls).2,
      ∃ id input, out = .issued id input :=
  run_all_issue (seedIssuer route seed setupMs) walls rfl
    (by rw [(seedIssuer_fresh route seed setupMs).2.2.2.1]; omega)

/-- From seeding, no two IDs issued in a trace are equal and each is a UUIDv7, whatever the
wall clock did. -/
theorem seeded_ids_distinct (route : Nat) (seed : Fin (2 ^ 74)) (setupMs : Fin (2 ^ 48))
    (walls : List (Option Nat)) :
    (runIssuer (seedIssuer route seed setupMs) walls).2.Pairwise fun a b =>
      ∀ id₁ in₁ id₂ in₂, a = .issued id₁ in₁ → b = .issued id₂ in₂ → id₁ ≠ id₂ :=
  period_ids_distinct (seedIssuer route seed setupMs) walls

/-! ## No claim across restarts or across seeds

The uniqueness theorems above speak of one period of one generator. The next two results state
what they do not give (`req~ssr-ids-no-entropy-only-claim~1`): a restart that draws the same
seed reissues the same IDs, and two different seeds that share their upper ten bits issue
overlapping IDs. A statement that IDs never repeat across restarts therefore needs the
persistent construction of `req~ssr-ids-never-repeat-construction~1`, which this model does not
contain. -/

/-- Two seedings with the same seed and setup time issue the same first ID for the same clock
reading, on any two routes: the seed alone does not make IDs unique across restarts. -/
theorem restart_same_seed_same_id (r₁ r₂ : Nat) (seed : Fin (2 ^ 74)) (setupMs : Fin (2 ^ 48))
    (wall : Option Nat) :
    (generateId (seedIssuer r₁ seed setupMs) wall).2 =
      (generateId (seedIssuer r₂ seed setupMs) wall).2 := by
  rw [generateId_issues _ wall rfl, generateId_issues _ wall rfl]
  rfl

/-- Two different seeds that share their upper ten bits collide: for every sequence value of
one generator there is a sequence value of the other with the same ID at the same carried
time. -/
theorem shared_high_bits_collide (s₁ s₂ : Fin (2 ^ 74))
    (shared : s₁.val / 2 ^ 64 = s₂.val / 2 ^ 64) (a : Fin (2 ^ 64)) :
    ∃ b : Fin (2 ^ 64), ∀ time,
      packId time (nonTimestamp s₂ b) = packId time (nonTimestamp s₁ a) := by
  obtain ⟨b, same⟩ := shared_high_bits_cover s₁ s₂ shared a
  exact ⟨b, fun time => by rw [same]⟩

/-! ## Worked traces -/

private def demo : SafetyIdIssuer := seedIssuer 7 ⟨0x2A5F00D0000000000F1, by omega⟩ ⟨100, by omega⟩

private def carried (outs : List IdOutcome) : List (Nat × Nat) :=
  outs.filterMap fun
    | .issued _ input => some (input.time.val, input.sequence.val)
    | .refused _ => none

-- Entry at 100, then unreadable, 101, backward 99, unreadable: carried times 100, 101, 99, 99
-- with four different sequence values, four distinct UUIDv7 IDs, last good time 99.
#guard
  let out := runIssuer demo [none, some 101, some 99, none]
  carried out.2 == [(100, 0), (101, 1), (99, 2), (99, 3)] &&
    out.1.lastGoodTime.val == 99 && out.1.seq64.val == 4 && !out.1.exhausted &&
    out.2.all (fun o => match o with
      | .issued id _ => id.isV7
      | .refused _ => false) &&
    (out.2.map fun o => match o with
      | .issued id _ => id.key
      | .refused _ => 0).eraseDups.length == 4

-- An out-of-range reading is not truncated: it carries the last good time.
#guard carried (runIssuer demo [some (2 ^ 48 + 5), some (2 ^ 48 - 1)]).2 ==
  [(100, 0), (2 ^ 48 - 1, 1)]

-- Period boundary: the last sequence value is admitted, then the same time, a fresh time and a
-- retry are all refused with no rollover, and each refusal is counted.
#guard
  let edge : SafetyIdIssuer := { demo with seq64 := ⟨2 ^ 64 - 1, by omega⟩ }
  let out := runIssuer edge [some 500, some 500, some 501, none]
  carried out.2 == [(500, 2 ^ 64 - 1)] &&
    out.2.drop 1 == [.refused .periodExhausted, .refused .periodExhausted,
      .refused .periodExhausted] &&
    out.1.exhausted && out.1.seq64.val == 2 ^ 64 - 1 && out.1.refusals.val == 3 &&
    out.1.lastGoodTime.val == 500

-- The refusal counter saturates at the unsigned 64-bit ceiling and never wraps.
#guard
  let full : SafetyIdIssuer :=
    { demo with exhausted := true, refusals := ⟨2 ^ 64 - 1, by omega⟩ }
  (runIssuer full [none, some 9]).1.refusals.val == 2 ^ 64 - 1

end UPProtocol.Safety
