import UPProtocol.Spec.Basics.UUID

/-!
# Safety message-ID generator: one full-width UUIDv7 issuer per route

## Main definitions
`SafetyIdIssuer` is one route's generator: its seed, last good time, 64-bit sequence, exhaustion
latch and refusal counter. `generateId` issues one ID or refuses, and `runIssuer` runs a trace of
wall-clock readings. `nonTimestamp` maps the sequence into the 74 bits beyond the millisecond.

This is the safety profile's issuer. The neutral `Basics.issue?` is a different strategy: it
needs a readable clock, refuses a backward reading and stops after 4,096 IDs in one millisecond.
Only the neutral UUIDv7 layout (`Basics.V7.pack`) is shared.

## Main theorems
See `Thm.Safety.UUID` for `issued_is_v7`, `period_inputs_distinct`, `period_ids_distinct`,
`exhausted_refuses` and `restart_same_seed_same_id`.

## up-spec References
* safety/requirements/up-rust/basics/uuid.adoc
  `def~ssr-ids-generator-input~2`, `req~ssr-ids-unique~1`,
  `req~ssr-ids-period-exhausted-refusal~1`, `req~ssr-ids-uuidv7~1`,
  `req~ssr-ids-generator-per-route~1`, `req~ssr-ids-seeded-once~1`,
  `req~ssr-ids-seed-initialization-entropy~1`, `req~ssr-ids-no-entropy-only-claim~1`,
  `req~ssr-ids-generate-unreadable-clock~1`,
  `req~ssr-ids-unreadable-clock-not-refusal-ground~1`, `req~ssr-ids-refusal-counted~2`,
  `req~ssr-ids-period-stated~1`
-/

namespace UPProtocol.Safety

/-- The three-part input of one message ID (`def~ssr-ids-generator-input~2`). Two inputs are
equal only when all three parts are equal. -/
structure IdInput where
  /-- Carried time in Unix milliseconds. -/
  time : Fin (2 ^ 48)
  /-- Route sequence counter value assigned to this ID. -/
  sequence : Fin (2 ^ 64)
  /-- Route seeded value, fixed for the generator's lifetime. -/
  seed : Fin (2 ^ 74)
  deriving DecidableEq, Repr

/-- Why a generation call issued no ID. -/
inductive IdRefusal where
  /-- The generator has already issued the last ID of its period
  (`req~ssr-ids-period-exhausted-refusal~1`). -/
  | periodExhausted
  deriving DecidableEq, Repr

/-- Result of one generation call. -/
inductive IdOutcome where
  /-- An issued UUIDv7 and the input it was produced from. -/
  | issued (id : Basics.UUID) (input : IdInput)
  /-- A counted refusal. -/
  | refused (cause : IdRefusal)
  deriving DecidableEq, Repr

/-- One route's message-ID generator. Its period is `2 ^ 64` issued IDs, counted from seeding
(`def~ssr-ids-generator-input~2`, `req~ssr-ids-period-stated~1`). -/
structure SafetyIdIssuer where
  /-- The route this generator serves. No other generator supplies that route
  (`req~ssr-ids-generator-per-route~1`). -/
  route : Nat
  /-- Seed taken once at initialization (`req~ssr-ids-seeded-once~1`,
  `req~ssr-ids-seed-initialization-entropy~1`). -/
  initSeed : Fin (2 ^ 74)
  /-- Latest good wall-clock reading. It follows the latest good reading, also backward, and is
  not a high-water mark. -/
  lastGoodTime : Fin (2 ^ 48)
  /-- Sequence value of the next ID. It never wraps. -/
  seq64 : Fin (2 ^ 64)
  /-- Latched when the last ID of the period has been issued. Never cleared. -/
  exhausted : Bool
  /-- Refused calls, saturating at the full unsigned 64-bit ceiling
  (`req~ssr-ids-refusal-counted~2`). -/
  refusals : Fin (2 ^ 64)
  deriving DecidableEq, Repr

/-- Seed a route's generator at initialization. The last good time starts at the successful
wall-clock reading that runtime entry requires (`req~ssr-ids-seeded-once~1`). -/
def seedIssuer (route : Nat) (seed : Fin (2 ^ 74)) (setupMs : Fin (2 ^ 48)) : SafetyIdIssuer :=
  { route, initSeed := seed, lastGoodTime := setupMs, seq64 := 0, exhausted := false,
    refusals := 0 }

/-- Carried time of one call: the wall-clock millisecond when the clock is readable and the
reading fits 48 bits, otherwise the last good time. A backward good reading is carried as read.
An unreadable or out-of-range reading is never truncated into a timestamp
(`def~ssr-ids-generator-input~2`, `req~ssr-ids-generate-unreadable-clock~1`). -/
def SafetyIdIssuer.carriedTime (g : SafetyIdIssuer) (wall : Option Nat) : Fin (2 ^ 48) :=
  match wall with
  | some ms => if h : ms < 2 ^ 48 then ⟨ms, h⟩ else g.lastGoodTime
  | none => g.lastGoodTime

/-- The 74 bits beyond the millisecond: the seed's upper ten bits above the sequence value
exclusive-or the seed's lower 64 bits. For one seed this is injective in the sequence value. -/
def nonTimestamp (seed : Fin (2 ^ 74)) (seq : Fin (2 ^ 64)) : Nat :=
  seed.val / 2 ^ 64 * 2 ^ 64 + (seq.val ^^^ (seed.val % 2 ^ 64))

/-- Lay out the carried time and 74 non-timestamp bits as a UUIDv7: the upper twelve bits fill
`rand_a` and the lower 62 fill `rand_b` (`req~ssr-ids-uuidv7~1`). -/
def packId (time : Fin (2 ^ 48)) (bits : Nat) : Basics.UUID :=
  Basics.V7.pack ⟨time, Fin.ofNat _ (bits / 2 ^ 62), Fin.ofNat _ (bits % 2 ^ 62)⟩

/-- Count one refusal. The counter stops at its ceiling instead of wrapping
(`req~ssr-ids-refusal-counted~2`). -/
def SafetyIdIssuer.countRefusal (g : SafetyIdIssuer) : SafetyIdIssuer :=
  if h : g.refusals.val + 1 < 2 ^ 64 then { g with refusals := ⟨g.refusals.val + 1, h⟩ } else g

/-- One generation call. An exhausted generator refuses and changes nothing but its refusal
count. Otherwise the call issues an ID carrying the call's time and the next sequence value,
whether or not the clock was readable, and the last good time becomes the carried time. The
call that issues sequence value `2 ^ 64 - 1` latches exhaustion instead of wrapping
(`req~ssr-ids-unique~1`, `req~ssr-ids-period-exhausted-refusal~1`,
`req~ssr-ids-unreadable-clock-not-refusal-ground~1`). -/
def generateId (g : SafetyIdIssuer) (wall : Option Nat) : SafetyIdIssuer × IdOutcome :=
  if g.exhausted then (g.countRefusal, .refused .periodExhausted)
  else
    let time := g.carriedTime wall
    let out := IdOutcome.issued (packId time (nonTimestamp g.initSeed g.seq64))
      ⟨time, g.seq64, g.initSeed⟩
    if h : g.seq64.val + 1 < 2 ^ 64 then
      ({ g with lastGoodTime := time, seq64 := ⟨g.seq64.val + 1, h⟩ }, out)
    else ({ g with lastGoodTime := time, exhausted := true }, out)

/-- Serialized generation over a trace of wall-clock readings, keeping every outcome in order. -/
def runIssuer (g : SafetyIdIssuer) : List (Option Nat) → SafetyIdIssuer × List IdOutcome
  | [] => (g, [])
  | wall :: rest =>
    let step := generateId g wall
    let tail := runIssuer step.1 rest
    (tail.1, step.2 :: tail.2)

end UPProtocol.Safety
