import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Transport.LoLa

/-!
# Profile LoLa receiver, fixed budgets and completion observations

Owns the Rust-profile LoLa fixed-size setup, metadata hand-back, setup-fixed owner and
work budgets, and actor-specific completion events above neutral
`UPProtocol.Spec.Transport.LoLa`.

## Main definitions

`ProfileKind`, `LoLaBudget`, `ProfileSetup`, `rustSetup`, `Cause`, `handBack`,
`CompletionRecord`, `Receiver`, `discard`, `release`, `forget`, `complete`, `Result`,
`pull`, `revisit`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.LoLa` for proofs of `fields_first`,
`refusal_hides_payload`, `rust_length`, `discard_once`, `setup_enforces_return_covers_owners`,
`pull_respects_owner_limit`, `pull_preserves_bounds`, `revisit_preserves_bounds`,
`release_always_succeeds`, `complete_emits_observation_once`.

## up-spec References

* `up-l1/bindings/lola/routing-hints-and-general-rules.adoc`
  * `dsn~up-transport-lola-retained-discard-counted-at-most-once~1`
* `safety/requirements/up-rust/up-l1/bindings/lola/sample-envelope-and-refusals.adoc`
  * `req~ssr-binding-lola-envelope-checks~1`
  * `req~ssr-binding-lola-pull-refused-sample-one-work-unit~1`
* `safety/requirements/up-rust/up-l1/bindings/lola/capacity-and-overflow.adoc`
* `safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc`
-/

namespace UPProtocol.Profile.Transport.LoLa

open UPProtocol.Transport
open UPProtocol.Transport.LoLa
open UPProtocol.Profile.Transport.Metadata

/-- Profile selection for LoLa setup. The Rust safety profile requires fixed-size slots. -/
inductive ProfileKind where
  /-- Neutral sizing option. -/
  | neutral
  /-- ASIL-B fixed-size transmit slots. -/
  | rust
  deriving DecidableEq, Repr

/-- Setup-fixed budgets for a LoLa receiving route. Budgets are recorded in
setup and never supplied ad hoc per `pull` call. -/
structure LoLaBudget where
  /-- Maximum total live owners (pending + retained + held + forgotten). -/
  ownerLimit : Nat
  /-- Maximum work units per pull invocation. -/
  workLimit : Nat
  /-- Maximum pending return slots. -/
  returnLimit : Nat
  deriving DecidableEq, Repr

/-- Check profile sizing, positive setup budgets, and return capacity covering every
admitted owner (`ownerLimit ≤ returnLimit`) so no admitted owner can lack a return slot
-/
def profileSupported (h : Handle) (r : Limits) (base : Nat) (others : List Nat)
    (p : ProfileKind) (b : LoLaBudget) : Bool :=
  LoLa.supported h r base others && (p != .rust || h.route.fixed) &&
    0 < b.ownerLimit && 0 < b.workLimit && 0 < b.returnLimit &&
    b.ownerLimit ≤ b.returnLimit

/-- Prepared profile LoLa setup tying the neutral setup to its fixed budgets (
). -/
structure ProfileSetup where
  /-- Underlying neutral LoLa setup. -/
  core : LoLa.Setup
  /-- Selected profile. -/
  profile : ProfileKind
  /-- Fixed owner, work and return budgets established at setup. -/
  budget : LoLaBudget
  /-- Profile setup evidence, including `ownerLimit ≤ returnLimit`. -/
  profileChecked : (profile != .rust || core.handle.route.fixed) &&
    0 < budget.ownerLimit && 0 < budget.workLimit && 0 < budget.returnLimit &&
    budget.ownerLimit ≤ budget.returnLimit

/-- Construct the fixed Rust profile setup only from supported settings and budgets. -/
def rustSetup (h : Handle) (r : Limits) (base : Nat) (others : List Nat)
    (b : LoLaBudget) : Option ProfileSetup :=
  if ok : LoLa.supported h r base others = true then
    if pok : (ProfileKind.rust != .rust || h.route.fixed) &&
        0 < b.ownerLimit && 0 < b.workLimit && 0 < b.returnLimit &&
        b.ownerLimit ≤ b.returnLimit then
      some ⟨⟨h, r, base, others, ok⟩, .rust, b, pok⟩
    else none
  else none

/-- Physical and retained losses are binding counts. Metadata failures are element counts. -/
inductive Cause where
  /-- Binding rejected the envelope. -/
  | envelope
  /-- One element refusal with the first failed check. -/
  | element (why : Metadata.Failure)
  /-- Retained sample discarded. -/
  | retainedLoss
  deriving DecidableEq

/-- Only the verified metadata and length cross into the Library. -/
def handBack (r : Route) (parse : Bytes → Option Metadata.Decoded) (t : Metadata.Transfer) :=
  Metadata.admission r parse t

/-- Consume a verified header privately and form the payload view only on acceptance. -/
private def deliver (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (bs : Bytes) (f : Fields) : Except Cause Message :=
  let raw := (bs.drop (24 + f.sourceHint + f.sinkHint)).take f.metadata
  let decision := handBack cfg.core.handle.route parse ⟨raw, f.payload⟩
  (Metadata.view decision (fun _ => (bs.drop f.offset).take f.payload)).mapError Cause.element

/-- Actor-specific completion observation emitted when a LoLa return finishes. -/
structure CompletionRecord where
  /-- Acquisition identity whose pending return completed. -/
  acquisitionId : Nat
  /-- Route identity on which the return completed. -/
  route : Nat
  deriving DecidableEq, Repr

/-- Whole-sample custody, charged pending/forgotten returns, and completion log (
). -/
structure Receiver (cfg : ProfileSetup) where
  /-- Complete samples waiting for acquisition. -/
  queue : List Bytes
  /-- Charges waiting for middleware return. -/
  pending : List (Nat × Bytes) := []
  /-- Samples retained by hint. -/
  retained : List (Nat × (Nat × Bytes)) := []
  /-- Samples held after delivery. -/
  held : List (Nat × Bytes) := []
  /-- Forgotten owners that remain permanently charged against `ownerLimit`. -/
  forgotten : List (Nat × Bytes) := []
  /-- Route and first refusal or loss per sample. -/
  counts : List (Nat × Cause) := []
  /-- Exactly-once completion observations keyed by acquisition ID. -/
  completions : List CompletionRecord := []
  /-- Next acquisition identity. -/
  next : Nat := 0
  deriving DecidableEq

/-- Total live charged owners including pending, retained, held and forgotten. -/
def chargedOwners {cfg : ProfileSetup} (s : Receiver cfg) : Nat :=
  s.pending.length + s.retained.length + s.held.length + s.forgotten.length

/-- Discard a retained sample exactly once, on the retaining route. -/
def discard {cfg : ProfileSetup} (s : Receiver cfg) (id : Nat) : Option (Receiver cfg) := do
  let (route, bs) ← s.retained.lookup id
  guard (s.pending.length < cfg.budget.returnLimit)
  return { s with
    retained := s.retained.filter (·.1 != id)
    pending := (id, bs) :: s.pending
    counts := (route, .retainedLoss) :: s.counts }

/-- Release a delivered sample without counting a discard. -/
def release {cfg : ProfileSetup} (s : Receiver cfg) (id : Nat) : Option (Receiver cfg) := do
  let bs ← s.held.lookup id
  guard (s.pending.length < cfg.budget.returnLimit)
  return { s with
    held := s.held.filter (·.1 != id)
    pending := (id, bs) :: s.pending }

/-- Forget a delivered sample: revokes read access while keeping its owner credit
permanently charged against the setup budget. -/
def forget {cfg : ProfileSetup} (s : Receiver cfg) (id : Nat) : Option (Receiver cfg) := do
  let bs ← s.held.lookup id
  return { s with
    held := s.held.filter (·.1 != id)
    forgotten := (id, bs) :: s.forgotten }

/-- Complete physical return once and emit an identifiable `CompletionRecord`. -/
def complete {cfg : ProfileSetup} (s : Receiver cfg) (id : Nat) : Option (Receiver cfg) := do
  guard ((s.pending.lookup id).isSome)
  guard (!s.completions.any (·.acquisitionId == id))
  let ev : CompletionRecord := ⟨id, cfg.core.handle.route.number⟩
  return { s with
    pending := s.pending.filter (·.1 != id)
    completions := ev :: s.completions }

/-- Disjoint pull outcomes, including exhaustion of work and owner capacity. -/
inductive Result where
  /-- No queued sample. -/
  | empty
  /-- Invocation exhausted its setup work units. -/
  | workLimit
  /-- No setup owner charge available. -/
  | ownerLimit
  /-- Delivered handle and value. -/
  | frame (id : Nat) (value : Message)
  deriving DecidableEq

/-- Internal bounded loop driven exclusively by `cfg.budget`. -/
def pullLoop (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (noCurrentMatch : Bool) (s : Receiver cfg) : Nat → Result × Receiver cfg
  | 0 => (.workLimit, s)
  | n + 1 =>
    match s.queue with
    | [] => (.empty, s)
    | bs :: tail =>
      if chargedOwners s ≥ cfg.budget.ownerLimit then (.ownerLimit, s)
      else
        let a : Receiver cfg := { s with queue := tail, next := s.next + 1 }
        let keep : Receiver cfg :=
          { a with retained := (s.next, cfg.core.handle.route.number, bs) :: s.retained }
        let verdict : Except Cause (Option Message) := do
          let some f := inspect cfg.core.limits cfg.core.base bs | throw .envelope
          if noCurrentMatch && hintUri ((bs.drop 24).take f.sourceHint) !=
              some cfg.core.handle.route.source then return none
          return some (← deliver cfg parse bs f)
        match verdict with
        | .ok (some m) => (.frame s.next m, { a with held := (s.next, bs) :: s.held })
        | .ok none => pullLoop cfg parse noCurrentMatch keep n
        | .error c =>
          let b : Receiver cfg :=
            { a with
              pending := (s.next, bs) :: s.pending
              counts := (cfg.core.handle.route.number, c) :: s.counts }
          pullLoop cfg parse noCurrentMatch b n

/-- Pull using the setup-fixed owner and work budgets. Callers cannot override
owner or work limits per call. -/
def pull (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (noCurrentMatch : Bool) (s : Receiver cfg) : Result × Receiver cfg :=
  pullLoop cfg parse noCurrentMatch s cfg.budget.workLimit

/-- Recheck a retained sample for a later receive, keeping its original charge. -/
def revisit (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (s : Receiver cfg) (id : Nat) : Option (Result × Receiver cfg) := do
  let (route, bs) ← s.retained.lookup id
  guard (route == cfg.core.handle.route.number)
  let f ← inspect cfg.core.limits cfg.core.base bs
  let a : Receiver cfg := { s with retained := s.retained.filter (·.1 != id) }
  match deliver cfg parse bs f with
  | .ok m => return (.frame id m, { a with held := (id, bs) :: a.held })
  | .error why =>
    return (.empty, { a with
      pending := (id, bs) :: a.pending
      counts := (route, why) :: a.counts })

end UPProtocol.Profile.Transport.LoLa
