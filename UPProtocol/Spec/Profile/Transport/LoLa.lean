import UPProtocol.Spec.Profile.Transport.Metadata
import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Profile.Transport.ZeroCopy
import UPProtocol.Spec.Transport.LoLa

/-!
# Profile LoLa receiver, fixed budgets and completion observations

Owns the Rust-profile LoLa fixed-size setup, metadata hand-back, setup-fixed owner and
work budgets, and actor-specific completion events above neutral
`UPProtocol.Spec.Transport.LoLa`.

## Main definitions

`ProfileKind`, `LoLaBudget`, `ProfileSetup`, `rustSetup`, `Cause`, `handBack`,
`CompletionRecord`, `Receiver`, `discard`, `release`, `forget`, `complete`, `Result`,
`pull`, `revisit`, `RegisteredCallable`, `RegisteredCallable.minimumElapsed`, `mayFree`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.LoLa` for proofs of `fields_first`,
`refusal_hides_payload`, `rust_length`, `discard_once`, `setup_enforces_return_covers_owners`,
`pull_respects_owner_limit`, `pull_preserves_bounds`, `revisit_preserves_bounds`,
`release_always_succeeds`, `complete_emits_observation_once`, `no_point_never_free`,
`no_point_never_free_idle`, `mayFree_custody_independent`,
`documented_point_kept_until_reached`, `documented_point_reached_frees`,
`minimum_kept_until_elapsed`, `minimum_not_no_use_point`, `mayFree_iff`,
`minimum_boundary`.

## up-spec References

* `up-l1/bindings/lola/routing-hints-and-general-rules.adoc`
  * `dsn~up-transport-lola-retained-discard-counted-at-most-once~1`
* `safety/requirements/up-rust/up-l1/bindings/lola/sample-envelope-and-refusals.adoc`
  * `req~ssr-binding-lola-envelope-checks~1`
  * `req~ssr-binding-lola-pull-refused-sample-one-work-unit~1`
* `safety/requirements/up-rust/up-l1/bindings/lola/sample-and-callback-lifetimes.adoc`
  * `req~ssr-binding-lola-callback-documented-point~1`
  * `req~ssr-binding-lola-callback-documented-point-uses~1`
  * `req~ssr-binding-lola-callback-no-point~1`
  * `req~ssr-binding-lola-callback-no-point-uses~1`
  * `req~ssr-binding-lola-callback-minimum-kept~3`
  * `req~ssr-binding-lola-callback-minimum-uses-kept~1`
  * `req~ssr-binding-lola-callback-minimum-not-no-use-point~1`
* `safety/requirements/up-rust/up-l1/bindings/lola/capacity-and-overflow.adoc`
* `safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc`
-/

namespace UPProtocol.Profile.Transport.LoLa

open UPProtocol.Transport
open UPProtocol.Transport.LoLa
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Routes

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

/-- Run admission once. Only receiver profiles with mandatory metadata can construct
a setup. The selected delivery method is checked separately at each call boundary. -/
abbrev profileSupported (h : ProfileHandle) (r : Limits) (base : Nat) (others : List Nat)
    (p : ProfileKind) (b : LoLaBudget) : Prop :=
  LoLa.supported h.core r base others = true ∧ h.direction.hasReceiver = true ∧
    r.metadataRequired = true ∧ (p = .rust → h.core.route.fixed = true) ∧
    0 < b.ownerLimit ∧ 0 < b.workLimit ∧ b.ownerLimit ≤ b.returnLimit

/-- Prepared receiver with a single route, mapping and evidence for all budgets. -/
structure ProfileSetup where
  /-- Normalized receiver profile. -/
  handle : ProfileHandle
  /-- Physical envelope limits. -/
  limits : Limits
  /-- Local mapping. -/
  base : Nat
  /-- Other mappings. -/
  others : List Nat
  /-- Selected profile. -/
  profile : ProfileKind
  /-- Setup-fixed credits. -/
  budget : LoLaBudget
  /-- The neutral setup and the additional profile obligations. -/
  profileChecked : profileSupported handle limits base others profile budget

/-- The neutral mapping is a projection, so its handle cannot drift from the profile. -/
def ProfileSetup.core (cfg : ProfileSetup) : LoLa.Setup :=
  ⟨cfg.handle.core, cfg.limits, cfg.base, cfg.others, cfg.profileChecked.1⟩

/-- Set up the fixed-slot profile only with a checked receiver. -/
def rustSetup (h : ProfileHandle) (r : Limits) (base : Nat) (others : List Nat)
    (b : LoLaBudget) : Option ProfileSetup :=
  if ok : profileSupported h r base others .rust b then
    some ⟨h, r, base, others, .rust, b, ok⟩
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

/-- Both observers identify the same route and monotone acquisition generation. -/
def CompletionRecord.observations (e : CompletionRecord) :
    ZeroCopy.ReleaseObservations CompletionRecord :=
  ZeroCopy.observeRelease e true

/-- Whole-sample custody including pending, retained, held and forgotten charges. -/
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
  /-- Both counters change at actual completion only. -/
  releases : ZeroCopy.ReleaseCounts := {}
  /-- Next acquisition generation. Identities never wrap or repeat. -/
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

/-- Search only setup-bounded pending work. A future generation cannot complete and
a consumed generation is absent on replay. History is output only. -/
def complete {cfg : ProfileSetup} (s : Receiver cfg) (id : Nat) : Option (Receiver cfg) := do
  guard ((s.pending.drop cfg.budget.returnLimit).isEmpty && id < s.next)
  guard ((s.pending.lookup id).isSome)
  let ev : CompletionRecord := ⟨id, cfg.core.handle.route.number⟩
  return { s with
    pending := s.pending.filter (·.1 != id)
    completions := ev :: s.completions
    releases := s.releases.record ev.observations }

/-- Disjoint pull outcomes, including exhaustion of work and owner capacity. -/
inductive Result where
  /-- Entry failed without inspecting, charging or refusing a sample. -/
  | denied (code : UCode)
  /-- No queued sample. -/
  | empty
  /-- Invocation exhausted its setup work units. -/
  | workLimit
  /-- No setup owner charge available. -/
  | ownerLimit
  /-- Delivered handle and value. -/
  | frame (id : Nat) (value : Message)
  deriving DecidableEq

/-- Check every mapping, including the first payload address when there are no octets. -/
def strideOK (r : Limits) (h : Fields) (base stride : Nat) (peers : List Nat) : Bool :=
  widths h && setupMaps r base peers && stride % r.alignment == 0 &&
  (base :: peers).all fun b => fitsChecked h r b stride && b + h.offset ≤ r.addressMax

/-- Each invocation carries proof of method selection and of the remaining allowance.
Every recursive edge spends exactly one unit, even for retained or refused samples.
When `stride = some n`, fixed-slot envelope length and peer-mapping bounds (`strideOK`) are
enforced before hint matching or metadata delivery. -/
def pullLoop (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (noCurrentMatch : Bool) (allowed : cfg.handle.receiveStatus .zeroCopy .pull = .ok)
    (s : Receiver cfg) : (fuel : Nat) → fuel ≤ cfg.budget.workLimit →
    (stride : Option Nat := none) → Result × Receiver cfg
  | 0, _, _ => (.workLimit, s)
  | n + 1, bound, stride =>
    match s.queue with
    | [] => (.empty, s)
    | bs :: tail =>
      if chargedOwners s ≥ cfg.budget.ownerLimit then (.ownerLimit, s)
      else
        let a : Receiver cfg := { s with queue := tail, next := s.next + 1 }
        let keep : Receiver cfg :=
          { a with retained := (s.next, cfg.core.handle.route.number, bs) :: s.retained }
        let verdict : Except Cause (Option Message) := do
          let some f := inspectChecked cfg.core.limits cfg.core.base bs | throw .envelope
          if !stride.all (fun st =>
              bs.length == st && strideOK cfg.limits f cfg.base st cfg.others) then
            throw .envelope
          if noCurrentMatch && hintUri ((bs.drop 24).take f.sourceHint) !=
              some cfg.core.handle.route.source then return none
          return some (← deliver cfg parse bs f)
        match verdict with
        | .ok (some m) => (.frame s.next m, { a with held := (s.next, bs) :: s.held })
        | .ok none =>
          pullLoop cfg parse noCurrentMatch allowed keep n (Nat.le_of_succ_le bound) stride
        | .error c =>
          let b : Receiver cfg :=
            { a with
              pending := (s.next, bs) :: s.pending
              counts := (cfg.core.handle.route.number, c) :: s.counts }
          pullLoop cfg parse noCurrentMatch allowed b n (Nat.le_of_succ_le bound) stride

/-- Pull using the setup-fixed owner and work budgets. Callers cannot override
owner or work limits per call. Pass `stride := some n` on fixed-slot Rust routes to enforce
`strideOK` across `cfg.base :: cfg.others` (matching `screenedSample`). -/
def pull (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (noCurrentMatch : Bool) (s : Receiver cfg) (stride : Option Nat := none) :
    Result × Receiver cfg :=
  if ok : cfg.handle.receiveStatus .zeroCopy .pull = .ok then
    pullLoop cfg parse noCurrentMatch ok s cfg.budget.workLimit (Nat.le_refl _) stride
  else (.denied (cfg.handle.receiveStatus .zeroCopy .pull), s)

/-- Revisit the original sample first. A refusal keeps its charge pending and spends
exactly one inspection, then the same decoder continues with the residual allowance. -/
def revisit (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (s : Receiver cfg) (id : Nat) (stride : Option Nat := none) : Option (Result × Receiver cfg) :=
  if ok : cfg.handle.receiveStatus .zeroCopy .pull = .ok then do
    let (route, bs) ← s.retained.lookup id
    guard (route == cfg.core.handle.route.number)
    let a : Receiver cfg := { s with retained := s.retained.filter (·.1 != id) }
    let verdict := match inspectChecked cfg.core.limits cfg.core.base bs with
      | none => Except.error Cause.envelope
      | some f =>
        if !stride.all (fun st =>
            bs.length == st && strideOK cfg.limits f cfg.base st cfg.others) then
          Except.error Cause.envelope
        else deliver cfg parse bs f
    match verdict with
    | .ok m => return (.frame id m, { a with held := (id, bs) :: a.held })
    | .error why =>
      let pending := { a with
        pending := (id, bs) :: a.pending
        counts := (route, why) :: a.counts }
      return pullLoop cfg parse false ok pending (cfg.budget.workLimit - 1) (Nat.sub_le _ _) stride
  else some (.denied (cfg.handle.receiveStatus .zeroCopy .pull), s)

/-- A callable that the binding registered with LoLa, with the no-use point that LoLa's
documentation names for it, if any, and the minimum validity that LoLa publishes for it, if
any. The custody lists of `Receiver` say nothing about callable lifetime, so this record stands
beside the receiver and changes none of its transitions. -/
structure RegisteredCallable where
  /-- Registration identity. -/
  id : Nat
  /-- The documented point after which LoLa uses neither the callable nor what it uses.
  `none` when LoLa's documentation names no such point. -/
  noUsePoint : Option Nat := none
  /-- Published minimum validity, as time elapsed since registration: the callable and every
  address and captured dependency given with it stay valid at least this long, even when the
  documented no-use point comes earlier. `none` when LoLa publishes no minimum. A minimum is
  never a no-use point (`req~ssr-binding-lola-callback-minimum-kept~3`,
  `req~ssr-binding-lola-callback-minimum-uses-kept~1`,
  `req~ssr-binding-lola-callback-minimum-not-no-use-point~1`). -/
  minValidity : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether the published minimum validity of `c` has run out once `elapsed` has passed since
registration. With no published minimum nothing beyond the no-use point is required. -/
def RegisteredCallable.minimumElapsed (c : RegisteredCallable) (elapsed : Nat) : Bool :=
  c.minValidity.all (· ≤ elapsed)

/-- Whether the binding may free a registered callable and what it uses, in receiver state
`s`, once LoLa has passed the no-use points in `reached` and `elapsed` has passed since
registration (`req~ssr-binding-lola-callback-documented-point~1`,
`req~ssr-binding-lola-callback-documented-point-uses~1`,
`req~ssr-binding-lola-callback-no-point~1`,
`req~ssr-binding-lola-callback-no-point-uses~1`,
`req~ssr-binding-lola-callback-minimum-kept~3`,
`req~ssr-binding-lola-callback-minimum-uses-kept~1`).
Only a documented point that has been passed permits the free, and only once any published
minimum validity has also run out. Custody grants nothing: an empty pending list or an idle
queue is not a no-use point. A published minimum alone is never a no-use point
(`req~ssr-binding-lola-callback-minimum-not-no-use-point~1`). Without a documented point the
callable stays valid until the process is gone, which no receiver state models. -/
def mayFree {cfg : ProfileSetup} (_s : Receiver cfg) (reached : List Nat) (elapsed : Nat)
    (c : RegisteredCallable) : Bool :=
  match c.noUsePoint with
  | none => false
  | some p => reached.contains p && c.minimumElapsed elapsed

/-- Decode and admit the actual metadata before retaining a sample. -/
def screenedSample (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (stride : Nat) (bs : Bytes) : Except Cause Message := do
  let some h := inspectChecked cfg.limits cfg.base bs | throw .envelope
  if bs.length != stride || !strideOK cfg.limits h cfg.base stride cfg.others then throw .envelope
  deliver cfg parse bs h

/-- Dequeue a single sample. Refused dequeues also keep their return owner. -/
def screenedPull (cfg : ProfileSetup) (parse : Bytes → Option Metadata.Decoded)
    (matchesNow : Message → Bool) (stride backing depth : Nat) (s : Receiver cfg) :
    Option (Receiver cfg) := do
  guard (cfg.handle.receiveStatus .zeroCopy .pull == .ok &&
    cfg.budget.ownerLimit ≤ min backing depth && depth ≤ 255 && cfg.budget.workLimit ≤ 255 &&
    chargedOwners s < cfg.budget.ownerLimit)
  let bs :: tail := s.queue | none
  let a : Receiver cfg := { s with queue := tail, next := s.next + 1 }
  let route := cfg.core.handle.route.number
  match screenedSample cfg parse stride bs with
  | .error reason =>
    return { a with pending := (s.next,bs) :: s.pending, counts := (route,reason) :: s.counts }
  | .ok m =>
    if matchesNow m then return { a with held := (s.next,bs) :: s.held }
    return { a with retained := (s.next,route,bs) :: s.retained }

/-- Newest first. Charge each displaced sample even when one batch exceeds depth. -/
def newestBatch (depth : Nat) (older arrivals : List Bytes) : List Bytes × Nat :=
  let xs := arrivals.reverse ++ older
  (xs.take depth, xs.length - depth)

/-- Closing still waits for forgotten owners and pending physical returns. -/
def canDestroy (cfg : ProfileSetup) (s : Receiver cfg) (closed allocating : Bool) : Bool :=
  closed && !allocating && s.queue.isEmpty && chargedOwners s == 0

/-- A handle may be reused, but each allocation has its own completion token. -/
structure SlotToken where
  /-- Channel lifetime. -/
  generation : Nat
  /-- Handle claiming the permit. -/
  owner : Nat
  /-- Successful reservation sequence within the channel. -/
  ordinal : Nat
  deriving DecidableEq, Repr

/-- One fixed-stride route object shared by all handles. Closing leaves return ownership intact. -/
structure Channel where
  /-- Handle fence. -/
  generation : Nat
  /-- Unregistered. -/
  closing : Bool
  /-- Subscription acknowledged. -/
  live : Bool
  /-- Single outstanding allocatee. -/
  permit : Option SlotToken
  /-- Never recycled during this channel generation. -/
  next : Nat
  /-- Irrevocable physical debts. -/
  awaiting : List SlotToken
  /-- Entire stride including tail. -/
  contents : Bytes
  /-- Work permitted during shutdown. -/
  wake : Bool
  /-- Pinned positive fixed slot stride for this channel. -/
  stride : Nat := 0
  deriving DecidableEq

/-- The nonblocking reserve and the parked waiter enforce the pinned positive stride and wait for
any physical slot debt in `awaiting` to return before overwriting `contents`. -/
def trySlot (s : Channel) (generation owner size stride : Nat) (wait : Bool) :
    Channel × Bool :=
  if s.closing || !s.live || generation != s.generation || stride == 0 ||
      stride != s.stride || size > stride || !s.awaiting.isEmpty then (s, false)
  else if s.permit.isSome then ({ s with wake := s.wake || wait }, false)
  else
    ({ s with
        permit := some ⟨generation, owner, s.next⟩
        next := s.next + 1
        contents := List.replicate stride 0 }, true)

/-- Busy leaves the permit with the caller. Once `exposed = true`, shared contents are never wiped
and publication stays uncertain (`none`), even if `closing` or `!live`. Pre-exposure failed fills,
closing, or non-live channels wipe and queue return with `some false`. -/
def finishSlot (s : Channel) (token : SlotToken) (busy : Bool) (fill : Option Bytes)
    (exposed : Bool) : Channel × Option Bool :=
  if token.generation != s.generation || s.permit != some token || busy then (s, none)
  else if exposed then
    let bytes := (fill.filter (·.length == s.contents.length)).getD s.contents
    ({ s with permit := none, awaiting := token :: s.awaiting, contents := bytes, wake := true },
     none)
  else
    let write := fill.filter (fun bs => !s.closing && s.live && bs.length == s.contents.length)
    let bytes := write.getD (List.replicate s.contents.length 0)
    ({ s with permit := none, awaiting := token :: s.awaiting, contents := bytes, wake := true },
     some write.isSome)

/-- The return worker checks the complete acquisition token. Failed completions remain queued. -/
def returnedSlot (s : Channel) (token : SlotToken) (completed : Bool) : Channel :=
  if token.generation == s.generation && completed then {s with awaiting := s.awaiting.erase token}
  else s

/-- Shared endpoints remain allocated through pending callbacks and RX returns. -/
def deleteChannel (s : Channel) (rx callbacks : Nat) : Bool :=
  s.closing && !s.live && s.permit.isNone && s.awaiting.isEmpty && rx == 0 && callbacks == 0

end UPProtocol.Profile.Transport.LoLa
