import UPProtocol.Spec.Profile.Transport.Iceoryx2

/-!
# Profile iceoryx2 deferred return bank, endpoint provisioning and occupancy

This profile models bounded receiver storage and atomic owner transitions. It includes
* separate checked endpoint provisioning (`A`, `E`, `E ≥ 2 * H`, per-route
  budgets summing within shared `H`).
* per-incarnation occupancy invariant (`occupied ≤ publisher`) deriving room
  for the pinned producing worker from `completion ≥ publisher`.
* coherent commit disposition per tenure rejecting contradictory fault evidence.
* queued route and incarnation provenance, checked against the independently reserved debit
  through physical commit, release and terminal accounting.
* bounded retired membership: retirement is refused at preflight once retired membership
  reaches the retired-connection capacity `E` (`retiredCount ≤ extraLimit`).
* a bounded call-level pull loop (`pullCall`) that consumes one work unit per examined sample,
  advances past refusals while work, route budget and genuine `H` capacity remain, and
  distinguishes delivery, empty, work-bound stop, `H`/route exhaustion (an error carrying a
  `UCode`) and failure.

## Main definitions

`Bank`, `EndpointProvision`, `EnvelopeFailure`, `ProvisionError`, `firstDuplicate`,
`diagnoseEnvelope`, `provisionWith`, `provisionEndpoints`, `activeCount`, `retiredCount`,
`routeUsed`, `routeBudgetOk`, `routeAttributed`, `winner`, `lifecycle`, `localStep`, `workerStep`,
`propose`, `valid`, `occupancyBound`, `step`, `receiveHead`, `PullOutcome`, `doneCell`,
`prepareCell`, `provisionPull`, `PullReceiver.resolve`, `selectRoute`, `pullTrace`, `pullCall`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.ReturnBank`.

## up-spec References

* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/independent-return-cells.adoc`
  * `req~ssr-binding-iceoryx2-return-core-completion-mapping~1`
  * `req~ssr-binding-iceoryx2-cell-holds-incarnation-identity~2`
  * `req~ssr-binding-iceoryx2-cell-lease-live-interval~1`
  * `req~ssr-binding-iceoryx2-cell-lease-pins-incarnation~2`
  * `req~ssr-binding-iceoryx2-cell-holds-sample~1`
  * `req~ssr-binding-iceoryx2-cell-holds-identity~2`
* `up-l1/utransport-zerocopy/receive-and-teardown.adoc`
  * `req~utransport-zerocopy-pull-one-of-three~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-checks.adoc`
  * `req~ssr-binding-iceoryx2-next-sample~2`
* `safety/requirements/up-rust/up-l1/wires/frame-metadata-contract.adoc`
  * `req~ssr-wire-metadata-decode-format-only~1`
* `safety/requirements/up-rust/up-l1/payload-paths/route-admission-and-refusals.adoc`
  * `req~ssr-route-admitted~1`
  * `req~ssr-route-refused-named~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/setup-envelope.adoc`
  * `req~ssr-binding-iceoryx2-completion-queue-reserved~3`
  * `req~ssr-binding-iceoryx2-completion-queue-bound~2`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/receive-budgets-and-reclamation.adoc`
  * `req~ssr-binding-iceoryx2-expired-buffer~1`
  * `req~ssr-binding-iceoryx2-aggregate-budget~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/sample-layout-slots.adoc`
  * `req~ssr-binding-iceoryx2-sample-charged~1`
  * `req~ssr-binding-iceoryx2-sample-charged-aggregate~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/activation-and-arrival-reporting.adoc`
  * `req~ssr-binding-iceoryx2-concurrent-receive-no-fabricated-result~1`
  * `req~ssr-binding-iceoryx2-concurrent-receive-ordinary-path~2`
  * `req~ssr-binding-iceoryx2-genuine-h-exhaustion-refused~2`
* `safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc`
  * `req~ssr-bound-work~1`
* `safety/requirements/up-rust/up-l1/bindings/lifecycle/drop-panics-bounds-and-retirement.adoc`
  * `req~ssr-binding-receive-progress~1`
  * `req~ssr-binding-receive-per-call-bound~1`
  * `req~ssr-binding-receive-bounded-queue~1`
  * `req~ssr-binding-receive-queue-qos~1`
* `safety/requirements/up-rust/up-l1/bindings/interface/binding-scope-and-qos.adoc`
  * `req~ssr-binding-setting-refused-in-preparation~1`
  * `req~ssr-binding-setting-not-replaced-silently~1`
* `up-l1/bindings/iceoryx2.adoc`
  * `def~binding-iceoryx2-service-depth-compatibility~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/pre-pop-and-drop-publication.adoc`
  * `req~ssr-binding-iceoryx2-inspection-stop-precedes-n-increment~1`
  * `req~ssr-binding-iceoryx2-inspection-stop-rollback-cell~1`
  * `req~ssr-binding-iceoryx2-inspection-stop-rollback-h-credit~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/cell-reuse-and-teardown.adoc`
  * `req~ssr-binding-iceoryx2-ds-claims-exclusive-destruction~1`
  * `req~ssr-binding-iceoryx2-ds-publishes-destruction-complete~1`
  * `req~ssr-binding-iceoryx2-t-reserves-h-before-reserved~1`
  * `req~ssr-binding-iceoryx2-done-ends-h-once~1`
  * `req~ssr-binding-iceoryx2-reclaim-no-second-h-credit~1`
  * `req~ssr-binding-iceoryx2-t-acquire-done-before-free~1`
  * `req~ssr-binding-iceoryx2-t-observes-ack-before-replace~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-release-and-accounting.adoc`
  * `req~ssr-binding-iceoryx2-release-decrement-after-lease-inert~1`
  * `req~ssr-binding-iceoryx2-prepub-ambiguous-retains-cap~1`
  * `req~ssr-binding-iceoryx2-producer-release~1`
  * `req~ssr-binding-iceoryx2-release-finishes-queue-method~2`
  * `req~ssr-binding-iceoryx2-prepub-fault-retains-charges~1`
  * `req~ssr-binding-iceoryx2-terminal-accounting-window~1`
  * `req~ssr-binding-iceoryx2-four-distinct-milestones~1`
* `safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-arbitration.adoc`
  * `req~ssr-binding-iceoryx2-arbitrator-selects-first-true~1`
-/

namespace UPProtocol.Profile.Transport.ReturnBank

open UPProtocol.Transport
open UPProtocol.Transport.Iceoryx2
open UPProtocol.Profile.Transport.Metadata
open UPProtocol.Profile.Transport.Iceoryx2

/-- Endpoint slots keep their S charge through destruction and failed cleanup. Reserve
slots start `vacant` and cannot accept arrivals until activated within ceiling `A`
-/
inductive Membership where
  /-- Vacant reserve slot outside the active ceiling `A`. -/
  | vacant
  /-- Active registry slot. -/
  | active
  /-- Retired but queued data may still drain. -/
  | retiredOpen
  /-- Acquire-sealed with zero pins. -/
  | sealed
  /-- Detached and destruction-ready. -/
  | detached
  /-- Manager has exclusive destruction authority. -/
  | destroying
  /-- Cleanup failed and S remains charged. -/
  | failed
  /-- Destruction-complete published. -/
  | acknowledged
  deriving DecidableEq

/-- Retired membership: retired but not yet destruction-acknowledged. Physical occupancy (S) is
counted separately; retired membership is bounded by the retired-connection capacity `E`. -/
def Membership.retired : Membership → Bool
  | .retiredOpen | .sealed | .detached | .destroying | .failed => true
  | _ => false

/-- The endpoint and exact generation used by a pin, live lease or recorded identity. -/
structure Lease where
  /-- Index into the endpoint ledger. -/
  endpoint : Nat
  /-- Identity of this endpoint lifetime. -/
  incarnation : Nat
  deriving DecidableEq

/-- Producer control is a single protected word per return queue. -/
inductive Producer where
  /-- No producer capability outstanding. -/
  | free
  /-- One worker holds arbitration authority. -/
  | arbitrating (worker : Nat)
  /-- Only the named worker may produce. -/
  | granted (worker : Nat)
  deriving DecidableEq

/-- Per-endpoint request flags, round-robin cursor and actual arrival/return queues. -/
structure Endpoint where
  /-- Replacement generation. -/
  incarnation : Nat := 0
  /-- Retirement and destruction status. -/
  membership : Membership := .active
  /-- Interleaved route FIFOs in one bounded queue. Arrival fixes the route. -/
  incoming : List (Nat × Option Nat) := []
  /-- Samples physically committed to the return queue. -/
  returned : List Nat := []
  /-- Exclusive queue authorization. -/
  producer : Producer := .free
  /-- Workers with a published request. -/
  requests : List Nat := []
  /-- First position for the next cyclic arbitration. -/
  cursor : Nat := 0
  deriving DecidableEq

/-- A pre-reservation debit is external to the physical FREE cell. -/
inductive Phase where
  /-- Uncharged physical cell. -/
  | free
  /-- External H debit before RESERVED. -/
  | debited
  /-- Charged cell reserved. -/
  | reserved
  /-- Endpoint pinned before queue access. -/
  | pinned
  /-- Holder owns the sample. -/
  | live
  /-- Drop published the body. -/
  | ready
  /-- Private worker acquired READY. -/
  | claimed
  /-- Request flag published. -/
  | requested
  /-- Producer grant acquired and request cleared. -/
  | producing
  /-- Return physically committed, confirmation still pending. -/
  | committed
  /-- Commit confirmed and queue method completed. -/
  | finished
  /-- Producer authority released. -/
  | released
  /-- Payload access disarmed. -/
  | inert
  /-- Final pin removed, H still charged. -/
  | decremented
  /-- Terminal word published and H repaid. -/
  | done
  /-- Fault pending. The live record and both charges remain even after publication. -/
  | fault
  deriving DecidableEq

/-- Fault observations distinguish proved rollback from an uncertain producer. -/
inductive Fault where
  /-- No commit and queue proved quiescent. -/
  | uncommittedQuiescent
  /-- The worker lacks confirmation, independently of physical publication. -/
  | uncertain
  deriving DecidableEq

/-- Per-cell terminal word models a lifetime wrapping tally alongside the phase and any
bound route debit. -/
structure Owner where
  /-- Fresh identity assigned on debit. -/
  tenure : Nat := 0
  /-- Physical or logical milestone. -/
  phase : Phase := .free
  /-- Target of n from pre-pop pin through final decrement, independent of lease validity. -/
  pin : Option Lease := none
  /-- Exclusive custody moves to the queue at commit. The live record lasts until disarm. -/
  custody : Option Nat := none
  /-- Immutable populated identity (sample, slot incarnation, route), retained through DONE. -/
  identity : Option (Nat × Lease × Option Nat) := none
  /-- Bound route identifier charged against its per-route owner budget until repayment. -/
  route : Option Nat := none
  /-- Coherent fault disposition for this tenure. -/
  faults : List Fault := []
  /-- Lifetime completion count modulo 2^32. -/
  tally : UInt32 := 0
  deriving DecidableEq

/-- The live Sample and ReturnLease start together at populated pop. Commit transfers
custody, release relinquishes the grant, and only disarm ends the live interval. -/
def Owner.liveRecord (c : Owner) : Option (Nat × Lease × Option Nat) :=
  match c.phase with
  | .live | .ready | .claimed | .requested | .producing | .committed | .finished
  | .released | .fault => c.identity
  | _ => none

/-- Whole live sample, even after its custody has moved to the completion queue. -/
def Owner.sample (c : Owner) : Option Nat := c.liveRecord.map Prod.fst

/-- Live lease authority. Neither the pending n target nor an old identity grants it. -/
def Owner.lease (c : Owner) : Option Lease := c.liveRecord.map (·.2.1)

/-- Per-endpoint queue geometry is independent of aggregate owners H and endpoints S. -/
structure Bounds where
  /-- Submission queue Q. -/
  submission : Nat
  /-- Static publisher sample count N. -/
  publisher : Nat
  /-- Installed completion capacity Kc. -/
  completion : Nat
  deriving DecidableEq

/-- A single route at setup, including its selected decoder and examination budget. -/
structure PullBinding where
  /-- Limits, direction and codec fixed by the binding. -/
  channel : BoundChannel
  /-- Setup-approved per-call examination count. -/
  work : Nat

/-- Aggregate H and S budgets, active ceiling A, reserve E, per-route owner budgets,
physical slots, and an unbounded proof log of repayments. -/
structure Bank where
  /-- Aggregate H budget. -/
  capacity : Nat
  /-- Endpoint S budget (`activeLimit + extraLimit`). -/
  slots : Nat
  /-- Active endpoint ceiling `A`. -/
  activeLimit : Nat := slots
  /-- Reserve/reclamation endpoint count `E`. -/
  extraLimit : Nat := 0
  /-- Retained per-route owner budgets `(routeId, limit)` within aggregate `H`. -/
  routeBudgets : List (Nat × Nat) := []
  /-- Uniform per-endpoint queue capacities for this instance. -/
  bounds : Bounds
  /-- Reserved storage, distinct from both operating queues and history. -/
  reserved : Nat × Nat
  /-- Refusals by sample, holding route and first responsible actor. -/
  refusals : List (Nat × Nat × Refusal) := []
  /-- Independent owner cells. -/
  cells : List Owner
  /-- Fixed endpoint ledger. -/
  endpoints : List Endpoint
  /-- Fresh identity supply shared by arrivals and tenures. -/
  next : Nat := 0
  /-- H credits debited before reservation and repaid on rollback or DONE. -/
  debits : Nat := 0
  /-- Arrival history for the sample-conservation check. -/
  arrivals : List Nat := []
  /-- Ghost origin for each arrival. Runtime selection uses only the bounded queues. -/
  origins : List (Nat × Lease × Option Nat) := []
  /-- Returns collected by the publisher or archived at successful manager teardown. -/
  archived : List Nat := []
  /-- Ghost record of terminal tenures. -/
  repayments : List Nat := []
  /-- Installed profile channels. Only the deployment constructor supplies these functions. -/
  bindings : List PullBinding := []

/-- Provision a bank with separate active ceiling `A`, vacant reserve `E`, and retained
per-route owner budgets. -/
def provisionWith (h active extra : Nat) (q : Bounds)
    (routeBudgets : List (Nat × Nat) := []) : Bank :=
  let s := active + extra
  { capacity := h
    slots := s
    activeLimit := active
    extraLimit := extra
    routeBudgets := routeBudgets
    cells := List.replicate h {}
    endpoints := List.replicate active {} ++ List.replicate extra { membership := .vacant }
    bounds := q
    reserved := (s * q.submission, s * q.completion) }

/-- Provision a uniform queue envelope where all `s` slots start active (`A = s, E = 0`). -/
def provision (h s : Nat) (q : Bounds) : Bank :=
  provisionWith h s 0 q []

/-- Check the uniform queue, context, flag and producer bounds at 64-bit width,
sharing `Routes.bankArithmeticOk` with `SetupEnvelope` validation. -/
def fitsBank (h s : Nat) (q : Bounds) : Bool :=
  Routes.bankArithmeticOk h s s q.submission q.publisher q.completion

/-- Specific failed guarantee or resource for queue envelope setup. -/
inductive EnvelopeFailure where
  /-- Modeled 64-bit arithmetic bound exceeded. -/
  | widthOverflow
  /-- Submission queue capacity `Q` must be positive. -/
  | zeroSubmission
  /-- Publisher slot count `N` must be positive. -/
  | zeroPublisher
  /-- Completion capacity `Kc` below publisher count `N`. -/
  | completionBelowPublisher (completion publisher : Nat)
  /-- Provisioned submission storage below `S * Q`. -/
  | insufficientSubmissionStorage (provided required : Nat)
  /-- Provisioned completion storage below `S * Kc`. -/
  | insufficientCompletionStorage (provided required : Nat)
  deriving DecidableEq, Repr

/-- Diagnose the first failed queue envelope resource or guarantee. -/
def diagnoseEnvelope (h s : Nat) (q : Bounds) (sub ret : Nat) : Option EnvelopeFailure :=
  if !fitsBank h s q then some .widthOverflow
  else if Routes.queuesFit s q.submission q.publisher q.completion sub ret then
    if sub ≥ Routes.u64Limit || ret ≥ Routes.u64Limit then some .widthOverflow else none
  else if q.submission == 0 then some .zeroSubmission
  else if q.publisher == 0 then some .zeroPublisher
  else if q.completion < q.publisher then
    some (.completionBelowPublisher q.completion q.publisher)
  else if sub < s * q.submission then
    some (.insufficientSubmissionStorage sub (s * q.submission))
  else some (.insufficientCompletionStorage ret (s * q.completion))

/-- Refuse insufficient completion capacity or storage for any endpoint. -/
def configure (h s : Nat) (q : Bounds) (sub ret : Nat) : Option Bank :=
  if (diagnoseEnvelope h s q sub ret).isSome then none
  else some (provision h s q)

/-- Return the first actually repeated route identifier in a list. -/
def firstDuplicate : List Nat → Option Nat
  | [] => none
  | r :: rs => if rs.contains r then some r else firstDuplicate rs

/-- Separate deployment endpoint provisioning parameters. -/
structure EndpointProvision where
  /-- Active endpoints `A`. -/
  activeEndpoints : Nat
  /-- Extra replacement/reclamation endpoints `E` (must satisfy `E ≥ 2 * H`). -/
  extraEndpoints : Nat
  /-- Individual route owner budgets within shared `H` (paired as `(routeId, limit)`). -/
  routeBudgets : List (Nat × Nat)
  /-- Aggregate shared owner budget `H`. -/
  aggregateH : Nat
  /-- Uniform per-endpoint queue bounds. -/
  bounds : Bounds
  /-- Provisioned submission storage. -/
  subStorage : Nat
  /-- Provisioned completion storage. -/
  retStorage : Nat
  deriving DecidableEq

/-- Typed failure causes for deployment endpoint provisioning. -/
inductive ProvisionError where
  /-- Zero active endpoints or zero aggregate H. -/
  | zeroCapacity
  /-- Extra endpoints `E` below `2 * H`. -/
  | insufficientExtraEndpoints (extra required : Nat)
  /-- Raw unbudgeted fixtures do not qualify as deployment receivers. -/
  | missingRoutes
  /-- Duplicate route identity in shared receiver provisioning (names actual duplicate). -/
  | duplicateRoute (route : Nat)
  /-- A route declared a zero owner budget. -/
  | zeroRouteBudget (route : Nat)
  /-- Sum of individual route budgets exceeds aggregate `H`. -/
  | routeBudgetsExceedH (total available : Nat)
  /-- Underlying queue envelope check failed, preserving the exact failed resource/guarantee. -/
  | queueEnvelopeInvalid (reason : EnvelopeFailure)
  deriving DecidableEq, Repr

/-- Checked deployment provisioning establishing `S = A + E`, `E ≥ 2 * H`, `A` active and
`E` vacant reserve endpoints, retained per-route owner budgets within shared `H`, and the
queue envelope. -/
def provisionEndpoints (ep : EndpointProvision) : Except ProvisionError Bank := do
  if ep.activeEndpoints == 0 || ep.aggregateH == 0 then
    throw .zeroCapacity
  if !Routes.endpointsFit ep.aggregateH (ep.activeEndpoints + ep.extraEndpoints)
      ep.activeEndpoints ep.extraEndpoints then
    throw (.insufficientExtraEndpoints ep.extraEndpoints (2 * ep.aggregateH))
  if let some dup := firstDuplicate (ep.routeBudgets.map Prod.fst) then
    throw (.duplicateRoute dup)
  if ep.routeBudgets.isEmpty then throw .missingRoutes
  match ep.routeBudgets.find? (fun p => p.2 == 0) with
  | some (r, _) => throw (.zeroRouteBudget r)
  | none => pure ()
  let total := ep.routeBudgets.foldl (fun acc p => acc + p.2) 0
  if total > ep.aggregateH then
    throw (.routeBudgetsExceedH total ep.aggregateH)
  let s := ep.activeEndpoints + ep.extraEndpoints
  if let some why := diagnoseEnvelope ep.aggregateH s ep.bounds ep.subStorage ep.retStorage then
    throw (.queueEnvelopeInvalid why)
  return provisionWith ep.aggregateH ep.activeEndpoints ep.extraEndpoints ep.bounds
    ep.routeBudgets

/-- A finite default envelope, with one incoming position and H further publisher slots. -/
def initial (h s : Nat) : Bank := provision h s ⟨1, h + 1, h + 1⟩

/-- The tally is not an incarnation token. Tenures are minted at the external debit. -/
def charged (c : Owner) : Bool := c.phase != .free && c.phase != .done

/-- Aggregate H includes pending reservations, faulted cells and outstanding leases. -/
def used (b : Bank) : Nat := (b.cells.filter charged).length

/-- Count of currently active endpoints in the bank. -/
def activeCount (b : Bank) : Nat :=
  (b.endpoints.filter (·.membership == .active)).length

/-- Count of endpoints in retired membership. -/
def retiredCount (b : Bank) : Nat :=
  (b.endpoints.filter (·.membership.retired)).length

/-- Count of currently charged owners attributed to a given route. -/
def routeUsed (b : Bank) (routeId : Nat) : Nat :=
  (b.cells.filter fun c => charged c && c.route == some routeId).length

/-- Check retained per-route owner budgets: distinct route IDs, sum ≤ H, and every
configured route's live usage within its individual limit. -/
def routeBudgetOk (b : Bank) : Bool :=
  decide (b.routeBudgets.map Prod.fst).Nodup &&
    b.routeBudgets.foldl (fun acc p => acc + p.2) 0 ≤ b.capacity &&
    b.routeBudgets.all fun (r, lim) => routeUsed b r ≤ lim

/-- Exact route attribution (`req~ssr-binding-iceoryx2-sample-charged~1`,
`req~ssr-binding-iceoryx2-sample-charged-aggregate~1`): on a receiver with retained route
budgets, every charged owner (including refused, forgotten and faulted ones) carries a configured
route until repayment, so the route charges partition aggregate use. -/
def debitsAttributed (b : Bank) : Bool :=
  b.routeBudgets.isEmpty ||
    b.cells.all fun c => !charged c || c.route.any fun r => (b.routeBudgets.lookup r).isSome

/-- Only the low-level, unbudgeted fixtures can use an unlabeled queue. -/
def configured (rb : List (Nat × Nat)) (r : Option Nat) : Bool :=
  if rb.isEmpty then r.isNone else r.any fun k => (rb.lookup k).isSome

/-- This receiver implements refuse-newest per route. Even a single connection must
support the admitted depth. Other policies require a different realization. -/
def PullBinding.queueFits (x : PullBinding) (q : Nat) : Bool :=
  let r := x.channel.handle.route
  r.policy == .refuse && r.depth ≤ q

/-- In a deployed bank only a drainable tag can occupy a submission position. Raw
endpoint fixtures have no channel table. Count the tagged FIFO separately from shared Q. -/
def queueAllows (bs : List PullBinding) (q : Nat) (tag : Option Nat) (n : Nat) : Bool :=
  bs.isEmpty || tag.any fun r =>
    (bs.find? (·.channel.handle.route.number == r)).any fun x =>
      x.channel.checkPull.isOk && x.queueFits q && n ≤ x.channel.handle.route.depth

/-- Number of retained candidates for one tag on this connection. -/
def queuedCount (xs : List (Nat × Option Nat)) (tag : Option Nat) : Nat :=
  (xs.filter (·.2 == tag)).length

/-- Publisher slots share one receiver's route depth. Count every retained entry:
retirement keeps its queue until drained, and sealing requires an empty queue. -/
def routeQueued (b : Bank) (tag : Option Nat) : Nat :=
  (b.endpoints.map fun e => queuedCount e.incoming tag).sum

/-- Check physical room and the receiver-wide depth before minting an ID. -/
def acceptsArrival (b : Bank) (e : Endpoint) (tag : Option Nat) : Bool :=
  e.incoming.length < b.bounds.submission && configured b.routeBudgets tag &&
    queueAllows b.bindings b.bounds.submission tag (routeQueued b tag + 1)

/-- A fault with no exclusive custody must have a physical return at its own slot
or an already collected completion. The live record alone cannot certify publication. -/
def faultBacked (b : Bank) (c : Owner) : Bool :=
  c.phase != .fault || c.custody.isSome || c.identity.any fun (id, l, _) =>
    b.archived.contains id || b.endpoints[l.endpoint]?.any (·.returned.contains id)

/-- Validate the arrival route and exact origin independently of the current slot generation.
The latter may have advanced between decrement and DONE. -/
def originMatches (origins : List (Nat × Lease × Option Nat)) (c : Owner) : Bool :=
  c.identity.all fun p =>
    origins.lookup p.1 == some p.2 && c.route == p.2.2 &&
    c.pin.all (· == p.2.1) && c.custody.all (· == p.1)

/-- Check route depth across all slots, and each debit, queued tag and populated
identity against the arrival ledger. -/
def routeAttributed (b : Bank) : Bool :=
  debitsAttributed b &&
    (b.cells.all fun c => originMatches b.origins c && faultBacked b c) &&
    (b.endpoints.map (fun e => (e.incarnation, e.incoming))).zipIdx.all fun (row, j) =>
      row.2.all fun (id, r) =>
        configured b.routeBudgets r && b.origins.lookup id == some (⟨j, row.1⟩, r) &&
          queueAllows b.bindings b.bounds.submission r (routeQueued b r)

/-- Aggregate n counts pending pins, live leases and the interval after disarm. -/
def pins (b : Bank) (l : Lease) : Nat := (b.cells.filter (·.pin == some l)).length

/-- The authority of T or a specific worker/manager is part of every event. -/
inductive Actor where
  /-- Exclusive transport authority T. -/
  | transport
  /-- Publisher-side consumer, restricted to an attached, open incarnation. -/
  | publisher
  /-- Cell's dedicated worker with tenure. -/
  | worker (index tenure : Nat)
  /-- Endpoint's destruction manager. -/
  | manager (lease : Lease)
  /-- Live sample holder. -/
  | holder (sample : Nat)
  deriving DecidableEq

/-- Each operation is an atomic observation or publication at the stated ordering. -/
inductive Action where
  /-- Enqueue fresh sample. -/
  | arrive
  /-- Publisher takes a committed return out of the finite queue. -/
  | collect
  /-- Acquire aggregate credit. -/
  | debit
  /-- Install RESERVED. -/
  | reserve
  /-- Increment the endpoint pin count before pop. -/
  | pin
  /-- Inspect or remove queue head. -/
  | pop
  /-- Roll back an unpinned reservation. -/
  | cancel
  /-- Release-publish READY. -/
  | drop
  /-- Acquire-claim READY. -/
  | claim
  /-- Publish SeqCst request. -/
  | request
  /-- Attempt FREE to ARBITRATING. -/
  | arbitrate
  /-- Scan flags and transfer producer authority. -/
  | grant
  /-- Acquire grant and clear flag. -/
  | acquire
  /-- Physically publish to the return queue. -/
  | commit
  /-- Finish the queue method. -/
  | finish
  /-- Publish producer FREE. -/
  | release
  /-- Disable payload access. -/
  | disarm
  /-- Release the endpoint pin. -/
  | decrement
  /-- Release-publish the terminal word. -/
  | done
  /-- Acquire-observe DONE and reclaim. -/
  | reclaim
  /-- Enter retired-open. -/
  | retire
  /-- Acquire-seal retired zero. -/
  | seal
  /-- Detach registry core. -/
  | detach
  /-- Manager acquires destruction authority. -/
  | destroy
  /-- Destruction fails. -/
  | failed
  /-- Publish successful destruction. -/
  | acknowledge
  /-- Acquire acknowledgement and reset. -/
  | replace
  /-- Activate a vacant reserve endpoint within active ceiling `A`. -/
  | activate
  /-- Record coherent fault evidence. -/
  | fault (reason : Fault)
  deriving DecidableEq

/-- Each event selects a cell, incarnation and optional route for arrival or debit. -/
structure Event where
  /-- Authority acting at this step. -/
  actor : Actor
  /-- Selected atomic milestone. -/
  action : Action
  /-- Owner cell index. -/
  cell : Nat := 0
  /-- Endpoint and incarnation for endpoint-dependent steps. -/
  endpoint : Lease := ⟨0, 0⟩
  /-- Route identity fixed at arrival and independently reserved at debit. -/
  route : Option Nat := none
  deriving DecidableEq

/-- Select one request in a single cyclic pass without reading any other owner's body. -/
def winner (h : Nat) (e : Endpoint) : Option Nat :=
  ((List.range h).map (fun i => (e.cursor + i) % h)).find? e.requests.contains

/-- T and D coordinate activation within `A`, retirement within the retired capacity `E`,
Acquire sealing, destruction and fresh replacement. -/
def lifecycle (b : Bank) (v : Event) (e : Endpoint) : Option Endpoint := do
  let t := v.actor == .transport
  let manager := v.actor == .manager v.endpoint
  match v.action, e.membership with
  | .activate, .vacant =>
    guard (t && activeCount b < b.activeLimit)
    return { e with membership := .active }
  | .retire, .active =>
    -- Bounded preflight: refuse (nothing retired) once retired membership reaches `E`.
    guard (t && retiredCount b < b.extraLimit)
    return { e with membership := .retiredOpen }
  | .seal, .retiredOpen =>
    guard (t && e.incoming.isEmpty && pins b v.endpoint == 0 && e.producer == .free)
    return { e with membership := .sealed }
  | .detach, .sealed => guard t; return { e with membership := .detached }
  | .destroy, .detached => guard manager; return { e with membership := .destroying }
  | .failed, .destroying => guard manager; return { e with membership := .failed }
  | .acknowledge, .destroying =>
    guard manager
    return { e with membership := .acknowledged, returned := [] }
  | .replace, .acknowledged =>
    guard t
    let mem := if activeCount b < b.activeLimit then Membership.active else .vacant
    return { incarnation := e.incarnation + 1, membership := mem }
  | _, _ => none

/-- Replace only the selected cell. -/
def setOwner (b : Bank) (i : Nat) (c : Owner) : Bank := { b with cells := b.cells.set i c }

/-- Replace only the selected return queue. -/
def setEndpoint (b : Bank) (i : Nat) (e : Endpoint) : Bank :=
  { b with endpoints := b.endpoints.set i e }

/-- Endpoint-independent steps. Old DONE may follow a new endpoint incarnation. -/
def localStep (b : Bank) (v : Event) (c : Owner) : Option Bank := do
  let t := v.actor == .transport
  let worker := v.actor == .worker v.cell c.tenure
  let put := setOwner b v.cell
  let phase := fun p => put { c with phase := p }
  match v.action, c.phase with
  | .debit, .free =>
    guard (t && b.debits < b.capacity && used b < b.capacity)
    match v.route with
    | some r =>
      if !b.routeBudgets.isEmpty then
        let some lim := b.routeBudgets.lookup r | none
        guard (routeUsed b r < lim)
    | none =>
      -- A budgeted receiver never acquires without a configured route charge.
      guard b.routeBudgets.isEmpty
    let booked := put { c with phase := .debited, tenure := b.next, route := v.route }
    return { booked with next := b.next + 1, debits := b.debits + 1 }
  | .reserve, .debited => guard t; return phase .reserved
  | .cancel, .debited | .cancel, .reserved =>
    guard t
    return { put { tally := c.tally } with debits := b.debits - 1 }
  | .drop, .live =>
    let some id := c.custody | none
    guard (v.actor == .holder id)
    return phase .ready
  | .claim, .ready => guard worker; return phase .claimed
  | .done, .decremented =>
    guard (worker && !b.repayments.contains c.tenure)
    let terminal := { c with phase := Phase.done, tally := c.tally + 1 }
    return { put terminal with repayments := c.tenure :: b.repayments, debits := b.debits - 1 }
  | .reclaim, .done => guard t; return put { tally := c.tally }
  | _, _ => none

/-- Inspect tags after reservation and before n. A mismatched nonempty queue leaves
the reservation cancellable. If the route empties between pin and pop, undo n, the cell
and H without touching other tags or publishing DONE. -/
def acquireSample (b : Bank) (v : Event) (c : Owner) (e : Endpoint) : Option Bank := do
  guard (v.actor == .transport)
  guard (e.membership == .active || e.membership == .retiredOpen)
  match v.action, c.phase with
  | .pin, .reserved =>
    guard (e.incoming.isEmpty || e.incoming.any (·.2 == c.route))
    return setOwner b v.cell { c with phase := .pinned, pin := some v.endpoint }
  | .pop, .pinned =>
    guard (c.pin == some v.endpoint)
    match e.incoming.find? (fun p => p.2 == c.route) with
    | none =>
      return { setOwner b v.cell { tally := c.tally } with debits := b.debits - 1 }
    | some p =>
      guard (configured b.routeBudgets c.route && p.2 == c.route)
      let a := setOwner b v.cell { c with
        phase := .live, custody := some p.1,
        identity := some (p.1, v.endpoint, p.2) }
      return setEndpoint a v.endpoint.endpoint { e with incoming := e.incoming.erase p }
  | _, _ => none

/-- Transfer physical custody, retaining the lease through the subsequent release steps. -/
def commit (b : Bank) (i j id : Nat) (c : Owner) (e : Endpoint) : Bank :=
  setEndpoint (setOwner b i { c with phase := .committed, custody := none }) j
    { e with returned := e.returned ++ [id] }

/-- Whether a tenure has no prior fault evidence. Once a tenure records a fault, any
second fault observation is rejected. -/
def noPriorFault (existing : List Fault) : Bool :=
  existing.isEmpty

/-- SeqCst request operations and Acquire/Release producer-word handoff are atomic here.
Contradictory fault evidence on an already faulted tenure is rejected. -/
def workerStep (b : Bank) (v : Event) (c : Owner) (e : Endpoint) : Option Bank := do
  let i := v.cell
  guard (v.actor == .worker i c.tenure && c.pin == some v.endpoint)
  let put := fun x y => setEndpoint (setOwner b i x) v.endpoint.endpoint y
  let phase := fun p => { c with phase := p }
  match v.action, c.phase with
  | .request, .claimed =>
    return put (phase .requested) { e with requests := i :: e.requests }
  | .arbitrate, .requested =>
    guard (e.producer == .free)
    return put c { e with producer := .arbitrating i }
  | .grant, .requested =>
    guard (e.producer == .arbitrating i)
    match winner b.capacity e with
    | none => return put c { e with producer := .free }
    | some d =>
      return put c { e with producer := .granted d, cursor := (d + 1) % b.capacity }
  | .acquire, .requested =>
    guard (e.producer == .granted i && e.requests.contains i)
    return put (phase .producing) { e with requests := e.requests.erase i }
  | .commit, .producing =>
    guard (e.producer == .granted i && e.returned.length < b.bounds.completion)
    guard (b.cells[i]? == some c && b.endpoints[v.endpoint.endpoint]? == some e &&
      e.incarnation == v.endpoint.incarnation)
    let some id := c.custody | none
    return commit b i v.endpoint.endpoint id c e
  | .finish, .committed => return put (phase .finished) e
  | .release, .finished =>
    guard (e.producer == .granted i)
    return put (phase .released) { e with producer := .free }
  | .disarm, .released => return setOwner b i (phase .inert)
  | .decrement, .inert =>
    return setOwner b i { c with phase := .decremented, pin := none }
  | .fault why, .committed =>
    guard (e.producer == .granted i && noPriorFault c.faults && why == .uncertain)
    return put { c with phase := .fault, faults := [why] } e
  | .fault why, .producing =>
    guard (e.producer == .granted i && noPriorFault c.faults)
    let p := if why == .uncommittedQuiescent then Producer.free else e.producer
    return put { c with phase := .fault, faults := [why] } { e with producer := p }
  | .fault _, .fault =>
    -- Once a tenure has recorded a commit disposition, contradictory or
    -- duplicate fault evidence is rejected.
    none
  | _, _ => none

/-- Publisher slots remain occupied through physical return until collection. -/
def occupied (b : Bank) (l : Lease) (e : Endpoint) : Nat :=
  let armed := b.cells.filter fun c => c.pin == some l && c.custody.isSome
  e.incoming.length + armed.length + e.returned.length

/-- Per-incarnation occupancy bound across every endpoint. -/
def occupancyBound (b : Bank) : Bool :=
  b.endpoints.zipIdx.all fun (e, j) => occupied b ⟨j, e.incarnation⟩ e ≤ b.bounds.publisher

/-- A stale incarnation cannot touch a replacement. Arrivals mint distinct sample identities. -/
def propose (b : Bank) (v : Event) : Option Bank :=
  let cell := b.cells[v.cell]?
  (cell.bind (localStep b v)).orElse fun _ => do
    let e ← b.endpoints[v.endpoint.endpoint]?
    guard (e.incarnation == v.endpoint.incarnation)
    if v.action == .arrive then
      guard (v.actor == .transport && e.membership == .active && acceptsArrival b e v.route)
      guard (occupied b v.endpoint e < b.bounds.publisher)
      let newer : Endpoint := { e with incoming := e.incoming ++ [(b.next, v.route)] }
      let a := setEndpoint b v.endpoint.endpoint newer
      return { a with
        next := b.next + 1, arrivals := b.next :: b.arrivals,
        origins := (b.next, v.endpoint, v.route) :: b.origins }
    if v.action == .collect then
      guard (v.actor == .publisher &&
        (e.membership == .active || e.membership == .retiredOpen))
      let id :: tail := e.returned | none
      let a := setEndpoint b v.endpoint.endpoint { e with returned := tail }
      return { a with archived := id :: b.archived }
    if let some updated := lifecycle b v e then
      let a := setEndpoint b v.endpoint.endpoint updated
      if v.action == .acknowledge then return { a with archived := e.returned ++ b.archived }
      return a
    let c ← cell
    (acquireSample b v c e).orElse fun _ => workerStep b v c e

/-- Custody is disjoint across all arrivals, workers and committed returns. -/
def owners (b : Bank) : List Nat :=
  b.archived ++ b.cells.filterMap Owner.custody ++
    b.endpoints.flatMap fun e => e.incoming.map Prod.fst ++ e.returned

/-- Validate a live lease against the exact current endpoint. -/
def leaseValid (b : Bank) (i : Nat) (l : Lease) : Bool :=
  (b.cells[i]?.any fun c => c.lease == some l && c.pin == some l && c.sample.isSome) &&
  b.endpoints[l.endpoint]?.any fun e => e.incarnation == l.incarnation &&
    (e.membership == .active || e.membership == .retiredOpen)

/-- Check the independent H ledger and both inclusions of the sample histories. -/
def conserved (b : Bank) : Bool :=
  b.debits == used b && b.arrivals.all (owners b).contains && (owners b).all b.arrivals.contains

/-- The same worker and tenure control the producer across its publication point. -/
def producerView (c : Owner) : Owner :=
  if c.phase == .producing && c.custody.isSome then { c with phase := .committed, custody := none }
  else c

/-- Completion storage is accounted separately from the endpoint control record. -/
def endpointView (e : Endpoint) : Endpoint := { e with returned := [] }

/-- Match a request or producer to the exact cell, endpoint incarnation and phase. -/
def workerAt (cs : List Owner) (l : Lease) (i : Nat) (phases : List Phase) : Bool :=
  cs[i]?.any fun c => c.pin == some l && phases.contains c.phase

/-- Bidirectional producer and request ownership with distinct active tenures and coherent
fault disposition. -/
def controls (cs : List Owner) (es : List Endpoint) (next : Nat) : Bool :=
  let active := cs.filter charged
  decide (active.map Owner.tenure).Nodup && active.all (·.tenure < next) &&
    (cs.zipIdx.all fun (c, i) =>
      let check := fun (l : Lease) => es[l.endpoint]?.any fun e =>
        e.incarnation == l.incarnation && (e.membership == .active ||
          e.membership == .retiredOpen) && match c.phase with
          | .requested => e.requests.contains i
          | .fault =>
            if c.faults == [.uncertain] then e.producer == .granted i
            else c.faults == [.uncommittedQuiescent] && e.producer != .granted i
          | .producing => false
          | .committed | .finished => e.producer == .granted i
          | _ => true
      let pinned := ![Phase.free, .debited, .reserved, .decremented, .done].contains c.phase
      let custodyOK := if c.phase == .fault then c.custody.isSome || c.faults == [.uncertain]
        else c.custody.isSome == [Phase.live, .ready, .claimed, .requested].contains c.phase
      let faultOK := if c.phase == .fault then c.faults.length == 1 else c.faults.isEmpty
      let populated := ![Phase.free, .debited, .reserved, .pinned].contains c.phase
      c.pin.isSome == pinned && custodyOK &&
        (faultOK && c.identity.isSome == populated) && c.pin.all check) &&
    es.zipIdx.all fun (e, j) =>
      let atSlot := workerAt cs ⟨j, e.incarnation⟩
      decide e.requests.Nodup && e.requests.all (atSlot · [.requested]) &&
        match e.producer with
        | .free => true
        | .arbitrating i => atSlot i [.requested]
        | .granted i =>
          atSlot i [.requested, .committed, .finished] ||
            (atSlot i [.fault] && cs[i]?.any (·.faults == [.uncertain]))

/-- These control checks are independent of which side holds a committed sample. -/
def disciplined (b : Bank) : Bool :=
  let cs := b.cells.map producerView
  let es := b.endpoints.map endpointView
  controls cs es b.next && cs.all (fun c => !charged c || !b.repayments.contains c.tenure) &&
    decide (b.refusals.map Prod.fst).Nodup &&
    b.bounds.publisher ≤ b.bounds.completion &&
    b.reserved == (b.slots * b.bounds.submission, b.slots * b.bounds.completion)

/-- Separate operational queue caps. History never consumes either quota. -/
def within (q : Bounds) (e : Endpoint) : Bool :=
  e.incoming.length ≤ q.submission && e.returned.length ≤ q.completion

/-- Every populated cell without exclusive custody is backed by an archived or returned entry. -/
def custodyBacked (b : Bank) (c : Owner) : Bool :=
  c.custody.isSome || c.identity.all fun (id, l, _) =>
    b.archived.contains id || b.endpoints[l.endpoint]?.any (·.returned.contains id)

/-- Inductive ledger closure: fresh `next` supply, empty queues on closed/vacant endpoints,
custody backing for every populated cell, and refused sample IDs disjoint from queued arrivals. -/
def ledgerClosed (b : Bank) : Bool :=
  b.arrivals.all (· < b.next) && b.origins.all (·.1 < b.next) &&
    b.repayments.all (· < b.next) && b.refusals.all (·.1 < b.next) &&
    b.cells.all (custodyBacked b) &&
    (b.endpoints.all fun e =>
      ((e.membership == .active || e.membership == .retiredOpen) || e.incoming.isEmpty) &&
      ((e.membership != .vacant && e.membership != .acknowledged) || e.returned.isEmpty)) &&
    (b.refusals.all fun (id, _, _) => b.endpoints.all fun e => e.incoming.all (·.1 != id))

/-- Global checks at the commit point, including active ceiling `A`, retired capacity `E`,
per-route budgets with exact route attribution, and per-incarnation occupancy ≤ N. -/
def valid (b : Bank) : Bool :=
  conserved b && b.cells.length == b.capacity && b.endpoints.length == b.slots &&
    b.activeLimit + b.extraLimit == b.slots && activeCount b ≤ b.activeLimit &&
    retiredCount b ≤ b.extraLimit &&
    routeBudgetOk b && routeAttributed b &&
    used b ≤ b.capacity && decide (owners b).Nodup && decide b.repayments.Nodup &&
    ((disciplined b && b.endpoints.all (within b.bounds)) && (occupancyBound b && ledgerClosed b))

/-- A refused step cannot affect an unrelated endpoint or fabricate a completion.
`propose_valid` proves every enabled proposal preserves `valid`. -/
def step (b : Bank) (v : Event) : Bank :=
  (propose b v).getD b

/-- Observers distinguish disabled actions, ledger violations and actual changes. -/
inductive Outcome where
  /-- Actor or operation precondition failed, including queue pressure. -/
  | disabled
  /-- Proposed transition breaks a conservation or control invariant. -/
  | rejected
  /-- Successor was installed. -/
  | applied
  deriving DecidableEq

/-- Observable result of the proposal transition used by `step`. -/
def outcome (b : Bank) (v : Event) : Outcome :=
  match propose b v with
  | none => .disabled
  | some _ => .applied

/-- Call-level result of one bounded receive call. Exhaustion is an error that carries a
`UCode`, never an empty, Busy or other fabricated result
(`req~ssr-binding-iceoryx2-genuine-h-exhaustion-refused~2`). -/
inductive PullOutcome where
  /-- The admitted message and the exact cell, tenure, sample ID and lease. -/
  | delivered (cell tenure sample : Nat) (lease : Lease) (m : Message)
  /-- No active or draining queue had any sample for the route. -/
  | empty
  /-- The setup-data work bound was consumed by refusals; later samples stay queued
  (`req~ssr-bound-work~1`, `req~ssr-binding-receive-bounded-queue~1`). -/
  | workLimit
  /-- Genuine aggregate `H` exhaustion, at entry or after a refusal took the last credit. -/
  | hExhausted
  /-- The route's own retained budget is full while `H` may still have credit. -/
  | routeExhausted
  /-- Rejected route or delivery method, before any acquisition. -/
  | denied (code : UCode)
  /-- A modeled transition was disabled or rejected by the ledger. -/
  | failed
  deriving DecidableEq

/-- Error code carried by an outcome; `none` for delivery, empty and a work-bound stop. -/
def PullOutcome.code : PullOutcome → Option UCode
  | .hExhausted | .routeExhausted => some .resourceExhausted
  | .denied code => some code
  | .failed => some .internal
  | _ => none

/-- Genuine aggregate `H` credit remains. -/
def hCredit (b : Bank) : Bool := b.debits < b.capacity && used b < b.capacity

/-- The route's retained budget still has credit (always true on an unbudgeted receiver). -/
def routeCredit (b : Bank) (r : Nat) : Bool :=
  b.routeBudgets.isEmpty || (b.routeBudgets.lookup r).any (routeUsed b r < ·)

/-- First physically FREE owner cell. -/
def freeCell (b : Bank) : Option Nat := b.cells.findIdx? (·.phase == .free)

/-- First physically DONE owner cell eligible for transport reclamation (`DONE -> FREE`). -/
def doneCell (b : Bank) : Option Nat := b.cells.findIdx? (·.phase == .done)

/-- One transition through the proposal boundary used by `step`, failing closed. -/
def commitStep (b : Bank) (v : Event) : Option Bank :=
  propose b v

/-- Prepare an owner cell for acquisition on a bank with remaining `H` credit: reuse an
existing `FREE` cell directly, or else scan bounded cells for the first eligible `DONE`
cell and reclaim it through the checked transport commit boundary (`commitStep`,
`req~ssr-binding-iceoryx2-t-acquire-done-before-free~1`) without repaying twice
(`req~ssr-binding-iceoryx2-reclaim-no-second-h-credit~1`) or consuming an examination. -/
def prepareCell (b : Bank) (l : Lease) : Option (Nat × Bank) :=
  match freeCell b with
  | some i => some (i, b)
  | none =>
    match doneCell b with
    | none => none
    | some i =>
      (commitStep b { actor := .transport, action := .reclaim, cell := i, endpoint := l }).map
        fun b' => (i, b')

/-- A deployed receiver. Only setup installs the bindings. Transitions keep the same table. -/
structure PullReceiver where
  private mk ::
  /-- Operational ledgers. -/
  bank : Bank

/-- The configured channels belong to the same ledger as every pin. -/
def PullReceiver.bindings (rx : PullReceiver) : List PullBinding := rx.bank.bindings

/-- Only pull-capable rows use the physical queues. Other rows remain lookup-only
so method-specific errors survive. Reject unsupported settings before installation. -/
def provisionPull (ep : EndpointProvision) (bs : List PullBinding) :
    Except UCode PullReceiver := do
  let .ok b := provisionEndpoints ep | throw .failedPrecondition
  if bs.map (·.channel.handle.route.number) != ep.routeBudgets.map Prod.fst ||
      !bs.all (fun x => 0 < x.work && x.work < Routes.u64Limit) ||
      !bs.all (fun x => !x.channel.checkPull.isOk || x.queueFits ep.bounds.submission) then
    throw .invalidArgument
  return ⟨{ b with bindings := bs }⟩

/-- Advance the surrounding protocol. Acquisition is internal to the bounded pull operation. -/
def PullReceiver.step (rx : PullReceiver) (v : Event) : PullReceiver :=
  match v.action with
  | .debit | .reserve | .pin | .pop | .cancel => rx
  | _ => { rx with bank := ReturnBank.step rx.bank v }

/-- A checked call ticket. The setup table is the only source of channel and work evidence. -/
structure PullTicket where
  private mk ::
  /-- Pull admission on the installed profile channel. -/
  entry : CheckedPull
  /-- Positive bound from the same table entry. -/
  work : Nat

/-- Resolve the declared route before credit, reclamation, inspection or sample refusal. -/
def Bank.resolve (b : Bank) (r : Nat) : Except UCode PullTicket := do
  let some x := b.bindings.find? (·.channel.handle.route.number == r) | throw .notFound
  let some _ := b.routeBudgets.lookup r | throw .notFound
  let entry ← x.channel.checkPull
  return ⟨entry, x.work⟩

/-- Resolve the public receiver's setup table before entering the bounded loop. -/
def PullReceiver.resolve (rx : PullReceiver) (r : Nat) : Except UCode PullTicket :=
  rx.bank.resolve r

/-- Reservation precedes even read-only submission inspection. -/
def reserveOwner (b : Bank) (i r : Nat) : Option Bank := do
  let a ← commitStep b { actor := .transport, action := .debit, cell := i, route := some r }
  commitStep a { actor := .transport, action := .reserve, cell := i }

/-- Only active and still-draining incarnations with this route's traffic are candidates. -/
def eligible (r : Nat) (e : Endpoint) : Bool :=
  (e.membership == .active || e.membership == .retiredOpen) &&
    e.incoming.any (fun p => p.2 == some r)

/-- Minimum arrival candidate, retaining the first candidate on equal stamps. -/
def minCandidate : List (Nat × Nat × Nat) → Option (Nat × Nat × Nat)
  | [] => none
  | x :: xs =>
    match minCandidate xs with
    | none => some x
    | some y => if x.1 ≤ y.1 then some x else some y

/-- The first matching tag of each live or draining endpoint is its oldest for this route.
Arrival appends a fresh monotone stamp. Pop erases only the first matching tag. -/
def routeHeads (es : List Endpoint) (r : Nat) : List (Nat × Nat × Nat) :=
  es.zipIdx.filterMap fun (e, j) =>
    if eligible r e then
      (e.incoming.find? (fun q => q.2 == some r)).map fun q => (q.1, j, e.incarnation)
    else none

/-- Compare arrival stamps across the bounded queues, independently of endpoint index. -/
def selectRoute (b : Bank) (r : Nat) : Option Lease :=
  (minCandidate (routeHeads b.endpoints r)).map fun x => ⟨x.2.1, x.2.2⟩

/-- Acquire n only after selection and revalidate the slot and generation at the pin. -/
def acquireOwner (reserved : Bank) (i : Nat) (l : Lease) : Option Bank :=
  commitStep reserved { actor := .transport, action := .pin, cell := i, endpoint := l }

/-- Check the precharged cell, then perform one populated pop and exactly one decode.
Resolve from the pinned bank itself. A ticket from another receiver with the same numeric
route cannot replace this decoder, even when using the low-level operation directly.
On refusal the new owner publishes READY directly, retaining its debit and live lease. -/
def receiveHead (b : Bank) (i : Nat) (l : Lease) (route : Nat)
    (fetch : Nat → Frame) : Option (Option Message × Bank) := do
  let ticket ← (b.resolve route).toOption
  let r := ticket.entry.channel.handle.route.number
  let c ← b.cells[i]?
  guard (c.phase == .pinned && c.pin == some l && c.route == some r)
  let lim ← b.routeBudgets.lookup r
  guard (routeUsed b r ≤ lim)
  let a ← propose b { actor := .transport, action := .pop, cell := i, endpoint := l }
  let cell ← a.cells[i]?
  let id ← cell.custody
  match Iceoryx2.receive ticket.entry (fetch id) with
  | .ok m =>
    return (some m, a)
  | .error why =>
    let q := setOwner a i { cell with phase := .ready }
    let refused := { q with refusals := (id, r, why) :: q.refusals }
    return (none, refused)

/-- Internal audit result. A selected head attempt consumes at most one work unit. -/
structure PullTrace where
  /-- Internal stop reason, including the distinct work-limit sentinel. -/
  stop : PullOutcome
  /-- Ledger after the last processed candidate. -/
  bank : Bank
  /-- Number of candidate examinations charged, including a failed head attempt. -/
  examined : Nat

/-- One unit of work. Failed preparation, inspection and pin attempts cannot strand a debit.
An empty scan discards the speculative reservation. A refusal alone permits another unit. -/
def examine (ticket : PullTicket) (fetch : Nat → Frame) (b : Bank) : PullTrace :=
  let r := ticket.entry.channel.handle.route.number
  if !hCredit b then ⟨.hExhausted, b, 0⟩
  else if !routeCredit b r then ⟨.routeExhausted, b, 0⟩
  else match prepareCell b ⟨0, 0⟩ with
    | none => ⟨.failed, b, 0⟩
    | some (i, b0) =>
      match reserveOwner b0 i r with
      | none => ⟨.failed, b0, 0⟩
      | some reserved =>
        match selectRoute reserved r with
        | none => ⟨.empty, b0, 0⟩
        | some l =>
          match acquireOwner reserved i l with
          | none => ⟨.failed, b0, 0⟩
          | some pinned =>
            match receiveHead pinned i l r fetch with
            | none => ⟨.failed, b0, 1⟩
            | some (some m, a) =>
              let owner := a.cells[i]?.bind fun d => d.custody.map (d.tenure, ·)
              let stop := match owner with
                | some (n, id) => PullOutcome.delivered i n id l m
                | none => .failed
              ⟨stop, a, 1⟩
            | some (none, a) => ⟨.workLimit, a, 1⟩

/-- Only a refused prefix can consume the next examination. Terminal results are absorbing. -/
def advance (t : PullTicket) (fetch : Nat → Frame) (a : PullTrace) : PullTrace :=
  if a.stop == .workLimit then
    let q := examine t fetch a.bank
    { q with examined := a.examined + q.examined }
  else a

/-- The sole iteration bound comes from setup. No remaining work means no further check,
including no further credit check (SC8). -/
def pullTrace (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame) : PullTrace :=
  match rx.resolve r with
  | .error code => ⟨.denied code, rx.bank, 0⟩
  | .ok t => Nat.repeat (advance t fetch) t.work ⟨.workLimit, rx.bank, 0⟩

/-- The single-outcome API has exactly delivery, empty, and a coded error. -/
def PullOutcome.publicResult (o : PullOutcome) : Except UCode (Option Message) :=
  match o.code with
  | some code => .error code
  | none => match o with
    | .delivered _ _ _ _ m => .ok (some m)
    | _ => .ok none

/-- Owner-bearing result of one public, route-wide pull. The owner cell and endpoint lease
remain attached to a delivered sample until the caller performs its return protocol. -/
def pullCallOwned (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame) :
    PullOutcome × PullReceiver :=
  let out := pullTrace rx r fetch
  (out.stop, { rx with bank := out.bank })

/-- One public, route-wide pull. Neither the binding, the connection nor the examination
limit is selectable by the caller. -/
def pullCall (rx : PullReceiver) (r : Nat) (fetch : Nat → Frame) :
    Except UCode (Option Message) × PullReceiver :=
  let (owned, after) := pullCallOwned rx r fetch
  (owned.publicResult, after)

end UPProtocol.Profile.Transport.ReturnBank
