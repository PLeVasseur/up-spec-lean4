import UPProtocol.Spec.Safety.PendingCleanup
import UPProtocol.Spec.Safety.ProtectedTopic
import UPProtocol.Spec.Safety.Startup

/-!
# Freedom from interference for a dedicated Publish endpoint

## Main definitions
`Package`, `install`, `planStep`, `commit` and `run` compose one dedicated route.

## Main theorems
See `Thm.Safety.EndToEndFFI` for the installation and scoped isolation results.

## up-spec References
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~1`
* safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc `req~ssr-peer-fault-model~1`
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-peer-independent~1`, `req~ssr-no-drain-until-silent~1`
* safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc
  `aou~seooc-deployment-within-timing-package~1`
-/

namespace UPProtocol.Safety

/-- External worst-case costs in clock ticks for one dispatch and its bounded work. -/
structure Costs where
  /-- Delay to dispatch. -/
  dispatch : Nat
  /-- Fixed header and decision charge. -/
  fixed : Nat
  /-- Per-slot try cost. -/
  slot : Nat
  /-- Charge per acquired byte including all passes. -/
  perByte : Nat
  deriving DecidableEq

/-- One versioned, single-route configuration. Queue depth one is a local restriction. -/
structure Package where
  /-- Package identifier. -/
  id : Nat
  /-- Assessment version. -/
  revision : Nat
  /-- Instance and local sender incarnation. -/
  epoch : Nat
  /-- Permitted physical sender. -/
  writer : Nat
  /-- Execution configuration. -/
  context : Nat
  /-- Exact binary and producer inventories. -/
  image : Image
  /-- Approved qualification records and configuration-specific acknowledgements. -/
  records : Evidence
  /-- Wire and sender declaration. -/
  channel : Channel
  /-- One configured endpoint. -/
  route : Route
  /-- Monitored settings. -/
  timing : Timing
  /-- Independent reaction allowance. -/
  budget : Budget
  /-- Reserved owner cells. -/
  slots : Nat
  /-- Complete blocking dependencies. -/
  graph : Graph
  /-- Physical access evidence. -/
  memory : Access
  /-- Worst-case charges. -/
  costs : Costs
  deriving DecidableEq

/-- All cells are indexed within the same partition, route and instance. -/
def poolId (p : Package) : PoolId :=
  ⟨p.memory.readerRegion, p.route.key, p.epoch⟩

/-- Named platform obligations for interpreting the executable model against other domains. -/
structure Boundaries where
  /-- Basics address and descriptor validation. -/
  basics : Uri → Bool
  /-- Transport access and snapshot validation. -/
  transport : Nat → Access → Bool
  /-- Wires SHA-256 prefix oracle. -/
  wires : List UInt8 → UInt32
  /-- Reserved region, slots and maximum extent. -/
  placed : Nat → Nat → Nat → Bool
  /-- Scheduling and measured cost evidence for each context. -/
  execution : Nat → Costs → Bool

/-- Observe these checks on the very configuration being launched. -/
def boundaryChecks (p : Package) (b : Boundaries) : Bool :=
  b.basics p.channel.source && b.transport p.context p.memory &&
    decide (b.wires (tuple p.channel p.channel.source) = p.channel.derivation.dataId) &&
    b.placed p.memory.readerRegion p.slots (32 + p.channel.maxInner) &&
    b.execution p.context p.costs

/-- Primitive counts for one opportunity, including unsuccessful probes. -/
structure Work where
  /-- Bounded slot probes. -/
  slots : Nat := 0
  /-- Outer bytes admitted for processing. -/
  bytes : Nat := 0

/-- Charge one dispatch even for refusal, empty polls, contention and repeated attempts. -/
def charge (c : Costs) (w : Work) : Nat :=
  c.dispatch + c.fixed + w.slots * c.slot + w.bytes * c.perByte

/-- One queue operation and at most one sender-slot and one owner-slot probe. -/
def worst (p : Package) : Nat :=
  charge p.costs ⟨2, 32 + p.channel.maxInner⟩

/-- Mandatory settings, reaction fit, named evidence, image and cleanup gates. -/
def qualified (p : Package) (s : Setup) : Bool :=
  decide (s.routes = [p.route] ∧ p.route.requested.timing = some p.timing ∧
    s.evidence = p.records ∧ p.route.requested.depth = 1 ∧ p.route.assurance = some .asilB ∧
    p.route.budget = some p.budget.routeLimit ∧ p.route.responseBound = some (worst p) ∧
    p.route.finite = some (.response (worst p)) ∧ p.route.sources = s.evidence.declared ∧
    Source.package p.id p.revision ∈ p.route.sources ∧ reader p.memory = .b ∧
    0 < p.slots ∧ 0 < p.costs.dispatch ∧ 0 < p.costs.fixed ∧ 0 < p.costs.slot ∧
    0 < p.costs.perByte ∧ worst p ≤ p.budget.routeLimit ∧ p.epoch < 2^80) &&
  imageMode p.image s.mode && coversSlots p.graph p.slots &&
  releaseGate p.image p.route.sources && channelReady p.channel &&
  access p.memory p.writer && servicesReady p.graph && reactionFits p.timing p.budget

/-- One slot of queued input, a separate owner pool and protected diagnostic state. -/
structure Receiver (p : Package) where
  /-- One admitted waiting sample. -/
  queued : Option Envelope := none
  /-- Single authorized sender. -/
  history : History := {}
  /-- Reserved application owner table. -/
  cells : Pool := fun _ => {}
  /-- Counted overflow decisions. -/
  discarded : Nat := 0
  /-- Named route refusals. -/
  routeErrors : Fault → Nat := fun _ => 0

/-- Compare the actual declaration to the versioned package before creating initial memory. -/
def install (b : Boundaries) (approved actual : Package) (s : Setup) :
    Option (Receiver approved) :=
  if approved = actual ∧ boundaryChecks approved b ∧ qualified approved s ∧
      (prepare s).errors = [] then some {} else none

/-- Interleaved schedule. Each retry is a separate charged opportunity. -/
inductive Input where
  /-- Observed ingress on a platform port. -/
  | offer (writer : Nat) (sample : Envelope)
  /-- One scheduled read. -/
  | take (index : Nat) (wall : Option Nat) (busy : Bool)
  /-- Application relinquishes ownership. -/
  | submit (t : Token)
  /-- Application loses owner. -/
  | forget (t : Token)
  /-- Autonomous dispatch opportunity. -/
  | service (index : Nat)
  /-- Physical outcome. -/
  | complete (t : Token) (result : Outcome)

/-- Cached decision shared between accounting and commit. No second CRC or replay check. -/
structure Plan where
  /-- Post-operation queue. -/
  queue : Option Envelope
  /-- Updated sender diagnostics. -/
  history : History
  /-- Charged units. -/
  work : Work
  /-- Single table mutation request. -/
  update : Option (Nat × Command) := none
  /-- Decoded application octet. -/
  value : Option UInt8 := none
  /-- Named pipeline refusal. -/
  error : Option Fault := none
  /-- One overflow event. -/
  discard : Bool := false

/-- Offer against the declared one-sample queue, charging metadata even on refusal. -/
def offerPlan (p : Package) (s : Receiver p) (writer : Nat) (e : Envelope) : Plan :=
  let base : Plan := { queue := s.queued, history := s.history, work := {} }
  if writer ≠ p.writer then { base with error := some .excluded } else
  match preflight p.channel e with
  | some why => { base with error := some why }
  | none =>
    let full := s.queued.isSome
    let evict := p.route.requested.dropOldest
    if full && !evict then { base with error := some .pressure, discard := true }
    else { base with queue := some e, discard := full, work := ⟨0, e.outer.size⟩ }

/-- A single scheduled take attempts one slot, checking extent before array traversal. -/
def takePlan (p : Package) (s : Receiver p) (idx : Nat) (wall : Option Nat)
    (busy : Bool) : Plan :=
  let base : Plan := { queue := s.queued, history := s.history, work := ⟨1, 0⟩ }
  if p.slots ≤ idx ∨ (s.cells idx).stage ≠ .free then
    { base with error := some .pressure }
  else match s.queued with
    | none => base
    | some e =>
      if 32 + p.channel.maxInner < e.outer.size then
        { base with queue := none, error := some .oversized }
      else
        let result := takeSample p.channel s.history e wall busy
        let acquire := result.value.map fun v => (idx, Command.acquire .element [v])
        { queue := none, history := result.history, work := ⟨2, e.outer.size⟩,
          value := result.value, error := result.error, update := acquire }

/-- Schedule cleanup independently from application traffic. -/
def planStep (p : Package) (s : Receiver p) (input : Input) : Plan :=
  let cleanup := fun i cmd => Plan.mk s.queued s.history ⟨1, 0⟩ (some (i, cmd)) none none false
  match input with
  | .offer writer e => offerPlan p s writer e
  | .take i wall busy => takePlan p s i wall busy
  | .submit t => cleanup t.index (.submit t)
  | .forget t => cleanup t.index (.forget t)
  | .service i => cleanup i .dispatch
  | .complete t result => cleanup t.index (.confirm t result)

/-- Apply at most one owner operation. Physical status remains visible on failure. -/
def applyUpdate (p : Package) (cells : Pool) (cmd : Option (Nat × Command)) :
    Pool × Option Status :=
  match cmd with
  | none => (cells, none)
  | some (i, op) =>
    let result := updatePool (poolId p) p.slots cells i op
    (result.1, some result.2)

/-- Observable result and service charge of a single scheduled opportunity. -/
structure Step (p : Package) where
  /-- Committed receiver state. -/
  next : Receiver p
  /-- Application output. -/
  delivered : Option UInt8
  /-- Owner-operation outcome. -/
  status : Option Status
  /-- Ingress or take refusal. -/
  refusal : Option Fault
  /-- Worst-case ticks charged. -/
  cost : Nat

/-- Apply the cached verdict to the receiver. Route-level and sender statistics are distinct. -/
def commit (p : Package) (s : Receiver p) (plan : Plan) : Step p :=
  let (cells, status) := applyUpdate p s.cells plan.update
  let errors := fun k => if plan.error = some k then saturating (s.routeErrors k) 1
                         else s.routeErrors k
  let next : Receiver p :=
    { queued := plan.queue, history := plan.history, cells,
      discarded := saturating s.discarded plan.discard.toNat, routeErrors := errors }
  ⟨next, plan.value, status, plan.error, charge p.costs plan.work⟩

/-- A dispatch contains no peer-controlled drain or retry loop. -/
def step (p : Package) (s : Receiver p) (e : Input) : Step p :=
  commit p s (planStep p s e)

/-- Iterate the actual shared receiver over arbitrary offers, takes and release work. -/
def run (p : Package) (s : Receiver p) (xs : List Input) : Receiver p :=
  xs.foldl (fun state e => (step p state e).next) s

end UPProtocol.Safety
