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
* safety/requirements/up-rust/up-l1/route-observation/ttl-checking-and-refusal-causes.adoc
  `req~ssr-qos-ttl-checked-at-arrival~1`
* safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc
  `req~ssr-qos-deadline~1`
* safety/requirements/up-rust/up-l1/route-observation/loss-counting-and-reports.adoc
  `req~ssr-error-no-silent-loss~1`, `req~ssr-loss-counted-once~1`
* safety/requirements/up-rust/up-l1/wires/e2e/refusals-and-unprotected.adoc
  `req~ssr-e2e-e2e-counter-once~1`, `req~ssr-e2e-unprotected-topic~1`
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
  /-- Approved clock provider. -/
  provider : Nat
  /-- Local sender incarnation, independent of the receiver installation. -/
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
def poolId (p : Package) (instanceId : Nat) : PoolId :=
  ⟨p.memory.readerRegion, p.route.key, instanceId⟩

/-- Named platform obligations for interpreting the executable model against other domains. -/
structure Boundaries where
  /-- Fresh serial allocation and exclusive backing for this region and installation. -/
  fresh : Nat → Nat → Bool
  /-- Transport access and snapshot validation. -/
  transport : Nat → Access → Bool
  /-- Reserved region, slots and maximum extent. -/
  placed : Nat → Nat → Nat → Bool
  /-- Scheduling and measured cost evidence for each context. -/
  execution : Nat → Costs → Bool

/-- Observe these checks on the very configuration being launched. -/
def boundaryChecks (p : Package) (b : Boundaries) : Bool :=
  b.transport p.context p.memory &&
    b.placed p.memory.readerRegion p.slots (32 + p.channel.maxInner) &&
    b.execution p.context p.costs

/-- Logical operations for the abstract tariff, independent of representation cost. -/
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
  decide (s.provider = p.provider ∧ s.contract = Source.package p.id p.revision ∧
    s.evidence.asil = true ∧ s.evidence.unwinding = !p.image.abort ∧
    s.evidence.members = some p.image.linked ∧
    s.routes = [p.route] ∧ p.route.requested.timing = some p.timing ∧
    s.evidence = p.records ∧ p.route.requested.depth = 1 ∧ p.route.assurance = some .asilB ∧
    p.route.budget = some p.budget.routeLimit ∧ p.route.responseBound = some (worst p) ∧
    p.route.finite = some (.response (worst p)) ∧ p.route.sources = s.evidence.declared ∧
    Source.package p.id p.revision ∈ p.route.sources ∧ reader p.memory = .b ∧
    0 < p.slots ∧ 0 < p.costs.dispatch ∧ 0 < p.costs.fixed ∧ 0 < p.costs.slot ∧
    0 < p.costs.perByte ∧ worst p ≤ p.budget.routeLimit ∧ p.epoch < 2^80) &&
  imageMode p.image s.mode && coversSlots p.graph p.slots &&
  releaseGate p.image p.route.sources && channelReady p.channel &&
  access p.memory p.writer && servicesReady p.graph && reactionFits p.timing p.budget

/-- A binding owns one private immutable snapshot until it is taken or evicted. -/
structure BindingQueue where
  /-- Sole waiting snapshot. -/
  sample : Option Envelope := none
  /-- Observable acquisitions, including a newest sample immediately dropped. -/
  acquired : Nat := 0
  /-- Snapshots relinquished by the binding. -/
  released : Nat := 0

/-- One binding action. Both forms of overflow count as queue arrivals. -/
inductive Movement where
  /-- No item reached or left the queue. -/
  | stay
  /-- Store this sample, ending the prior tenure if full. -/
  | store (e : Envelope) (a : Arrival)
  /-- An observable drop of the new arrival. -/
  | drop (a : Arrival)
  /-- Consume the snapshot, including on refusal. -/
  | take

/-- The one binding credit is distinct from a decoded application owner's later return. -/
def move (q : BindingQueue) : Movement → BindingQueue
  | .stay => q
  | .store e _ => ⟨some e, q.acquired + 1, q.released + q.sample.isSome.toNat⟩
  | .drop _ => { q with acquired := q.acquired + 1, released := q.released + 1 }
  | .take => { q with sample := none, released := q.released + q.sample.isSome.toNat }

/-- One normative route counter per observed lost frame. Detailed reasons live on the step. -/
inductive Loss where
  /-- Discard the incoming frame. -/
  | newest
  /-- Evict the previous frame. -/
  | oldest
  /-- Dedicated missing protection alarm. -/
  | unprotected
  /-- All refusals made by the E2E wire. -/
  | e2e
  /-- Other causes, including inner decoder failure after E2E acceptance. -/
  | other (why : Fault)
  deriving DecidableEq

/-- Owner pressure is an unsuccessful poll. It consumes no frame. -/
def refusalLoss : Fault → Option Loss
  | .pressure => none
  | .unprotected => some .unprotected
  | .corrupt | .undeclaredId | .mismatch | .busy | .belowFloor | .outside
  | .duplicate | .late | .stale => some .e2e
  | why => some (.other why)

/-- A queue discard and a refusal can never produce two simultaneous route increments. -/
def lossEvent (q : BindingQueue) (m : Movement) (why : Option Fault) : Option Loss :=
  match m with
  | .store .. => if q.sample.isSome then some .oldest else none
  | .drop .. => some .newest
  | .stay | .take => why.bind refusalLoss

/-- Saturating single-key update. The reason on a step is diagnostic detail only. -/
def book (old : Loss → Nat) (event : Option Loss) (key : Loss) : Nat :=
  if event = some key then saturating (old key) 1 else old key

/-- Monitoring actions that cannot manufacture an arrival. -/
inductive Observation where
  /-- Check a captured gap. -/
  | probe (x : Probe)
  /-- Publish the counter. -/
  | publish (stamp : Nat)
  /-- Application reads. -/
  | read (stamp : Nat)
  /-- Application responds. -/
  | react (stamp : Nat)

/-- All traces start with the entry gap at relative tick zero. -/
structure Receiver (p : Package) where
  /-- Installation serial allocated independently of the sender incarnation. -/
  instanceId : Nat
  /-- Private queue and binding ownership. -/
  binding : BindingQueue := {}
  /-- Single authorized sender. -/
  history : History := {}
  /-- Reserved application owner table. -/
  cells : Pool := fun _ => {}
  /-- Route loss family. -/
  losses : Loss → Nat := fun _ => 0
  /-- Operational metric independent of lost frames. -/
  blockedPolls : Nat := 0
  /-- Deadline state at this actual point of the trace. -/
  monitor : Monitor := enterMonitor 0
  /-- True tick corresponding to the current gap, initially runtime entry. -/
  lastActual : Nat := 0

/-- Initialization consumes an externally fresh serial for this pool. -/
def install (b : Boundaries) (p actual : Package) (s : Setup) (serial : Nat) :
    Option (Receiver p) :=
  if p = actual ∧ b.fresh p.memory.readerRegion serial ∧ boundaryChecks p b ∧
      qualified p s ∧ (prepare s).errors = [] then some { instanceId := serial } else none

/-- Reusing the same backing requires quiescence and a new serial, even for identical packages. -/
def reinstall (b : Boundaries) (p actual : Package) (s : Setup) (prior : Receiver p) :
    Option (Receiver p) :=
  if prior.binding.sample.isNone && (List.range p.slots).all (fun i =>
      (prior.cells i).stage == .free) then install b p actual s (prior.instanceId + 1)
  else none

/-- A push carries the wall reading at delivery. Pull reports precede actual acquisition. -/
inductive Input where
  /-- An observed private sample and an actual arrival report from its binding. -/
  | offer (writer : Nat) (sample : Envelope) (wall : Option Nat) (arrival : Arrival)
  /-- A scheduled application take rechecks TTL. For pull it also acquires the sample. -/
  | take (index : Nat) (wall : Option Nat) (busy : Bool)
  /-- Application relinquishes ownership. -/
  | submit (t : Token)
  /-- Application loses owner. -/
  | forget (t : Token)
  /-- Autonomous dispatch opportunity. -/
  | service (index : Nat)
  /-- Physical outcome. -/
  | complete (t : Token) (result : Outcome)
  /-- One scheduled monitor action. -/
  | observe (event : Observation)

/-- Cached decision shared by the queue, ownership transfer and tariff. -/
structure Plan where
  /-- Updated sender diagnostics. -/
  history : History
  /-- Binding action observed by both the monitor and the loss projection. -/
  movement : Movement := .stay
  /-- One logical attempt on an owner slot, even on failure. -/
  probe : Option Nat := none
  /-- Bounded acquired frame presented to the receive path. -/
  examined : Option Envelope := none
  /-- Single table mutation. -/
  update : Option (Nat × Command) := none
  /-- Application output. -/
  value : Option UInt8 := none
  /-- Named refusal. -/
  error : Option Fault := none
  /-- Scheduled monitor action. -/
  observation : Option Observation := none

/-- The tariff counts actual logical slot attempts and the copy or inspection extent. -/
def Plan.work (d : Plan) : Work :=
  let copied := match d.movement with
    | .store e _ => e.outer.size
    | _ => 0
  ⟨d.probe.isSome.toNat + d.examined.isSome.toNat,
    copied + (d.examined.map fun e => e.outer.size).getD 0⟩

/-- Push performs membership, time, then the protection check before the queue boundary. -/
def pushCheck (c : Channel) (e : Envelope) (wall : Option Nat) : Option Fault :=
  (preflight c e).orElse fun _ => (expiry e wall).orElse fun _ => protection c e

/-- Only push sees the route's wall reading before enqueue. Pull checks at acquisition. -/
def arrivalCheck (p : Package) (e : Envelope) (wall : Option Nat) : Option Fault :=
  match p.timing.binding with
  | .push => pushCheck p.channel e wall
  | .pull _ => if 32 + p.channel.maxInner < e.outer.size then some .oversized else none

/-- Accept only ordered queue-entry evidence within the binding's declared latency. -/
def reportOK (p : Package) (s : Receiver p) (a : Arrival) : Bool :=
  decide (s.monitor.now ≤ a.recorded ∧ s.lastActual ≤ a.actual ∧ a.actual ≤ a.recorded ∧
    a.recorded ≤ a.actual + p.timing.latency)

/-- Overflow happens only after the applicable arrival checks. -/
def offerPlan (p : Package) (s : Receiver p) (writer : Nat) (e : Envelope)
    (wall : Option Nat) (a : Arrival) : Plan :=
  let base : Plan := { history := s.history }
  if writer ≠ p.writer then { base with error := some .excluded } else
  match arrivalCheck p e wall with
  | some why => { base with error := some why }
  | none =>
    if !reportOK p s a then { base with error := some .arrivalReport }
    else if s.binding.sample.isSome && !p.route.requested.dropOldest then
      { base with movement := .drop a }
    else { base with movement := .store e a }

/-- The take owns the queued bytes until a single verdict transfers or refuses the value. -/
def takePlan (p : Package) (s : Receiver p) (idx : Nat) (wall : Option Nat)
    (busy : Bool) : Plan :=
  let base : Plan := { history := s.history, probe := some idx }
  if p.slots ≤ idx ∨ (s.cells idx).stage ≠ .free then { base with error := some .pressure }
  else match s.binding.sample with
    | none => base
    | some e =>
      if 32 + p.channel.maxInner < e.outer.size then
        { base with movement := .take, error := some .oversized }
      else
        let result := receive p.channel s.history e wall busy
        let acquire := result.value.map fun v => (idx, Command.acquire .element [v])
        { base with
          movement := .take, examined := some e, history := result.history,
          value := result.value, error := result.error, update := acquire }

/-- Cleanup is scheduled independently from application traffic. -/
def planStep (p : Package) (s : Receiver p) (input : Input) : Plan :=
  let cleanup := fun i cmd =>
    { history := s.history, probe := some i, update := some (i, cmd) : Plan }
  match input with
  | .offer writer e wall a => offerPlan p s writer e wall a
  | .take i wall busy => takePlan p s i wall busy
  | .submit t => cleanup t.index (.submit t)
  | .forget t => cleanup t.index (.forget t)
  | .service i => cleanup i .dispatch
  | .complete t result => cleanup t.index (.confirm t result)
  | .observe event => { history := s.history, observation := some event }

/-- Apply at most one owner operation under the receiver's original serial. -/
def applyUpdate (p : Package) (s : Receiver p) (cmd : Option (Nat × Command)) :
    Pool × Option Status :=
  match cmd with
  | none => (s.cells, none)
  | some (i, op) =>
    let result := updatePool (poolId p s.instanceId) p.slots s.cells i op
    (result.1, some result.2)

/-- The route uses the full unsigned 32-bit fault-counter ceiling. -/
def ceiling : Nat := 2^32 - 1

/-- Arrival and service occur on the same monitor. Neither poll nor rejection resets it. -/
def track (p : Package) (s : Receiver p) (d : Plan) : Monitor × Nat :=
  let update := monitorStep p.timing ceiling s.monitor
  match d.movement with
  | .store _ a | .drop a => (update a.recorded (.arrival a.actual false), a.actual)
  | _ =>
    let next := match d.observation with
      | none => s.monitor
      | some (.probe x) => update x.stamp (.check x.serial x.early)
      | some (.publish t) => update t .publish
      | some (.read t) => update t .read
      | some (.react t) => update t .react
    (next, s.lastActual)

/-- Observable result and abstract service charge of a single opportunity. -/
structure Step (p : Package) where
  /-- Committed receiver state. -/
  next : Receiver p
  /-- Application output. -/
  delivered : Option UInt8
  /-- Owner-operation outcome. -/
  status : Option Status
  /-- Ingress or take refusal. -/
  refusal : Option Fault
  /-- Unique route-level loss event. -/
  loss : Option Loss
  /-- Tariff ticks. -/
  cost : Nat

/-- Commit the cached decision atomically in this transition model. -/
def commit (p : Package) (s : Receiver p) (d : Plan) : Step p :=
  let (cells, status) := applyUpdate p s d.update
  let loss := lossEvent s.binding d.movement d.error
  let observed := track p s d
  let next : Receiver p :=
    { s with
      binding := move s.binding d.movement, history := d.history, cells,
      losses := book s.losses loss, monitor := observed.1, lastActual := observed.2,
      blockedPolls := saturating s.blockedPolls (decide (d.error = some .pressure)).toNat }
  ⟨next, d.value, status, d.error, loss, charge p.costs d.work⟩

/-- A dispatch contains no peer-controlled drain or retry loop. -/
def step (p : Package) (s : Receiver p) (e : Input) : Step p :=
  commit p s (planStep p s e)

/-- Mixed traffic, timing and physical ownership on a single installation. -/
def run (p : Package) (s : Receiver p) (xs : List Input) : Receiver p :=
  xs.foldl (fun state e => (step p state e).next) s

/-- A scheduled check, publication, read and reaction, with arbitrary competing probes. -/
def scheduledInputs (xs : List Probe) (serial : Nat) (path : Service) : List Input :=
  xs.map (fun x => .observe (.probe x)) ++
    [.observe (.probe ⟨path.check, serial, false⟩), .observe (.publish path.publish),
     .observe (.read path.read), .observe (.react path.react)]

/-- Independent billing reconstruction from the input, prior queue and visible outcome.
A copy on store pays for the whole extent. Drop-newest and preflight pay fixed costs.
Take reserves an owner probe and, for a bounded acquired sample, a frame inspection.
No representation-level time bound follows without platform evidence. -/
def observedWork (p : Package) (s : Receiver p) (x : Input) (out : Step p) : Work :=
  match x with
  | .offer _ e _ _ =>
    if out.refusal.isSome || out.loss == some .newest then {} else ⟨0, e.outer.size⟩
  | .take .. =>
    match s.binding.sample with
    | none => ⟨1, 0⟩
    | some e =>
      if out.next.binding.sample.isSome || 32 + p.channel.maxInner < e.outer.size then
        ⟨1, 0⟩
      else ⟨2, e.outer.size⟩
  | .observe .. => {}
  | _ => ⟨1, 0⟩

end UPProtocol.Safety
