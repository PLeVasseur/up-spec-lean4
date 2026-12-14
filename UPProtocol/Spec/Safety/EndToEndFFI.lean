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
  `req~ssr-qos-ttl-checked-at-arrival~1`, `req~ssr-qos-ttl-checked-at-take~1`,
  `req~ssr-qos-ttl-one-cause~1`, `req~ssr-qos-ttl-refused-no-e2e-header-check~1`
* safety/requirements/up-rust/up-l1/route-observation/deadlines-and-suspension.adoc
  `req~ssr-qos-deadline~4`
* safety/requirements/up-rust/up-l1/route-observation/loss-counting-and-reports.adoc
  `req~ssr-error-no-silent-loss~1`, `req~ssr-loss-counted-once~1`
* safety/requirements/up-rust/up-l1/wires/e2e/refusals-and-unprotected.adoc
  `req~ssr-e2e-e2e-counter-once~1`, `req~ssr-e2e-unprotected-topic~1`
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~3`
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
  /-- Charge per acquired payload byte including all passes. -/
  perByte : Nat
  /-- Charge per raw metadata/text byte validated before traversal. -/
  perMetaByte : Nat := 1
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
  { partition := p.memory.readerRegion, route := p.route.key, instanceId
    approved := approvedWaits p.graph }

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

/-- Logical operations for the abstract tariff, including bounded metadata validation
iterations. -/
structure Work where
  /-- Bounded slot probes. -/
  slots : Nat := 0
  /-- Outer payload bytes admitted for processing. -/
  bytes : Nat := 0
  /-- Raw metadata/text bytes traversed during validation (bounded by `maxMetadataBytes`). -/
  metaBytes : Nat := 0
  deriving DecidableEq

/-- Charge one dispatch even for refusal, empty polls, contention and repeated attempts. -/
def charge (c : Costs) (w : Work) : Nat :=
  c.dispatch + c.fixed + w.slots * c.slot + w.bytes * c.perByte + w.metaBytes * c.perMetaByte

/-- One queue operation, at most two slot probes, bounded outer extent and bounded raw
metadata validation. -/
def worst (p : Package) : Nat :=
  charge p.costs ⟨2, 32 + p.channel.maxInner, p.channel.maxMetadataBytes⟩

/-- Mandatory settings, reaction fit, named evidence, context coverage, image and cleanup
gates (`req~ssr-package-compatibility-contexts~1`,
`req~ssr-guarantee-when-established-context~1`). -/
def qualified (p : Package) (s : Setup) : Bool :=
  decide (s.provider = p.provider ∧ s.contract = Source.package p.id p.revision ∧
    s.evidence.asil = true ∧ s.evidence.unwinding = !p.image.abort ∧
    s.evidence.members = some p.image.linked ∧
    s.routes = [p.route] ∧ p.route.requested.timing = some p.timing ∧
    s.evidence = p.records ∧ p.route.requested.depth = 1 ∧ p.route.assurance = some .asilB ∧
    p.route.budget = some p.budget.routeLimit ∧ p.route.responseBound = some (worst p) ∧
    p.route.finite = some (.response (worst p)) ∧ p.route.sources = s.evidence.declared ∧
    Source.package p.id p.revision ∈ p.route.sources ∧ p.context ∈ p.route.contexts ∧
    reader p.memory = .b ∧
    0 < p.slots ∧ 0 < p.costs.dispatch ∧ 0 < p.costs.fixed ∧ 0 < p.costs.slot ∧
    0 < p.costs.perByte ∧ 0 < p.costs.perMetaByte ∧
    worst p ≤ p.budget.routeLimit ∧ p.epoch < 2^80) &&
  packageCompatCovered s.evidence (.package p.id p.revision) (routeParts p.route)
    p.route.contexts &&
  imageMode p.image s.mode && coversSlots p.graph p.slots &&
  releaseGate p.image p.route.sources && channelReady p.channel &&
  access p.memory p.writer && servicesReady p.graph && reactionFits p.timing p.budget

/-- Typed queue stage separating a pre-validated push snapshot from a raw pull sample so
push take NEVER repeats common metadata/size/membership preflight. -/
inductive QueuedSample where
  /-- Push snapshot that already passed `pushCheck` (`preflight` + `expiry` + `protection`). -/
  | validatedPush (envelope : Envelope)
  /-- Raw pull sample awaiting full `receive` admission at take. -/
  | rawPull (envelope : Envelope)
  deriving DecidableEq

/-- Extract the underlying envelope from either queue stage. -/
def QueuedSample.envelope : QueuedSample → Envelope
  | .validatedPush e => e
  | .rawPull e => e

/-- Observable admission stage marker proving push take skips `preflight`. -/
inductive AdmissionStage where
  /-- Common size, metadata and raw sender membership admission. -/
  | preflight
  /-- Wall-clock TTL check. -/
  | ttl
  /-- Outer protected encoding check. -/
  | protection
  /-- E2E header/CRC/replay/inner decode. -/
  | e2eDecode
  deriving DecidableEq, Repr

/-- A binding owns one private immutable snapshot (typed by push/pull stage) until taken
or evicted. -/
structure BindingQueue where
  /-- Sole waiting staged snapshot. -/
  queued : Option QueuedSample := none
  /-- Observable acquisitions, including a newest sample immediately dropped. -/
  acquired : Nat := 0
  /-- Snapshots relinquished by the binding. -/
  released : Nat := 0
  deriving DecidableEq

/-- Underlying envelope projection preserving `binding.sample` compatibility. -/
def BindingQueue.sample (q : BindingQueue) : Option Envelope :=
  q.queued.map QueuedSample.envelope

/-- One binding action. Both forms of overflow count as queue arrivals. -/
inductive Movement where
  /-- No item reached or left the queue. -/
  | stay
  /-- Store this staged sample, ending the prior tenure if full. -/
  | store (s : QueuedSample) (a : Arrival)
  /-- An observable drop of the new arrival. -/
  | drop (a : Arrival)
  /-- Consume the snapshot, including on refusal. -/
  | take

/-- The one binding credit is distinct from a decoded application owner's later return. -/
def move (q : BindingQueue) : Movement → BindingQueue
  | .stay => q
  | .store s _ => ⟨some s, q.acquired + 1, q.released + q.queued.isSome.toNat⟩
  | .drop _ => { q with acquired := q.acquired + 1, released := q.released + 1 }
  | .take => { q with queued := none, released := q.released + q.queued.isSome.toNat }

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
  /-- An ordered monotonic service point: a completed transport receive, a completed wait or a
  completed service pass checks the current gap and publishes the determined count, never
  recording an arrival. -/
  | service (stamp : Nat)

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

/-- Typed installation refusal preserving channel receiving-plan diagnostics (role, sender,
context cause), writer/reader access levels, setup errors and restart recovery cause
-/
inductive InstallError where
  /-- Declared package differs from actual binary package. -/
  | packageMismatch
  /-- Installation serial is not fresh for this reader region. -/
  | staleSerial (region serial : Nat)
  /-- Platform boundary checks failed. -/
  | boundaryFailed
  /-- Protected topic channel check failed (preserves `ReceivingIssue` / role / sender). -/
  | channelRefused (error : ChannelError)
  /-- Physical writer/reader access levels or isolation checks failed. -/
  | accessRefused (writer : Nat) (writerLevel readerLevel : Option Level)
  /-- Startup mode/route preparation failed with named errors. -/
  | setupRefused (errors : List (Subject × Cause))
  /-- Remaining package qualification criteria failed. -/
  | notQualified
  /-- Reinstall attempted before backing queue and owner slots became quiescent. -/
  | reinstallNotQuiescent (queueOccupied : Bool)
  deriving DecidableEq

/-- Typed checked installation returning exact `InstallError` diagnostics instead of
erasing refusals to `none`. -/
def installChecked (b : Boundaries) (p actual : Package) (s : Setup) (serial : Nat) :
    Except InstallError (Receiver p) :=
  if p ≠ actual then .error .packageMismatch
  else if !b.fresh p.memory.readerRegion serial then
    .error (.staleSerial p.memory.readerRegion serial)
  else if !boundaryChecks p b then .error .boundaryFailed
  else match checkChannel p.channel with
    | .error ce => .error (.channelRefused ce)
    | .ok _ =>
      if !access p.memory p.writer then
        .error (.accessRefused p.writer p.memory.writer p.memory.level)
      else
        let prep := prepare s
        if !prep.errors.isEmpty then .error (.setupRefused prep.errors)
        else if !qualified p s then .error .notQualified
        else .ok { instanceId := serial }

/-- Initialization consumes an externally fresh serial for this pool (Boolean/Option
projection of `installChecked`). -/
def install (b : Boundaries) (p actual : Package) (s : Setup) (serial : Nat) :
    Option (Receiver p) :=
  if p = actual ∧ b.fresh p.memory.readerRegion serial ∧ boundaryChecks p b ∧
      qualified p s ∧ (prepare s).errors = [] then some { instanceId := serial } else none

/-- Typed checked reinstallation preserving non-quiescent recovery causes. -/
def reinstallChecked (b : Boundaries) (p actual : Package) (s : Setup) (prior : Receiver p) :
    Except InstallError (Receiver p) :=
  if prior.binding.queued.isSome ||
      !(List.range p.slots).all (fun i => (prior.cells i).stage == .free) then
    .error (.reinstallNotQuiescent prior.binding.queued.isSome)
  else installChecked b p actual s (prior.instanceId + 1)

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
  /-- A completed transport receive (take) with its ordered monotonic completion stamp: the take
  itself, then a service point for the current gap at that stamp. -/
  | received (index : Nat) (stamp : Nat) (wall : Option Nat) (busy : Bool)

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
  /-- Bounded raw metadata bytes traversed during validation. -/
  metaExamined : Nat := 0
  /-- Admission stages executed in this step. -/
  admissionStages : List AdmissionStage := []
  /-- Single table mutation. -/
  update : Option (Nat × Command) := none
  /-- Application output. -/
  value : Option UInt8 := none
  /-- Named refusal. -/
  error : Option Fault := none
  /-- Scheduled monitor action. -/
  observation : Option Observation := none

/-- The tariff counts logical slot probes, payload copy/inspection extent, AND bounded
metadata validation work across both acceptance and refusal paths. -/
def Plan.work (d : Plan) : Work :=
  let copied := match d.movement with
    | .store s _ => s.envelope.outer.size
    | _ => 0
  ⟨d.probe.isSome.toNat + d.examined.isSome.toNat,
    copied + (d.examined.map fun e => e.outer.size).getD 0,
    d.metaExamined⟩

/-- Push executes membership, time, then protection, recording the exact stages executed before
any short-circuit refusal (`req~ssr-qos-ttl-checked-at-arrival~1`,
`req~ssr-qos-ttl-one-cause~1`, `req~ssr-qos-ttl-refused-no-e2e-header-check~1`). -/
def pushCheckTrace (c : Channel) (e : Envelope) (wall : Option Nat) :
    Option Fault × List AdmissionStage :=
  match preflight c e with
  | some why => (some why, [.preflight])
  | none =>
    match expiry e wall with
    | some why => (some why, [.preflight, .ttl])
    | none => (protection c e, [.preflight, .ttl, .protection])

/-- Push performs membership, time, then the protection check before the queue boundary. -/
def pushCheck (c : Channel) (e : Envelope) (wall : Option Nat) : Option Fault :=
  (pushCheckTrace c e wall).1

/-- Arrival admission paired with the exact executed stages. Pull checks only physical payload
and raw metadata bounds before queueing (full `receive` runs at take). -/
def arrivalCheckTrace (p : Package) (e : Envelope) (wall : Option Nat) :
    Option Fault × List AdmissionStage :=
  match p.timing.binding with
  | .push => pushCheckTrace p.channel e wall
  | .pull _ =>
    if 32 + p.channel.maxInner < e.outer.size ||
        p.channel.maxMetadataBytes < e.metadataWorkBytes then
      (some .oversized, [])
    else (none, [])

/-- Only push sees the route's wall reading before enqueue. Pull checks physical payload
and raw metadata bounds before queueing. -/
def arrivalCheck (p : Package) (e : Envelope) (wall : Option Nat) : Option Fault :=
  (arrivalCheckTrace p e wall).1

/-- Metadata bytes validated on a push offer (0 if rejected by size/metadata bound before
traversal, otherwise `e.metadataWorkBytes` even on later refusals such as expiry). -/
def offerMetaBytes (p : Package) (e : Envelope) : Nat :=
  match p.timing.binding with
  | .push =>
    if 32 + p.channel.maxInner < e.outer.size ||
        p.channel.maxMetadataBytes < e.metadataWorkBytes then 0
    else e.metadataWorkBytes
  | .pull _ => 0

/-- Accept only ordered queue-entry evidence within the binding's declared latency. -/
def reportOK (p : Package) (s : Receiver p) (a : Arrival) : Bool :=
  decide (s.monitor.now ≤ a.recorded ∧ s.lastActual ≤ a.actual ∧ a.actual ≤ a.recorded ∧
    a.recorded ≤ a.actual + p.timing.latency)

/-- Overflow happens only after the applicable arrival checks. Push stores a
`.validatedPush` snapshot; pull stores a `.rawPull` sample. The recorded `admissionStages`
come directly from the short-circuiting check branch, independently of zero text bytes. -/
def offerPlan (p : Package) (s : Receiver p) (writer : Nat) (e : Envelope)
    (wall : Option Nat) (a : Arrival) : Plan :=
  let base : Plan := { history := s.history }
  if writer ≠ p.writer then { base with error := some .excluded } else
  let metaW := offerMetaBytes p e
  let checked := arrivalCheckTrace p e wall
  let checkedBase : Plan := { base with metaExamined := metaW, admissionStages := checked.2 }
  match checked.1 with
  | some why => { checkedBase with error := some why }
  | none =>
    if !reportOK p s a then { checkedBase with error := some .arrivalReport }
    else if s.binding.sample.isSome && !p.route.requested.dropOldest then
      { checkedBase with movement := .drop a }
    else
      let staged := match p.timing.binding with
        | .push => QueuedSample.validatedPush e
        | .pull _ => QueuedSample.rawPull e
      { checkedBase with movement := .store staged a }

/-- Project executed `StageCounts` into the ordered list of executed `AdmissionStage`s,
replicating each stage by its actual execution count. -/
def stagesOfCounts (sc : StageCounts) : List AdmissionStage :=
  List.replicate sc.preflight .preflight ++
  List.replicate sc.ttl .ttl ++
  List.replicate sc.protection .protection ++
  List.replicate sc.decode .e2eDecode

/-- Execute push take checks once via `takeSampleCore`, recording exact executed stages
(`req~ssr-qos-ttl-checked-at-take~1`, `req~ssr-qos-ttl-one-cause~1`,
`req~ssr-qos-ttl-refused-no-e2e-header-check~1`). -/
def takeSampleTrace (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) : Receipt × List AdmissionStage :=
  let (r, sc) := takeSampleCore c h e wall busy
  (r, stagesOfCounts sc)

/-- Execute pull receive checks once via `receiveCore`, recording exact executed stages. -/
def receiveTrace (c : Channel) (h : History) (e : Envelope) (wall : Option Nat)
    (busy : Bool) : Receipt × List AdmissionStage :=
  let (r, sc) := receiveCore c h e wall busy
  (r, stagesOfCounts sc)

/-- The take owns the queued bytes until a single verdict transfers or refuses the value.
Push snapshots (`.validatedPush`) call `takeSampleTrace` directly without repeating
`preflight`; pull samples (`.rawPull`) run full `receiveTrace` with bounded metadata work.
Each refusal trace stops at the deciding stage. -/
def takePlan (p : Package) (s : Receiver p) (idx : Nat) (wall : Option Nat)
    (busy : Bool) : Plan :=
  let base : Plan := { history := s.history, probe := some idx }
  if p.slots ≤ idx ∨ (s.cells idx).stage ≠ .free then { base with error := some .pressure }
  else match s.binding.queued with
    | none => base
    | some (.validatedPush e) =>
      if 32 + p.channel.maxInner < e.outer.size then
        { base with movement := .take, error := some .oversized }
      else
        let traced := takeSampleTrace p.channel s.history e wall busy
        let result := traced.1
        let acquire := result.value.map fun v => (idx, Command.acquire .element [v])
        { base with
          movement := .take, examined := some e, metaExamined := 0,
          admissionStages := traced.2,
          history := result.history, value := result.value,
          error := result.error, update := acquire }
    | some (.rawPull e) =>
      if 32 + p.channel.maxInner < e.outer.size ||
          p.channel.maxMetadataBytes < e.metadataWorkBytes then
        { base with movement := .take, admissionStages := [.preflight], error := some .oversized }
      else
        let traced := receiveTrace p.channel s.history e wall busy
        let result := traced.1
        let acquire := result.value.map fun v => (idx, Command.acquire .element [v])
        { base with
          movement := .take, examined := some e, metaExamined := e.metadataWorkBytes,
          admissionStages := traced.2,
          history := result.history, value := result.value,
          error := result.error, update := acquire }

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
  | .received i stamp wall busy =>
    { takePlan p s i wall busy with observation := some (.service stamp) }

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
      | some (.service t) =>
        monitorStep p.timing ceiling (update t (.check s.monitor.serial false)) t .publish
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
  /-- Executed admission stages for push/pull sequencing verification. -/
  admissionStages : List AdmissionStage := []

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
  ⟨next, d.value, status, d.error, loss, charge p.costs d.work, d.admissionStages⟩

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

/-- Independent billing reconstruction from the input, prior queue and visible outcome,
including bounded metadata validation work on both acceptance and refusal paths
-/
def observedWork (p : Package) (s : Receiver p) (x : Input) (out : Step p) : Work :=
  match x with
  | .offer writer e _ _ =>
    if writer ≠ p.writer then {}
    else
      let metaW := offerMetaBytes p e
      if out.refusal.isSome || out.loss == some .newest then ⟨0, 0, metaW⟩
      else ⟨0, e.outer.size, metaW⟩
  | .take .. | .received .. =>
    match s.binding.queued with
    | none => ⟨1, 0, 0⟩
    | some (.validatedPush e) =>
      if out.next.binding.queued.isSome || 32 + p.channel.maxInner < e.outer.size then
        ⟨1, 0, 0⟩
      else ⟨2, e.outer.size, 0⟩
    | some (.rawPull e) =>
      if out.next.binding.queued.isSome || 32 + p.channel.maxInner < e.outer.size ||
          p.channel.maxMetadataBytes < e.metadataWorkBytes then
        ⟨1, 0, 0⟩
      else ⟨2, e.outer.size, e.metadataWorkBytes⟩
  | .observe .. => {}
  | _ => ⟨1, 0, 0⟩

end UPProtocol.Safety
