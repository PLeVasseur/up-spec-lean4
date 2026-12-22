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
  `req~ssr-qos-deadline~4`, `req~ssr-qos-arrival-pull~2`
* safety/requirements/up-rust/up-l1/bindings/interface/arrivals-failures-and-responses.adoc
  `req~ssr-binding-arrival-reports~1`, `req~ssr-binding-arrival-evidence~2`
* safety/elements/up-rust/strict-mode/report-routes-and-deployment.adoc
  `req~ssr-strict-report-routes-ending-paths~2`
* safety/elements/up-rust/strict-mode/report-findings-and-acks.adoc
  `req~ssr-strict-report-inapplicable-field~1`
* safety/requirements/up-rust/up-l1/payload-paths/ending-paths-and-serialized-exclusions.adoc
  `req~ssr-heap-ending-path~1`
* safety/requirements/up-rust/up-l1/route-observation/loss-counting-and-reports.adoc
  `req~ssr-error-no-silent-loss~1`, `req~ssr-loss-counted-once~1`
* safety/requirements/up-rust/up-l1/wires/e2e/refusals-and-unprotected.adoc
  `req~ssr-e2e-e2e-counter-once~1`, `req~ssr-e2e-unprotected-topic~1`
* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc
  `req~ssr-element-configurations~3`
* safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc `req~ssr-peer-fault-model~1`
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc
  `req~ssr-bound-work-iterations~4`,
  `req~ssr-bound-work-peer-independent~1`, `req~ssr-no-drain-until-silent~1`
* safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc
  `aou~seooc-deployment-within-timing-package~1`
-/

namespace UPProtocol.Safety

/-- External worst-case costs in clock ticks for one dispatch and its bounded work. -/
structure Costs where
  /-- Delay to dispatch. -/
  dispatch : Nat
  /-- Fixed header and decision charge, including normalization of the configured
  locality, bounded replay evidence and indexed binding evidence checks and updates. -/
  fixed : Nat
  /-- Per-slot try cost. -/
  slot : Nat
  /-- Charge per acquired payload byte including all passes. -/
  perByte : Nat
  /-- Charge per UTF-8 byte, covering all passes in the operation, including Data-ID
  derivation on pull. Push take charges the authority again when it reaches decode. -/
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
  /-- Raw metadata or Data-ID authority bytes, bounded by `maxMetadataBytes`. -/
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
    reader p.memory = .b ∧ receiverReady s p.route p.memory = true ∧
    0 < p.slots ∧ 0 < p.costs.dispatch ∧ 0 < p.costs.fixed ∧ 0 < p.costs.slot ∧
    0 < p.costs.perByte ∧ 0 < p.costs.perMetaByte ∧
    worst p ≤ p.budget.routeLimit ∧ p.epoch < 2^80) &&
  packageCompatCovered s.evidence (.package p.id p.revision)
    (participatingParts (s.resolve p.route) s.evidence) (s.resolve p.route).contexts &&
  imageMode p.image s.mode && coversSlots p.graph p.slots &&
  releaseGate p.image p.route.sources && channelReady p.channel &&
  access p.memory p.writer && servicesReady p.graph && reactionFits p.timing p.budget

/-- Typed queue stage separating a pre-validated push snapshot from a raw pull sample so
push take skips common preflight while still bounding the decode inputs. -/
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
  | store (s : QueuedSample) (actual : Nat)
  /-- An observable drop of the new arrival. -/
  | drop (actual : Nat)
  /-- Consume the snapshot, including on refusal. -/
  | take

/-- Only store and discard occur at the queue boundary. -/
def Movement.boundary : Movement → Option Nat
  | .store _ t | .drop t => some t
  | _ => none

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

/-- Owner pressure and resubmitted queue evidence consume no new frame. -/
def refusalLoss : Fault → Option Loss
  | .pressure | .staleReport | .arrivalReport => none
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
  /-- Latest queue boundary. Pull reports can arrive in a different order. -/
  lastBoundary : Nat := 0
  /-- Abstract binding evidence indexed by acquisition, separate from snapshot ownership.
  The binding supplies indexed access. A stored or discarded frame needs only its tick. -/
  pendingReport : Nat → Option Nat := fun _ => none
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
  /-- Reinstall requires a quiescent queue, report ledger and owner slots. -/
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

/-- Image-bound qualification wrapped around the governed `qualified` (whose source stays
byte-identical): the setup's strict-build lock must equal the package image's immutable lock, so a
setup can never be qualified against an image whose lock it does not carry
(`req~ssr-strict-lock~1`, `req~ssr-strict-lock-deployment-data-refused~1`). -/
def qualifiedLocked (p : Package) (s : Setup) : Bool :=
  s.locked == p.image.locked && qualified p s

/-- Image-bound checked installation wrapped around the governed `installChecked` (whose source
stays byte-identical): the setup's strict-build lock is taken from the package image before
installation runs, so a non-`Locked` deployment state on a locked image is refused by `prepare`
with the named strict-lock refusal (`.setupRefused`), never masked as `.notQualified`
(`req~ssr-strict-lock~1`, `req~ssr-strict-lock-deployment-data-refused~1`). -/
def installImageBound (b : Boundaries) (p actual : Package) (s : Setup) (serial : Nat) :
    Except InstallError (Receiver p) :=
  installChecked b p actual { s with locked := p.image.locked } serial

/-- Typed checked reinstallation preserving non-quiescent recovery causes. The new installation
is image-bound: the setup's strict-build lock is taken from the package image before setup
preparation runs, so a non-`Locked` deployment state on a locked image is refused by name and
no route build runs under it (`req~ssr-strict-lock~1`,
`req~ssr-strict-lock-deployment-data-refused~1`). -/
def reinstallChecked (b : Boundaries) (p actual : Package) (s : Setup) (prior : Receiver p) :
    Except InstallError (Receiver p) :=
  if prior.binding.queued.isSome || prior.monitor.serial != prior.binding.acquired ||
      !(List.range p.slots).all (fun i => (prior.cells i).stage == .free) then
    .error (.reinstallNotQuiescent prior.binding.queued.isSome)
  else installImageBound b p actual s (prior.instanceId + 1)

/-- Same-backing restart waits for the queue, owners and all reports. Each queue
acquisition must have advanced the monitor once before the new installation starts. -/
def reinstall (b : Boundaries) (p actual : Package) (s : Setup) (prior : Receiver p) :
    Option (Receiver p) :=
  if prior.binding.sample.isNone && prior.monitor.serial == prior.binding.acquired &&
      (List.range p.slots).all (fun i => (prior.cells i).stage == .free) then
    install b p actual s (prior.instanceId + 1)
  else none

/-- Evidence supplied when a frame actually reaches this queue. -/
structure QueueArrival where
  /-- Actual boundary tick, including a discard at entry. -/
  actual : Nat
  /-- Installation owning this private binding. -/
  instanceId : Nat
  /-- Zero-based acquisition index assigned in queue order. -/
  occurrence : Nat

/-- A candidate emission refers back to a single queue occurrence by its original credit. -/
structure QueueReport extends Arrival where
  /-- Installation owning this private binding. -/
  instanceId : Nat
  /-- Acquisition index, independent of emission order. -/
  occurrence : Nat

/-- Push records immediately. Pull reports can interleave with later arrivals and takes. -/
inductive Input where
  /-- Transfer or discard a frame at the actual queue boundary. -/
  | offer (writer : Nat) (sample : Envelope) (wall : Option Nat) (arrival : QueueArrival)
  /-- Emit one pull report using pending evidence, without acquiring a frame. -/
  | report (a : QueueReport)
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
  /-- Actual queue movement, including any overflow at entry. -/
  movement : Movement := .stay
  /-- Validated pull emission. It has no queue movement. -/
  report : Option QueueReport := none
  /-- One logical attempt on an owner slot, even on failure. -/
  probe : Option Nat := none
  /-- Bounded acquired frame presented to the receive path. -/
  examined : Option Envelope := none
  /-- Metadata preflight or source authority extent traversed in this operation. -/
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

/-- Both storage and discard allocate the next credit at the actual queue boundary. -/
def nextCredit {p : Package} (s : Receiver p) (a : QueueArrival) : Bool :=
  decide (a.instanceId = s.instanceId ∧ a.occurrence = s.binding.acquired)

/-- Queue movement follows actual time, including across intervening reports. -/
def boundaryOK {p : Package} (s : Receiver p) (a : QueueArrival) : Bool :=
  nextCredit s a && decide (s.lastBoundary ≤ a.actual ∧ s.monitor.now ≤ a.actual)

/-- A report must match an unspent acquisition of this installation, including its tick. -/
def freshCredit {p : Package} (s : Receiver p) (a : QueueReport) : Bool :=
  decide (p.timing.binding = .pull true ∧ a.instanceId = s.instanceId ∧
    a.occurrence < s.binding.acquired ∧ s.pendingReport a.occurrence = some a.actual)

/-- Only emission times must be ordered. The binding latency promise is checked separately. -/
def reportOK (p : Package) (s : Receiver p) (a : QueueReport) : Bool :=
  freshCredit s a && decide (s.monitor.now ≤ a.recorded ∧ a.actual ≤ a.recorded ∧
    s.lastBoundary ≤ a.recorded)

/-- Binding observations for a committed queue occurrence. Reordering alone says nothing
about whether this occurrence met its latency promise. -/
structure ReportStatus where
  /-- The binding exceeded the latency limit on this occurrence. -/
  late : Bool
  /-- The preceding report had a later underlying queue time. -/
  reordered : Bool
  deriving DecidableEq

/-- A push boundary is itself the emission. A pull boundary alone never resets the gap. -/
def Plan.emitted (d : Plan) (p : Package) : Option Arrival :=
  match d.movement.boundary with
  | some t => if p.timing.binding = .push then some ⟨t, t⟩ else none
  | none => d.report.map QueueReport.toArrival

/-- Compare the emitted evidence with the preceding report, independently of queue order. -/
def reportStatus (p : Package) (s : Receiver p) (d : Plan) : Option ReportStatus :=
  (d.emitted p).map fun a => ⟨lateReport p.timing a, decide (a.actual < s.lastActual)⟩

/-- Overflow happens only after the applicable arrival checks. Push stores a
`.validatedPush` snapshot; pull stores a `.rawPull` sample. The recorded `admissionStages`
come directly from the short-circuiting check branch, independently of zero text bytes. -/
def offerPlan (p : Package) (s : Receiver p) (writer : Nat) (e : Envelope)
    (wall : Option Nat) (a : QueueArrival) : Plan :=
  let base : Plan := { history := s.history }
  if writer ≠ p.writer then { base with error := some .excluded } else
  let metaW := offerMetaBytes p e
  let checked := arrivalCheckTrace p e wall
  let checkedBase : Plan := { base with metaExamined := metaW, admissionStages := checked.2 }
  match checked.1 with
  | some why => { checkedBase with error := some why }
  | none =>
    if !boundaryOK s a then
      { checkedBase with error := some (if nextCredit s a then .arrivalReport else .staleReport) }
    else if s.binding.sample.isSome && !p.route.requested.dropOldest then
      { checkedBase with movement := .drop a.actual }
    else
      let staged := match p.timing.binding with
        | .push => QueuedSample.validatedPush e
        | .pull _ => QueuedSample.rawPull e
      { checkedBase with movement := .store staged a.actual }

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

/-- Push takes charge the authority extent exactly when the decode tail runs, including
its refusal paths. The bound check reads the cached UTF-8 length before traversal. -/
def pushIdWork (e : Envelope) (stages : List AdmissionStage) : Nat :=
  if .e2eDecode ∈ stages then e.idBytes else 0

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
      if 32 + p.channel.maxInner < e.outer.size || p.channel.maxMetadataBytes < e.idBytes then
        { base with movement := .take, error := some .oversized }
      else
        let traced := takeSampleTrace p.channel s.history e wall busy
        let result := traced.1
        let acquire := result.value.map fun v => (idx, Command.acquire .element [v])
        { base with
          movement := .take, examined := some e, metaExamined := pushIdWork e traced.2,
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
  | .report a =>
    let ok := reportOK p s a
    { history := s.history, report := if ok then some a else none,
      error := if ok then none
               else some (if freshCredit s a then .arrivalReport else .staleReport) }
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
  match d.emitted p with
  | some a => (recordReport p.timing ceiling s.monitor a false, a.actual)
  | none =>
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
  /-- Binding diagnostics, separate from queue loss or refusal. -/
  reporting : Option ReportStatus
  /-- Executed admission stages for push/pull sequencing verification. -/
  admissionStages : List AdmissionStage := []

/-- Register even a dropped pull frame. Takes never spend report evidence. Only an
accepted emission clears the corresponding entry, independently of all other credits. -/
def updateReports (p : Package) (s : Receiver p) (d : Plan) : Nat → Option Nat :=
  match d.movement.boundary with
  | some t =>
    if p.timing.binding = .pull true then
      fun i => if i = s.binding.acquired then some t else s.pendingReport i
    else s.pendingReport
  | none => match d.report with
    | some a => fun i => if i = a.occurrence then none else s.pendingReport i
    | none => s.pendingReport

/-- Commit the cached decision atomically in this transition model. -/
def commit (p : Package) (s : Receiver p) (d : Plan) : Step p :=
  let (cells, status) := applyUpdate p s d.update
  let loss := lossEvent s.binding d.movement d.error
  let observed := track p s d
  let next : Receiver p :=
    { s with
      binding := move s.binding d.movement, history := d.history, cells,
      pendingReport := updateReports p s d,
      lastBoundary := d.movement.boundary.getD s.lastBoundary,
      losses := book s.losses loss, monitor := observed.1, lastActual := observed.2,
      blockedPolls := saturating s.blockedPolls (decide (d.error = some .pressure)).toNat }
  ⟨next, d.value, status, d.error, loss, charge p.costs d.work,
    reportStatus p s d, d.admissionStages⟩

/-- A dispatch contains no peer-controlled drain or retry loop. -/
def step (p : Package) (s : Receiver p) (e : Input) : Step p :=
  commit p s (planStep p s e)

/-- Mixed traffic, timing and physical ownership on a single installation. -/
def run (p : Package) (s : Receiver p) (xs : List Input) : Receiver p :=
  xs.foldl (fun state e => (step p state e).next) s

/-! ### Timely pull-report wrappers around the governed report path (OQ-84)

`reportOK`, `freshCredit`, `planStep`, `track` and `updateReports` stay byte-identical. The
governed `reportOK` orders a pull report against the monitor's latest linearization time and the
latest queue boundary, although the binding stamps reports independently. An interleaved service
point or a later offer therefore made every timely report of an earlier occurrence unacceptable
and blocked quiescence (`monitor.serial = binding.acquired`) forever. The wrappers below
additionally accept a fresh report whose stamps are ordered against the last recorded emission
(the monitor origin), record it at its own emission tick and keep the monitor clock monotone
(`req~ssr-binding-arrival-reports~1`, `req~ssr-qos-arrival-pull~2`). `runDraining` dispatches
every already emitted report before an input that checks the open gap. -/

/-- Fresh pull report acceptance: everything the governed `reportOK` accepts, plus a fresh
report whose emission is not before the last recorded emission (`s.monitor.origin`) and not
before its own queue tick, independently of interleaved service points and later boundaries. -/
def reportAccepted (p : Package) (s : Receiver p) (a : QueueReport) : Bool :=
  reportOK p s a ||
    (freshCredit s a && decide (s.monitor.origin ≤ a.recorded ∧ a.actual ≤ a.recorded))

/-- `planStep` with the report decision taken by `reportAccepted`. Every other input is planned
by the governed `planStep` unchanged. -/
def planStepTimely (p : Package) (s : Receiver p) (input : Input) : Plan :=
  match input with
  | .report a =>
    let ok := reportAccepted p s a
    { history := s.history, report := if ok then some a else none,
      error := if ok then none
               else some (if freshCredit s a then .arrivalReport else .staleReport) }
  | x => planStep p s x

/-- `track` with a validated pull report recorded by `recordDelayedReport`. Every other plan is
tracked by the governed `track` unchanged. -/
def trackTimely (p : Package) (s : Receiver p) (d : Plan) : Monitor × Nat :=
  match d.movement.boundary, d.report with
  | none, some a => (recordDelayedReport p.timing ceiling s.monitor a.toArrival false, a.actual)
  | _, _ => track p s d

/-- `commit` with the monitor update taken by `trackTimely`. -/
def commitTimely (p : Package) (s : Receiver p) (d : Plan) : Step p :=
  let (cells, status) := applyUpdate p s d.update
  let loss := lossEvent s.binding d.movement d.error
  let observed := trackTimely p s d
  let next : Receiver p :=
    { s with
      binding := move s.binding d.movement, history := d.history, cells,
      pendingReport := updateReports p s d,
      lastBoundary := d.movement.boundary.getD s.lastBoundary,
      losses := book s.losses loss, monitor := observed.1, lastActual := observed.2,
      blockedPolls := saturating s.blockedPolls (decide (d.error = some .pressure)).toNat }
  ⟨next, d.value, status, d.error, loss, charge p.costs d.work,
    reportStatus p s d, d.admissionStages⟩

/-- One dispatch with timely pull reports never blocked by interleaved service or offers. -/
def stepTimely (p : Package) (s : Receiver p) (e : Input) : Step p :=
  commitTimely p s (planStepTimely p s e)

/-- `run` over `stepTimely`. -/
def runTimely (p : Package) (s : Receiver p) (xs : List Input) : Receiver p :=
  xs.foldl (fun state e => (stepTimely p state e).next) s

/-- The tick at which an input checks the open gap: a probe, an ordered service point or a
completed receive. No other input can charge a miss. -/
def Input.checkStamp : Input → Option Nat
  | .observe (.probe x) => some x.stamp
  | .observe (.service stamp) => some stamp
  | .received _ stamp _ _ => some stamp
  | _ => none

/-- Dispatch order for one input when the binding has already emitted `emitted` pull reports.
Before an input that checks the open gap, every report emitted at or before its check tick is
dispatched first, in the order given, so a recorded arrival closes its gap before that gap can
be charged. A report emitted later waits for its own dispatch
(`req~ssr-qos-arrival-pull~2`, `req~ssr-qos-no-miss-under-threshold~1`). -/
def drainedInputs (emitted : List QueueReport) (e : Input) : List Input :=
  match e.checkStamp with
  | some stamp => (emitted.filter fun a => decide (a.recorded ≤ stamp)).map Input.report ++ [e]
  | none => [e]

/-- `runTimely` with pre-check report draining: each input is paired with the reports the
binding has emitted so far, and every step is the timely step. -/
def runDraining (p : Package) (s : Receiver p) (xs : List (List QueueReport × Input)) :
    Receiver p :=
  runTimely p s (xs.flatMap fun x => drainedInputs x.1 x.2)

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
      if out.next.binding.queued.isSome || 32 + p.channel.maxInner < e.outer.size ||
          p.channel.maxMetadataBytes < e.idBytes then
        ⟨1, 0, 0⟩
      else ⟨2, e.outer.size, pushIdWork e out.admissionStages⟩
    | some (.rawPull e) =>
      if out.next.binding.queued.isSome || 32 + p.channel.maxInner < e.outer.size ||
          p.channel.maxMetadataBytes < e.metadataWorkBytes then
        ⟨1, 0, 0⟩
      else ⟨2, e.outer.size, e.metadataWorkBytes⟩
  | .report .. | .observe .. => {}
  | _ => ⟨1, 0, 0⟩

end UPProtocol.Safety
