import UPProtocol.Spec.Platform.Clock
import UPProtocol.Spec.Platform.Entropy
import UPProtocol.Spec.Platform.Dma
import UPProtocol.Spec.Platform.Faults
import UPProtocol.Spec.Safety.EndToEndFFI
import UPProtocol.Spec.Safety.Startup

/-! # Installation, observable binding behavior and release obligations -/
namespace UPProtocol.Platform

/-- A family constrains representation. Every other capability needs separate evidence. -/
inductive ProfileId where
  /-- Cortex-M or AArch32 Cortex-R. -/
  | cortexMR32
  /-- TriCore AURIX. -/
  | tricoreAurix
  /-- AArch64 RTOS or QNX. -/
  | aarch64RtosQnx
  /-- Selected x86-64 POSIX deployment. -/
  | linuxPosix64
  /-- Separate PowerPC32 and s390x64 bindings. -/
  | bigEndian
  deriving DecidableEq

/-- Immutable installation descriptor with partial provider and mapping tables. -/
structure PlatformContract where
  /-- Selected family. -/
  profile : ProfileId
  /-- Measured geometry. -/
  target : TargetParams
  /-- Fresh installation serial. -/
  installation : Nat
  /-- Linked image revision. -/
  imageRevision : Nat
  /-- Layout registry revision. -/
  registryRevision : Nat
  /-- Native format assigned by the installed channel. -/
  native : Basics.Id16
  /-- Capacity receipt. -/
  capacityId : Nat
  /-- Provider by coordinate. -/
  clock : ClockDomain → Option ClockSource
  /-- Source and incarnation by purpose. -/
  entropy : EntropyUse → Option (Nat × Nat)
  /-- Mapping by allocation key. -/
  region : Nat → Option Region

/-- ABI eligibility independent of optional target features. -/
def profileMatches (id : ProfileId) (t : TargetParams) : Bool :=
  match id with
  | .cortexMR32 | .tricoreAurix =>
      decide (t.width = .bits32 ∧ t.endian = .littleEndian)
  | .aarch64RtosQnx | .linuxPosix64 =>
      decide (t.width = .bits64 ∧ t.endian = .littleEndian)
  | .bigEndian => decide (t.endian = .bigEndian)

/-- The only family selection operation. Admission still checks independent site identity. -/
def bindProfile (id : ProfileId) (site : PlatformContract) : Option PlatformContract :=
  if profileMatches id site.target then some { site with profile := id } else none

/-- Direct loans and private snapshot acquisition have distinct exclusion obligations. -/
inductive AccessPath where
  /-- Remaining writers to the shared image. -/
  | sealed (writers : Nat)
  /-- Bounded atomic acquisition attempts. -/
  | snapshot (retries : Nat)
  deriving DecidableEq

/-- Independent build and deployment expectations for a single selected endpoint. -/
structure Requirements where
  /-- Site family. -/
  family : ProfileId
  /-- Compiled configuration. -/
  target : TargetParams
  /-- Requested layout. -/
  descriptor : NativeAbiDescriptor
  /-- Reviewed native layouts. -/
  registry : List NativeAbiDescriptor
  /-- Required capacity identifier. -/
  capacity : Nat
  /-- Maximum measured use. -/
  stack : Nat
  /-- Allocation key. -/
  key : Nat
  /-- Authoritative reader mapping. -/
  mapping : Region
  /-- Maximum access size. -/
  extent : Nat
  /-- Maximum alignment granted. -/
  grant : Nat
  /-- Required clock sources. -/
  clocks : List (ClockDomain × ClockSource)
  /-- Required entropy sources. -/
  draws : List (EntropyUse × Nat × Nat)
  /-- Fixed access mode. -/
  path : AccessPath
  /-- Publication witness. -/
  scope : OrderScope
  /-- Matching release and acquire. -/
  publication : List (OrderScope × OrderEvent)
  /-- Separate transfer and ring grants when enabled. -/
  dma : Option DmaPlan
  /-- Prior owner. -/
  previous : RevokeFence
  /-- Expected installation. -/
  serial : Nat
  /-- Expected image. -/
  image : Nat
  /-- Expected registry revision. -/
  revision : Nat
  deriving DecidableEq

/-- Failure order is part of the admission interface. -/
inductive PlatformRefusal where
  /-- Target or descriptor mismatch. -/
  | targetAbi
  /-- Insufficient resources or invalid placement. -/
  | capacityPlacement
  /-- Missing, stale or invalid source. -/
  | sources
  /-- Inadequate access rights. -/
  | pathExclusion
  /-- Ordering or maintenance failure. -/
  | orderingDma
  /-- Prior owner still live or incarnation reused. -/
  | teardownRecovery
  /-- Installation, image or registry drift. -/
  | evidenceIdentity
  deriving DecidableEq

/-- Mandatory sources are bound to exact identities, scales and incarnations. -/
def sourcesReady (r : Requirements) (p : PlatformContract) : Bool :=
  (r.clocks.all fun (d, c) =>
    p.clock d == some c && 0 < c.scale.maxDuration &&
      0 < c.maxReading && c.scale.maxDuration ≤ c.maxReading &&
      sample? d c ⟨d, c.source, c.generation, some 0⟩ == some 0) &&
    r.draws.all (fun (u, id) => p.entropy u == some id)

/-- A new ordering witness cannot silently refer to a prior mapping. -/
def orderingReady (r : Requirements) (p : PlatformContract) : Bool :=
  let slot := r.scope.attempt.2.1
  let start := r.mapping.offset + slot * r.mapping.stride
  let line := p.target.cacheLineBytes.getD 1
  r.scope.installation == p.installation && r.scope.backing == r.mapping.backing &&
    slot < r.mapping.slots && r.scope.first == start / line &&
    r.scope.last == (start + r.extent - 1) / line &&
    r.scope.attempt.2.2.1 == r.mapping.generation && published r.scope r.publication &&
    r.dma.all fun plan =>
      plan.target == p.target && plan.scope.installation == p.installation &&
      p.region plan.data.mapping == some plan.data &&
      p.region plan.ring.mapping == some plan.ring && plan.ready &&
      decide (lineDisjoint plan.data r.mapping line ∧ lineDisjoint plan.ring r.mapping line)

/-- Return the first static failure. This result grants no physical release. -/
def admitPlatform (r : Requirements) (p : PlatformContract) : Option PlatformRefusal :=
  if !(profileMatches p.profile p.target && p.profile == r.family && p.target == r.target &&
      p.target.coherent && nativeAbi p.target r.registry r.descriptor &&
      Safety.carriedId r.descriptor.encoding == some p.native) then some .targetAbi
  else if !(p.capacityId == r.capacity && 0 < r.stack && r.stack ≤ p.target.stackBytes &&
      p.region r.key == some r.mapping && r.mapping.mapping == r.key &&
      r.descriptor.extent ≤ r.extent &&
      r.descriptor.alignment == r.mapping.alignment &&
      r.mapping.generation == p.installation &&
      placed p.target r.mapping r.extent (p.target.cacheLineBytes.getD 1) r.grant) then
    some .capacityPlacement
  else if !sourcesReady r p then some .sources
  else if !(r.mapping.permission == .rx && match r.path with
    | .sealed writers => writers == 0
    | .snapshot retries => p.target.atomic32 && 0 < retries) then some .pathExclusion
  else if !orderingReady r p then some .orderingDma
  else if !(decide r.previous.quiescent && r.previous.generation < p.installation) then
    some .teardownRecovery
  else if !(p.installation == r.serial && p.imageRevision == r.image &&
      p.registryRevision == r.revision) then some .evidenceIdentity
  else none

/-- Independent trials of the enabled interfaces after a finite owner prefix. -/
inductive Trial where
  /-- Clock result before operation-specific policy. -/
  | clock (d : ClockDomain) (r : Reading)
  /-- Provider result before state advancement. -/
  | draw (u : EntropyUse) (r : Draw)
  /-- Lifetime and exclusion observations. -/
  | view (l : LeaseFacts)
  /-- CPU publication. -/
  | publish (trace : List (OrderScope × OrderEvent))
  /-- Device ownership edge. -/
  | device (phase : DmaPhase) (action : DmaAction)
  /-- Recovery inquiry after an interruption. -/
  | restart (f : RevokeFence) (saved : Option Durable) (next : Nat)
  deriving DecidableEq

/-- Record complete results, including the distinction between zero and refusal. -/
inductive Observation where
  /-- Checked clock or entropy. -/
  | scalar (value : Option Nat)
  /-- View or publication decision. -/
  | access (granted : Bool)
  /-- Device transition. -/
  | device (phase : Option DmaPhase)
  /-- Recovery result or fence. -/
  | recovered (state : Option Durable)
  deriving DecidableEq

/-- A binding supplies data and output functions. The obligations below are fixed here. -/
structure EvidenceModel where
  /-- Actual observed installation. -/
  site : PlatformContract
  /-- Assessed package. -/
  package : Safety.Package
  /-- Loaded package. -/
  actual : Safety.Package
  /-- Selected build configuration and grants. -/
  requirements : Requirements
  /-- Initial receiver high-water mark. -/
  initial : Nat
  /-- Observed owner state after each event prefix. -/
  owner : List Cut → Owner
  /-- Binding outcomes at those cuts. -/
  observe : List Cut → Trial → Observation

/-- Bind the installed receiver, clock, actual package and immutable registry together. -/
def EvidenceModel.matches (e : EvidenceModel) (p : PlatformContract) : Prop :=
  e.site = p ∧ e.package = e.actual ∧ e.package.imageRevision = p.imageRevision ∧
    p.native = e.package.channel.formats.native ∧
    e.requirements.key = e.package.memory.readerRegion ∧
    e.package.slots ≤ e.requirements.mapping.slots ∧
    e.requirements.scope.attempt.2.1 < e.package.slots ∧
    32 + e.package.channel.maxInner ≤ e.requirements.extent ∧
    (∃ c, (.monitorTicks, c) ∈ e.requirements.clocks ∧
      c.source = e.package.provider ∧ c.scale = e.package.timing.clock) ∧
    admitPlatform e.requirements p = none

/-- Every enabled provider must exhibit both a successful observation and a refusal. -/
def EvidenceModel.observationsSound (e : EvidenceModel) (p : PlatformContract) : Prop :=
  (∀ d c, (d, c) ∈ e.requirements.clocks →
    p.clock d = some c ∧
    (∀ xs r, e.observe xs (.clock d r) = .scalar (sample? d c r)) ∧
    (∃ r n, e.observe [] (.clock d r) = .scalar (some n)) ∧
    (∃ r, e.observe [] (.clock d r) = .scalar none)) ∧
  (∀ u id gen, (u, id, gen) ∈ e.requirements.draws →
    p.entropy u = some (id, gen) ∧
    (∀ xs r, e.observe xs (.draw u r) = .scalar (draw? u id gen r)) ∧
    (∃ r n, e.observe [] (.draw u r) = .scalar (some n)) ∧
    (∃ r, e.observe [] (.draw u r) = .scalar none))

/-- A mapping can outsize the installed pool. Only reserved indices support reader loans. -/
def packageView (pkg : Safety.Package) (r : Requirements) (l : LeaseFacts) : Bool :=
  r.scope.attempt.2.1 < pkg.slots && stableView r.mapping l r.scope.attempt.2.1 r.extent

/-- Check every owner prefix and both outcomes of the mapping checks. -/
def EvidenceModel.custodySound (e : EvidenceModel) (p : PlatformContract) : Prop :=
  let r := e.requirements
  p.region r.key = some r.mapping ∧ e.owner [] = .idle e.initial ∧
    (∀ xs a, e.owner (xs ++ [a]) = ownerStep (e.owner xs) a) ∧
    (∀ xs l, e.observe xs (.view l) =
      .access (packageView e.package r l)) ∧
    (∀ b, ∃ l, e.observe [] (.view l) = .access b)

/-- The signed-off ordering domain and transfer plan govern all attempted transitions. -/
def EvidenceModel.orderingSound (e : EvidenceModel) (p : PlatformContract) : Prop :=
  let r := e.requirements
  r.scope.installation = p.installation ∧
    (∀ xs trace, e.observe xs (.publish trace) = .access (published r.scope trace)) ∧
    (∀ b, ∃ trace, e.observe [] (.publish trace) = .access b) ∧
    (∀ plan, r.dma = some plan →
      (∀ xs s a, e.observe xs (.device s a) = .device (dmaStep plan s a)) ∧
      e.observe [] (.device .cpuExclusive .prepare) = .device (some .prepared) ∧
      e.observe [] (.device .deviceOwned (.expose [])) = .device none)

/-- Compare every crash cut with the durable projection and require both outcomes. -/
def EvidenceModel.recoverySound (e : EvidenceModel) (p : PlatformContract) : Prop :=
  (∀ xs f d n, e.observe xs (.restart f d n) =
    .recovered (restart? p.installation (e.owner xs) f d n)) ∧
  (∃ xs f d n out, e.observe xs (.restart f d n) = .recovered (some out)) ∧
  (∃ xs f n, f.generation = p.installation ∧
    e.observe xs (.restart f none n) = .recovered none)

/-- Physical obligations are premises of the release theorem. -/
structure PlatformAssumptions (p : PlatformContract) (e : EvidenceModel) : Prop where
  /-- Exact package. -/
  configuration : profileMatches p.profile p.target = true ∧ e.matches p
  /-- Provider fidelity. -/
  observations : e.observationsSound p
  /-- Lifetime and reservation accounting. -/
  custody : e.custodySound p
  /-- Ordering and device ownership. -/
  visibility : e.orderingSound p
  /-- Fenced restart. -/
  recovery : e.recoverySound p

/-- Eligibility binds the installed package revision, mode-lock policy and platform obligations. -/
def releaseEligible (p : PlatformContract) (e : EvidenceModel)
    (request : Option Safety.Mode) : Prop :=
  e.package.imageRevision = p.imageRevision ∧
    (Safety.selectMode e.package.locked request).isSome = true ∧
    PlatformAssumptions p e

/-- Enforce mode-locked checked installation (`selectMode e.package.locked request`),
platform admission, and release eligibility. Optional `entryTick` initializes the receiver's
monotonic monitor and boundary clocks at nonzero startup epochs (default `0`). -/
def platformInstalled (p : PlatformContract) (e : EvidenceModel) (b : Safety.Boundaries)
    (request : Option Safety.Mode) (result : Safety.Receiver e.package)
    (entryTick : Nat := 0) : Prop :=
  Safety.installChecked b e.package e.actual request p.installation entryTick = .ok result ∧
    admitPlatform e.requirements p = none ∧
    releaseEligible p e request

/-- Independently requested facilities and observations for one deployment. -/
structure InstallEvidence where
  /-- Every use expected by the subject, including setup-only consumers. -/
  uses : List EntropyUse
  /-- Fallible provider samples indexed by purpose. -/
  samples : List Draw
  /-- Lock-free operations actually required by the subject. -/
  needs32 : Bool
  /-- Native double-word atomics are an independent capability. -/
  needs64 : Bool
  /-- Number of other regions sampled in the same acquisition. -/
  secondary : Nat
  /-- Initial and final version, with both readings for each other region. -/
  window : Option (Nat × Nat × List (Nat × Nat))

/-- Preserve the static refusal order and require a successful observation for every
configured use. One version must cover the entire acquired image. -/
def admitObserved (r : Requirements) (p : PlatformContract) (e : InstallEvidence) :
    Option PlatformRefusal :=
  match admitPlatform r p with
  | some issue => some issue
  | none =>
    if !(e.uses.all fun u => r.draws.any fun entry => entry.1 == u) ||
        !(r.draws.all fun (u,id,g) => e.samples.any fun s => (draw? u id g s).isSome) then
      some .sources
    else if (e.needs32 && !p.target.atomic32) || (e.needs64 && !p.target.atomic64) then
      some .pathExclusion
    else match r.path, e.window with
      | .sealed _, none => if e.secondary = 0 then none else some .pathExclusion
      | .snapshot _, some (a,b,xs) =>
        if xs.length == e.secondary && stableSnapshot a b xs then none else some .pathExclusion
      | _, _ => some .pathExclusion

end UPProtocol.Platform
