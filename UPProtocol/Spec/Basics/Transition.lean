import UPProtocol.Spec.Basics.Startup
import UPProtocol.Spec.Basics.HeapClasses

/-!
# Per-transport handles and shared startup memories

## Main definitions
`prepare`, `start`, `start?`, `Call`, `complete` and `scheduleReturn?` model the schedule-only
transition layer (never minting runtime handles). `prepareRoute` propagates full `Heap.Refusal`
diagnostics without erasure. `startAdmitted`, `startAdmitted?`, `AdmittedCall`, `completeAdmitted`
and `return?` enforce joint simultaneous backing across entered and incoming setups, startup
backing-source reconciliation, co-resident survival coverage, and startup-report emission gated
exclusively on runtime entry.

## Main theorems
`cut_progress`, `earlier_survive`, `untouched_memory`, `stale_alias` and `return_order`.
`failed_retired` and `register_fresh` establish permanent identity uniqueness.
`admitted_evidence`, `runtime_handles_admitted`, `refused_route_unchanged`,
`prepareRoute_refusal_diagnostic`, `jointLoad_perm` link heap
admission, joint physical backing, origin reconciliation and report emission to runtime entry.

## up-spec References
basics/resources/modes-and-lifetimes.adoc:444–472, `req~sdk-mode-no-setup-at-runtime~1`,
`req~sdk-mode-stale-init-setup-refusal-named~1`,
`req~sdk-mode-stale-init-setup-refusal-no-change~1`,
basics/resources/startup-memory.adoc:88–100,174–196,335–350,400–403,
`req~sdk-memory-static~2`, `req~sdk-memory-minimal-origin~1`, `req~sdk-memory-heap-origin~1`,
`req~sdk-memory-sealed-on-enter-runtime-all-failure~1`,
basics/resources/startup-capacities.adoc:291–304,553–555,589–605,678–680,
`req~sdk-memory-sealed-earlier-survive~1`, `def~sdk-memory-capacity-sufficiency~1`,
`req~sdk-memory-computed-storage-from-load~2`, `req~sdk-memory-placement-within-computation~1`,
basics/resources/startup-sealing.adoc, `req~sdk-memory-sealing-late-setup-refused~1`,
`req~sdk-memory-sealing-completes-in-time~1`,
basics/resources/heap-refusals-and-reports.adoc:121–201,351–395,514–534,592–633,657–659,
`req~sdk-heap-missing-class-refused~3`, `req~sdk-heap-undeclared-allocation-refused~1`,
`req~sdk-heap-startup-report-class~1`, `req~sdk-heap-startup-report-sources~1`,
`req~sdk-heap-startup-report-provider-policy~1`, `req~sdk-heap-startup-report-guarantee-status~3`,
`req~sdk-heap-startup-report-source-outcomes~1`, `req~sdk-heap-startup-report-provider-outcomes~1`,
basics/resources/memory-providers.adoc:95–104,440–454, `req~sdk-owned-frame-provider-selection~1`,
basics/resources/resource-guarantees.adoc:25,55–78,497–502,513–562,
`req~sdk-guarantee-setup-refusal-status~4`, `def~sdk-guarantee-refusal-record~1`,
`req~sdk-guarantee-setup-refusal-diagnostic~1`.
-/

namespace UPProtocol.Basics.Transition

open Startup

/-- Distinct static capabilities. -/
inductive Mode where
  /-- Setup operations available. -/
  | setup
  /-- Only runtime operations available. -/
  | runtime
  deriving DecidableEq

/-- A transport/setup pair backed by one shared startup memory. -/
structure Input where
  /-- Unique transport identity. -/
  transport : Nat
  /-- Unique setup identity, also distinguishing stale aliases. -/
  setup : Nat
  /-- Shared startup memory identifier. -/
  memory : Nat
  deriving DecidableEq

/-- Mode is part of the handle type. Setup handles are built via `Handle.setup`; runtime handles
are minted exclusively by `return?` on an `AdmittedCall` from `startAdmitted`
(`req~sdk-heap-missing-class-refused~3`, `req~sdk-heap-undeclared-allocation-refused~1`). -/
structure Handle (mode : Mode) where
  private mk ::
  /-- Identity carried through the transition. -/
  input : Input
  deriving DecidableEq

/-- Public constructor for a setup-mode handle only; runtime handles cannot be forged. -/
def Handle.setup (x : Input) : Handle .setup := ⟨x⟩

/-- Issued only by successful route preparation or explicit setup-only preparation. -/
structure Preparation where
  private mk ::
  /-- Exact owner of this preparation. -/
  owner : Input
  /-- The checked route, or explicit absence of routes. -/
  route : Option Heap.Route
  /-- Process for setup-only participation. -/
  process : Nat
  /-- Declared source and provider policies, including nonexcluded outcomes. -/
  sites : List Heap.SetupSite

/-- One report per transport, including when it has no runtime routes. -/
structure TransportReport where
  /-- Transport-wide setup disclosures. -/
  setup : List Heap.SetupSite
  /-- Report content for each admitted route, in inventory order. -/
  routes : List Heap.Report

/-- Explicit inventory of live setups, runtime transports, shared backing, committed loads and
emitted startup reports. -/
structure Fleet where
  /-- Distinct registered inputs, each transport appearing once. -/
  live : List Input
  /-- Successful entries, never removed. -/
  entered : List Input := []
  /-- Index into the memory state machines. -/
  memory : Nat → Memory
  /-- Prepared route identifiers indexed by setup. -/
  prepared : List (Nat × Nat) := []
  /-- Consumed, refused setups. Their identities are retired, never recycled. -/
  consumed : List Input := []
  /-- Heap route records admitted by `Heap.prepare`, indexed by the setup that prepared them. -/
  routes : List (Nat × Heap.Route) := []
  /-- Checked preparations. Schedule-only identifiers cannot supply this evidence. -/
  preparations : List Preparation := []
  /-- Persisted worst-case load commitments of entered owners (`CA-02-B01`). -/
  admittedLoads : List (Input × Load) := []
  /-- Startup reports emitted upon successful runtime entry, retained across later calls
  (`CA-02-B05`). -/
  emittedReports : List (Input × TransportReport) := []

/-- Named setup outcomes. A failed call leaves the fleet unchanged and preserves full heap refusal
diagnostics (`req~sdk-guarantee-setup-refusal-status~4`, `def~sdk-guarantee-refusal-record~1`,
`req~sdk-guarantee-setup-refusal-diagnostic~1`). -/
inductive SetupResult where
  /-- A setup or preparation was recorded. -/
  | recorded
  /-- Reused transport or setup identity. -/
  | duplicate
  /-- The handle is no longer live. -/
  | stale
  /-- Registration or preparation failed at the sealing boundary. -/
  | sealed
  /-- Setup declarations fail to account for the actual intake. -/
  | invalidSources
  /-- The submitted route failed `Heap.prepare`; route name, causes and keyed `(true, false, false)`
  diagnostics are preserved without erasure. -/
  | refused (detail : Heap.Refusal)
  deriving DecidableEq

/-- Every identity ever registered: live, entered or consumed by a failed transition. -/
def known (f : Fleet) : List Input := f.live ++ f.entered ++ f.consumed

/-- Check the memory before attempting to register either identity. Registration owns
permanent uniqueness, so a consumed failed setup number is never reissued. -/
def register (f : Fleet) (x : Input) : Fleet × SetupResult :=
  if (f.memory x.memory).phase ≠ .openMemory then (f, .sealed)
  else if (known f).any (fun y => y.transport == x.transport || y.setup == x.setup)
    then (f, .duplicate)
  else ({ f with live := x :: f.live }, .recorded)

/-- Schedule-only bare-ID preparation with a dynamic stale-handle backstop. Does not confer heap
admission; checked runtime entry requires `prepareRoute` and `startAdmitted`. -/
def prepare (f : Fleet) (h : Handle .setup) (route : Nat) : Fleet × SetupResult :=
  if h.input ∈ f.entered ∨ h.input ∉ f.live then (f, .stale)
  else if (f.memory h.input.memory).phase ≠ .openMemory then (f, .sealed)
  else if (h.input.setup, route) ∈ f.prepared ∨
      f.preparations.any (fun p => p.owner == h.input && p.route.isNone) then (f, .duplicate)
  else ({ f with prepared := (h.input.setup, route) :: f.prepared }, .recorded)

/-- Heap admission predicate for one route record. -/
def heapOk (r : Heap.Route) : Bool := (Heap.prepare r).toOption.isSome

/-- Checked route preparation evaluated against co-resident routes `coresidents`: records the
route only when `Heap.prepareIn coresidents r` admits it, preserving the full `Heap.Refusal`
(route name, causes and keyed diagnostic rows) on refusal and leaving the fleet unchanged
(`CA-02-B04`, `CA-02-B07`). -/
def prepareRouteIn (f : Fleet) (h : Handle .setup) (r : Heap.Route)
    (coresidents : List Heap.Peer) : Fleet × SetupResult :=
  let (g, res) := prepare f h r.id
  if res = .recorded then
    match Heap.prepareIn coresidents r with
    | .ok _ =>
      let cert : Preparation := ⟨h.input, some r, r.process, r.setup⟩
      ({ g with routes := (h.input.setup, r) :: g.routes,
                preparations := cert :: g.preparations }, .recorded)
    | .error ref => (f, .refused ref)
  else (g, res)

/-- Checked single-route preparation (`prepareRouteIn` with no co-residents). -/
def prepareRoute (f : Fleet) (h : Handle .setup) (r : Heap.Route) : Fleet × SetupResult :=
  prepareRouteIn f h r []

/-- Successes followed by the optional first failure. Later inputs stay with the caller. -/
structure Plan where
  /-- Ordered successful prefix. -/
  succeeded : List Input
  /-- The consumed, refused setup. -/
  failed : Option Input := none
  /-- Untaken suffix. -/
  later : List Input := []
  /-- A multi-transport call seals every touched memory. -/
  multi : Bool := true

/-- The exact inputs consumed before stopping. -/
def taken (p : Plan) : List Input := p.succeeded ++ p.failed.toList

/-- Required sealing set. A single entry leaves other live setups on shared memory alone. -/
def targets (f : Fleet) (p : Plan) : List Nat :=
  ((taken p).map (·.memory)).filter fun m =>
    p.multi || !(f.live.any fun x => x.memory == m && !(taken p).contains x)

/-- Schedule-only transition call. Cannot return `Handle .runtime` (`CA-02-B03`). -/
structure Call where
  /-- Fleet after consuming the prefix. -/
  fleet : Fleet
  /-- Memory identifiers whose sealing is owed. -/
  required : List Nat
  /-- Inputs and outcomes of this call. -/
  plan : Plan

/-- Consume the prefix, commit successes, retire the failed identity and begin every seal. -/
def start (f : Fleet) (p : Plan) : Call :=
  let ms := targets f p
  let memory := fun m => if m ∈ ms then advance (f.memory m) .startSeal else f.memory m
  ⟨{ f with
     live := f.live.filter (fun x => !(taken p).contains x),
     entered := p.succeeded ++ f.entered, consumed := p.failed.toList ++ f.consumed,
     memory }, ms, p⟩

/-- Schedule-only validation: single successful transition or a multi-call with a nonempty,
distinct consumed prefix. Produces a schedule `Call`, never runtime handles (`CA-02-B03`). -/
def start? (f : Fleet) (p : Plan) : Option Call :=
  let inputs := taken p ++ p.later
  if taken p ≠ [] ∧ inputs.Nodup ∧ (∀ i ∈ inputs, i ∈ f.live) ∧
      (p.failed.isSome ∨ p.later = []) ∧
      (p.multi ∨ (p.succeeded.length = 1 ∧ p.failed = none)) then some (start f p)
  else none

/-- Complete the cuts without waiting for callbacks or placements. -/
def complete (c : Call) : Call :=
  let memory := fun m =>
    if m ∈ c.required then advance (c.fleet.memory m) .complete else c.fleet.memory m
  { c with fleet := { c.fleet with memory } }

/-- Schedule-only return: yields plain schedule identities, never runtime handles (`CA-02-B03`). -/
def scheduleReturn? (c : Call) :
    Option (List Input × Option Input × List Input × List Input) :=
  if c.required.all (fun m => decide ((c.fleet.memory m).phase = .frozen)) then
    some (c.plan.succeeded, c.plan.failed, c.plan.later, c.fleet.live)
  else none

/-- A named request always has an actor. Only a declared allocation provider uses
the provider role. A static region bank is still a memory source. -/
def sourceActor (id : Nat) : Origin → Heap.Actor
  | .declaredProvider _ => .provider id
  | _ => .source id

/-- Every citation of a selected actor must agree on both policies and all their outcomes.
Caller-provided static storage has no request in `reliance` and needs no invented actor. -/
def disclosed (sites : List Heap.SetupSite) (src : BackingSource) : Bool :=
  let refs := sites.filter (·.actor == sourceActor src.id src.origin)
  src.origin.matchesKey src.id && !refs.isEmpty && refs.all (fun s =>
    s.acquisition == src.acquisition && s.disposition == src.disposition)

/-- Reliance starts at request admission, even for an outstanding, refused or aborted request. -/
def reliance (m : Memory) : List (Nat × Origin × Option BackingSource) :=
  m.history.map (fun r => (r.provider, r.origin, r.contract)) ++
    m.pending.map (fun r => (r.2.provider, r.2.origin, r.2.contract))

/-- Check one provider or source against its full declared policy. -/
def sourceMatches (m : Memory) (sites : List Heap.SetupSite)
    (item : Nat × Origin × Option BackingSource) : Bool :=
  item.2.2.any fun src => m.selects item.1 item.2.1 src && disclosed sites src

/-- Transport-wide reconciliation of configured contracts, handled grants and pending requests. -/
def sourcesMatch (m : Memory) (sites : List Heap.SetupSite) : Bool :=
  sites.all (fun s => match s.actor with | .source _ | .provider _ => true | _ => false) &&
    m.linked.regions.all (grantBacked m) && (reliance m).all (sourceMatches m sites)

/-- Explicitly prepare a transport without runtime routes. This decision is exclusive with
route preparation and rechecked against the current intake at entry. -/
def prepareSetupOnly (f : Fleet) (h : Handle .setup) (process : Nat)
    (sites : List Heap.SetupSite) : Fleet × SetupResult :=
  let x := h.input
  if x ∈ f.entered ∨ x ∉ f.live then (f, .stale)
  else if (f.memory x.memory).phase ≠ .openMemory then (f, .sealed)
  else if f.prepared.any (·.1 == x.setup) || f.routes.any (·.1 == x.setup) ||
      f.preparations.any (·.owner == x) then (f, .duplicate)
  else if !sourcesMatch (f.memory x.memory) sites then (f, .invalidSources)
  else ({ f with preparations := ⟨x, none, process, sites⟩ :: f.preparations }, .recorded)

/-- Persisted load commitment of an entered owner, falling back to `load y.setup` if absent. -/
def committedLoad (f : Fleet) (load : Nat → Load) (y : Input) : Load :=
  match f.admittedLoads.find? (fun entry => decide (entry.1 = y)) with
  | some (_, l) => l
  | none => load y.setup

/-- Simultaneous joint demand on memory `m` across already-entered owners and `pending` setups
(`CA-02-B01`, `def~sdk-memory-capacity-sufficiency~1`,
`req~sdk-memory-computed-storage-from-load~2`). -/
def jointLoad (f : Fleet) (load : Nat → Load) (pending : List Input) (m : Nat) : Load :=
  let existing := (f.entered.filter (·.memory == m)).map (committedLoad f load)
  let incoming := (pending.filter (·.memory == m)).map (fun x => load x.setup)
  Load.sum (existing ++ incoming)

/-- Admitted route records prepared by `setupId`. -/
def setupRoutes (f : Fleet) (setupId : Nat) : List Heap.Route :=
  (f.routes.filter (·.1 == setupId)).map (·.2)

/-- Each prepared ID and route must match exactly one checked preparation for this owner.
A route-free setup instead requires exactly one explicit route-free preparation. -/
def inventoryMatches (f : Fleet) (x : Input) : Bool :=
  let ids := (f.prepared.filter (·.1 == x.setup)).map (·.2)
  let recs := setupRoutes f x.setup
  let certs := (f.preparations.filter (·.owner == x)).map (·.route)
  decide (ids.Nodup ∧ ids = recs.map (·.id) ∧
    certs = if recs.isEmpty then [none] else recs.map some)

/-- All declarations for this transport, including setup-only dependencies. -/
def setupSites (f : Fleet) (x : Input) : List Heap.SetupSite :=
  (f.preparations.filter (·.owner == x)).flatMap (·.sites)

/-- Preserve operation inventories and owner identities across simultaneous and staggered entry. -/
def compositionRoutes (f : Fleet) (pending : List Input) : List (Input × Heap.Peer) :=
  (f.entered ++ pending).flatMap fun x =>
    (setupRoutes f x.setup).map (fun r => (x, r.peer)) ++
      (f.preparations.filter (fun p => p.owner == x && p.route.isNone)).map
        (fun p => (x, ⟨p.process, none, [], p.sites⟩))

/-- Route indices are local to a setup. Exclude only this exact instance. -/
def peersFor (comp : List (Input × Heap.Peer)) (x : Input) (r : Heap.Route) : List Heap.Peer :=
  (comp.filter fun p => p.1 != x || p.2.route != some r.id).map (·.2)

/-- Named refusal causes at checked runtime transition (`CA-02-B01`, `B02`, `B04`, `B06`, `B07`). -/
inductive TransitionError where
  /-- Plan failed schedule validation (`start?` returned `none`). -/
  | invalidPlan
  /-- A prepared route identifier lacks an admitted route record on its setup. -/
  | missingRouteRecord (setup route : Nat)
  /-- A route record failed `Heap.prepare`, preserving full named refusal and keyed diagnostics. -/
  | heapRefused (setup : Nat) (detail : Heap.Refusal)
  /-- Startup memory lacks aligned disjoint backing or capacity for joint simultaneous load. -/
  | insufficientBacking (memory : Nat) (required : Load) (budget : Nat)
  /-- Intake provenance or the transport's setup disclosures do not reconcile. -/
  | unreconciledSetupSource (setup memory : Nat) (provider : Option Nat) (routes : List Nat)
  /-- The intended route inventory is missing, ambiguous or lacks checked preparation. -/
  | unprepared (setup : Nat)
  /-- A required composition survival claim fails across co-resident routes (`CA-02-B07`). -/
  | survivalExposed (setup route process : Nat) (claim : Heap.SurvivalClaim)
      (exposed : List Heap.Exposed)
  deriving DecidableEq

/-- Name an isolated composition failure. Preserve the full diagnostic on a mixed refusal. -/
def transitionRefusal (x : Input) (r : Heap.Route) (ref : Heap.Refusal) : TransitionError :=
  match ref.issues with
  | [⟨_, _, .survival c es⟩] => .survivalExposed x.setup r.id r.process c es
  | _ => .heapRefused x.setup ref

/-- Validate each route against the current composition. Keep the keyed error on refusal. -/
def checkSetupRoutes (x : Input) (comp : List (Input × Heap.Peer)) :
    List Heap.Route → Except TransitionError (List Heap.Report)
  | [] => .ok []
  | r :: rs =>
    let peers := peersFor comp x r
    match Heap.prepareIn peers r with
    | .error ref => .error (transitionRefusal x r ref)
    | .ok w =>
      match checkSetupRoutes x comp rs with
      | .error err => .error err
      | .ok rest => .ok (Heap.startupReportIn peers r w :: rest)

/-- Name the unreconciled request, including one added since an earlier entry. -/
def sourceRefusal (f : Fleet) (x : Input) : TransitionError :=
  let m := f.memory x.memory
  let bad := (reliance m).find? fun item => !sourceMatches m (setupSites f x) item
  .unreconciledSetupSource x.setup x.memory (bad.map (·.1))
    ((f.prepared.filter (·.1 == x.setup)).map (·.2))

/-- Joint capacity, exact inventory and transport-wide source checks precede entry.
The supplied load for each setup is the simultaneous peak over all its routes. -/
def checkSetup (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) (x : Input) : Except TransitionError TransportReport :=
  let mem := f.memory x.memory
  let demand := jointLoad f load pending x.memory
  let recs := setupRoutes f x.setup
  let ids := (f.prepared.filter (·.1 == x.setup)).map (·.2)
  if !sufficient mem demand then .error (.insufficientBacking x.memory demand mem.linked.budget)
  else match ids.find? (fun id => !recs.any (·.id == id)) with
  | some id => .error (.missingRouteRecord x.setup id)
  | none =>
    match checkSetupRoutes x comp recs with
    | .error err => .error err
    | .ok reps =>
      if !inventoryMatches f x then .error (.unprepared x.setup)
      else if !sourcesMatch mem (setupSites f x) then .error (sourceRefusal f x)
      else .ok ⟨setupSites f x, reps⟩

/-- Collect one transport report for each successful input, in order. -/
def checkSetups (f : Fleet) (load : Nat → Load) (pending : List Input)
    (comp : List (Input × Heap.Peer)) :
    List Input → Except TransitionError (List (Input × TransportReport))
  | [] => .ok []
  | x :: xs =>
    match checkSetup f load pending comp x with
    | .error err => .error err
    | .ok rep =>
      match checkSetups f load pending comp xs with
      | .error err => .error err
      | .ok rest => .ok ((x, rep) :: rest)

/-- Recheck all earlier claims without re-emitting prior reports or changing load commitments. -/
def checkEnteredSurvival (f : Fleet) (comp : List (Input × Heap.Peer)) :
    List Input → Except TransitionError Unit
  | [] => .ok ()
  | x :: xs =>
    if !inventoryMatches f x then .error (.unprepared x.setup)
    else if !sourcesMatch (f.memory x.memory) (setupSites f x) then .error (sourceRefusal f x)
    else match checkSetupRoutes x comp (setupRoutes f x.setup) with
    | .error err => .error err
    | .ok _ => checkEnteredSurvival f comp xs

/-- Validate the successful prefix and every previously entered owner's required claims. -/
def checkPlan (f : Fleet) (load : Nat → Load) (p : Plan) :
    Except TransitionError (List (Input × TransportReport)) :=
  let comp := compositionRoutes f p.succeeded
  match checkSetups f load p.succeeded comp p.succeeded with
  | .error err => .error err
  | .ok reps =>
    match checkEnteredSurvival f comp f.entered with
    | .error err => .error err
    | .ok () => .ok reps

/-- Composed admission predicate for one setup `x` within `pending` (for single-setup queries pass
`pending := [x]`): prepared route records exist and pass `Heap.prepare`, startup backing sources
reconcile with the transport, co-resident survival claims hold, and usable backing on
`x.memory` covers `jointLoad f load pending x.memory` (`CA-02-B01`, `B02`, `B06`, `B07`). -/
def admissible (f : Fleet) (load : Nat → Load) (x : Input) (pending : List Input := [x]) : Bool :=
  (checkSetup f load pending (compositionRoutes f pending) x).toOption.isSome

/-- Checked transition call minted exclusively by `startAdmitted`. Preserves admission evidence,
committed loads and emitted startup reports across `completeAdmitted` and `return?`
(`CA-02-B03`, `CA-02-B05`). -/
structure AdmittedCall where
  private mk ::
  /-- Underlying schedule call, with committed loads and emitted reports recorded on `fleet`. -/
  call : Call
  /-- Pre-call fleet witnessing admission. -/
  before : Fleet
  /-- Declared simultaneous aggregate per setup, covering all its routes in this layout. -/
  load : Nat → Load
  /-- Startup reports emitted for exactly the entered transports in `call.plan.succeeded`. -/
  reports : List (Input × TransportReport)
  /-- Schedule acceptance witness. -/
  started : (start? before call.plan).isSome = true
  /-- Full joint admission witness. -/
  admitted : checkPlan before load call.plan = .ok reports

/-- Checked runtime transition entry point: validates schedule, joint simultaneous physical backing,
heap admission, setup-source reconciliation and co-resident survival; persists admitted loads and
emitted startup reports on success, or returns a named `TransitionError` with zero state change
(`CA-02-B01`–`CA-02-B07`). -/
def startAdmitted (f : Fleet) (load : Nat → Load) (p : Plan) :
    Except TransitionError AdmittedCall :=
  match hStart : start? f p with
  | none => .error .invalidPlan
  | some _ =>
    match hChk : checkPlan f load p with
    | .error err => .error err
    | .ok reps =>
      let base := start f p
      let newLoads := p.succeeded.map fun x => (x, load x.setup)
      let fleet' := { base.fleet with
        admittedLoads := newLoads ++ f.admittedLoads
        emittedReports := reps ++ f.emittedReports }
      .ok ⟨{ base with fleet := fleet' }, f, load, reps,
           congrArg Option.isSome hStart, hChk⟩

/-- Lossy convenience projection. Use `startAdmitted` for named diagnostics. -/
def startAdmitted? (f : Fleet) (load : Nat → Load) (p : Plan) : Option AdmittedCall :=
  (startAdmitted f load p).toOption

/-- Complete required sealing cuts on an admitted call while preserving all admission evidence
and emitted startup reports. -/
def completeAdmitted (c : AdmittedCall) : AdmittedCall :=
  ⟨complete c.call, c.before, c.load, c.reports, c.started, c.admitted⟩

/-- Result of a completed checked runtime transition: admitted runtime handles paired with their
emitted startup reports, optional failed setup, untaken suffix and all still-live setups. -/
structure AdmittedReturn where
  /-- Admitted runtime handles minted solely from `plan.succeeded`. -/
  handles : List (Handle .runtime)
  /-- Emitted startup reports for exactly `plan.succeeded` (`CA-02-B05`). -/
  reports : List (Input × TransportReport)
  /-- Consumed failed setup, if any (receives neither handle nor report). -/
  failed : Option Input
  /-- Untaken suffix (receives neither handle nor report). -/
  later : List Input
  /-- All still-live setups after this call. -/
  live : List Input

/-- Return checked runtime handles and emitted startup reports once every required sealing cut has
completed (`CA-02-B03`, `CA-02-B05`). Only an `AdmittedCall` can mint `Handle .runtime`. -/
def return? (c : AdmittedCall) : Option AdmittedReturn :=
  if c.call.required.all (fun m => decide ((c.call.fleet.memory m).phase = .frozen)) then
    some ⟨c.call.plan.succeeded.map (fun x => ⟨x⟩), c.reports, c.call.plan.failed,
          c.call.plan.later, c.call.fleet.live⟩
  else none

end UPProtocol.Basics.Transition
