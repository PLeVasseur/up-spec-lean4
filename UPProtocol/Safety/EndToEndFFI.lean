import UPProtocol.Safety.AssumptionsOfUse
import UPProtocol.Safety.ProtectedTopic

/-!
# Freedom from interference for a dedicated ASIL B serialized topic

* safety/profiles/up-rust-asil-b/asil-path-and-packages.adoc — req~ssr-element-configurations~1
* safety/elements/up-rust/assumptions-of-use/target-and-toolchain.adoc —
  aou~seooc-assurance-scope-required~1, aou~seooc-route-timing-bound-required~1
* safety/elements/up-rust/assumptions-of-use/supervision-and-isolation.adoc —
  aou~seooc-process-memory-protection~1, aou~seooc-asil-qm-coexistence-verified~1
* safety/elements/up-rust/assumptions-of-use/application-reactions-and-platforms.adoc —
  aou~seooc-peer-rates~1, aou~seooc-peer-progress-detection~1
* safety/elements/up-rust/assumptions-of-use/timing-budgets-and-fit.adoc —
  aou~seooc-deployment-within-timing-package~1, aou~seooc-timing-bounds-fit-ftti~1
* safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc — req~ssr-peer-fault-model~1
* safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc —
  req~ssr-bound-work-peer-independent~1
* safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc —
  req~ssr-exhaustion-genuine~1, req~ssr-throughput-claim-refused-element~1

The ASIL channel has one sender, no access from other ports, continuous replay
state, independent service and a dedicated slot table. Each proved prefix may
contain arbitrary QM commands, frame attempts by excluded peers, and covered
faults or replays on the protected path. The prefix length is unbounded across
executions. A service deadline depends on a real scheduling guarantee.
-/

namespace UPProtocol.Safety.EndToEndFFI

open StrictMode AssumptionsOfUse PendingCleanup ProtectedTopic

/-- Package bounds in ticks. Fixed work covers bounded header parsing and slot operations. -/
structure Execution where
  dispatchBound : Nat
  fixed : Nat
  perByte : Nat
  deriving DecidableEq

/-- One channel and its certified resource, binary and scheduling configuration. -/
structure Deployment where
  setup : Setup
  route : Route
  binary : Binary
  channel : Channel
  timing : Timing
  publicationBound : Nat
  execution : Execution
  protectedResources : List Need
  cleanupPaths : List Footprint
  deriving DecidableEq

/-- Only the strict, locked subset is selected for this composition. -/
def installed (d : Deployment) (events : List Event) : Bool :=
  decide (selectMode d.setup.strictBuild d.setup.requested = some .locked ∧
    run d.setup .init events = some .running ∧ d.route ∈ d.setup.routes ∧
    d.route.required = .asilB ∧ releaseGate d.binary = true ∧
    fits d.timing d.publicationBound = true ∧
    servicesReady d.protectedResources d.cleanupPaths = true ∧
    d.execution.dispatchBound + d.execution.fixed +
      d.channel.maxBytes * d.execution.perByte ≤ d.timing.routeBudget)

/-- The operational state kept after startup. Runtime never consults policy. -/
structure Receiver (n : Nat) where
  memory : Memory n
  history : History

/-- A successful receive both advances replay state and transfers the checked payload. -/
def receive {n : Nat} (c : Channel) (r : Receiver n) (i : Fin n) (p : Port) (f : Frame) :
    Option (Receiver n) :=
  if (r.memory .asilB i).occupancy = .free ∧ judge c r.history p f = .accepted then
    some ⟨applyRequest .asilB r.memory (.take .asilB i f.body.payload), advance c r.history p f⟩
  else none

/-- The received bytes reside in exactly the selected free ASIL slot. -/
theorem delivery {n : Nat} (c : Channel) (r after : Receiver n) (i : Fin n)
    (p : Port) (f : Frame) (original : Body) (coverage : CoveredFault original p f)
    (ok : receive c r i p f = some after) :
    p = .dedicated ∧ (after.memory .asilB i).occupancy = .held original.payload ∧
    (∀ k, k ≠ i → after.memory .asilB k = r.memory .asilB k) ∧
    (∀ traffic, judge c (observe c after.history traffic) p f ≠ .accepted) := by
  simp [receive] at ok
  obtain ⟨⟨free, accepted⟩, rfl⟩ := ok
  have same := integrity c r.history p f original coverage accepted
  refine ⟨(accepted_checks _ _ _ _ accepted).dedicated, ?_, ?_, ?_⟩
  · simp [applyRequest, update, acquire, free, same]
  · intro k different
    exact other_slot r.memory .asilB .asilB i k (fun s => acquire s f.body.payload) different
  · intro traffic
    exact replay_rejected c r.history p f traffic accepted

/-- A QM memory request can accompany any attempted ingress. Neither grants authority. -/
structure Interference (n : Nat) where
  request : Request n
  index : Fin n
  port : Port
  frame : Frame
  sent : Body
  deriving DecidableEq

/-- The fault classes exclude genuine new data from the intended sender.
The sent body is a proof witness and is never passed to the receiver. -/
def Disturbance {n : Nat} (h : History) (a : Interference n) : Prop :=
  CoveredFault a.sent a.port a.frame ∧
    (a.port ≠ .dedicated ∨ a.frame.body ≠ a.sent ∨
     a.frame.stored ≠ crc (covered a.sent) ∨ fresh h a.frame.body.counter = false)

/-- Even a free slot cannot be claimed by one of the covered disturbances. -/
theorem disturbance_refused {n : Nat} (c : Channel) (r : Receiver n) (a : Interference n)
    (bad : Disturbance r.history a) : receive c r a.index a.port a.frame = none := by
  have blocked : judge c r.history a.port a.frame ≠ .accepted := by
    intro ok
    have checks := accepted_checks _ _ _ _ ok
    have same := integrity _ _ _ _ _ bad.1 ok
    rcases bad.2 with outside | altered | wrongTag | replay
    · exact outside checks.dedicated
    · exact altered same
    · exact wrongTag (checks.checksum.trans (congrArg (fun b => crc (covered b)) same))
    · exact Bool.false_ne_true (replay.symm.trans checks.newer)
  simp [receive, blocked]

/-- Audit the prefix, returning none if even one attempted delivery succeeds.
On refusal, only the effects of the preceding QM operation remain. -/
def auditPrefix {n : Nat} (c : Channel) (r : Receiver n) :
    List (Interference n) → Option (Receiver n)
  | [] => some r
  | a :: rest =>
    let next := { r with memory := applyRequest .qm r.memory a.request }
    match receive c next a.index a.port a.frame with
    | some _ => none
    | none => auditPrefix c next rest

/-- Arbitrary interference preserves the complete ASIL view and every credit balance. -/
theorem prefix_isolated {n : Nat} (c : Channel) (r : Receiver n) (xs : List (Interference n))
    (balanced : Conserves r.memory) (bad : ∀ a ∈ xs, Disturbance r.history a) :
    ∃ after, auditPrefix c r xs = some after ∧ after.history = r.history ∧
      after.memory .asilB = r.memory .asilB ∧ Conserves after.memory := by
  induction xs generalizing r with
  | nil => exact ⟨r, rfl, rfl, rfl, balanced⟩
  | cons a rest ih =>
    let next := { r with memory := applyRequest .qm r.memory a.request }
    have refused := disturbance_refused c next a (bad a (by simp))
    have balance : Conserves next.memory := request_conserves _ _ _ balanced
    obtain ⟨after, done, history, preserved, valid⟩ :=
      ih next balance (fun x hx => bad x (List.mem_cons_of_mem _ hx))
    have unchanged : next.memory .asilB = r.memory .asilB :=
      other_partition r.memory .qm .asilB a.request (by decide)
    refine ⟨after, ?_, history, preserved.trans unchanged, valid⟩
    simp only [auditPrefix, next] at refused ⊢
    rw [refused]
    exact done

-- SPEC-GAP [L05-GAP-06]: Assume reserved dispatch and private ingress capacity, excluding shared-route starvation.
/-- Charge per-byte work only for a frame within the sealed payload envelope.
The platform supplies constant-time access to the outer length before reading bytes. -/
def responseTime (d : Deployment) (dispatch : Nat) (f : Frame) : Nat :=
  let bytes := if f.body.payload.length ≤ d.channel.maxBytes then f.body.payload.length else 0
  dispatch + d.execution.fixed + bytes * d.execution.perByte

/-- With reserved dispatch, neither oversize traffic nor QM backlog extends one operation. -/
theorem response_bounded (d : Deployment) (events : List Event) (dispatch : Nat) (f : Frame)
    (boot : installed d events = true) (service : dispatch ≤ d.execution.dispatchBound) :
    responseTime d dispatch f ≤ d.timing.faultTolerantTimeInterval := by
  simp only [installed, decide_eq_true_eq, fits] at boot
  obtain ⟨_, _, _, _, _, timing, _, budget⟩ := boot
  obtain ⟨_, _, _, _, _, _, within⟩ := timing
  have size : (if f.body.payload.length ≤ d.channel.maxBytes then f.body.payload.length else 0)
      ≤ d.channel.maxBytes := by split <;> omega
  have work := Nat.mul_le_mul_right d.execution.perByte size
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right service _) work)
    (Nat.le_trans budget within)

/-- A successful operation stores the sent payload, closes its counter and supports
a single credit restoration upon physical completion. -/
def Progress {n : Nat} (c : Channel) (before after : Receiver n) (i : Fin n)
    (p : Port) (f : Frame) (original : Body) : Prop :=
    ∃ result, receive c after i p f = some result ∧
      (result.memory .asilB i).occupancy = .held original.payload ∧
      (∀ traffic, judge c (observe c result.history traffic) p f ≠ .accepted) ∧
      (∀ o, cleanup (result.memory .asilB i) (returnPath o (result.memory .asilB i).issued) =
        some ⟨.free, (before.memory .asilB i).issued + 1, (before.memory .asilB i).completed + 1⟩)

/-- A new valid sample still has its reserved credit after interference.
Actual completion of its subsequent return restores that credit exactly once. -/
theorem useful_progress {n : Nat} (c : Channel) (before after : Receiver n) (i : Fin n)
    (p : Port) (f : Frame) (original : Body) (coverage : CoveredFault original p f)
    (free : (before.memory .asilB i).occupancy = .free)
    (same : after.memory .asilB = before.memory .asilB)
    (history : after.history = before.history)
    (accepted : judge c before.history p f = .accepted) :
    Progress c before after i p f original := by
  have free' : (after.memory .asilB i).occupancy = .free := by rw [same, free]
  have accepted' : judge c after.history p f = .accepted := by rw [history, accepted]
  let result : Receiver n :=
    ⟨applyRequest .asilB after.memory (.take .asilB i f.body.payload), advance c after.history p f⟩
  have delivered : receive c after i p f = some result := by simp [receive, free', accepted', result]
  obtain ⟨_, held, _, once⟩ := delivery c after result i p f original coverage delivered
  refine ⟨result, delivered, held, once, ?_⟩
  intro o
  simp only [result, applyRequest, update, same, acquire, free]
  simpa using (complete_once o f.body.payload ((before.memory .asilB i).issued + 1)
    (before.memory .asilB i).completed).1

/-- Observable guarantees of one protected service opportunity after arbitrary interference. -/
structure Guarantee {n : Nat} (d : Deployment) (r : Receiver n) (xs : List (Interference n))
    (i : Fin n) (p : Port) (f : Frame) (original : Body) (dispatch : Nat) (s : Service)
    (band : Bool) : Prop where
  admitted : admit .locked d.setup.evidence d.route = some .asilB
  transitioned : clear .locked d.setup.evidence .transition = true
  guarded : buildGuard true d.binary = true
  isolatedPaths : ∀ path ∈ d.cleanupPaths, ∀ need ∈ d.protectedResources,
    need.resource ∉ path.held ∧ need.resource ∉ path.occupied
  bounded : responseTime d dispatch f ≤ d.timing.faultTolerantTimeInterval
  detectsSilence : missed d.timing (checkGap d.timing s) band = true
  reacts : completion d.timing s ≤ d.timing.faultTolerantTimeInterval
  protectedPrefix : ∃ after, auditPrefix d.channel r xs = some after ∧
    after.history = r.history ∧ after.memory .asilB = r.memory .asilB ∧ Conserves after.memory ∧
    (∀ result, receive d.channel after i p f = some result →
      p = .dedicated ∧ (result.memory .asilB i).occupancy = .held original.payload ∧
      (∀ k, k ≠ i → result.memory .asilB k = r.memory .asilB k) ∧
      (∀ traffic, judge d.channel (observe d.channel result.history traffic) p f ≠ .accepted)) ∧
    ((r.memory .asilB i).occupancy = .free → judge d.channel r.history p f = .accepted →
      Progress d.channel r after i p f original)

/-- End-to-end FFI for every covered prefix and candidate sample.
The timing claims are bounded service and reaction to true silence. Data delivery
additionally needs a valid new sample and genuine capacity at the selected index. -/
theorem freedom_from_interference {n : Nat} (d : Deployment) (events : List Event)
    (r : Receiver n) (xs : List (Interference n)) (i : Fin n)
    (p : Port) (f : Frame) (original : Body) (dispatch : Nat) (s : Service) (band : Bool)
    (boot : installed d events = true)
    (balanced : Conserves r.memory) (bad : ∀ a ∈ xs, Disturbance r.history a)
    (coverage : CoveredFault original p f)
    (reserved : dispatch ≤ d.execution.dispatchBound)
    (supervised : scheduled d.timing d.publicationBound s = true) :
    Guarantee d r xs i p f original dispatch s band := by
  have deadline := response_bounded d events dispatch f boot reserved
  simp only [installed, decide_eq_true_eq] at boot
  obtain ⟨locked, running, member, required, released, timing, paths, _⟩ := boot
  obtain ⟨admitted, _, _, transition⟩ :=
    running_admission d.setup events .locked d.route running locked member required
  obtain ⟨alarm, reacted⟩ := silence_progress d.timing s d.publicationBound band timing supervised
  obtain ⟨after, done, history, same, conserved⟩ := prefix_isolated d.channel r xs balanced bad
  refine ⟨admitted, transition, (released_reviewed _ released).1, ?_, deadline, alarm, reacted,
    after, done, history, same, conserved, ?_, ?_⟩
  · intro path hp need hn
    have paths := (Bool.and_eq_true _ _).mp paths |>.2
    exact protected_paths _ _ need.operation need.resource (List.all_eq_true.mp paths path hp) hn
  · intro result ok
    obtain ⟨port, value, other, replay⟩ := delivery _ _ _ _ _ _ _ coverage ok
    exact ⟨port, value, fun k hk => (other k hk).trans (congrFun same k), replay⟩
  · intro free accepted
    exact useful_progress _ _ _ _ _ _ _ coverage free same history accepted

/-- A locked, reviewed, single-sender deployment with separate dispatch resources. -/
def exampleDeployment : Deployment :=
  ⟨exampleSetup, exampleRoute, exampleBinary, exampleChannel, exampleTiming, 10,
    ⟨10, 12, 3⟩, [⟨.receive, 1⟩, ⟨.deadline, 2⟩],
    [⟨.element, 6, [3], [4]⟩, ⟨.binding, 7, [5], [8]⟩]⟩

/-- An initially empty table remembers the previously delivered counter. -/
def initial : Receiver 1 := ⟨exampleMemory, some 4⟩

/-- An attempted cross-partition write plus consistent, wrong data on the QM port. -/
def outsider : Interference 1 :=
  ⟨.take .asilB 0 [99], 0, .qm, sealExample wrongData, exampleBody⟩

/-- Replay of the previous counter while a QM request consumes its own slot. -/
def replay : Interference 1 :=
  let old := { exampleBody with counter := 4 }
  ⟨.take .qm 0 [99], 0, .dedicated, sealExample old, old⟩

/-- A running example checks both the interference prefix and the intended receive. -/
def trial : Option (Receiver 1) := do
  let after ← auditPrefix exampleChannel initial [outsider, replay]
  receive exampleChannel after 0 .dedicated exampleFrame

/-- Concrete instantiation of every FFI hypothesis, including a nonempty adversarial prefix. -/
theorem example_guarantee :
    Guarantee exampleDeployment initial [outsider, replay] 0 .dedicated exampleFrame exampleBody
      10 exampleService false := by
  apply freedom_from_interference _ startup
  · decide
  · intro _ _
    exact empty_balanced
  · intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨.inl (by decide), .inl (by decide)⟩
    · exact ⟨.inr (.inl rfl), .inr (.inr (.inr (by decide)))⟩
  · exact .inr (.inl rfl)
  · decide
  · decide

#guard installed exampleDeployment startup
#guard !installed { exampleDeployment with binary := { exampleBinary with abortOnPanic := false } } startup
#guard !installed { exampleDeployment with cleanupPaths :=
    [⟨.element, 6, [], []⟩, ⟨.binding, 7, [], [1]⟩] } startup
#guard !installed { exampleDeployment with execution := ⟨1100, 12, 3⟩ } startup
#guard !installed exampleDeployment [.configure, .start]
#guard (trial.map fun r => (r.memory .asilB 0).occupancy) = some (.held [1, 2, 3])
#guard (trial.map fun r => (r.memory .qm 0).occupancy) = some (.held [99])
#guard (trial.bind fun r => receive exampleChannel r 0 .dedicated exampleFrame).isNone
#guard (receive exampleChannel { initial with history := some 5 } 0 .dedicated exampleFrame).isNone
#guard (receive exampleChannel initial 0 .dedicated { exampleFrame with body := wrongData }).isNone
#guard (auditPrefix exampleChannel initial [{ outsider with port := .dedicated }]).isNone
#guard responseTime exampleDeployment 10 exampleFrame = 31

end UPProtocol.Safety.EndToEndFFI
