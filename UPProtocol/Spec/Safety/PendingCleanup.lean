import UPProtocol.Spec.Safety.Isolation

/-!
# Deferred ownership and physical completion

## Main definitions
`Token`, `stepCell`, `updatePool`, `service` and `runPool`.

## Main theorems
See `Thm.Safety.PendingCleanup` for conservation and conditional completion.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/ownership-passing-and-no-replay.adoc
  `req~ssr-charge-restored-on-completion~1`, `req~ssr-charge-restored-at-most-once-element~1`
* safety/requirements/up-rust/up-l1/runtime/destruction-outcomes-and-external-code.adoc
  `req~ssr-no-early-reuse-on-stall~1`, `req~ssr-forgotten-value-charged~1`,
  `req~ssr-destruction-on-route-path~2`, `req~ssr-destruction-on-later-route-op~2`,
  `req~ssr-destruction-inline-permitted~2`
* safety/requirements/up-rust/up-l1/runtime/lease-drops.adoc
  `req~ssr-allocating-drop-ends-value~3`, `req~ssr-allocating-drop-route-path~2`
* safety/requirements/up-rust/up-l1/peers/faulty-peer-model.adoc
  `req~ssr-peer-failure-no-shared-work-release~1`,
  `req~ssr-peer-restart-no-shared-work-release~1`
* safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc
  `req~ssr-service-autonomous~1`, `req~ssr-cleanup-wait-scoped~2`,
  `req~ssr-cleanup-wait-named-dependency-only-element~1`
* safety/requirements/up-rust/up-l1/runtime/deferred-release-admission.adoc
  `req~ssr-release-service-dispatch-per-value~1`,
  `req~ssr-nonwaiting-release-service-starts-autonomously~1`,
  `req~ssr-nonwaiting-release-service-destroys~3`,
  `req~ssr-nonwaiting-drop-ineligible-context-handoff~2`
* safety/requirements/up-rust/up-l2/execution/pending-cleanup-isolation.adoc
  `req~ssr-async-unisolatable-refused~3`, `req~ssr-async-unisolatable-refused-layer~4`
-/

namespace UPProtocol.Safety

/-- The physical pool identity is fixed for a deployed receiver. -/
structure PoolId where
  /-- Physical domain. -/
  partition : Nat
  /-- Endpoint and pool key. -/
  route : Nat
  /-- Instance generation. -/
  instanceId : Nat
  /-- Setup-fixed release policy: the (owner, slot, dependency) waits it names. -/
  approved : List (Owner × Nat × Nat) := []
  deriving DecidableEq

/-- The waits a dependency graph approves: a release path of an owner and slot that waits for a
named dependency (`req~ssr-cleanup-wait-named-dependency-only-element~1`). -/
def approvedWaits (g : Graph) : List (Owner × Nat × Nat) :=
  g.paths.filterMap fun p => match p.operation, p.waitsFor with
    | .release o, some d => if d ∈ g.named then some (o, p.index, d) else none
    | _, _ => none

/-- A labelled external wait observed for one executing cleanup: the owner, the slot,
the dependency waited for and whether its policy is finite or unbounded. -/
structure WaitLabel where
  /-- Release owner. -/
  owner : Owner
  /-- Physical slot. -/
  index : Nat
  /-- Dependency waited for. -/
  dependency : Nat
  /-- The policy bounds the wait by a finite deadline. -/
  finite : Bool
  deriving DecidableEq

/-- Bind a physical return to one slot, owner and nonwrapping tenure. -/
structure Token where
  /-- Originating pool. -/
  pool : PoolId
  /-- Acquired physical slot. -/
  index : Nat
  /-- Return service fixed at acquisition. -/
  owner : Owner
  /-- Logical tenure. -/
  generation : Nat
  deriving DecidableEq

/-- Every state other than free keeps the physical charge. -/
inductive Stage where
  /-- Credit available. -/
  | free
  /-- Acquired and retained. -/
  | held
  /-- Submitted to release service. -/
  | pending
  /-- Dispatched once. -/
  | executing
  /-- Owner lost without return. -/
  | forgotten
  /-- Destruction failed. -/
  | failed
  deriving DecidableEq

/-- A slot is its own reserved return record. Both logical layers observe one charge. -/
structure Cell where
  /-- Ownership phase. -/
  stage : Stage := .free
  /-- Service authority. -/
  owner : Owner := .element
  /-- Retained serialized value. -/
  bytes : List UInt8 := []
  /-- Acquisition count. -/
  issued : Nat := 0
  /-- Physical returns. -/
  physical : Nat := 0
  /-- Binding observations. -/
  bindingCredits : Nat := 0
  /-- Element observations. -/
  elementCredits : Nat := 0
  /-- Explicit contract failures: observed waits that no setup policy approves. -/
  contractFailures : Nat := 0
  deriving DecidableEq

/-- Reconstruct the acquisition token from the current table entry. -/
def token (id : PoolId) (index : Nat) (c : Cell) : Token :=
  ⟨id, index, c.owner, c.issued⟩

/-- A physical return is an external observation, distinct from mere dispatch. -/
inductive Outcome where
  /-- Physical completion. -/
  | returned
  /-- External wait that identifies no dependency; never an approved wait. -/
  | blocked
  /-- External wait labelled with its owner, slot, dependency and policy. -/
  | waits (label : WaitLabel)
  /-- Incomplete chain. -/
  | incomplete
  /-- Destruction failure. -/
  | panic
  /-- Recursive attempt. -/
  | reentry
  deriving DecidableEq

/-- Internal dispatch accepts pending slots only. All external operations carry provenance. -/
inductive Command where
  /-- Reserve a free cell. -/
  | acquire (owner : Owner) (bytes : List UInt8)
  /-- Transfer to service. -/
  | submit (proof : Token)
  /-- Lose owner without releasing. -/
  | forget (proof : Token)
  /-- Select for autonomous work. -/
  | dispatch
  /-- Physical observation with tenure. -/
  | confirm (proof : Token) (outcome : Outcome)

/-- Fixed outcomes distinguish pressure, replay and incomplete or failed completion. -/
inductive Status where
  /-- Operation succeeded. -/
  | accepted
  /-- Credit unavailable. -/
  | exhausted
  /-- Unauthorized or out of sequence. -/
  | rejected
  /-- Still outstanding. -/
  | waiting
  /-- Terminal fault with charge retained. -/
  | failed
  /-- Exactly one physical credit returned. -/
  | restored
  deriving DecidableEq

/-- Only a matched, normally returning destruction restores either layer's credit. -/
def finish (c : Cell) : Outcome → Cell × Status
  | .returned =>
    ({ c with stage := .free, bytes := [], physical := c.physical + 1,
              bindingCredits := c.bindingCredits + 1, elementCredits := c.elementCredits + 1 },
      .restored)
  | .blocked | .incomplete | .waits _ => (c, .waiting)
  | .panic => ({ c with stage := .failed }, .failed)
  | .reentry => (c, .rejected)

/-- A wait is admissible exactly when it is labelled for this cell's owner and slot and the
setup policy names its dependency. -/
def approvedWait (id : PoolId) (index : Nat) (c : Cell) : Outcome → Bool
  | .waits l => l.owner == c.owner && l.index == index &&
      id.approved.contains (l.owner, l.index, l.dependency)
  | _ => false

/-- An external wait outside the approved relation (including an unlabelled one). -/
def unapprovedWait (id : PoolId) (index : Nat) (c : Cell) : Outcome → Bool
  | .blocked => true
  | .waits l => !approvedWait id index c (.waits l)
  | _ => false

/-- One bounded slot operation. Rejected and blocked actions retain the payload. An unapproved
wait is recorded as an explicit contract failure; the charge is kept. -/
def stepCell (id : PoolId) (index : Nat) (c : Cell) (cmd : Command) : Cell × Status :=
  match cmd with
  | .acquire owner bytes =>
    if c.stage = .free then
      ({ c with stage := .held, owner, bytes, issued := c.issued + 1 }, .accepted)
    else (c, .exhausted)
  | .submit t =>
    if c.stage = .held ∧ token id index c = t then ({ c with stage := .pending }, .accepted)
    else (c, .rejected)
  | .forget t =>
    if c.stage = .held ∧ token id index c = t then ({ c with stage := .forgotten }, .accepted)
    else (c, .rejected)
  | .dispatch =>
    if c.stage = .pending then ({ c with stage := .executing }, .accepted)
    else (c, .rejected)
  | .confirm t outcome =>
    if c.stage = .executing ∧ token id index c = t then
      if unapprovedWait id index c outcome then
        ({ c with contractFailures := c.contractFailures + 1 }, .failed)
      else finish c outcome
    else (c, .rejected)

/-- A finite prefix of this table models the setup-reserved cells. -/
abbrev Pool := Nat → Cell

/-- Reject an out-of-range request without touching memory. -/
def updatePool (id : PoolId) (capacity : Nat) (pool : Pool) (idx : Nat)
    (cmd : Command) : Pool × Status :=
  if idx < capacity then
    let result := stepCell id idx (pool idx) cmd
    (fun j => if j = idx then result.1 else pool j, result.2)
  else (pool, .rejected)

/-- Autonomous service opportunity with no application action or new acquisition. -/
def service (id : PoolId) (capacity : Nat) (pool : Pool) (idx : Nat) : Pool :=
  (updatePool id capacity pool idx .dispatch).1

/-- Physical accounting shared between binding and element views. -/
def balanced (c : Cell) : Prop :=
  c.issued = c.physical + (if c.stage = .free then 0 else 1) ∧
    c.bindingCredits = c.physical ∧ c.elementCredits = c.physical

/-- Route trace interleaving acquisitions, refusals, dispatches and physical confirmations. -/
def runPool (id : PoolId) (capacity : Nat) (pool : Pool) (xs : List (Nat × Command)) : Pool :=
  xs.foldl (fun p e => (updatePool id capacity p e.1 e.2).1) pool

/-- This deferred-only profile offers no deadline, recovery time or sustained rate. -/
def supportedRelease (deadline recovery throughput : Option Nat) : Bool :=
  deadline.isNone && recovery.isNone && throughput.isNone

/-- Peer-failure transition kind sharing work with a route whose heap class is `none`
(`req~ssr-peer-failure-no-shared-work-release~1`,
`req~ssr-peer-restart-no-shared-work-release~1`). -/
inductive PeerFailureKind where
  /-- Shared peer-death handling. -/
  | peerDeath
  /-- Shared peer-restart handling. -/
  | peerRestart
  deriving DecidableEq, Repr

/-- Execution context of a serialized-route value ending or lease drop
(`req~ssr-destruction-on-route-path~2`, `req~ssr-destruction-on-later-route-op~2`,
`req~ssr-allocating-drop-route-path~2`, `req~ssr-destruction-inline-permitted~2`,
`req~ssr-nonwaiting-drop-ineligible-context-handoff~2`). -/
inductive ExecContext where
  /-- Eligible runtime context sharing no native or heap-class-`none` peer-failure work. -/
  | eligible
  /-- Native operation work. -/
  | nativeWork
  /-- Work caused by a native operation. -/
  | nativeCaused
  /-- Work shared by a native route. -/
  | nativeShared
  /-- Peer-death or peer-restart work shared by a route whose heap class is `none`. -/
  | peerFailureSharedHeapNone (kind : PeerFailureKind)
  deriving DecidableEq, Repr

/-- Cause making destruction of a still-live owned value due. -/
inductive DestructionCause where
  /-- Lease drop relinquishing caller ownership. -/
  | leaseDrop
  /-- Non-drop transition (discard, expiry, or peer-death/peer-restart transition). -/
  | nonDropTransition
  deriving DecidableEq, Repr

/-- Serialized-route ending branch chosen for a value ending or lease drop
(`req~ssr-destruction-on-route-path~2`, `req~ssr-destruction-on-later-route-op~2`,
`req~ssr-allocating-drop-ends-value~3`, `req~ssr-allocating-drop-route-path~2`,
`req~ssr-destruction-inline-permitted~2`,
`req~ssr-nonwaiting-drop-ineligible-context-handoff~2`). -/
inductive EndingPathChoice where
  /-- Release branch A: inline on the ending or drop path (eligible context only). -/
  | inlinePath
  /-- Release branch B: deferred to an independent later eligible operation of the same route
  (waiting-tolerant route in an excluded context). -/
  | laterSameRouteOp
  /-- Release branch C: lock-free handoff to the route's autonomous release service
  (non-waiting route for a possibly waiting release or an excluded context). -/
  | releaseService
  deriving DecidableEq, Repr

/-- A serialized ending declaration excludes all three native work origins independently
of the existence of a deferred service (`req~ssr-strict-rule-ending-path~2`). -/
def independentEnding : ExecContext → Bool
  | .nativeWork | .nativeCaused | .nativeShared => false
  | .eligible | .peerFailureSharedHeapNone _ => true

/-- Mode-specific context exclusion (`req~ssr-destruction-on-route-path~2`,
`req~ssr-destruction-on-later-route-op~2`, `req~ssr-allocating-drop-route-path~2`,
`req~ssr-destruction-inline-permitted~2`,
`req~ssr-nonwaiting-drop-ineligible-context-handoff~2`):
native-related work is always excluded in both release modes; in peer-death or peer-restart work
shared with a heap-class-`none` route, a waiting-tolerant route (`nonWaitingRoute = false`)
excludes every ending regardless of `releasesHeap`, whereas a non-waiting route
(`nonWaitingRoute = true`) excludes inline execution only when `releasesHeap = true`. -/
def excludedForMode (nonWaitingRoute releasesHeap : Bool) : ExecContext → Bool
  | .eligible => false
  | .nativeWork | .nativeCaused | .nativeShared => true
  | .peerFailureSharedHeapNone _ => if nonWaitingRoute then releasesHeap else true

/-- Whether an execution context is excluded from inline destruction on a non-waiting release
route (`req~ssr-destruction-inline-permitted~2`,
`req~ssr-nonwaiting-drop-ineligible-context-handoff~2`). -/
def excludedContext (releasesHeap : Bool) : ExecContext → Bool :=
  excludedForMode true releasesHeap

/-- Whether inline destruction is permitted on a non-waiting release route
(`req~ssr-destruction-inline-permitted~2`): requires a non-waiting release route, an immediately
proven non-waiting destruction, and a non-excluded context. -/
def inlinePermitted (nonWaitingRoute provenNonWaiting releasesHeap : Bool)
    (ctx : ExecContext) : Bool :=
  nonWaitingRoute && provenNonWaiting && !excludedContext releasesHeap ctx

/-- Mandatory release-service handoff (`req~ssr-nonwaiting-drop-ineligible-context-handoff~2`):
a non-waiting release route in an excluded context MUST submit the still-live value to its
autonomous release service, even when the release is immediately proven non-waiting. -/
def mustHandoffToReleaseService (nonWaitingRoute releasesHeap : Bool)
    (ctx : ExecContext) : Bool :=
  nonWaitingRoute && excludedContext releasesHeap ctx

/-- Select the governing release branch for a serialized-route value ending or lease drop
(`req~ssr-allocating-drop-ends-value~3`, `req~ssr-allocating-drop-route-path~2`,
`req~ssr-destruction-on-route-path~2`, `req~ssr-destruction-on-later-route-op~2`,
`req~ssr-destruction-inline-permitted~2`,
`req~ssr-nonwaiting-drop-ineligible-context-handoff~2`). Both lease drops and non-drop
transitions follow the identical release-mode split. -/
def selectEndingPath (nonWaitingRoute provenNonWaiting releasesHeap : Bool)
    (ctx : ExecContext) : EndingPathChoice :=
  if !nonWaitingRoute then
    if excludedForMode false releasesHeap ctx then .laterSameRouteOp else .inlinePath
  else
    if !provenNonWaiting || excludedForMode true releasesHeap ctx then .releaseService
    else .inlinePath

/-- Four independent pending-cleanup triggers requiring scheduler isolation
(`req~ssr-async-unisolatable-refused~3`, `req~ssr-async-unisolatable-refused-layer~4`). -/
inductive AsyncCleanupTrigger where
  /-- Trigger (1): non-waiting release over a potentially waiting dependency. -/
  | waitingDependency
  /-- Trigger (2): deferred binding return. -/
  | deferredBindingReturn
  /-- Trigger (3): serialized-value handoff to a later eligible same-route operation
  (sub-run 3a: excluded native work; sub-run 3b: peer-death/restart with heap-class-`none`). -/
  | sameRouteHandoff (peerHeapNoneSubrun : Bool)
  /-- Trigger (4): mandatory release-service submission of a still-live value from an excluded
  context on a non-waiting release route (sub-run 4a: native-related work; sub-run 4b: with no
  native route, peer-death/restart work shared solely with a heap-class-`none` route). -/
  | mandatoryReleaseService (cause : DestructionCause) (peerHeapNoneSubrun : Bool)
  deriving DecidableEq, Repr

/-- Setup admission of an asynchronous composition (`req~ssr-async-unisolatable-refused~3`,
`req~ssr-async-unisolatable-refused-layer~4`): any trigger requires an isolating scheduler. -/
def asyncCompositionAdmitted (triggers : List AsyncCleanupTrigger)
    (schedulerIsolates : Bool) : Bool :=
  triggers.isEmpty || schedulerIsolates

/-- Trigger (4) arising from one ending of a still-live value
(`req~ssr-async-unisolatable-refused-layer~4`): a mandatory release-service submission on a
non-waiting release route, by a lease drop or a non-drop transition, from native-related work
(sub-run 4a) or, for a peer-death or peer-restart transition whose inline destruction would release
heap storage, from work shared with a heap-class-`none` route (sub-run 4b). It does not depend on
whether the release is proven non-waiting. -/
def releaseServiceTrigger (nonWaitingRoute releasesHeap : Bool) (cause : DestructionCause)
    (ctx : ExecContext) : Option AsyncCleanupTrigger :=
  if mustHandoffToReleaseService nonWaitingRoute releasesHeap ctx then
    some (.mandatoryReleaseService cause (match ctx with
      | .peerFailureSharedHeapNone _ => true
      | _ => false))
  else none

/-- Setup decision of an asynchronous layer's own implementation (its steps, registrations,
notifications, completions and handles): it refuses exactly the compositions the element refuses
(`req~ssr-async-unisolatable-refused-layer~4`). -/
def asyncLayerRefuses (triggers : List AsyncCleanupTrigger) (schedulerIsolates : Bool) : Bool :=
  !asyncCompositionAdmitted triggers schedulerIsolates

/-- Who would wait without a finite logical deadline (`req~ssr-cleanup-wait-scoped~2`). -/
inductive WaitSubject where
  /-- One individual pending-cleanup item, from release submission until completion. -/
  | cleanupItem
  /-- The release-service worker loop itself (a non-idle wait). -/
  | workerLoop
  deriving DecidableEq, Repr

/-- The unbounded-wait exception applies strictly to an individual pending-cleanup item waiting
behind its policy-named dependency, never to the worker loop (`req~ssr-cleanup-wait-scoped~2`). -/
def unboundedWaitPermitted (who : WaitSubject) (policyNamed : Bool) : Bool :=
  who == .cleanupItem && policyNamed

end UPProtocol.Safety
