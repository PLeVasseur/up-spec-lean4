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
  `req~ssr-no-early-reuse-on-stall~1`, `req~ssr-forgotten-value-charged~1`
* safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc
  `req~ssr-service-autonomous~1`, `req~ssr-cleanup-wait-scoped~1`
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
  deriving DecidableEq

/-- Reconstruct the acquisition token from the current table entry. -/
def token (id : PoolId) (index : Nat) (c : Cell) : Token :=
  ⟨id, index, c.owner, c.issued⟩

/-- A physical return is an external observation, distinct from mere dispatch. -/
inductive Outcome where
  /-- Physical completion. -/
  | returned
  /-- External wait. -/
  | blocked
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
  | .blocked | .incomplete => (c, .waiting)
  | .panic => ({ c with stage := .failed }, .failed)
  | .reentry => (c, .rejected)

/-- One bounded slot operation. Rejected and blocked actions retain the payload. -/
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
    if c.stage = .executing ∧ token id index c = t then finish c outcome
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

end UPProtocol.Safety
