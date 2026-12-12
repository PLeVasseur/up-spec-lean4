import UPProtocol.Transport.ZeroCopy

/-!
# iceoryx2 physical checks and independent return cells

The cell protocol belongs to the selected safety realization, separate from the common wire profile.

* up-l1/bindings/iceoryx2.adoc
  dsn~up-transport-iceoryx2-lengths-written~1, dsn~up-transport-iceoryx2-offset-written~1
  dsn~up-transport-iceoryx2-alignment-written~1, dsn~up-transport-iceoryx2-payload-aligned~1
  dsn~up-transport-iceoryx2-payload-gap-short~1, dsn~up-transport-iceoryx2-header-version~1
  dsn~up-transport-iceoryx2-frame-presence~1
* safety/requirements/up-rust/up-l1/bindings/iceoryx2/independent-return-cells.adoc
  req~ssr-binding-iceoryx2-owner-cells-reserved~1, req~ssr-binding-iceoryx2-cell-return-context-bound~1
  req~ssr-binding-iceoryx2-zero-h-no-contexts~1, req~ssr-binding-iceoryx2-cell-holds-phase~1
  req~ssr-binding-iceoryx2-cell-holds-lease~1, req~ssr-binding-iceoryx2-cell-lease-pins-incarnation~1
  req~ssr-binding-iceoryx2-no-serial-port-executor~1, req~ssr-binding-iceoryx2-no-runtime-worker-reassignment~1
* safety/requirements/up-rust/up-l1/bindings/iceoryx2/pre-pop-and-drop-publication.adoc
  req~ssr-binding-iceoryx2-cell-acquisition~1, req~ssr-binding-iceoryx2-prepop-h-credit~1
  req~ssr-binding-iceoryx2-prepop-slot-state~1, req~ssr-binding-iceoryx2-prepop-n-increment~1
  req~ssr-binding-iceoryx2-emptypop-rollback-n~1, req~ssr-binding-iceoryx2-emptypop-rollback-cell~1
  req~ssr-binding-iceoryx2-emptypop-rollback-h-credit~1, req~ssr-binding-iceoryx2-emptypop-no-completion~1
  req~ssr-binding-iceoryx2-direct-cell-acquire~1, req~ssr-binding-iceoryx2-install-sample-before-view~1
  req~ssr-binding-iceoryx2-install-lease-before-view~1, req~ssr-binding-iceoryx2-drop-publishes-ready~1
  req~ssr-binding-iceoryx2-drop-publishes-ready-release-order~1, req~ssr-binding-iceoryx2-drop-keeps-n-charged~1
  req~ssr-binding-iceoryx2-drop-keeps-h-charged~1, req~ssr-binding-iceoryx2-rc-acquire-claim~1
  req~ssr-binding-iceoryx2-rc-claim-acquire-order~1, req~ssr-binding-iceoryx2-rc-autonomous-poll~1
  req~ssr-binding-iceoryx2-rc-poll-independent-context~1, req~ssr-binding-iceoryx2-t-no-overwrite-ready~1
  req~ssr-binding-iceoryx2-other-workers-no-body-read~1
* safety/requirements/up-rust/up-l1/bindings/iceoryx2/cell-reuse-and-teardown.adoc
  req~ssr-binding-iceoryx2-t-reserves-h-before-reserved~1, req~ssr-binding-iceoryx2-charged-phases-retain-h~1
  req~ssr-binding-iceoryx2-free-done-uncharged-h~1, req~ssr-binding-iceoryx2-t-acquire-done-before-free~1
  req~ssr-binding-iceoryx2-done-ends-h-once~1, req~ssr-binding-iceoryx2-done-no-second-h-credit~1
  req~ssr-binding-iceoryx2-reclaim-no-second-h-credit~1, req~ssr-binding-iceoryx2-quiescence-no-early-credit~1
* safety/requirements/up-rust/up-l1/bindings/iceoryx2/producer-release-and-accounting.adoc
  req~ssr-binding-iceoryx2-four-distinct-milestones~1, req~ssr-binding-iceoryx2-release-publishes-free~1
  req~ssr-binding-iceoryx2-release-inerts-lease~1, req~ssr-binding-iceoryx2-release-decrements-n~1
  req~ssr-binding-iceoryx2-publishes-done-final-access~1, req~ssr-binding-iceoryx2-prepub-fault-retains-pending~1
  req~ssr-binding-iceoryx2-prepub-fault-retains-charges~1
-/

namespace UPProtocol.Transport.Iceoryx2

/-- The byte region excludes the 40-byte user header. Alignment is the declared
    power of two. Gap and tail contents have no bearing on admission. -/
structure Layout where
  version : UInt8
  metadata : Nat
  offset : Nat
  length : Nat
  alignment : Nat
  deriving DecidableEq

/-- Check version and placement against the actual mapped region and route.
    Presence is supplied by the metadata admission boundary. -/
def fits (h : Layout) (base size routeLog : Nat) (encoded : Bool) : Bool :=
  decide (h.version = 0 ∧ h.alignment = 2^routeLog ∧
    h.metadata ≤ h.offset ∧ h.offset - h.metadata < h.alignment ∧
    (base + h.offset) % h.alignment = 0 ∧ h.offset + h.length ≤ size ∧
    (encoded = false → h.length = 0))

/-- Physical acceptance excludes overlap and overrun, even for an empty payload. -/
theorem bounded (h : Layout) (base size routeLog encoded)
    (ok : fits h base size routeLog encoded = true) :
    h.metadata ≤ h.offset ∧ h.offset + h.length ≤ size := by
  simp only [fits, decide_eq_true_eq] at ok
  exact ⟨ok.2.2.1, ok.2.2.2.2.2.1⟩

#guard fits ⟨0, 21, 24, 0, 8⟩ 8 24 3 true
#guard !fits ⟨1, 21, 24, 0, 8⟩ 8 24 3 true
#guard !fits ⟨0, 21, 24, 1, 8⟩ 8 25 3 false
#guard !fits ⟨0, 21, 32, 0, 8⟩ 8 32 3 true

/-- The receive pop may pin an active or draining endpoint, never a sealed one. -/
inductive Endpoint where
  | active | retiredOpen | sealed | free
  deriving DecidableEq

/-- The retained Sample and its exact ReturnLease identify this incarnation. -/
structure Owner where
  sample : Nat
  endpoint : Nat
  incarnation : Nat
  deriving DecidableEq

/-- Each constructor describes custody at one boundary. Earmarked is an external
    H debit before installing RESERVED. Pinned includes the pre-pop n increment.
    Inert and unpinned are milestones within the RETURNING phase. -/
inductive Cell where
  | free | earmarked | reserved
  | pinned (endpoint incarnation : Nat)
  | live (owner : Owner)
  | ready (owner : Owner)
  | returning (owner : Owner)
  | faultPending (owner : Owner)
  | producerFree (owner : Owner)
  | inert (endpoint : Nat)
  | unpinned | done
  deriving DecidableEq

/-- One fixed cell represents at most one unit of the H ledger. -/
def charged : Cell → Bool
  | .free | .done => false
  | _ => true

/-- A cell contributes to exactly its own endpoint's atomic n until decrement. -/
def pin : Cell → Option Nat
  | .pinned s _ | .inert s => some s
  | .live o | .ready o | .returning o | .faultPending o | .producerFree o => some o.endpoint
  | _ => none

/-- A pop result is supplied only at the queue operation. Release and Acquire
    event names specify the atomic order required of an implementation. -/
inductive Event where
  | debitH | reserve
  | increment (s incarnation : Nat) (state : Endpoint)
  | pop (sample : Option Nat)
  | dropRelease | claimAcquire
  | commitAndFreeProducer | failBeforeCommit
  | disarm | decrement | doneRelease | reclaimAcquire
  deriving DecidableEq

-- SPEC-GAP [L02-GAP-05]: The empty-pop example reverses H and RESERVED.
-- Follow the normative H-first order and split the two operations.
/-- Local return protocol. Commit presupposes the exclusive producer grant for
    this endpoint. A pre-commit fault neither invents completion nor frees credit. -/
def step : Cell → Event → Option Cell
  | .free, .debitH => some .earmarked
  | .earmarked, .reserve => some .reserved
  | .reserved, .increment s g .active
  | .reserved, .increment s g .retiredOpen => some (.pinned s g)
  | .pinned _ _, .pop none => some .free
  | .pinned s g, .pop (some id) => some (.live ⟨id, s, g⟩)
  | .live o, .dropRelease => some (.ready o)
  | .ready o, .claimAcquire => some (.returning o)
  | .returning o, .failBeforeCommit => some (.faultPending o)
  | .returning o, .commitAndFreeProducer => some (.producerFree o)
  | .producerFree o, .disarm => some (.inert o.endpoint)
  | .inert _, .decrement => some .unpinned
  | .unpinned, .doneRelease => some .done
  | .done, .reclaimAcquire => some .free
  | _, _ => none

/-- A successful reservation necessarily follows an H debit. -/
theorem hBeforeReserved (c : Cell) (h : step c .reserve = some .reserved) :
    c = .earmarked ∧ charged c = true := by
  cases c <;> simp_all [step, charged]

/-- Before removal, the cell and H and an exact endpoint charge must all exist. -/
theorem prePop (c next : Cell) (sample : Option Nat) (h : step c (.pop sample) = some next) :
    charged c ∧ ∃ s g, c = .pinned s g ∧ pin c = some s := by
  cases c <;> cases sample <;> simp_all [step, charged, pin]

/-- An empty pop undoes both charges and recycles the reservation without DONE. -/
theorem emptyRollback (s g : Nat) :
    step (.pinned s g) (.pop none) = some .free ∧
    pin .free = none ∧ charged .free = false := by simp [step, pin, charged]

/-- Only a fully installed owner can publish READY. Neither pin is released. -/
theorem dropKeepsCharges (c next : Cell) (h : step c .dropRelease = some next) :
    ∃ o, c = .live o ∧ next = .ready o ∧ charged next ∧ pin next = some o.endpoint := by
  cases c <;> simp [step] at h
  subst next
  simp [charged, pin]

/-- A failure before commit leaves the sample and its charges intact. -/
theorem noFalseCompletion (o : Owner) (e : Event) :
    step (.returning o) .failBeforeCommit = some (.faultPending o) ∧
    pin (.faultPending o) = some o.endpoint ∧ charged (.faultPending o) ∧
    step (.faultPending o) e = none := by
  cases e <;> simp [step, charged, pin]

/-- Finishing the endpoint decrement still does not repay H. DONE repays it
    exactly once. Reclamation just restores a reusable cell. -/
theorem singleRepayment (s : Nat) :
    step (.inert s) .decrement = some .unpinned ∧ charged .unpinned ∧
    pin .unpinned = none ∧ step .unpinned .doneRelease = some .done ∧
    ¬ charged .done ∧ step .done .doneRelease = none ∧
    step .done .reclaimAcquire = some .free ∧ ¬ charged .free := by
  simp [step, pin, charged]

/-- One fixed cell per unit of H. There is no index at zero capacity. -/
abbrev Bank (H : Nat) := Fin H → Cell

/-- Return contexts may claim only their own cell. Traffic cannot take READY. -/
def claim {H : Nat} (cells : Bank H) (worker target : Fin H) : Option (Bank H) :=
  if worker = target then
    (step (cells target) .claimAcquire).map
      (fun new => fun i => if i = target then new else cells i)
  else none

/-- A paused neighbor never prevents a local claim or has its custody altered. -/
theorem independent {H : Nat} (cells : Bank H) (i j : Fin H) (o : Owner)
    (h : cells i = .ready o) (ne : j ≠ i) :
    ∃ after, claim cells i i = some after ∧ after i = .returning o ∧ after j = cells j := by
  simp [claim, h, step, ne]

/-- A different context cannot acquire another worker's READY cell. -/
theorem noSteal {H : Nat} (cells : Bank H) (i j : Fin H) (ne : i ≠ j) :
    claim cells i j = none := by simp [claim, ne]

/-- Count ledger debits over the finite bank. -/
def used {H : Nat} (cells : Bank H) := (List.ofFn cells).countP charged

/-- Debit before reservation is included in the aggregate limit. -/
theorem withinBudget {H : Nat} (cells : Bank H) : used cells ≤ H := by
  simpa [used] using List.countP_le_length (p := charged) (l := List.ofFn cells)

/-- Execute a single cell's event history from its initial free state. -/
def run (events : List Event) : Option Cell :=
  events.foldl (fun c e => c.bind (step · e)) (some .free)

private def beforePop : List Event := [.debitH, .reserve, .increment 3 7 .retiredOpen]
private def dropped := beforePop ++ [.pop (some 42), .dropRelease]
private def done := dropped ++ [.claimAcquire, .commitAndFreeProducer, .disarm, .decrement, .doneRelease]
private def bank : Bank 2 := fun i =>
  if i.val = 0 then .ready ⟨42, 3, 7⟩ else .faultPending ⟨43, 3, 7⟩

#guard run [.reserve] = none
#guard run [.debitH, .reserve, .pop none] = none
#guard run [.debitH, .reserve, .increment 3 7 .sealed] = none
#guard run (beforePop ++ [.pop none]) = some .free
#guard run dropped = some (.ready ⟨42, 3, 7⟩)
#guard run (dropped ++ [.dropRelease]) = none
#guard run (dropped ++ [.claimAcquire, .failBeforeCommit]) = some (.faultPending ⟨42, 3, 7⟩)
#guard run (dropped ++ [.claimAcquire, .doneRelease]) = none
#guard run (done ++ [.reclaimAcquire]) = some .free
#guard run (done ++ [.doneRelease]) = none
#guard used bank = 2
#guard (claim bank 0 0).map (· 1) = some (bank 1)
#guard (claim bank 1 0).isNone

end UPProtocol.Transport.Iceoryx2
