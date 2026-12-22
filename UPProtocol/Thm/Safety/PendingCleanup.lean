import UPProtocol.Spec.Safety.PendingCleanup

/-!
# Credit conservation and conditional progress

## Main definitions
`balanced` links both ledgers to physical ownership.

## Main theorems
`aggregate_conservation`, `return_unique`, `stalled_forever` and `normal_completion`.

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
  `req~ssr-service-autonomous~1`, `req~ssr-cleanup-wait-scoped~2`
* safety/requirements/up-rust/up-l1/runtime/deferred-release-admission.adoc
  `req~ssr-nonwaiting-release-service-starts-autonomously~1`,
  `req~ssr-nonwaiting-release-service-destroys~3`,
  `req~ssr-nonwaiting-drop-ineligible-context-handoff~2`
* safety/requirements/up-rust/up-l2/execution/pending-cleanup-isolation.adoc
  `req~ssr-async-unisolatable-refused~3`, `req~ssr-async-unisolatable-refused-layer~4`
-/

namespace UPProtocol.Safety

/-- All outcomes, even failed destruction and exhaustion, conserve physical ownership. -/
theorem step_balanced (id : PoolId) (idx : Nat) (c : Cell) (cmd : Command)
    (ok : balanced c) : balanced (stepCell id idx c cmd).1 := by
  unfold balanced at ok ⊢
  cases cmd with
  | confirm t outcome =>
    simp only [stepCell]
    split
    · split
      · simp; grind
      · cases outcome <;> simp [finish] <;> grind
    · exact ok
  | _ =>
    simp only [stepCell]
    split <;> simp <;> grind

/-- A routed request changes only one in-range cell and preserves the shared invariant. -/
theorem update_balanced (id : PoolId) (n idx : Nat) (p : Pool) (cmd : Command)
    (h : ∀ j, balanced (p j)) : ∀ j, balanced ((updatePool id n p idx cmd).1 j) := by
  intro j
  unfold updatePool
  split
  · dsimp only
    split
    · exact step_balanced id idx _ _ (h idx)
    · exact h j
  · exact h j

/-- Every slot remains balanced after a mixed port trace from empty memory. -/
theorem pool_conservation (id : PoolId) (n : Nat) (p : Pool)
    (xs : List (Nat × Command)) (h : ∀ j, balanced (p j)) :
    ∀ j, balanced (runPool id n p xs j) := by
  induction xs generalizing p with
  | nil => exact h
  | cons x xs ih => exact ih _ (update_balanced id n x.1 p x.2 h)

/-- Sum over the reserved indices to recover issued = returned + still charged. -/
theorem aggregate_conservation (p : Pool) (indices : List Nat) (h : ∀ j, balanced (p j)) :
    (indices.map fun j => (p j).issued).sum =
      (indices.map fun j => (p j).physical).sum +
      (indices.map fun j => if (p j).stage = .free then 0 else 1).sum := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, ih, (h j).1]
    omega

/-- A restored credit authenticates the table coordinates and the observed tenure. -/
theorem restored_match (id : PoolId) (j : Nat) (c : Cell) (t : Token) (o : Outcome)
    (ok : (stepCell id j c (.confirm t o)).2 = .restored) :
    token id j c = t ∧ c.stage = .executing ∧ o = .returned := by
  simp only [stepCell] at ok
  split at ok
  · split at ok
    · simp at ok
    · cases o <;> simp_all [finish]
  · contradiction

/-- A physical event cannot be retargeted to any other slot, pool, owner or generation. -/
theorem return_unique (a b : PoolId) (i j : Nat) (x y : Cell) (t : Token)
    (left : (stepCell a i x (.confirm t .returned)).2 = .restored)
    (right : (stepCell b j y (.confirm t .returned)).2 = .restored) :
    a = b ∧ i = j ∧ x.owner = y.owner ∧ x.issued = y.issued := by
  have same := (restored_match _ _ _ _ _ left).1.trans
    (restored_match _ _ _ _ _ right).1.symm
  simpa [token] using same

/-- A credited slot rejects replay. A new tenure also refuses this old token. -/
theorem no_replay (id : PoolId) (j : Nat) (c : Cell) (t : Token)
    (old : c.issued ≠ t.generation ∨ c.stage = .free) :
    stepCell id j c (.confirm t .returned) = (c, .rejected) := by
  simp only [stepCell]
  split
  · unfold token at *
    grind
  · rfl

/-- `req~ssr-nonwaiting-release-service-destroys~3`: completion is conditional on the
progress of each policy-named dependency. Every finite prefix of an execution blocked on an
approved, labelled wait keeps the submitted charge. -/
theorem stalled_forever (id : PoolId) (j k : Nat) (c : Cell) (l : WaitLabel)
    (pending : c.stage = .pending) (ok : approvedWait id j c (.waits l) = true) :
    let running := (stepCell id j c .dispatch).1
    Nat.repeat (fun x => (stepCell id j x (.confirm (token id j c) (.waits l))).1)
      k running = { c with stage := .executing } := by
  simp only [approvedWait, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨ho, hi⟩, hm⟩ := ok
  have mem : (c.owner, j, l.dependency) ∈ id.approved := by
    rw [← ho, ← hi]; simpa using hm
  induction k with
  | zero => simp [stepCell, pending, Nat.repeat]
  | succ k ih =>
    simp only [Nat.repeat, ih]
    simp [stepCell, token, finish, unapprovedWait, approvedWait, ho, hi, mem]

/-- A wait that no setup policy approves, including an unlabelled one, is recorded as an
explicit contract failure while the charge is kept. -/
theorem unapproved_recorded (id : PoolId) (j : Nat) (c : Cell) (o : Outcome)
    (running : c.stage = .executing) (bad : unapprovedWait id j c o = true) :
    let r := stepCell id j c (.confirm (token id j c) o)
    r.2 = .failed ∧ r.1.stage = .executing ∧ r.1.contractFailures = c.contractFailures + 1 ∧
      r.1.issued = c.issued ∧ r.1.physical = c.physical := by
  simp [stepCell, running, bad]

/-- After all wait targets and names are removed from the setup policy, no labelled
wait is approved: each observed wait is a contract failure, never a silent indefinite wait. -/
theorem nothing_approved (id : PoolId) (j : Nat) (c : Cell) (l : WaitLabel)
    (cleared : id.approved = []) : unapprovedWait id j c (.waits l) = true := by
  simp [unapprovedWait, approvedWait, cleared]

/-- A fair dispatch opportunity followed by normal return updates the actual receiver pool,
completing destruction once and restoring exactly one credit to each ledger (
`req~ssr-nonwaiting-release-service-destroys~3`; replay is rejected by `no_replay`). -/
theorem normal_completion (id : PoolId) (n j : Nat) (p : Pool)
    (inRange : j < n) (pending : (p j).stage = .pending) :
    let run := service id n p j
    let done := updatePool id n run j (.confirm (token id j (p j)) .returned)
    done.2 = .restored ∧ (done.1 j).stage = .free ∧
      (done.1 j).physical = (p j).physical + 1 ∧
      (done.1 j).bindingCredits = (p j).bindingCredits + 1 ∧
      (done.1 j).elementCredits = (p j).elementCredits + 1 := by
  simp [service, updatePool, stepCell, pending, inRange, token, finish, unapprovedWait]

/-- Only the named slot can change even on a failed or reentrant completion. -/
theorem unrelated_slot (id : PoolId) (n j k : Nat) (p : Pool) (cmd : Command)
    (ne : k ≠ j) : (updatePool id n p j cmd).1 k = p k := by
  simp [updatePool]
  split <;> simp [ne]

/-- Any finite delay occupied by unrelated slots leaves this owner's submission intact. -/
theorem unrelated_trace (id : PoolId) (n j : Nat) (p : Pool) (xs : List (Nat × Command))
    (others : ∀ x ∈ xs, j ≠ x.1) : runPool id n p xs j = p j := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have keep := unrelated_slot id n x.1 j p x.2 (others x (by simp))
    exact (ih _ (fun y hy => others y (by simp [hy]))).trans keep

/-- Weak fairness gives a finite prefix before selection. No further application call is used:
the service itself starts the submitted value's destruction (`.pending` to `.executing`), and a
second dispatch is rejected ( `req~ssr-nonwaiting-release-service-starts-autonomously~1`,
distinct from arranging dispatch under `req~ssr-release-service-dispatch-per-value~1`). -/
theorem autonomous_dispatch (id : PoolId) (n j : Nat) (p : Pool)
    (xs : List (Nat × Command)) (others : ∀ x ∈ xs, j ≠ x.1) (inside : j < n)
    (submitted : (p j).stage = .pending) :
    let selected := service id n (runPool id n p xs) j
    (selected j).stage = .executing ∧ (selected j).bytes = (p j).bytes ∧
      (updatePool id n selected j .dispatch).2 = .rejected := by
  simp [service, updatePool, inside, stepCell, unrelated_trace id n j p xs others, submitted]

/-- The infinite execution blocked on an approved wait has no finite time at which credit
returns; this is conditional completion, not a defect
(`req~ssr-nonwaiting-release-service-destroys~3`). -/
theorem no_eventual_return (id : PoolId) (j : Nat) (c : Cell) (l : WaitLabel)
    (submitted : c.stage = .pending) (ok : approvedWait id j c (.waits l) = true) :
    let running := (stepCell id j c .dispatch).1
    let wait := fun x => (stepCell id j x (.confirm (token id j c) (.waits l))).1
    ¬∃ k, (Nat.repeat wait k running).stage = .free := by
  dsimp only
  rintro ⟨k, released⟩
  have stuck := stalled_forever id j k c l submitted ok
  dsimp only at released stuck
  rw [stuck] at released
  contradiction

/-- Non-waiting release in shared peer-failure work (`req~ssr-destruction-inline-permitted~2`,
`req~ssr-nonwaiting-drop-ineligible-context-handoff~2`,
`req~ssr-peer-failure-no-shared-work-release~1`,
`req~ssr-peer-restart-no-shared-work-release~1`): for both peer death and peer restart shared
with a heap-class-`none` route, inline destruction is forbidden whenever it would release heap
storage (`releasesHeap = true`), even if immediately proven non-waiting, and a non-waiting
release route MUST hand the still-live value off to its autonomous release service. -/
theorem peer_heap_none_forbids_inline_requires_handoff (proven : Bool)
    (kind : PeerFailureKind) :
    inlinePermitted true proven true (.peerFailureSharedHeapNone kind) = false ∧
    mustHandoffToReleaseService true true (.peerFailureSharedHeapNone kind) = true := by
  simp [inlinePermitted, mustHandoffToReleaseService, excludedContext, excludedForMode]

/-- Inline destruction and mandatory release-service handoff are mutually exclusive on every
non-waiting release route (`req~ssr-destruction-inline-permitted~2`). -/
theorem inline_and_handoff_disjoint (proven releasesHeap : Bool) (ctx : ExecContext) :
    !(inlinePermitted true proven releasesHeap ctx &&
      mustHandoffToReleaseService true releasesHeap ctx) := by
  cases proven <;> cases releasesHeap <;> cases ctx <;>
    simp [inlinePermitted, mustHandoffToReleaseService, excludedContext, excludedForMode]

/-- Waiting-tolerant route drops during shared peer-failure work
(`req~ssr-allocating-drop-route-path~2`, `req~ssr-destruction-on-later-route-op~2`,
`req~ssr-peer-failure-no-shared-work-release~1`,
`req~ssr-peer-restart-no-shared-work-release~1`): on an allocating serialized route that does
not require non-waiting release, peer-death and peer-restart work shared with a heap-class-`none`
route is ALWAYS excluded regardless of whether destruction frees heap storage (`releasesHeap`
either `true` or `false`), and destruction runs on an independent later eligible operation of
the same route rather than inline or via a release service. -/
theorem waiting_route_peer_failure_always_later_op (proven releasesHeap : Bool)
    (kind : PeerFailureKind) :
    excludedForMode false releasesHeap (.peerFailureSharedHeapNone kind) = true ∧
    selectEndingPath false proven releasesHeap (.peerFailureSharedHeapNone kind) =
      .laterSameRouteOp := by
  simp [excludedForMode, selectEndingPath]

/-- Non-waiting route heap-release split during shared peer-failure work
(`req~ssr-allocating-drop-ends-value~3`, `req~ssr-destruction-inline-permitted~2`,
`req~ssr-nonwaiting-drop-ineligible-context-handoff~2`): on a route requiring non-waiting
release during shared peer-death or peer-restart work with a heap-class-`none` route, a
heap-releasing ending always goes to the release service regardless of non-waiting proof,
whereas a proven zero-heap ending stays eligible inline. -/
theorem nonwaiting_route_peer_failure_heap_split (proven : Bool) (kind : PeerFailureKind) :
    selectEndingPath true proven true (.peerFailureSharedHeapNone kind) = .releaseService ∧
    selectEndingPath true true false (.peerFailureSharedHeapNone kind) = .inlinePath ∧
    inlinePermitted true true false (.peerFailureSharedHeapNone kind) = true := by
  simp [selectEndingPath, inlinePermitted, excludedContext, excludedForMode]

/-- Waiting-tolerant route eligible-context path (`req~ssr-allocating-drop-route-path~2`,
`req~ssr-destruction-on-route-path~2`): in an eligible context a waiting-tolerant route destroys
on its own path, and across every context a waiting-tolerant route never requires an autonomous
release service. -/
theorem waiting_route_eligible_and_no_service (proven releasesHeap : Bool) (ctx : ExecContext) :
    selectEndingPath false proven releasesHeap .eligible = .inlinePath ∧
    selectEndingPath false proven releasesHeap ctx ≠ .releaseService := by
  cases ctx <;> simp [selectEndingPath, excludedForMode]

/-- Asynchronous pending-cleanup isolation (`req~ssr-async-unisolatable-refused~3`,
`req~ssr-async-unisolatable-refused-layer~4`): Trigger (4) — in BOTH sub-run 4a (native-related
work) and sub-run 4b (peer-death/restart shared solely with a heap-class-`none` route, with no
native route) and for both lease drops and non-drop transitions — MUST be refused when the
scheduler cannot isolate pending cleanup, and admitted when it can. -/
theorem trigger4_both_subruns_require_isolation (cause : DestructionCause) (subrun4b : Bool) :
    asyncCompositionAdmitted [.mandatoryReleaseService cause subrun4b] false = false ∧
    asyncCompositionAdmitted [.mandatoryReleaseService cause subrun4b] true = true := by
  simp [asyncCompositionAdmitted]


/-- (`req~ssr-async-unisolatable-refused-layer~4`): trigger (4) arises from every excluded
ending on a non-waiting release route whatever the destruction cause, and its presence does not
depend on whether the release is proven non-waiting; the governing branch is then the release
service. -/
theorem trigger4_independent_of_proof (releasesHeap provenNonWaiting : Bool)
    (cause : DestructionCause) (ctx : ExecContext)
    (h : (releaseServiceTrigger true releasesHeap cause ctx).isSome) :
    selectEndingPath true provenNonWaiting releasesHeap ctx = .releaseService := by
  unfold releaseServiceTrigger at h
  split at h
  · rename_i m
    simp only [mustHandoffToReleaseService, excludedContext, Bool.true_and] at m
    simp [selectEndingPath, m]
  · simp at h

/-- (`req~ssr-async-unisolatable-refused-layer~4`): an asynchronous layer refuses any composition
with a trigger unless its scheduler isolates the pending cleanup. -/
theorem layer_refuses_unisolated (t : AsyncCleanupTrigger) (ts : List AsyncCleanupTrigger) :
    asyncLayerRefuses (t :: ts) false = true := by
  simp [asyncLayerRefuses, asyncCompositionAdmitted]

/-- (`req~ssr-cleanup-wait-scoped~2`): the worker loop never borrows the unbounded-wait exception,
and a cleanup item has it only behind a policy-named dependency. -/
theorem worker_loop_never_unbounded (named : Bool) :
    unboundedWaitPermitted .workerLoop named = false ∧
      unboundedWaitPermitted .cleanupItem false = false := by
  simp [unboundedWaitPermitted]

-- Sub-run 4b needs a peer-failure ending that would release heap storage.
#guard releaseServiceTrigger true true .nonDropTransition (.peerFailureSharedHeapNone .peerDeath) ==
  some (.mandatoryReleaseService .nonDropTransition true)
#guard (releaseServiceTrigger true false .nonDropTransition
  (.peerFailureSharedHeapNone .peerRestart)).isNone
-- Sub-run 4a: native-related work, by lease drop or non-drop transition.
#guard releaseServiceTrigger true false .leaseDrop .nativeCaused ==
  some (.mandatoryReleaseService .leaseDrop false)
#guard (releaseServiceTrigger false true .leaseDrop .nativeWork).isNone
#guard (releaseServiceTrigger true true .leaseDrop .eligible).isNone
#guard asyncLayerRefuses [.waitingDependency] false && !asyncLayerRefuses [.waitingDependency] true
#guard !asyncLayerRefuses [] false
-- An approved unbounded wait of one executing cleanup item keeps its charge and waits; an
-- unnamed one is a contract failure.
#guard unboundedWaitPermitted .cleanupItem true && !unboundedWaitPermitted .workerLoop true
#guard (stepCell { partition := 0, route := 1, instanceId := 0, approved := [(.element, 0, 7)] } 0
  { stage := .executing, issued := 1 }
    (.confirm ⟨⟨0, 1, 0, [(.element, 0, 7)]⟩, 0, .element, 1⟩
    (.waits ⟨.element, 0, 7, false⟩))).2 == .waiting
#guard (stepCell { partition := 0, route := 1, instanceId := 0 } 0
  { stage := .executing, issued := 1 } (.confirm ⟨⟨0, 1, 0, []⟩, 0, .element, 1⟩
    (.waits ⟨.element, 0, 7, false⟩))).2 == .failed

/-- Native-caused private work is excluded even if it never shares a worker. -/
theorem independent_ending_excludes_native (ctx : ExecContext) :
    independentEnding ctx = true ↔
      ctx ≠ .nativeWork ∧ ctx ≠ .nativeCaused ∧ ctx ≠ .nativeShared := by
  cases ctx <;> simp [independentEnding]

/-! ### `approvedWaits` universal characterization and branch theorems -/

/-- Complete membership iff for `approvedWaits`: `(o, idx, dep)` is approved iff `g.paths`
contains a `.release o` path at `index = idx` with `waitsFor = some dep` and `dep ∈ g.named`. -/
theorem approvedWaits_mem_iff (g : Graph) (o : Owner) (idx dep : Nat) :
    (o, idx, dep) ∈ approvedWaits g ↔
      ∃ p ∈ g.paths, p.operation = .release o ∧ p.index = idx ∧
        p.waitsFor = some dep ∧ dep ∈ g.named := by
  unfold approvedWaits
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hMatch⟩
    cases hOp : p.operation with
    | release ow =>
      cases hW : p.waitsFor with
      | none => simp [hOp, hW] at hMatch
      | some d =>
        simp only [hOp, hW] at hMatch
        split at hMatch
        · cases hMatch
          exact ⟨p, hp, hOp, rfl, hW, ‹_›⟩
        · cases hMatch
    | traffic | send | drop | handoff | expiry | peerFailure | capacity | arrival | deadline |
      health =>
      simp [hOp] at hMatch
  · rintro ⟨p, hp, hOp, hIdx, hW, hNamed⟩
    exact ⟨p, hp, by simp [hOp, hW, hNamed, hIdx]⟩

/-- A dependency graph with no paths approves no waits. -/
theorem approvedWaits_empty_paths (edges : List (Nat × Nat)) (named : List Nat) :
    approvedWaits ⟨edges, [], named⟩ = [] := rfl

/-- A dependency graph with no named wait targets approves no waits regardless of paths. -/
theorem approvedWaits_empty_named (g : Graph) (hNamed : g.named = []) :
    approvedWaits g = [] := by
  unfold approvedWaits
  rw [List.filterMap_eq_nil_iff]
  intro p _
  cases p.operation <;> cases p.waitsFor <;> simp [hNamed]

/-- Prepending a non-release path contributes nothing to `approvedWaits`. -/
theorem approvedWaits_cons_non_release (g : Graph) (p : Path)
    (hNotRel : ∀ o, p.operation ≠ .release o) :
    approvedWaits { g with paths := p :: g.paths } = approvedWaits g := by
  unfold approvedWaits
  simp only [List.filterMap_cons]
  cases hOp : p.operation with
  | release o => exact absurd hOp (hNotRel o)
  | traffic | send | drop | handoff | expiry | peerFailure | capacity | arrival | deadline |
    health => rfl

/-- Prepending a path with `waitsFor = none` contributes nothing to `approvedWaits`. -/
theorem approvedWaits_cons_waitsFor_none (g : Graph) (p : Path) (hNone : p.waitsFor = none) :
    approvedWaits { g with paths := p :: g.paths } = approvedWaits g := by
  unfold approvedWaits
  simp only [List.filterMap_cons, hNone]
  cases p.operation <;> rfl

/-- Prepending a release path waiting on a named dependency `d ∈ g.named` prepends
`(o, p.index, d)` to `approvedWaits`. -/
theorem approvedWaits_cons_release_named (g : Graph) (p : Path) (o : Owner) (d : Nat)
    (hOp : p.operation = .release o) (hWait : p.waitsFor = some d) (hNamed : d ∈ g.named) :
    approvedWaits { g with paths := p :: g.paths } = (o, p.index, d) :: approvedWaits g := by
  simp [approvedWaits, hOp, hWait, hNamed]

/-- Prepending a release path waiting on an unnamed dependency `d ∉ g.named` contributes nothing
to `approvedWaits`. -/
theorem approvedWaits_cons_release_unnamed (g : Graph) (p : Path) (o : Owner) (d : Nat)
    (hOp : p.operation = .release o) (hWait : p.waitsFor = some d) (hNotNamed : d ∉ g.named) :
    approvedWaits { g with paths := p :: g.paths } = approvedWaits g := by
  simp [approvedWaits, hOp, hWait, hNotNamed]

end UPProtocol.Safety
