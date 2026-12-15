import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Profile actor-specific completion events for Zero-Copy pools

Owns actor-specific completion observations keyed by ticket, proved unique
and independent of physical slot reclamation.

## Main definitions

`CompletionEvent`, `TrackedPool`, `initTracked`, `completeTracked`, `stepTracked`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.Routes` for proofs of `completion_unique_per_ticket`
and `shared_slot_two_completions_one_reclaim`.

## up-spec References

* `safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc`
  * `req~ssr-release-completion-counted~1`
  * `req~ssr-release-completion-counted-binding~1`
  * `req~ssr-release-completion-counted-at-most-once-element~1`
  * `req~ssr-release-completion-counted-at-most-once-binding~1`
  * `req~ssr-release-completion-not-counted-early-element~1`
  * `req~ssr-release-completion-not-counted-early-binding~1`
* `safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc`
  * `req~ssr-service-work-bounded-binding~1`
-/

namespace UPProtocol.Profile.Transport.ZeroCopy

open UPProtocol.Transport
open UPProtocol.Transport.ZeroCopy

/-- Actor-specific completion observation keyed by receiver ticket. -/
structure CompletionEvent where
  /-- Exact receiver ticket whose return completed. -/
  ticket : Ticket
  /-- Receiver index within a route. -/
  actor : Nat
  /-- Whether this completion also physically reclaimed the backing slot. -/
  reclaimedPhysical : Bool
  deriving DecidableEq

/-- Logical observations of one actual release. Both projections carry the same identity.
The binding observes only its deferred returns. -/
structure ReleaseObservations (ι : Type) where
  /-- Element observation on every completed release. -/
  element : ι
  /-- Binding observation only for a deferred return. -/
  binding : Option ι
  deriving DecidableEq

/-- Construct the two observer projections at the completion boundary. -/
def observeRelease {ι : Type} (id : ι) (deferred : Bool) : ReleaseObservations ι :=
  ⟨id, if deferred then some id else none⟩

/-- Each pending ticket represents a deferred return, independent of physical reclaim. -/
def CompletionEvent.observations (e : CompletionEvent) : ReleaseObservations Ticket :=
  observeRelease e.ticket true

/-- Logical counts separate from both the receiver index and the physical return count. -/
structure ReleaseCounts where
  /-- Completed releases observed by the element. -/
  element : Nat := 0
  /-- Deferred returns observed by this binding. -/
  binding : Nat := 0
  deriving DecidableEq

/-- Record one event without examining earlier events. -/
def ReleaseCounts.record {ι : Type} (c : ReleaseCounts) (o : ReleaseObservations ι) :
    ReleaseCounts :=
  ⟨c.element + 1, if o.binding.isSome then c.binding + 1 else c.binding⟩

/-- The neutral pool, logical counters and an append-only mathematical observation trace. -/
structure TrackedPool where
  /-- Underlying neutral Zero-Copy pool. -/
  pool : Pool
  /-- History for observation only, newest first. -/
  completions : List CompletionEvent := []
  /-- Independent element and deferred-binding counts. -/
  counts : ReleaseCounts := {}
  deriving DecidableEq

/-- Initialize a tracked pool for a Zero-Copy route. -/
def initTracked (h : Handle) : Option TrackedPool :=
  (ZeroCopy.initial h).map fun p => { pool := p }

/-- At most one ticket per receiver per physical slot can be outstanding. -/
def ticketBound (h : Handle) : Nat := h.route.slots * h.route.receivers.length

/-- Reject oversized ledgers before any search. Lookup checks the route, current generation
and shared custody. Cleanup consumes the pending ticket and cannot leave a duplicate. -/
def consumePending (h : Handle) (p : Pool) (t : Ticket) : Option Pool := do
  guard ((p.port.pending.drop (ticketBound h)).isEmpty &&
    (p.port.queued.drop (ticketBound h)).isEmpty &&
    (p.port.held.drop (ticketBound h)).isEmpty &&
    (p.cells.drop h.route.slots).isEmpty)
  guard (h.route.receivers.contains t.receiver)
  let some (.shared _) := lookup h p t.key | none
  let port ← cleanup p.port t
  guard (!port.tickets.contains t)
  return reconcile p port

/-- Actual completion is the sole event source. Its decision takes only the bounded pool. -/
def completeTracked (h : Handle) (tp : TrackedPool) (t : Ticket) : Option TrackedPool := do
  let p ← consumePending h tp.pool t
  let ev : CompletionEvent := ⟨t, t.receiver, p.returns > tp.pool.returns⟩
  return ⟨p, ev :: tp.completions, tp.counts.record ev.observations⟩

/-- Advance non-completion neutral events while preserving the completion log. -/
def stepTracked (h : Handle) (tp : TrackedPool) (e : Event) : TrackedPool :=
  match e with
  | .complete t => (completeTracked h tp t).getD tp
  | other => { tp with pool := ZeroCopy.advance h tp.pool other }

end UPProtocol.Profile.Transport.ZeroCopy
