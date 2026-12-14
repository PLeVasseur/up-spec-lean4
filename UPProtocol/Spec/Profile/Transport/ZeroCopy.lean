import UPProtocol.Spec.Profile.Transport.Routes
import UPProtocol.Spec.Transport.ZeroCopy

/-!
# Profile actor-specific completion events for Zero-Copy pools

Owns actor-specific completion observations keyed by ticket, proved unique
and independent of physical slot reclamation.

## Main definitions

`CompletionEvent`, `TrackedPool`, `initTracked`, `completeTracked`, `applyTracked`.

## Main theorems

See `UPProtocol.Thm.Profile.Transport.Routes` for proofs of `completion_unique_per_ticket`
and `shared_slot_two_completions_one_reclaim`.

## up-spec References

* `safety/requirements/up-rust/up-l1/runtime/transitive-cleanup-and-capacity.adoc`
-/

namespace UPProtocol.Profile.Transport.ZeroCopy

open UPProtocol.Transport
open UPProtocol.Transport.ZeroCopy

/-- Actor-specific completion observation keyed by receiver ticket. -/
structure CompletionEvent where
  /-- Exact receiver ticket whose return completed. -/
  ticket : Ticket
  /-- Receiving actor identity. -/
  actor : Nat
  /-- Whether this completion also physically reclaimed the backing slot. -/
  reclaimedPhysical : Bool
  deriving DecidableEq

/-- Zero-Copy pool augmented with an exactly-once log of actor completion events
Physical reclamation is tracked separately in `pool.returns`. -/
structure TrackedPool where
  /-- Underlying neutral Zero-Copy pool. -/
  pool : Pool
  /-- Actor-specific completion observations, newest first. -/
  completions : List CompletionEvent := []
  deriving DecidableEq

/-- Initialize a tracked pool for a Zero-Copy route. -/
def initTracked (h : Handle) : Option TrackedPool :=
  (ZeroCopy.initial h).map fun p => ⟨p, []⟩

/-- Complete a pending receiver ticket once, emitting an actor-specific `CompletionEvent`
independently of whether another receiver still pins the physical slot. -/
def completeTracked (h : Handle) (tp : TrackedPool) (t : Ticket) : Option TrackedPool := do
  guard (tp.pool.bound == (h.route, h.capability))
  guard (tp.pool.port.pending.contains t)
  guard (!tp.completions.any (·.ticket == t))
  let nextPort ← cleanup tp.pool.port t
  let nextPool := reconcile tp.pool nextPort
  let reclaimed := nextPool.returns > tp.pool.returns
  let ev : CompletionEvent := ⟨t, t.receiver, reclaimed⟩
  return ⟨nextPool, ev :: tp.completions⟩

/-- Advance non-completion neutral events while preserving the completion log. -/
def stepTracked (h : Handle) (tp : TrackedPool) (e : Event) : TrackedPool :=
  match e with
  | .complete t => (completeTracked h tp t).getD tp
  | other => { tp with pool := ZeroCopy.advance h tp.pool other }

end UPProtocol.Profile.Transport.ZeroCopy
