import UPProtocol.Spec.Platform.Memory

/-! # Scoped ordering traces and foreign callback revocation -/
namespace UPProtocol.Platform

/-- The DSB label means system-wide completion (DSB SY or its established equivalent). -/
inductive OrderEvent where
  /-- Release of the publication index. -/
  | cpuRelease
  /-- Matching acquisition. -/
  | cpuAcquire
  /-- Order accesses without promising completion. -/
  | dmb
  /-- Write dirty lines back. -/
  | clean
  /-- Await completion across the system. -/
  | dsb
  /-- Device-visible MMIO write. -/
  | doorbell
  /-- Confirmed device completion. -/
  | irq
  /-- Discard stale CPU lines. -/
  | invalidate
  deriving DecidableEq

/-- An ordering observation refers to exactly one invocation and line range. -/
structure OrderScope where
  /-- Installed image instance. -/
  installation : Nat
  /-- Origin, slot, generation and ordinal. -/
  attempt : Nat × Nat × Nat × Nat
  /-- Canonical storage identity. -/
  backing : Nat
  /-- First line affected. -/
  first : Nat
  /-- Last line affected. -/
  last : Nat
  /-- Shareability domain. -/
  domain : Nat
  deriving DecidableEq

/-- An exact sequence rules out a barrier from another attempt or shareability domain. -/
def ordered (k : OrderScope) (events : List OrderEvent) (trace : List (OrderScope × OrderEvent)) :
    Bool := k.first ≤ k.last && trace == events.map (fun e => (k, e))

/-- CPU publication requires one matching pair. -/
def published (k : OrderScope) (trace : List (OrderScope × OrderEvent)) : Bool :=
  ordered k [.cpuRelease, .cpuAcquire] trace

/-- Data and descriptors may use different storage, but belong to one operation. -/
def pairedScopes (k ring : OrderScope) : Bool :=
  k.first ≤ k.last && ring.first ≤ ring.last && ring.installation == k.installation &&
    ring.attempt == k.attempt && ring.domain == k.domain

/-- On a noncoherent path both ranges must reach memory before the system barrier. -/
def mmioDoorbell (k ring : OrderScope) (coherent : Bool)
    (trace : List (OrderScope × OrderEvent)) : Bool :=
  if coherent then ordered k [.dsb, .doorbell] trace
  else pairedScopes k ring &&
    trace == [(k, .clean), (ring, .clean), (k, .dsb), (k, .doorbell)]

/-- The return barrier brackets invalidation of both device-written ranges. -/
def cpuAcquire (k ring : OrderScope) (coherent : Bool)
    (trace : List (OrderScope × OrderEvent)) : Bool :=
  if coherent then ordered k [.dsb] trace
  else pairedScopes k ring &&
    trace == [(k, .dsb), (k, .invalidate), (ring, .invalidate), (k, .dsb)]

/-- One generation of the callback owner. -/
structure RevokeFence where
  /-- Fence epoch. -/
  generation : Nat
  /-- New callbacks barred. -/
  revoked : Bool
  /-- Outstanding callbacks. -/
  active : Nat
  deriving DecidableEq

/-- Revocation alone does not permit destruction. -/
abbrev RevokeFence.quiescent (f : RevokeFence) : Prop := f.revoked = true ∧ f.active = 0

/-- Serialized acquisition refuses stale generations and counter rollover. -/
def RevokeFence.enter (f : RevokeFence) (gen : Nat) : Option RevokeFence :=
  if !f.revoked && gen == f.generation && f.active < 2 ^ 32 - 1 then
    some { f with active := f.active + 1 }
  else none

/-- Each matching completion discharges one outstanding charge. -/
def RevokeFence.leave (f : RevokeFence) (gen : Nat) : Option RevokeFence :=
  if gen == f.generation && 0 < f.active then some { f with active := f.active - 1 }
  else none

/-- Stop future admission without discarding existing calls. -/
def RevokeFence.revoke (f : RevokeFence) : RevokeFence := { f with revoked := true }

end UPProtocol.Platform
