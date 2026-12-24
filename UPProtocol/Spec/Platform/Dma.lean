import UPProtocol.Spec.Platform.Ordering

/-! # Device ownership and explicit maintenance -/
namespace UPProtocol.Platform

/-- There is no return from ambiguous ownership without a separate reset protocol. -/
inductive DmaPhase where
  /-- No device access. -/
  | cpuExclusive
  /-- Region and descriptor admitted. -/
  | prepared
  /-- CPU access prohibited. -/
  | deviceOwned
  /-- Device finished, CPU may still see stale lines. -/
  | completed
  /-- Maintenance completed. -/
  | cpuVisible
  /-- Completion or ownership uncertain. -/
  | quarantined
  deriving DecidableEq

/-- Frozen device contract for an actual transfer subregion. -/
structure DmaPlan where
  /-- Measured target. -/
  target : TargetParams
  /-- Transfer range. -/
  data : Region
  /-- Descriptor range. -/
  ring : Region
  /-- Transfer and shareability identity. -/
  scope : OrderScope
  /-- Interconnect guarantee. -/
  coherent : Bool
  deriving DecidableEq

/-- The descriptor shares the attempt and domain, with its own backing and line range. -/
def DmaPlan.ringScope (p : DmaPlan) : OrderScope :=
  let n := if p.coherent then 1 else p.target.cacheLineBytes.getD 1
  { p.scope with backing := p.ring.backing, first := p.ring.offset / n
                 last := (p.ring.offset + p.ring.bytes - 1) / n }

/-- Disjoint physical ranges, including descriptors, with exact line attribution. -/
def DmaPlan.ready (p : DmaPlan) : Bool :=
  let granule := if p.coherent then some 1 else p.target.cacheLineBytes
  granule.any fun n =>
    p.target.coherent && placed p.target p.data 1 n p.target.routeAlignMax &&
      placed p.target p.ring 1 n p.target.routeAlignMax &&
      decide (p.data.permission = .tx ∧ p.ring.permission = .tx ∧
        p.data.bytes % n = 0 ∧ p.ring.bytes % n = 0 ∧
        lineDisjoint p.data p.ring n ∧ p.scope.backing = p.data.backing ∧
        p.scope.first = p.data.offset / n ∧
        p.scope.last = (p.data.offset + p.data.bytes - 1) / n ∧
        p.scope.attempt.2.2.1 = p.data.generation ∧
        p.scope.attempt.2.2.1 = p.ring.generation)

/-- Only a confirmed completion may supply the IRQ observation. -/
inductive DmaAction where
  /-- Validate placement while still exclusive. -/
  | prepare
  /-- Publish to device. -/
  | arm (trace : List (OrderScope × OrderEvent))
  /-- Observe completion. -/
  | complete (trace : List (OrderScope × OrderEvent))
  /-- Complete maintenance. -/
  | expose (trace : List (OrderScope × OrderEvent))
  /-- Lose certainty at any cut. -/
  | uncertain
  deriving DecidableEq

/-- Each successful transition uses the same installed plan. Illegal edges are refused. -/
def dmaStep (p : DmaPlan) : DmaPhase → DmaAction → Option DmaPhase
  | _, .uncertain => some .quarantined
  | .cpuExclusive, .prepare => if p.ready then some .prepared else none
  | .prepared, .arm xs =>
      if p.ready && mmioDoorbell p.scope p.ringScope p.coherent xs then
        some .deviceOwned
      else none
  | .deviceOwned, .complete xs =>
      if p.ready && ordered p.scope [.irq] xs then some .completed else none
  | .completed, .expose xs =>
      if p.ready && cpuAcquire p.scope p.ringScope p.coherent xs then
        some .cpuVisible
      else none
  | _, _ => none

end UPProtocol.Platform
