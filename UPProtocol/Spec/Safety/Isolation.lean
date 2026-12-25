import UPProtocol.Spec.Prelude

/-!
# Transport integrity and cleanup dependency closures

## Main definitions
`access`, `closure`, `distinctPaths` and `servicesReady`.

## Main theorems
See `Thm.Safety.Isolation` for admission and two-hop isolation.

## up-spec References
* safety/requirements/up-rust/up-l1/runtime/release-service-and-waits.adoc
  `req~ssr-cleanup-wait-isolation-element-unrelated-returns~1`
* safety/requirements/up-rust/up-l1/integrity/integrity-levels-and-views.adoc
  `req~ssr-integrity-route-level~1`, `req~ssr-integrity-lower-writer-refused~1`
* safety/requirements/up-rust/up-l1/integrity/copy-route-acquisition.adoc
  `req~ssr-integrity-copy-acquire-own-storage~1`
-/

namespace UPProtocol.Safety

/-- Transport-level integrity, independent of requested assurance and policy. -/
inductive Level where
  /-- Quality management. -/
  | qm
  /-- ASIL A. -/
  | a
  /-- ASIL B. -/
  | b
  /-- ASIL C. -/
  | c
  /-- ASIL D. -/
  | d
  deriving DecidableEq

/-- Ordered integrity levels. Absence of a writer level ranks below QM. -/
def rank : Option Level → Nat
  | none => 0
  | some .qm => 1
  | some .a => 2
  | some .b => 3
  | some .c => 4
  | some .d => 5

/-- Physical partition and reader-owned copy evidence, from the platform. -/
structure Access where
  /-- Transport identity. -/
  transport : Nat
  /-- Declared reader level. -/
  level : Option Level
  /-- Observed writer level. -/
  writer : Option Level
  /-- Exclusive local region. -/
  readerRegion : Nat
  /-- Peer writable region. -/
  peerRegion : Nat
  /-- Stable snapshot during use. -/
  immutable : Bool
  /-- Independent bounded acquisition into private storage. -/
  protectedCopy : Bool
  /-- Authorized service writer identities. -/
  serviceWriters : List Nat
  deriving DecidableEq

/-- The deployment, never the process classification, sets the transport integrity level
(`req~ssr-integrity-declared-qm-default~1`). -/
def transportLevel (declared : Option Level) : Level := declared.getD .qm

/-- All routes inherit the transport level, with QM as the default. -/
def reader (a : Access) : Level := transportLevel a.level

/-- A lower or unknown writer requires protected acquisition. Serialized data is copied. -/
def access (a : Access) (sender : Nat) : Bool :=
  a.immutable && decide (a.readerRegion ≠ a.peerRegion ∧ a.serviceWriters = [sender]) &&
    (decide (rank (some (reader a)) ≤ rank a.writer) || a.protectedCopy)

/-- Owners use separate deferred release services in this profile. -/
inductive Owner where
  /-- Decoded application owner. -/
  | element
  /-- Retained binding sample. -/
  | binding
  deriving DecidableEq

/-- Operations protected against indefinite cleanup waits. -/
inductive Operation where
  /-- Traffic processing. -/
  | traffic
  /-- Caller send. -/
  | send
  /-- Caller drop. -/
  | drop
  /-- Owner handoff. -/
  | handoff
  /-- Expiry accounting. -/
  | expiry
  /-- Peer failure accounting. -/
  | peerFailure
  /-- Capacity observation. -/
  | capacity
  /-- Arrival report. -/
  | arrival
  /-- Monitor check. -/
  | deadline
  /-- Health observation. -/
  | health
  /-- Owner return. -/
  | release (owner : Owner)
  deriving DecidableEq

/-- Uniform resource identifiers allow overlap between different roles to be detected. -/
structure Path where
  /-- Protected or deferred operation. -/
  operation : Operation
  /-- Worker reservation. -/
  worker : Nat
  /-- Dispatch resource. -/
  dispatch : Nat
  /-- Wake target. -/
  wake : Nat
  /-- Callback dependency. -/
  callback : Nat
  /-- Atomic dependency. -/
  atomic : Nat
  /-- Explicit external wait if present. -/
  waitsFor : Option Nat
  /-- Dedicated owner-return reservation number. -/
  index : Nat := 0
  deriving DecidableEq

/-- Finite dependency graph supplied with the supported configuration. -/
structure Graph where
  /-- Direct dependencies. -/
  edges : List (Nat × Nat)
  /-- Declared operation roots. -/
  paths : List Path
  /-- Authorized wait targets. -/
  named : List Nat
  deriving DecidableEq

/-- The roots include resources occupied while blocked and the named dependency itself. -/
def roots (p : Path) : List Nat :=
  [p.worker, p.dispatch, p.wake, p.callback, p.atomic] ++ p.waitsFor.toList

/-- Expand dependencies one edge at a time, deduplicating cycles at each pass. -/
def expand (edges : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, rs => rs
  | n + 1, rs =>
    let next := edges.filterMap fun (src, dst) => if src ∈ rs then some dst else none
    expand edges n (rs ++ next).eraseDups

/-- A simple path uses at most the graph's edge count. -/
def closure (g : Graph) (p : Path) : List Nat :=
  expand g.edges g.edges.length (roots p)

/-- Unrelated services must not share a worker or any transitive blocking resource. -/
def distinctPaths (g : Graph) (p q : Path) : Bool :=
  (closure g p).all fun r => decide (r ∉ closure g q)

/-- Check a deferred path against protected operations and unrelated returns. -/
def isolated (g : Graph) (p : Path) : Bool :=
  match p.operation with
  | .release _ =>
    (p.waitsFor.all fun d => decide (d ∈ g.named)) &&
      g.paths.all fun q => decide (p = q) || distinctPaths g p q
  | _ => p.waitsFor.isNone

/-- This profile uses one isolated return path per owner and reservation. -/
def servicesReady (g : Graph) : Bool :=
  let ops := g.paths.map Path.operation
  let required : List Operation :=
    [.traffic, .send, .drop, .handoff, .arrival, .deadline, .expiry, .peerFailure,
     .health, .capacity, .release .element, .release .binding]
  decide (g.paths.map fun p => (p.operation, p.index)).Nodup &&
    required.all (fun op => decide (op ∈ ops)) &&
    g.paths.all (isolated g)

/-- Reserve independent dispatch roots for every charge, even under one owner class. -/
def coversSlots (g : Graph) (slots : Nat) : Bool :=
  slots != 0 && (List.range slots).all fun i =>
    [Owner.element, Owner.binding].all fun o =>
      g.paths.any fun p => decide (p.operation = .release o ∧ p.index = i)

end UPProtocol.Safety
