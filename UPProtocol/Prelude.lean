/-!
# Eclipse uProtocol — Lean 4 Formal Specification Prelude

Shared foundational types directly corresponding to the Eclipse uProtocol core
protobuf contracts (`up-core-api/uprotocol/v1/*.proto`) and the Phase 5 Round 1
stitched specification baseline (`tree_oid: c3ac9583e4410d10fb414bd87de44a0c53325c8e`).

Every definition in this repository aims to be **both machine-checked (zero `sorry`,
standard Lean 4 axioms only) and readable by systems/safety engineers** auditing
`up-spec`.
-/

namespace UPProtocol

/-- Canonical uProtocol error and status codes matching `uprotocol/v1/ucode.proto`. -/
inductive UCode where
  | ok                 -- 0
  | cancelled          -- 1
  | unknown            -- 2
  | invalidArgument    -- 3
  | deadlineExceeded   -- 4
  | notFound           -- 5
  | alreadyExists      -- 6
  | permissionDenied   -- 7
  | resourceExhausted  -- 8
  | failedPrecondition -- 9
  | aborted            -- 10
  | outOfRange         -- 11
  | unimplemented      -- 12
  | internal           -- 13
  | unavailable        -- 14
  | dataLoss           -- 15
  | unauthenticated    -- 16
  deriving DecidableEq, Repr, BEq

/-- Wire numeric tag for `UCode` matching `uprotocol/v1/ucode.proto`. -/
def UCode.toNat : UCode → Nat
  | .ok                 => 0
  | .cancelled          => 1
  | .unknown            => 2
  | .invalidArgument    => 3
  | .deadlineExceeded   => 4
  | .notFound           => 5
  | .alreadyExists      => 6
  | .permissionDenied   => 7
  | .resourceExhausted  => 8
  | .failedPrecondition => 9
  | .aborted            => 10
  | .outOfRange         => 11
  | .unimplemented      => 12
  | .internal           => 13
  | .unavailable        => 14
  | .dataLoss           => 15
  | .unauthenticated    => 16

/-- Partial inverse decoding a protobuf numeric tag to `UCode`. -/
def UCode.ofNat? : Nat → Option UCode
  | 0  => some .ok
  | 1  => some .cancelled
  | 2  => some .unknown
  | 3  => some .invalidArgument
  | 4  => some .deadlineExceeded
  | 5  => some .notFound
  | 6  => some .alreadyExists
  | 7  => some .permissionDenied
  | 8  => some .resourceExhausted
  | 9  => some .failedPrecondition
  | 10 => some .aborted
  | 11 => some .outOfRange
  | 12 => some .unimplemented
  | 13 => some .internal
  | 14 => some .unavailable
  | 15 => some .dataLoss
  | 16 => some .unauthenticated
  | _  => none

/-- Every canonical `UCode` round-trips faithfully through its protobuf wire tag. -/
theorem UCode.ofNat_toNat (c : UCode) : UCode.ofNat? c.toNat = some c := by
  cases c <;> rfl

/-- Canonical message kinds matching `uprotocol/v1/uattributes.proto` (`UMessageType`). -/
inductive UMessageType where
  | unspecified  -- 0
  | publish      -- 1 ("up-pub.v1")
  | request      -- 2 ("up-req.v1")
  | response     -- 3 ("up-res.v1")
  | notification -- 4 ("up-not.v1")
  deriving DecidableEq, Repr, BEq

/-- Canonical QoS priority classes matching `uprotocol/v1/uattributes.proto` (`UPriority`). -/
inductive UPriority where
  | unspecified -- 0
  | cs0         -- 1
  | cs1         -- 2
  | cs2         -- 3
  | cs3         -- 4
  | cs4         -- 5 (minimum priority for RPC Request/Response)
  | cs5         -- 6
  | cs6         -- 7 (safety-critical / network control)
  deriving DecidableEq, Repr, BEq

/-- Numeric priority rank (`0..7`), preserving total order across `UPriority`. -/
def UPriority.rank : UPriority → Nat
  | .unspecified => 0
  | .cs0         => 1
  | .cs1         => 2
  | .cs2         => 3
  | .cs3         => 4
  | .cs4         => 5
  | .cs5         => 6
  | .cs6         => 7

instance : LE UPriority where
  le a b := a.rank ≤ b.rank

instance : DecidableRel (α := UPriority) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- True iff priority is at least `CS4` (the floor required for RPC messages). -/
def UPriority.isRpcEligible (p : UPriority) : Bool :=
  decide (UPriority.cs4 ≤ p)

/-- Monotonic time in milliseconds. -/
abbrev MonotonicMs := Nat

/-- Unified deadline-tie predicate across all uProtocol layers (`now <= deadline` accepted,
    `now > deadline` refused as `DEADLINE_EXCEEDED`). -/
def isWithinDeadline (nowMs deadlineMs : MonotonicMs) : Bool :=
  decide (nowMs ≤ deadlineMs)

/-- Boundary theorem: exact equality (`now = deadline`) is accepted, while `deadline + 1` is refused. -/
theorem deadline_tie_accepted (d : MonotonicMs) : isWithinDeadline d d = true := by
  simp [isWithinDeadline]

theorem deadline_strictly_past_refused (d : MonotonicMs) : isWithinDeadline (d + 1) d = false := by
  simp [isWithinDeadline]

/-- Resource allocation / heap discipline classes (`basics/resources/heap-classes-and-permits.adoc`). -/
inductive HeapClass where
  | class1NoHeap       -- No post-startup heap allocation
  | class2BoundedHeap  -- Bounded, permit-governed post-startup heap
  | class3Unbounded    -- General/unbounded heap (Classic / QM routes)
  deriving DecidableEq, Repr, BEq

/-- Automotive safety integrity level classification for freedom-from-interference modeling. -/
inductive SafetyLevel where
  | qm
  | asilB
  deriving DecidableEq, Repr, BEq

end UPProtocol
