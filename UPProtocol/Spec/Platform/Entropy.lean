import UPProtocol.Spec.Safety.UUID
import UPProtocol.Spec.Basics.UUID

/-! # Complete, purpose-specific draws and issuer state -/
namespace UPProtocol.Platform

/-- Entropy consumers have different width and lifetime rules. -/
inductive EntropyUse where
  /-- Fresh UUID component. -/
  | basicsV7
  /-- Setup only. -/
  | safetySeed
  /-- Initial sequence. -/
  | wireStart
  deriving DecidableEq

/-- Number of significant bits after complete acquisition. -/
def EntropyUse.bits : EntropyUse → Nat
  | .basicsV7 => 62
  | .safetySeed => 74
  | .wireStart => 32

/-- Scalar provider result, already converted to the declared purpose. -/
structure Draw where
  /-- Source identity. -/
  provider : Nat
  /-- Provider incarnation. -/
  generation : Nat
  /-- Authorized consumer. -/
  purpose : EntropyUse
  /-- Missing on failure. -/
  value : Option Nat
  deriving DecidableEq

/-- Conversion is defined only for a complete healthy big-endian draw. -/
def fromBytes (u : EntropyUse) (id gen : Nat) (healthy : Bool) (bs : List UInt8) : Draw :=
  let n := bs.foldl (fun v b => v * 256 + b.toNat) 0
  ⟨id, gen, u, if healthy && bs.length == (u.bits + 7) / 8 then some (n % 2 ^ u.bits)
               else none⟩

/-- Reject an oversized caller-supplied scalar without masking it. -/
def draw? (u : EntropyUse) (id gen : Nat) (r : Draw) : Option Nat :=
  if r.purpose = u ∧ r.provider = id ∧ r.generation = gen then
    r.value.bind fun n => if n < 2 ^ u.bits then some n else none
  else none

/-- Preserve the original log revision and rollback checks. -/
def issueBasic (log : Basics.History) (rev : Nat) (wall : Option Nat) (id gen : Nat)
    (r : Draw) : Option Basics.V7 := do
  let ms ← wall
  let bits ← draw? .basicsV7 id gen r
  Basics.issue? log rev ms bits

/-- Only the empty slot accepts a setup seed. The runtime issuer has no provider handle. -/
def seedOnce (slot : Option Safety.SafetyIdIssuer) (route id gen : Nat)
    (wall : Option Nat) (r : Draw) : Option Safety.SafetyIdIssuer := do
  guard slot.isNone
  let ms ← wall
  let seed ← draw? .safetySeed id gen r
  if h : seed < 2 ^ 74 ∧ ms < 2 ^ 48 then
    some (Safety.seedIssuer route ⟨seed, h.1⟩ ⟨ms, h.2⟩)
  else none

/-- The existing issuer owns the last successful time and the spent sequence. -/
def issueRuntime (g : Safety.SafetyIdIssuer) (wall : Option Nat) :
    Safety.SafetyIdIssuer × Safety.IdOutcome := Safety.generateId g wall

end UPProtocol.Platform
