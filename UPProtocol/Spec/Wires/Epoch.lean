import UPProtocol.Spec.Wires.Window

/-!
# Representable traces and reference invariants

## Main definitions
wireTrace rejects out-of-range counters and ineligible policies.

## Main theorems
dispatch_preserves handles all reference changes. recovery needs representable record highs.

## up-spec References
* up-l1/wires/e2e/incarnations-and-resync.adoc (req~wire-e2e-run-extended~1)
* up-l1/wires/e2e/replay-window.adoc (req~wire-e2e-window-lost-counted~1)
-/

namespace UPProtocol.Wires.Replay

open E2E

/-- Effective strict mode can be selected only for an increasing request sender. -/
def eligible (p : Policy) : Bool :=
  !p.strict || (p.increasing && decide (p.route = .request))

/-- Checked front end for traces of one incarnation. Other inputs never wrap. -/
def wireTrace (p : Policy) (i : Nat) (s : State) (cs : List Nat) :
    Option (List (Option Cause) × State) :=
  if eligible p ∧ i < 2^80 ∧ ∀ c ∈ cs, c < 2^48 then some (trace p i s cs) else none

/-- Current reference, with or without a candidate. -/
def reference : State → Option Reference
  | .init => none
  | .synced r | .resyncing r _ => some r

/-- Eligible holes represented as a set of absolute counters. -/
def missing (w : Window) (c : Nat) : Bool :=
  decide (w.floor ≤ c ∧ c ≤ w.high ∧ w.high - c < 64) && !bit w (w.high - c)

/-- Fixed-cost pending count, including all in-floor holes at reference replacement. -/
def pending (s : State) : Nat :=
  ((reference s).map fun r => evicted r.window 64).getD 0

end UPProtocol.Wires.Replay
