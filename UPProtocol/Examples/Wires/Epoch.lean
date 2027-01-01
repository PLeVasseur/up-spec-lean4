-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Epoch

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Epoch`

Relocated from `UPProtocol.Thm.Wires.Epoch` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace Replay
open E2E

private def requests : Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩

private def known : Reference := ⟨8,start 100,8,none⟩

private def observe (i : Nat) (cs : List Nat) :=
  (wireTrace requests i (.synced known) cs).map Prod.fst

/-- Control for `req~wire-e2e-other-restart-cost~2` (`incarnations-and-resync.adoc`): at `R = 2`,
only strictly increasing arrivals qualify. An ordered duplicate (`c = last`) is a non-qualifying
extra stale refusal that leaves the active run unchanged, so `0,0,1,2` produces three raw stale
refusals containing exactly two qualifying refusals before adoption on `2`, against misreading
the rule as capping raw stale refusals. -/
theorem restart_cost_counterexample :
    observe 9 [0,1,2] = some [some .stale,some .stale,none] ∧
    observe 9 [0,0,1,2] = some [some .stale,some .stale,some .stale,none] := by decide

/-- Control for `req~wire-e2e-other-restart-cost~2` (`incarnations-and-resync.adoc`): both a
duplicate (`0,0`) and a decrease (`2,1`) are non-qualifying stale refusals, so `0,0,2,1,3` at
`R = 2` produces four raw stale refusals containing exactly two qualifying refusals (`0` and `2`)
before adoption on `3`. -/
theorem restart_cost_raw_vs_qualifying :
    observe 9 [0,0,2,1,3] = some [some .stale,some .stale,some .stale,some .stale,none] := by
  decide

/-- Control for `req~wire-e2e-other-restart-cost~2` (`incarnations-and-resync.adoc`): a refused
old-reference arrival (duplicate at `100`) leaves an already active run `(9, 0, 0)` intact rather
than resetting it, so from that surviving partial run (`k = 0`) adoption takes `R - 0 = 2`
further qualifying record highs (`1`, then `2`), costing `R - 0 - 1 = 1` further stale refusal
(outside the fresh-run premise). -/
theorem active_restart_counterexample :
    let active := (dispatch requests (.synced known) ⟨0,9⟩).next
    let old := dispatch requests active ⟨100,8⟩
    old.refusal = some .duplicate ∧ old.next = active ∧
      (wireTrace requests 9 old.next [1,2,3]).map Prod.fst =
        some [some .stale,none,none] := by decide

/-- RR7 checks exact prefixes. Only the next record high completes either reordered run. -/
theorem reordered_recovery :
    wireTrace requests 9 (.synced known) [0,2,1] =
      some (List.replicate 3 (some .stale),.resyncing known ⟨9,1,2⟩) ∧
    observe 9 [0,2,1,3] = some [some .stale,some .stale,some .stale,none] ∧
    observe 9 [1,0,2] = some (List.replicate 3 (some .stale)) ∧
    observe 9 [1,0,2,3] = some [some .stale,some .stale,some .stale,none] := by decide

/-- Repeating Start and Entropy is outside the new-incarnation premise. -/
theorem same_pair_below_floor :
    observe 8 [0,1,2] = some (List.replicate 3 (some .belowFloor)) ∧
    observe 9 [0,1,2] = some [some .stale,some .stale,none] := by decide

/-- The same counter may be delivered across readoption, never twice within one epoch. -/
theorem readoption_counterexample :
    let a := (dispatch requests .init ⟨2,8⟩)
    let b := trace requests 9 a.next [0,1,2]
    a.refusal = none ∧ b.1 = [some .stale,some .stale,none] ∧
      (trace requests 8 b.2 [0,1,2]).1 = [some .stale,some .stale,none] := by decide

/-- NI4 gives retired byte 6 for strict RPC and stale byte 1 otherwise. -/
theorem retired_by_policy :
    let ref := {known with retired := some 7}
    let answer := fun strict =>
      (against {requests with increasing := true, strict} ref none ⟨0,7⟩).refusal
    answer true = some .retired ∧ (answer true).bind refusalKind = some 6 ∧
    answer false = some .stale ∧ (answer false).bind refusalKind = some 1 := by decide

/-- An unseen counter one below a new join is below floor, even at age one. -/
theorem join_floor_control :
    (judge .request (start 100) 99).refusal = some .belowFloor := by decide

/-- Skipped 5 after H=4 remains pending until H=69. Before joining at 6 it never counts. -/
theorem retry_gap_lifetime :
    let gap := judge .request (start 4) 6
    let later := history .request gap.window [68]
    gap.gap = true ∧ gap.lost = 0 ∧ missing gap.window 5 = true ∧
    (judge .request later 69).lost = 1 ∧ evicted (start 6) 64 = 0 := by decide

end Replay

end Wires

end UPProtocol
