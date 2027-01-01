-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Wires.Slots

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Wires.Slots`

Relocated from `UPProtocol.Thm.Wires.Slots` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Wires

namespace Replay
open E2E

-- Overflow parity control: when all `s.counter` prefix stamps are witnessed in `e.seen`,
-- `absent` returns `.exact 0` even when `e.overflow = true`.
#guard absent none { seen := [⟨0, 2⟩, ⟨1, 2⟩], overflow := true } ⟨2, 2⟩ == .exact 0

private def diagnosticCase (joinCounter initial : Nat) : Slot :=
  let p : Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩
  let arrivals : List Stamp := [⟨joinCounter,8⟩,⟨initial,9⟩,⟨0,9⟩,⟨2,9⟩,⟨3,9⟩]
  arrivals.foldl (fun x s => account x s (dispatch p x.state s)) {}

/-- Distinguish both pairs of formerly indistinguishable histories by public projections. -/
theorem distinguish_histories :
    diagnosticCase 4 0 ≠ diagnosticCase 5 0 ∧ diagnosticCase 4 0 ≠ diagnosticCase 4 1 := by
  constructor
  · intro h
    have same := congrArg (fun x : Slot => x.figures.join) h
    exact absurd same (by decide)
  · intro h
    have same := congrArg (fun x : Slot => x.figures.neverArrived) h
    exact absurd same (by decide)

-- The sealed worked sequence (seed `M - 2`, then `5`, unknown, `2`) under ceiling
-- `M = 2^32 - 1`, and an uncapped control with the same contributions.
private def sealedSeq : List Count := [.exact 5, .unknown, .exact 2]

private def seed : Cumulative := {value := 2^32 - 3}

#guard (seed.add (some (2^32 - 1)) (.exact 5)) == {value := 2^32 - 1, saturated := true}

#guard ((sealedSeq.take 2).foldl (Cumulative.add (some (2^32 - 1))) seed) ==
  {value := 2^32 - 1, saturated := true, incomplete := true}

#guard (sealedSeq.foldl (Cumulative.add (some (2^32 - 1))) seed) ==
  {value := 2^32 - 1, saturated := true, incomplete := true}

#guard (sealedSeq.foldl (Cumulative.add none) seed) ==
  {value := 2^32 + 4, saturated := false, incomplete := true}

-- The `M` boundary: `M - 1` stays exact, reaching `M` saturates.
#guard ((Cumulative.add (some (2^32 - 1)) {} (.exact (2^32 - 2))).reading) == .exact (2^32 - 2)

#guard ((Cumulative.add (some (2^32 - 1)) {} (.exact (2^32 - 1))).reading) == .saturated

-- Join and restart leave the cumulative figure untouched; a resync folds the contribution.
private def seeded : Slot := {figures := {ceiling := some (2^32 - 1), cumulative := seed}}

private def evt (e : Event) : Result := {next := .init, event := e}

#guard (account seeded ⟨5, 1⟩ (evt .join)).figures.cumulative == seed

#guard (account seeded ⟨5, 1⟩ (evt .restart)).figures.cumulative == seed

#guard (account seeded ⟨0, 1⟩ (evt .resync)).figures.cumulative == seed.add (some (2^32 - 1))
  (.exact 0)

private def nonStrictInc : Policy := ⟨.request, true, false, ⟨2, by decide, by decide⟩⟩

private def runHistory (ss : List Stamp) : Slot :=
  ss.foldl (fun x s => account x s (dispatch nonStrictInc x.state s)) {}

private def readoptHistory : List Stamp :=
  [⟨100, 10⟩, ⟨0, 8⟩, ⟨1, 8⟩, ⟨2, 8⟩, ⟨0, 10⟩, ⟨1, 10⟩, ⟨2, 10⟩, ⟨0, 11⟩]

/-- Control for `Slot.retiredHigh` epoch boundary (`req~wire-e2e-run-adopted~2`,
`req~wire-e2e-replay-window~1`): on a declared-increasing non-strict request route, joining
incarnation `10` at counter `100`, adopting `8` via `0,1,2`, re-adopting `10` via `0,1,2`, and
restarting at `11` retires `10` with `retiredHigh = some 2` (the displaced re-adopted window's
high, not the earlier epoch's `100`). A lifetime-high interpretation requires strict history
(`strict_no_candidate`). -/
theorem retired_high_readoption_epoch_boundary :
    let x := runHistory readoptHistory
    x.figures.join = some ⟨100, 10⟩ ∧ x.figures.resyncs = 2 ∧ x.figures.restarts = 1 ∧
      (reference x.state).bind Reference.retired = some 10 ∧ x.retiredHigh = some 2 := by
  decide

/-- Single-retirement control on a non-strict increasing route: run adoption preserves `newest`
and `retired`, and a retired incarnation frame after immediate restart is refused as `.stale`. -/
theorem retired_single_slot_non_strict_control :
    let q := runHistory (readoptHistory.take 4)
    let x := runHistory (readoptHistory ++ [⟨1, 10⟩])
    (reference q.state).map Reference.newest = some 10 ∧
      (reference q.state).bind Reference.retired = none ∧
      x.figures.refused .stale = 5 ∧ x.figures.resyncs = 2 := by
  decide

/-- Bounded `Evidence` controls: losing a redundant duplicate leaves exact prefix evidence intact
while losing an unrecorded prefix arrival yields `.unknown`, and evicting an unrelated
incarnation's stamps preserves exact prefix evidence for the adopting incarnation. -/
theorem evidence_prefix_controls :
    let kHist := remember (remember {} ⟨1, 9⟩) ⟨3, 9⟩
    let dupLost := missed kHist ⟨1, 9⟩
    let soleLost := missed kHist ⟨2, 9⟩
    let aFull := (List.range 4).foldl (fun e c => remember e ⟨c, 1⟩) {budget := 4}
    let bHist := remember (remember aFull ⟨0, 2⟩) ⟨1, 2⟩
    absent none dupLost ⟨5, 9⟩ = .exact 3 ∧
      absent none soleLost ⟨5, 9⟩ = .unknown ∧
      absent none bHist ⟨2, 2⟩ = .exact 0 := by
  decide

-- Default 64-entry budget unrelated-eviction control (A:0..63 then B:0, B:1 -> B:2 exact 0).
#guard
  let aFull := (List.range 64).foldl (fun e c => remember e ⟨c, 1⟩) {}
  let bHist := remember (remember aFull ⟨0, 2⟩) ⟨1, 2⟩
  absent none bHist ⟨2, 2⟩ == .exact 0 && bHist.uncertain.length == 2 && !bHist.overflow

namespace Checked
open E2E

private def testPolicy : AdmissionPolicy := ⟨1,true,1,2,1,32,64,2⟩

private def testSource : RawSource := ⟨"a",1,1,1,32769⟩

private def testKey : RouteKey := ⟨.publish,32769,none,.explicitNone⟩

private def testPlan : Plan :=
  ⟨testKey,[⟨"a",testSource,testKey,.unconfigured⟩],.unconfigured⟩

private def testTable : Table :=
  ⟨testPlan,fun _ => ⟨.topic,true,false,⟨2,by decide,by decide⟩⟩,fun _ => {}⟩

private def front : Bytes :=
  originHeader ⟨.ofNat 32 ((deriveID testKey testSource).getD 0),0,1,0⟩ 32 false

private def sample : Arrival := ⟨testSource,front ++ writeBE 8 (crc front).toNat,true,true⟩

#guard !extentOK testPolicy 31 && extentOK testPolicy 32

#guard !policyOK { testPolicy with confirmations := 1 }

#guard !policyOK { testPolicy with confirmations := 256 }

#guard policyOK { testPolicy with confirmations := 255 }

#guard stampWF ⟨2^48-1,2^80-1⟩ && !stampWF ⟨2^48,0⟩ && !stampWF ⟨0,2^80⟩

#guard (topicEntry testPolicy 1 2 testTable { sample with payload := [] }).stage ==
  .integrity .corrupt

#guard (topicEntry testPolicy 1 2 testTable sample).stage ==
  .committed (dispatch (testTable.policy 0) .init (stamp sample.payload))

#guard (topicEntry { testPolicy with profile := 2 } 1 2 testTable sample).stage == .unprotected

#guard (topicEntry { testPolicy with isolated := false } 1 2 testTable sample).stage == .unprotected

#guard (topicEntry testPolicy 1 2 testTable { sample with payload := List.replicate 32 0 }).stage ==
  .integrity .corrupt

#guard (finishJoin ⟨7,some 5,some ⟨6,6⟩,[]⟩ ⟨6,6⟩ true 1).floor == 7

#guard observeSample ⟨0,0,[],false,false⟩ 11 11 10 4 3 1 (some true) ==
  some ⟨11,11,[false],true,false⟩

#guard observeSample ⟨0,0,[],false,false⟩ 11 10 10 4 3 1 none == none

private def freshLedger : Ledger := ⟨5,none,none,[]⟩

#guard recordJoin freshLedger ⟨1,5⟩ false 1 == freshLedger

#guard (recordJoin freshLedger ⟨1,6⟩ true 1).retired == [5]

#guard (beginJoin ⟨5,some 4,none,[]⟩ ⟨4,5⟩).isNone

private def broken : Reference := ⟨1,start (2^48),1,none⟩

#guard (topicEntry testPolicy 1 2 {testTable with cells := fun _ => {state := .synced broken}}
    sample).stage == .setup

#guard (topicEntry testPolicy 1 2 {testTable with policy := fun _ =>
    ⟨.topic,true,false,⟨1,by decide,by decide⟩⟩} sample).stage == .setup

#guard (topicEntry {testPolicy with slots := 0} 1 2 testTable sample).stage == .setup

#guard (topicEntry testPolicy 1 2 testTable {sample with onTime := false}).stage == .ttl

#guard (topicEntry testPolicy 2 2 testTable sample).stage == .unprotected

end Checked

end Replay

end Wires

end UPProtocol
