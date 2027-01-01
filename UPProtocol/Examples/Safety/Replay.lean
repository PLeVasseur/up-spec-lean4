-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Replay

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.Replay`

Relocated from `UPProtocol.Thm.Safety.Replay` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

/-- RR7 and the sender guidance agree on the exact state after 0, 2, 1 and recovery on 3. -/
theorem reordered_run :
    let start := some (joinAt ⟨1, 4⟩)
    let prior := (observeRun false 2 start 2 [0, 2, 1]).getLast?
    (prior.bind Decision.next).bind Reference.run = some ⟨2, 2, 1⟩ ∧
      recovery [0, 2, 1, 3] = [some .stale, some .stale, some .stale, none] ∧
      recovery [0, 2, 2, 3] = [some .stale, some .stale, some .stale, none] := by
  decide

/-- Two newer starts displace A from retirement, allowing A to return through a run. -/
theorem displaced_retirement :
    let a := some (joinAt ⟨1, 0⟩)
    let b := (replay true 2 a ⟨2, 0⟩).next
    let c := (replay true 2 b ⟨3, 0⟩).next
    (replay true 2 b ⟨1, 1⟩).refusal = some .stale ∧
      (observeRun true 2 c 1 [1, 2, 3]).map Decision.refusal =
        [some .stale, some .stale, none] ∧
      (observeRun true 2 c 1 [1, 2, 3]).map Decision.change = [.same, .same, .resync] := by
  decide

/-- OI1 with no increasing declaration uses candidates and has no retirement. -/
theorem undeclared_increase :
    let a := some (joinAt ⟨1, 0⟩)
    let b := (replay false 2 a ⟨2, 1⟩)
    b.refusal = some .stale ∧ b.next.bind Reference.retired = none ∧
      b.next.bind Reference.run = some ⟨2, 1, 0⟩ := by decide

/-- Skipping five opens a hole. Its late arrival fills it and makes another copy a repeat. -/
theorem late_fill_prevents_loss :
    let d := judgeWindow ⟨4, 4, []⟩ 6
    let late := judgeWindow d.window 5
    d.gap = true ∧ d.lost = 0 ∧ d.window.holes = [5] ∧ late.refusal = some .late ∧
      late.window.holes = [] ∧ (judgeWindow late.window 5).refusal = some .duplicate ∧
      (judgeWindow late.window 69).lost = 0 := by
  decide

/-- FG7 / FG24 (`req~ssr-e2e-saturation-not-exact~1`): `M - 1 = 2^32 - 2` is exact, landing on
`M = 2^32 - 1` is saturated (never exact), crossing `M` is saturated, and further increments stay
saturated. -/
theorem saturation_distinct :
    figure (2^32 - 2) = .exact (2^32 - 2) ∧
    figure (2^32 - 1) = .saturated ∧
    (Figure.exact (2^32 - 3)).add (.exact 1) = .exact (2^32 - 2) ∧
    (Figure.exact (2^32 - 2)).add (.exact 1) = .saturated ∧
    (Figure.exact (2^32 - 3)).add (.exact 5) = .saturated ∧
    Figure.saturated.add (.exact 1) = .saturated := by decide

/-- FG7 on Publish uses the same gauge as a request, but refuses the first fill as late. -/
theorem gauge_fill :
    let full := judgeWindow ⟨4, 4, []⟩ 68
    let fill := judgeWindow full.window 30
    full.window.holes.length = 63 ∧ full.gap ∧ fill.window.holes.length = 62 ∧
      fill.refusal = some .late := by decide

-- Concrete dedup guards checking Safety.Replay agrees with Layer 2 Wires.Replay.
#guard pending { ref := some { active := 1, newest := 1, window := ⟨4, 6, [5]⟩ } } == 1

#guard (judgeWindow ⟨4, 4, []⟩ 6).window.holes == [5]

#guard (judgeWindow ⟨5, 100, []⟩ 4).refusal == some .belowFloor

#guard (judgeWindow ⟨5, 100, []⟩ 5).refusal == some .outside

-- S07 / W08 worked sequence (`arrival-history.adoc` tbl-e2e-adoption-vs-cumulative):
-- Start at M - 2 = 2^32 - 3, add 5 (saturates, complete), add unknown (both flags retained),
-- add 2 (both flags still retained).
#guard
  let s0 : CumulativeFigure := { value := 2^32 - 3, saturated := false, incomplete := false }
  let s1 := s0.add (.exact 5)
  let s2 := s1.add .unknown
  let s3 := s2.add (.exact 2)
  s0.isExact &&
  s1 == { value := 2^32 - 1, saturated := true, incomplete := false } && !s1.isExact &&
  s2 == { value := 2^32 - 1, saturated := true, incomplete := true } && !s2.isExact &&
  s3 == { value := 2^32 - 1, saturated := true, incomplete := true } && !s3.isExact

-- Unsaturated `unknown` preserves known mass, and a subsequent exact contribution still adds to
-- the capped count while `incomplete` stays sticky (`isExact = false`).
#guard
  let s0 : CumulativeFigure := { value := 10, saturated := false, incomplete := false }
  let s1 := s0.add .unknown
  let s2 := s1.add (.exact 4)
  s1 == { value := 10, saturated := false, incomplete := true } && !s1.isExact &&
  s2 == { value := 14, saturated := false, incomplete := true } && !s2.isExact

-- Actual resync landing on M = 2^32 - 1: seeded at M - 1 = 2^32 - 2 with join (1, 0),
-- candidate run (2, 1), (2, 2), (2, 3) has missingPrefix = 3 - 2 = 1 and lands exactly on M.
#guard
  let stepHist (h : History) (s : Stamp) : History :=
    remember h s (replay false 2 h.ref s)
  let h0 : History := { neverArrived := { value := 2^32 - 2 } }
  let h1 := stepHist h0 ⟨1, 0⟩
  let h2 := stepHist h1 ⟨2, 1⟩
  let h3 := stepHist h2 ⟨2, 2⟩
  let h4 := stepHist h3 ⟨2, 3⟩
  h4.adoption == some ⟨⟨2, 3⟩, .exact 3, .exact 1⟩ &&
  h4.neverArrived == { value := 2^32 - 1, saturated := true, incomplete := false } &&
  !h4.neverArrived.isExact

-- The M - 1 seed accounts for one arrival before adoption at M. Undelivered saturates,
-- while missing and cumulative never-arrived both remain exact at M - 1.
#guard
  let stepHist (h : History) (s : Stamp) : History :=
    remember h s (replay false 1 h.ref s)
  let h1 := stepHist {} ⟨1, 0⟩
  let h2 := stepHist h1 ⟨2, 2^32 - 2⟩
  let h3 := stepHist h2 ⟨2, 2^32 - 1⟩
  h3.adoption == some ⟨⟨2, 2^32 - 1⟩, .saturated, .exact (2^32 - 2)⟩ &&
  h3.neverArrived == { value := 2^32 - 2, saturated := false, incomplete := false } &&
  h3.neverArrived.isExact

/-- The busy duplicate control and the missing sole observation differ by exactly one
counter. Even after a sticky unknown, a new exact contribution increases the known mass. -/
theorem fg26_prefix_controls :
    let h : History := {
      evidence := { seen := [⟨3, 2⟩, ⟨1, 2⟩, ⟨0, 1⟩] },
      neverArrived := { value := 7, incomplete := true } }
    let s : Stamp := ⟨2, 5⟩
    let d : Decision := { next := some (joinAt s), change := .resync }
    let dup := remember (contend h ⟨2, 1⟩) s d
    let loss := remember (contend h ⟨2, 2⟩) s d
    dup.adoption = some ⟨s, .exact 5, .exact 3⟩ ∧
    dup.neverArrived = { value := 10, incomplete := true } ∧
    loss.adoption = some ⟨s, .exact 5, .unknown⟩ ∧ loss.neverArrived = h.neverArrived := by
  decide

/-- One evidenced predecessor puts the missing figure one below the saturated counter. -/
theorem seeded_saturation :
    let s : Stamp := ⟨2, 2^32 - 1⟩
    let h : History := { evidence := { seen := [⟨2^32 - 2, 2⟩] } }
    let pub := remember h s { next := some (joinAt s), change := .resync }
    pub.adoption = some ⟨s, .saturated, .exact (2^32 - 2)⟩ ∧
    pub.neverArrived = { value := 2^32 - 2 } := by
  decide

private def recordAt (inc : Bool) (h : History) (x : Stamp) : History :=
  remember h x (replay inc 2 h.ref x)

-- FG25/26. Evicting only A stamps leaves the complete B prefix provable.
#guard
  let a := (List.range 64).foldl (fun h n => recordAt false h ⟨1, n⟩) {}
  let b := [0, 1, 2].foldl (fun h n => recordAt false h ⟨2, n⟩) a
  b.evidence.seen.length == 64 && b.evidence.uncertain.length == 3 &&
    b.adoption == some ⟨⟨2, 2⟩, .exact 2, .exact 0⟩ && b.neverArrived == {}

-- Marker capacity on either side of overflow, from contention or ordinary eviction.
private def coveredAdoption (h : History) (duplicate overflow : Bool) : Bool :=
  let first := recordAt false h ⟨2, 0⟩
  let copy := if duplicate then contend first ⟨2, 0⟩ else first
  let prior := recordAt false copy ⟨2, 1⟩
  let finish := fun (before : History) => recordAt false before ⟨2, 2⟩
  let sticky : CumulativeFigure := { value := 7, incomplete := true }
  prior.evidence.overflow == overflow && prior.neverArrived == {} &&
    (finish prior).adoption == some ⟨⟨2, 2⟩, .exact 2, .exact 0⟩ &&
    (finish prior).neverArrived == {} &&
    (finish { prior with neverArrived := sticky }).neverArrived == sticky &&
    missingPrefix prior ⟨2, 3⟩ == (if overflow then .unknown else .exact 1)

#guard [64, 65].all fun n =>
  let j := recordAt false {} ⟨1, 0⟩
  let busy := (List.range n).foldl (fun h i => contend h ⟨1, i + 1⟩) j
  coveredAdoption busy true (n == 65)

#guard [126, 127].all fun n =>
  let j := (List.range n).foldl (fun h i => recordAt false h ⟨1, i⟩) {}
  coveredAdoption j false (n == 127)

-- Pre-insertion proof at capacity. Inserting K:5 itself evicts K:1. The current
-- publication stays exact, a later adoption loses proof until K:1 is witnessed again.
#guard
  let a := recordAt false {} ⟨1, 0⟩
  let b := recordAt false (recordAt false a ⟨2, 1⟩) ⟨2, 3⟩
  let full := { b with evidence := { budget := 2, seen := [⟨3, 2⟩, ⟨1, 2⟩] } }
  let h := recordAt false full ⟨2, 5⟩
  let restored := { h with evidence := Wires.Replay.remember h.evidence ⟨1, 2⟩ }
  h.adoption == some ⟨⟨2, 5⟩, .exact 5, .exact 3⟩ && missingPrefix h ⟨2, 2⟩ == .unknown &&
    missingPrefix restored ⟨2, 2⟩ == .exact 1 && missingPrefix h ⟨2, 1⟩ == .exact 1

-- When localization capacity is exhausted, avoid an unsupported positive-prefix count.
#guard
  let h := contend { evidence := { budget := 0 } } ⟨7, 6⟩
  h.evidence.overflow && missingPrefix h ⟨8, 0⟩ == .exact 0 &&
    missingPrefix h ⟨7, 7⟩ == .unknown

-- A later immediate restart keeps the last publication without posting another contribution.
#guard
  let joined := recordAt true {} ⟨10, 0⟩
  let adopted := [0, 1, 2].foldl (fun h n => recordAt true h ⟨9, n⟩) joined
  let d := replay true 2 adopted.ref ⟨11, 0⟩
  let restarted := remember adopted ⟨11, 0⟩ d
  d.change == .restart && adopted.adoption == some ⟨⟨9, 2⟩, .exact 2, .exact 0⟩ &&
    restarted.adoption == adopted.adoption && restarted.resyncs == .exact 1 &&
    restarted.undelivered == .exact 2 && restarted.neverArrived == adopted.neverArrived

-- The distinct M + 2 control has two prior arrivals and reaches both ceilings.
#guard
  let h := [2^32 - 1, 2^32, 2^32 + 1].foldl (fun h n => recordAt false h ⟨2, n⟩)
    (recordAt false {} ⟨1, 0⟩)
  h.adoption == some ⟨⟨2, 2^32 + 1⟩, .saturated, .saturated⟩ &&
    h.neverArrived == { value := 2^32 - 1, saturated := true }

end Safety

end UPProtocol
