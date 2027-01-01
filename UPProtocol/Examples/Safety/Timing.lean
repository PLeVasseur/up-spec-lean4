-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Timing

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Safety.Timing`

Relocated from `UPProtocol.Thm.Safety.Timing` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Safety

-- The wait loop handles early timer resumes and peer death under
-- `req~ssr-wait-returns~5` and `req~ssr-wait-returns-on-peer-death~4`.
-- With W=0 and D=10, it ignores timerResume at t=2 and commits peerDead at t=3.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let tr := [ .check 0 false, .wake 1 false, .timerResume 2 false, .peerDeath 3 ]
  let r := runWait init tr
  admittedWaitTrace init tr && r.stage == .done .peerDead && r.passes == 2 &&
    r.finalizationSteps == 0

-- S08 original counterexample: W=0, D=10, check 0 false, wake 1 false, wake 9 true,
-- timerResume 11 false -> commits ready without a second timely observation.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let tr := [ .check 0 false, .wake 1 false, .wake 9 true, .timerResume 11 false ]
  let r := runWait init tr
  admittedWaitTrace init tr && r.stage == .done .ready && r.passes == 3 &&
    r.finalizationSteps == 0

-- S08 readiness at equality (10) succeeds; late first observation at 11 expires.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let r10 := runWait init [ .check 0 false, .wake 1 false, .wake 10 true, .timerResume 11 false ]
  let r11 := runWait init [ .check 0 false, .wake 1 false, .wake 11 true ]
  r10.stage == .done .ready && r11.stage == .done .expired

-- S08 repeated active equality trace is rejected by `admittedWaitTrace`.
#guard !admittedWaitTrace { deadline := 10, wakeLimit := 0 }
  [ .check 10 false, .check 10 false, .sendFail 10 ]

-- `req~ssr-wait-returns~5`: single bounded finalization at equality for sendFail, peerDeath,
-- cancel and clockFail (with 0 extra passes and finalizationSteps = 1).
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let trSend := [ .check 10 false, .sendFail 10, .check 11 true ]
  let trPeer := [ .check 10 false, .peerDeath 10 ]
  let trCanc := [ .check 10 false, .cancel 10 ]
  let trClk := [ .check 10 false, .clockFail ]
  admittedWaitTrace init trSend && (runWait init trSend).stage == .done .sendFailed &&
  (runWait init trSend).passes == 1 && (runWait init trSend).finalizationSteps == 1 &&
  admittedWaitTrace init trPeer && (runWait init trPeer).stage == .done .peerDead &&
  admittedWaitTrace init trCanc && (runWait init trCanc).stage == .done .cancelled &&
  admittedWaitTrace init trClk && (runWait init trClk).stage == .done .expired

-- `req~ssr-wait-returns-on-wake~4` & `req~ssr-bound-work-iterations~4`:
-- W=1 allows 1 re-entry, switching wake enters timeOnly, early false timerResume absorbed,
-- resumption at D enters atDeadline with total passes = W + 3 = 4, and post-D check finalizes once.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 1 }
  let tr := [ .check 1 false, .wake 2 false, .wake 3 false, .timerResume 4 false,
              .timerResume 10 false, .check 11 false ]
  let r := runWait init tr
  admittedWaitTrace init tr && r.stage == .done .expired && r.passes == 4 &&
    r.finalizationSteps == 1

-- `req~ssr-wait-time-only-unsupported-refused~3`: absent or false capability refused at setup.
#guard (admitWait { wakeLimit := 2, absorbsInterruptions := true } 10).isNone

#guard (admitWait { wakeLimit := 2, boundedFinalization := true } 10).isNone

#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := true, boundedFinalization := false } 10).isNone

#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := false, boundedFinalization := true } 10).isNone

#guard (admitWait
  { wakeLimit := 2, absorbsInterruptions := true, boundedFinalization := true } 10).isSome

-- A wake recheck at `D + 1` in timeOnly now expires with one charged pass.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let tr := [ .check 0 false, .wake 1 false, .wake 11 false ]
  let r := runWait init tr
  admittedWaitTrace init tr && r.stage == .done .expired && r.passes == 3 &&
    passRechecks init tr == 3

-- Both spellings of a still-false recheck at `D` enter `.atDeadline`
-- with one charged pass; any further still-false wake, interruption or resumption is rejected,
-- while a timely ready wake is the acceptance event (`req~ssr-wait-acceptance-event~1`).
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let pre : List WaitEvent := [ .check 0 false, .wake 1 false ]
  let rw := runWait init (pre ++ [ .wake 10 false ])
  let rr := runWait init (pre ++ [ .timerResume 10 false ])
  let rc := runWait init (pre ++ [ .check 10 false ])
  rw.stage == .atDeadline && rr.stage == .atDeadline && rc.stage == .atDeadline &&
  rw.passes == 3 && rr.passes == 3 && rc.passes == 3 &&
  !admittedWaitTrace init (pre ++ [ .wake 10 false, .wake 10 false ]) &&
  !admittedWaitTrace init (pre ++ [ .wake 10 false, .timerInterrupt 10 ]) &&
  admittedWaitTrace init (pre ++ [ .wake 10 false, .wake 10 true ]) &&
  admittedWaitTrace init (pre ++ [ .timerResume 10 false, .wake 10 true ]) &&
  admittedWaitTrace init (pre ++ [ .wake 10 false, .check 10 true ])

-- 100 still-false wake rechecks before `D` are not admitted, whereas 100
-- filtered signals are admitted and cost zero passes and zero rechecks.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let pre : List WaitEvent := [ .check 0 false, .wake 1 false ]
  let post : List WaitEvent := [ .timerResume 10 false, .check 11 false ]
  let flood := pre ++ List.replicate 100 (WaitEvent.wake 2 false) ++ post
  let quiet := pre ++ List.replicate 100 WaitEvent.signal ++ post
  let r := runWait init quiet
  !admittedWaitTrace init flood && admittedWaitTrace init quiet &&
    r.stage == .done .expired && r.passes == 3 && passRechecks init quiet == 3 &&
    r.finalizationSteps == 1

-- A still-false check strictly before `D` in timeOnly is a rejected recheck.
#guard !admittedWaitTrace { deadline := 10, wakeLimit := 0 }
  [ .check 0 false, .wake 1 false, .check 5 false ]

-- A comparable monotonic rollback is a failed read before readiness, in
-- the notifying and the `.atDeadline` stage; the outcome stays expired on later readiness.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let a := runWait init [ .check 8 false, .wake 7 true ]
  let b := runWait init [ .check 10 false, .check 9 true ]
  let c := runWait init [ .check 0 false, .wake 5 false, .timerResume 4 true ]
  let d := runWait init [ .check 8 false, .wake 7 true, .wake 9 true ]
  a.stage == .done .expired && b.stage == .done .expired && c.stage == .done .expired &&
  d.stage == .done .expired && a.clock.held == some 8 &&
  admittedWaitTrace init [ .check 8 false, .wake 7 true ] &&
  admittedWaitTrace init [ .check 10 false, .check 9 true ]

-- An explicit clockFail expires; equal readings are not rollback; a prior
-- commitment survives a later rollback; a wall-clock backward adjustment is processed normally.
#guard
  let init : WaitLoop := { deadline := 10, wakeLimit := 0 }
  let wall : WaitLoop := { init with clock := { kind := .wall } }
  (runWait init [ .check 8 false, .clockFail, .wake 9 true ]).stage == .done .expired &&
  (runWait init [ .check 8 false, .wake 8 true ]).stage == .done .ready &&
  (runWait init [ .check 5 true, .check 3 true ]).stage == .done .ready &&
  (runWait wall [ .check 8 false, .wake 7 true ]).stage == .done .ready &&
  (runWait wall [ .check 10 false, .check 9 true ]).stage == .done .ready

-- Only a held reading of the same clock instance is comparable.
#guard
  let base : DeadlineClock := { source := 1 }
  let same : WaitLoop := { deadline := 10, wakeLimit := 0, clock := base.adopt 1 8 }
  let other : WaitLoop := { deadline := 10, wakeLimit := 0, clock := base.adopt 2 8 }
  (runWait same [ .check 7 true ]).stage == .done .expired &&
  (runWait other [ .check 7 true ]).stage == .done .ready &&
  ((base.adopt 1 8).adopt 1 3).held == some 8

-- Internal interruptions and filtered signals carry no clock reading.
#guard
  let s : WaitLoop := runWait { deadline := 10, wakeLimit := 0 } [ .check 0 false, .wake 6 false ]
  (stepWait s (.timerInterrupt 2)).clock == s.clock && (stepWait s .signal).clock == s.clock &&
  (stepWait s (.timerInterrupt 2)).stage == .timeOnly

-- A fresh report recorded one tick after its latency
-- promise still advances the monitor at emission; the late report is a separate claim, and the
-- later service at 1051 finds no false miss. Reversed actual times advance twice.
private def reportTiming : Timing :=
  { clock := { nsPerTick := 1, maxDuration := 4096 }, binding := .pull true,
    deadline := 1024, latency := 24, resolution := 2, publication := none }

#guard
  let t := reportTiming
  let m := recordReport t 10 (enterMonitor 0) { actual := 1, recorded := 26 } false
  let served := monitorStep t 10 m 1051 (.check m.serial false)
  let r := recordReport t 10 (recordReport t 10 (enterMonitor 0)
    { actual := 5, recorded := 5 } false) { actual := 4, recorded := 6 } false
  deadlineError t == none && m.serial == 1 && m.origin == 26 &&
    lateReport t { actual := 1, recorded := 26 } && served.count.value == 0 && r.serial == 2

/-- (flipped, non-vacuous): the probe's saturated `⟨0, true⟩` stays saturated, and a
ceiling-`0` counter reports saturation on its first credit (the end of its range). -/
theorem hammer_b_h2_11a_blocked :
    Count.bump ⟨0, true⟩ 10 = ⟨0, true⟩ ∧ (Count.bump ⟨0, true⟩ 10).saturated = true ∧
    Count.bump ⟨0, false⟩ 0 = ⟨0, true⟩ ∧ Count.bump ⟨3, false⟩ 10 = ⟨4, false⟩ := by
  refine ⟨bump_saturated_fixed _ _ rfl, by rw [bump_saturated_fixed _ _ rfl], ?_, ?_⟩ <;>
    simp [Count.bump]

/-- (flipped, non-vacuous): the three probe traces now end `.ready`; the rejected
readings are never held. -/
theorem hammer_b_h3_02_blocked :
    let mono : WaitLoop := { deadline := 100, wakeLimit := 2 }
    let wall : WaitLoop := { deadline := 100, wakeLimit := 2, clock := { kind := .wall } }
    let a1 := stepWait mono (.wake 90 false)
    let a2 := stepWait (stepWait mono (.check 40 false)) (.check 90 false)
    let b1 := stepWait wall (.check 100 false)
    let b2 := stepWait b1 (.check 95 false)
    a1 = mono ∧ (stepWait a1 (.check 50 true)).stage = .done .ready ∧
    a2.clock.held = some 40 ∧ (stepWait a2 (.wake 50 true)).stage = .done .ready ∧
    b1.stage = .atDeadline ∧ b2 = b1 ∧ admittedWaitStep b2 (.wake 95 true) = true ∧
    (stepWait b2 (.wake 95 true)).stage = .done .ready := by
  decide

private def raceTiming : Timing :=
  { clock := ⟨1000000, 100000⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 9 }

private def passAt (tick : Nat) : Service := ⟨tick, tick, tick, tick⟩

/-- Witness A (`D = 1024`, `L = 24`, band end `1050`): the timely arrival
`(actual = 1020, recorded = 1031)` is charged a miss when the service pass at `1051` runs before
its report is recorded, and is charged nothing when the pass drains that report first. -/
theorem p4x10_drained_timely_no_false_miss :
    let timely : Arrival := ⟨1020, 1031⟩
    deadlineError raceTiming = none ∧ raceTiming.bandEnd = 1050 ∧
      lateReport raceTiming timely = false ∧
      (recordDelayedReport raceTiming 9 (serve raceTiming 9 (enterMonitor 0) (passAt 1051))
        timely false).count.value = 1 ∧
      (serveDraining raceTiming 9 (enterMonitor 0) [timely] (passAt 1051)).count.value = 0 ∧
      (serveDraining raceTiming 9 (enterMonitor 0) [timely] (passAt 1051)).visible.value = 0 ∧
      (serveDraining raceTiming 9 (enterMonitor 0) [timely] (passAt 1051)).origin = 1031 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Witness B: the report `(10, 10)` recorded after the service pass at `2000` has
charged the silent interval does not let the pass at `2001` charge it again. The count stays
`1`, the published count is never lowered and the next gap is anchored at the report's own
emission tick `10`. -/
theorem p4x10_late_report_no_double_count :
    let charged := serve raceTiming 9 (enterMonitor 0) (passAt 2000)
    let reported := recordDelayedReport raceTiming 9 charged ⟨10, 10⟩ false
    let again := serve raceTiming 9 reported (passAt 2001)
    charged.count.value = 1 ∧ charged.visible.value = 1 ∧
      reported.count.value = 1 ∧ reported.visible.value = 1 ∧ reported.origin = 10 ∧
      reported.serial = 1 ∧ again.count.value = 1 ∧ again.visible.value = 1 ∧
      again.count.value ≠ 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- Witness C: continued silence after a credited report is still detected once a
new gap opens. After the late report `(10, 10)` the single uninterrupted silence from `10` is
charged once however long it lasts (the pass at `3051` reads `1`, as in-order processing of the
same events does); a fresh arrival at `3100` closes it, and the next silence is charged at the
first check past `3100 + 1050`. -/
theorem p4x10_continued_silence_detected :
    let charged := serve raceTiming 9 (enterMonitor 0) (passAt 2000)
    let reported := recordDelayedReport raceTiming 9 charged ⟨10, 10⟩ false
    let arrived := monitorStep raceTiming 9 reported 3100 (.arrival 3100 false)
    (serve raceTiming 9 reported (passAt 3050)).count.value = 1 ∧
      (serve raceTiming 9 reported (passAt 3051)).count.value = 1 ∧
      (serve raceTiming 9 (recordReport raceTiming 9 (enterMonitor 0) ⟨10, 10⟩ false)
        (passAt 3051)).count.value = 1 ∧
      arrived.count.value = 1 ∧ arrived.origin = 3100 ∧
      (serve raceTiming 9 arrived (passAt 4150)).count.value = 1 ∧
      (serve raceTiming 9 arrived (passAt 4151)).count.value = 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Two-report trace: after the service pass at `2000`, the reports
`(10, 10)` and `(20, 20)` are both recorded at their own emission ticks, in order, the gap serial
reaches `2`, the single published miss is carried to the open gap from `20` and continued
silence charges it once. In-order processing of the same events also reads `1`. -/
theorem p4x10_two_reports_in_order :
    let charged := serve raceTiming 9 (enterMonitor 0) (passAt 2000)
    let first := recordDelayedReport raceTiming 9 charged ⟨10, 10⟩ false
    let second := recordDelayedReport raceTiming 9 first ⟨20, 20⟩ false
    let inOrder := serve raceTiming 9 (recordReport raceTiming 9
      (recordReport raceTiming 9 (enterMonitor 0) ⟨10, 10⟩ false) ⟨20, 20⟩ false) (passAt 2000)
    first.origin = 10 ∧ first.origin ≤ 20 ∧ second.origin = 20 ∧ second.serial = 2 ∧
      second.now = 2000 ∧ second.count.value = 1 ∧ second.credited = true ∧
      (serve raceTiming 9 second (passAt 5000)).count.value = 1 ∧ inOrder.count.value = 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- Back-to-back misses (including the
`serve 4000` case): a report of a closed gap that was itself a miss keeps the published miss for
that gap, and the next gap is charged from its true origin. Report `1100` after `serve 2000`:
the pass at `2150` reads `1` and the pass at `2151` reads `2`. Report `1500` after `serve 2000`:
the next silence is detected at `2551`, and a fresh arrival at `2600` is charged as the second
miss. Report `1500` after `serve 3000` or `serve 4000`: the next check reads `2`, exactly as
in-order processing does, and further checks do not charge that gap again. -/
theorem p4x10_back_to_back_counted :
    let at2000 := serve raceTiming 9 (enterMonitor 0) (passAt 2000)
    let r1100 := recordDelayedReport raceTiming 9 at2000 ⟨1100, 1100⟩ false
    let r1500 := recordDelayedReport raceTiming 9 at2000 ⟨1500, 1500⟩ false
    let at3000 := recordDelayedReport raceTiming 9
      (serve raceTiming 9 (enterMonitor 0) (passAt 3000)) ⟨1500, 1500⟩ false
    let at4000 := recordDelayedReport raceTiming 9
      (serve raceTiming 9 (enterMonitor 0) (passAt 4000)) ⟨1500, 1500⟩ false
    let inOrder := serve raceTiming 9
      (recordReport raceTiming 9 (enterMonitor 0) ⟨1500, 1500⟩ false) (passAt 4000)
    r1100.count.value = 1 ∧ r1100.origin = 1100 ∧
      (serve raceTiming 9 r1100 (passAt 2150)).count.value = 1 ∧
      (serve raceTiming 9 r1100 (passAt 2151)).count.value = 2 ∧
      (serve raceTiming 9 r1500 (passAt 2550)).count.value = 1 ∧
      (serve raceTiming 9 r1500 (passAt 2551)).count.value = 2 ∧
      (monitorStep raceTiming 9 r1500 2600 (.arrival 2600 false)).count.value = 2 ∧
      (serve raceTiming 9 at3000 (passAt 3000)).count.value = 2 ∧
      (serve raceTiming 9 (serve raceTiming 9 at3000 (passAt 3000)) (passAt 9000)).count.value =
        2 ∧
      (serve raceTiming 9 at4000 (passAt 4000)).count.value = 2 ∧ inOrder.count.value = 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- (scope of `late_report_in_order`) The uncertain band
lies outside the in-order theorem, whose `sharp` premise fails there. A report emitted at `1049`
(closed gap inside the band `(1048, 1050]`) and recorded behind a charging check at `2100` reads
`2` after the same-tick recheck, while processing it before that check with the band flag false
reads `1`. The late order attributes the published miss to the in-band closed gap, as the early
in-band decision permits, and never under-counts. -/
theorem p4x10_in_band_outside_in_order :
    let late := serve raceTiming 9
      (recordDelayedReport raceTiming 9 (serve raceTiming 9 (enterMonitor 0) (passAt 2100))
        ⟨1049, 1049⟩ false) (passAt 2100)
    let inOrder := serve raceTiming 9
      (recordReport raceTiming 9 (enterMonitor 0) ⟨1049, 1049⟩ false) (passAt 2100)
    late.count.value = 2 ∧ inOrder.count.value = 1 :=
  ⟨by decide, by decide⟩

/-- Saturation and stale probes: with ceiling `1` the back-to-back gap leaves the
saturated count exactly where it saturated, and after a late report a check carrying the
superseded serial `0` charges nothing however late it runs. -/
theorem p4x10_saturation_and_stale_probe :
    let sat := recordDelayedReport raceTiming 1
      (serve raceTiming 1 (enterMonitor 0) (passAt 2000)) ⟨1100, 1100⟩ false
    let r1100 := recordDelayedReport raceTiming 9
      (serve raceTiming 9 (enterMonitor 0) (passAt 2000)) ⟨1100, 1100⟩ false
    sat.count = ⟨1, true⟩ ∧ (serve raceTiming 1 sat (passAt 2151)).count = ⟨1, true⟩ ∧
      r1100.serial = 1 ∧
      (monitorStep raceTiming 9 r1100 9000 (.check 0 false)).count.value = 1 ∧
      (monitorStep raceTiming 9 r1100 9000 (.check 0 true)).count.value = 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end Safety

end UPProtocol
