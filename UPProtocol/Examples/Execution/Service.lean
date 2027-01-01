-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Execution.Service

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Execution.Service`

Relocated from `UPProtocol.Thm.Execution.Service` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Execution

namespace Subscription

/-- Both v4 start and stop premises arise from real directory traces. -/
theorem service_reachable :
    continuing {} (run {} [.join 1 {}]) ∧
    continuing {} (run {} [.join 1 {}, .leave 1]) := by
  constructor
  · refine ⟨by decide, ⟨0, 1, .start, 300000, {}, .live, 0, 300000⟩, [], ?_, rfl,
      ?_, ?_, ?_⟩ <;> decide
  · refine ⟨by decide, ⟨1, 1, .stop, 300000, {}, .live, 1, 300000⟩, [], ?_, rfl,
      ?_, ?_, ?_⟩ <;> decide

private def legacy : Policy := { version := .v3 }

private def survivor := run legacy [.join 1 {}, .join 2 {}, .leave 1]

/-- The surviving pending holder leaves a required stop at the head. -/
theorem survivor_reachable :
    continuing legacy survivor ∧ survivor.read 2 = .pending ∧
      survivor.calls.map Call.kind = [.stop] := by
  refine ⟨⟨by decide, ⟨1, 1, .stop, 300000, {}, .live, 1, 300000⟩, [], ?_, rfl,
    ?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide

private def timed : Policy := { rpcTimeout := some 360000 }

private def ticks (e : Event) : Option Nat :=
  match e with
  | .tick n => some n
  | _ => none

/-- Both v4 operations schedule exactly five minutes apart despite a six-minute RPC.
V3 still honors a longer requested minimum. -/
theorem exact_schedule :
    let a := run timed [.join 1 {}]
    let b := run timed [.join 1 {}, .leave 1]
    let v : Policy := { version := .v3, v3Timeout := 400000 }
    (schedule timed 2 a).filterMap ticks = [300000, 600000] ∧
    (schedule timed 2 b).filterMap ticks = [300000, 600000] ∧
    (schedule v 1 (run v [.join 1 {}])).filterMap ticks = [400001] ∧
    (run v [.join 1 {}, .tick 400000, .timer 0]).calls.map Call.phase = [.live] := by decide

#guard (schedule timed 2 (run timed [.join 1 {}])).filterMap ticks = [300000, 600000]

#guard ((schedule legacy 5 survivor).foldl (step legacy) survivor).next = 7

private def stopClock : List Event := [.join 1 {}, .leave 1, .tick 300000]

private def afterQueue := stopClock ++ [.timer 1, .queue 1, .tick 300001]

private def failedQueue := run timed (afterQueue ++ [.reply 1 .failure])

/-- Timer first preserves work both before and after queueing. Reply first creates no
timeout obligation. A failed RPC cannot settle later, but the replacement can. -/
theorem late_stop_failure :
    let before := run timed (stopClock ++ [.reply 1 .failure, .timer 1, .queue 1, .retry 1])
    let between := run timed (stopClock ++ [.timer 1, .reply 1 .failure, .queue 1, .retry 1])
    let r := step timed failedQueue (.retry 1)
    let done := step timed r (.reply 2 .confirmed)
    before.next = 2 ∧ before.debt ∧ before.calls = [] ∧
    between.stopCmdOf 2 = some 0 ∧ between.calls.map Call.due = [600000] ∧
    failedQueue.now = 300001 ∧ failedQueue.stopRecords.map StopRecord.terminal = [true] ∧
    failedQueue.pendingStops = [0] ∧ failedQueue.calls.map Call.phase = [.queued] ∧
    sends r = [(.start, 0), (.stop, 1), (.stop, 2)] ∧ r.stopCmdOf 2 = some 0 ∧
    r.debt ∧ r.calls.map Call.due = [600001] ∧ done.settledStops = [0] ∧ !done.debt ∧
    (step timed r (.reply 1 .confirmed)).pendingStops = [0] ∧
    (step timed r (.retry 1)).next = 3 := by decide

/-- Confirmation at D, supersession and Reset still cancel queued work. -/
theorem stop_retry_cancellation :
    let confirmed := run timed (afterQueue ++ [.tick 360000, .reply 1 .confirmed, .retry 1])
    let fresh := step timed (step timed failedQueue (.join 2 {})) (.retry 1)
    let cleared := step timed (step timed failedQueue (.reset 0)) (.retry 1)
    confirmed.next = 2 ∧ confirmed.lastStopConfirmed ∧ !confirmed.debt ∧
    fresh.next = 3 ∧ fresh.calls.map Call.kind = [.start] ∧ fresh.pendingStops = [0] ∧
    cleared.next = 2 ∧ cleared.calls = [] ∧ !cleared.debt := by decide

#guard (step timed failedQueue (.retry 1)).stopCmdOf 2 == some 0

private def longRpc : Policy := { timed with version := .v3 }

private def stopWithSurvivor : List Event := [.join 1 {}, .join 2 {}, .leave 1]

private def unanswered := stopWithSurvivor ++ [.tick 300001, .timer 1]

private def failedSurvivor := run longRpc
  (unanswered ++ [.queue 1, .tick 300002, .reply 1 .failure])

/-- A failure between timer and queue reaches exactly the same queued state as one
after queueing. Only the RPC is terminal. Both orders retry command 0 for the same holder. -/
theorem survivor_late_failure :
    let between := run longRpc (unanswered ++ [.tick 300002, .reply 1 .failure])
    let q := failedSurvivor
    let r := step longRpc q (.retry 1)
    step longRpc between (.queue 1) = q ∧
    between.calls.map Call.phase = [.timedOut] ∧ between.next = 2 ∧
    q.calls.map Call.phase = [.queued] ∧ q.calls.map (required longRpc q) = [true] ∧
    q.stopRecords.map StopRecord.terminal = [true] ∧ q.pendingStops = [0] ∧
    q.settledStops = [] ∧ q.stopCmdOf 1 = some 0 ∧ q.next = 2 ∧
    wireSends r = [0, 1, 2] ∧ sends r = [(.start, 0), (.stop, 1), (.stop, 2)] ∧
    r.stopCmdOf 2 = some 0 ∧ r.calls.map Call.due = [600002] ∧
    r.holders = q.holders ∧ r.read 2 = .pending ∧ r.debt := by
  exact ⟨rfl, by decide⟩

/-- An early failure earns no retry. An eligible OK cancels the retry, but a duplicate
OK on a failed RPC cannot. Supersession and authorized reset still end retry work. -/
theorem survivor_retry_exits :
    let early := run longRpc (stopWithSurvivor ++ [.tick 300000, .reply 1 .failure,
      .tick 300001, .timer 1, .queue 1, .retry 1])
    let ok := run longRpc (unanswered ++ [.queue 1, .tick 360000, .reply 1 .confirmed, .retry 1])
    let retryAfter := fun e => step longRpc (step longRpc failedSurvivor e) (.retry 1)
    let r := retryAfter (.reply 1 .confirmed)
    let done := step longRpc r (.reply 2 .confirmed)
    let fresh := retryAfter (.join 2 {})
    let cleared := retryAfter (.reset 0)
    early.next = 2 ∧ early.calls = [] ∧ early.debt ∧ early.read 2 = .pending ∧
    ok.next = 2 ∧ ok.settledStops = [0] ∧ !ok.debt ∧ ok.read 2 = .pending ∧
    r.stopCmdOf 2 = some 0 ∧ r.debt ∧ (step longRpc r (.retry 1)).next = 3 ∧
    done.settledStops = [0] ∧ !done.debt ∧ done.read 2 = .pending ∧
    fresh.stopRecords.map StopRecord.superseded = [true] ∧
    sends fresh = [(.start, 0), (.stop, 1), (.start, 2)] ∧
    cleared.next = 2 ∧ cleared.calls = [] ∧ !cleared.debt ∧ cleared.holders = [] := by decide

#guard wireSends (step longRpc failedSurvivor (.retry 1)) = [0, 1, 2]

#guard wireSends (run longRpc (unanswered ++
  [.tick 300002, .reply 1 .failure, .queue 1, .retry 1])) = [0, 1, 2]

end Subscription

end Execution

end UPProtocol
