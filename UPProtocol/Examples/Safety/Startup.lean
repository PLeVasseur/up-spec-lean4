-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Safety.Startup

/-!
# Executable ground tests for `UPProtocol.Thm.Safety.Startup`
-/

namespace UPProtocol.Safety.Examples.Startup

private def positiveCfg (_ : Mode) (n : Nat) : Bool := 0 < n

private def initLocked : ModeLock Nat := ModeLock.initial Nat true
private def initUnlocked : ModeLock Nat := ModeLock.initial Nat false

-- Stale token does not advance nextToken and leaves phase in `.init`.
#guard ModeLock.step positiveCfg initLocked (.enter 1 (some .locked) 7) ==
  (initLocked, some .staleToken)

-- Lock conflict consumes token 0 and refuses entry.
#guard ModeLock.step positiveCfg initLocked (.enter 0 (some .enforce) 7) ==
  ({ initLocked with nextToken := 1 }, some .lockConflict)

-- Admission failure consumes token 0 and refuses entry.
#guard ModeLock.step positiveCfg initLocked (.enter 0 none 0) ==
  ({ initLocked with nextToken := 1 }, some .admissionFailed)

-- Retrying with consumed token 0 after a refusal fails with `.staleToken`.
#guard
  let afterFail := (ModeLock.step positiveCfg initLocked (.enter 0 (some .off) 7)).1
  ModeLock.step positiveCfg afterFail (.enter 0 (some .locked) 7) ==
    (afterFail, some .staleToken) &&
  ModeLock.step positiveCfg afterFail (.enter 1 none 7) ==
    ({ locked := true, nextToken := 2, phase := .running .locked 7 }, none)

-- Traffic and stop are invalid in `.init`; running admits traffic and one-way stop.
#guard ModeLock.step positiveCfg initLocked .traffic == (initLocked, some .invalidPhase)
#guard ModeLock.step positiveCfg initLocked .stop == (initLocked, some .invalidPhase)

#guard
  let running := (ModeLock.step positiveCfg initLocked (.enter 0 none 42)).1
  let afterTraffic := ModeLock.step positiveCfg running .traffic
  let reenter := ModeLock.step positiveCfg running (.enter 1 (some .locked) 99)
  let stopped := ModeLock.step positiveCfg running .stop
  let postStop := ModeLock.step positiveCfg stopped.1 .traffic
  running.phase == .running .locked 42 &&
    afterTraffic == (running, none) &&
    reenter == (running, some .invalidPhase) &&
    stopped == ({ running with phase := .stopped .locked 42 }, none) &&
    postStop == (stopped.1, some .alreadyStopped)

-- Unlocked build defaults to `.off`, rejects `.locked`, and admits `.enforce`.
#guard ModeLock.step positiveCfg initUnlocked (.enter 0 (some .locked) 5) ==
  ({ initUnlocked with nextToken := 1 }, some .lockConflict)
#guard ModeLock.run positiveCfg initUnlocked
    [.enter 0 (some .enforce) 5, .traffic, .stop, .enter 1 (some .off) 9] ==
  { locked := false, nextToken := 1, phase := .stopped .enforce 5 }

end UPProtocol.Safety.Examples.Startup
