-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Transport.Owned

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Transport.Owned`

Relocated from `UPProtocol.Thm.Profile.Transport.Owned` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Transport

namespace Owned
open UPProtocol.Transport
open UPProtocol.Transport.Owned
open UPProtocol.Profile.Transport.Routes

private def sampleRoute : Route :=
  { number := 10, source := ⟨"device1", 0x3BA, 1, 3, 0x9876⟩, storage := .owned,
    encoding := 1, maxBytes := 32, slots := 1, fixed := true }

private def sampleBudget : OwnedBudget :=
  { senderLimit := 1, receiverLimit := 1, returnLimit := 1, workLimit := 1,
    senderBackingBytes := 32 }

private def sample (payload : Option Bytes) : Message :=
  { id := ⟨0x01930000000071E6, 0x9342EF17E6C3D410⟩, source := sampleRoute.source,
    kind := .publish, encoding := payload.map fun _ => 1, payload }

private def trial (bytes : Nat) (separate : Bool) : Option BudgetedArena := do
  let ph ← admitProfileRoute .bidirectional sampleRoute
    { storage := .owned, backingBytes := bytes }
  (initBudgeted ph { sampleBudget with separateSenderArena := separate }).toOption

private def bothLive (bytes : Nat) (separate : Bool) : Bool :=
  (trial bytes separate).any fun s =>
    let m := sample (some (List.replicate 32 7))
    (allocateBudgeted s m).toOption.any fun (id, t) =>
      let (code, u) := sendBudgeted t id .normal
      code == .ok && (allocateBudgeted u m).toOption.any fun (_, v) =>
        liveSenders v == 1 && transportSlots v == 1 && decide (withinBudget v)

/-- One full queued copy plus a second full sender requires both reservations. -/
theorem backing_controls :
    (trial 32 false).isNone ∧ bothLive 64 false ∧ bothLive 32 true := by decide +kernel

#guard (trial 64 false).any fun s =>
  let m := sample (some (List.replicate 32 7))
  (allocateBudgeted s m).toOption.any fun (id, t) =>
    let (code, u) := sendBudgeted t id .ackLost
    code == .unknown && liveSenders u == 1 && transportSlots u == 1 &&
      u.arena.port.queued.length == 1 && (allocateBudgeted u m).toOption.isNone

private def lifecycle (payload : Option Bytes) : Bool :=
  (trial 64 false).any fun s =>
    (allocateBudgeted s (sample payload)).toOption.any fun (id, t) =>
      let (code, u) := sendBudgeted t id .normal
      code == .ok && (receiveBudgeted u 0 false).toOption.any fun (rid, v) =>
        rid.any fun owner =>
          (releaseBudgeted v owner).toOption.any fun d =>
            d.releases == {} && (completeReturn d owner).toOption.any fun done =>
              done.releases == ⟨1, 1⟩ && (completeReturn done owner).toOption.isNone &&
                chargedReceivers done == 0

/-- Logical payload size and presence never alter the fixed sender reservation. -/
theorem return_controls :
    lifecycle none ∧ lifecycle (some []) ∧ lifecycle (some [7, 6]) ∧
      lifecycle (some (List.replicate 32 7)) := by decide +kernel

private def directionControls : Bool :=
  let c : Capability := { storage := .owned, backingBytes := 64 }
  let msg := sample (some [7, 6])
  (admitProfileRoute .receive sampleRoute c).any fun rx =>
  (admitProfileRoute .bidirectional sampleRoute c (some 8)).any fun floor =>
  (admitProfileRoute .sendOnly sampleRoute c).any fun tx =>
  (admitProfileRoute .bidirectional { sampleRoute with storage := .zeroCopy }
    { c with storage := .zeroCopy }).any fun wrong =>
    (initBudgeted wrong sampleBudget).toOption.isNone &&
    (initBudgeted rx sampleBudget).toOption.isNone &&
    (initBudgeted tx { sampleBudget with receiverLimit := 0 }).toOption.any fun out =>
    (receiveBudgeted out 0 false).toOption.isNone &&
    (initBudgeted rx { sampleBudget with senderLimit := 0 }).toOption.any fun input =>
    (initBudgeted floor sampleBudget).toOption.any fun strict =>
    (Owned.allocate floor.core {} msg).any fun (id, blocks) =>
      (allocateBudgeted input msg).toOption.isNone &&
      (allocateBudgeted strict msg).toOption.isNone &&
      (sendBudgeted { input with arena := blocks } id .normal).1 == .failedPrecondition &&
      (sendBudgeted { strict with arena := blocks } id .normal).1 == .invalidArgument

#guard directionControls

#guard (trial 64 false).any fun s =>
  let f := { s with arena := { bound := some { sampleRoute with number := 99 } } }
  match receiveStep f 0 false .normal with
  | (0, .error (.transportError .notFound)) => true
  | _ => false

private def fanoutRoute (slots : Nat) : Option ProfileHandle :=
  admitProfileRoute .bidirectional
    { sampleRoute with slots, receivers := [0, 1], depth := 2 }
    { storage := .owned, backingBytes := 128 }

private def pullOrder (first second credits : Nat) : Bool :=
  let msg := sample (some (List.replicate 32 8))
  (fanoutRoute 2).any fun ph =>
    (initBudgeted ph { sampleBudget with
      receiverLimit := credits,
      returnLimit := credits }).toOption.any fun a =>
      (allocateBudgeted a msg).toOption.any fun (id, b) =>
        let (code, c) := sendBudgeted b id .normal
        code == .ok && chargedReceivers c == 0 && transportSlots c == 1 &&
          reservedSlots c == 2 && (allocateBudgeted c msg).toOption.any fun (n, d) =>
            let (retry, e) := sendBudgeted d n .ackLost
            retry == .resourceExhausted && e.arena == d.arena && liveSenders e == 1 &&
              (receiveBudgeted e first false).toOption.any fun (owner, f) =>
                owner.any fun i =>
                  let again := fun g =>
                    (receiveBudgeted g second false).toOption.any fun (next, h) =>
                      next.any fun j =>
                        i != j && Owned.read h.arena j == some msg &&
                          h.arena.port.queued.isEmpty && chargedReceivers h == credits &&
                          liveSenders h == 1 && decide (withinBudget h)
                  Owned.read f.arena i == some msg && transportSlots f == 2 &&
                    if credits == 2 then again f
                    else (releaseBudgeted f i).toOption.any fun pending =>
                      (completeReturn pending i).toOption.any again

/-- One slot cannot support this route. With two slots either FIFO may lead, with
either one recycled owner credit or two concurrent independent receiver copies. -/
theorem fanout_controls :
    ((fanoutRoute 1).any fun ph => match initBudgeted ph sampleBudget with
      | .error (.transportError .failedPrecondition) => true
      | _ => false) ∧
    pullOrder 0 1 1 ∧ pullOrder 1 0 1 ∧ pullOrder 0 1 2 ∧ pullOrder 1 0 2 := by
  decide +kernel

/-- A bidirectional push-borrowed Owned route with two slots and depth one. -/
private def borrowedHandle : ProfileHandle :=
  { direction := .bidirectional
    declared :=
      { number := 61, source := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩, storage := .owned,
        delivery := .borrowed, wire := .serialized, encoding := 1, maxBytes := 32,
        alignment := 8, depth := 1, slots := 2, receivers := [0] }
    core :=
      ⟨{ number := 61, source := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩, storage := .owned,
          delivery := .borrowed, wire := .serialized, encoding := 1, maxBytes := 32,
          alignment := 8, depth := 1, slots := 2, receivers := [0] },
        { storage := .owned, methods := [.pull, .borrowed, .retained],
          policies := [.refuse, .evict], maxBytes := 64, alignment := 16, backingBytes := 4096 },
        by decide⟩
    routeEq := rfl
    admitted := by decide }

/-- One sender, one receiver, one pending return. -/
private def tightBudget : OwnedBudget :=
  { senderLimit := 1, receiverLimit := 1, returnLimit := 1, workLimit := 1,
    senderBackingBytes := 64 }

private def borrowedMsg : Message :=
  { id := ⟨0x03E87000, 0x8000000000000001⟩, source := ⟨"ecu1", 0x100, 1, 1, 0x8001⟩,
    kind := .publish, encoding := some 1, payload := some [5, 6] }

/-- The exact transport refusal code of a budgeted result. -/
private def refusedWith {α : Type} (code : UCode) : Except BudgetError α → Bool
  | .error (.transportError c) => c == code
  | _ => false

private def borrowedForgetChecks : Bool :=
  let h := borrowedHandle.core
  (initBudgeted borrowedHandle tightBudget).toOption.any fun s0 =>
    let attached := (Owned.manage h s0.arena (.attach 0)).2
    let ready : BudgetedArena := { s0 with arena := (Owned.manage h attached .activate).2 }
    (allocateBudgeted ready borrowedMsg).toOption.any fun (sid, s1) =>
      let sent := sendBudgeted s1 sid .normal
      (receiveBudgeted sent.2 0 true .normal).toOption.any fun (got, s3) =>
        got.any fun rid =>
          let done : BudgetedArena := { s3 with arena := Owned.returned h s3.arena }
          let next := (receiveBudgeted done 0 true .normal).toOption.any fun (again, _) =>
            again == none
          sent.1 == .ok && s3.arena.port.running.isSome && chargedReceivers s3 == 1 &&
            refusedWith .failedPrecondition (forgetOwner s3 rid) &&
            refusedWith .failedPrecondition (releaseBudgeted s3 rid) &&
            done.arena.port.running.isNone && done.arena.port.held.isEmpty &&
            done.arena.port.pending.isEmpty && done.arena.live.isEmpty &&
            done.forgottenOwners.isEmpty && chargedReceivers done == 0 && next

/-- Running borrowed callback: while the push callback runs, the frame it
borrows can be neither released nor forgotten (`FAILED_PRECONDITION` on both). When the callback
returns, the binding frees the frame, no charge is left behind and the single receiver credit is
available again. -/
theorem borrowed_forget_controls : borrowedForgetChecks = true := by decide +kernel

private def senderAbandonChecks : Bool :=
  let h := borrowedHandle.core
  (initBudgeted borrowedHandle tightBudget).toOption.any fun s0 =>
    (allocateBudgeted s0 borrowedMsg).toOption.any fun (sid, s1) =>
      let failed := sendBudgeted s1 sid .linkDown
      let s2 := failed.2
      let full := match allocateBudgeted s2 borrowedMsg with
        | .error .senderBudgetExhausted => true
        | _ => false
      let closed : BudgetedArena := { s2 with arena := (Owned.manage h s2.arena .close).2 }
      failed.1 == .unavailable && liveSenders s2 == 1 && full &&
        refusedWith .failedPrecondition (releaseBudgeted s2 sid) &&
        refusedWith .failedPrecondition (forgetOwner s2 sid) &&
        refusedWith .failedPrecondition (releaseSenderBudgeted s2 (sid + 1)) &&
        (releaseSenderBudgeted closed sid).toOption.any (fun s => liveSenders s == 0) &&
        (releaseSenderBudgeted s2 sid).toOption.any fun s3 =>
          liveSenders s3 == 0 && s3.arena.port == s2.arena.port &&
            chargedReceivers s3 == chargedReceivers s2 &&
            refusedWith .failedPrecondition (releaseSenderBudgeted s3 sid) &&
            (allocateBudgeted s3 borrowedMsg).toOption.any fun (again, s4) =>
              again != sid && liveSenders s4 == 1

/-- Failed send: the refused sender block stays live and holds the single
sender credit, and neither receiver path takes it. `releaseSenderBudgeted` abandons it once,
restores the credit without touching the port or the receiver ledgers, and a new allocation
then succeeds under a fresh identity. Abandonment also works after the route is closed. -/
theorem sender_abandon_controls : senderAbandonChecks = true := by decide +kernel

private def closedRouteChecks : Bool :=
  let h := borrowedHandle.core
  (initBudgeted borrowedHandle tightBudget).toOption.any fun s0 =>
    let closed : BudgetedArena := { s0 with arena := (Owned.manage h s0.arena .close).2 }
    let foreign : BudgetedArena := { s0 with arena := {} }
    refusedWith .notFound (allocateBudgeted closed borrowedMsg) &&
      (sendBudgeted closed 0 .normal).1 == .notFound && receiveStatus closed true == .notFound &&
      refusedWith .notFound (releaseSenderBudgeted foreign 0) &&
      refusedWith .notFound (forgetOwner foreign 0) &&
      (allocateBudgeted s0 borrowedMsg).toOption.any fun (_, s) => liveSenders s == 1

/-- Closed route: allocation, send and receive status all answer `NOT_FOUND`
on a torn-down route, and an arena that is not bound to the route answers `NOT_FOUND` to sender
abandonment and to forgetting. The open route still allocates. -/
theorem closed_route_controls : closedRouteChecks = true := by decide +kernel

/-- With wire ID 1, a frame tagged 13 can only use forwarding. The sender writes the
original span and the only copy event transfers its two bytes into middleware. -/
theorem forward_foreign_encoding_regression :
    let h := borrowedHandle.core
    let attached := (Owned.manage h { bound := some h.route } (.attach 0)).2
    let ready : BudgetedArena :=
      { handle := borrowedHandle, budget := tightBudget, checked := by decide,
        arena := (Owned.manage h attached .activate).2 }
    let m := { borrowedMsg with encoding := some 13 }
    allocateBudgeted ready m = .error (.transportError .invalidArgument) ∧
      (do
        let (id, s) ← allocateForwardBudgeted ready m
        let (code, next) := sendForwardSpanBudgeted s id .normal
        return (s.arena.copies, (sendBudgeted s id .normal).1, code, next.arena.copies,
          next.arena.live.lookup s.arena.next)) =
        (Except.ok ([], UCode.invalidArgument, UCode.ok, [⟨0,1,2⟩], some (Block.middleware m)) :
          Except BudgetError (List Copy × UCode × UCode × List Copy × Option Block)) := by
  exact ⟨rfl, rfl⟩

end Owned

end Transport

end Profile

end UPProtocol
