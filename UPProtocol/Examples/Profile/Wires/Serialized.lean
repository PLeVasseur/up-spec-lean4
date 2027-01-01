-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Wires.Serialized

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Wires.Serialized`

Relocated from `UPProtocol.Thm.Profile.Wires.Serialized` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Wires

namespace Serialized
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Replay
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc

-- Concrete Stage 5 `#guard` checks for `req~ssr-e2e-max-length-stated~3` (WR9),
-- `req~ssr-e2e-serialized-maximum-setup-refused~1` (WR9A), `req~ssr-e2e-client-refusal-named~3`,
-- and the 48/80-bit join stamp preserved alongside u32 loss saturation.
private def pRawFmt : Format := ⟨.raw, 0xf002, 1, false, false⟩

private def pRawDep : UPProtocol.Wires.Rpc.Deployment :=
  ⟨none, [(0xf006, ⟨0xf002, 2, 1, none, none⟩)]⟩

private def pPolicy (pmax : Nat) : DeploymentPolicy := ⟨pRawDep, [(0xf006, pmax)], []⟩

private def pBounded (k : Kind) (m pmax b : Nat) : Composition Bytes :=
  ⟨bytesContractUpTo pRawFmt m, pRawDep, 0xf006, k, pmax, b, none, none,
    pPolicy pmax⟩

private def pUnbounded (k : Kind) (pmax b : Nat) (pol : DeploymentPolicy := pPolicy pmax) :
    Composition Bytes :=
  ⟨bytesContract pRawFmt, pRawDep, 0xf006, k, pmax, b, none, none, pol⟩

-- WR9: finite inner M maps to M + 32 (topic) / M + 48 (RPC); unbounded maps to none.
#guard profileDeclaredMaxLength (pBounded .topic 16 100 100) == some 48

#guard profileDeclaredMaxLength (pBounded .request 16 100 100) == some 64

#guard profileDeclaredMaxLength (pUnbounded .topic 100 60) == none

private def pErrOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

-- WR9A: isolated arithmetic overflow, 2^32 - 1 Length overflow, P_max, equality, and B < P_max.
#guard pErrOf (profileSetupCheck (pBounded .topic 65504 200000 200000) (some 65535)) ==
  some .extentArithmeticOverflow

#guard pErrOf
    (profileSetupCheck (pBounded .request (2^32 - 48) (2^32 - 1) (2^32 - 1)) (some (2^64 - 1))) ==
  some .lengthFieldOverflow

#guard pErrOf (profileSetupCheck (pBounded .topic 69 100 200) none) == some .exceedsCompositionMax

#guard (profileSetupCheck (pBounded .topic 68 100 200) none).isOk

#guard (profileSetupCheck (pBounded .topic 68 100 60) none).isOk

-- Profile setup requires the policy-registered `(outer, P_max)`: with one policy fixing
-- `P_max = 100` for `0xF006`, `48` is refused, `100` passes, and the local `B` stays free.
#guard pErrOf (profileSetupCheck (pUnbounded .topic 48 100 (pPolicy 100)) none) ==
  some .ceilingPolicyMismatch

#guard (profileSetupCheck (pUnbounded .topic 100 100 (pPolicy 100)) none).isOk

#guard (profileSetupCheck (pUnbounded .topic 100 60 (pPolicy 100)) none).isOk

#guard pErrOf (profileSetupCheck (pUnbounded .topic 100 100 ⟨pRawDep, [], []⟩) none) ==
  some .ceilingPolicyMismatch

-- WR9: evolved XCDR2 peer writer (extent 48) strictly between M_local + H = 44 and B = 56 fits
-- `outerCeiling` (56), whereas a 57-byte frame exceeds `B` and stops at `.encoding`.
private def pEvolEp : XCDR2.Endpoint :=
  { reader := [⟨"a", .u8, [], true, none⟩]
    alternatives := [[⟨"a", .u8, [], true, none⟩, ⟨"b", .u32, [], false, none⟩]]
    maxSize := 64 }

private def pEvolDep : UPProtocol.Wires.Rpc.Deployment :=
  ⟨none, [(0xf007, ⟨0xf004, 3, 2, none, none⟩)]⟩

private def pEvolComp : Composition XCDR2.Value :=
  ⟨xcdrContract pEvolEp 0xf004 false false, pEvolDep, 0xf007, .topic, 64, 56, none, none,
    ⟨pEvolDep, [(0xf007, 64)], []⟩⟩

#guard (profileSetupCheck pEvolComp none).isOk

#guard profileDeclaredMaxLength pEvolComp == some 44

#guard pEvolComp.outerCeiling == 56 && pEvolComp.admittedInputMax == 48

-- `req~ssr-e2e-client-refusal-named~3`: echo mismatch strictly precedes outer status mismatch.
private def pEchoCall : Call := ⟨0x7bf89893, ⟨42, 99⟩, 0⟩

private def pBadEchoAndStatus : Bytes :=
  writeBE 4 0xd3bf92a1 ++ writeBE 4 48 ++ writeBE 6 43 ++ writeBE 10 99 ++
  writeBE 4 0x7bf89893 ++ [3, 1] ++ writeBE 2 5 ++ [0] ++ List.replicate 15 0

#guard UPProtocol.Wires.Rpc.checkEcho pEchoCall pBadEchoAndStatus == some .wrongCall

-- Join keeps 48-bit counter (2^48 - 1) & 80-bit incarnation (2^80 - 1),
-- while `lost` saturates at u32.
private def pWideStamp : Stamp := ⟨2^48 - 1, 2^80 - 1⟩

private def pJoinRes : Result := ⟨.init, none, .join, 2^40, false⟩

#guard (account rustSlot pWideStamp pJoinRes).figures.join == some pWideStamp

#guard (account rustSlot pWideStamp pJoinRes).figures.lost == 2^32 - 1

-- The profile slot's cumulative figure follows the sealed sequence at `rustCeiling`.
#guard ([.exact 5, .unknown, .exact 2].foldl (Cumulative.add rustCeiling) {value := 2^32 - 3}) ==
  ({value := 2^32 - 1, saturated := true, incomplete := true} : Cumulative)

-- Vary CRC, numerical identity, all echoes and status on the same screened path.
private def svc : RawSource := ⟨"server.example",13107,3,2,257⟩

private def meth : RouteKey := ⟨.response,257,none,.explicitNone⟩

private def call : UPProtocol.Wires.Rpc.Client :=
  { tenure := ⟨257,7,1⟩, clientID := 42, deadline := 100, sent := ⟨4,10⟩
    plan := ⟨meth,[⟨"sender",svc,meth,.unconfigured⟩],.unconfigured⟩ }

private def responseComp := {pEvolComp with kind := .response, routeBound := 64}

private def goodReply : Reply := ⟨0xd3bf92a1,call.clientID,call.sent,0,.ok,0⟩

private def packet (r : Reply) (outer : Int32) : UPProtocol.Wires.Rpc.Packet :=
  let body := XCDR2.frame [5,0,0,0,1,0,0,0]
  let front := (replyHeader r (48 + body.length)).toOption.getD []
  ⟨front ++ writeBE 8 (crc (front ++ body)).toNat ++ body, svc, some outer, 0xf007, true⟩

private def screenAt99 (p : UPProtocol.Wires.Rpc.Packet)
    (created ttl : Option Nat) (c := call) :=
  receiveReplyArbitrated c ⟨call.tenure,true,true⟩ responseComp p
    ⟨some 99,created,ttl,true⟩ true

private def wrong := {goodReply with client := 0, sent := ⟨0,0⟩}

private def undeclared := packet {wrong with server := 0} 17

private def named (p : UPProtocol.Wires.Rpc.Packet) (why : UPProtocol.Wires.Rpc.Failure) : Bool :=
  let r := screenAt99 p none (some 0)
  r.result.bind pErrOf == some why && r.charge == some (UPProtocol.Wires.Rpc.debit meth why)

#guard named {undeclared with bytes := undeclared.bytes.set 40 0 |>.set 41 0} (.wire .corrupt)

#guard named undeclared (.wire .undeclaredID)

#guard
  let peer := {svc with authority := "second.example"}
  let others := call.plan.senders ++ [⟨"second",peer,meth,.unconfigured⟩]
  let c := {call with plan.senders := others}
  let p := packet {wrong with server := (deriveID meth peer).getD 0} 17
  let r := screenAt99 p none (some 0) c
  r.result.bind pErrOf == some (.wire .identityMismatch) &&
    r.charge == some (UPProtocol.Wires.Rpc.debit meth (.wire .identityMismatch))

#guard named (packet wrong 17) .misaddressed

#guard named (packet {goodReply with sent := ⟨0,0⟩} 17) .stale

#guard named (packet {goodReply with sent := ⟨0,10⟩} 17) .wrongCall

#guard named (packet goodReply 17) .outerStatus

private def evolved := packet goodReply 0

#guard evolved.bytes.length == 64 && profileDeclaredMaxLength responseComp == some 60 &&
  (screenAt99 evolved none (some 0)).result.bind Except.toOption == some (.value [[5]])

#guard [(some 88,some 10),(none,some 10),(some 88,none),(none,none)].all fun age =>
  let r := screenAt99 evolved age.1 age.2
  r.gates == [.membership,.time] && r.update.call.openCall &&
    r.result.bind pErrOf == some .responseAge

#guard (screenAt99 evolved none none {call with openCall := false}).tieDebit == some .late

#guard (screenAt99 evolved none none {call with tenure := ⟨257,8,2⟩}).tieDebit == some .late

-- Exercise a real evolved writer twice, at the first loss increment beyond u32.
private def topicKey : RouteKey := ⟨.publish,0x8001,none,.explicitNone⟩

private def pub := {svc with resource := 0x8001}

private def topicPlan : Plan := ⟨topicKey,[⟨"pub",pub,topicKey,.unconfigured⟩],.unconfigured⟩

private def topicArrival (counter : Nat) : Arrival :=
  let sender : E2E.Sender := ⟨.ofNat 32 ((deriveID topicKey pub).getD 0),1,2,counter+1,true⟩
  ⟨pub, (finish sender false (some (evolved.bytes.drop 48))).2.toOption.getD [],true,true⟩

private def receiveTopic (t : RustTable) (n : Nat) :=
  receiveValueBoundedChecked pEvolComp t (topicArrival n) 0xf007 true true

#guard (rustTable topicPlan (fun _ => .nonIncreasing) ⟨.qm,.e2e,.off⟩
    (fun _ => ⟨2,by decide,by decide⟩)).toOption.any fun t =>
  let first := receiveTopic t 0
  let next := RustTable.resume first.receipt.table (serialized_history _ _ _ _ _ _)
  let second := receiveTopic next (2^32 + 64)
  let figures := (second.receipt.table.cells ((deriveID topicKey pub).getD 0)).figures
  first.readback.bind Except.toOption == some [[5]] && second.readback.bind Except.toOption ==
    some [[5]] && figures.lost == 2^32 - 1 && figures.ceiling == rustCeiling

private def countedFmt : Format := ⟨.counted,0xf001,1,false,false⟩

#guard (bytesContract countedFmt).maximum == some (4 + (2^32 - 1))

#guard ((pBounded .topic 3 35 35).inner.encode [1,2,3]).isSome &&
  ((pBounded .topic 3 35 35).inner.encode [1,2,3,4]).isNone

private def wrongErrorBody (n : Nat) : UPProtocol.Wires.Rpc.Packet :=
  let r := {wrong with result := 1, status := .unknown, server := 0}
  let body := List.replicate n 1
  let front := (replyHeader r (48 + body.length)).toOption.getD []
  ⟨front ++ writeBE 8 (crc (front ++ body)).toNat ++ body,svc,some 17,0xf007,true⟩

#guard named (wrongErrorBody 1) (.wire .corrupt) &&
  named (wrongErrorBody 16) (.wire .corrupt) && named (wrongErrorBody 17) .encoding

end Serialized

end Wires

end Profile

end UPProtocol
