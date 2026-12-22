import UPProtocol.Spec.Execution.Subscription
import UPProtocol.Spec.Profile.Execution.Rpc
import UPProtocol.Spec.Safety.Startup
import UPProtocol.Spec.Transport.Translator
import UPProtocol.Spec.Wires.Lease
import UPProtocol.Spec.Wires.Rpc

/-!
# UPProtocolCI.BaselineDefects

Wave 0A v2 pre-repair baseline defect witnesses (Blueprint v2 section 2.1 witness protocol;
Condition C-5 closure C5-05, Astra-B B4, Fable F-6 and merge condition M-4).

Each section `….CIDefect<repair>` asserts, for one of the ten executable Wave 0B repairs, the
defective behaviour that the repair removes. Every guard here is true at baseline `7dc6a17`, so
this module builds, and each one reproduces its defect live in the compiled library.

Flip protocol. A section is paired with exactly one repair (`baseline_defect_section` in
`scripts/ci_gate_data.json`). Once its repair lands, the section no longer holds: the guard
evaluates to `false` or, after a signature change, no longer elaborates. The repair commit
therefore flips or retires exactly its own section, for example by negating the guard or
replacing it with the post-repair observation. `scripts/ci_gate.py --check-diff` permits a change
to a section only under that section's own `--repair`. Any other change to this file, including
to another repair's section or to code outside the sections, fails the gate. With
`--require-defect-flip`, a repair commit that leaves its section unchanged also fails.

By contrast, `UPProtocolCI.Witnesses` holds clean controls that must hold both before and after
every repair, and that file may never change in a repair commit.

No section exists for the five held repairs R2-WIR-08, R2-EXE-05, R2-EXE-08, R2-PRO-03 and
R2-PRO-05. Each section names its fixture source. Fixtures copied from `Thm` files are private
here, so this module imports Spec modules only.
-/

/-! #### R2-WIR-01 baseline defect.
A timely shutdown ends a bounded wait instead of leaving the pending frontier for the deadline.
Fixture after `batch-0b-wires/probes/Witness.lean` (`wir01_defect`). -/
namespace UPProtocol.Wires.Native.CIDefectR2_WIR_01
-- Flipped by R2-WIR-01 (Batch 0B). Baseline 7dc6a17 expectation, now false:
--   advance (.bounded ⟨10, some 10⟩ none) .shutdown == .cancelled
-- Repaired: shutdown is a notification, so the timely bounded wait stays pending.
#guard advance (.bounded ⟨10, some 10⟩ none) .shutdown == .pending
end UPProtocol.Wires.Native.CIDefectR2_WIR_01

/-! #### R2-WIR-02 baseline defect.
A provisional claim keeps the call open after its deadline (`t > D`) and on a failed clock read.
Fixture after `batch-0b-wires/probes/Witness.lean` (`wir02_defect`). -/
namespace UPProtocol.Wires.Rpc.CIDefectR2_WIR_02
open UPProtocol.Wires.E2E
private def key : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def plan : Plan := ⟨key, [], .unconfigured⟩
private def cl : Client :=
  { tenure := ⟨1, 7, 0⟩, plan := plan, clientID := 1, sent := ⟨0, 1⟩, deadline := 20,
    claimed := true }
-- Flipped by R2-WIR-02 (Batch 0B). Baseline 7dc6a17 expectation, now false:
--   (expire cl 21).call.openCall && (step (α := Unit) cl none .timer).call.openCall
-- Repaired: the expiring timer revokes the provisional claim and closes the call, both after
-- the deadline (`t > D`) and on a failed clock read.
#guard !(expire cl 21).call.openCall && !(expire cl 21).call.claimed &&
  !(step (α := Unit) cl none .timer).call.openCall &&
  !(step (α := Unit) cl none .timer).call.claimed
end UPProtocol.Wires.Rpc.CIDefectR2_WIR_02

/-! #### R2-WIR-07 baseline defect.
`postOnce` posts a count-2 charge, a charge whose bin does not match its cause and a clock-failure
charge. Fixture after `batch-0b-wires/probes/Witness.lean` (`wir07_defect`; all three observations,
conjoined). -/
namespace UPProtocol.Wires.Rpc.CIDefectR2_WIR_07
open UPProtocol.Wires.E2E
private def key : RouteKey := ⟨.response, 1, none, .explicitNone⟩
private def plan : Plan := ⟨key, [], .unconfigured⟩
private def h0 : ChargeHistory := {}
-- Flipped by R2-WIR-07 (Batch 0B). Baseline 7dc6a17 expectation, now false (each conjunct):
--   (postOnce h0 1 plan ⟨key, .ttl, counterFor .ttl, 2, .deferred⟩).ledger plan key
--       (.element .ttl) == 2 &&
--   (postOnce h0 1 plan ⟨key, .ttl, .membership, 1, .deferred⟩).ledger plan key .membership
--       == 1 &&
--   (postOnce h0 1 plan ⟨key, .clockFailure, counterFor .clockFailure, 1, .deferred⟩)
--       .chargedFrames == [1]
-- Repaired: none of the three charges is `Charge.unitEligible`, so each is refused before the
-- frame is recorded and changes nothing.
#guard (postOnce h0 1 plan ⟨key, .ttl, counterFor .ttl, 2, .deferred⟩).ledger plan key
    (.element .ttl) == 0 &&
  (postOnce h0 1 plan ⟨key, .ttl, .membership, 1, .deferred⟩).ledger plan key .membership == 0 &&
  (postOnce h0 1 plan ⟨key, .clockFailure, counterFor .clockFailure, 1, .deferred⟩).chargedFrames
    == []
end UPProtocol.Wires.Rpc.CIDefectR2_WIR_07

/-! #### R2-TRN-03 baseline defect.
(Q113) `driveForwardAnswer` takes a schedule independent of the service, so a retained answer is
re-offered at 1475 although the service stored its due time as 1480. Fixtures copied from
`UPProtocol/Thm/Transport/SomeIp.lean:197-226`; trace after
`batch-0c-transport/evidence-src/Witness.lean`. -/
namespace UPProtocol.Transport.SomeIp.CIDefectR2_TRN_03
private def method : Contract :=
  { server := ⟨"server",30500⟩, address := ⟨"service",3,1,1,7⟩, boundary := .cycle
    clients := [⟨⟨"client",1,1,1,0⟩,⟨"client",30501⟩,17⟩] }
private def request : Message :=
  { source := ⟨"client",1,1,1,0⟩, sink := some method.address, kind := .request
    priority := .cs4, ttl := some 500, id := ⟨0x3E87000,0x8000000000000011⟩ }
private def runtime (now : Nat) : Runtime :=
  { now, ctx := { server := method.server, remote := ⟨"client",30501⟩ } }
private def answerBytes (session : UInt8) : Bytes :=
  [0,3,0,7,0,0,0,8,0,17,0,session,1,1,0x80,0]
private def declaredFor (c : Contract) : Declared :=
  ⟨[⟨⟨c.address,0⟩,false,false,slotEncodings c⟩],slotEncodings c⟩
private def rpc (capacity : Nat) (cache : Cache := {}) : Deployment :=
  ⟨method,{ cache, classic := { config := { mapping := .zenoh } }, mechanism := .pull,
             bound := capacity },declaredFor method,rfl,rfl⟩
private def issue (s : Cache) (q : Message) (time : Nat) (result : Transfer) : Cache :=
  match prepare (rpc 4 s) (runtime time) q with
  | .error _ => s
  | .ok (d,t) => (settle method t d.tenure time result .accepted).2
private def openFwd : Cache := issue {} request 1000 .accepted
private def ansWire : Wire := (parse (answerBytes 1)).getD
  { service := 3, resource := 7, client := 17, session := 1, major := 1, kind := 0x80 }
private def free : Nat → Service → Service :=
  fun t sv => if t = 1475 then { sv with bound := 1 } else sv
private def s10 : Service := (rpc 0 openFwd).service
-- Flipped by R2-TRN-03 (Batch 0C). The repair removed the independent schedule argument, so the
-- baseline call no longer elaborates; it is migrated to the service's own `offerSchedule`.
-- Baseline 7dc6a17 expectation, now false on the migrated call:
--   (driveForwardAnswer method { interval := 5 } s10 (runtime 1470) ansWire free).2
--     == [1470, 1475]
-- Repaired: re-offers follow the stored 10 ms schedule (due 1480); 1475 is never attempted.
#guard (receiveAnswer method s10 (runtime 1470) ansWire).cache.reoffers.lookup 0 == some 1480 &&
  (driveForwardAnswer method s10 (runtime 1470) ansWire free).2 != [1470, 1475] &&
  (driveForwardAnswer method s10 (runtime 1470) ansWire free).2 == [1470, 1480, 1490, 1500, 1501]
end UPProtocol.Transport.SomeIp.CIDefectR2_TRN_03

/-! #### R2-EXE-02 baseline defect.
(Q150) the last pending client's departure sends a remote stop although direct client 7 is still
tracked. Fixture after `batch-0d-execution/evidence/BaselineWitness.lean` (`defectSeen`). -/
namespace UPProtocol.Execution.Subscription.CIDefectR2_EXE_02
private def directKey : Uri := ⟨"b", 80, 1, 2, 0⟩
private def bounded4 : Policy := { indefinite := false }
private def faster : Options := { expiry := some 5, period := some 10 }
-- Flipped by R2-EXE-02 (Batch 0D). Baseline 7dc6a17 expectation, now false:
--   sends (run bounded4 [.joinUri 7 directKey {}, .join 1 faster, .leave 1]) ==
--     [(.start, 0), (.stop, 1)]
-- Repaired: direct client 7 is still tracked, so the departure of the last peer client sends
-- no remote stop; the genuinely last pending client still stops.
#guard sends (run bounded4 [.joinUri 7 directKey {}, .join 1 faster, .leave 1]) ==
    [(.start, 0)] &&
  sends (run bounded4 [.join 1 faster, .leave 1]) == [(.start, 0), (.stop, 1)]
end UPProtocol.Execution.Subscription.CIDefectR2_EXE_02

/-! #### R2-PRO-12 baseline defect.
A stale cached `numbers` field refuses the declared sender's reply as an identity mismatch. Fixtures
copied from `UPProtocol/Thm/Profile/Execution/Rpc.lean:2332-2386`; trace after
`stale_numbers_no_false_identity_refusal` in the Batch 0E diff. -/
namespace UPProtocol.Profile.Execution.Rpc.CIDefectR2_PRO_12
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
private def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def pBare : Uri := { pMeth with host := "" }
private def pInv : Invocation := { method := pMeth, source := pSrc, micros := 10000 }
private def pProtInv : Invocation := { pInv with protectedRoute := true, localAuthority := "b" }
private def pAns : Response :=
  ⟨1, 0, pMeth, pSrc, 10, .cs4, some 0, some [1], none⟩
private def pPlan : Plan :=
  let key : RouteKey := ⟨.response,1,none,.named "b"⟩
  ⟨key,[⟨"server",rawFields pMeth,key,.name "b"⟩],.name "b"⟩
private def pTag : RequestTag := ⟨4,⟨2,3⟩⟩
private def rpcBytes (kind : Kind) (cap bound : Nat) (alloc detail : Bool := false) :
    UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let raw : UPProtocol.Wires.Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  let err := if detail then some raw else none
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    ⟨none,[(0xf001,⟨0xf002,2,1,err.map (·.grammarId),none⟩)]⟩
  ⟨UPProtocol.Wires.Serialized.bytesContract raw,dep,0xf001,kind,cap,bound,
    err,none,⟨dep,[(0xf001,cap)],[]⟩⟩
private def pWire : Composition := .serialized (rpcBytes .response 64 64)
private def pCfg : Protection := ⟨pMeth,"client",pPlan,⟨952193790,[952193790]⟩,pTag,pWire⟩
private def pBinding : Binding := { protection := some pCfg }
private def pBase (i : Invocation) (peer : Option PeerTie := none)
    (binding : Binding := pBinding) : ProfileSystem :=
  runProfile [(.both 100, .invoke false i peer binding), (.both 100, .act false 0 (.submit .ok))]
private def withCRC (head body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  head ++ UPProtocol.Wires.writeBE 8 (crc (head ++ body)).toNat ++ body
private def pReply (row status kind : Nat) (body : UPProtocol.Wires.Bytes)
    (tag : RequestTag := pTag) (server : Nat := 952193790) : UPProtocol.Wires.Bytes :=
  let be := UPProtocol.Wires.writeBE
  withCRC (be 4 server ++ be 4 (48 + body.length) ++ be 6 tag.sent.counter ++
    be 10 tag.sent.incarnation ++ be 4 tag.client ++ [3] ++ be 1 row ++ be 2 status ++
    be 1 kind ++ List.replicate 7 0) body
private def pEv (response : Response) (packet : UPProtocol.Wires.Bytes) : ArrivalEvidence :=
  { response, responseCreatedAt := 101, outer := some (.serialized 0xf001 packet true) }
private def pAbsent (code : RawCode) : ArrivalEvidence :=
  { response := { pAns with code := some code, body := none }, responseCreatedAt := 101,
    outer := none }
private def pAborted : Response := { pAns with code := some 10, body := none }
private def pAdv (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 3 10 k [])
private def pFinal (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 2 10 k [])
private def pOk : ArrivalEvidence := pEv pAns (pReply 0 0 0 [1])
private def pPlain : ArrivalEvidence :=
  { response := pAns, responseCreatedAt := 101, outer := some (.serialized 0 [1] true) }
private def pAll : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots false).bind ProfileSlot.outcome
private def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)
private def pExpired : Option ProfileEnd :=
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
private def sendTo (m : ProfileSystem) (e : ArrivalEvidence) (w : Nat := 102) : ProfileSystem :=
  stepProfile m (.both w) (.deliver false 0 e)
private def stale : ProfileSystem :=
  pBase pProtInv none { protection := some { pCfg with numbers := ⟨5, [5]⟩ } }
-- Flipped by R2-PRO-12 (Batch 0E). Baseline 7dc6a17 expectation, now false:
--   pOutcome (sendTo stale pOk) != pDelivOk &&
--     (sendTo stale pOk).ingress.identityMismatch == 1
-- Repaired: sender identity is bound from the validated plan, so the stale cached `numbers`
-- no longer refuses the declared sender's reply.
#guard pOutcome (sendTo stale pOk) == pDelivOk &&
  (sendTo stale pOk).ingress.identityMismatch == 0
end UPProtocol.Profile.Execution.Rpc.CIDefectR2_PRO_12

/-! #### R2-PRO-13 baseline defect.
The plain serialized identifier is an unbounded `Nat`, so `65536` is representable and a route
selecting it accepts a matching payload. Fixtures copied from
`UPProtocol/Thm/Profile/Execution/Rpc.lean:2332-2386`; trace after `plain_encoding_width`. -/
namespace UPProtocol.Profile.Execution.Rpc.CIDefectR2_PRO_13
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
private def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def pBare : Uri := { pMeth with host := "" }
private def pInv : Invocation := { method := pMeth, source := pSrc, micros := 10000 }
private def pProtInv : Invocation := { pInv with protectedRoute := true, localAuthority := "b" }
private def pAns : Response :=
  ⟨1, 0, pMeth, pSrc, 10, .cs4, some 0, some [1], none⟩
private def pPlan : Plan :=
  let key : RouteKey := ⟨.response,1,none,.named "b"⟩
  ⟨key,[⟨"server",rawFields pMeth,key,.name "b"⟩],.name "b"⟩
private def pTag : RequestTag := ⟨4,⟨2,3⟩⟩
private def rpcBytes (kind : Kind) (cap bound : Nat) (alloc detail : Bool := false) :
    UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let raw : UPProtocol.Wires.Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  let err := if detail then some raw else none
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    ⟨none,[(0xf001,⟨0xf002,2,1,err.map (·.grammarId),none⟩)]⟩
  ⟨UPProtocol.Wires.Serialized.bytesContract raw,dep,0xf001,kind,cap,bound,
    err,none,⟨dep,[(0xf001,cap)],[]⟩⟩
private def pWire : Composition := .serialized (rpcBytes .response 64 64)
private def pCfg : Protection := ⟨pMeth,"client",pPlan,⟨952193790,[952193790]⟩,pTag,pWire⟩
private def pBinding : Binding := { protection := some pCfg }
private def pBase (i : Invocation) (peer : Option PeerTie := none)
    (binding : Binding := pBinding) : ProfileSystem :=
  runProfile [(.both 100, .invoke false i peer binding), (.both 100, .act false 0 (.submit .ok))]
private def withCRC (head body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  head ++ UPProtocol.Wires.writeBE 8 (crc (head ++ body)).toNat ++ body
private def pReply (row status kind : Nat) (body : UPProtocol.Wires.Bytes)
    (tag : RequestTag := pTag) (server : Nat := 952193790) : UPProtocol.Wires.Bytes :=
  let be := UPProtocol.Wires.writeBE
  withCRC (be 4 server ++ be 4 (48 + body.length) ++ be 6 tag.sent.counter ++
    be 10 tag.sent.incarnation ++ be 4 tag.client ++ [3] ++ be 1 row ++ be 2 status ++
    be 1 kind ++ List.replicate 7 0) body
private def pEv (response : Response) (packet : UPProtocol.Wires.Bytes) : ArrivalEvidence :=
  { response, responseCreatedAt := 101, outer := some (.serialized 0xf001 packet true) }
private def pAbsent (code : RawCode) : ArrivalEvidence :=
  { response := { pAns with code := some code, body := none }, responseCreatedAt := 101,
    outer := none }
private def pAborted : Response := { pAns with code := some 10, body := none }
private def pAdv (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 3 10 k [])
private def pFinal (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 2 10 k [])
private def pOk : ArrivalEvidence := pEv pAns (pReply 0 0 0 [1])
private def pPlain : ArrivalEvidence :=
  { response := pAns, responseCreatedAt := 101, outer := some (.serialized 0 [1] true) }
private def pAll : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots false).bind ProfileSlot.outcome
private def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)
private def pExpired : Option ProfileEnd :=
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
private def sendTo (m : ProfileSystem) (e : ArrivalEvidence) (w : Nat := 102) : ProfileSystem :=
  stepProfile m (.both w) (.deliver false 0 e)
-- Flipped by R2-PRO-13 (Batch 0E). The identifier is now a `Basics.Id16` (`Fin 65536`): the
-- literal `.serialized 65536` wraps to identifier 0 instead of selecting 65536. Baseline
-- 7dc6a17 expectation, now false:
--   (PlainWire.serialized 65536).encoding == 65536 &&
--   pOutcome (sendTo (pBase pInv none { plain := .serialized 65536 })
--     { pPlain with outer := some (.serialized 65536 [1] true) }) == pDelivOk
-- Repaired: 65536 is unrepresentable and the checked selection refuses it; the widest
-- representable identifier 65535 still selects a route that accepts a matching payload, and
-- that route does not accept an outer identifier of 65536.
#guard (PlainWire.serialized 65536).encoding != 65536 &&
  PlainWire.serialized? 65536 == none &&
  (PlainWire.serialized? 65535).map PlainWire.encoding == some 65535 &&
  pOutcome (sendTo (pBase pInv none { plain := .serialized 65535 })
    { pPlain with outer := some (.serialized 65535 [1] true) }) == pDelivOk &&
  pOutcome (sendTo (pBase pInv none { plain := .serialized 65535 })
    { pPlain with outer := some (.serialized 65536 [1] true) }) != pDelivOk
end UPProtocol.Profile.Execution.Rpc.CIDefectR2_PRO_13

/-! #### R2-PRO-14 baseline defect.
A failed clock read keys the expiry by the presented alias instead of the resolved method. Fixtures
copied from `UPProtocol/Thm/Profile/Execution/Rpc.lean:2332-2386`; trace after
`clock_failure_keyed_by_resolved_method`. -/
namespace UPProtocol.Profile.Execution.Rpc.CIDefectR2_PRO_14
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
private def pSrc : Uri := ⟨"a", 5, 1, 1, 0⟩
private def pMeth : Uri := ⟨"b", 7, 1, 1, 1⟩
private def pBare : Uri := { pMeth with host := "" }
private def pInv : Invocation := { method := pMeth, source := pSrc, micros := 10000 }
private def pProtInv : Invocation := { pInv with protectedRoute := true, localAuthority := "b" }
private def pAns : Response :=
  ⟨1, 0, pMeth, pSrc, 10, .cs4, some 0, some [1], none⟩
private def pPlan : Plan :=
  let key : RouteKey := ⟨.response,1,none,.named "b"⟩
  ⟨key,[⟨"server",rawFields pMeth,key,.name "b"⟩],.name "b"⟩
private def pTag : RequestTag := ⟨4,⟨2,3⟩⟩
private def rpcBytes (kind : Kind) (cap bound : Nat) (alloc detail : Bool := false) :
    UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let raw : UPProtocol.Wires.Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  let err := if detail then some raw else none
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    ⟨none,[(0xf001,⟨0xf002,2,1,err.map (·.grammarId),none⟩)]⟩
  ⟨UPProtocol.Wires.Serialized.bytesContract raw,dep,0xf001,kind,cap,bound,
    err,none,⟨dep,[(0xf001,cap)],[]⟩⟩
private def pWire : Composition := .serialized (rpcBytes .response 64 64)
private def pCfg : Protection := ⟨pMeth,"client",pPlan,⟨952193790,[952193790]⟩,pTag,pWire⟩
private def pBinding : Binding := { protection := some pCfg }
private def pBase (i : Invocation) (peer : Option PeerTie := none)
    (binding : Binding := pBinding) : ProfileSystem :=
  runProfile [(.both 100, .invoke false i peer binding), (.both 100, .act false 0 (.submit .ok))]
private def withCRC (head body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  head ++ UPProtocol.Wires.writeBE 8 (crc (head ++ body)).toNat ++ body
private def pReply (row status kind : Nat) (body : UPProtocol.Wires.Bytes)
    (tag : RequestTag := pTag) (server : Nat := 952193790) : UPProtocol.Wires.Bytes :=
  let be := UPProtocol.Wires.writeBE
  withCRC (be 4 server ++ be 4 (48 + body.length) ++ be 6 tag.sent.counter ++
    be 10 tag.sent.incarnation ++ be 4 tag.client ++ [3] ++ be 1 row ++ be 2 status ++
    be 1 kind ++ List.replicate 7 0) body
private def pEv (response : Response) (packet : UPProtocol.Wires.Bytes) : ArrivalEvidence :=
  { response, responseCreatedAt := 101, outer := some (.serialized 0xf001 packet true) }
private def pAbsent (code : RawCode) : ArrivalEvidence :=
  { response := { pAns with code := some code, body := none }, responseCreatedAt := 101,
    outer := none }
private def pAborted : Response := { pAns with code := some 10, body := none }
private def pAdv (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 3 10 k [])
private def pFinal (k : Nat) : ArrivalEvidence := pEv pAborted (pReply 2 10 k [])
private def pOk : ArrivalEvidence := pEv pAns (pReply 0 0 0 [1])
private def pPlain : ArrivalEvidence :=
  { response := pAns, responseCreatedAt := 101, outer := some (.serialized 0 [1] true) }
private def pAll : Pass :=
  { ready := [.request, .result, .callback], waiting := [], nonwaiting := true }
private def pOutcome (m : ProfileSystem) : Option ProfileEnd :=
  (m.slots false).bind ProfileSlot.outcome
private def pDelivOk : Option ProfileEnd := some (.delivered ⟨0, some [1], none, none, none⟩)
private def pExpired : Option ProfileEnd :=
  some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
private def sendTo (m : ProfileSystem) (e : ArrivalEvidence) (w : Nat := 102) : ProfileSystem :=
  stepProfile m (.both w) (.deliver false 0 e)
private def aliased : ProfileSystem :=
  stepProfile (sendTo (pBase { pInv with method := pBare, localAuthority := "b" })
    { pPlain with outer := some (.serialized 1 [1] true) }) (.wallFailed 106) .closeDue
-- Flipped by R2-PRO-14 (Batch 0E). Baseline 7dc6a17 expectation, now false:
--   faultObservation aliased pBare .deadlineClockFailure == 1 &&
--     faultObservation aliased pMeth .deadlineClockFailure == 0 && ...
-- Repaired: the clock-failure expiry is keyed by the resolved method, not the presented alias.
#guard faultObservation aliased pBare .deadlineClockFailure == 0 &&
  faultObservation aliased pMeth .deadlineClockFailure == 1 &&
  aliased.ingress.deadlineClockFailures == 1
end UPProtocol.Profile.Execution.Rpc.CIDefectR2_PRO_14

/-! #### R2-SAF-03 baseline defect.
(Q191) with both claims unestablished on route 12, `buildErrors` names only the recovery refusal and
drops the throughput refusal. Fixtures copied from `UPProtocol/Thm/Safety/Startup.lean:1924-1969`;
trace after the Batch 0F regression. -/
namespace UPProtocol.Safety.Regression.CIDefectR2_SAF_03

/-- Fixture timing with a finite detection bound. -/
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

/-- Fixture functional settings. -/
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }

/-- Fixture part and package revisions. -/
private def parts : List Source := [.package 7 2, .part 8 3]

/-- An assured route with established timing and assurance support. -/
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

/-- A revision-bound compatibility statement from the supplier. -/
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }

/-- Fixture evidence that passes every Locked check. -/
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }

/-- A Locked setup that enters runtime mode. -/
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def dualClaimRoute : Route := { route with recovery := some 10, throughput := some 4 }
private def dualClaimSetup : Setup := { setup with mode := .report, routes := [dualClaimRoute] }
-- Flipped by R2-SAF-03 (Batch 0F). Baseline 7dc6a17 expectation, now false:
--   buildErrors dualClaimSetup == [(.route 12, .recovery 10)]
-- Repaired: both refused claims on route 12 are named, recovery and throughput.
#guard buildErrors dualClaimSetup == [(.route 12, .recovery 10), (.route 12, .throughput 4)]
end UPProtocol.Safety.Regression.CIDefectR2_SAF_03

/-! #### R2-SAF-06 baseline defect.
(Cov-4 A05/A06) `advance` returns only a `Cause`: provider 4 and provider 17 failures are
indistinguishable, route 12 is lost on zero depth, and report-capacity shortage equals physical
placement failure. Fixtures copied from `UPProtocol/Thm/Safety/Startup.lean:1924-1969`; trace after
the Batch 0F regression. -/
namespace UPProtocol.Safety.Regression.CIDefectR2_SAF_06

/-- Fixture timing with a finite detection bound. -/
private def timing : Timing :=
  { clock := ⟨1, 65535⟩, binding := .pull true, deadline := 1024, latency := 24,
    resolution := 2, publication := some 10 }

/-- Fixture functional settings. -/
private def qos : QoS :=
  { depth := 1, priority := .cs4, reliable := true, dropOldest := false, timing := some timing }

/-- Fixture part and package revisions. -/
private def parts : List Source := [.package 7 2, .part 8 3]

/-- An assured route with established timing and assurance support. -/
private def route : Route :=
  { routeId := 12, key := 19, requested := qos, offered := qos, finite := some (.response 182),
    endingSources := ⟨some (some (.declared 1)), none⟩, endingContext := some (1, .eligible),
    responseBound := some 182, assurance := some .asilB, assessed := some .asilB,
    budget := some 1134, sources := parts, fact := none, contexts := [6],
    timingSupport := { phases := .given [1], reset := .given (.scope 3),
                       faults := .given [5, 7], configuration := .given (.package 7 2),
                       record := .given (.part 8 3, .established) },
    assuranceSupport := { configuration := .given (.package 7 2),
                          record := .given (.package 7 2, .established) } }

/-- A revision-bound compatibility statement from the supplier. -/
private def compat : CompatRecord :=
  { package := .package 7 2, releaser := .supported, components := [.part 8 3], contexts := [6] }

/-- Fixture evidence that passes every Locked check. -/
private def evidence : Evidence :=
  { declared := parts, graph := some parts, members := some parts, asil := true,
    packages := [{ id := 7, revision := 2, authority := some .supported }],
    level := some .b, compatibility := [.package 7 2], compatRecords := [compat],
    certificates := [⟨12, .timing (.response 182), route.timingSupport, [6, 7]⟩,
      ⟨12, .assurance .asilB, route.assuranceSupport, [6, 7]⟩] }

/-- A Locked setup that enters runtime mode. -/
private def setup : Setup :=
  { mode := .locked, routes := [route], evidence, capacity := 4096, provider := 4,
    reachability := [⟨.route 12, .release, 77, [1], [1, 2]⟩],
    operations := [1, 2].map (fun op =>
      ⟨.package 7 2, .supported, .part 8 3, .route 12, .release, 77, op⟩),
    contract := .package 7 2, utcNs := some 0, releaseDay := 0, check := ⟨4, .package 7 2, true⟩,
    placed := true }
private def zeroDepthRoute : Route := { route with requested.depth := 0, offered.depth := 0 }
-- Flipped by R2-SAF-06 (Batch 0F). `advance` now returns an `AdvanceError` instead of a bare
-- `Cause`, so the baseline `some .depth` is migrated to the structured diagnosis (RT-03).
-- Baseline 7dc6a17 expectations, now false:
--   advance (.init 0) (.enter 0 { setup with check := { setup.check with passed := false } }) ==
--       advance (.init 0) (.enter 0 { setup with provider := 17 }) &&
--     advance (.init 0) (.enter 0 { setup with routes := [zeroDepthRoute] }) ==
--       (.init 1, some .depth)
--   advance (.init 0) (.enter 0 { unplaced with capacity := c - 1 }) ==
--     advance (.init 0) (.enter 0 { unplaced with capacity := c })
-- Repaired: the failing provider (4 versus 17) is named, route 12 and its queue-depth setter
-- are kept on zero depth, and report-capacity shortage differs from physical placement failure.
#guard advance (.init 0) (.enter 0 { setup with check := { setup.check with passed := false } }) !=
    advance (.init 0) (.enter 0 { setup with provider := 17 }) &&
  (advance (.init 0) (.enter 0 { setup with check := { setup.check with passed := false } })).2.map
    (·.provider) == some (some 4) &&
  (advance (.init 0) (.enter 0 { setup with provider := 17 })).2.map (·.provider) ==
    some (some 17) &&
  advance (.init 0) (.enter 0 { setup with routes := [zeroDepthRoute] }) ==
    (.init 1, some { subject := .route 12, cause := .depth, diagnosis := .setter .queueDepth })
#guard
  let unplaced := { setup with placed := false }
  let c := requiredCapacity unplaced
  advance (.init 0) (.enter 0 { unplaced with capacity := c - 1 }) !=
    advance (.init 0) (.enter 0 { unplaced with capacity := c }) &&
  (advance (.init 0) (.enter 0 { unplaced with capacity := c - 1 })).2.map
    (fun e => (e.subject == .setup, e.cause == .storage, e.diagnosis == .setter .reportCapacity))
    == some (true, true, true) &&
  (advance (.init 0) (.enter 0 { unplaced with capacity := c })).2.map
    (fun e => (e.subject == .transport, e.cause == .storage,
      e.diagnosis == .nonSetter .placementFailed)) == some (true, true, true)
end UPProtocol.Safety.Regression.CIDefectR2_SAF_06
