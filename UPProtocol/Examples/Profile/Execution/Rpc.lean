-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Profile.Execution.Rpc

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Profile.Execution.Rpc`

Relocated from `UPProtocol.Thm.Profile.Execution.Rpc` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc

section SourceBindingTraces
open UPProtocol.Wires.E2E
open UPProtocol.Wires.Serialized
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Sender

set_option maxRecDepth 9000 in
private def orderKey : RouteKey := ⟨.request, 1, some ⟨"ecusrv", 1, 1, 1, 1⟩, .named "ecusrv"⟩

set_option maxRecDepth 9000 in
private def orderComp : UPProtocol.Wires.Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment :=
    { native := none, serialized := [(0xF010, ⟨0xF001, Codec.raw.grammar, 1, none, none⟩)] }
  { inner :=
      { valid := true, encoding := 0xF001, grammar := Codec.raw.grammar, version := 1,
        minimum := 0, maximum := some 16, maxInput := some 16, grammarMax := some 16,
        allocateWrite := false, allocateRead := false, encode := fun bs => some bs,
        decode := fun bs => some bs, binding := ⟨0xF001, Codec.raw.grammar, 1⟩ }
    deployment := dep, outer := 0xF010, kind := .request, maxExtent := 100, routeBound := 100,
    policy := { deployment := dep, ceilings := [(0xF010, 100)] } }

set_option maxRecDepth 9000 in
private def orderReceiver : Option Receiver := do
  let role : SendingRole :=
    ⟨"srv", ⟨.response, 1, none, .named "ecusrv"⟩, ⟨"ecusrv", 1, 1, 1, 1⟩, .name "ecusrv"⟩
  let responder ← (openBoundResponder role none).toOption
  let plan : Plan :=
    { key := orderKey
      senders := [⟨"cli", ⟨"ecucli", 2, 1, 1, 0⟩, orderKey, .name "ecucli"⟩]
      configured := .name "ecusrv" }
  let table ← (rustTable plan (fun _ => .counter) ⟨.qm, .e2e, .off⟩
    (fun _ => ⟨1, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized orderComp⟩

set_option maxRecDepth 9000 in
/-- A request to the protected method from the given source authority. -/
private def orderRequest (host : String) (payload : Option Payload) : ServerRequest :=
  { id := 1, method := ⟨"ecusrv", 1, 1, 1, 1⟩, source := ⟨host, 2, 1, 1, 0⟩, createdAt := 10,
    ttl := 100, payload := payload }

set_option maxRecDepth 9000 in
private def orderDecision (host : String) (payload : Option Payload) : Option ServerDecision :=
  orderReceiver.map fun rx =>
    (screenServer (some 20) (some rx) (.serialized 0) (orderRequest host payload)).decision

-- A declared sender whose authority `BAD/HOST` binds no numbers. An absent
-- payload is `unprotected` (`UNAUTHENTICATED`) and a corrupt E2E image is `corrupt`
-- (`DATA_LOSS`), exactly as for the bindable sender `ecucli`; neither is the `INVALID_ARGUMENT`
-- encoding refusal. An oversized image is still the route preflight. Authority normalization
-- does not reduce in the kernel, so this fixture is evaluated; the order itself is proved
-- for every receiver in `unprotected_precedes_source_binding` and `unbound_source_decision`.
set_option maxRecDepth 9000 in
#guard
  let corrupt := some (Payload.serialized 0xF010 (List.replicate 48 0) true)
  let oversize := some (Payload.serialized 0xF010 (List.replicate 200 0) true)
  orderReceiver.isSome &&
    orderReceiver.map (·.admitsSource ⟨"BAD/HOST", 2, 1, 1, 0⟩) == some true &&
    orderDecision "ecucli" none == some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" none == some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" (some (.serialized 0xF011 [] true)) ==
      some ⟨.unprotected, some .unprotected, .silent⟩ &&
    orderDecision "BAD/HOST" corrupt ==
      some ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩ &&
    orderDecision "ecucli" corrupt == some ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩ &&
    orderDecision "BAD/HOST" oversize == some ⟨.preflightFailed, some .encoding, .silent⟩ &&
    ServerAdmitVerdict.unprotected.localCode == .unauthenticated &&
    (ServerAdmitVerdict.wireRefused .corrupt).localCode == .dataLoss &&
    ServerAdmitVerdict.preflightFailed.localCode == .invalidArgument

end SourceBindingTraces

private def plainFailure (parsed : Option ReceivedStatus) (body : Option Bytes) :
    ArrivalEvidence :=
  { response :=
      { id := 2, reqid := 1, source := ⟨"ecusrv", 1, 1, 1, 1⟩, sink := ⟨"ecucli", 2, 1, 1, 0⟩,
        ttl := 0, priority := .cs4, code := some 3, body := body, parsed := parsed }
    responseCreatedAt := 10, outer := none }

private def plainCall : Request :=
  { id := 1, start := 0, method := ⟨"ecusrv", 1, 1, 1, 1⟩, source := ⟨"ecucli", 2, 1, 1, 0⟩,
    ttl := 200, priority := .cs4, payload := none, protectedRoute := false }

/-- The plain client path. A non-OK response without a body completes on its
status alone, and one that fabricates a diagnostic its body does not carry is refused as
corrupt. -/
theorem plain_error_diagnostic_regression :
    let binding : Binding := { exactReceivers := false, protection := none, plain := .serialized 0 }
    checkPlain binding plainCall (plainFailure none none) (some 20) = .terminal ∧
    checkPlain binding plainCall
      (plainFailure (some ⟨3, some "forged", [[0xDE, 0xAD]]⟩) none) (some 20) =
        .refused .wireCorrupt := by
  decide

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

#guard pOutcome (sendTo (pBase pProtInv) pOk) == pDelivOk

set_option maxRecDepth 6000 in
/-- CRC-checked response completes the call. -/
theorem checked_packet_success : pOutcome (sendTo (pBase pProtInv) pOk) = pDelivOk := by
  decide +kernel

section PacketTraces

set_option maxRecDepth 6000 in
/-- All six timer orderings plus a split batch on one pending no-peer call. -/
theorem deadline_equality_all_orders :
    let s1 := pBase pProtInv
    let c := ClockSample.both 110
    let timer : ProfileEvent := .act false 0 .closeDeadline
    let ok : ProfileEvent := .deliver false 0 pOk
    let empty := stepInstant s1 c []
    let timersOnly := stepInstant s1 c [.closeDue, timer]
    let refused := stepInstant s1 c [timer, .deliver false 0 (pAbsent 0), .closeDue]
    let advisory := stepInstant s1 c [.closeDue, .deliver false 0 (pAdv 3), timer]
    let cancel := stepInstant s1 c [.closeDue, timer, .act false 0 (.abandon {})]
    let o1 := stepInstant s1 c [.closeDue, timer, ok]
    let o2 := stepInstant s1 c [timer, .closeDue, ok]
    let o3 := stepInstant s1 c [ok, .closeDue, timer]
    let o4 := stepInstant s1 c [ok, timer, .closeDue]
    let o5 := stepInstant s1 c [timer, ok, .closeDue]
    let o6 := stepInstant s1 c [.closeDue, ok, timer]
    let splitBatch := stepInstant (stepInstant s1 c [timer]) c [.closeDue, ok]
    let after := stepInstant empty (ClockSample.both 111) []
    pOutcome empty = none ∧ pOutcome timersOnly = none ∧
    pOutcome refused = none ∧ pOutcome advisory = none ∧
    (advisory.slots false).bind ProfileSlot.lastAdvisory = some 3 ∧
    pOutcome cancel = some .abandoned ∧
    pOutcome o1 = pDelivOk ∧ pOutcome o2 = pDelivOk ∧ pOutcome o3 = pDelivOk ∧
    pOutcome o4 = pDelivOk ∧ pOutcome o5 = pDelivOk ∧ pOutcome o6 = pDelivOk ∧
    pOutcome splitBatch = pDelivOk ∧
    (o1.slots false).bind ProfileSlot.logicalClosedAt = some 110 ∧
    pOutcome after = pExpired ∧
    (after.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (after.slots false).bind ProfileSlot.timeoutDiag = some .deadline := by decide +kernel

set_option maxRecDepth 6000 in
/-- Clock domains, all on full
`stepProfile` executions:
1. A failed wall read with a rolled-back monotonic value (99 after 100) expires the pending call,
   counts one deadline-clock failure and no frame refusal; later recovery cannot revive it and the
   recovered success counts as late.
2. A failed wall read with a valid monotonic value does the same.
3. An ordinary wall-clock backward adjustment while monotonic advances is NOT rollback.
4. A rolled-back monotonic value with a readable wall is a failed monotonic read: the step still
   runs (the success is accepted), and `monoNow` is not rolled back.
5. Abandon at `D + 1` still commits `DeadlineExceeded`. -/
theorem clock_domains_failed_read_and_rollback :
    let s1 := pBase pProtInv
    let rollFail := stepProfile s1 ⟨some 99, none⟩ .closeDue
    let recovered := stepProfile rollFail (ClockSample.both 106) (.deliver false 0 pOk)
    let failedRead := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let wallAdjust := stepProfile (stepProfile s1 (ClockSample.both 105)
      (.deliver false 0 (pAbsent 14))) ⟨some 106, some 102⟩ (.deliver false 0 pOk)
    let monoBack := stepProfile s1 ⟨some 99, some 103⟩ (.deliver false 0 pOk)
    let dueClosed := stepProfile s1 (ClockSample.both 111) (.act false 0 (.abandon {}))
    pOutcome rollFail = pExpired ∧
    (rollFail.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    rollFail.ingress.deadlineClockFailures = 1 ∧
    rollFail.ingress.totalClientRefusals = 0 ∧
    rollFail.routeFaults pMeth .deadlineClockFailure = 1 ∧
    pOutcome recovered = pExpired ∧ recovered.ingress.lateResponses = 1 ∧
    pOutcome failedRead = pExpired ∧ failedRead.ingress.deadlineClockFailures = 1 ∧
    failedRead.ingress.wireExpired = 0 ∧ failedRead.ingress.wallClockInvalid = 0 ∧
    pOutcome wallAdjust = pDelivOk ∧
    pOutcome monoBack = pDelivOk ∧ monoBack.monoNow = 100 ∧
    pOutcome dueClosed = pExpired := by decide +kernel

set_option maxRecDepth 6000 in
/-- A failed clock still serves the caller: after a clock-failure expiry, observe
with a still-unreadable wall serves the committed result (no observation time); cleanup and
lease drop with unreadable wall make the slot reusable. After a good-sample success, observation
and cleanup, a lease drop with a failed sample frees the lease. A concurrent failed deadline read
is ordered before an arrival in the same step: the call expires and the arrival counts as late,
with no frame refusal. -/
theorem clock_failure_still_serves_caller :
    let s1 := pBase pProtInv
    let failed := stepProfile s1 (ClockSample.wallFailed 105) .closeDue
    let obs := stepProfile failed (ClockSample.wallFailed 106) (.act false 0 .observe)
    let cleaned := stepProfile obs (ClockSample.wallFailed 107) (.act false 0 (.cleanup pAll))
    let dropped := stepProfile cleaned (ClockSample.wallFailed 108) (.act false 0 .dropLease)
    let good := runProfile [(ClockSample.both 100, .invoke false pProtInv none pBinding),
      (ClockSample.both 100, .act false 0 (.submit .ok)),
      (ClockSample.both 102, .deliver false 0 pOk),
      (ClockSample.both 103, .act false 0 .observe),
      (ClockSample.both 104, .act false 0 (.cleanup pAll))]
    let goodDrop := stepProfile good (ClockSample.wallFailed 105) (.act false 0 .dropLease)
    let concurrent := stepProfile s1 (ClockSample.wallFailed 105) (.deliver false 0 pOk)
    (obs.slots false).bind ProfileSlot.observed =
      some (ProfileDelivery.ofUCode .deadlineExceeded) ∧
    (obs.slots false).bind ProfileSlot.observedAt = none ∧
    (cleaned.slots false).map ProfileSlot.owned = some [] ∧
    (dropped.slots false).map slotAvailable = some true ∧
    (goodDrop.slots false).map ProfileSlot.leaseHeld = some false ∧
    (goodDrop.slots false).map slotAvailable = some true ∧
    pOutcome concurrent = pExpired ∧ concurrent.ingress.lateResponses = 1 ∧
    concurrent.ingress.wallClockInvalid = 0 ∧ concurrent.ingress.wireExpired = 0 := by
  decide +kernel

set_option maxRecDepth 6000 in
/-- Expiry diagnostic precedence: an advisory followed by an ordinary refusal and
then a failed clock read names the advisory, with cause `clockReadFailed`; the same history
expiring strictly after `D` names the same advisory. With only an ordinary refusal, a failed read
names that refusal; with no history, expiry alone. -/
theorem expiry_diagnostic_precedence_trace :
    let s1 := pBase pProtInv
    let hist := stepProfile (stepProfile s1 (ClockSample.both 102) (.deliver false 0 (pAdv 5)))
      (ClockSample.both 103) (.deliver false 0 (pAbsent 16))
    let viaClock := stepProfile hist (ClockSample.wallFailed 104) .closeDue
    let viaDeadline := stepProfile hist (ClockSample.both 111) .closeDue
    let ordOnly := stepProfile (stepProfile s1 (ClockSample.both 102)
      (.deliver false 0 (pAbsent 16))) (ClockSample.wallFailed 104) .closeDue
    let bare := stepProfile s1 (ClockSample.wallFailed 104) .closeDue
    (viaClock.slots false).bind ProfileSlot.timeoutDiag = some (.verifiedAdvisory 5) ∧
    (viaClock.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    (viaDeadline.slots false).bind ProfileSlot.timeoutDiag = some (.verifiedAdvisory 5) ∧
    (viaDeadline.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (ordOnly.slots false).bind ProfileSlot.timeoutDiag =
      some (.ordinaryRefusal (.unprotected 16)) ∧
    (bare.slots false).bind ProfileSlot.timeoutDiag = some .deadline := by decide +kernel

set_option maxRecDepth 6000 in
/-- Owner release follows use state: a cleanup naming all owners ready on a
pending call frees nothing, and a later result still completes it. After delivery and before
observation with a live lease, only request storage is freed; result and callback storage stay
charged until observation. The slot is reusable only after the lease drops. -/
theorem owner_release_follows_use_state :
    let s1 := pBase pProtInv
    let early := stepProfile s1 (ClockSample.both 101) (.act false 0 (.cleanup pAll))
    let done := stepProfile early (ClockSample.both 102) (.deliver false 0 pOk)
    let partly := stepProfile done (ClockSample.both 103) (.act false 0 (.cleanup pAll))
    let lateArr := stepProfile partly (ClockSample.both 104) (.deliver false 0 pOk)
    let observed := stepProfile lateArr (ClockSample.both 105) (.act false 0 .observe)
    let full := stepProfile observed (ClockSample.both 106) (.act false 0 (.cleanup pAll))
    let reuse := stepProfile full (ClockSample.both 107) (.act false 0 .dropLease)
    (early.slots false).map ProfileSlot.owned = some [.request, .result, .callback] ∧
    pOutcome done = pDelivOk ∧
    (partly.slots false).map ProfileSlot.owned = some [.result, .callback] ∧
    lateArr.ingress.lateResponses = 1 ∧
    (lateArr.slots false).map ProfileSlot.owned = some [.result, .callback] ∧
    (full.slots false).map ProfileSlot.owned = some [] ∧
    (full.slots false).map slotAvailable = some false ∧
    (reuse.slots false).map slotAvailable = some true := by decide +kernel

end PacketTraces

section MoreTraces

set_option maxRecDepth 6000 in
private def peer : PeerTie := ⟨pMeth,7⟩

set_option maxRecDepth 6000 in
private def pMember : Binding :=
  let decl : Relation := ⟨"server",rawFields pBare,pPlan.key,.name "b"⟩
  { pBinding with protection := some { pCfg with plan := { pPlan with senders := [decl] } } }

set_option maxRecDepth 6000 in
/-- Both half-pair adapter inputs are invalid. Neither full-pair mismatch can write a
diagnostic or reach age or membership. A complete match succeeds. -/
theorem defeats_wrong_inc_and_order :
    let tied := pBase pProtInv (some peer)
    let good := { pOk with peer := some peer }
    let wrongId := { pOk with
      peer := some ⟨pSrc,7⟩, rawSource := pBare
      ageRead := .separate none }
    let badInc := { pOk with peer := some ⟨pMeth,8⟩ }
    let afterWrong := sendTo tied badInc
    let afterDue := stepProfile afterWrong (.both 111) .closeDue
    let afterId := sendTo tied wrongId
    (parsePeer none (some 7)).toOption = none ∧
    (parsePeer (some pMeth) none).toOption = none ∧
    (parsePeer (some pMeth) (some 7)).toOption = some (some peer) ∧
    (afterWrong.slots false).bind ProfileSlot.lastOrdinary = none ∧
    afterWrong.ingress.peerTieMismatch = 1 ∧ afterId.ingress.peerTieMismatch = 1 ∧
    afterId.ingress.totalClientRefusals = 1 ∧
    (afterId.slots false).bind ProfileSlot.lastOrdinary = none ∧
    (afterDue.slots false).bind ProfileSlot.timeoutDiag = some .deadline ∧
    pOutcome (sendTo tied good) = pDelivOk := by decide +kernel

set_option maxRecDepth 6000 in
/-- Only configured authority completion may change the raw source. Exact membership comes
from the matched method. Excluded senders get a single owner handoff before any age read. -/
theorem sender_and_membership_order :
    let raw := { pOk with rawSource := pBare }
    let bad := { raw with rawSource := { pBare with resource := 2 } }
    let accepted := pBase pProtInv none pMember
    let mismatch := sendTo accepted bad
    let fail := sendTo (pBase pProtInv) { raw with ageRead := .separate none }
    let returned := stepInstant fail (.both 104) [.returnFrame 0,.returnFrame 0]
    pOutcome (sendTo accepted raw) = pDelivOk ∧ pOutcome mismatch = none ∧
    mismatch.ingress.unrelatedResponses = 1 ∧
    (mismatch.slots false).bind ProfileSlot.lastOrdinary = none ∧
    fail.ingress.undeclaredSource = 1 ∧ fail.ingress.totalClientRefusals = 1 ∧
    fail.ingress.wallClockInvalid = 0 ∧
    (fail.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .membership) ∧
    fail.returns.charged = [(0,.client pMeth 1)] ∧ returned.returns.charged = [] ∧
    returned.returns.released = [(0,.client pMeth 1)] := by decide +kernel

set_option maxRecDepth 6000 in
/-- The age clock can fail independently. The deadline clock still applies to TTL-zero copies. -/
theorem zero_ttl_and_single_header_ttl :
    let base := pBase pInv
    let z := { pPlain with response := { pAns with ttl := 0 }, ageRead := .separate none }
    let old := sendTo base { pPlain with responseCreatedAt := 90 }
    let dead := stepProfile base (.wallFailed 102) (.deliver false 0 z)
    let refused := sendTo base { z with outer := some (.serialized 0 [] false) }
    pOutcome (sendTo base z) = pDelivOk ∧ pOutcome old = none ∧ old.ingress.wireExpired = 1 ∧
    (old.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .wireExpired) ∧
    pOutcome dead = pExpired ∧ dead.ingress.deadlineClockFailures = 1 ∧
    dead.ingress.lateResponses = 1 ∧ dead.ingress.wireExpired = 0 ∧
    refused.ingress.wireCorrupt = 1 ∧ refused.ingress.wireExpired = 0 := by decide +kernel

set_option maxRecDepth 6000 in
/-- Failure of the age sample refuses the frame and leaves a later copy eligible. -/
theorem separate_age_read_reachable :
    let failed := sendTo (pBase pProtInv) { pOk with ageRead := .separate none }
    pOutcome failed = none ∧ failed.ingress.wallClockInvalid = 1 ∧
    failed.ingress.deadlineClockFailures = 0 ∧
    (failed.slots false).bind ProfileSlot.lastOrdinary = some (.preWire .wallClockInvalid) ∧
    pOutcome (sendTo failed pOk 103) = pDelivOk := by decide +kernel

set_option maxRecDepth 6000 in
/-- Plain failure, permitted absence, missing payload and present wire failure are distinct.
The protected path rejects a valid CRC with the wrong status or request tag. -/
theorem plain_wire_refusal_and_protected_mismatch_rejected :
    let plain := pBase pInv
    let prot := pBase pProtInv
    let corrupt := sendTo plain { pPlain with outer := some (.serialized 0 [1] false) }
    let missing := sendTo plain (pAbsent 0)
    let enc := sendTo plain { pPlain with outer := some (.serialized 1 [1] true) }
    let mis := sendTo prot (pEv pAns (pReply 2 10 1 []))
    let echo := sendTo prot (pEv pAns (pReply 0 0 0 [1] ⟨4,⟨3,3⟩⟩))
    let fake := sendTo prot { pOk with response := { pAns with body := some [2] } }
    let noHeader := sendTo prot (pAbsent 0)
    pOutcome corrupt = none ∧ corrupt.ingress.wireCorrupt = 1 ∧
    pOutcome missing = none ∧ missing.ingress.missingPayload = 1 ∧ enc.ingress.encoding = 1 ∧
    pOutcome (sendTo (pBase { pInv with allowAbsentPayload := true }) (pAbsent 0)) =
      some (.delivered { code := 0 }) ∧
    pOutcome (sendTo plain (pAbsent (-7))) = some (.delivered { code := -7 }) ∧
    pOutcome mis = none ∧ mis.ingress.statusMismatch = 1 ∧ echo.ingress.echoMismatch = 1 ∧
    pOutcome fake = none ∧ fake.ingress.wireCorrupt = 1 ∧
    noHeader.ingress.unprotectedResponses = 1 ∧
    (noHeader.slots false).bind ProfileSlot.lastOrdinary = some (.unprotected 0) := by
  decide +kernel

set_option maxRecDepth 6000 in
/-- Illegal status and control combinations cannot be supplied by a verdict.
The bytes below have a correct CRC even on the invalid rows. -/
theorem protected_out_of_range_rejected :
    let base := pBase pProtInv
    let st17 := pEv { pAns with code := some 17 } (pReply 1 17 0 [])
    let neg := pEv { pAns with code := some (-1) } (pReply 1 65535 0 [])
    let bad := [pFinal 8, pAdv 0, pAdv 8, st17, neg]
    validRefusalKind 8 = false ∧ validRefusalKind 7 = true ∧ validRefusalKind 0 = false ∧
    bad.all (fun e =>
      let m := sendTo base e
      (pOutcome m).isNone && m.ingress.wireCorrupt == 1 &&
        ((m.slots false).bind ProfileSlot.lastAdvisory).isNone) = true ∧
    pOutcome (sendTo base (pFinal 7)) =
      some (.delivered { code := 10, finalRefusalKind := some 7 }) ∧
    pOutcome (sendTo (pBase pInv) st17) = some (.delivered { code := 17, bytes := some [1] }) := by
  decide +kernel

set_option maxRecDepth 6000 in
private def diagnostic (d : ReceivedStatus) : ArrivalEvidence :=
  let bs := UPProtocol.Wires.Protobuf.status d.toBasics
  pEv { pAns with code := some 3, body := some bs, parsed := some d }
    (pReply 1 3 0 (bs.map UInt8.toBitVec))

set_option maxRecDepth 6000 in
/-- Header-only failure is valid. Missing and wrong-encoding outer responses never run
verification. A diagnostic must be parsed from the exact retained body. -/
theorem protected_diagnostics_bound_to_response :
    let cfg := { pCfg with wire := .serialized (rpcBytes .response 64 64 false true) }
    let details := pBase pProtInv none { protection := some cfg }
    let d3 : ReceivedStatus := ⟨3,some "bad arg",[]⟩
    let d7 : ReceivedStatus := ⟨7,some "perm denied",[]⟩
    let injected := { (diagnostic d3) with
      response := { (diagnostic d3).response with parsed := some d7 } }
    let rejected := sendTo details injected
    let base := pBase pProtInv
    let empty := pEv { pAns with code := some 3, body := none } (pReply 1 3 0 [])
    let forged := { empty with response := { empty.response with parsed := some d3 } }
    let absent := sendTo base (pAbsent 3)
    let wrong := sendTo base { empty with outer := some (.serialized 1 (pReply 1 3 0 []) true) }
    pOutcome rejected = none ∧ rejected.ingress.wireCorrupt = 1 ∧
    pOutcome (sendTo details (diagnostic d3)) = some (.delivered
      ⟨3,some (UPProtocol.Wires.Protobuf.status d3.toBasics),some d3,none,none⟩) ∧
    pOutcome (sendTo details (diagnostic d7)) = some (.delivered
      ⟨3,some (UPProtocol.Wires.Protobuf.status d7.toBasics),none,some d7,none⟩) ∧
    pOutcome (sendTo base empty) = some (.delivered { code := 3 }) ∧
    pOutcome (sendTo base forged) = none ∧ absent.ingress.unprotectedResponses = 1 ∧
    wrong.ingress.unprotectedResponses = 1 ∧ pOutcome wrong = none ∧ pOutcome absent = none ∧
    pOutcome (sendTo base { (pFinal 7) with outer := none }) = none ∧
    ((sendTo base { (pAdv 3) with outer := none }).slots false).bind
      ProfileSlot.lastAdvisory = none := by decide +kernel

set_option maxRecDepth 6000 in
/-- Two caller outputs survive subsequent refusal and expiry. -/
theorem advisories_and_observation :
    let m := stepInstant (pBase pProtInv) (.both 103)
      [.deliver false 0 (pAdv 3), .act false 0 .observe, .deliver false 0 (pAdv 5),
        .act false 0 .observe, .deliver false 0 (pAbsent 16)]
    let seen := stepProfile m (.both 111) (.act false 0 .observe)
    let failed := stepProfile m (.wallFailed 104) (.act false 0 .observe)
    pOutcome m = none ∧
    (m.slots false).map ProfileSlot.advisories =
      some [(.outOfWindow,pAborted),(.contended,pAborted)] ∧
    (seen.slots false).bind ProfileSlot.observed =
      some (ProfileDelivery.ofUCode .deadlineExceeded) ∧
    (seen.slots false).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.verifiedAdvisory 5)) ∧
    (failed.slots false).bind ProfileSlot.observedReason =
      some (.expiry .clockReadFailed (.verifiedAdvisory 5)) := by decide +kernel

set_option maxRecDepth 6000 in
/-- Exact zero applies to this handoff only. Peer loss and zero reports commit named errors.
Reports for earlier generations and substitutes are inert. -/
theorem reports_and_peer_loss :
    let exactBase := pBase pProtInv (some peer) { pBinding with exactReceivers := true }
    let ordinary := pBase pProtInv (some peer)
    let report := fun m gen event => stepProfile m (.both 103) (.act false gen (.report event))
    let absent := report exactBase 0 (.exact 0 0)
    let lost := report ordinary 0 (.peerFailure peer)
    let during := sendTo ordinary { (pAbsent 10) with
      peer := some peer
      lostDuringCheck := some peer }
    let ok := { pOk with peer := some peer }
    let seen := stepProfile absent (.both 104) (.act false 0 .observe)
    let keep := report (sendTo exactBase ok) 0 (.exact 0 0)
    (seen.slots false).bind ProfileSlot.observedReason = some (.localFailure .noServer) ∧
    (seen.slots false).bind ProfileSlot.observed = some (ProfileDelivery.ofUCode .unavailable) ∧
    (lost.slots false).bind ProfileSlot.localFailure = some .peerLost ∧
    (during.slots false).bind ProfileSlot.localFailure = some .peerLost ∧
    during.ingress.unprotectedResponses = 1 ∧
    (sendTo during ok 104).ingress.lateResponses = 1 ∧
    (sendTo lost ok 104).ingress.lateResponses = 1 ∧
    (sendTo absent ok 104).ingress.lateResponses = 1 ∧ pOutcome keep = pDelivOk ∧
    pOutcome (report ordinary 0 (.exact 0 0)) = none ∧
    pOutcome (report exactBase 0 (.estimate 0)) = none ∧
    pOutcome (report exactBase 0 (.exact 0 1)) = none ∧
    pOutcome (report exactBase 0 (.exact 1 0)) = none ∧
    pOutcome (report exactBase 1 (.exact 0 0)) = none ∧
    pOutcome (report ordinary 0 (.restart ⟨pMeth,6⟩)) = none ∧
    (report ordinary 0 (.restart ⟨pMeth,8⟩)).ingress.totalClientRefusals = 0 ∧
    ((report ordinary 0 (.restart ⟨pMeth,8⟩)).slots false).bind ProfileSlot.localFailure =
      some .peerLost ∧
    pOutcome (report ordinary 0 (.peerFailure ⟨pMeth,8⟩)) = none := by decide +kernel

set_option maxRecDepth 6000 in
/-- TTL zero, method validation and rounded range failure remain distinct before traffic. -/
theorem named_validation_failure :
    let check := fun inv => stepProfile (pBase inv) (.both 101) (.act false 0 .observe)
    let zero := check { pInv with micros := 0 }
    let bad := check { pInv with method := pSrc }
    let large := check { pInv with micros := 4294967295001 }
    let small := check { pInv with micros := 1 }
    (zero.slots false).bind ProfileSlot.observed = some (ProfileDelivery.ofUCode .invalidArgument) ∧
    (zero.slots false).bind ProfileSlot.observedReason = some (.localFailure .zeroTtl) ∧
    (bad.slots false).bind ProfileSlot.observedReason = some (.localFailure .method) ∧
    (large.slots false).bind ProfileSlot.observedReason = some (.localFailure .ttlRange) ∧
    zero.traffic = [] ∧ bad.traffic = [] ∧ large.traffic = [] ∧
    small.traffic.map Request.ttl = [1] := by decide +kernel

set_option maxRecDepth 6000 in
/-- At equality the earlier of abandonment and acceptance wins. Both abandon actions
consume the lease. Only a completed return pass and an ended call permit reuse. -/
theorem competing_terminal_orders :
    let m := pBase pProtInv
    let abandon := ProfileEvent.act false 0 (.abandon pAll)
    let accept := ProfileEvent.deliver false 0 pOk
    let a := stepInstant m (.both 110) [abandon,accept]
    let b := stepInstant m (.both 110) [accept,abandon]
    let later := stepProfile b (.both 111) (.invoke false pInv)
    pOutcome a = some .abandoned ∧ a.ingress.lateResponses = 1 ∧
    pOutcome b = pDelivOk ∧ (a.slots false).map slotAvailable = some true ∧
    (b.slots false).map slotAvailable = some true ∧ later.next = 2 := by decide +kernel

set_option maxRecDepth 6000 in
/-- Single entry and unified ledger: every arrival enters through `deliver` -> `deliverIngress`,
and each refusal debits exactly its own cause, flat and route-keyed. -/
theorem single_entry_and_unified_ledger :
    let s0 := pBase pProtInv
    let lateSys := stepProfile s0 (ClockSample.both 111) .closeDue
    let afterLate := stepProfile lateSys (ClockSample.both 112) (.deliver false 0 pOk)
    let unprotSys := stepProfile s0 (ClockSample.both 102)
      (.deliver false 0 (pAbsent 16))
    let unrelEv : ArrivalEvidence :=
      { response := { pAns with reqid := 99 }, responseCreatedAt := 101,
        outer := pOk.outer }
    let unrelSys := stepProfile s0 (ClockSample.both 102) (.deliver false 0 unrelEv)
    afterLate.ingress.lateResponses = 1 ∧
    afterLate.ingress.totalClientRefusals = 1 ∧
    afterLate.routeFaults pMeth (.client .late) = 1 ∧
    afterLate.routeFaults pMeth (.client .unprotected) = 0 ∧
    unprotSys.ingress.unprotectedResponses = 1 ∧
    unprotSys.ingress.totalClientRefusals = 1 ∧
    unprotSys.routeFaults pMeth (.client .unprotected) = 1 ∧
    unrelSys.ingress.unrelatedResponses = 1 ∧
    unrelSys.ingress.totalClientRefusals = 1 := by decide +kernel

set_option maxRecDepth 6000 in
/-- Saturating route-keyed fault observation: with an exact ghost total already at
`2^32 − 1`, a further late response raises the exact total to `2^32` while the observed counter
stays at `2^32 − 1`; below the ceiling an increment is observed. -/
theorem fault_observation_saturates :
    let s0 := stepProfile (pBase pProtInv) (ClockSample.both 111) .closeDue
    let full := { s0 with routeFaults := fun _ _ => faultCeiling }
    let afterFull := stepProfile full (ClockSample.both 112) (.deliver false 0 pOk)
    let afterLow := stepProfile s0 (ClockSample.both 112) (.deliver false 0 pOk)
    afterFull.routeFaults pMeth (.client .late) = 2 ^ 32 ∧
    faultObservation afterFull pMeth (.client .late) = 2 ^ 32 - 1 ∧
    faultObservation afterLow pMeth (.client .late) = 1 := by decide +kernel

set_option maxRecDepth 6000 in
/-- Empty-instant regression: `stepInstant _ clk []` keeps a pending call at
`D = 110` pending, expires it at `111`, debits a failed wall read (`wallFailed 105`) once with zero
frame charges, is idempotent under repeated identical samples, and ensures recovery at wall `109`
never revives either expired call. -/
theorem empty_instant_regression :
    let s1 := pBase pProtInv
    let at110 := stepInstant s1 (ClockSample.both 110) []
    let at111 := stepInstant s1 (ClockSample.both 111) []
    let at111Again := stepInstant at111 (ClockSample.both 111) []
    let revAfter111 := stepInstant at111 (ClockSample.both 109) [.deliver false 0 pOk]
    let fail105 := stepInstant s1 (ClockSample.wallFailed 105) []
    let fail105Again := stepInstant fail105 (ClockSample.wallFailed 105) []
    let revAfterFail := stepInstant fail105 (ClockSample.both 109) [.deliver false 0 pOk]
    pOutcome at110 = none ∧
    pOutcome at111 = pExpired ∧
    (at111.slots false).bind ProfileSlot.expiryCause = some .deadlinePassed ∧
    (at111.slots false).bind ProfileSlot.logicalClosedAt = some 110 ∧
    at111.ingress.totalClientRefusals = 0 ∧
    at111Again = at111 ∧
    pOutcome revAfter111 = pExpired ∧ revAfter111.ingress.lateResponses = 1 ∧
    pOutcome fail105 = pExpired ∧
    (fail105.slots false).bind ProfileSlot.expiryCause = some .clockReadFailed ∧
    fail105.ingress.deadlineClockFailures = 1 ∧
    fail105.ingress.totalClientRefusals = 0 ∧
    fail105.routeFaults pMeth .deadlineClockFailure = 1 ∧
    fail105Again = fail105 ∧
    pOutcome revAfterFail = pExpired ∧ revAfterFail.ingress.lateResponses = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    by simpa [stepInstant] using closeAllDue_idem _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simpa [stepInstant] using closeAllDue_idem _ _,
    ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 6000 in
/-- Distinguish valid empty success data from an empty or absent physical image. The CRC
check rejects a modified result even if the outer status still agrees. -/
theorem retained_image_controls :
    let base := pBase pProtInv
    let empty := pEv { pAns with body := some [] } (pReply 0 0 0 [])
    let fake := pEv { pAns with body := some [] } []
    let forged := pEv pAborted ((pReply 3 10 5 []).set 29 2)
    let first := sendTo base forged
    let twice := sendTo first forged 103
    pOutcome (sendTo base empty) = some (.delivered { code := 0, bytes := some [] }) ∧
    (sendTo base fake).ingress.wireCorrupt = 1 ∧
    (sendTo base { empty with outer := none }).ingress.unprotectedResponses = 1 ∧
    pOutcome twice = none ∧ twice.ingress.wireCorrupt = 2 ∧
    twice.routeFaults pMeth (.client .wireCorrupt) = 2 ∧
    twice.returns.charged = [(1,.client pMeth 1),(0,.client pMeth 1)] := by decide +kernel

set_option maxRecDepth 6000 in
/-- Each pending call expires once. Recovery and repeated failures cannot double count. -/
theorem two_pending_failed_read :
    let start := stepInstant {} (.both 100) [.invoke false pInv,.invoke true pInv]
    let failed := stepInstant start (.wallFailed 101) [.closeDue,.closeDue]
    let again := stepProfile failed (.wallFailed 102) .closeDue
    pOutcome again = pExpired ∧ (again.slots true).bind ProfileSlot.outcome = pExpired ∧
    again.ingress.deadlineClockFailures = 2 ∧ again.ingress.totalClientRefusals = 0 ∧
    again.routeFaults pMeth .deadlineClockFailure = 2 := by decide +kernel

set_option maxRecDepth 6000 in
/-- A valid-looking copy cannot start an unsent or reused tenure. -/
theorem transfer_boundary :
    let openCall := stepProfile {} (.both 100) (.invoke false pProtInv none pBinding)
    let before := sendTo openCall pOk
    let pre := stepProfile before (.both 103) (.act false 0 (.submit .ok))
    let win := sendTo pre pOk 104
    let next := stepInstant win (.both 105) [.act false 0 (.abandon pAll), .invoke false pInv]
    let late := sendTo next pOk 106
    before.ingress.preSendResponses = 1 ∧ pOutcome before = none ∧
    pOutcome win = pDelivOk ∧ late.ingress.lateResponses = 1 ∧ pOutcome late = none ∧
    (late.slots false).bind ProfileSlot.lastOrdinary = none := by decide +kernel

end MoreTraces

section ServerTraces
open UPProtocol.Wires

set_option maxRecDepth 9000 in
private def layout : Native.Identity := ⟨"value",16,8,.scalar .u64 2 16,"abi",true⟩

set_option maxRecDepth 9000 in
private def agreement : Native.Agreement :=
  { route := "method", expected := layout, built := layout, encoding := 0xf002
    release := some ⟨layout,0xf002,[⟨0,16⟩],"e2e-native-v1"⟩
    peerGeneration := 7, deployment := ⟨some 0xf002,[]⟩
    path := .direct ⟨some 2,2,false,2⟩, copyService := none }

set_option maxRecDepth 9000 in
private theorem agreement_ok : Native.setup agreement 48 = none := by
  simp (disch := decide) [Native.setup, Native.setupFor, agreement, layout, Native.extent,
    Native.offset, Native.flatten, guard, Native.completeFor, Native.NativeProfile.v1,
    Native.width, Native.readable,
    List.mergeSort_of_pairwise, ite_eq_left, Native.supportedHeader, Native.eligiblePath,
    Native.Trust.eligible] <;> decide

set_option maxRecDepth 9000 in
private def context19 : UPProtocol.Profile.Wires.Native.ProfileContext :=
  { record := ⟨UPProtocol.Profile.Wires.Native.profileName,0xf002,some 0xf002⟩
    domain := .rustOnly, ports := ⟨2,some 2,2,some .oneWay,false⟩, addressLimit := 4096
    peerWriter := some ⟨layout,7,none⟩ }

set_option maxRecDepth 9000 in
private def completeChecks : UPProtocol.Profile.Wires.Native.ValueEvidence :=
  ⟨true,true,true,true,true,true⟩

set_option maxRecDepth 9000 in
private def image (src : Uri) (bs : UPProtocol.Wires.Bytes) (writer : Bool)
    (checks : UPProtocol.Profile.Wires.Native.ValueEvidence := completeChecks) : Payload :=
  .native
    { packet := ⟨bs,rawFields src,some 0,0xf002,true⟩, base := 8, capacity := 64
      writer := if writer then some { identity := layout, generation := 7 } else none
      generation := 7, initialized := bs.length, exclusive := true, records := .owned } checks

set_option maxRecDepth 9000 in
private def nativeCall : ProfileSystem :=
  let cfg := { pCfg with wire := .native agreement context19 agreement_ok }
  pBase pProtInv none { protection := some cfg }

set_option maxRecDepth 9000 in
private def valueBody : UPProtocol.Wires.Bytes := List.replicate 16 1

set_option maxRecDepth 9000 in
private def nativeEv (p : Payload) : ArrivalEvidence :=
  { pOk with
    response := { pAns with body := some (innerBytes valueBody) }
    outer := some p }

set_option maxRecDepth 9000 in
/-- RN9. At H=48, A=8, N=16 the two permitted extents are 48 and 64.
The first failed check on each copy wins its debit. Expiry reports the second failure. -/
theorem shape_agreement_then_expiry :
    let first := sendTo nativeCall (nativeEv (image pMeth (List.replicate 56 0) false))
    let next := sendTo first (nativeEv (image pMeth (List.replicate 64 0) false)) 103
    let seen := stepProfile next (.both 111) (.act false 0 .observe)
    (first.slots false).bind ProfileSlot.lastOrdinary = some (.payload (.native .shape)) ∧
    next.ingress.nativeShape = 1 ∧ next.ingress.nativeAgreement = 1 ∧
    next.routeFaults pMeth (.client .nativeShape) = 1 ∧
    next.routeFaults pMeth (.client .nativeAgreement) = 1 ∧
    next.ingress.totalClientRefusals = 2 ∧ next.ingress.wireCorrupt = 0 ∧
    next.ingress.unprotectedResponses = 0 ∧ pOutcome next = none ∧
    (seen.slots false).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload (.native .agreement)))) := by
  decide +kernel

set_option maxRecDepth 9000 in
/-- The missing Value check is post-wire and counts as shape, never E2E. -/
theorem unchecked_value_stays_open :
    let bytes := pReply 0 0 0 valueBody
    let failed := sendTo nativeCall (nativeEv (image pMeth bytes true {}))
    let success := sendTo failed (nativeEv (image pMeth bytes true)) 103
    pOutcome failed = none ∧ failed.ingress.nativeShape = 1 ∧
    failed.ingress.totalClientRefusals = 1 ∧
    (failed.slots false).bind ProfileSlot.lastOrdinary = some (.payload (.native .unchecked)) ∧
    pOutcome success = some (.delivered { code := 0, bytes := some (innerBytes valueBody) }) := by
  decide +kernel

set_option maxRecDepth 9000 in
private def rKey : RouteKey := ⟨.request,1,some (rawFields pMeth),.explicitNone⟩

set_option maxRecDepth 9000 in
private def rId : Nat := 2432509981

set_option maxRecDepth 9000 in
private def altId : Nat := 3237291388

set_option maxRecDepth 9000 in
private def rTag : RequestTag := ⟨rId,⟨2,3⟩⟩

set_option maxRecDepth 9000 in
private def serialCodec : RequestCodec :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none,[(0xf001,⟨0xf002,2,1,none,none⟩)]⟩
  .serialized ⟨Serialized.bytesContract ⟨.raw,0xf002,1,false,true⟩,dep,0xf001,.request,64,64,
      none,none,⟨dep,[(0xf001,64)],[]⟩⟩

set_option maxRecDepth 9000 in
private def nativeCodec : RequestCodec := .native agreement context19 agreement_ok

set_option maxRecDepth 9000 in
private def startReceiver (wire : RequestCodec) (strict : Bool) : Option Receiver := do
  let dest := rawFields pMeth
  let other := rawFields { pSrc with host := "alternate" }
  let plan : Plan := ⟨rKey,[⟨"client",rawFields pSrc,rKey,.unconfigured⟩,
    ⟨"other",other,rKey,.unconfigured⟩],.unconfigured⟩
  let role : UPProtocol.Profile.Wires.Sender.SendingRole :=
    ⟨"server",⟨.response,1,none,.explicitNone⟩,dest,.unconfigured⟩
  let t ← (UPProtocol.Profile.Wires.Rpc.rustTable plan
    (fun _ => if strict then .counter else .nonIncreasing)
    ⟨.asil,.e2e,if strict then .locked else .off⟩ (fun _ => ⟨2,by decide,by decide⟩)).toOption
  let r ← (UPProtocol.Profile.Wires.Sender.openBoundResponder role none).toOption
  return ⟨r,t,wire⟩

set_option maxRecDepth 9000 in
private def preparedReceiver (rx : Receiver) (older held : Bool) : Receiver :=
  let t := rx.current
  let s : Stamp := ⟨3,4⟩
  let start := if older then UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.transact t.table rId s).table (.step rId s t.checked) else t
  let lock := UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.acquire start.table rId s).table (.lock rId s start.checked)
  { rx with current := if held then lock else start }

set_option maxRecDepth 9000 in
private def server (kind : ResultType := .record) (wire : RequestCodec := serialCodec)
    (strict : Bool := true) (older held : Bool := false) : ProfileSystem :=
  let rx := (startReceiver wire strict).map (preparedReceiver · older held)
  stepProfile { receiver := rx } (.both 100) (.register pMeth kind)

set_option maxRecDepth 9000 in
private def plainServer (wire : PlainWire := .serialized 0) : ProfileSystem :=
  stepProfile { plain := wire } (.both 100) (.register pMeth .record)

set_option maxRecDepth 9000 in
private def policy : Replay.Policy := ⟨.request,false,false,⟨2,by decide,by decide⟩⟩

set_option maxRecDepth 9000 in
private def xWire : ServerWire :=
  ⟨.serialized (rpcBytes .request 64 64 true),⟨rId,[rId,altId]⟩,policy,.init,none,none,none⟩

set_option maxRecDepth 9000 in
private def xNative : ServerWire := { xWire with wire := .native agreement context19 agreement_ok }

set_option maxRecDepth 9000 in
private def requestBytes (id : Nat) (body : UPProtocol.Wires.Bytes) : UPProtocol.Wires.Bytes :=
  withCRC (originHeader ⟨BitVec.ofNat 32 id,2,0,3⟩ (BitVec.ofNat 32 (48 + body.length)) true) body

set_option maxRecDepth 9000 in
private def requestPayload (id : Nat := rId) (decoded : Bool := true) : Payload :=
  .serialized 0xf001 (requestBytes id [42]) decoded

set_option maxRecDepth 9000 in
private def srv : ServerRequest :=
  { id := 0, method := pMeth, source := pSrc, createdAt := 100, ttl := 10
    protection := some xWire, payload := some (requestPayload rId) }

set_option maxRecDepth 9000 in
private def plainSrv : ServerRequest :=
  { srv with protection := none, payload := some (.serialized 0 [42] true) }

set_option maxRecDepth 9000 in
private def acceptAt (m : ProfileSystem) (req : ServerRequest) (w : Nat := 105)
    (send : Bool := true) : ProfileSystem :=
  stepProfile m (.both w) (.serverAdmit req send)

set_option maxRecDepth 9000 in
#guard let t := acceptAt (plainServer (.serialized 0)) { plainSrv with id := 1, ttl := 0 }
       let u := acceptAt t { plainSrv with id := 5, ttl := 0 }
       let v := acceptAt u { plainSrv with id := 7 }
       let z := stepProfile v (.both 105) (.serverComplete (.success [42]))
       z.serverAnswers.map (fun a => (a.response.reqid, a.response.id)) ==
         [(1,3), (5,7), (7,9)]

set_option maxRecDepth 9000 in
/-- Absence and an undeclared encoding are unprotected on both compositions.
Present zero bytes must reach the applicable shape or header gate. -/
theorem protected_request_empty :
    let ns := { srv with protection := some xNative, payload := some (image pSrc [] false) }
    let ss := { srv with payload := some (.serialized 0xf001 [] true) }
    let serial := stepInstant (server .record) (.both 105)
      [.serverAdmit { srv with payload := none },
       .serverAdmit { srv with payload := plainSrv.payload }, .serverAdmit ss]
    let t := stepInstant { serial with receiver := startReceiver nativeCodec true } (.both 105)
      [.serverAdmit { ns with payload := none },
       .serverAdmit { ns with payload := plainSrv.payload }, .serverAdmit ns]
    t.dispatched = [] ∧ t.serverAnswers = [] ∧ t.ingress.serverUnprotected = 4 ∧
    t.ingress.serverNativeShape = 1 ∧ t.ingress.serverWireCorrupt = 1 ∧
    t.ingress.totalServerRefusals = 6 ∧ t.returns.charged.length = 6 := by decide +kernel

set_option maxRecDepth 9000 in
/-- Absent and TTL-zero protected requests remain silent. An admitted handler echoes
the client tag and serializes the declared Empty result to a present zero-length body. -/
theorem ordered_server_admission_and_completion :
    let tr := stepInstant (server .empty) (.both 105)
      [.serverAdmit { srv with payload := none }, .serverAdmit { srv with ttl := 0 } false,
       .serverAdmit { srv with id := 2 }, .serverComplete (.success [3])]
    tr.dispatched = [2] ∧ tr.ingress.serverUnprotected = 1 ∧
    tr.ingress.serverWireRefusals = 0 ∧ tr.ingress.serverZeroTtl = 1 ∧
    tr.ingress.totalServerRefusals = 2 ∧ tr.ingress.serverUnsentAnswers = 0 ∧
    tr.serverAnswers = [⟨⟨1,2,pMeth,pSrc,10,.cs4,some 0,some [],none⟩,
      some rTag,none,true,none⟩] ∧ tr.answerNext = 1 := by decide +kernel

set_option maxRecDepth 9000 in
/-- Matched checks precede capacity on both free and occupied handlers. -/
theorem busy_and_free_admission :
    let m := server .record
    let plain := plainServer (.serialized 0)
    let busy := acceptAt m { srv with id := 3 }
    let occupied := acceptAt plain { plainSrv with id := 3 }
    let zero := { plainSrv with id := 7, ttl := 0 }
    let check := fun st pt =>
      let z := acceptAt pt zero
      let expired := acceptAt st srv 111
      let p := acceptAt st { srv with ttl := 0 }
      z.ingress.serverZeroTtl == 1 && z.serverAnswers.map (·.response.code) == [some 3] &&
        expired.ingress.serverExpired == 1 && expired.serverAnswers.isEmpty &&
        p.ingress.serverZeroTtl == 1 && p.serverAnswers.isEmpty
    check m plain = true ∧ check busy occupied = true ∧ (acceptAt m srv).dispatched = [0] ∧
    (acceptAt busy srv).dispatched = [3] ∧
    (acceptAt busy srv).serverAnswers.map ServerAnswer.wireRefusal =
      [some (.advisory,.repeated)] ∧
    (acceptAt occupied plainSrv).dispatched = [3] ∧
    (acceptAt occupied plainSrv).refusals = [.resourceExhausted] ∧
    (acceptAt occupied plainSrv).ingress.totalServerRefusals = 0 := by decide +kernel

set_option maxRecDepth 9000 in
/-- Each control uses actual replay history. Contention on an otherwise final older
request is advisory. The occupied-slot test supplies no finality flag. -/
theorem server_refusal_answers_table :
    let expired := acceptAt (server .record) srv 120
    let clock := stepProfile expired (.wallFailed 121) (.serverAdmit srv)
    let first := stepInstant clock (.both 105)
      [.serverAdmit { srv with ttl := 0 }, .serverAdmit { srv with payload := plainSrv.payload },
       .serverAdmit { srv with payload := some (.serialized 0xf001 [] true) },
       .serverAdmit { srv with payload := some (requestPayload altId) }]
    let n := acceptAt (server .record nativeCodec) { srv with
      protection := some xNative, payload := some (image pSrc (List.replicate 56 0) false) }
    let plain := acceptAt (plainServer (.serialized 0)) { plainSrv with ttl := 0 } 105 false
    let tr := stepInstant first (.both 105)
      [.serverAdmit { srv with payload := some (requestPayload 9) },
       .serverAdmit { srv with payload := some (requestPayload rId false) }]
    let stale := acceptAt (server .record serialCodec false true) srv
    let final := acceptAt (server .record serialCodec true true) srv
    let held := acceptAt (server .record serialCodec true true true) srv
    let states := [plain,tr,n,stale,final,held]
    let answers := states.flatMap ProfileSystem.serverAnswers
    states.flatMap ProfileSystem.dispatched = [] ∧
    tr.ingress.serverExpired = 1 ∧ tr.ingress.serverClockInvalid = 1 ∧
    tr.ingress.serverZeroTtl = 1 ∧ plain.ingress.serverZeroTtl = 1 ∧
    tr.ingress.serverUnprotected = 1 ∧ n.ingress.serverNativeShape = 1 ∧
    tr.ingress.serverWireCorrupt = 1 ∧ tr.ingress.serverWireIdentityMismatch = 1 ∧
    tr.ingress.serverWireUndeclaredId = 1 ∧ tr.ingress.serverDecodeRefusals = 1 ∧
    ([stale,final,held].all (fun m => m.ingress.serverWireRefusals == 1)) = true ∧
    (states.map (·.ingress.totalServerRefusals)).sum = 13 ∧
    plain.ingress.serverUnsentAnswers = 1 ∧
    stale.routeFaults pMeth (.server (.wireKind .stale)) = 1 ∧
    answers.map (·.response.code) = [some 3,some 3,some 3,some 10,some 10,some 10] ∧
    answers.map ServerAnswer.sent = [false,true,true,true,true,true] ∧
    answers.map ServerAnswer.wireRefusal =
      [none,none,none,some (.advisory,.stale),some (.final,.older),some (.advisory,.contended)] ∧
    answers.map ServerAnswer.tag =
      [none,some ⟨9,⟨2,3⟩⟩,some rTag,some rTag,some rTag,some rTag] := by decide +kernel

set_option maxRecDepth 9000 in
/-- Control on both sides of the age cutoff. Missing and wrongly encoded plain payloads
have independent refusal bins. -/
theorem serverCheck_table_expired_and_fresh_control :
    let req := { plainSrv with payload := none }
    let fresh := acceptAt (plainServer (.serialized 0)) req 110
    let old := acceptAt (plainServer (.serialized 0)) req 111
    let wrong := acceptAt fresh { plainSrv with payload := some (requestPayload rId) }
    old.ingress.serverExpired = 1 ∧ old.serverAnswers = [] ∧ old.dispatched = [] ∧
    fresh.ingress.serverMissingPayload = 1 ∧ wrong.ingress.serverEncoding = 1 ∧
    wrong.ingress.totalServerRefusals = 2 ∧ wrong.serverAnswers.length = 2 := by decide +kernel

set_option maxRecDepth 9000 in
/-- Reply construction uses the saved identity and tag after submission. An unsent reply
does not release a charge. Replaying completion cannot release it twice. -/
theorem refusal_owner_and_reply :
    let dst := { pSrc with host := "alternate" }
    let req := { srv with
      id := 17, source := dst, priority := .cs6, ttl := 23
      payload := some (requestPayload altId false) }
    let sent := acceptAt (server .record) req 104 false
    let done := stepInstant sent (.both 106) [.returnFrame 0,.returnFrame 0]
    sent.returns.charged = [(0,.server pMeth 17)] ∧ sent.returns.released = [] ∧
    sent.serverAnswers = [⟨⟨1,17,pMeth,dst,23,.cs6,some 3,none,none⟩,
      some ⟨altId,⟨2,3⟩⟩,none,false,some 0⟩] ∧
    done.serverAnswers = sent.serverAnswers ∧ done.returns.charged = [] ∧
    done.returns.released = [(0,.server pMeth 17)] ∧
    done.ingress.totalServerRefusals = 1 ∧ done.ingress.serverUnsentAnswers = 1 := by
  decide +kernel

set_option maxRecDepth 9000 in
/-- Record bytes and a matched handler diagnostic travel through the neutral typed writer. -/
theorem handler_results_preserved :
    let start := acceptAt (server .record) { srv with priority := .cs5, ttl := 24 }
    let ok := serverComplete start (.success [7,9])
    let err : Status := { code := .invalidArgument, message := some "bad" }
    let bad := serverComplete start (.failure err true)
    ok.serverAnswers = [⟨⟨1,0,pMeth,pSrc,24,.cs5,some 0,some [7,9],none⟩,
      some rTag,none,true,none⟩] ∧
    bad.serverAnswers = [⟨⟨1,0,pMeth,pSrc,24,.cs5,some 3,
      err.write? UPProtocol.Wires.Protobuf.statusCodec,
      some err.toReceived⟩,some rTag,none,true,none⟩] := by decide +kernel

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Sender in
private theorem screen_success (rx : Receiver) (req : ServerRequest) (n : Numbers)
    (p : Payload) (input : RequestInput)
    (obs : rx.codec.input req.source p = some input)
    (matchRole : corresponding rx.responder rx.current.table.plan.key = true)
    (verified : screenRequest rx.current input = some (p.bytes,none)) :
    (screenWire rx req n p).decision.cause = none := by
  obtain ⟨tag,ht,hb,hr⟩ : ∃ tag, checkRequest rx.responder rx.current input = some tag ∧
      tag.val = p.bytes ∧ tag.required = none := by
    unfold checkRequest
    rw [dite_eq_left matchRole]
    split
    · rename_i b row h
      rw [verified] at h
      cases h
      exact ⟨_,rfl,rfl,rfl⟩
    · rename_i h
      rw [verified] at h
      cases h
  simp [screenWire,obs,ht,hb,hr,mandated,matchesRow]

set_option maxRecDepth 9000 in
private def goodFrame : Native.Frame :=
  let bs := requestBytes rId valueBody
  { packet := ⟨bs,rawFields pSrc,some 0,0xf002,true⟩, base := 8, capacity := 64
    writer := some { identity := layout, generation := 7 }
    generation := 7, initialized := bs.length, exclusive := true, records := .owned }

set_option maxRecDepth 9000 in
private def activeNative : Receiver :=
  { (startReceiver nativeCodec true).get (by decide +kernel) with codec := nativeCodec }

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Native UPProtocol.Profile.Wires.Sender in
private theorem native_ok :
    let p := Payload.native goodFrame completeChecks
    let input := RequestInput.native context19 agreement goodFrame (fun _ => true) .stable []
    screenRequest activeNative.current input = some (p.bytes,none) := by
  have enabled : setupNativeProfile context19 agreement 48 = none := by
    rw [setupNativeProfile,agreement_ok]
    decide +kernel
  have kind : activeNative.current.table.plan.key.kind = .request := by decide +kernel
  let p := Payload.native goodFrame completeChecks
  let input := RequestInput.native context19 agreement goodFrame (fun _ => true) .stable []
  have ok : (match screenRequest activeNative.current input with
      | some (bs,none) => bs == p.bytes
      | _ => false) = true := by
    simp only [input,screenRequest,transitionChecked,admitFrameChecked,precheck,ProfileMode.core,
      UPProtocol.Wires.Native.header,kind,ite_true,enabled]
    decide +kernel
  split at ok
  · rename_i bs he
    change screenRequest activeNative.current input = some (p.bytes,none)
    rw [he]
    rw [beq_iff_eq.mp ok]
  · contradiction

set_option maxRecDepth 9000 in
private theorem good_native (req : ServerRequest)
    (hsrc : req.source = pSrc) (hm : req.method = pMeth)
    (hp : req.payload = some (.native goodFrame completeChecks)) :
    (screenProtected activeNative req).decision.cause = none := by
  have hrole : activeNative.responder.role.sender = rawFields pMeth := by decide +kernel
  have hn : bindSource activeNative.current.table.plan (rawFields pSrc) =
      .bound ⟨rId,[rId,altId]⟩ := by decide +kernel
  have hpre : serverPreflight (activeNative.snapshot ⟨rId,[rId,altId]⟩)
      pSrc (.native goodFrame completeChecks) = none := by decide +kernel
  have henc : activeNative.codec.composition.encoding =
      (Payload.native goodFrame completeChecks).encoding := by decide +kernel
  have success := screen_success activeNative req ⟨rId,[rId,altId]⟩
    (.native goodFrame completeChecks) _ rfl (by decide +kernel) native_ok
  have hf : req.payload.filter Payload.present = some (.native goodFrame completeChecks) := by
    rw [hp]; rfl
  simp [screenProtected,hsrc,hm,hrole,hn,hf,henc,hpre,success]

set_option maxRecDepth 9000 in
/-- An unestablished native writer stops before replay. The same stamp with complete
checks then dispatches from the still-fresh checked table. -/
theorem server_native_agreement :
    let bad := { srv with
      protection := some xNative
      payload := some (image pSrc (requestBytes rId valueBody) false) }
    let good := { bad with payload := some (.native goodFrame completeChecks) }
    let m := acceptAt { method := some (pMeth,.record), receiver := some activeNative } bad
    let accepted := acceptAt m good
    m.ingress.serverNativeAgreement = 1 ∧ m.ingress.totalServerRefusals = 1 ∧
    m.serverAnswers = [] ∧ m.dispatched = [] ∧ accepted.dispatched = [0] := by
  intro bad good m accepted
  have result : m.ingress.serverNativeAgreement = 1 ∧
      m.ingress.totalServerRefusals = 1 ∧ m.serverAnswers = [] ∧ m.dispatched = [] ∧
      m.method = some (pMeth,.record) ∧ m.handler.isSome = false ∧
      m.receiver = some activeNative := by
    have hrole : activeNative.responder.role.sender = rawFields pMeth := by decide +kernel
    have hn : bindSource activeNative.current.table.plan (rawFields pSrc) =
        .bound ⟨rId,[rId,altId]⟩ := by decide +kernel
    have hpre : serverPreflight (activeNative.snapshot ⟨rId,[rId,altId]⟩) pSrc
        (image pSrc (requestBytes rId valueBody) false) = some .nativeAgreement := by
      decide +kernel
    have henc : activeNative.codec.composition.encoding =
        (image pSrc (requestBytes rId valueBody) false).encoding := by decide +kernel
    have hf : bad.payload.filter Payload.present =
        some (image pSrc (requestBytes rId valueBody) false) := rfl
    have hsrc : bad.source = pSrc := rfl
    have hmeth : bad.method = pMeth := rfl
    have hstart : bad.createdAt = 100 := rfl
    have httl : bad.ttl = 10 := rfl
    have hmem : activeNative.admitsSource pSrc = true := by decide +kernel
    simp [m,acceptAt,stepProfile,ClockSample.both,ClockSample.normalize,closeAllDue,
      serverAdmitChecked,capacityDrop,
      serverAdmit,screenServer,requestTimeCheck,hmem,screenProtected,hmeth,hsrc,hstart,httl,
      hrole,hn,hf,henc,hpre,earlyScreen,refuseRequest,IngressCounters.recordServerRefusal,
      IngressCounters.totalServerRefusals, IngressCounters.serverDecodeRefusals]
  obtain ⟨ha,hb,hc,hd,hm,hh,hs⟩ := result
  refine ⟨ha,hb,hc,hd,?_⟩
  have start : good.createdAt = 100 := rfl
  have ttl : good.ttl = 10 := rfl
  have meth : good.method = pMeth := rfl
  have id : good.id = 0 := rfl
  have ok := good_native good rfl rfl rfl
  have src : good.source = pSrc := rfl
  have hmem : activeNative.admitsSource pSrc = true := by decide +kernel
  simp [accepted,acceptAt,stepProfile,ClockSample.both,ClockSample.normalize,closeAllDue,
    serverAdmitChecked,capacityDrop,
    serverAdmit,hm,meth,hs,screenServer,requestTimeCheck,src,hmem,ttl,start,ok,hh,hd,id]

set_option maxRecDepth 9000 in
/-- A real checked table before and after the same request. The duplicate's mandated
row is advisory, its exact tag survives handoff, and a crossed snapshot yields no tag. -/
private def checkedDuplicate : Bool :=
  let src := rawFields pSrc
  let dest := rawFields pMeth
  let key : RouteKey := ⟨.request,1,some dest,.explicitNone⟩
  let plan : Plan := ⟨key,[⟨"client",src,key,.unconfigured⟩],.unconfigured⟩
  let role : UPProtocol.Profile.Wires.Sender.SendingRole :=
    ⟨"server",⟨.response,1,none,.explicitNone⟩,dest,.unconfigured⟩
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none,[(0xf001,⟨0xf002,2,1,none,none⟩)]⟩
  let d : Serialized.Composition UPProtocol.Wires.Bytes :=
    ⟨Serialized.bytesContract ⟨.raw,0xf002,1,false,false⟩,dep,0xf001,.request,64,64,
      none,none,⟨dep,[(0xf001,64)],[]⟩⟩
  (UPProtocol.Profile.Wires.Rpc.rustTable plan (fun _ => .counter) ⟨.asil,.e2e,.locked⟩
    (fun _ => ⟨2,by decide,by decide⟩)).toOption.any fun t =>
  (UPProtocol.Profile.Wires.Sender.openBoundResponder role none).toOption.any fun r =>
  let id := (deriveID key src).getD 0
  let bytes := requestBytes id [42]
  let input : UPProtocol.Profile.Wires.Sender.RequestInput :=
    .serialized d ⟨src,bytes,true,true⟩ d.outer true true
  let joined := UPProtocol.Profile.Wires.Rpc.RustTable.resume
    (Replay.transact t.table id (stamp bytes)).table (.step id (stamp bytes) t.checked)
  let cell := joined.table.cells id
  let snap : ServerWire :=
    ⟨.serialized d,⟨id,[id]⟩,joined.table.policy id,cell.state,cell.held,
      cell.first,cell.retiredHigh⟩
  let req := { srv with protection := some snap, payload := some (requestPayload id) }
  let m : ProfileSystem := {
    method := some (pMeth,.record)
    receiver := some ⟨r,joined,.serialized d⟩ }
  let tr := acceptAt m req
  (checkedReplyState r t input req (some 105)).isNone &&
    checkedReplyState r joined input req (some 105) == some (saveReply req) &&
    tr.dispatched.isEmpty && tr.serverAnswers.map ServerAnswer.tag == [some ⟨id,⟨2,3⟩⟩] &&
    tr.serverAnswers.map ServerAnswer.wireRefusal == [some (.advisory,.repeated)]

set_option maxRecDepth 9000 in
theorem checked_duplicate_advisory : checkedDuplicate = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- The declared name and its raw empty-host alias derive the same ID. Only the former
is declared. Neither an old copy nor a failed age read can bypass the membership refusal.
A forged cached number cannot admit an ID outside the plan: it is refused as undeclared. -/
theorem named_only_rejects_raw :
    let base := pBase pProtInv
    let raw := { pOk with rawSource := pBare }
    let refused := fun e =>
      let tr := sendTo base e
      pOutcome tr == none && tr.ingress.undeclaredSource == 1 &&
        tr.ingress.totalClientRefusals == 1 && tr.ingress.wireExpired == 0 &&
        tr.ingress.wallClockInvalid == 0 && tr.routeFaults pMeth (.client .undeclaredSource) == 1
    let forged := { pCfg with numbers := ⟨5,[5]⟩ }
    let crossed := sendTo (pBase pProtInv none { protection := some forged })
      (pEv pAns (pReply 0 0 0 [1] pTag 5))
    bindSource pPlan (rawFields pMeth) = .bound pCfg.numbers ∧
    deriveID pPlan.key (rawFields pBare) = some pCfg.numbers.expected ∧
    bindSource pPlan (rawFields pBare) = .undeclaredSource ∧
    refused raw = true ∧ refused { raw with responseCreatedAt := 1 } = true ∧
    refused { raw with ageRead := .separate none } = true ∧
    crossed.ingress.undeclaredId = 1 ∧ crossed.ingress.identityMismatch = 0 ∧
    pOutcome crossed = none := by decide +kernel

set_option maxRecDepth 9000 in
/-- Incomplete preflight evidence is silent even with a damaged CRC or a held sender.
There is one refusal, one owner submission and no competing debit. -/
theorem native_request_before_replay :
    let bad := { completeChecks with addressChecked := false }
    let run := fun held bytes =>
      let p := image pSrc bytes true bad
      let req := { srv with
        protection := some xNative, payload := some p }
      let t := acceptAt (server .record nativeCodec true false held) req
      t.ingress.serverNativeShape == 1 && t.ingress.totalServerRefusals == 1 &&
        t.routeFaults pMeth (.server .nativeShape) == 1 && t.serverAnswers.isEmpty &&
        t.dispatched.isEmpty && t.returns.charged == [(0,.server pMeth 0)]
    let bs := requestBytes rId valueBody
    let damaged := List.replicate 64 0
    run false bs = true ∧ run true bs = true ∧
    run false damaged = true ∧ run true damaged = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- Acquired records consume the first 16 bytes. The 64-byte image cannot fit the
64-byte allocation. A valid CRC, broken CRC and a range crossing all stop at shape. -/
theorem native_physical_containment :
    let frame := fun src bs =>
      ({ packet := ⟨bs,rawFields src,some 0,0xf002,true⟩, base := 64, capacity := 64
         writer := some ⟨layout,7,none⟩, generation := 7, initialized := 64, exclusive := true
         records := .acquired 64 ⟨0,4⟩ ⟨4,12⟩ true true rfl (by decide) } : Native.Frame)
    let f := frame pMeth (pReply 0 0 0 valueBody)
    let broken := { f with packet.bytes := List.replicate 64 0 }
    let outside := { f with records := .owned, base := 4040 }
    let tr := sendTo (sendTo (sendTo nativeCall (nativeEv (.native f completeChecks)))
      (nativeEv (.native broken {}))) (nativeEv (.native outside completeChecks))
    let req := { srv with
      protection := some xNative
      payload := some (.native (frame pSrc (requestBytes rId valueBody)) completeChecks) }
    let denied := acceptAt (server .record nativeCodec) req
    tr.ingress.nativeShape = 3 ∧ tr.ingress.totalClientRefusals = 3 ∧ pOutcome tr = none ∧
    denied.ingress.serverNativeShape = 1 ∧ denied.ingress.totalServerRefusals = 1 ∧
    denied.dispatched = [] ∧ denied.serverAnswers = [] := by decide +kernel

set_option maxRecDepth 9000 in
/-- A forbidden body with a valid CRC and undeclared ID is corrupt before ID lookup.
That same cause is visible at timeout. -/
theorem serialized_forbidden_body_first :
    let id := pCfg.numbers.expected ^^^ 1
    let bs := pReply 1 3 0 [42] pTag id
    let ev := pEv { pAns with body := none, code := some 3 } bs
    let tr := sendTo (pBase pProtInv) ev
    let seen := stepProfile tr (.both 111) (.act false 0 .observe)
    integrity .response bs [42] true = true ∧ classifyID pCfg.numbers id = some .undeclaredID ∧
    tr.ingress.wireCorrupt = 1 ∧ tr.ingress.totalClientRefusals = 1 ∧
    tr.routeFaults pMeth (.client .wireCorrupt) = 1 ∧
    (tr.slots false).bind ProfileSlot.lastOrdinary = some (.payload .wireCorrupt) ∧
    (seen.slots false).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload .wireCorrupt))) := by decide +kernel

set_option maxRecDepth 9000 in
/-- Plain native admission on both paths checks the configured layout and writer.
Missing writer evidence cannot be overridden by supplied flags. -/
theorem plain_native_both_endpoints :
    let plain := PlainWire.native agreement context19
    let call := pBase pInv none { plain }
    let rejected := sendTo call (nativeEv (image pMeth valueBody false))
    let accepted := sendTo rejected (nativeEv (image pMeth valueBody true)) 104
    let req := fun w c => { plainSrv with payload := some (image pSrc valueBody w c) }
    let bad := acceptAt (plainServer plain) (req false completeChecks)
    let bad2 := acceptAt bad (req false { completeChecks with writerChecked := false })
    let ok := acceptAt bad2 (req true completeChecks)
    rejected.ingress.nativeAgreement = 1 ∧ pOutcome rejected = none ∧
    pOutcome accepted = some (.delivered {code := 0, bytes := some (innerBytes valueBody)}) ∧
    accepted.ingress.totalClientRefusals = 1 ∧ bad2.ingress.serverNativeAgreement = 2 ∧
    bad2.ingress.totalServerRefusals = 2 ∧ bad2.dispatched = [] ∧
    bad2.serverAnswers.map (·.response.code) = [some 3,some 3] ∧ ok.dispatched = [0] := by
  decide +kernel

set_option maxRecDepth 9000 in
/-- A real delivery, completion and duplicate. Stale, incompatible and absent caller
snapshots all yield the same mandatory advisory, even with a new message identity. -/
theorem delivered_duplicate_never_final :
    let m := serverComplete (acceptAt (server .record) srv) (.success [42])
    let forged := { xWire with
      policy := { policy with increasing := true, strict := true }
      state := .synced ⟨4,Replay.start 3,4,none⟩, first := some 4 }
    let test := fun req =>
      let t := acceptAt m req 106
      t.dispatched == [0] && t.ingress.serverWireRefusals == 1 &&
        t.routeFaults pMeth (.server (.wireKind .repeated)) == 1 &&
        t.serverAnswers.map ServerAnswer.tag == [some rTag,some rTag] &&
        t.serverAnswers.map ServerAnswer.wireRefusal == [none,some (.advisory,.repeated)]
    (serverCheck (some 106) { srv with protection := some forged }).reply =
      .wireRefusal .final .older ∧
    test srv = true ∧ test { srv with protection := some forged } = true ∧
    test { srv with id := 7, protection := none } = true := by decide +kernel

set_option maxRecDepth 9000 in
private def mixedSender (other : Locality) : Bool := Id.run do
  let raw := rawFields pBare
  let q : Plan := { pPlan with senders := [
    ⟨"server",raw,pPlan.key,.name "b"⟩,
    ⟨"explicit",rawFields {pMeth with host := "other"},
      {pPlan.key with locality := other},.unconfigured⟩] }
  let .bound ns := bindSource q raw | return false
  let cfg := { pCfg with plan := q, numbers := ns }
  let m := pBase pProtInv none {protection := some cfg}
  let ev := { pEv pAns (pReply 0 0 0 [1] pTag ns.expected) with rawSource := pBare }
  let crossed := {cfg with numbers := ⟨5,[5]⟩}
  let bad := pBase pProtInv none {protection := some crossed}
  let age := sendTo bad {ev with ageRead := .separate none}
  let id := sendTo bad ev
  let t := sendTo m ev
  return pOutcome t == pDelivOk && t.ingress.totalClientRefusals == 0 &&
    age.ingress.wallClockInvalid == 1 && age.ingress.undeclaredSource == 0 &&
    id.ingress.identityMismatch == 0 && pOutcome id == pDelivOk

set_option maxRecDepth 9000 in
/-- An unrelated explicit sender can use either locality. A crossed cached number cannot refuse
membership, suppress an age failure or refuse the correctly identified reply. -/
theorem mixed_declared_sender :
    mixedSender (.named "b") = true ∧ mixedSender .explicitNone = true := by
  constructor <;> decide +kernel

set_option maxRecDepth 9000 in
private def serialCall (d : Serialized.Composition UPProtocol.Wires.Bytes) : ProfileSystem :=
  pBase pProtInv none { protection := some { pCfg with wire := .serialized d } }

set_option maxRecDepth 9000 in
private def serialValue (n : Nat) : ArrivalEvidence :=
  let bs := List.replicate n 1
  pEv { pAns with body := some (innerBytes bs) } (pReply 0 0 0 bs)

set_option maxRecDepth 9000 in
/-- A physical limit smaller than B is inclusive. The very same 65-byte packet succeeds
on a wider deployment. A damaged, oversized frame is still charged only to encoding. -/
theorem response_physical_limit :
    let small := serialCall (rpcBytes .response 64 128)
    let wide := serialCall (rpcBytes .response 65 128)
    let big := serialValue 17
    let t := sendTo small big
    let damaged := sendTo small {big with outer := some (.serialized 0xf001
      ((pReply 0 0 0 (List.replicate 17 1) pTag 77).set 48 2) false)}
    (pOutcome (sendTo small (serialValue 16))).isSome = true ∧
    (pOutcome (sendTo wide big)).isSome = true ∧ pOutcome t = none ∧
    t.ingress.totalClientRefusals = 1 ∧ t.ingress.encoding = 1 ∧
    t.routeFaults pMeth (.client .encoding) = 1 ∧
    (t.slots false).bind ProfileSlot.lastOrdinary = some (.payload .encoding) ∧
    damaged.ingress.encoding = 1 ∧ damaged.ingress.totalClientRefusals = 1 ∧
    pOutcome (sendTo t pOk 103) = pDelivOk := by decide +kernel

set_option maxRecDepth 9000 in
/-- Extent dominates both expected and alternate declared IDs. Silence preserves the
original stamp for a shorter retry, and a wider receiver accepts the original packet. -/
theorem request_physical_limit :
    let small := server .record (.serialized (rpcBytes .request 64 128))
    let wide := server .record (.serialized (rpcBytes .request 65 128))
    let request := fun id body =>
      { srv with payload := some (.serialized 0xf001 (requestBytes id body) true) }
    let big := fun id => request id (List.replicate 17 1)
    let refused := fun id =>
      let t := acceptAt small (big id)
      t.ingress.serverEncoding == 1 && t.ingress.totalServerRefusals == 1 &&
        t.routeFaults pMeth (.server .encoding) == 1 && t.returns.next == 1 &&
        t.serverAnswers.isEmpty && t.dispatched.isEmpty
    refused rId = true ∧ refused altId = true ∧
    (acceptAt (acceptAt small (big rId)) (request rId valueBody) 106).dispatched = [0] ∧
    (acceptAt wide (big rId)).dispatched = [0] := by decide +kernel

set_option maxRecDepth 9000 in
private def exactFailure (t : ProfileSystem) (why : PayloadFailure) : Bool :=
  let seen := stepProfile t (.both 111) (.act false 0 .observe)
  pOutcome t == none && t.ingress.totalClientRefusals == 1 &&
    t.routeFaults pMeth (.client why.toCause) == 1 &&
    (t.slots false).bind ProfileSlot.lastOrdinary == some (.payload why) &&
    (seen.slots false).bind ProfileSlot.observedReason ==
      some (.expiry .deadlinePassed (.ordinaryRefusal (.payload why)))

set_option maxRecDepth 9000 in
/-- The shared echo debit never erases the first failing field. Echo precedes status. -/
theorem exact_echo_to_expiry :
    let fail := fun tag => sendTo (pBase pProtInv) (pEv pAns (pReply 0 0 0 [1] tag))
    let both := pEv { pAns with code := some 3 } (pReply 0 0 0 [1] ⟨5,⟨3,4⟩⟩)
    exactFailure (fail ⟨5,⟨2,3⟩⟩) .misaddressed = true ∧
    exactFailure (fail ⟨4,⟨2,4⟩⟩) .stale = true ∧
    exactFailure (fail ⟨4,⟨3,3⟩⟩) .wrongCall = true ∧
    exactFailure (fail ⟨5,⟨3,4⟩⟩) .misaddressed = true ∧
    exactFailure (sendTo (pBase pProtInv) both) .misaddressed = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- Reader availability matters only at a declared allocation site. A verified advisory
retains expiry priority over a later exact reader refusal. -/
theorem serialized_reader_to_expiry :
    let m := serialCall (rpcBytes .response 64 64 true)
    let unavailable := some (Payload.serialized 0xf001 (pReply 0 0 0 [1]) false)
    let ev := { pOk with outer := unavailable, response := {pAns with body := none} }
    let t := sendTo m ev
    let a := sendTo (sendTo m (pAdv 5)) ev 103
    let done := stepProfile a (.both 111) (.act false 0 .observe)
    exactFailure t .allocationFailed = true ∧ t.ingress.allocationFailed = 1 ∧
    t.ingress.wireCorrupt = 0 ∧ pOutcome (sendTo m pOk) = pDelivOk ∧
    pOutcome (sendTo (pBase pProtInv) {pOk with outer := unavailable}) = pDelivOk ∧
    (a.slots false).bind ProfileSlot.lastOrdinary = some (.payload .allocationFailed) ∧
    (done.slots false).bind ProfileSlot.observedReason =
      some (.expiry .deadlinePassed (.verifiedAdvisory 5)) := by decide +kernel

set_option maxRecDepth 9000 in
private def oneOctet (alloc : Bool) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let f : Serialized.Format := ⟨.raw,0xf002,1,false,alloc⟩
  {rpcBytes .request 64 128 alloc with inner := Serialized.bytesContractUpTo f 1}

set_option maxRecDepth 9000 in
private def readerRefusal (body : UPProtocol.Wires.Bytes) (available : Bool)
    (why : UPProtocol.Wires.Rpc.Failure) (cause : ServerRefusalCause) : Bool :=
  let d := oneOctet true
  let m := server .record (.serialized d)
  let bs := requestBytes rId body
  let req := {srv with protection := none, payload := some (.serialized d.outer bs available)}
  let first := acceptAt m req
  let retry := acceptAt first {srv with id := 17} 106
  m.receiver.any fun rx =>
    let j := UPProtocol.Profile.Wires.Serialized.receiveValueBoundedChecked d rx.current
      ⟨rawFields pSrc,bs,true,true⟩ d.outer true available
    let q := screenServer (some 105) m.receiver m.plain req
    (match j.readback with | some (.error e) => e == why | _ => false) &&
    j.charge.map (·.cause) == some why && j.charge.map (·.counter) == some (.element why) &&
    q.decision == ⟨.decodeFailed,some cause,.invalidArgument⟩ &&
    first.ingress.totalServerRefusals == 1 && first.ingress.serverDecodeRefusals == 1 &&
    first.ingress.serverInvalidInput == (if cause == .invalidInput then 1 else 0) &&
    first.ingress.serverAllocationFailed == (if cause == .allocationFailed then 1 else 0) &&
    first.routeFaults pMeth (.server cause) == 1 &&
    first.routeFaults pMeth (.server .decode) == 0 &&
    first.dispatched.isEmpty && first.returns.charged == [(0,.server pMeth req.id)] &&
    first.serverAnswers.map ServerAnswer.tag == [some rTag] &&
    first.serverAnswers.map (·.response.code) == [some 3] &&
    retry.serverAnswers.map ServerAnswer.wireRefusal == [none,some (.advisory,.repeated)]

set_option maxRecDepth 9000 in
/-- At a fresh stamp, a malformed input wins even if the storage site is unavailable.
Every run agrees with the checked bounded receipt, returns one owner and refuses a retry as
repeated. -/
theorem checked_reader_debits :
    readerRefusal [42,43] true .invalidInput .invalidInput = true ∧
    readerRefusal [42] false .allocationFailed .allocationFailed = true ∧
    readerRefusal [42,43] false .invalidInput .invalidInput = true := by
  decide +kernel

set_option maxRecDepth 9000 in
private def snapshotRead (body : UPProtocol.Wires.Bytes) (available : Bool)
    (expected : ServerDecision) : Bool :=
  let d := oneOctet false
  let m := server .record (.serialized d)
  let bs := requestBytes rId body
  let p := Payload.serialized d.outer bs available
  m.receiver.any fun rx =>
    let x := rx.snapshot ⟨rId,[rId,altId]⟩
    let req := {srv with protection := some x, payload := some p}
    let check := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      let input := UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨rawFields pSrc,bs,true,true⟩ d.outer true available
      checkedReplyState rx.responder rx.current input req (some 105)
    let q := screenServer (some 105) m.receiver m.plain req
    let actual := acceptAt m req
    requestWire x p == .ok && serverCheck (some 105) req == expected &&
    q.decision == expected && check d == some (saveReply req) &&
    (if expected.verdict == .admitted then actual.dispatched == [0] &&
       (check {d with inner.decode := fun _ => none}).isNone
     else actual.dispatched.isEmpty && actual.ingress.serverInvalidInput == 1 &&
       (check (rpcBytes .request 64 128)).isNone &&
       check {d with inner.decode := fun _ => some [1]} == check d)

set_option maxRecDepth 9000 in
/-- Storage availability cannot override a type limit or reject a nonallocating read.
An unbounded decoder cannot authorize the over-bound image. Beyond the inner input bound the
checked receive never consults a decoder, so a relabeled, always-successful decoder reaches
exactly the installed `.invalidInput` refusal and cannot authorize it either. On the in-bound
image a relabeled decoder that disagrees with the installed reader is refused by the snapshot
guard. -/
theorem snapshot_checked_reader :
    snapshotRead [1,2] true ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ = true ∧
    snapshotRead [1] false ⟨.admitted,none,.silent⟩ = true ∧
    serverCheck (some 105) {plainSrv with payload := some (.serialized 0 [1] false)} =
      ⟨.decodeFailed,some .decode,.invalidArgument⟩ := by decide +kernel

set_option maxRecDepth 9000 in
/-- Equal descriptor fields and equal InvalidArgument rows still leave distinct causes on an
in-bound image. The installed reader accepts the octet and then lacks storage. A relabeled reader
rejects it before allocation, so the snapshot guard refuses the relabeled observation. -/
theorem crossed_reader_same_row :
    let d := oneOctet true
    let other := {d with inner.decode := fun _ => none}
    let bs := requestBytes rId [1]
    let p := Payload.serialized d.outer bs false
    let src := rawFields pSrc
    let obs := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨src,bs,true,true⟩ d.outer true false
    ((server .record (.serialized d)).receiver.any fun rx =>
      let x := rx.snapshot ⟨rId,[rId,altId]⟩
      let req := {srv with protection := some x, payload := some p}
      let check := fun k => checkedReplyState rx.responder rx.current (obs k) req (some 105)
      sameInput src x.wire p (obs other) &&
      boundedRead rx.current (obs d) ==
        some ⟨.decodeFailed,some .allocationFailed,.invalidArgument⟩ &&
      boundedRead rx.current (obs other) ==
        some ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ &&
      check d == some (saveReply req) && (check other).isNone) = true := by decide +kernel

set_option maxRecDepth 9000 in
/-- Companion: beyond the inner input bound the installed reader and a relabeled,
always-successful reader read back the same `.invalidInput` refusal, so the snapshot guard
admits both observations with the same saved reply and neither decoder is consulted. -/
theorem crossed_reader_over_bound_same_refusal :
    let d := oneOctet true
    let other := {d with inner.decode := fun _ => some [1]}
    let bs := requestBytes rId [1,2]
    let p := Payload.serialized d.outer bs false
    let src := rawFields pSrc
    let obs := fun (k : Serialized.Composition UPProtocol.Wires.Bytes) =>
      UPProtocol.Profile.Wires.Sender.RequestInput.serialized k
        ⟨src,bs,true,true⟩ d.outer true false
    ((server .record (.serialized d)).receiver.any fun rx =>
      let x := rx.snapshot ⟨rId,[rId,altId]⟩
      let req := {srv with protection := some x, payload := some p}
      let check := fun k => checkedReplyState rx.responder rx.current (obs k) req (some 105)
      sameInput src x.wire p (obs other) &&
      boundedRead rx.current (obs d) == some ⟨.decodeFailed,some .invalidInput,.invalidArgument⟩ &&
      boundedRead rx.current (obs other) == boundedRead rx.current (obs d) &&
      check d == some (saveReply req) && check other == check d) = true := by decide +kernel

set_option maxRecDepth 9000 in
private def sameRoute (m : ProfileSystem) (ev : ArrivalEvidence) (c : ClientRefusalCause) :
    Bool :=
  let bare := {ev with rawSource := pBare, response := {ev.response with source := pBare}}
  let full := {ev with rawSource := pBare}
  let a := sendTo m bare
  let b := sendTo a full 103
  (m.slots false).any fun s => s.request.any fun r =>
    r.method == pMeth && checkTenureTie (m.slots false) 0 bare == .tied r &&
    checkTenureTie (a.slots false) 0 full == .tied r &&
    a.routeFaults pMeth (.client c) == 1 && b.routeFaults pMeth (.client c) == 2 &&
    b.routeFaults pBare (.client c) == 0 && b.ingress.totalClientRefusals == 2 &&
    b.returns.next == 2 && pOutcome b == none

set_option maxRecDepth 9000 in
/-- A bare and a locally qualified view of one raw sender charge one method, both on
a membership miss and on a reader failure after a successful membership check. -/
theorem tied_source_presentations :
    let q := {pPlan with senders := [⟨"server",rawFields pBare,pPlan.key,.name "b"⟩]}
    let d := rpcBytes .response 64 91 true
    let cfg := {pCfg with plan := q, wire := .serialized d}
    let ev := {pOk with response := {pAns with body := none}
                        outer := some (.serialized d.outer (pReply 0 0 0 [1]) false)}
    sameRoute (pBase pProtInv) {pOk with ageRead := .separate none} .undeclaredSource = true ∧
    sameRoute (pBase pProtInv none {protection := some cfg}) ev .allocationFailed = true := by
  decide +kernel

set_option maxRecDepth 9000 in
/-- Two calls see the same empty source. Their distinct submitted methods each receive
their own membership debit, with no shared debit under the bare source. -/
theorem distinct_tied_routes :
    let u := {pMeth with host := "c"}
    let k := {pPlan.key with locality := .named "c"}
    let q : Plan := ⟨k,[⟨"other",rawFields u,k,.name "c"⟩],.name "c"⟩
    (match bindSource q (rawFields u) with
    | .bound ns =>
      let cfg := {pCfg with method := u, plan := q, numbers := ns}
      let inv := {pProtInv with method := u, localAuthority := "c"}
      let m := stepInstant (pBase pProtInv) (.both 101)
        [.invoke true inv none {protection := some cfg},.act true 1 (.submit .ok)]
      let e := {pOk with response := {pAns with source := pBare},rawSource := pBare}
      let f := {e with response := {e.response with reqid := 2,id := 5}}
      let a := stepInstant m (.both 103) [.deliver false 0 e,.deliver true 1 f]
      m.traffic.map Request.method == [pMeth,u] && a.ingress.undeclaredSource == 2 &&
      faultObservation a pBare (.client .undeclaredSource) == 0 &&
      faultObservation a pMeth (.client .undeclaredSource) == 1 &&
      faultObservation a u (.client .undeclaredSource) == 1
    | _ => false) = true := by decide +kernel

set_option maxRecDepth 9000 in
private def localPlan (loc : Locality) : Plan :=
  let k := {pPlan.key with locality := loc}
  let c := Configured.ofLocality loc
  ⟨k,[⟨"server",rawFields pBare,k,c⟩],c⟩

set_option maxRecDepth 9000 in
private def localCall (name : String) : Bool :=
  let q := localPlan (.named name)
  match bindSource q (rawFields pBare) with
  | .bound ns =>
    let cfg := {pCfg with plan := q,numbers := ns}
    let m := pBase pProtInv none {protection := some cfg}
    let ev := {pEv pAns (pReply 0 0 0 [1] pTag ns.expected) with rawSource := pBare}
    let a := sendTo m ev
    if name == "b" then
      deriveID q.key (rawFields pMeth) == some ns.expected && m.traffic.length == 1 &&
      pOutcome a == pDelivOk && a.ingress.totalClientRefusals == 0
    else
      deriveID q.key (rawFields pMeth) != some ns.expected && m.traffic.isEmpty &&
      (m.slots false).bind ProfileSlot.request == none &&
      (m.slots false).bind ProfileSlot.localFailure == some .authorityMismatch &&
      pOutcome m == some (.delivered (ProfileDelivery.ofUCode .invalidArgument)) &&
      pOutcome a == pOutcome m && a.ingress.lateResponses == 1
  | _ => false

set_option maxRecDepth 9000 in
/-- An internally valid sender plan cannot give an empty sender a second authority.
Explicit-only declarations are exempt. Absence agrees only with explicit none. -/
theorem client_authority_setup :
    localCall "b" = true ∧ localCall "c" = true ∧
    clientAuthorityAgrees "c" pPlan = true ∧
    clientAuthorityAgrees "" (localPlan .explicitNone) = true ∧
    clientAuthorityAgrees "b" (localPlan .explicitNone) = false ∧
    clientAuthorityAgrees "" (localPlan (.named "b")) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
#guard !clientAuthorityAgrees "*" (localPlan .explicitNone)

set_option maxRecDepth 9000 in
#guard clientAuthorityAgrees "[2001:db8::1]" (localPlan (.named "[2001:0db8:0:0:0:0:0:1]"))

set_option maxRecDepth 9000 in
private def localConfig (host : String) (bare declared : Bool) (tag : RequestTag) :
    Option Protection := do
  let full := {pBare with host}
  let src := if declared then pBare else full
  let key := {pPlan.key with locality := .named host}
  let plan : Plan := ⟨key,[⟨"server",rawFields src,key,.name host⟩],.name host⟩
  let .bound numbers := bindSource plan (rawFields src) | none
  return {pCfg with method := if bare then pBare else full, plan, numbers, tag
                    wire := .serialized (rpcBytes .response 64 64 true)}

set_option maxRecDepth 9000 in
private def refusedFrame (cfg : Protection) (id : Nat) : ArrivalEvidence :=
  let packet := pReply 0 0 0 [1] cfg.tag cfg.numbers.expected
  {pOk with rawSource := pBare
            response := {pAns with source := pBare, body := none, reqid := id, id := id + 1}
            outer := some (.serialized 0xf001 packet false)}

set_option maxRecDepth 9000 in
private def checkedCharge (m : ProfileSystem) (i : Bool) (gen : Nat) (ev : ArrivalEvidence) :
    Option Rpc.Charge := do
  let s ← m.slots i
  let r ← s.request
  let cfg ← s.binding.protection
  guard (checkTenureTie (some s) gen ev == .tied r)
  let .serialized d := cfg.wire | none
  let some (.serialized enc bs ready) := ev.outer | none
  let j := UPProtocol.Profile.Wires.Serialized.receiveReplyArbitrated
    (wireClient s r cfg) (responseTie s gen ev) d
    ⟨bs,rawFields ev.rawSource,ev.response.code,enc,true⟩
    ⟨some 102,some 101,some 10,true⟩ ready
  j.charge

set_option maxRecDepth 9000 in
private def responsePair (declared samePlan : Bool) : Bool := Id.run do
  let u := if samePlan then pMeth else {pMeth with host := "c"}
  let some a := localConfig "b" true declared pTag | return false
  let some b := localConfig u.host (!samePlan) declared ⟨9,⟨17,4⟩⟩ | return false
  let i := {pProtInv with method := pBare}
  let j := {pProtInv with method := b.method, localAuthority := u.host}
  let m := stepInstant {} (.both 100)
    [.invoke false i none {protection := some a}, .act false 0 (.submit .ok),
     .invoke true j none {protection := some b}, .act true 1 (.submit .ok)]
  let e := refusedFrame a 0
  let f := refusedFrame b 2
  let some x := checkedCharge m false 0 e | return false
  let some y := checkedCharge m true 1 f | return false
  let wire := Rpc.postTo (Rpc.postTo (fun _ _ _ => 0) a.plan x) b.plan y
  let why := if declared then Rpc.Failure.allocationFailed else .membership
  let c := if declared then ClientRefusalCause.allocationFailed else .undeclaredSource
  let t := stepInstant m (.both 102) [.deliver false 0 e, .deliver true 1 f]
  let total := if samePlan then 2 else 1
  let agrees := fun method plan =>
    t.responseFaults ⟨method, some plan⟩ c == total &&
    wire plan plan.key (Rpc.counterFor why) == total &&
    faultObservation t method (.client c) == total
  return (a.plan == b.plan) == samePlan && (a.numbers == b.numbers) == samePlan &&
    x == Rpc.debit a.plan.key why && y == Rpc.debit b.plan.key why &&
    m.traffic.map Request.method == [pBare, if samePlan then pMeth else pBare] &&
    agrees pMeth a.plan && agrees u b.plan && t.routeFaults pBare (.client c) == 0 &&
    t.ingress.totalClientRefusals == 2 && c.count t.ingress == 2 &&
    t.returns.charged == [(1,.client pBare 3),(0,.client pBare 1)]

set_option maxRecDepth 9000 in
/-- Two bare requests to b and c select distinct plans. Bare and qualified requests to b
share one plan. Both cases use the actual wire charges for the same two received frames. -/
theorem response_route_conservation :
    responsePair false false = true ∧ responsePair true false = true ∧
    responsePair false true = true ∧ responsePair true true = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
private def setupRefusal (cfg : Option Protection) (why : LocalFailure) : Bool :=
  let m := stepProfile (pBase pProtInv none {protection := cfg}) (.both 101)
    (.act false 0 .observe)
  m.traffic.isEmpty && (m.slots false).any fun s =>
    s.request.isNone && s.responseRoute.isNone && !s.sent &&
    s.observed == some (ProfileDelivery.ofUCode .invalidArgument) &&
    s.observedReason == some (.localFailure why)

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Identity in
/-- The observed setup refusal is the exact role-preserving issue of the response plan. -/
private def roleRefusal (cfg : Protection) (problem : Problem) : Bool :=
  match validateReceiving ⟨cfg.role, cfg.plan⟩ with
  | .error issue =>
    issue.problem == problem && issue.receivingRole == cfg.role && issue.origin == .receiver &&
      issue.affectedSenders == cfg.plan.senders.map Relation.sender &&
      setupRefusal (some cfg) (.receivingRole issue)
  | .ok _ => false

set_option maxRecDepth 9000 in
private def setupConflict (loc : Locality) : Bool := Id.run do
  let q := localPlan loc
  let bad := {q with configured := .name "b"}
  let .bound numbers := bindSource q (rawFields pBare) | return false
  let .error issue := validate bad | return false
  let cfg := {pCfg with plan := q, numbers}
  return (validate q).isOk && issue.problem == .authorityMismatch &&
    issue.role == "receiver" && issue.affectedSenders == [rawFields pBare] &&
    roleRefusal {cfg with plan := bad} .authorityMismatch &&
    setupRefusal (some cfg) .authorityMismatch

set_option maxRecDepth 9000 in
/-- A refused response plan is observed as a receiving-role refusal naming the client role,
the receiver origin, the affected sender and the cause, with no traffic. Disagreement of the
invocation with an internally valid plan is the separate authority mismatch. -/
theorem named_authority_refusal :
    setupConflict .explicitNone = true ∧ setupConflict (.named "c") = true ∧
    setupRefusal none .wireSetup = true ∧
    roleRefusal {pCfg with plan := localPlan .missing} .missingLocality = true ∧
    roleRefusal {pCfg with plan := localPlan (.named "")} .invalidLocality = true ∧
    setupRefusal (some {pCfg with tag := {pTag with client := 2^32}}) .wireSetup = true ∧
    (pBase pProtInv none {protection := some {pCfg with plan := localPlan (.named "b")}}).traffic
      = (pBase pProtInv).traffic ∧ (pBase pProtInv).traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
#guard roleRefusal {pCfg with plan := localPlan (.named "*")} .invalidLocality

set_option maxRecDepth 9000 in
/-- Profile setup of a native response composition on `ctx`. The refused setup leaves no
request, no handoff, no return charge and no ingress debit, and the observation names the typed
cause. -/
private def nativeSetupRefusal (ctx : UPProtocol.Profile.Wires.Native.ProfileContext)
    (cause : UPProtocol.Profile.Wires.Native.IntegritySetupCause) : Bool :=
  let iss : UPProtocol.Profile.Wires.Native.ProfileSetupIssue := ⟨"method","value",cause⟩
  let m := stepProfile (pBase pProtInv none
    {protection := some { pCfg with wire := .native agreement ctx agreement_ok }}) (.both 101)
    (.act false 0 .observe)
  (Composition.native agreement ctx agreement_ok).setupIssue == some iss &&
    m.traffic.isEmpty && m.returns == {} && m.ingress == {} &&
    (m.slots false).any fun s => s.request.isNone && !s.sent &&
      s.localFailure == some (.nativeSetup iss) &&
      s.observedReason == some (.localFailure (.nativeSetup iss))

set_option maxRecDepth 9000 in
/-- A direct writer below the reader level and an identifier outside the private-use range
are refused at setup with their typed causes and zero traffic. The valid `context19` still
submits its request (`req~ssr-integrity-lower-writer-refused~1`,
`req~ssr-e2e-native-identifier-refused~1`). -/
theorem native_response_setup_refused :
    nativeSetupRefusal { context19 with otherWriters := [some 0] }
      (.insufficientDirectWriter 2 0) = true ∧
    nativeSetupRefusal { context19 with otherWriters := [some 1] }
      (.insufficientDirectWriter 2 1) = true ∧
    nativeSetupRefusal { context19 with record.identifier := 0 } (.identifierRange 0) = true ∧
    (Composition.native agreement context19 agreement_ok).setupIssue = none ∧
    nativeCall.traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

-- The same causes come from the full `setupNativeProfile`, neutral setup included.
set_option maxRecDepth 9000 in
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with otherWriters := [some 0] } agreement 48 ==
    some ⟨"method","value",.insufficientDirectWriter 2 0⟩

set_option maxRecDepth 9000 in
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with otherWriters := [some 1] } agreement 48 ==
    some ⟨"method","value",.insufficientDirectWriter 2 1⟩

set_option maxRecDepth 9000 in
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile
  { context19 with record.identifier := 0 } agreement 48 ==
    some ⟨"method","value",.identifierRange 0⟩

set_option maxRecDepth 9000 in
#guard UPProtocol.Profile.Wires.Native.setupNativeProfile context19 agreement 48 == none

set_option maxRecDepth 9000 in
private def roleKey (loc : Locality) : RouteKey := { pPlan.key with locality := loc }

set_option maxRecDepth 9000 in
/-- A sending relation without a locality declaration. -/
private def relationFault : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,roleKey .missing,.name "b"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
/-- One receiver configuration fault shared by two empty-authority senders. -/
private def sharedFault : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,pPlan.key,.name "b"⟩,
    ⟨"backup",rawFields { pBare with service := 8 },pPlan.key,.name "b"⟩],.name "c"⟩

set_option maxRecDepth 9000 in
/-- A sender whose canonical locality differs from the receiver's. -/
private def localityClash : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,roleKey (.named "other"),.name "other"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Identity in
/-- The observed refusal is the receiving-role issue naming the client role, the origin, any
sending role and every affected sender, with zero traffic. -/
private def roleSetup (q : Plan) (problem : Problem) (origin : IssueOrigin)
    (affected : List RawSource) : Bool :=
  match validateReceiving ⟨"client", q⟩ with
  | .error i =>
    i.problem == problem && i.origin == origin && i.receivingRole == "client" &&
      i.sendingRole == origin.sendingRole && i.affectedSenders == affected &&
      setupRefusal (some {pCfg with plan := q}) (.receivingRole i)
  | .ok _ => false

set_option maxRecDepth 9000 in
/-- RPC client setup keeps the receiving-role diagnostic for a relation fault, a shared fault
over two senders and a canonical locality conflict, each with zero traffic. The valid plan
submits once (`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`,
`req~ssr-e2e-receiving-contexts-refusal-named~1`). -/
theorem receiving_role_setup_diagnostics :
    roleSetup relationFault .missingLocality (.senderRelation "server") [rawFields pBare] ∧
    roleSetup sharedFault .authorityMismatch .receiver
      [rawFields pBare, rawFields { pBare with service := 8 }] ∧
    roleSetup localityClash .localityConflict (.senderRelation "server") [rawFields pBare] ∧
    (pBase pProtInv).traffic.length = 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
/-- The single-sender response plan of the protected call, bound to resource 1. -/
private def singlePlan : Plan :=
  ⟨pPlan.key,[⟨"server",rawFields pBare,pPlan.key,.name "b"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
/-- RD7: only the receiver's declaration is bound to resource 2; the sender keeps resource 1. -/
private def receiverResource2 : Plan := { singlePlan with key.resource := 2 }

set_option maxRecDepth 9000 in
/-- An illegal fixed sink on a response route shared by two empty-authority senders. -/
private def sinkKey : RouteKey := { pPlan.key with sink := some (rawFields pSrc) }

set_option maxRecDepth 9000 in
private def responseSink : Plan :=
  ⟨sinkKey,[⟨"server",rawFields pBare,sinkKey,.name "b"⟩,
    ⟨"backup",rawFields { pBare with service := 8 },sinkKey,.name "b"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
/-- An internally consistent two-sender plan for resource 2, which a resource-1 call cannot
use. -/
private def key2 : RouteKey := { pPlan.key with resource := 2 }

set_option maxRecDepth 9000 in
private def bare2 : Uri := { pBare with resource := 2 }

set_option maxRecDepth 9000 in
private def plan2 : Plan :=
  ⟨key2,[⟨"server",rawFields bare2,key2,.name "b"⟩,
    ⟨"backup",rawFields { bare2 with service := 8 },key2,.name "b"⟩],.name "b"⟩

set_option maxRecDepth 9000 in
/-- Invoke, submit and observe with the plan bound under the nondefault role `clientA`. The
refusal names the expected issue, leaves no request or route and moves no traffic, return
charge or ingress debit. -/
private def misboundObserved (q : Plan) (issue : UPProtocol.Profile.Wires.Identity.ReceivingIssue) :
    Bool :=
  let cfg := { pCfg with role := "clientA", plan := q }
  let m := stepProfile (pBase pProtInv none {protection := some cfg}) (.both 101)
    (.act false 0 .observe)
  setupRefusal (some cfg) (.receivingRole issue) && m.returns == {} && m.ingress == {}

set_option maxRecDepth 9000 in
open UPProtocol.Profile.Wires.Identity in
/-- The validated issue of `q` under `clientA`, checked field by field and then observed. -/
private def misboundSetup (q : Plan) (problem : Problem) (origin : IssueOrigin)
    (affected : List RawSource) : Bool :=
  match validateReceiving ⟨"clientA", q⟩ with
  | .error i =>
    i.problem == problem && i.origin == origin && i.receivingRole == "clientA" &&
      i.sendingRole == origin.sendingRole && i.affectedSenders == affected &&
      misboundObserved q i
  | .ok _ => false

set_option maxRecDepth 9000 in
/-- A declaration bound to another tuple keeps its named diagnostic through invoke, submit and
observe, with zero traffic. The receiver bound to resource 2 is a `routeMismatch` naming
`clientA`, the sending role `server` and its sender. An illegal response sink is an
`invalidTuple` naming both senders. An internally valid resource-2 plan supplied to the
resource-1 call is the named `tupleIssue`, a `routeMismatch` naming `clientA` and both senders.
The correctly bound control submits once (`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`). -/
theorem misbound_receiving_setup_diagnostics :
    misboundSetup receiverResource2 .routeMismatch (.senderRelation "server")
      [rawFields pBare] ∧
    misboundSetup responseSink .invalidTuple .receiver
      [rawFields pBare, rawFields { pBare with service := 8 }] ∧
    (UPProtocol.Profile.Wires.Identity.validateReceiving ⟨"clientA", plan2⟩).toOption.isSome ∧
    misboundObserved plan2
      ⟨key2, "clientA", none, some (rawFields bare2), .routeMismatch, .receiver,
        [rawFields bare2, rawFields { bare2 with service := 8 }]⟩ ∧
    (pBase pProtInv none
      {protection := some { pCfg with role := "clientA", plan := singlePlan }}).traffic.length
      = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 9000 in
#guard tupleIssue { pCfg with role := "clientA", plan := plan2 } ==
  ⟨key2, "clientA", none, some (rawFields bare2), .routeMismatch, .receiver,
    [rawFields bare2, rawFields { bare2 with service := 8 }]⟩

end ServerTraces

section ResponseChecksAndClockFailure

/-- Differential trace. A stale cached sender set no longer refuses a reply from the
declared sender with the derived ID (formerly a false `identityMismatch`). A reply carrying an
ID outside the plan's declared set is still refused as undeclared, and the undeclared raw alias
is still refused for membership, whatever the cache holds
(`req~ssr-e2e-undeclared-id-refused~1`). -/
theorem stale_numbers_no_false_identity_refusal :
    let stale := pBase pProtInv none { protection := some { pCfg with numbers := ⟨5,[5]⟩ } }
    let good := sendTo stale pOk
    let other := sendTo stale (pEv pAns (pReply 0 0 0 [1] pTag 5))
    let alias := sendTo stale { pOk with rawSource := pBare }
    pOutcome good = pDelivOk ∧ good.ingress.totalClientRefusals = 0 ∧
    good.ingress.identityMismatch = 0 ∧
    pOutcome other = none ∧ other.ingress.undeclaredId = 1 ∧
    other.ingress.identityMismatch = 0 ∧
    pOutcome alias = none ∧ alias.ingress.undeclaredSource = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Concrete trace. The checked adapter refuses
`65536` and keeps the opaque top value `65535`. A route selecting `65535` delivers a matching
payload and refuses one tagged `65536` as an encoding mismatch. -/
theorem plain_encoding_width :
    let top := pBase pInv none { plain := .serialized 65535 }
    let wide := sendTo top { pPlain with outer := some (.serialized 65536 [1] true) }
    PlainWire.serialized? 65536 = none ∧
    (PlainWire.serialized? 65535).map PlainWire.encoding = some 65535 ∧
    pOutcome (sendTo top { pPlain with outer := some (.serialized 65535 [1] true) }) =
      pDelivOk ∧
    pOutcome wide = none ∧ wide.ingress.encoding = 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Concrete trace. A call to the empty-host alias of the method
resolves to the method. A tied encoding refusal and the later failed wall read count under the
same resolved method, never under the alias. The expiry counts once and adds no frame refusal,
and a repeated failure on the now terminal slot changes nothing. -/
theorem clock_failure_keyed_by_resolved_method :
    let s := sendTo (pBase { pInv with method := pBare, localAuthority := "b" })
      { pPlain with outer := some (.serialized 1 [1] true) }
    let t := stepProfile s (.wallFailed 106) .closeDue
    let again := stepProfile t (.wallFailed 107) .closeDue
    resolveLocal "b" pBare = pMeth ∧
    pOutcome t = pExpired ∧ t.ingress.encoding = 1 ∧ t.ingress.totalClientRefusals = 1 ∧
    t.ingress.deadlineClockFailures = 1 ∧
    faultObservation t pMeth (.client .encoding) = 1 ∧
    faultObservation t pMeth .deadlineClockFailure = 1 ∧
    faultObservation t pBare .deadlineClockFailure = 0 ∧
    again.ingress.deadlineClockFailures = 1 ∧
    faultObservation again pMeth .deadlineClockFailure = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end ResponseChecksAndClockFailure

private def cancelInvocation : Invocation :=
  { source := ⟨"client", 1, 1, 1, 0⟩, method := ⟨"server", 2, 1, 1, 1⟩, micros := 10000,
    payload := some [1], protectedRoute := false }

private def cancelResponse : ArrivalEvidence :=
  { response :=
      ⟨1, 0, cancelInvocation.method, cancelInvocation.source, 10, .cs4, some 0, some [9], none⟩
    responseCreatedAt := 101
    rawSource := cancelInvocation.method
    outer := some (.serialized 0 [9] true)
    ageRead := .sameAsDeadline }

private def cancelPass : Pass := { ready := [.request, .result, .callback] }

/-- A lease drop at 101 on the call pending since 100 cancels it: the response
arriving at 102 is counted late and never becomes the outcome, nothing is observable, and the
slot is reusable only as an abandoned call whose owners were released. Control: without the
drop the same response is delivered at 102 and observed at 103, and the slot is not reusable
while the lease is held. -/
theorem pending_lease_drop_regression :
    let m0 := stepInstant {} (.both 100)
      [.invoke false cancelInvocation none {}, .act false 0 (.submit .ok)]
    let m1 := stepProfile m0 (.both 101) (.act false 0 .dropLease)
    let m2 := stepProfile m1 (.both 102) (.deliver false 0 cancelResponse)
    let m3 := stepInstant m2 (.both 103)
      [.act false 0 .observe, .act false 0 (.cleanup cancelPass)]
    let c2 := stepProfile m0 (.both 102) (.deliver false 0 cancelResponse)
    let c3 := stepInstant c2 (.both 103)
      [.act false 0 .observe, .act false 0 (.cleanup cancelPass)]
    (m1.slots false).map (fun s => (s.leaseHeld, s.outcome)) = some (false, some .abandoned) ∧
    (m2.slots false).map (·.outcome) = some (some .abandoned) ∧
    m2.ingress.lateResponses = 1 ∧ m1.ingress.lateResponses = 0 ∧
    (m3.slots false).map (fun s => (s.observed.isSome, s.owned, slotAvailable s)) =
      some (false, [], true) ∧
    c2.ingress.lateResponses = 0 ∧
    (c2.slots false).map (fun s => (s.leaseHeld, s.outcome == some .abandoned,
      s.outcome.isSome)) = some (true, false, true) ∧
    (c3.slots false).map (fun s => (s.observed.isSome, slotAvailable s)) =
      some (true, false) := by
  decide +kernel

section CapacityDropTraces
open UPProtocol.Wires
open UPProtocol.Wires.E2E
open UPProtocol.Profile.Wires.Rpc
open UPProtocol.Profile.Wires.Sender

set_option maxRecDepth 9000 in
private def busyMethod : Uri :=
  { host := "srv", service := 1, instanceId := 1, major := 1, resource := 1 }

set_option maxRecDepth 9000 in
private def busyCaller : Uri :=
  { host := "cli", service := 2, instanceId := 1, major := 1, resource := 0 }

set_option maxRecDepth 9000 in
private def busyKey : RouteKey := ⟨.request, 1, some (rawFields busyMethod), .explicitNone⟩

set_option maxRecDepth 9000 in
private def busyComp (k : Kind) : Serialized.Composition UPProtocol.Wires.Bytes :=
  let dep : UPProtocol.Wires.Rpc.Deployment := ⟨none, [(0xf001, ⟨0xf002, 2, 1, none, none⟩)]⟩
  { inner := Serialized.bytesContract ⟨.raw, 0xf002, 1, false, false⟩, deployment := dep,
    outer := 0xf001, kind := k, maxExtent := 80, routeBound := 80,
    policy := ⟨dep, [(0xf001, 80)], []⟩ }

set_option maxRecDepth 9000 in
private def busyCallerId : Nat := (deriveID busyKey (rawFields busyCaller)).getD 0

set_option maxRecDepth 9000 in
private def busyReceiver : Option Receiver := do
  let role : SendingRole :=
    ⟨"srv", ⟨.response, 1, none, .explicitNone⟩, rawFields busyMethod, .unconfigured⟩
  let responder ← (openBoundResponder role none).toOption
  let caller : Relation := ⟨"cli", rawFields busyCaller, busyKey, .unconfigured⟩
  let table ← (rustTable ⟨busyKey, [caller], .unconfigured⟩ (fun _ => .counter)
    ⟨.asil, .e2e, .locked⟩ (fun _ => ⟨2, by decide, by decide⟩)).toOption
  return ⟨responder, table, .serialized (busyComp .request)⟩

set_option maxRecDepth 9000 in
/-- A fresh protected request with message ID `id` and E2E counter `counter`. -/
private def busyRequest (id counter : Nat) : ServerRequest :=
  let sender : E2E.Sender := ⟨.ofNat 32 busyCallerId, 10, 11, counter, false⟩
  { id := id, method := busyMethod, source := busyCaller, createdAt := 100, ttl := 20,
    protection := busyReceiver.map (·.snapshot ⟨busyCallerId, [busyCallerId]⟩),
    payload := some (.serialized (busyComp .request).outer
      ((Serialized.sendProtected (busyComp .request) sender [1] true).2.toOption.getD []) true) }

set_option maxRecDepth 9000 in
/-- Request 1 (counter 2) arrives while the handler runs request 0 (counter 1)
and is dropped with `RESOURCE_EXHAUSTED`. The drop commits no replay state, so after the handler
completes the same request is admitted and dispatched, with no wire refusal answer. Replay
protection is intact: the already delivered counter 1 is still refused as repeated. The governed
`serverAdmit`, called directly, keeps the held behaviour and refuses the retry. -/
theorem busy_drop_retry_regression :
    let m0 := stepProfile { receiver := busyReceiver } (.both 100) (.register busyMethod .record)
    let m1 := stepProfile m0 (.both 101) (.serverAdmit (busyRequest 0 1) true)
    let m2 := stepProfile m1 (.both 101) (.serverAdmit (busyRequest 1 2) true)
    let m3 := stepProfile m2 (.both 102) (.serverComplete (.success [42]) true)
    let m4 := stepProfile m3 (.both 102) (.serverAdmit (busyRequest 1 2) true)
    let replay := stepProfile m3 (.both 102) (.serverAdmit (busyRequest 2 1) true)
    let raw := serverAdmit (stepProfile (serverAdmit m1 (busyRequest 1 2) true).2 (.both 102)
      (.serverComplete (.success [42]) true)) (busyRequest 1 2) true
    m1.dispatched = [0] ∧ m2.dispatched = [0] ∧ m2.refusals = [.resourceExhausted] ∧
    m2.ingress = m1.ingress ∧ m3.handler.isNone = true ∧
    m4.dispatched = [0, 1] ∧ m4.handler.isSome = true ∧
    m4.refusals = [.resourceExhausted] ∧ m4.serverAnswers.map (·.wireRefusal) = [none] ∧
    replay.dispatched = [0] ∧
    replay.serverAnswers.map (·.wireRefusal) = [none, some (.advisory, .repeated)] ∧
    raw.1 = .wireRefused (.refused .advisory .repeated) := by
  decide +kernel

end CapacityDropTraces

#guard [2,3].all fun row =>
  (readDetail (fun _ => none) 16 row (some [0xff])).isNone &&
    (readDetail (fun _ => none) 16 row (some [])).isNone

end Rpc

end Execution

end Profile

end UPProtocol
