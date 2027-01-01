-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Examples.Profile.Execution.Rpc.Common

/-!
# Server admission, refusal table, and reply traces for `UPProtocol.Thm.Profile.Execution.Rpc`

Kernel-checked ground traces covering empty protected requests, ordered server admission,
busy vs free admission precedence, refusal answer tables, age cutoffs, refusal ownership,
and handler result preservation.
-/

namespace UPProtocol

namespace Profile

namespace Execution

namespace Rpc
open UPProtocol.Execution
open UPProtocol.Execution.Rpc
open UPProtocol.Wires.E2E
open UPProtocol.Examples.Profile.Execution.Rpc.Common

section ServerTraces
open UPProtocol.Wires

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

end ServerTraces

end Rpc

end Execution

end Profile

end UPProtocol
