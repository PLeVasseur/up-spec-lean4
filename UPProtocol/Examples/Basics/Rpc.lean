-- SPDX-License-Identifier: Apache-2.0
import UPProtocol.Thm.Basics.Rpc

/-!
# Executable ground tests and concrete regressions for `UPProtocol.Thm.Basics.Rpc`

Relocated from `UPProtocol.Thm.Basics.Rpc` so `UPProtocol/Thm/` holds strictly symbolic parameterized theorems.
-/

namespace UPProtocol

namespace Basics

namespace Rpc

/-- Two valid methods can satisfy single-message rules and the provider copy duties but
disagree on the invoked endpoint; the client key and the provider policy both reject it. -/
theorem wrong_method :
    let id := UUID.mk 28672 (2^63)
    let q : UAttributes :=
      { kind := .request, id := some id, source := some ⟨"", 1, 1, 1, 0⟩,
        sink := some ⟨"", 1, 1, 1, 1⟩, priority := 5, ttl := 8 }
    let r : UAttributes :=
      { kind := .response, id := some ⟨28673, 2^63⟩, requestId := some id,
        sink := q.source, source := some ⟨"", 1, 1, 1, 2⟩, priority := 5, ttl := 8 }
    valid q false ∧ valid r false ∧ providerCopies q r ∧ providerReply q r = false ∧
      clientKey q r = false := by decide

/-- Neutral `advance` under the absent registration `StatusCodec.unsupported`; the concrete
vectors below carry no status-detail payload, so they hold under every codec. -/
private abbrev adv := advance .unsupported

/-- `advanceWith` under the absent registration `StatusCodec.unsupported`. -/
private abbrev advW := advanceWith .unsupported

/-- An unexpired correlated zero-TTL response carrying a
UUIDv4 own ID and raw status `-17` fails send-side `canSend`, yet passes `clientKey` and
`deliver?`. Under neutral `advance` it commits `.failed (-17) .absent` at or before the deadline;
under strict `canSend` receive admission it is classified as `.held _ .refused` and leaves the
call pending until expiry. No payload is present, so the result holds under every codec; the
vector uses the absent registration `StatusCodec.unsupported`. -/
theorem v4_zero_ttl_response_commits :
    let reqId := (V7.mk 1000 0 1).pack
    let v4Id : UUID := ⟨0x0190f0a41b2c4d3e, 0x8f40123456789abc⟩
    let q : UAttributes :=
      { kind := .request, id := some reqId,
        source := some ⟨"app.example", 0x8002, 1, 1, 0⟩,
        sink := some ⟨"hvac.example", 0x8000, 1, 1, 1⟩, priority := 5, ttl := 500 }
    let r : UAttributes :=
      { kind := .response, id := some v4Id, requestId := some reqId,
        source := q.sink, sink := q.source, priority := 5, ttl := 0, commstatus := some (-17) }
    let m : UMessage := ⟨some r, none⟩
    let active : Call := .active q .wall 1500
    v4Id.isV7 = false ∧
    canSend m = false ∧
    clientKey q r = true ∧
    deliver? m 1100 = some m ∧
    adv 1501 0 .observe (adv 1100 0 (.received m) active) =
      .done (.failed (-17) .absent) ∧
    classifyArrival canSend (.terminal true) 1100 m = .held m .refused ∧
    adv 1501 0 .observe
      (adv 1100 0 (classifyArrival canSend (.terminal true) 1100 m) active) =
      .done .timeout ∧
    advW canSend 1501 0 .observe (advW canSend 1100 0 (.received m) active) =
      .done .timeout := by decide +kernel

-- Check response matching and termination under
-- `dsn~up-attributes-client-response-match~2`, and
-- `dsn~communication-layer-rpc-client-terminal-event~2`.
private def s5Req : UAttributes :=
  { kind := .request, id := some (V7.mk 1000 0 1).pack,
    source := some ⟨"app.example", 0x8002, 1, 1, 0⟩,
    sink := some ⟨"hvac.example", 0x8000, 1, 1, 1⟩, priority := 5, ttl := 500 }

private def s5V4Resp : UMessage :=
  ⟨some { kind := .response, id := some ⟨0x0190f0a41b2c4d3e, 0x8f40123456789abc⟩,
          requestId := s5Req.id, source := s5Req.sink, sink := s5Req.source,
          priority := 5, ttl := 0, commstatus := some (-17) }, none⟩

private def s5UncorrResp : UMessage :=
  ⟨some { kind := .response, id := some (V7.mk 1001 0 2).pack,
          requestId := s5Req.id, source := some ⟨"hvac.example", 0x8000, 1, 1, 2⟩,
          sink := s5Req.source, priority := 5, ttl := 500, commstatus := some 0 }, none⟩

-- 01:L10: v4 zero-TTL correlated response commits -17 neutrally and is held under strict canSend.
#guard adv 1500 0 (.received s5V4Resp) (.active s5Req .wall 1500) =
  .done (.failed (-17) .absent)

#guard classifyArrival canSend (.terminal true) 1500 s5V4Resp = .held s5V4Resp .refused

-- Stage 5 dsn~up-attributes-client-response-match~2: uncorrelated candidate leaves call pending,
-- allowing a subsequent qualifying cancellation before deadline to commit .cancelled.
#guard adv 1200 0 (.stop .cancel)
  (adv 1100 0 (.received s5UncorrResp) (.active s5Req .wall 1500)) =
  .done (.stopped .cancelled)

-- Stage 5 dsn~communication-layer-rpc-client-terminal-event~2: exact deadline t == D commits
-- immutably, whereas strictly past D (t > D) commits .timeout even on a late .stop .cancel.
#guard adv 1501 0 .observe
  (adv 1500 0 (.received s5V4Resp) (.active s5Req .wall 1500)) = .done (.failed (-17) .absent)

#guard adv 1501 0 (.stop .cancel) (.active s5Req .wall 1500) = .done .timeout

-- Cross zero and positive TTL with absent, v4 and v7 IDs at exact deadline (t = 105),
-- covering both raw error (-17) and omitted success status, plus strict admission refusal.
private def b04Req : UAttributes :=
  { kind := .request, id := some (V7.mk 100 0 1).pack,
    source := some ⟨"client", 1, 1, 1, 0⟩, sink := some ⟨"method", 2, 1, 1, 1⟩,
    priority := 5, ttl := 5 }

private def b04Active : Call := .active b04Req .wall 105

private def b04V4 : UUID := ⟨16384, 2^63⟩

private def b04V7 : UUID := (V7.mk 104 0 1).pack

private def b04Msg (id : Option UUID) (ttl : Scalar32) (st : Option Int32) : UMessage :=
  ⟨some { kind := .response, id := id, requestId := b04Req.id,
          source := b04Req.sink, sink := b04Req.source,
          priority := 5, ttl := ttl, commstatus := st }, none⟩

-- Zero TTL commits at deadline for absent, v4 and v7 IDs (error and omitted success).
#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg none 0 (some (-17)))) b04Active) =
  .done (.failed (-17) .absent)

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg (some b04V4) 0 (some (-17))))
  b04Active) = .done (.failed (-17) .absent)

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg (some b04V7) 0 (some (-17))))
  b04Active) = .done (.failed (-17) .absent)

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg none 0 none)) b04Active) =
  .done (.success none)

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg (some b04V4) 0 none)) b04Active) =
  .done (.success none)

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg (some b04V7) 0 none)) b04Active) =
  .done (.success none)

-- Positive TTL requires unexpired v7 ID: absent and v4 stay pending and expire at 106.
#guard adv 105 0 (.received (b04Msg none 1 (some (-17)))) b04Active = b04Active

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg none 1 (some (-17)))) b04Active) =
  .done .timeout

#guard adv 105 0 (.received (b04Msg (some b04V4) 1 (some (-17)))) b04Active = b04Active

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg (some b04V4) 1 (some (-17))))
  b04Active) = .done .timeout

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg (some b04V7) 1 (some (-17))))
  b04Active) = .done (.failed (-17) .absent)

#guard adv 105 0 (.received (b04Msg none 1 none)) b04Active = b04Active

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg none 1 none)) b04Active) =
  .done .timeout

#guard adv 105 0 (.received (b04Msg (some b04V4) 1 none)) b04Active = b04Active

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg (some b04V4) 1 none)) b04Active) =
  .done .timeout

#guard adv 106 0 .observe (adv 105 0 (.received (b04Msg (some b04V7) 1 none)) b04Active) =
  .done (.success none)

-- Strict admission (`canSend`) still refuses absent-ID and v4-ID responses even at zero TTL.
#guard advW canSend 105 0 (.received (b04Msg none 0 (some (-17)))) b04Active = b04Active

#guard advW canSend 105 0 (.received (b04Msg (some b04V4) 0 (some (-17)))) b04Active =
  b04Active

-- Hold identical status-10 send-valid correlated fields fixed across provisional, advisory,
-- refused, unaccepted terminal with intervening cancellation, and caller-accepted terminal.
private def b09Status10 : UMessage := b04Msg (some b04V7) 5 (some 10)

#guard canSend b09Status10 = true

#guard classifyArrival canSend .provisional 103 b09Status10 = .held b09Status10 .provisional

#guard classifyArrival canSend .advisory 103 b09Status10 = .held b09Status10 .advisory

#guard classifyArrival canSend (.terminal false) 103 b09Status10 = .held b09Status10 .provisional

#guard classifyArrival (fun _ => false) (.terminal true) 103 b09Status10 =
  .held b09Status10 .refused

#guard classifyArrival canSend (.terminal true) 103 b09Status10 = .received b09Status10

#guard adv 103 0 (classifyArrival canSend .provisional 103 b09Status10) b04Active = b04Active

#guard adv 103 0 (classifyArrival canSend .advisory 103 b09Status10) b04Active = b04Active

#guard adv 103 0 (classifyArrival canSend (.terminal false) 103 b09Status10) b04Active =
  b04Active

-- Intervening cancellation between arrival (.terminal false) and acceptance (.terminal true) wins.
#guard adv 105 0 (classifyArrival canSend (.terminal true) 105 b09Status10)
  (adv 104 0 (.stop .cancel)
    (adv 103 0 (classifyArrival canSend (.terminal false) 103 b09Status10) b04Active)) =
  .done (.stopped .cancelled)

-- Caller-accepted terminal response commits exact failure status 10.
#guard adv 103 0 (classifyArrival canSend (.terminal true) 103 b09Status10) b04Active =
  .done (.failed 10 .absent)

#guard let p : UAttributes :=
         { kind := .publish, source := some ⟨"p",1,1,1,32768⟩, id := some ⟨0,0⟩ }
       preRoute ⟨some p, none⟩ 10 false true == .ok &&
         preRoute ⟨some p, none⟩ 10 true true == .invalidArgument &&
         preRoute ⟨some { p with ttl := 1 }, none⟩ 10 false false == .invalidArgument

end Rpc

end Basics

end UPProtocol
