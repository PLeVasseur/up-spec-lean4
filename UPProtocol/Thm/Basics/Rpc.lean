import UPProtocol.Spec.Basics.Rpc
import UPProtocol.Thm.Basics.UAttributes

/-!
# Request context, provider bytes and deadline provenance proofs

## Main definitions
`reply` constructs a service result. `providerCopies` and `providerReply` state the provider copy
duties. `clientKey` is the separate client correlation key. `Admission`, `classifyArrival`,
`consumeWith`, `consume`, `advanceWith` and `advance` separate receive admission from send-side
validation and model the client's terminal-outcome duties.

## Main theorems
`reply_passes`, `production_fresh`, `expired_not_delivered`, `commit_survives`, `clientKey_iff`,
`nonterminal_pending`, `admitted_response_commits`, `admitted_error_status_exact`,
`uncorrelated_keeps_pending`, `deadline_past_expires` and `v4_zero_ttl_response_commits`.

## up-spec References
basics/error_model.adoc:220–314, `dsn~service-error-model-failed-rpc~3`,
basics/uattributes.adoc:895–967, `dsn~up-attributes-response-correlation-id~2`,
`dsn~up-attributes-client-response-match~2`, basics/payload_encoding_registry.adoc:100–217,
up-l2/api.adoc:666–850, `dsn~communication-layer-rpc-client-terminal-event~2`,
`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`,
`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`,
`dsn~communication-layer-rpc-client-deadline-clock~1`,
up-l2/execution/operation-kinds-and-waits.adoc (wait outcomes).
-/

namespace UPProtocol.Basics.Rpc

/-- A valid request supplies exactly the endpoints and ID needed for a reply. -/
theorem reply_inputs (q : UAttributes) (p : Bool) (kind : q.kind = .request) (ok : valid q p) :
    endpoint q.source UUri.reply ∧ endpoint q.sink UUri.method ∧ q.id.any UUID.isV7 := by
  simp [valid, shape, kind] at ok
  grind

/-- Reply fields pass the selected contract for a checked serialized-Any input. Production checks
ID freshness and detail envelopes separately. -/
theorem reply_passes (q : UAttributes) (p : Bool) (kind : q.kind = .request) (ok : valid q p)
    (id : UUID) (v7 : id.isV7) (result : Outcome) (wf : result.wellFormed) :
    conforms q result (reply q id result) := by
  obtain ⟨src, dst, req⟩ := reply_inputs q p kind ok
  have present : q.id.isSome := by cases h : q.id <;> simp_all
  simp [conforms, reply, canSend, valid, shape, providerCopies, providerReply, src, dst, req,
    present, kind, v7, request_priority_domain q p ok, wf]
  decide

/-- A returned production record extends the history with a previously absent response ID. -/
theorem production_fresh (m out : UMessage) (r : Outcome) (l l' : History) (rev t b : Nat)
    (h : produce? m r l rev t b = some (out, l')) :
    ∃ x, l' = x :: l ∧ x.pack ∉ l.map V7.pack ∧
      out.attributes.bind (·.id) = some x.pack ∧ some x.pack ≠ m.attributes.bind (·.id) := by
  simp [produce?, Option.bind_eq_some_iff, guard, failure, Alternative.failure] at h
  obtain ⟨a, ha, _, x, _, ⟨hne, fresh⟩, rfl, rfl⟩ := h
  exact ⟨x, rfl, by simpa using fresh, rfl, by simpa [ha] using hne⟩

/-- Production refuses an outcome whose detail is not a decodable Any envelope. -/
theorem malformed_detail_refused (m : UMessage) (log : History) (rev t b : Nat)
    (msg : Option String) (ds : List Proto.Bytes) (bad : ds.all Proto.anyValid = false) :
    produce? m (.offline (some (msg, ds))) log rev t b = none := by
  simp [produce?, Outcome.wellFormed, bad, guard, failure, Alternative.failure]

/-- Dropping an unknown present tag would change failure into success. -/
theorem unknown_status_loss :
    interpret (some 99) none none false = .failed 99 none ∧
    interpret (some (-99)) none none false = .failed (-99) none ∧
    interpret none none none false = .success none := by decide

/-- All nonzero raw statuses fail regardless of encoding, detail parsing or extraction policy. -/
theorem failure_preserved (n : Int32) (ne : n ≠ 0) (e : Option Id16) (p : Option Proto.Bytes)
    (extract : Bool) : ∃ detail, interpret (some n) e p extract = .failed n detail := by
  simp [interpret, ne]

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

/-- With exact provider context two different invoked endpoints cannot pass. -/
theorem method_preserved (q r : UAttributes) (h : providerReply q r) : r.source = q.sink := by
  simp [providerReply] at h
  exact h.2

/-- The client key holds exactly for a response with a present matching `requestId` and
reversed endpoints (`dsn~up-attributes-client-response-match~2`), in both directions. -/
theorem clientKey_iff (q r : UAttributes) :
    clientKey q r ↔ r.kind = .response ∧ r.requestId.isSome ∧ r.requestId = q.id ∧
      r.source = q.sink ∧ r.sink = q.source := by
  simp [clientKey]

/-- The response's own ID, status, priority, TTL and other non-key fields never affect
client correlation; the provider copy duties stay separate obligations. -/
theorem clientKey_ignores_copies (q r : UAttributes) (id : Option UUID) (p : Int32)
    (t : Scalar32) (c : Option Int32) (e : Option Id16) :
    clientKey q { r with id := id, priority := p, ttl := t, commstatus := c, encoding := e } =
      clientKey q r := by
  simp [clientKey]

/-- Every exact provider reply is correlated by the client key. -/
theorem providerReply_clientKey (q r : UAttributes) (h : providerReply q r) : clientKey q r := by
  simp only [providerReply, providerCopies, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [clientKey, decide_eq_true_eq]
  obtain ⟨⟨⟨⟨⟨-, hk⟩, hq⟩, -⟩, hreq, hsink, -, -⟩, hsrc⟩ := h
  exact ⟨by revert hk; cases r.kind <;> decide, hreq ▸ hq, hreq, hsrc, hsink⟩

/-- A retry strictly past a positive message TTL never delivers, regardless of correlation. -/
theorem expired_not_delivered (a : UAttributes) (p : Option Proto.Bytes) (i : UUID) (now : Nat)
    (hi : a.id = some i) (positive : 0 < a.ttl.val) (late : i.timestamp + a.ttl.val < now) :
    deliver? ⟨some a, p⟩ now = none := by
  simp [deliver?, hi, UUID.expired, positive, late]

/-- A committed result, including abandonment, survives any sequence of later observations. -/
theorem commit_survives (r : Result) (events : List (Nat × Nat × Event)) :
    events.foldl (fun c e => advance e.1 e.2.1 e.2.2 c) (.done r) = .done r := by
  induction events with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- A committed result survives any sequence of events under any receive-admission policy
(`dsn~communication-layer-rpc-client-terminal-event~2`). -/
theorem commit_survives_with (policy : Admission) (r : Result)
    (events : List (Nat × Nat × Event)) :
    events.foldl (fun c e => advanceWith policy e.1 e.2.1 e.2.2 c) (.done r) = .done r := by
  induction events with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- At the exact bound a generic wait accepts the offered result. -/
theorem wait_tie {α : Type} (n : Nat) (passed offered : α) :
    waitResult n n passed none (some offered) = some offered := by
  simp [waitResult, isWithinDeadline]

/-- Past the invocation deadline a monotonic call times out independently of wall-clock time. -/
theorem monotonic_timeout (q : UAttributes) (wall mono t d : Nat) (e : Event) (late : d < mono) :
    advance wall mono e (.active q (.monotonic t) d) = .done .timeout := by
  cases e <;> simp [advance, advanceWith, isWithinDeadline, Nat.not_le.mpr late]

/-- Strictly past the invocation deadline on the selected clock, the first serialized decision
commits `.timeout` regardless of the event (`dsn~communication-layer-rpc-client-terminal-event~2`),
even if no timeout timer has fired yet. -/
theorem deadline_past_expires (policy : Admission) (q : UAttributes) (c : Clock)
    (wall mono d : Nat) (e : Event)
    (late : d < match c with | .wall => wall | .monotonic _ => mono) :
    advanceWith policy wall mono e (.active q c d) = .done .timeout := by
  cases c <;> cases e <;> simp [advanceWith, isWithinDeadline, Nat.not_le.mpr late]

/-- A failed required deadline-clock read while pending expires the call
(`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`), whatever the readings. -/
theorem clock_failure_expires (q : UAttributes) (c : Clock) (wall mono d : Nat) :
    advance wall mono .clockFailed (.active q c d) = .done .timeout := by
  simp [advance, advanceWith]

/-- An advisory, provisional or refused arrival commits nothing
(`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`): before the deadline the call
stays active, and after it the call can only expire. -/
theorem nonterminal_pending (q : UAttributes) (c : Clock) (wall mono d : Nat) (m : UMessage)
    (why : Pending) :
    advance wall mono (.held m why) (.active q c d) =
      advance wall mono .observe (.active q c d) := by
  simp [advance, advanceWith]

/-- A stop never commits success: every stopped outcome carries a failure status. -/
theorem stop_not_ok (s : Stop) : s.code ≠ .ok := by
  cases s with
  | cancel => decide
  | sendFailed c => exact c.property
  | peerFailed c => exact c.property

/-- The client policy completes only on the client key, without requiring copied fields. -/
theorem consume_exact (q r : UAttributes) (p : Option Proto.Bytes) (extract : Bool) (x : Result)
    (ok : consume q ⟨some r, p⟩ extract = some x) :
    r.kind = .response ∧ r.requestId.isSome ∧ r.requestId = q.id ∧ r.source = q.sink ∧
      r.sink = q.source := by
  simp [consume, consumeWith, neutralAdmission, guard, Option.bind_eq_some_iff, failure,
    Alternative.failure] at ok
  exact (clientKey_iff q r).mp ok.1

/-- For every admitted, unexpired, correlated terminal response accepted while pending and at or
before the invocation deadline (`t ≤ D`), the client commits the exact interpreted status
(`dsn~communication-layer-rpc-client-terminal-event~2`, `01:L10`). -/
theorem admitted_response_commits (policy : Admission) (q r : UAttributes)
    (p : Option Proto.Bytes) (clk : Clock) (wall mono d : Nat)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (hd : deliver? ⟨some r, p⟩ wall = some ⟨some r, p⟩)
    (ha : policy ⟨some r, p⟩ = true) (hk : clientKey q r = true) :
    advanceWith policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .done (interpret r.commstatus r.encoding p true) := by
  cases clk <;> simp [advanceWith, hd, consumeWith, ha, hk, isWithinDeadline, within, guard]

/-- Every admitted, unexpired, correlated terminal error response at or before the deadline commits
its exact non-zero numeric status code (including unrecognized signed 32-bit raw codes such as
`-17`), independently of send-side `canSend` validation. -/
theorem admitted_error_status_exact (policy : Admission) (q r : UAttributes)
    (p : Option Proto.Bytes) (clk : Clock) (wall mono d : Nat) (code : Int32) (ne : code ≠ 0)
    (hcode : r.commstatus = some code)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (hd : deliver? ⟨some r, p⟩ wall = some ⟨some r, p⟩)
    (ha : policy ⟨some r, p⟩ = true) (hk : clientKey q r = true) :
    ∃ detail, advanceWith policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .done (.failed code detail) := by
  rw [admitted_response_commits policy q r p clk wall mono d within hd ha hk, hcode]
  simp [interpret, ne]

/-- Every admitted, unexpired, correlated terminal response with effective `Ok` (`0` or absent) at
or before the deadline commits success with the exact received optional payload (distinguishing
absent `none` from present empty `some []`). -/
theorem admitted_ok_payload_preserved (policy : Admission) (q r : UAttributes)
    (p : Option Proto.Bytes) (clk : Clock) (wall mono d : Nat)
    (hok : r.commstatus.getD 0 = 0)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (hd : deliver? ⟨some r, p⟩ wall = some ⟨some r, p⟩)
    (ha : policy ⟨some r, p⟩ = true) (hk : clientKey q r = true) :
    advanceWith policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .done (.success p) := by
  rw [admitted_response_commits policy q r p clk wall mono d within hd ha hk]
  simp [interpret, hok]

/-- An uncorrelated candidate commits no terminal outcome and leaves an active invocation pending
at or before the deadline (`dsn~up-attributes-client-response-match~2`), so a later qualifying
terminal event (response, cancellation, send/peer failure, or expiry) still governs the call. -/
theorem uncorrelated_keeps_pending (policy : Admission) (q r : UAttributes)
    (p : Option Proto.Bytes) (clk : Clock) (wall mono d : Nat)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (uncorr : clientKey q r = false) :
    advanceWith policy wall mono (.received ⟨some r, p⟩) (.active q clk d) = .active q clk d := by
  have hcons : consumeWith policy q ⟨some r, p⟩ true = none := by
    simp [consumeWith, uncorr, guard, failure, Alternative.failure]
  cases hdel : deliver? ⟨some r, p⟩ wall with
  | none => cases clk <;> simp [advanceWith, hdel, isWithinDeadline, within]
  | some m =>
    have hm : m = ⟨some r, p⟩ := by
      simp [deliver?, Option.bind_eq_some_iff] at hdel
      obtain ⟨_, _, _, rfl⟩ := hdel
      rfl
    subst hm
    cases clk <;> simp [advanceWith, hdel, hcons, isWithinDeadline, within]

/-- An arrival rejected by a receive-admission policy is classified as `.held m .refused` and
commits nothing while pending (`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`). -/
theorem classified_refusal_held (policy : Admission) (wall : Nat) (m : UMessage)
    (hrej : policy m = false) :
    classifyArrival policy wall m = .held m .refused := by
  simp [classifyArrival, hrej]

/-- Regression proof for `01:L10` (`LRC-30`): an unexpired correlated zero-TTL response carrying a
UUIDv4 own ID and raw status `-17` fails send-side `canSend`, yet passes `clientKey` and
`deliver?`. Under neutral `advance` it commits `.failed (-17) none` at or before the deadline;
under strict `canSend` receive admission it is classified as `.held _ .refused` and leaves the
call pending until expiry. -/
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
    advance 1501 0 .observe (advance 1100 0 (.received m) active) = .done (.failed (-17) none) ∧
    classifyArrival canSend 1100 m = .held m .refused ∧
    advance 1501 0 .observe (advance 1100 0 (classifyArrival canSend 1100 m) active) =
      .done .timeout ∧
    advanceWith canSend 1501 0 .observe (advanceWith canSend 1100 0 (.received m) active) =
      .done .timeout := by decide +kernel

-- Concrete #guard verification for 01:L10, dsn~up-attributes-client-response-match~2,
-- and dsn~communication-layer-rpc-client-terminal-event~2.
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
#guard advance 1500 0 (.received s5V4Resp) (.active s5Req .wall 1500) = .done (.failed (-17) none)
#guard classifyArrival canSend 1500 s5V4Resp = .held s5V4Resp .refused

-- Stage 5 dsn~up-attributes-client-response-match~2: uncorrelated candidate leaves call pending,
-- allowing a subsequent qualifying cancellation before deadline to commit .cancelled.
#guard advance 1200 0 (.stop .cancel)
  (advance 1100 0 (.received s5UncorrResp) (.active s5Req .wall 1500)) =
  .done (.stopped .cancelled)

-- Stage 5 dsn~communication-layer-rpc-client-terminal-event~2: exact deadline t == D commits
-- immutably, whereas strictly past D (t > D) commits .timeout even on a late .stop .cancel.
#guard advance 1501 0 .observe
  (advance 1500 0 (.received s5V4Resp) (.active s5Req .wall 1500)) = .done (.failed (-17) none)
#guard advance 1501 0 (.stop .cancel) (.active s5Req .wall 1500) = .done .timeout

end UPProtocol.Basics.Rpc
