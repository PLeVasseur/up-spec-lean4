import UPProtocol.Spec.Basics.Rpc
import UPProtocol.Thm.Basics.UAttributes

/-!
# Request context, provider bytes and deadline provenance proofs

## Main definitions
`reply` constructs a service result. `providerCopies` and `providerReply` state the provider copy
duties. `clientKey` is the separate client correlation key. `ErrorDetail`, `Admission`, `Arrival`,
`classifyArrival`, `consumeWith`, `consume`, `advanceWith` and `advance` separate receive
admission, TTL delivery, arrival kind and caller acceptance from send-side validation.

## Main theorems
Every statement is parametric in the wire-format hook (`Codec`, `StatusCodec`); none names a
concrete serialized format. Lawful codecs (`StatusCodec.Lawful`) are required only where bytes
must read back. `reply_passes`, `produced_error_decodes_matching`, `malformed_detail_refused`,
`production_fresh`, `deliver_iff`, `expired_not_delivered`,
`commit_survives`, `clientKey_iff`, `failure_preserved`, `classifyArrival_received_iff`,
`outcome_bytes_empty`, `conforms_empty_payload`,
`classified_nonaccepted_pending`, `nonterminal_pending`, `admitted_response_commits`,
`admitted_zero_ttl_commits`, `admitted_positive_v7_commits`, `admitted_error_status_exact`,
`admitted_ok_payload_preserved`, `uncorrelated_keeps_pending`, `deadline_past_expires` and
`v4_zero_ttl_response_commits`.

## up-spec References
basics/error_model.adoc:220–314, `dsn~service-error-model-error-status-payload~1`,
`dsn~service-error-model-error-status-code~1`, `dsn~service-error-model-failed-rpc~3`,
`dsn~service-error-model-failed-rpc-status~2`,
`dsn~service-error-model-failed-rpc-status-available~2`,
`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`,
basics/uattributes.adoc:342–360,895–967, `dsn~up-attributes-ttl-timeout~3`,
`dsn~up-attributes-ttl~2`, `dsn~up-attributes-response-correlation-id~2`,
`dsn~up-attributes-client-response-match~2`, basics/payload_encoding_registry.adoc:100–217,
up-l2/api.adoc:666–852, `dsn~communication-layer-rpc-client-terminal-event~2`,
`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`,
`dsn~communication-layer-rpc-client-invoke-result~2`,
`dsn~communication-layer-rpc-client-invoke-error~2`,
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
    (c : Codec) (id : UUID) (v7 : id.isV7) (fresh : some id ≠ q.id)
    (result : Outcome) (wf : result.wellFormed c) :
    conforms c q result (reply c q id result) := by
  obtain ⟨src, dst, req⟩ := reply_inputs q p kind ok
  have present : q.id.isSome := by cases h : q.id <;> simp_all
  simp [conforms, reply, canSend, valid, shape, providerCopies, providerReply, src, dst, req,
    present, kind, v7, request_priority_domain q p ok, wf, fresh]
  cases result <;> simp only [Outcome.status] <;> decide

/-- A returned production record extends the history with a previously absent response ID. -/
theorem production_fresh (c : Codec) (m out : UMessage) (r : Outcome) (l l' : History)
    (rev t b : Nat) (h : produce? c m r l rev t b = some (out, l')) :
    ∃ x, l' = x :: l ∧ x.pack ∉ l.map V7.pack ∧
      out.attributes.bind (·.id) = some x.pack ∧ some x.pack ≠ m.attributes.bind (·.id) := by
  simp [produce?, Option.bind_eq_some_iff, guard, failure, Alternative.failure] at h
  obtain ⟨a, ha, _, x, _, ⟨hne, fresh⟩, rfl, rfl⟩ := h
  exact ⟨x, rfl, by simpa using fresh, rfl, by simpa [ha] using hne⟩

/-- Production refuses an outcome whose detail the codec cannot represent (for example a detail
that is not a decodable Any envelope). -/
theorem malformed_detail_refused (c : Codec) (m : UMessage) (log : History) (rev t b : Nat)
    (msg : Option String) (ds : List Bytes)
    (bad : c.representable ⟨ofUCode .unavailable, msg, ds⟩ = false) :
    produce? c m (.offline (some (msg, ds))) log rev t b = none := by
  simp [produce?, Outcome.wellFormed, bad, guard, failure, Alternative.failure]

/-- (`req~ustatus-data-model-proto-write~2`,
`dsn~service-error-model-error-status-code~1`):
checked error responses with supplied status detail emitted by `produce?` under a lawful codec
carry a `UStatus` payload that decodes via the codec's reader to the exact emitted `UStatus` whose
`code` equals the outer `commstatus`, and extract cleanly as `.matched` when consumed. -/
theorem produced_error_decodes_matching (c : Codec) (hc : c.Lawful) (req out : UMessage)
    (q : UAttributes) (msg : Option String) (ds : List Bytes) (log log' : History)
    (rev t b : Nat) (hq : req.attributes = some q)
    (h : produce? c req (.offline (some (msg, ds))) log rev t b = some (out, log')) :
    let expected : UStatus := ⟨ofUCode .unavailable, msg, ds⟩
    out.payload = some (c.write expected) ∧
    out.payload.bind c.read? = some expected ∧
    out.attributes.bind (·.commstatus) = some expected.code ∧
    consume c.toStatusCodec q out true = some (.failed expected.code (.matched expected)) := by
  simp [produce?, hq, Option.bind_eq_some_iff, guard, failure, Alternative.failure] at h
  obtain ⟨⟨hcan, hkind, hwf⟩, x, _, _, rfl, rfl⟩ := h
  have hrep : c.representable ⟨ofUCode .unavailable, msg, ds⟩ = true := hwf
  have hrt := hc _ hrep
  have hvalid : valid q req.payload.isSome = true := by simpa [canSend, hq] using hcan
  have hqId : q.id.isSome = true := by
    have hk : q.kind = .request := by revert hkind; cases q.kind <;> decide
    have ⟨_, _, hreq⟩ := reply_inputs q req.payload.isSome hk hvalid
    cases hid : q.id <;> simp_all
  have hcode : Int32.ofNat (Outcome.offline (some (msg, ds))).status.toNat =
      ofUCode .unavailable := rfl
  have hne : ofUCode .unavailable ≠ 0 := by decide
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [reply, Outcome.bytes, hrt]
  · simp [reply, hcode]
  · simp [consume, consumeWith, neutralAdmission, reply, clientKey, hqId, guard, interpret,
      hcode, hne, Outcome.bytes, hrt, classifyDetail]

/-- Presentation invariant for `ErrorDetail` (`dsn~service-error-model-failed-rpc~3`,
`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`): a `.matched` detail agrees exactly
with the outer `Int32` code, whereas any `.diagnosticOnly` detail strictly disagrees with it. -/
def ErrorDetail.validFor (outer : Int32) : ErrorDetail → Prop
  | .absent => True
  | .matched st => st.code = outer
  | .diagnosticOnly st => st.code ≠ outer

/-- `classifyDetail` always satisfies `ErrorDetail.validFor`. -/
theorem classifyDetail_validFor (outer : Int32) (o : Option UStatus) :
    (classifyDetail outer o).validFor outer := by
  cases o with
  | none => trivial
  | some st =>
    unfold classifyDetail
    by_cases h : st.code = outer
    · simp [h, ErrorDetail.validFor]
    · simp [h, ErrorDetail.validFor]

/-- Dropping an unknown present tag would change failure into success, under every codec. -/
theorem unknown_status_loss (sc : StatusCodec) :
    interpret sc (some 99) none none false = .failed 99 .absent ∧
    interpret sc (some (-99)) none none false = .failed (-99) .absent ∧
    interpret sc none none none false = .success none := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [interpret, classifyDetail] <;> decide

/-- All nonzero raw statuses fail regardless of encoding, detail parsing or extraction policy,
and any exposed detail obeys the matched vs diagnostic-only presentation invariant. -/
theorem failure_preserved (sc : StatusCodec) (n : Int32) (ne : n ≠ 0) (e : Option Id16)
    (p : Option Bytes) (extract : Bool) :
    ∃ detail, interpret sc (some n) e p extract = .failed n detail ∧ detail.validFor n := by
  refine ⟨classifyDetail n (if extract && e == some sc.encoding then p.bind sc.read? else none),
    by simp [interpret, ne], classifyDetail_validFor n _⟩

/-- A decoded payload `UStatus` whose `code` equals the exact outer `commstatus` is exposed as
`.matched`. -/
theorem interpret_matched (sc : StatusCodec) (n : Int32) (ne : n ≠ 0) (p : Option Bytes)
    (st : UStatus) (hdec : p.bind sc.read? = some st) (heq : st.code = n) :
    interpret sc (some n) (some sc.encoding) p true = .failed n (.matched st) := by
  simp [interpret, ne, hdec, classifyDetail, heq]

/-- A decoded payload `UStatus` whose `code` disagrees with the outer `commstatus` (including an
omitted implicit-zero `code = 0`) is exposed strictly as `.diagnosticOnly`
(`dsn~service-error-model-failed-rpc-mismatch-diagnostic~1`). -/
theorem interpret_mismatch_diagnostic (sc : StatusCodec) (n : Int32) (ne : n ≠ 0)
    (p : Option Bytes) (st : UStatus) (hdec : p.bind sc.read? = some st) (hne : st.code ≠ n) :
    interpret sc (some n) (some sc.encoding) p true = .failed n (.diagnosticOnly st) := by
  simp [interpret, ne, hdec, classifyDetail, hne]

/-- Malformed or undecodable payload bytes yield `.absent` detail without altering the outer
failure code. -/
theorem interpret_malformed_absent (sc : StatusCodec) (n : Int32) (ne : n ≠ 0)
    (e : Option Id16) (p : Option Bytes) (extract : Bool) (hbad : p.bind sc.read? = none) :
    interpret sc (some n) e p extract = .failed n .absent := by
  by_cases h : extract && e == some sc.encoding <;> simp [interpret, ne, h, hbad, classifyDetail]

/-- Detail extraction never consults the codec when the announced encoding is not the codec's
registered encoding: no encoding identifier is privileged (`basics/error_model.adoc:289–312`). -/
theorem interpret_foreign_encoding_absent (sc : StatusCodec) (n : Int32) (ne : n ≠ 0)
    (e : Option Id16) (p : Option Bytes) (extract : Bool) (hforeign : e ≠ some sc.encoding) :
    interpret sc (some n) e p extract = .failed n .absent := by
  have h : (e == some sc.encoding) = false := by simpa using hforeign
  simp [interpret, ne, h, classifyDetail]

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
  simp only [providerReply, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2.1

/-- Omitting success or recycling the request identifier is never a provider action. -/
theorem provider_identity (q r : UAttributes) (h : providerReply q r) :
    r.id ≠ q.id ∧ ∃ n, r.commstatus = some n ∧ 0 ≤ n ∧ n ≤ 16 := by
  simp [providerReply] at h
  refine ⟨h.1.2.2, ?_⟩
  cases e : r.commstatus <;> simp [e] at h ⊢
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
  obtain ⟨⟨⟨⟨⟨-, hk⟩, hq⟩, -⟩, hreq, hsink, -, -⟩, hsrc, -⟩ := h.1
  exact ⟨by revert hk; cases r.kind <;> decide, hreq ▸ hq, hreq, hsrc, hsink⟩

/-- Exact characterization of `deliver?` (`dsn~up-attributes-ttl~2`,
`dsn~up-attributes-ttl-timeout~3`): zero TTL always delivers without reading `id` or timestamp,
whereas positive TTL requires a present unexpired UUIDv7 `id`. -/
theorem deliver_iff (a : UAttributes) (p : Option Bytes) (wall : Nat) :
    deliver? ⟨some a, p⟩ wall = some ⟨some a, p⟩ ↔
      a.ttl.val = 0 ∨ (∃ i, a.id = some i ∧ i.isV7 = true ∧ wall ≤ i.timestamp + a.ttl.val) := by
  by_cases h0 : a.ttl = 0
  · simp [deliver?, h0]
  · have hpos : 0 < a.ttl.val := by
      have : a.ttl.val ≠ 0 := fun hz => h0 (Fin.ext hz)
      omega
    have hvne : a.ttl.val ≠ 0 := by omega
    cases hid : a.id with
    | none => simp [deliver?, h0, hvne, hid]
    | some i =>
      cases hv7 : i.isV7 with
      | false => simp [deliver?, h0, hvne, hid, UUID.expired, hpos, hv7]
      | true =>
        by_cases hle : wall ≤ i.timestamp + a.ttl.val
        · have hnot : ¬ (i.timestamp + a.ttl.val < wall) := by omega
          simp [deliver?, h0, hvne, hid, UUID.expired, hpos, hv7, hle, hnot]
        · have hlt : i.timestamp + a.ttl.val < wall := by omega
          simp [deliver?, h0, hvne, hid, UUID.expired, hpos, hv7, hle, hlt]

/-- Zero TTL performs no ID or timestamp lookup (`dsn~up-attributes-ttl~2`). -/
theorem deliver_zero_ttl (a : UAttributes) (p : Option Bytes) (wall : Nat)
    (h0 : a.ttl.val = 0) : deliver? ⟨some a, p⟩ wall = some ⟨some a, p⟩ :=
  (deliver_iff a p wall).mpr (.inl h0)

/-- Positive TTL with an absent ID is never deliverable (`dsn~up-attributes-ttl-timeout~3`). -/
theorem deliver_positive_no_id (a : UAttributes) (p : Option Bytes) (wall : Nat)
    (hpos : 0 < a.ttl.val) (hnone : a.id = none) : deliver? ⟨some a, p⟩ wall = none := by
  have hne : a.ttl ≠ 0 := fun h => by rw [h] at hpos; exact Nat.lt_irrefl 0 hpos
  simp [deliver?, hne, hnone]

/-- Positive TTL with a non-v7 ID is never deliverable (`dsn~up-attributes-ttl-timeout~3`). -/
theorem deliver_positive_non_v7 (a : UAttributes) (p : Option Bytes) (i : UUID) (wall : Nat)
    (hpos : 0 < a.ttl.val) (hid : a.id = some i) (hnon : i.isV7 = false) :
    deliver? ⟨some a, p⟩ wall = none := by
  have hne : a.ttl ≠ 0 := fun h => by rw [h] at hpos; exact Nat.lt_irrefl 0 hpos
  simp [deliver?, hne, hid, UUID.expired, hpos, hnon]

/-- A retry strictly past a positive message TTL never delivers, regardless of correlation. -/
theorem expired_not_delivered (a : UAttributes) (p : Option Bytes) (i : UUID) (now : Nat)
    (hi : a.id = some i) (positive : 0 < a.ttl.val) (late : i.timestamp + a.ttl.val < now) :
    deliver? ⟨some a, p⟩ now = none := by
  have hne : a.ttl ≠ 0 := fun h => by rw [h] at positive; exact Nat.lt_irrefl 0 positive
  simp [deliver?, hne, hi, UUID.expired, positive, late]

/-- A committed result, including abandonment, survives any sequence of later observations. -/
theorem commit_survives (sc : StatusCodec) (r : Result) (events : List (Nat × Nat × Event)) :
    events.foldl (fun c e => advance sc e.1 e.2.1 e.2.2 c) (.done r) = .done r := by
  induction events with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- A committed result survives any sequence of events under any receive-admission policy
(`dsn~communication-layer-rpc-client-terminal-event~2`). -/
theorem commit_survives_with (sc : StatusCodec) (policy : Admission) (r : Result)
    (events : List (Nat × Nat × Event)) :
    events.foldl (fun c e => advanceWith sc policy e.1 e.2.1 e.2.2 c) (.done r) = .done r := by
  induction events with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- At the exact bound a generic wait accepts the offered result. -/
theorem wait_tie {α : Type} (n : Nat) (passed offered : α) :
    waitResult n n passed none (some offered) = some offered := by
  simp [waitResult, isWithinDeadline]

/-- Past the invocation deadline a monotonic call times out independently of wall-clock time. -/
theorem monotonic_timeout (sc : StatusCodec) (q : UAttributes) (wall mono t d : Nat) (e : Event)
    (late : d < mono) :
    advance sc wall mono e (.active q (.monotonic t) d) = .done .timeout := by
  cases e <;> simp [advance, advanceWith, isWithinDeadline, Nat.not_le.mpr late]

/-- Strictly past the invocation deadline on the selected clock, the first serialized decision
commits `.timeout` regardless of the event (`dsn~communication-layer-rpc-client-terminal-event~2`),
even if no timeout timer has fired yet. -/
theorem deadline_past_expires (sc : StatusCodec) (policy : Admission) (q : UAttributes)
    (c : Clock)
    (wall mono d : Nat) (e : Event)
    (late : d < match c with | .wall => wall | .monotonic _ => mono) :
    advanceWith sc policy wall mono e (.active q c d) = .done .timeout := by
  cases c <;> cases e <;> simp [advanceWith, isWithinDeadline, Nat.not_le.mpr late]

/-- A failed required deadline-clock read while pending expires the call
(`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`), whatever the readings. -/
theorem clock_failure_expires (sc : StatusCodec) (q : UAttributes) (c : Clock)
    (wall mono d : Nat) :
    advance sc wall mono .clockFailed (.active q c d) = .done .timeout := by
  simp [advance, advanceWith]

/-- An advisory, provisional or refused arrival commits nothing
(`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`): before the deadline the call
stays active, and after it the call can only expire. -/
theorem nonterminal_pending (sc : StatusCodec) (q : UAttributes) (c : Clock) (wall mono d : Nat)
    (m : UMessage) (why : Pending) :
    advance sc wall mono (.held m why) (.active q c d) =
      advance sc wall mono .observe (.active q c d) := by
  simp [advance, advanceWith]

/-- A stop never commits success: every stopped outcome carries a failure status. -/
theorem stop_not_ok (s : Stop) : s.code ≠ .ok := by
  cases s with
  | cancel => decide
  | sendFailed c => exact c.property
  | peerFailed c => exact c.property

/-- The client policy completes only on the client key, without requiring copied fields. -/
theorem consume_exact (sc : StatusCodec) (q r : UAttributes) (p : Option Bytes)
    (extract : Bool) (x : Result) (ok : consume sc q ⟨some r, p⟩ extract = some x) :
    r.kind = .response ∧ r.requestId.isSome ∧ r.requestId = q.id ∧ r.source = q.sink ∧
      r.sink = q.source := by
  simp [consume, consumeWith, neutralAdmission, guard, Option.bind_eq_some_iff, failure,
    Alternative.failure] at ok
  exact (clientKey_iff q r).mp ok.1

/-- For every admitted, unexpired, correlated terminal response accepted while pending and at or
before the invocation deadline (`t ≤ D`), the client commits the exact interpreted status
(`dsn~communication-layer-rpc-client-terminal-event~2`, `01:L10`). -/
theorem admitted_response_commits (sc : StatusCodec) (policy : Admission) (q r : UAttributes)
    (p : Option Bytes) (clk : Clock) (wall mono d : Nat)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (hd : deliver? ⟨some r, p⟩ wall = some ⟨some r, p⟩)
    (ha : policy ⟨some r, p⟩ = true) (hk : clientKey q r = true) :
    advanceWith sc policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .done (interpret sc r.commstatus r.encoding p true) := by
  cases clk <;> simp [advanceWith, hd, consumeWith, ha, hk, isWithinDeadline, within, guard]

/-- Every admitted, unexpired, correlated terminal error response at or before the deadline commits
its exact non-zero numeric status code (including unrecognized signed 32-bit raw codes such as
`-17`) with a presentation-valid detail, independently of send-side `canSend` validation. -/
theorem admitted_error_status_exact (sc : StatusCodec) (policy : Admission) (q r : UAttributes)
    (p : Option Bytes) (clk : Clock) (wall mono d : Nat) (code : Int32) (ne : code ≠ 0)
    (hcode : r.commstatus = some code)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (hd : deliver? ⟨some r, p⟩ wall = some ⟨some r, p⟩)
    (ha : policy ⟨some r, p⟩ = true) (hk : clientKey q r = true) :
    ∃ detail, advanceWith sc policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .done (.failed code detail) ∧ detail.validFor code := by
  rw [admitted_response_commits sc policy q r p clk wall mono d within hd ha hk, hcode]
  exact ⟨classifyDetail code (if true && r.encoding == some sc.encoding then p.bind sc.read?
      else none),
    by simp [interpret, ne], classifyDetail_validFor code _⟩

/-- Every admitted, unexpired, correlated terminal response with effective `Ok` (`0` or absent) at
or before the deadline commits success with the exact received optional payload (distinguishing
absent `none` from present empty `some []`). -/
theorem admitted_ok_payload_preserved (sc : StatusCodec) (policy : Admission) (q r : UAttributes)
    (p : Option Bytes) (clk : Clock) (wall mono d : Nat)
    (hok : r.commstatus.getD 0 = 0)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (hd : deliver? ⟨some r, p⟩ wall = some ⟨some r, p⟩)
    (ha : policy ⟨some r, p⟩ = true) (hk : clientKey q r = true) :
    advanceWith sc policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .done (.success p) := by
  rw [admitted_response_commits sc policy q r p clk wall mono d within hd ha hk]
  simp [interpret, hok]

/-- An admitted, correlated zero-TTL terminal response commits at or before the
deadline without requiring `r.id` (covering absent, v4 and v7 IDs alike). -/
theorem admitted_zero_ttl_commits (sc : StatusCodec) (policy : Admission) (q r : UAttributes)
    (p : Option Bytes) (clk : Clock) (wall mono d : Nat)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (h0 : r.ttl.val = 0)
    (ha : policy ⟨some r, p⟩ = true) (hk : clientKey q r = true) :
    advanceWith sc policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .done (interpret sc r.commstatus r.encoding p true) :=
  admitted_response_commits sc policy q r p clk wall mono d within (deliver_zero_ttl r p wall h0)
    ha hk

/-- An admitted, correlated positive-TTL terminal response with a present unexpired
UUIDv7 ID commits at or before the deadline. -/
theorem admitted_positive_v7_commits (sc : StatusCodec) (policy : Admission) (q r : UAttributes)
    (p : Option Bytes) (i : UUID) (clk : Clock) (wall mono d : Nat)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (hid : r.id = some i) (hv7 : i.isV7 = true) (htime : wall ≤ i.timestamp + r.ttl.val)
    (ha : policy ⟨some r, p⟩ = true) (hk : clientKey q r = true) :
    advanceWith sc policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .done (interpret sc r.commstatus r.encoding p true) :=
  admitted_response_commits sc policy q r p clk wall mono d within
    ((deliver_iff r p wall).mpr (.inr ⟨i, hid, hv7, htime⟩)) ha hk

/-- An uncorrelated candidate commits no terminal outcome and leaves an active invocation pending
at or before the deadline (`dsn~up-attributes-client-response-match~2`), so a later qualifying
terminal event (response, cancellation, send/peer failure, or expiry) still governs the call. -/
theorem uncorrelated_keeps_pending (sc : StatusCodec) (policy : Admission) (q r : UAttributes)
    (p : Option Bytes) (clk : Clock) (wall mono d : Nat)
    (within : (match clk with | .wall => wall | .monotonic _ => mono) ≤ d)
    (uncorr : clientKey q r = false) :
    advanceWith sc policy wall mono (.received ⟨some r, p⟩) (.active q clk d) =
      .active q clk d := by
  have hcons : consumeWith sc policy q ⟨some r, p⟩ true = none := by
    simp [consumeWith, uncorr, guard, failure, Alternative.failure]
  cases hdel : deliver? ⟨some r, p⟩ wall with
  | none => cases clk <;> simp [advanceWith, hdel, isWithinDeadline, within]
  | some m =>
    have hm : m = ⟨some r, p⟩ := by
      unfold deliver? at hdel
      by_cases h0 : r.ttl = 0
      · simp [h0] at hdel; exact hdel.symm
      · cases hid : r.id with
        | none => simp [h0, hid] at hdel
        | some i =>
          simp [h0, hid] at hdel
          exact hdel.2.symm
    subst hm
    cases clk <;> simp [advanceWith, hdel, hcons, isWithinDeadline, within]

/-- (`dsn~communication-layer-rpc-client-terminal-event~2`,
`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`): `classifyArrival` emits
`.received m` if and only if `policy` admits `m`, `deliver?` succeeds at `wall`, and the explicit
arrival evidence is caller-accepted terminal (`.terminal true`). -/
theorem classifyArrival_received_iff (policy : Admission) (kind : Arrival) (wall : Nat)
    (m : UMessage) :
    classifyArrival policy kind wall m = .received m ↔
      policy m = true ∧ (deliver? m wall).isSome = true ∧ kind = .terminal true := by
  unfold classifyArrival
  by_cases h : policy m = true ∧ (deliver? m wall).isSome = true
  · simp only [h.1, h.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases kind with
    | provisional => simp
    | advisory => simp
    | terminal acc => cases acc <;> simp
  · have hf : (policy m && (deliver? m wall).isSome) = false := by
      cases hp : policy m <;> cases hd : (deliver? m wall).isSome <;> simp_all
    simp only [hf, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
    exact fun ⟨hp, hd, _⟩ => h ⟨hp, hd⟩

/-- An arrival rejected by a receive-admission policy is classified as `.held m .refused` and
commits nothing while pending (`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`). -/
theorem classified_refusal_held (policy : Admission) (kind : Arrival) (wall : Nat) (m : UMessage)
    (hrej : policy m = false) :
    classifyArrival policy kind wall m = .held m .refused := by
  simp [classifyArrival, hrej]

/-- Any non-accepted arrival (`.provisional`, `.advisory`, or `.terminal false`) never commits a
response and behaves identically to `.observe` on an active call. -/
theorem classified_nonaccepted_pending (sc : StatusCodec) (policy : Admission) (kind : Arrival)
    (q : UAttributes) (c : Clock) (wall mono d : Nat) (m : UMessage)
    (hnot : kind ≠ .terminal true) :
    advanceWith sc policy wall mono (classifyArrival policy kind wall m) (.active q c d) =
      advanceWith sc policy wall mono .observe (.active q c d) := by
  unfold classifyArrival
  by_cases h : (policy m && (deliver? m wall).isSome) = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases kind with
    | provisional => simp [advanceWith]
    | advisory => simp [advanceWith]
    | terminal acc =>
      cases acc with
      | false => simp [advanceWith]
      | true => exact absurd rfl hnot
  · simp [h, advanceWith]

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

-- Matched vs diagnostic-only `UStatus` byte vectors depend on a concrete serialized format;
-- concrete-format vectors live with each wire format under `UPProtocol.Thm.Wires`.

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

/-! ## Handler outcome vocabulary and timer start -/

/-- Success is reported for exactly the two response contracts. -/
theorem outcome_status_ok_iff (o : Outcome) :
    o.status = .ok ↔ o = .empty ∨ ∃ n, o = .reading n := by
  cases o <;> simp [Outcome.status]

/-- `UNAVAILABLE` is reported for exactly an offline service, with or without detail. -/
theorem outcome_status_unavailable_iff (o : Outcome) :
    o.status = .unavailable ↔ ∃ detail, o = .offline detail := by
  cases o <;> simp [Outcome.status]

/-- `INVALID_ARGUMENT` is reported for exactly a violated precondition. -/
theorem outcome_status_invalidArgument_iff (o : Outcome) :
    o.status = .invalidArgument ↔ o = .invalidInput := by
  cases o <;> simp [Outcome.status]

/-- The handler vocabulary is closed: no fourth status code is reachable. -/
theorem outcome_status_closed (o : Outcome) :
    o.status = .ok ∨ o.status = .unavailable ∨ o.status = .invalidArgument := by
  cases o <;> simp [Outcome.status]

/-- Developer detail never changes the offline code. -/
theorem outcome_status_offline (detail : Option (Option String × List Bytes)) :
    (Outcome.offline detail).status = .unavailable := rfl

/-- The reading value never changes the success code. -/
theorem outcome_status_reading (n : Scalar32) : (Outcome.reading n).status = .ok := rfl

/-- Absent bytes arise for exactly a detail-free offline failure or a violated precondition. -/
theorem outcome_bytes_none_iff (c : Codec) (o : Outcome) :
    o.bytes c = none ↔ o = .offline none ∨ o = .invalidInput := by
  rcases o with _ | n | (_ | ⟨msg, details⟩) | _ <;> simp [Outcome.bytes]

/-- A reading serializes through the codec's `reading` writer of its exact value. -/
theorem outcome_bytes_reading (c : Codec) (n : Scalar32) :
    (Outcome.reading n).bytes c = some (c.reading n) := rfl

/-- A fieldless response is present and is exactly the codec's serialization of an empty field
list; no length is assumed. -/
theorem outcome_bytes_empty (c : Codec) : Outcome.empty.bytes c = some c.encodeEmpty := rfl

/-- A reply conforming to the fieldless contract carries exactly the codec's `encodeEmpty`, so a
body of another format's fieldless representation fails the contract of `c`. -/
theorem conforms_empty_payload (c : Codec) (q : UAttributes) (m : UMessage)
    (h : conforms c q .empty m = true) : m.payload = some c.encodeEmpty := by
  simp only [conforms, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- Offline detail serializes as a `UStatus` carrying `UNAVAILABLE`, the message and details. -/
theorem outcome_bytes_offline (c : Codec) (msg : Option String) (details : List Bytes) :
    (Outcome.offline (some (msg, details))).bytes c =
      some (c.write ⟨ofUCode .unavailable, msg, details⟩) := rfl

/-- Every success has serialized bytes, so a response payload is never absent on `OK`. -/
theorem outcome_bytes_of_ok (c : Codec) (o : Outcome) (h : o.status = .ok) :
    (o.bytes c).isSome = true := by
  cases o <;> simp_all [Outcome.status, Outcome.bytes]

/-- Bytes on a failure are exactly developer-supplied offline detail. -/
theorem outcome_bytes_of_failure (c : Codec) (o : Outcome) (b : Bytes) (failed : o.status ≠ .ok)
    (h : o.bytes c = some b) :
    ∃ msg details, o = .offline (some (msg, details)) ∧
      b = c.write ⟨ofUCode .unavailable, msg, details⟩ := by
  rcases o with _ | n | (_ | ⟨msg, details⟩) | _
  · simp [Outcome.status] at failed
  · simp [Outcome.status] at failed
  · simp [Outcome.bytes] at h
  · exact ⟨msg, details, rfl, by simpa [Outcome.bytes] using h.symm⟩
  · simp [Outcome.bytes] at h

/-- A violated precondition has no status payload. -/
theorem outcome_bytes_invalidInput (c : Codec) (o : Outcome) (h : o.status = .invalidArgument) :
    o.bytes c = none := by
  cases o <;> simp_all [Outcome.status, Outcome.bytes]

private theorem kind_beq_request (k : UMessageType) :
    (k == .request) = true ↔ k = .request := by
  cases k <;> simp <;> rfl

/-- Normal form of the timer start: attributes, an ID and the combined send and kind check are
required in that order, and the clock alone selects the creation reading. -/
theorem start?_eq (m : UMessage) (clock : Clock) :
    start? m clock =
      match m.attributes with
      | none => none
      | some q =>
        match q.id with
        | none => none
        | some i =>
          if canSend m = true ∧ q.kind = .request then
            some (.active q clock
              ((match clock with
                | .monotonic created => created
                | .wall => i.timestamp) + q.ttl.val))
          else none := by
  cases ha : m.attributes with
  | none => simp [start?, ha]
  | some q =>
    cases hi : q.id with
    | none => simp [start?, ha, hi]
    | some i =>
      by_cases ok : canSend m = true <;> by_cases kind : q.kind = .request <;>
        simp [start?, ha, hi, ok, kind, guard, failure, Alternative.failure,
          kind_beq_request] <;> cases clock <;> rfl

/-- A message without attributes starts no timer. -/
theorem start?_no_attributes (m : UMessage) (clock : Clock) (h : m.attributes = none) :
    start? m clock = none := by
  simp [start?_eq, h]

/-- A request without an ID starts no timer. -/
theorem start?_no_id (m : UMessage) (clock : Clock) (q : UAttributes)
    (attrs : m.attributes = some q) (h : q.id = none) : start? m clock = none := by
  simp [start?_eq, attrs, h]

/-- A message failing send validation starts no timer, whatever its kind. -/
theorem start?_unsendable (m : UMessage) (clock : Clock) (h : canSend m = false) :
    start? m clock = none := by
  rw [start?_eq]
  split
  · rfl
  · split
    · rfl
    · simp [h]

/-- A sendable message of any non-request kind starts no timer. -/
theorem start?_not_request (m : UMessage) (clock : Clock) (q : UAttributes)
    (attrs : m.attributes = some q) (h : q.kind ≠ .request) : start? m clock = none := by
  rw [start?_eq, attrs]
  dsimp only
  split
  · rfl
  · simp [h]

/-- A monotonic clock fixes the deadline at the supplied creation reading plus the TTL. -/
theorem start?_monotonic (m : UMessage) (q : UAttributes) (i : UUID) (created : MonotonicMs)
    (attrs : m.attributes = some q) (id : q.id = some i) (ok : canSend m = true)
    (kind : q.kind = .request) :
    start? m (.monotonic created) =
      some (.active q (.monotonic created) (created + q.ttl.val)) := by
  simp [start?_eq, attrs, id, ok, kind]

/-- A wall clock fixes the deadline at the request UUID creation time plus the TTL. -/
theorem start?_wall (m : UMessage) (q : UAttributes) (i : UUID)
    (attrs : m.attributes = some q) (id : q.id = some i) (ok : canSend m = true)
    (kind : q.kind = .request) :
    start? m .wall = some (.active q .wall (i.timestamp + q.ttl.val)) := by
  simp [start?_eq, attrs, id, ok, kind]

/-- Zero-TTL boundary: the monotonic deadline is exactly the creation reading. -/
theorem start?_monotonic_zero_ttl (m : UMessage) (q : UAttributes) (i : UUID)
    (created : MonotonicMs) (attrs : m.attributes = some q) (id : q.id = some i)
    (ok : canSend m = true) (kind : q.kind = .request) (zero : q.ttl.val = 0) :
    start? m (.monotonic created) = some (.active q (.monotonic created) created) := by
  simp [start?_eq, attrs, id, ok, kind, zero]

/-- A timer starts exactly for a sendable request that has an ID. -/
theorem start?_isSome_iff (m : UMessage) (clock : Clock) :
    (start? m clock).isSome = true ↔
      ∃ q i, m.attributes = some q ∧ q.id = some i ∧ canSend m = true ∧ q.kind = .request := by
  rw [start?_eq]
  cases ha : m.attributes with
  | none => simp
  | some q =>
    cases hi : q.id with
    | none => simp [hi]
    | some i =>
      by_cases ok : canSend m = true <;> by_cases kind : q.kind = .request <;>
        simp [hi, ok, kind]

/-- A started call is always active with the request's own attributes and the chosen clock;
`start?` never yields a completed call. -/
theorem start?_active (m : UMessage) (clock : Clock) (c : Call) (h : start? m clock = some c) :
    ∃ q deadline, m.attributes = some q ∧ c = .active q clock deadline := by
  rw [start?_eq] at h
  cases ha : m.attributes with
  | none => simp [ha] at h
  | some q =>
    cases hi : q.id with
    | none => simp [ha, hi] at h
    | some i =>
      simp only [ha, hi] at h
      split at h
      · exact ⟨q, _, rfl, (Option.some.inj h).symm⟩
      · cases h

/-- Only an offline outcome with a supplied detail constrains well-formedness: its status must be
representable under the codec. -/
theorem Outcome.wellFormed_offline (c : Codec) (msg : Option String) (details : List Bytes) :
    (Outcome.offline (some (msg, details))).wellFormed c =
      c.representable ⟨ofUCode .unavailable, msg, details⟩ := rfl

/-- Every outcome without an offline detail is well formed under every codec. -/
theorem Outcome.wellFormed_of_no_detail (c : Codec) (o : Outcome)
    (h : ∀ d, o ≠ .offline (some d)) : o.wellFormed c = true := by
  cases o with
  | offline d =>
    cases d with
    | none => rfl
    | some d => exact absurd rfl (h d)
  | _ => rfl

/-- A conforming reply's outcome is well formed under the same codec. -/
theorem conforms_wellFormed (c : Codec) (q : UAttributes) (o : Outcome) (m : UMessage)
    (h : conforms c q o m = true) : o.wellFormed c = true := by
  simp only [conforms, Bool.and_eq_true] at h
  exact h.1.1.1

theorem invalid_envelope_first (a : UAttributes) (body : Option Bytes) (t : Nat)
    (strict route : Bool) (bad : shape a = false) :
    preRoute ⟨some a, body⟩ t strict route = .invalidArgument := by simp [preRoute, bad]

#guard let p : UAttributes :=
         { kind := .publish, source := some ⟨"p",1,1,1,32768⟩, id := some ⟨0,0⟩ }
       preRoute ⟨some p, none⟩ 10 false true == .ok &&
         preRoute ⟨some p, none⟩ 10 true true == .invalidArgument &&
         preRoute ⟨some { p with ttl := 1 }, none⟩ 10 false false == .invalidArgument

end UPProtocol.Basics.Rpc
