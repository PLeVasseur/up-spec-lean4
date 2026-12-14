import UPProtocol.Spec.Basics.Rpc
import UPProtocol.Thm.Basics.UAttributes

/-!
# Request context, provider bytes and deadline provenance

## Main definitions
`reply` constructs a service result. `providerCopies` and `providerReply` state the provider copy
duties. `clientKey` is the separate client correlation key. `consume` and `advance` model the
client's terminal-outcome duties, including non-terminal arrivals and failed clock reads.

## Main theorems
`reply_passes`, `production_fresh`, `expired_not_delivered`, `commit_survives`, `clientKey_iff`
and `nonterminal_pending`.

## up-spec References
basics/error_model.adoc:125–217, `dsn~service-error-model-failed-rpc~3`,
basics/uattributes.adoc:721–766, `dsn~up-attributes-response-correlation-id~2`,
`dsn~up-attributes-client-response-match~1`, basics/payload_encoding_registry.adoc,
up-l2/api.adoc:410–532, `dsn~communication-layer-rpc-client-terminal-event~1`,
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
reversed endpoints (`dsn~up-attributes-client-response-match~1`), in both directions. -/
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

/-- At the exact bound a generic wait accepts the offered result. -/
theorem wait_tie {α : Type} (n : Nat) (passed offered : α) :
    waitResult n n passed none (some offered) = some offered := by
  simp [waitResult, isWithinDeadline]

/-- Past the invocation deadline a monotonic call times out independently of wall-clock time. -/
theorem monotonic_timeout (q : UAttributes) (wall mono t d : Nat) (e : Event) (late : d < mono) :
    advance wall mono e (.active q (.monotonic t) d) = .done .timeout := by
  cases e <;> simp [advance, isWithinDeadline, Nat.not_le.mpr late]

/-- A failed required deadline-clock read while pending expires the call
(`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`), whatever the readings. -/
theorem clock_failure_expires (q : UAttributes) (c : Clock) (wall mono d : Nat) :
    advance wall mono .clockFailed (.active q c d) = .done .timeout := by
  simp [advance]

/-- An advisory, provisional or refused arrival commits nothing
(`dsn~communication-layer-rpc-client-advisory-keeps-pending~1`): before the deadline the call
stays active, and after it the call can only expire. -/
theorem nonterminal_pending (q : UAttributes) (c : Clock) (wall mono d : Nat) (m : UMessage)
    (why : Pending) :
    advance wall mono (.held m why) (.active q c d) =
      advance wall mono .observe (.active q c d) := by
  simp [advance]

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
  simp [consume, guard, Option.bind_eq_some_iff, failure, Alternative.failure] at ok
  exact (clientKey_iff q r).mp ok.1.2

end UPProtocol.Basics.Rpc
