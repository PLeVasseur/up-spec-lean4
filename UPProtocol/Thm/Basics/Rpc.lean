import UPProtocol.Spec.Basics.Rpc
import UPProtocol.Thm.Basics.UAttributes

/-!
# Request context, provider bytes and deadline provenance

## Main definitions
`reply` constructs a service result. `consume` and `advance` model distinct client duties.

## Main theorems
`reply_passes`, `production_fresh`, `expired_not_delivered` and `commit_survives`.

## up-spec References
basics/error_model.adoc:125–183, `dsn~service-error-model-error-status-code~1`,
basics/uattributes.adoc:232–273,754–790, `dsn~up-attributes-response-correlation-id~2`,
basics/payload_encoding_registry.adoc, up-l2/api.adoc:370–478,
`dsn~communication-layer-rpc-client-deadline-clock~1`,
up-l2/execution/operation-kinds-and-waits.adoc (wait outcomes).
-/

namespace UPProtocol.Basics.Rpc

/-- A valid request supplies exactly the endpoints and ID needed for a reply. -/
theorem reply_inputs (q : UAttributes) (p : Bool) (kind : q.kind = .request) (ok : valid q p) :
    endpoint q.source UUri.reply ∧ endpoint q.sink UUri.method ∧ q.id.any UUID.isV7 := by
  simp [valid, shape, kind] at ok
  grind

/-- Reply fields pass the selected contract. Production checks ID freshness separately. -/
theorem reply_passes (q : UAttributes) (p : Bool) (kind : q.kind = .request) (ok : valid q p)
    (id : UUID) (v7 : id.isV7) (result : Outcome) : conforms q result (reply q id result) := by
  obtain ⟨src, dst, req⟩ := reply_inputs q p kind ok
  have present : q.id.isSome := by cases h : q.id <;> simp_all
  simp [conforms, reply, canSend, valid, shape, correlated, sameInvocation, src, dst, req,
    present, kind, v7, request_priority_domain q p ok]
  decide

/-- A returned production record extends the history with a previously absent response ID. -/
theorem production_fresh (m out : UMessage) (r : Outcome) (l l' : History) (rev t b : Nat)
    (h : produce? m r l rev t b = some (out, l')) :
    ∃ x, l' = x :: l ∧ x.pack ∉ l.map V7.pack ∧
      out.attributes.bind (·.id) = some x.pack ∧ some x.pack ≠ m.attributes.bind (·.id) := by
  simp [produce?, Option.bind_eq_some_iff, guard, failure, Alternative.failure] at h
  obtain ⟨a, ha, _, x, _, ⟨hne, fresh⟩, rfl, rfl⟩ := h
  exact ⟨x, rfl, by simpa using fresh, rfl, by simpa [ha] using hne⟩

/-- A06-S09. Dropping an unknown present tag would change failure into success. -/
theorem unknown_status_loss :
    interpret (some 99) none none false = .failed 99 none ∧
    interpret (some (-99)) none none false = .failed (-99) none ∧
    interpret none none none false = .success none := by decide

/-- All nonzero raw statuses fail regardless of encoding, detail parsing or extraction policy. -/
theorem failure_preserved (n : Int32) (ne : n ≠ 0) (e : Option Id16) (p : Option Proto.Bytes)
    (extract : Bool) : ∃ detail, interpret (some n) e p extract = .failed n detail := by
  simp [interpret, ne]

/-- A06-S08. Two valid methods can satisfy single-message rules but disagree in context. -/
theorem wrong_method :
    let id := UUID.mk 28672 (2^63)
    let q : UAttributes :=
      { kind := .request, id := some id, source := some ⟨"", 1, 1, 1, 0⟩,
        sink := some ⟨"", 1, 1, 1, 1⟩, priority := 5, ttl := 8 }
    let r : UAttributes :=
      { kind := .response, id := some ⟨28673, 2^63⟩, requestId := some id,
        sink := q.source, source := some ⟨"", 1, 1, 1, 2⟩, priority := 5, ttl := 8 }
    valid q false ∧ valid r false ∧ correlated q r ∧ sameInvocation q r = false := by decide

/-- With exact provider context two different invoked endpoints cannot pass. -/
theorem method_preserved (q r : UAttributes) (h : sameInvocation q r) : r.source = q.sink := by
  simp [sameInvocation] at h
  exact h.2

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
  simp [advance, isWithinDeadline, Nat.not_le.mpr late]

/-- The selected client policy never completes on mismatched copied fields or endpoints. -/
theorem consume_exact (q r : UAttributes) (p : Option Proto.Bytes) (extract : Bool) (x : Result)
    (ok : consume q ⟨some r, p⟩ extract = some x) :
    r.requestId = q.id ∧ r.source = q.sink ∧ r.sink = q.source ∧
    r.priority = q.priority ∧ r.ttl = q.ttl := by
  simp [consume, guard, sameInvocation, correlated, Option.bind_eq_some_iff,
    failure, Alternative.failure] at ok
  grind

end UPProtocol.Basics.Rpc
