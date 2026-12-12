import UPProtocol.Transport.SomeIp
import UPProtocol.Transport.LoLa
import UPProtocol.Transport.Iceoryx2

/-!
# Transport bindings and bidirectional SOME/IP answer claims

LoLa and iceoryx2 are middleware profiles. The stock service translator terminates messages.

* up-l1/bindings/someip/entry-lifecycle-rules.adoc
  dsn~up-transport-someip-prepared-record-not-matchable~1, dsn~up-transport-someip-active-in-handover-matchable~1
  dsn~up-transport-someip-claimed-or-released-not-matchable~1, dsn~up-transport-someip-expired-pending-handover-no-claim~1
  dsn~up-transport-someip-entry-deadline-fixed~1, dsn~up-transport-someip-forward-entry-deadline-ttl~1
  dsn~up-transport-someip-reverse-entry-deadline-ttl~1
* up-l1/bindings/someip/forward-entry-lifecycle.adoc
  dsn~up-transport-someip-fw-entry-holds-id~1, dsn~up-transport-someip-fw-entry-holds-message-id~1
  dsn~up-transport-someip-fw-entry-holds-interface-version~1, dsn~up-transport-someip-fw5-entry-claimed~1
  dsn~up-transport-someip-fw5-response-offered~1, dsn~up-transport-someip-fw5-response-source~1
  dsn~up-transport-someip-fw5-response-sink~1, dsn~up-transport-someip-fw5-response-reqid~1
  dsn~up-transport-someip-fw5-response-priority~1, dsn~up-transport-someip-fw5-response-ttl~1
  dsn~up-transport-someip-fw6-entry-unchanged~1, dsn~up-transport-someip-fw6-answer-ignored~1
  dsn~up-transport-someip-fw6-mismatched-counted~1, dsn~up-transport-someip-fw6-answer-refused-counted~1
  dsn~up-transport-someip-fw12-entry-unchanged~1, dsn~up-transport-someip-fw12-answer-ignored~1
  dsn~up-transport-someip-fw12-counted~1
* up-l1/bindings/someip/reverse-entry-lifecycle.adoc
  dsn~up-transport-someip-forward-entry-key~1, dsn~up-transport-someip-reverse-entry-key~1
  dsn~up-transport-someip-rv5-entry-claimed~1, dsn~up-transport-someip-rv5-answer-handed-over~1
  dsn~up-transport-someip-rv11-entry-unchanged~1, dsn~up-transport-someip-rv11-counted~1
* up-l1/bindings/someip/uuids.adoc
  dsn~up-transport-someip-cycle-residual~1, dsn~up-transport-someip-unmatched-ignored~1
  dsn~up-transport-someip-unmatched-counted~1, dsn~up-transport-someip-mismatched-ignored~1
  dsn~up-transport-someip-mismatched-counted~1, dsn~up-transport-someip-mismatched-entry-unchanged~1
* up-l1/bindings/someip/caller-results-and-notifications.adoc
  dsn~up-transport-someip-result-row1-invalid-argument~1, dsn~up-transport-someip-result-row2-permission-denied~1
  dsn~up-transport-someip-result-row3-not-found~1, dsn~up-transport-someip-result-row3-entry-untouched~1
  dsn~up-transport-someip-result-row4-out-of-range~1, dsn~up-transport-someip-result-row5-deadline-exceeded~1
  dsn~up-transport-someip-result-row7-unavailable~1
* up-l1/bindings/someip/message-type-and-status.adoc
  dsn~up-transport-someip-response-copy-message-id~1, dsn~up-transport-someip-response-copy-request-id~1
  dsn~up-transport-someip-response-copy-interface-version~1
-/

namespace UPProtocol.Transport.SomeIp

/-- Visibility of one record at the instant of an answer. -/
inductive Status where
  | prepared | activeInTransfer | open | claimed | released
  deriving DecidableEq

/-- Cached wire identifiers, corresponding UMessage fields and original clock.
    Only active and open entries use the clock for answer admission. -/
structure Entry where
  status : Status
  key : Key
  messageId : MessageId
  version : Nat
  uuid : UUID
  source : Address
  sink : Address
  priority : UPriority
  created : MonotonicMs
  ttl : Nat
  deriving DecidableEq

/-- Exact equality at the original request deadline is on time. -/
def matchable (e : Entry) (now : MonotonicMs) : Bool :=
  decide (e.status = .open ∨ e.status = .activeInTransfer) &&
    isWithinDeadline now (e.created + e.ttl)

/-- A RESPONSE or ERROR that reached FW5 after inbound framing checks. -/
structure Answer where
  key : Key
  messageId : MessageId
  version : Nat
  validPair : Bool
  slotAdmits : Bool
  deriving DecidableEq

/-- The reconstructed RPC fields derived from the request. A fresh response
    UUID and its creation time are supplied outside this correlation projection. -/
structure Response where
  reqid : UUID
  source : Address
  sink : Address
  priority : UPriority
  ttl : Nat
  deriving DecidableEq

/-- An ignored answer has no external delivery but still selects a diagnostic. -/
inductive Diagnostic where
  | unmatched | mismatched | refused
  deriving DecidableEq

/-- The claim and the offer are one observable step. -/
inductive Outcome where
  | ignore (count : Diagnostic)
  | offer (response : Response)
  deriving DecidableEq

/-- Evaluate FW12 before FW6. Only the first answer passing every FW5 test
    changes state. The caller supplies the record selected from the live cache. -/
def forward (e : Entry) (now : Nat) (a : Answer) : Entry × Outcome :=
  if !matchable e now || a.key != e.key then (e, .ignore .unmatched)
  else if a.messageId != e.messageId || a.version != e.version then (e, .ignore .mismatched)
  else if !(a.validPair && a.slotAdmits) then (e, .ignore .refused)
  else ({e with status := .claimed}, .offer ⟨e.uuid, e.sink, e.source, e.priority, e.ttl⟩)

/-- A response past the selected record's deadline is silently dropped and counted.
    The independent timeout path is outside this answer transition. -/
theorem lateDrop (e : Entry) (now : Nat) (a : Answer) (late : e.created + e.ttl < now) :
    forward e now a = (e, .ignore .unmatched) := by
  simp [forward, matchable, isWithinDeadline, Nat.not_le.mpr late]

/-- A successful answer restores the cached UUID, swaps the addresses and
    preserves priority and TTL. No subsequent answer can claim that record. -/
theorem firstClaim (e next : Entry) (now : Nat) (a : Answer) (r : Response)
    (h : forward e now a = (next, .offer r)) :
    r = ⟨e.uuid, e.sink, e.source, e.priority, e.ttl⟩ ∧ next.status = .claimed ∧
    ∀ later other, forward next later other = (next, .ignore .unmatched) := by
  unfold forward at h
  repeat' split at h <;> try contradiction
  all_goals simp at h
  obtain ⟨rfl, rfl⟩ := h
  simp [forward, matchable]

/-- Arrival under a mismatched key never consumes the intended request. -/
theorem wrongKey (e : Entry) (now : Nat) (a : Answer) (bad : a.key ≠ e.key) :
    forward e now a = (e, .ignore .unmatched) := by
  simp [forward, bad]

/-- An ignored answer, whatever its reason, leaves the entry unchanged. -/
theorem ignoreUnchanged (e next : Entry) (a : Answer) (now d)
    (h : forward e now a = (next, .ignore d)) : next = e := by
  unfold forward at h
  grind

/-- Caller checks that do not concern correlation. Row 6 is for new requests only. -/
structure Checks where
  valid : Bool
  forbidden : Bool
  representable : Bool
  expired : Bool
  peerAbsent : Bool
  deriving DecidableEq

/-- Reverse response preflight through RV5. Already validated addresses include
    the surrounding endpoint context. No refusal hands anything to the stack. -/
def reverseClaim (e : Entry) (now : Nat) (r : Response) (c : Checks) :
    Except UCode (Entry × MessageId × Key × Nat) :=
  if !c.valid then .error .invalidArgument
  else if c.forbidden then .error .permissionDenied
  else if !matchable e now || r.reqid != e.uuid || r.source != e.sink || r.sink != e.source
    then .error .notFound
  else if !c.representable then .error .outOfRange
  else if c.expired then .error .deadlineExceeded
  else if c.peerAbsent then .error .unavailable
  else .ok ({e with status := .claimed}, e.messageId, e.key, e.version)

/-- A stale response selects no live reverse request, ahead of rows 4–7. -/
theorem reverseLate (e : Entry) (now : Nat) (r : Response) (c : Checks)
    (valid : c.valid) (allowed : c.forbidden = false) (late : e.created + e.ttl < now) :
    reverseClaim e now r c = .error .notFound := by
  simp [reverseClaim, valid, allowed, matchable, isWithinDeadline, Nat.not_le.mpr late]

/-- A reverse claim uses the request's exact Message ID, RequestID and version. -/
theorem reverseCopies (e : Entry) (now : Nat) (r : Response) (c : Checks) (out)
    (h : reverseClaim e now r c = .ok out) :
    out = ({e with status := .claimed}, e.messageId, e.key, e.version) ∧
    r.reqid = e.uuid ∧ r.source = e.sink ∧ r.sink = e.source := by
  unfold reverseClaim at h
  repeat' split at h <;> try contradiction
  simp_all

private def call : Entry :=
  ⟨.open, ⟨5,7,1⟩, ⟨8,1⟩, 2, ⟨10,7⟩, ⟨1,1,1,0⟩, ⟨8,1,2,1⟩, .cs4, 1000, 500⟩
private def answer : Answer := ⟨call.key, call.messageId, 2, true, true⟩
private def response : Response := ⟨call.uuid, call.sink, call.source, .cs4, 500⟩
private def checks : Checks := ⟨true, false, true, false, false⟩

#guard (forward call 1500 answer).2 = .offer response
#guard (forward call 1501 answer).2 = .ignore .unmatched
#guard (forward {call with status := .activeInTransfer} 1500 answer).2 = .offer response
#guard (forward {call with status := .prepared} 1200 answer).2 = .ignore .unmatched
#guard (forward call 1200 {answer with version := 4}).2 = .ignore .mismatched
#guard (forward call 1200 {answer with validPair := false}).2 = .ignore .refused
#guard (forward (forward call 1200 answer).1 1201 answer).2 = .ignore .unmatched
#guard (reverseClaim call 1500 response checks).toOption.isSome
#guard (reverseClaim call 1501 response checks).toOption.isNone
#guard (reverseClaim call 1500 {response with source := call.source} checks).toOption.isNone

/-- Under cycle reuse the same old wire bytes can claim a new entry. -/
theorem cycleCounterexample :
    let later := {call with uuid := ⟨20,8⟩, created := 2000}
    reusable .cycle 500 = true ∧
    (forward call 2000 answer).2 = .ignore .unmatched ∧
    (forward later 2000 answer).2 = .offer {response with reqid := ⟨20,8⟩} := by
  decide

end UPProtocol.Transport.SomeIp
