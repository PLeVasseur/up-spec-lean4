import UPProtocol.Spec.Execution.Streamer
import UPProtocol.Thm.Basics.UAttributes
import UPProtocol.Thm.Execution.Journal

/-!
# Reverse routing, transfer and gate races

## Main theorems
`UPProtocol.Execution.Uri.valid_iff_parts`, `UPProtocol.Execution.validHost_eq_basics`, and
`UPProtocol.Execution.Uri.valid_eq_basics` prove universal URI/host equivalence with
`UPProtocol.Basics.UUri.wellFormed`. Execution payload schema fields (`Uri.fields`,
`Status.fields`) are the shared format-neutral layouts `UPProtocol.Basics.uriFields` and
`UPProtocol.Basics.statusFields`; their decode equivalence under a concrete serialized format is
proved with that format (for Protobuf, `UPProtocol.Wires.Protobuf.uriFields_decode_equiv` and
`UPProtocol.Wires.Protobuf.statusFields_decode_equiv`).
`unreserved_loss`, `ingest_unreserved_request_generated`, and `ingest_unreserved_request_gen_failed`
bind RPC error generation evidence to the journal and unreserved event log.
`traceValid_iff_basics` proves universal traceparent equivalence with `UPProtocol.Basics`.
`transfer_faithfulUnder`, `corrupt_conversion_rejected`, and
`streamer_metadata_forwarding_regression`
establish semantic metadata conversion preservation under route-bound `MetadataSemantics` across
the full forwarding path (see also `reachable_forwarded_faithfulUnder` in `Conservation`).
`default_semantics_clears_claim` shows that a route binding no semantics keeps no claim. The small
traces below exercise `req~up-streamer-refusal-cause-precedence~2`, absent messages, and in-progress
submissions.

## up-spec References
* `basics/uattributes.adoc`: `dsn~up-attributes-traceparent~3`
* `up-l2/dispatchers/README.adoc`: `dsn~dispatcher-loss-cause-reported~2`,
  `dsn~dispatcher-rpc-error-commstatus-permission-denied~3`,
  `dsn~dispatcher-rpc-error-commstatus-internal~3`
* `up-l2/streamer/loss-accounting-and-rpc-errors.adoc`:
  `req~up-streamer-dispatch-obligations~2`, `req~up-streamer-discard-only-listed~2`,
  `req~up-streamer-rpc-error-response~3`, `req~up-streamer-rpc-error-permission-denied~2`,
  `req~up-streamer-rpc-error-other-cause-code~3`,
  `req~up-streamer-rpc-response-not-sent-counted~1`
* `up-l2/streamer/workers-and-route-gates.adoc`: `req~up-streamer-gate-reported~1`,
  `req~up-streamer-gate-causes-reported~1`, `req~up-streamer-gate-trip-condition-reported~1`,
  `def~up-streamer-gate-cause-record~1`, `req~up-streamer-gate-cause-presence-shown~1`,
  `req~up-streamer-gate-cause-overflow-shown~1`
* `up-l2/streamer/egress-metadata-and-invariants.adoc`:
  `def~up-streamer-metadata-context-and-protection-claim~1`,
  `req~up-streamer-carrier-metadata-egress-row~1`,
  `req~up-streamer-carrier-metadata-convert-or-refuse~1`,
  `req~up-streamer-carrier-metadata-conversion-meaning-preserved~1`,
  `req~up-streamer-carrier-metadata-conversion-context-preserved~1`,
  `req~up-streamer-carrier-metadata-conversion-no-protection-claim-on-input-change~1`
* `up-l2/streamer/per-frame-checks-and-filters.adoc`:
  `req~up-streamer-refusal-cause-precedence~2`,
  `req~up-streamer-selection-order-documented~1`,
  `req~up-streamer-frame-checked~1`, `req~up-streamer-frame-checked-positive-ttl~2`,
  `req~up-streamer-frame-checked-positive-ttl-clock-refused~3`
-/

namespace UPProtocol.Execution

/-- Execution `Uri.valid` enforces both `validHost u.host` (authority length `≤ 128`,
host-only grammar) and nonzero `instanceId`, matching `UPProtocol.Basics.UUri.wellFormed` on
every authority (empty, wildcard, lowercase host/IPv4, and bracketed IP literal). -/
theorem Uri.valid_iff_parts (u : Uri) :
    u.valid = true ↔ validHost u.host = true ∧ u.instanceId ≠ 0 := by
  simp [Uri.valid, bne_iff_ne]

/-- The wildcard host `"*"` is valid outside topic URIs. A zero `instanceId` fails validation.
The guards below check the 128-character host limit and bracketed IPv6 addresses. -/
theorem uri_boundary_cases :
    Uri.valid ⟨"*", 7, 1, 1, 32768⟩ = true ∧
    Uri.topic ⟨"*", 7, 1, 1, 32768⟩ = false ∧
    (Uri.checked "vcu.example" 7 0 1 32768).isNone = true ∧
    (Uri.checked "vcu.example" 7 1 1 32768).isSome = true := by decide

#guard validHost "[2001:db8::1]" = true
#guard validHost (String.ofList (List.replicate 128 'a')) = true
#guard validHost (String.ofList (List.replicate 129 'a')) = false
#guard Uri.topic ⟨String.ofList (List.replicate 128 'a'), 7, 1, 1, 32768⟩ = true
#guard Uri.topic ⟨String.ofList (List.replicate 129 'a'), 7, 1, 1, 32768⟩ = false

end UPProtocol.Execution

namespace UPProtocol.Execution.Streamer

/-- The plan preserves the carrier and budgets at most one copy. See `actual_copy_bound`. -/
theorem copy_bound (r : Route) (f : Frame) :
    (transfer r f).frame = f ∧ (transfer r f).copies ≤ 1 ∧
    (transfer r f).layout = r.outputLayout ∧ (transfer r f).decoded = false := by
  simp [transfer, transferUnder]
  split <;> decide

/-- The strict choice respects both ends of the Streamer window and refuses at +1. -/
theorem expiry_window (f : Frame) (now : Nat) (pos : f.ttl ≠ 0) :
    let last := f.id.created + f.ttl.toNat
    (now ≤ last → expiry f (some now) = none) ∧
      expiry f (some (last + 1)) = some .expired ∧
      (last + 2 ≤ now → expiry f (some now) = some .expired) := by
  simp [expiry, pos]
  omega

/-- Exhaustive route-scoped refusal precedence table (`req~up-streamer-refusal-cause-precedence~2`):
1. Expiry (`expired`, `DeadlineExceeded`) beats unreadable clock, gate and all static limits.
2. Unreadable clock (`clock`, `Internal`) beats closed gate and all static limits.
3. Closed gate (`gated`, `Unavailable`) beats static limits when time is admissible.
4. Otherwise static `limits r f` governs in documented order. -/
theorem refusal_precedence (r : Route) (g : Bool) (w : Option Nat) (f : Frame) :
    (expiry f w = some .expired → refusal r g w f = some .expired) ∧
    (expiry f w = some .clock → refusal r g w f = some .clock) ∧
    (expiry f w = none → g = true → refusal r g w f = some .gated) ∧
    (expiry f w = none → g = false → refusal r g w f = limits r f) := by
  refine ⟨fun h => by simp [refusal, h], fun h => by simp [refusal, h],
    fun h hg => by simp [refusal, h, hg], fun h hg => by simp [refusal, h, hg]⟩

/-- Mandatory expiry preempts every competing gate or limit in this profile. -/
theorem expiry_first (r : Route) (g : Bool) (w : Option Nat) (f : Frame)
    (known : expiry f w = some .expired) :
    refusal r g w f = some .expired := (refusal_precedence r g w f).1 known

/-- An admitted frame also passes the held static decision `limitsUnder`. -/
theorem limits_none_under (r : Route) (f : Frame) (ok : limits r f = none) :
    limitsUnder r.semantics r f = none := by
  unfold limits at ok
  split at ok
  · contradiction
  · exact ok

/-- No frame admitted for forwarding can bypass the common decoded shape checks. -/
theorem admitted_shape (r : Route) (f : Frame) (ok : limits r f = none) :
    f.id.valid ∧ f.trace.all traceValid ∧ shape f := by
  have ok := limits_none_under r f ok
  unfold limitsUnder at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp_all [envelope, and_assoc]

/-- Independent obligations on decoded message roles, before binding limits. -/
def checkedRoles (f : Frame) : Prop :=
  match f.kind with
  | .unspecified => False
  | .publish =>
    f.source.topic ∧ (∀ u ∈ f.sink, authorityOnly u) ∧
      f.reqid = none ∧ f.status = none ∧ f.permission = none ∧ f.token = none
  | .notification =>
    f.source.topic ∧ (∃ u ∈ f.sink, u.reply) ∧
      f.reqid = none ∧ f.status = none ∧ f.permission = none ∧ f.token = none
  | .request =>
    f.source.reply ∧ (∃ u ∈ f.sink, u.method) ∧ 0 < f.ttl ∧
      f.priority.isRpcEligible ∧ f.reqid = none ∧ f.status = none
  | .response =>
    f.source.method ∧ (∃ u ∈ f.sink, u.reply) ∧ (∃ i ∈ f.reqid, i.valid) ∧
      f.permission = none ∧ f.token = none

/-- Exact shape correspondence in both directions, including absent optional headers. -/
theorem shape_iff (f : Frame) : shape f ↔ checkedRoles f := by
  cases h : f.kind <;> cases sink : f.sink <;> cases req : f.reqid <;>
    simp [shape, checkedRoles, h, sink, req, and_assoc]

/-- Binding admission implies every role obligation and valid trace and message IDs. -/
theorem admitted_roles (r : Route) (f : Frame) (ok : limits r f = none) :
    f.id.valid ∧ f.trace.all traceValid ∧ checkedRoles f := by
  obtain ⟨id, trace, roles⟩ := admitted_shape r f ok
  exact ⟨id, trace, (shape_iff f).mp roles⟩

/-- Without serialized data a deployment filter cannot reject the carrier. -/
theorem absent_bypasses (r : Route) (id : Nat) :
    checkPayload r .absent ≠ some (.encoding id) := by simp [checkPayload]

/-- A recorded primitive count cannot be repeated by the worker, even with another cause. -/
theorem no_recount (r : Route) (s : State) (i : Nat) (f : Option Frame)
    (x : Final) (old : s.journal i = some x) (c : Cause) (v : Reverse) :
    account r s i f c .worker v = s := by simp [account, old]

/-- The route-local report helper skips a request with a different source. The global
no-route decision is proved separately by `ingest_unreserved`. -/
theorem unreserved_loss (r : Route) (s : State) (i : Nat) (f : Frame) (v : Reverse)
    (c : Cause) (owner : CounterOwner) (free : s.journal i = none)
    (request : f.kind = .request) (wrong : f.source ≠ r.source) :
    let t := account r s i (some f) c owner v
    rpc (t.journal i) = some .skipped ∧ t.busy = s.busy := by
  simp [rpc, account, settle, report, attempts, free, request, wrong]

/-- No malformed input can generate an RPC. -/
theorem malformed_never_answers (r : Route) (s : State) (i : Nat) (v : Reverse)
    (free : s.journal i = none) :
    rpc ((account r s i none .malformed .worker v).journal i) = none := by
  simp [account, settle, rpc, free]

/-- A valid free reverse slot is acquired on success, with all correlated fields retained. -/
theorem acquired (r : Route) (s : State) (i : Nat) (f : Frame) (u : Uri)
    (c : Cause) (free : s.journal i = none) (available : s.busy = none)
    (request : f.kind = .request) (reserved : f.source = r.source)
    (src : r.source.reply = true) (sink : f.sink = some u) (method : u.method = true)
    (uuid : f.id.valid) (priority : f.priority.isRpcEligible) (ttl : 0 < f.ttl) :
    let t := account r s i (some f) c .worker {}
    let a : ErrorReply := ⟨.reserved r.id i, f.id, u, r.source, f.priority, f.ttl, code c⟩
    t.busy = some i ∧
      t.journal i = some (.discarded ⟨r.id, c, .worker, some ⟨some a, .sent⟩, none⟩) ∧
      (step r t none {} (.reverseDone i)).busy = none := by
  simp [account, settle, report, attempts, answerable, free, available, request, reserved,
    src, sink, method, step, uuid, priority, ttl]

/-- Each transmitted error has valid correlation and endpoint roles. -/
theorem sent_valid (r : Route) (i : Nat) (f : Frame) (why : Cause) (b : Option Nat)
    (v : Reverse) (sent : (report r i f why b v).outcome = .sent) :
    ∃ a, (report r i f why b v).generated = some a ∧ a.reqid.valid ∧ a.source.method ∧
      a.sink.reply ∧ a.priority.isRpcEligible ∧ 0 < a.ttl := by
  by_cases can : attempts r f b v
  · have ⟨hid, valid⟩ : v.idSourceAvailable = true ∧ answerable f = true := by
      simp [attempts] at can
      exact ⟨can.1.1.1.1.2, can.1.1.1.2⟩
    cases h : f.sink <;> simp [report, can, hid, valid, h] <;>
      simp [answerable, h] at valid <;> grind
  · simp [report, can] at sent

/-- Closing a gate never starts a new submit, even at the mandatory expiry boundary. -/
theorem closed_start (r : Route) (s : State) (i : Nat) (w : Option Nat) (v : Reverse)
    (closed : s.gate.isSome) (t : Ticket) (held : s.pending i = some t)
    (idle : t.stage ≠ .invoked) :
    ((step r s w v (.start i)).pending i).all (·.stage != .invoked) := by
  simp only [step, held, Option.elim, submit, refusal, closed]
  split
  · simp [held, idle]
  · cases j : s.journal i <;> cases e : expiry t.frame w <;>
      simp [drop, held, account, settle, j, idle]

private theorem selected (sem : MetadataSemantics) (r : Route) (f : Frame)
    (ok : limitsUnder sem r f = none) :
    witnessedUnder sem r (transferUnder sem r f) = true := by
  have valid : metadataOK sem r f = true := by
    unfold limitsUnder at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    simp_all
  cases hr : useRaw sem r f with
  | true =>
    have raw : f.metadata.reusable = true ∧
        conversionSound sem r f f.metadata.raw = true := by
      simp [useRaw, reuseSound, conversionSound] at hr ⊢
      grind
    simp [witnessedUnder, witnessed, transferUnder, hr, raw]
  | false =>
    cases hc : f.metadata.conversion with
    | none => simp [metadataOK, hr, hc] at valid
    | some out =>
      have sound : conversionSound sem r f out = true := by
        simpa [metadataOK, hr, hc] using valid
      simp [witnessedUnder, witnessed, transferUnder, hr, hc, sound]

/-- Admitted bytes are witnessed on the actual branch, including declined eligible reuse. -/
theorem admitted_witnessed (r : Route) (f : Frame) (ok : limits r f = none) :
    witnessed (transfer r f) = true ∧ witnessedUnder r.semantics r (transfer r f) = true := by
  have h := selected r.semantics r f (limits_none_under r f ok)
  refine ⟨?_, h⟩
  simp only [witnessedUnder, Bool.and_eq_true] at h
  exact h.1.1

/-- A completed `.success` of an invoked ticket carrying a faithful transfer is ALWAYS final,
even if the gate closed or the TTL passed while submit was in progress
(`req~up-streamer-dispatch-obligations~2`, `req~up-streamer-refusal-cause-precedence~2`). -/
theorem commit (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat) (v : Reverse)
    (invoked : t.stage = .invoked) (fresh : s.journal i = none)
    (hfaithful : faithfulUnder r.semantics r t.frame t.carrier = true) :
    let u := returned r s i t w .success v
    u.journal i = some (.forwarded t.carrier) ∧ u.physical = s.physical ++ [i] ∧
      u.attemptsLog = s.attemptsLog ∧ u.pending i = none ∧ u.activeSlot i = none := by
  simp [returned, invoked, settle, fresh, hfaithful, State.activeSlot]

private def src : Uri := ⟨"a", 10, 1, 1, 0⟩
private def r : Route := { id := 4, source := src }
private def f : Frame :=
  { id := ⟨28672, 9223372036854775808⟩, kind := .request, source := src,
    sink := some ⟨"b", 5, 1, 1, 1⟩, ttl := 2 }
private def take : Input := { event := .receiveFrame (.message f) .available .worker }
private def beginSend : Input := { event := .start 0 }
private def fail : Input := { event := .finish 0 (.failure .unavailable) }
private def close : Input := { event := .close .disabled }

/-- The last permitted transient failure is terminal even with spare retention. -/
theorem final_retry :
    let s := run r [take, beginSend, fail, beginSend, fail]
    s.pending 0 = none ∧ counter s (.failed .unavailable) = 1 ∧
    rpc (s.journal 0) = some .sent := by decide

/-- Expiry detected at a failed return selects `.expired` (counted in `.expired`, NOT
send failure) and replies `DeadlineExceeded` on both open and closed routes. -/
theorem expired_failure :
    let stopped := run r [take, beginSend, { fail with wall := some 4 }]
    let refused := run r [{ take with wall := some 4 }]
    stopped.parked = [] ∧ counter stopped (.failed .unknown) = 0 ∧
      counter stopped .expired = 1 ∧ counter refused .expired = 1 ∧
      counter refused (.failed .unknown) = 0 ∧
      (match stopped.journal 0 with
       | some (.discarded l) => (l.rpc.bind Report.generated).map ErrorReply.status
       | _ => none) = some .deadlineExceeded := by decide

/-- No-message admission records the primitive fault, with neither RPC nor reverse charge. -/
theorem malformed_table :
    let s := run r [{ event := .receiveFrame .malformed .available .primitive }]
    s.journal 0 = some (.discarded ⟨4, .malformed, .primitive, none, none⟩) ∧ s.busy = none := by
  decide

/-- A closed gate changes an in-flight on-time format failure's reply to `Unavailable`, counted
once as a send failure. -/
theorem closed_failure :
    let es := [take, beginSend, close, { event := .finish 0 (.failure .invalidArgument) }]
    let s := run r es
    counter s (.failed .unknown) = 1 ∧ s.parked = [] ∧
      (match s.journal 0 with
       | some (.discarded l) => (l.rpc.bind Report.generated).map ErrorReply.status
       | _ => none) = some .unavailable := by decide

/-- One logical commit does not imply at-most-once delivery under lost acknowledgments. -/
theorem duplicate_physical :
    let s := run r [take, beginSend, { event := .finish 0 .ackLost },
      beginSend, { event := .finish 0 .success }]
    s.physical = [0, 0] ∧ s.journal 0 = some (.forwarded (transfer r f)) := by decide

/-- The first gate sweep consumes the only reverse slot. The second skip is still counted. -/
theorem sweep_occupancy :
    let parkOne := { take with event := .receiveFrame (.message f) .full .worker }
    let s := run r [parkOne, parkOne, close, { event := .drain 0 }, { event := .drain 1 }]
    rpc (s.journal 0) = some .sent ∧ rpc (s.journal 1) = some .skipped ∧
    counter s .gated = 2 ∧ s.parked = [] := by decide

/-- The conversion implementation refines the separate observed-carrier predicate under the
route's bound metadata semantics. -/
theorem transfer_faithful (route : Route) (input : Frame) (admitted : limits route input = none) :
    faithful route input (transfer route input) = true := by
  have w := (admitted_witnessed route input admitted).2
  unfold faithful faithfulUnder
  rw [w]
  simp only [transfer, transferUnder, beq_self_eq_true, Bool.true_and, Bool.and_true,
    Bool.not_false]
  by_cases hc : route.semantics.coveredInputChanged input.layout input.metadata.raw
      route.outputLayout
      (if useRaw route.semantics route input then input.metadata.raw
       else input.metadata.conversion.getD []) = true
  · simp [hc]
  · simp [Bool.eq_false_iff.mpr hc]

/-- Faithfulness needs a witness: an ineligible header with no specified conversion
admits no faithful transfer at all, so the absent-conversion default cannot pass. -/
theorem no_default_conversion (route : Route) (input : Frame) (out : Transfer)
    (ineligible : input.metadata.reusable = false) (absent : input.metadata.conversion = none)
    (same : out.frame = input) : faithful route input out = false := by
  subst same
  simp [faithful, faithfulUnder, witnessedUnder, witnessed, ineligible, absent]

/-- An ineligible header with a specified conversion is converted even on an equal layout.
The transfer retains its payload and context and drops a stale claim. -/
theorem convert_required (route : Route) (input : Frame) (bytes : Bytes)
    (bad : input.metadata.reusable = false) (change : input.metadata.changed)
    (can : input.metadata.conversion = some bytes) :
    let out := transfer route input
    out.converted ∧ out.metadata = bytes ∧ out.claimed = false ∧
      out.frame.protection = input.protection ∧ out.frame.payload = input.payload := by
  simp [transfer, transferUnder, useRaw, bad, change, can]

/-- Lack of conversion is refused as `.metadata` after earlier checks. -/
theorem metadata_refusal (route : Route) (input : Frame)
    (src : input.source = route.source) (checked : envelope input)
    (fits : headerWidth input ≤ route.envelopeSlots)
    (bad : input.metadata.reusable = false) (missing : input.metadata.conversion = none) :
    limits route input = some .metadata := by
  have w : width input ≤ route.envelopeSlots := Nat.le_trans (Nat.le_add_right _ _) fits
  simp [limits, limitsUnder, src, checked, Nat.not_lt.mpr fits, Nat.not_lt.mpr w, metadataOK,
    useRaw, bad, missing]

/-- Corrupting the protected context violates carrier fidelity on every binding. -/
theorem context_required (route : Route) (input : Frame) (out : Transfer)
    (bad : out.frame.protection ≠ input.protection) : faithful route input out = false := by
  have ne : out.frame ≠ input := fun h => bad (congrArg Frame.protection h)
  simp [faithful, faithfulUnder, ne]

/-- At the accounting edge each actual RPC loss has exactly one terminal report. -/
theorem rpc_recorded (route : Route) (s : State) (i : Nat) (frame : Frame)
    (c : Cause) (who : CounterOwner) (rev : Reverse) (free : s.journal i = none)
    (kind : frame.kind = .request) :
    rpc ((account route s i (some frame) c who rev).journal i) =
      some (report route i frame c s.busy rev).outcome := by
  simp [account, settle, rpc, kind, free]

/-- A gate before submission blocks it. An in-flight successful return still commits. -/
theorem tie_order :
    let complete : Input := { event := .finish 0 .success }
    (run r [take, close, beginSend, complete]).physical = [] ∧
    (run r [take, beginSend, close, complete]).journal 0 =
      some (.forwarded (transfer r f)) := by decide

/-- At elapsed TTL + 2 even a gate and a filter together cannot displace expiry. -/
theorem simultaneous :
    let route := { r with encoding := some (3, []) }
    let input := { f with payload := Payload.serialized 1 [3] }
    let arrival : Input :=
      { event := .receiveFrame (.message input) .available .worker, wall := some 4 }
    let s := run route [close, arrival]
    refusal route true (some 4) input = some .expired ∧
      refusal route false (some 4) input = some .expired ∧
      counter s .expired = 1 ∧ counter s (.encoding 3) = 0 ∧ counter s .gated = 0 ∧
      (match s.journal 0 with
       | some (.discarded l) => (l.rpc.bind Report.generated).map ErrorReply.status
       | _ => none) = some .deadlineExceeded := by decide

/-- A timely-started submit whose `.success` returns late commits as forwarded with
zero loss and zero RPC error. -/
theorem handoff_clock :
    let late := run r [take, beginSend, { event := .finish 0 .success, wall := some 4 }]
    late.physical = [0] ∧ late.attemptsLog = [] ∧ rpc (late.journal 0) = none ∧
    counter late .expired = 0 ∧
    late.journal 0 = some (.forwarded (transfer r f)) ∧ late.busy = none := by decide

/-- A frame this route does not reserve leaves the route state untouched, whatever
its gate, capacity or retention: no slot is taken and no route counter moves. -/
theorem foreign_untouched (r : Route) (s : State) (f : Frame) (cap : Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse) (other : f.source ≠ r.source) :
    receiveFrame r s (.message f) cap wall who rev = s := by
  simp [receiveFrame, foreign, reserves, other]

/-- Every route stays unchanged. The global loss (`req~up-streamer-config-unreserved-counted~1`)
is separate from RPC generation and unsent accounting on an unreserved address
(up-l2/streamer/loss-accounting-and-rpc-errors.adoc:508-511,
`dsn~dispatcher-rpc-error-response~2`, `dsn~dispatcher-rpc-error-response-unsent-accounted~1`). -/
theorem ingest_unreserved (st : Streamer) (f : Frame) (cap : Capacity) (wall : Option Nat)
    (who : CounterOwner) (rev : Reverse) (none_ : ∀ x ∈ st.routes, reserves x.1 f = false) :
    let t := ingest st f cap wall who rev
    t.routes = st.routes ∧ t.unreservedOrdinal = st.unreservedOrdinal + 1 ∧
      t.unsentOrdinal = st.unsentOrdinal + (if f.kind = .request then 1 else 0) ∧
      t.unreservedLog = st.unreservedLog ++ [unreservedEvent st.unreservedOrdinal f rev] := by
  have : st.routes.any (fun x => reserves x.1 f) = false := by
    rw [List.any_eq_false]; intro x mem; simp [none_ x mem]
  by_cases hk : f.kind = .request <;> simp [ingest, this, unreservedEvent, hk]

/-- An expired eviction victim is lost as expired, and its generated reply code is
DeadlineExceeded, on the overflow path as on every other terminal path. -/
theorem victim_expired (s : State) (x : Nat) (wall : Option Nat) (vt : Ticket)
    (p : s.pending x = some vt) (e : expiry vt.frame wall = some .expired) :
    victimCause s x wall = .expired ∧ code (victimCause s x wall) = .deadlineExceeded := by
  simp [victimCause, p, e, code]

/-- A victim with admissible time (`expiry = none`) on an open route is lost
under the overflow policy as `.full`. -/
theorem victim_full (s : State) (x : Nat) (wall : Option Nat) (vt : Ticket)
    (p : s.pending x = some vt) (e : expiry vt.frame wall = none) (openGate : s.gate = none) :
    victimCause s x wall = .full := by
  simp [victimCause, p, e, openGate]

/-! ## Boundary Theorems -/

private def causeAndCode (s : State) : Option (Cause × Option UCode) :=
  match s.journal 0 with
  | some (.discarded d) => some (d.cause, (d.rpc.bind Report.generated).map ErrorReply.status)
  | _ => none

/--  (`clockGate`, `clockFilter`, `controlExpiry`):
unreadable wall clock (`wall = none`) on a positive-TTL request produces `.clock` (`Internal`)
BEFORE a closed gate (`Unavailable`) and BEFORE an encoding filter (`PermissionDenied`), while
expiry still beats both (`controlExpiry`). -/
theorem clock_beats_gate_and_filter :
    let rt : Route := { id := 1, source := src }
    let recvNoClock : Input := { event := .receiveFrame (.message f) .available .worker,
                                 wall := none }
    let recvExpired : Input := { event := .receiveFrame (.message f) .available .worker,
                                 wall := some 4 }
    causeAndCode (run rt [close, recvNoClock]) = some (.clock, some .internal) ∧
    refusal { rt with encoding := some (9, []) } false none
      { f with payload := .serialized 1 [1] } = some .clock ∧
    causeAndCode (run rt [close, recvExpired]) = some (.expired, some .deadlineExceeded) := by
  decide

/--  (`expiredOpen`, `expiredClosed`, `clockClosed`):
on failed submits (both open and closed routes), expiry produces `.expired` (`DeadlineExceeded`,
counter `.expired = 1`, send-failure counter `0`), and unreadable clock produces `.clock`
(`Internal`), preempting the closed-gate `.gatedFailed` override. -/
theorem failed_submit_preserves_time_causes :
    let rt : Route := { id := 1, source := src }
    let failAt (w : Option Nat) : Input :=
      { event := .finish 0 (.failure .invalidArgument), wall := w }
    let openExp := run rt [take, beginSend, failAt (some 4)]
    let closedExp := run rt [take, beginSend, close, failAt (some 4)]
    let closedClk := run rt [take, beginSend, close, failAt none]
    causeAndCode openExp = some (.expired, some .deadlineExceeded) ∧
    counter openExp .expired = 1 ∧ counter openExp (.failed .unknown) = 0 ∧
    causeAndCode closedExp = some (.expired, some .deadlineExceeded) ∧
    causeAndCode closedClk = some (.clock, some .internal) := by decide

/--  (`goodLate`):
a timely-started submit that returns `.success` at elapsed 4 (past TTL 2) commits as forwarded
with zero loss and zero RPC errors. -/
theorem late_success_commits_cleanly :
    let rt : Route := { id := 1, source := src }
    let s := run rt [take, beginSend, { event := .finish 0 .success, wall := some 4 }]
    s.physical = [0] ∧ s.attemptsLog = [] ∧ rpc (s.journal 0) = none ∧ s.busy = none ∧
    s.journal 0 = some (.forwarded (transfer rt f)) := by decide

/--  (`oldVictim`, `openDrain`):
1. Displacing a positive-TTL victim while the clock is unreadable classifies the victim as
   `.clock`, NOT `.full`.
2. Rescanning/draining a parked expired ticket on an OPEN route drops it as `.expired` (`parked =
   []`, `DeadlineExceeded`). -/
theorem victim_clock_and_open_drain_rescan :
    let topic : Uri := ⟨"b", 7, 1, 1, 32768⟩
    let pub : Frame := { f with kind := .publish, source := topic, sink := none }
    let full (x : Frame) (w : Option Nat) : Input :=
      { event := .receiveFrame (.message x) .full .worker, wall := w }
    let victims := run { r with source := topic, slots := 1, overflow := .oldest }
      [full pub (some 0), full { pub with ttl := 0, id := ⟨94208, 9223372036854775808⟩ } none]
    let drained := run r [full f (some 0), { event := .drain 0, wall := some 4 }]
    victims.parked = [1] ∧
    causeAndCode victims = some (.clock, none) ∧
    drained.parked = [] ∧
    causeAndCode drained = some (.expired, some .deadlineExceeded) := by decide

/-- Standalone dispatcher authorization is distinct from the Streamer's encoding filter.
Both map to PermissionDenied. Neither creates a new policy gate on the admitted control. -/
theorem route_permission_denied_and_internal_fallback :
    let denied := { r with encoding := some (9, []) }
    let msg := { f with payload := .serialized 1 [7] }
    let read : Input := { event := .receiveFrame (.message msg) .available .worker }
    let rejected := run denied [read]
    let ok := run r [read, beginSend, { event := .finish 0 .success }]
    causeAndCode rejected = some (.encoding 9, some .permissionDenied) ∧
    counter rejected (.encoding 9) = 1 ∧ rejected.tx 0 = [] ∧
    ok.journal 0 = some (.forwarded (transfer r msg)) ∧
    counter ok .routeUnauthorized = 0 ∧
    code .routeUnauthorized = .permissionDenied ∧
    code (.failed .outOfRange) = .internal ∧
    code (.failed .unknown) = .unknown := by decide

/-! ## Traceparent, metadata and unreserved RPC generation -/

/-- (`dsn~up-attributes-traceparent~3`):
Streamer traceparent validation agrees identically with
`UPProtocol.Basics.traceValue` for every string, preserving the allowed empty string. -/
theorem traceValid_iff_basics (s : String) :
    traceValid s = (s.isEmpty || UPProtocol.Basics.traceValue s) := by
  simp [traceValid, UPProtocol.Basics.traceValueOptional,
    UPProtocol.Basics.traceValue_eq_knownPrefix, UPProtocol.Basics.traceValueKnownPrefix]

/-- (`dsn~up-attributes-traceparent~3`):
Controls, spaces, newlines, NUL, and version-`00` extensions are rejected
identically by `traceValid` and `limits`, while empty strings, valid `00`, and valid later-version
visible-ASCII prefixes pass. -/
theorem traceValid_controls_and_versions :
    let good00 := "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
    let good01 := "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext"
    let bad00Ext := "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-ext"
    let bad01Nl := "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\nb"
    let bad01Nul := "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a\x00b"
    let bad01Sp := "01-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01-a b"
    traceValid "" = true ∧ traceValid good00 = true ∧ traceValid good01 = true ∧
    traceValid bad00Ext = false ∧ traceValid bad01Nl = false ∧
    traceValid bad01Nul = false ∧ traceValid bad01Sp = false ∧
    limits r { f with trace := some bad01Nl } = some .envelope ∧
    limits r { f with trace := some good01 } = none := by decide

/-- For reuse (`req~up-streamer-carrier-metadata-egress-row~1`), declined eligible reuse
(`req~up-streamer-carrier-metadata-fallback-convert~1`) and ineligible conversion
(`req~up-streamer-carrier-metadata-convert-or-refuse~1`), the shared checks enforce
`req~up-streamer-carrier-metadata-conversion-meaning-preserved~1`,
`req~up-streamer-carrier-metadata-conversion-context-preserved~1`,
`req~up-streamer-carrier-metadata-conversion-no-protection-claim-on-input-change~1`.
Admission under `limitsUnder sem` guarantees semantic carrier fidelity (`faithfulUnder`) on
`transferUnder sem`, decoded egress meaning and protection-context preservation, and dropping of
any stale protection claim whenever a covered input changed. -/
theorem transfer_faithfulUnder (sem : MetadataSemantics) (route : Route) (input : Frame)
    (ok : limitsUnder sem route input = none) :
    let out := transferUnder sem route input
    faithfulUnder sem route input out = true ∧
    sem.decodeEgress route.outputLayout out.metadata = some (input.meaning, input.protection) ∧
    (sem.coveredInputChanged input.layout input.metadata.raw
        route.outputLayout out.metadata = true →
      out.claimed = false) := by
  have witness := selected sem route input ok
  have decoded := witness
  simp only [witnessedUnder, Bool.and_eq_true, conversionSound, beq_iff_eq] at decoded
  refine ⟨?_, decoded.2, ?_⟩
  · unfold faithfulUnder
    rw [witness]
    cases h : sem.coveredInputChanged input.layout input.metadata.raw route.outputLayout
        (transferUnder sem route input).metadata <;>
      simp [transferUnder] at h ⊢ <;> simp [h]
  · intro h
    simp [transferUnder] at h ⊢
    simp [h]

/-- A route binding no metadata semantics of its own has no coverage evidence. The fail-closed
`MetadataSemantics.default` reports every placement as a covered-input change, so no transfer
on such a route keeps the protection claim, whether the bytes are reused, relocated or converted
(`req~up-streamer-carrier-metadata-conversion-no-protection-claim-on-input-change~1`). -/
theorem default_semantics_clears_claim (route : Route) (input : Frame)
    (unbound : route.semantics = MetadataSemantics.default) :
    (transfer route input).claimed = false := by
  simp [transfer, transferUnder, unbound, MetadataSemantics.default]

/-- For ineligible metadata (`req~up-streamer-carrier-metadata-convert-or-refuse~1`),
`req~up-streamer-carrier-metadata-conversion-meaning-preserved~1` and
`req~up-streamer-carrier-metadata-conversion-context-preserved~1` constrain conversion.
A refusal names its cause (`req~up-streamer-carrier-metadata-refusal-names-cause~1`).
A conversion outputting bytes whose decoded egress `(meaning, protection)`
disagrees with ingress `(input.meaning, input.protection)` (such as C3's empty `some []` for
non-empty meaning `[1]`) fails both `witnessedUnder` and `faithfulUnder`, and is refused as
`some .metadata` by `limitsUnder`. -/
theorem corrupt_conversion_rejected (sem : MetadataSemantics) (route : Route) (input : Frame)
    (outBytes : Bytes)
    (src : input.source = route.source) (checked : envelope input = true)
    (fits : width input ≤ route.envelopeSlots)
    (ineligible : input.metadata.reusable = false)
    (conv : input.metadata.conversion = some outBytes)
    (badMeaning : sem.decodeEgress route.outputLayout outBytes
        ≠ some (input.meaning, input.protection)) :
    limitsUnder sem route input = some .metadata ∧
    witnessedUnder sem route (transferUnder sem route input) = false ∧
    faithfulUnder sem route input (transferUnder sem route input) = false := by
  have hcs : conversionSound sem route input outBytes = false := by
    simp [conversionSound, badMeaning]
  refine ⟨?_, ?_, ?_⟩
  · simp [limitsUnder, src, checked, Nat.not_lt.mpr fits, metadataOK, useRaw, ineligible, conv, hcs]
  · simp [witnessedUnder, witnessed, transferUnder, useRaw, ineligible, conv, hcs]
  · simp [faithfulUnder, witnessedUnder, witnessed, transferUnder, useRaw, ineligible, conv, hcs]

/-- For ineligible metadata (`req~up-streamer-carrier-metadata-convert-or-refuse~1`),
`req~up-streamer-carrier-metadata-conversion-meaning-preserved~1` and
`req~up-streamer-carrier-metadata-conversion-context-preserved~1` constrain conversion.
A refusal names its cause (`req~up-streamer-carrier-metadata-refusal-names-cause~1`).
The C3 success control follows
`req~up-streamer-carrier-metadata-conversion-no-protection-claim-on-input-change~1`.
With `raw = [1]`, `meaning = [1]`, `parses = false`, and
`conversion = some []`, semantic verification rejects `[]` while accepting a meaning-and-context-
preserving conversion and dropping the stale protection claim on covered-input change. -/
theorem metadata_c3_regression :
    let sem : MetadataSemantics :=
      { decodeEgress := fun _ bs => if bs.isEmpty then none else some (bs, 0)
        coveredInputChanged := fun _ raw _ out => raw != out }
    let rt : Route := { r with semantics := sem }
    let badC3 : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [1], parses := false, conversion := some [] } }
    let goodConv : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [2], parses := false, changed := true,
                             conversion := some [1] } }
    limits rt badC3 = some .metadata ∧
    faithfulUnder sem rt badC3 (transfer rt badC3) = false ∧
    limits rt goodConv = none ∧
    faithfulUnder sem rt goodConv (transfer rt goodConv) = true ∧
    (transfer rt goodConv).claimed = false := by decide

/-- Full forwarding-path regression:
1. `badC3` (claimed `[1]` converted to undecodable `[]`) yields one `.metadata` refusal, zero
   invocations, zero physical sends, and no forwarded entry across `receive`/`start`/`finish`.
2. Valid conversion (`goodConv`) and changed-input conversion even with `changed := false`
   (`suppressClaim`) both forward faithfully with `claimed = false` (claim suppressed on covered
   change).
3. Valid reuse (`goodReuse`) forwards with `converted = false`, `claimed = true`, and
   `faithfulUnder = true`.
4. Late successful return (at `wall = some 4`, past TTL `2`) of a timely-started valid conversion
   still commits as `.forwarded` with `faithfulUnder = true` and zero loss.
5. Refusal precedence: expiry, unreadable clock, and closed gate beat semantic `.metadata`, while
   semantic `.metadata` beats payload encoding refusal. -/
theorem streamer_metadata_forwarding_regression :
    let sem : MetadataSemantics :=
      { decodeEgress := fun _ bs => if bs.isEmpty then none else some (bs, 0)
        coveredInputChanged := fun _ raw _ out => raw != out }
    let rt : Route := { r with semantics := sem, encoding := some (9, [65535]) }
    let badC3 : Frame :=
      { f with meaning := [1], claimed := true, payload := .serialized 1 [9],
               metadata := { raw := [1], parses := false, conversion := some [] } }
    let goodConv : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [2], parses := false, changed := true,
                             conversion := some [1] } }
    let suppressClaim : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [2], parses := false, changed := false,
                             conversion := some [1] } }
    let goodReuse : Frame :=
      { f with meaning := [1], claimed := true,
               metadata := { raw := [1], parses := true, sameMeaning := true,
                             fits := true, update := false } }
    let recv (x : Frame) : Input := { event := .receiveFrame (.message x) .available .worker }
    let sBad := run rt [recv badC3, beginSend, { event := .finish 0 .success }]
    let sConv := run rt [recv goodConv, beginSend, { event := .finish 0 .success }]
    let sSupp := run rt [recv suppressClaim, beginSend, { event := .finish 0 .success }]
    let sReuse := run rt [recv goodReuse, beginSend, { event := .finish 0 .success }]
    let sLate := run rt [recv goodConv, beginSend,
      { event := .finish 0 .success, wall := some 4 }]
    counter sBad .metadata = 1 ∧ sBad.pending 0 = none ∧ sBad.physical = [] ∧
    causeAndCode sBad = some (.metadata, some .invalidArgument) ∧
    sConv.physical = [0] ∧ sConv.journal 0 = some (.forwarded (transfer rt goodConv)) ∧
    (transfer rt goodConv).claimed = false ∧
    faithfulUnder sem rt goodConv (transfer rt goodConv) = true ∧
    sSupp.physical = [0] ∧ sSupp.journal 0 = some (.forwarded (transfer rt suppressClaim)) ∧
    (transfer rt suppressClaim).claimed = false ∧
    faithfulUnder sem rt suppressClaim (transfer rt suppressClaim) = true ∧
    sReuse.physical = [0] ∧ sReuse.journal 0 = some (.forwarded (transfer rt goodReuse)) ∧
    (transfer rt goodReuse).converted = false ∧ (transfer rt goodReuse).claimed = true ∧
    faithfulUnder sem rt goodReuse (transfer rt goodReuse) = true ∧
    sLate.physical = [0] ∧ sLate.attemptsLog = [] ∧ rpc (sLate.journal 0) = none ∧
    counter sLate .expired = 0 ∧
    sLate.journal 0 = some (.forwarded (transfer rt goodConv)) ∧
    refusal rt false (some 4) badC3 = some .expired ∧
    refusal rt false none badC3 = some .clock ∧
    refusal rt true (some 0) badC3 = some .gated ∧
    refusal rt false (some 0) badC3 = some .metadata := by decide

/-- Unreserved row, up-l2/streamer/loss-accounting-and-rpc-errors.adoc:508-511.
`dsn~dispatcher-rpc-error-response~2` and `dsn~dispatcher-rpc-error-response-unsent-accounted~1`
govern the RPC attempt. `req~up-streamer-config-unreserved-counted~1` governs the global loss.
An unreserved answerable RPC request with an available response-ID source
records exactly one generation attempt with the constructed correlated `ErrorReply` and
`Internal` status (`def~dispatcher-selected-cause-ucode-mapping~1`), zero transport calls,
one unsent report, and zero route changes. -/
theorem ingest_unreserved_request_generated (st : Streamer) (req : Frame) (sink : Uri)
    (cap : Capacity) (wall : Option Nat) (who : CounterOwner) (rev : Reverse)
    (none_ : ∀ x ∈ st.routes, reserves x.1 req = false)
    (kind : req.kind = .request) (idOk : rev.idSourceAvailable = true)
    (ans : answerable req = true) (hsink : req.sink = some sink) :
    let t := ingest st req cap wall who rev
    let expectedReply : ErrorReply :=
      ⟨.unreserved st.unreservedOrdinal, req.id, sink, req.source, req.priority, req.ttl, .internal⟩
    let expectedEv : UnreservedEvent :=
      ⟨st.unreservedOrdinal, true, some (.generated expectedReply), 0, 1⟩
    t.routes = st.routes ∧ t.unreservedOrdinal = st.unreservedOrdinal + 1 ∧
      t.unsentOrdinal = st.unsentOrdinal + 1 ∧
      t.unreservedLog = st.unreservedLog ++ [expectedEv] := by
  have hany : st.routes.any (fun x => reserves x.1 req) = false := by
    rw [List.any_eq_false]; intro x mem; simp [none_ x mem]
  simp [ingest, hany, unreservedEvent, attemptUnreservedError, kind, idOk, ans, hsink, code]

/-- Unreserved row, up-l2/streamer/loss-accounting-and-rpc-errors.adoc:508-511.
`dsn~dispatcher-rpc-error-response~2` and `dsn~dispatcher-rpc-error-response-unsent-accounted~1`
govern the RPC attempt. `req~up-streamer-config-unreserved-counted~1` governs the global loss.
An unreserved RPC request whose generation fails (unavailable response-ID
source or unanswerable request attributes) explicitly records `generationAttempted = true` and
`generation = some (.failed ...)`, distinguishing an accounted generation failure from a
non-request (`generationAttempted = false`), with zero transport calls and one unsent report. -/
theorem ingest_unreserved_request_gen_failed (st : Streamer) (req : Frame)
    (cap : Capacity) (wall : Option Nat) (who : CounterOwner) (rev : Reverse)
    (none_ : ∀ x ∈ st.routes, reserves x.1 req = false)
    (kind : req.kind = .request)
    (noGen : rev.idSourceAvailable = false ∨ answerable req = false) :
    let t := ingest st req cap wall who rev
    let expectedEv : UnreservedEvent :=
      ⟨st.unreservedOrdinal, true, some (.failed rev.idSourceAvailable (answerable req)), 0, 1⟩
    t.routes = st.routes ∧ t.unreservedOrdinal = st.unreservedOrdinal + 1 ∧
      t.unsentOrdinal = st.unsentOrdinal + 1 ∧
      t.unreservedLog = st.unreservedLog ++ [expectedEv] := by
  have hany : st.routes.any (fun x => reserves x.1 req) = false := by
    rw [List.any_eq_false]; intro x mem; simp [none_ x mem]
  rcases noGen with hid | hans
  · simp [ingest, hany, unreservedEvent, attemptUnreservedError, kind, hid]
  · simp [ingest, hany, unreservedEvent, attemptUnreservedError, kind, hans]

/-- (`req~up-streamer-rpc-error-response~3`, generation-failure contrast):
When the response-ID source is unavailable on a
reserved route, response generation fails before any send condition is taken: zero transport
calls (`attempts = false`), zero reserved reverse-route slot consumed (`busy` unchanged), and
one unsent report recorded. -/
theorem report_id_source_unavailable (route : Route) (s : State) (i : Nat) (req : Frame)
    (why : Cause) (who : CounterOwner) (rev : Reverse)
    (free : s.journal i = none) (kind : req.kind = .request)
    (noId : rev.idSourceAvailable = false) :
    let t := account route s i (some req) why who rev
    attempts route req s.busy rev = false ∧
    report route i req why s.busy rev = ⟨none, .skipped⟩ ∧
    t.busy = s.busy ∧ t.attemptsLog = s.attemptsLog ∧
    rpc (t.journal i) = some .skipped := by
  simp [attempts, report, account, settle, rpc, free, kind, noId]

/-- (`req~up-streamer-refusal-cause-precedence~2`, Stage 5 `~2` verification):
1. A post-submit format failure (`.invalidArgument`) disposed while the route gate is disabled
   records `.gatedFailed .invalidArgument` (preserving the underlying next-hop failure detail),
   increments the egress send-failure counter once with ZERO extra gated count, and answers
   RPC status `Unavailable`.
2. Expiry and unreadable clock still preempt the disabled gate on failed submit. -/
theorem closed_failure_preserves_detail_and_precedence :
    let s := run r [take, beginSend, close, { event := .finish 0 (.failure .invalidArgument) }]
    let sExp := run r [take, beginSend, close,
      { event := .finish 0 (.failure .invalidArgument), wall := some 4 }]
    let sClk := run r [take, beginSend, close,
      { event := .finish 0 (.failure .invalidArgument), wall := none }]
    causeAndCode s = some (.gatedFailed .invalidArgument, some .unavailable) ∧
    counter s (.failed .unknown) = 1 ∧ counter s .gated = 0 ∧
    causeAndCode sExp = some (.expired, some .deadlineExceeded) ∧
    causeAndCode sClk = some (.clock, some .internal) := by decide

-- Refusal precedence and unreserved generation, including a failed ID source.
#guard (match (run r [take, beginSend, close,
    { event := .finish 0 (.failure .invalidArgument) }]).journal 0 with
  | some (.discarded l) => l.cause == .gatedFailed .invalidArgument
  | _ => false) = true
#guard (ingest { routes := [(r, {})] }
    { f with source := ⟨"other", 10, 1, 1, 0⟩ } .available (some 0) .worker {}).unreservedLog =
  [⟨0, true, some (.generated ⟨.unreserved 0, f.id, ⟨"b", 5, 1, 1, 1⟩, ⟨"other", 10, 1, 1, 0⟩,
    f.priority, f.ttl, .internal⟩), 0, 1⟩]
#guard (ingest { routes := [(r, {})] }
    { f with source := ⟨"other", 10, 1, 1, 0⟩ } .available (some 0) .worker
    { idSourceAvailable := false }).unreservedLog =
  [⟨0, true, some (.failed false true), 0, 1⟩]
#guard (ingest { routes := [(r, {})] }
    { f with kind := .publish, source := ⟨"other", 10, 1, 1, 32768⟩, sink := none }
    .available (some 0) .worker {}).unreservedLog =
  [⟨0, false, none, 0, 0⟩]

/-! ## Retained attempts and loss accounting -/

private def oneSlot : Route := { r with slots := 1, retries := 2 }
private def dataFrame : Frame := { f with payload := .serialized 7 [9] }
private def contender : Frame := { f with id := ⟨28673, 9223372036854775808⟩ }
private def readFrame (x : Frame) (c : Capacity := .available) : Input :=
  { event := .receiveFrame (.message x) c .worker }
private def finish (i : Nat) (result : Return) : Input := { event := .finish i result }
private def lossAt (s : State) (i : Nat) : Option (Cause × Option UCode) :=
  match s.journal i with
  | some (.discarded d) => some (d.cause, (d.rpc.bind Report.generated).map ErrorReply.status)
  | _ => none

private def failureAt (s : State) (i : Nat) : Option FailureDetail :=
  match s.journal i with
  | some (.discarded d) => d.failure
  | _ => none

private def requestA : Frame :=
  { dataFrame with id := ⟨28677, 9223372036854775818⟩, ttl := 20 }
private def requestB : Frame := { requestA with id := ⟨28678, 9223372036854775818⟩ }
private def admitA : Input := { readFrame requestA with wall := some 2 }
private def startAt3 (i : Nat) : Input := { event := .start i, wall := some 3 }
private def parkB (atMs : Nat) : Input := { readFrame requestB .full with wall := some atMs }
private def timeoutAt (i : Nat) (wall : Option Nat) : Input :=
  { event := .finish i (.failure .deadlineExceeded), wall }

/-- A byte send times out at 5 with 15 ms left on the request. The open route has fuel
and space. The operation result survives, but the submitted reply reports Internal. -/
theorem transport_timeout_live :
    let rt := { oneSlot with egress := .bytes }
    let sent := run rt [admitA, startAt3 0]
    let sample (w : Option Nat) := applyInput rt sent (timeoutAt 0 w)
    let live := sample (some 5)
    envelope requestA ∧ requestA.id.created = 0 ∧ requestA.ttl = 20 ∧
    hasRoom rt sent 0 ∧ (sent.pending 0).map Ticket.fuel = some 2 ∧
    expiry requestA (some 5) = none ∧ sent.gate = none ∧ live.tx 0 = [⟨none, 0⟩] ∧
    lossAt live 0 = some (.failed .deadlineExceeded, some .internal) ∧
    failureAt live 0 = some ⟨.deadlineExceeded, true, true, false, false, false⟩ ∧
    live.attemptsLog = [0] ∧ rpc (live.journal 0) = some .sent ∧
    counter live (.failed .unknown) = 1 ∧ counter live .expired = 0 ∧ counter live .full = 0 ∧
    lossAt (sample (some 20)) 0 = lossAt live 0 ∧
    lossAt (sample (some 22)) 0 = some (.expired, some .deadlineExceeded) ∧
    counter (sample (some 22)) .expired = 1 ∧ counter (sample (some 22)) (.failed .unknown) = 0
    := by decide

/-- An unrelated owner fills the only slot. A terminal timeout still maps to Internal.
Check the genuine expiry, unreadable clock and gate overrides on the same submission. -/
theorem transport_timeout_occupied :
    let rt := { oneSlot with egress := .bytes }
    let sent := run rt [{ readFrame requestA .full with wall := some 2 },
      { readFrame requestB with wall := some 2 }, startAt3 1]
    let sample (s : State) (w : Option Nat) := applyInput rt s (timeoutAt 1 w)
    let live := sample sent (some 5)
    let gated := applyInput rt sent close
    let blocked := sample gated (some 5)
    let late := sample sent (some 22)
    let blind := sample gated none
    hasRoom rt sent 1 = false ∧ expiry requestB (some 5) = none ∧
    live.owners = [0] ∧ live.attemptsLog = [1] ∧ rpc (live.journal 1) = some .sent ∧
    lossAt live 1 = some (.failed .deadlineExceeded, some .internal) ∧
    failureAt live 1 = some ⟨.deadlineExceeded, true, true, false, true, false⟩ ∧
    counter live (.failed .unknown) = 1 ∧ counter live .expired = 0 ∧ counter live .full = 0 ∧
    lossAt late 1 = some (.expired, some .deadlineExceeded) ∧
    counter late .expired = 1 ∧ counter late (.failed .unknown) = 0 ∧
    lossAt (sample gated (some 22)) 1 = lossAt late 1 ∧
    lossAt blind 1 = some (.clock, some .internal) ∧ counter blind .clock = 1 ∧
    counter blind (.failed .unknown) = 0 ∧
    lossAt blocked 1 = some (.gatedFailed .deadlineExceeded, some .unavailable) ∧
    failureAt blocked 1 = some ⟨.deadlineExceeded, true, true, false, true, true⟩ ∧
    counter blocked (.failed .unknown) = 1 ∧ counter blocked .gated = 0 := by decide

/-- With zero retries and one slot, B parks at 4 or 6 around A's failure at 5. Both traces
end with B parked and A charged once. Only the earlier arrival also prevented retention. -/
theorem simultaneous_retry_stops :
    let rt := { oneSlot with retries := 0 }
    let sent := run rt [admitA, startAt3 0]
    let occupied := applyInput rt sent (parkB 4)
    let failedA := { fail with wall := some 5 }
    let early := applyInput rt occupied failedA
    let late := applyInput rt (applyInput rt sent failedA) (parkB 6)
    hasRoom rt sent 0 ∧ hasRoom rt occupied 0 = false ∧
    (sent.pending 0).map Ticket.fuel = some 0 ∧ (occupied.pending 0).map Ticket.fuel = some 0 ∧
    early.parked = [1] ∧ late.parked = [1] ∧
    lossAt early 0 = some (.failed .unavailable, some .unavailable) ∧
    lossAt late 0 = lossAt early 0 ∧ early.attemptsLog = [0] ∧ late.attemptsLog = [0] ∧
    counter early (.failed .unknown) = 1 ∧ counter late (.failed .unknown) = 1 ∧
    counter early .full = 0 ∧ counter late .full = 0 ∧
    failureAt early 0 = some ⟨.unavailable, false, false, true, true, false⟩ ∧
    failureAt late 0 = some ⟨.unavailable, false, false, true, false, false⟩ ∧
    early.journal 0 ≠ late.journal 0 ∧ early ≠ late := by
  dsimp only
  repeat' first | apply And.intro | decide
  intro h
  exact (by decide : _ ≠ _) (congrArg (fun s : State => s.journal 0) h)

/-- P53/P54. An arrival cannot take a retry's reservation. After disposition another
occurrence can take it. The control without the contender leaves the same budget. -/
theorem occupied_retry_interleaving :
    let retry := [take, beginSend, fail, beginSend]
    let blocked := retry ++ [readFrame contender .full]
    let a := run oneSlot retry
    let b := run oneSlot blocked
    let c := run oneSlot (blocked ++ [fail])
    let d := run oneSlot (retry ++ [fail])
    let e := run oneSlot (blocked ++ [fail, beginSend, finish 0 .success])
    let after := applyInput oneSlot e (readFrame contender .full)
    a.parked = [] ∧ a.owners = [0] ∧ a.activeSlot 0 = some (4, 0, 1) ∧
    b.owners = [0] ∧ b.parked = [] ∧ b.pending 1 = none ∧
    lossAt b 1 = some (.full, some .resourceExhausted) ∧
    counter b .full = 1 ∧ counter b (.failed .unknown) = 0 ∧
    c.owners = [0] ∧ c.parked = [0] ∧ c.journal 0 = none ∧
    (c.pending 0).map Ticket.fuel = some 1 ∧ c.pending 0 = d.pending 0 ∧
    e.owners = [] ∧ e.journal 0 = some (.forwarded (transfer oneSlot f)) ∧
    after.owners = [2] ∧ after.parked = [2] := by decide

private def stopped (a : Return) (rt : Route := oneSlot) : State :=
  run rt [readFrame f .full, readFrame contender, { event := .start 1 }, finish 1 a]

/-- RE3 for ordinary failure and lost acknowledgment. Only capacity prevents retry.
Contrast format, eligibility, retry count, and the case of an already reserved first send. -/
theorem retention_stop_codes :
    let lost := stopped .ackLost
    let full := stopped (.failure .unavailable)
    let exhausted := stopped (.failure .unavailable) { oneSlot with retries := 0 }
    let no := stopped (.failure .unavailable) { oneSlot with eligible := [] }
    let owner := run oneSlot [readFrame f .full, beginSend, fail]
    lossAt full 1 = some (.retentionFull .unavailable, some .resourceExhausted) ∧
    full.parked = [0] ∧ full.owners = [0] ∧ full.physical = [] ∧
    counter full (.failed .unknown) = 1 ∧ counter full .full = 0 ∧
    lossAt lost 1 = lossAt full 1 ∧ lost.physical = [1] ∧
    failureAt full 1 = some ⟨.unavailable, false, false, false, true, false⟩ ∧
    failureAt lost 1 = failureAt full 1 ∧
    failureAt exhausted 1 = some ⟨.unavailable, false, false, true, true, false⟩ ∧
    failureAt no 1 = some ⟨.unavailable, false, true, false, true, false⟩ ∧
    counter lost (.failed .unknown) = 1 ∧ counter lost .full = 0 ∧
    lossAt (stopped (.failure .invalidArgument)) 1 =
      some (.failed .invalidArgument, some .invalidArgument) ∧
    lossAt exhausted 1 = some (.failed .unavailable, some .unavailable) ∧
    lossAt no 1 = lossAt exhausted 1 ∧ owner.owners = [0] ∧ owner.parked = [0] ∧
    counter owner (.failed .unknown) = 0 := by decide

/-- Competing clock, expiry and gate decisions are sampled on the actual failed return. -/
theorem retention_competing_causes :
    let xs := [readFrame f .full, readFrame contender, { event := .start 1 }, close]
    let sample (w : Option Nat) := run oneSlot (xs ++ [{ finish 1 .ackLost with wall := w }])
    lossAt (sample none) 1 = some (.clock, some .internal) ∧
    lossAt (sample (some 4)) 1 = some (.expired, some .deadlineExceeded) ∧
    lossAt (sample (some 0)) 1 = some (.gatedFailed .unavailable, some .unavailable) ∧
    counter (sample (some 0)) (.failed .unknown) = 1 ∧ counter (sample (some 0)) .full = 0 ∧
    counter (sample (some 0)) .gated = 0 := by decide

/-- A parked descriptor plans one copy. Actual copies occur only at successful submit checks.
A consuming failure and a lost acknowledgment each require a different refill. -/
theorem fresh_slot_refills :
    let xs := [readFrame dataFrame .full]
    let a := run oneSlot xs
    let b := applyInput oneSlot a beginSend
    let c := applyInput oneSlot b fail
    let d := applyInput oneSlot c beginSend
    let e := applyInput oneSlot d (finish 0 .ackLost)
    let all := xs ++ [beginSend, fail, beginSend, finish 0 .ackLost, beginSend, finish 0 .success]
    let final := run oneSlot all
    let bytes := run { oneSlot with egress := .bytes } all
    a.copies 0 = 0 ∧ (a.pending 0).map (·.carrier.copies) = some 1 ∧
    a.activeSlot 0 = none ∧ b.activeSlot 0 = some (4, 0, 0) ∧ b.copies 0 = 1 ∧
    c.activeSlot 0 = none ∧ c.copies 0 = 1 ∧ d.activeSlot 0 = some (4, 0, 1) ∧
    d.copies 0 = 2 ∧ e.activeSlot 0 = none ∧ e.copies 0 = 2 ∧
    final.tx 0 = [⟨some (4, 0, 0), 1⟩, ⟨some (4, 0, 1), 1⟩, ⟨some (4, 0, 2), 1⟩] ∧
    final.copies 0 = 3 ∧ final.activeSlot 0 = none ∧ final.physical = [0, 0] ∧
    bytes.tx 0 = [⟨none, 0⟩, ⟨none, 0⟩, ⟨none, 0⟩] ∧ bytes.copies 0 = 0 := by decide

/-- Zero retries still permits the deferred first attempt. No sampled time failure or
earlier gate closure can start it. A successful late return consumes only that one call. -/
theorem deferred_first_attempt :
    let rt := { oneSlot with retries := 0 }
    let read := readFrame dataFrame .full
    let waiting := run rt [read]
    let refused := run rt [read, { beginSend with wall := none }]
    let gated := run rt [read, close, beginSend]
    let failedOnce := run rt [read, beginSend, fail]
    let late := run rt [read, beginSend, close, { finish 0 .success with wall := some 4 }]
    (waiting.pending 0).map Ticket.fuel = some 1 ∧ waiting.tx 0 = [] ∧
    refused.tx 0 = [] ∧ causeAndCode refused = some (.clock, some .internal) ∧
    gated.tx 0 = [] ∧ causeAndCode gated = some (.gated, some .unavailable) ∧
    failedOnce.pending 0 = none ∧ failedOnce.owners = [] ∧ failedOnce.copies 0 = 1 ∧
    causeAndCode failedOnce = some (.failed .unavailable, some .unavailable) ∧
    late.journal 0 = some (.forwarded (transfer rt dataFrame)) ∧
    late.copies 0 = 1 ∧ late.physical = [0] ∧ late.attemptsLog = [] ∧
    counter late .gated = 0 ∧
    counter late .expired = 0 ∧ rpc (late.journal 0) = none := by decide

#guard (stopped .ackLost).attemptsLog == [1]
#guard (run { oneSlot with overflow := .oldest }
  [take, beginSend, fail, beginSend, readFrame contender .full]).owners == [0]
#guard (run { oneSlot with slots := 0 } [take, beginSend, fail]).owners == []
#guard (run oneSlot [readFrame dataFrame, beginSend, beginSend, fail, fail]).copies 0 == 1

/-! ## Projection and generation controls -/

private def monitored : Route := { r with monitors := [7, 7] }
private def trip (m : Nat) : Input := { event := .close (.tripped m 7) }

private def seededGate : State :=
  { gate := some (.tripped 0 7)
    causes := fun _ => ⟨true, 0xfffffffe, false⟩ }

private def gateRound (s : State) : State :=
  [close, trip 0, trip 1].foldl (applyInput monitored) s

private def expectedReport (c : Tally) : GateReport :=
  ⟨some (.tripped 0 7), [(.disabled, c), (.tripped 0 7, c), (.tripped 1 7, c)]⟩

/-- RG16 checks each record at M, M+1 and M+2, including two monitors with one condition.
The mode and route projections retain the original trip through later operator disables. -/
theorem gate_record_limits :
    let a := gateRound seededGate
    let b := gateRound a
    let c := gateRound b
    let exactM := expectedReport ⟨true, 0xffffffff, false⟩
    let lower := expectedReport ⟨true, 0xffffffff, true⟩
    routeReport monitored a = exactM ∧ modeReport monitored a = (4, exactM) ∧
    routeReport monitored b = lower ∧ modeReport monitored b = (4, lower) ∧
    routeReport monitored c = lower ∧ modeReport monitored c = (4, lower) ∧
    counter c .gated = 0 := by decide

/-- Undeclared indices and wrong conditions cannot close a gate. Later legitimate trips are
counted per monitor without relabeling an earlier operator action. -/
theorem monitor_separation :
    let bad := run monitored [trip 2, { event := .close (.tripped 1 9) }]
    let s := run monitored [close, trip 0, trip 0, trip 1]
    bad.gate = none ∧ (bad.causes (.tripped 1 9)).present = false ∧
    routeReport monitored s =
      ⟨some .disabled, [(.disabled, ⟨true, 1, false⟩),
        (.tripped 0 7, ⟨true, 2, false⟩), (.tripped 1 7, ⟨true, 1, false⟩)]⟩ ∧
    counter s .gated = 0 := by decide

private def foreignMsg : Frame := { f with source := { src with host := "c" } }
private def foreignStep (s : Streamer) : Streamer :=
  ingest s foreignMsg .available (some 0) .worker {}

private def firstReply (s : Streamer) : Option ErrorReply :=
  match s.unreservedLog.head?.bind UnreservedEvent.generation with
  | some (.generated a) => some a
  | _ => none

/-- Global reporting saturates at the same 32-bit bound. The allocation ordinal still
advances, so no generated reply key repeats even after an unsent event at saturation. -/
theorem global_report_limits :
    let m := 0xffffffff
    let seed : Streamer := ⟨[(r, {})], m - 1, m - 1, []⟩
    let a := foreignStep seed
    let b := foreignStep a
    let c := foreignStep b
    a.unreservedReport = ⟨true, 0xffffffff, false⟩ ∧
    b.unreservedReport = ⟨true, 0xffffffff, true⟩ ∧
    c.unreservedReport = b.unreservedReport ∧ c.unsentRpc = 0xffffffff ∧
    c.unreservedOrdinal = m + 2 ∧ c.unreservedLog =
      [unreservedEvent (m - 1) foreignMsg {}, unreservedEvent m foreignMsg {},
       unreservedEvent (m + 1) foreignMsg {}] ∧
    c.unreservedLog.map (fun e => match e.generation with
      | some (.generated a) => some a.fresh
      | _ => none) =
      [some (.unreserved (m - 1)), some (.unreserved m), some (.unreserved (m + 1))] ∧
    c.routes.head?.map (fun p => counter p.2 .unreserved) = some 0 := by decide

/-- P28/P57. Same issuer, different requests, both ordinals zero. The failed reverse path
still consumes a distinct key and selects Internal for an isolated unreserved source. -/
theorem route_zero_distinct :
    let rt := { r with id := 0 }
    let u := foreignStep { routes := [(rt, {})] }
    let v := ingest u contender .available (some 4) .worker {}
    let a := firstReply v
    let b := v.routes.head?.bind (fun x => match x.2.journal 0 with
      | some (.discarded d) => d.rpc.bind Report.generated
      | _ => none)
    envelope foreignMsg ∧ envelope contender ∧
    a.map ErrorReply.reqid ≠ b.map ErrorReply.reqid ∧
    a.map ErrorReply.fresh = some (.unreserved 0) ∧
    b.map ErrorReply.fresh = some (.reserved 0 0) ∧
    a.map ErrorReply.status = some .internal ∧ b.map ErrorReply.status = some .deadlineExceeded ∧
    v.unreserved = 1 ∧ v.unsentRpc = 1 ∧ v.unreservedLog.map (·.transportCalls) = [0] ∧
    code (.failed .unavailable) = .unavailable ∧ code (.failed .invalidArgument) = .invalidArgument
    := by decide

#guard (activate [r, { r with source := foreignMsg.source }]).isNone
#guard (activate [r, { r with id := 0, source := foreignMsg.source }]).isSome
#guard (ingest { routes := [(r, {}), (r, {})] }
  f .available (some 4) .worker {}).routes.map (·.2.next) == [0, 0]

/-- MD1. A covered layout change breaks reuse even though all four byte flags pass.
Declined reuse requires conversion (`req~up-streamer-carrier-metadata-fallback-convert~1`).
With no converter, eligible bytes may be reused without the stale claim
(`req~up-streamer-carrier-metadata-egress-row~1`, MD1,
up-l2/streamer/egress-metadata-and-invariants.adoc:376). -/
theorem declined_reuse_converts :
    let sem : MetadataSemantics :=
      ⟨fun _ bs => some (bs, 0), fun a _ b _ => a != b⟩
    let rt := { r with outputLayout := 1, semantics := sem }
    let input :=
      { dataFrame with
        meaning := [1], claimed := true,
        metadata := { raw := [1], conversion := some [1] } }
    let changed := { input with metadata := { input.metadata with update := true } }
    let raw := { input with metadata := { input.metadata with conversion := none } }
    let miss := { input with meaning := [3] }
    let plan := transfer rt input
    let s := run rt [readFrame input, beginSend, fail, beginSend, finish 0 .success]
    input.metadata.reusable ∧ reuseSound sem rt input = false ∧
    conversionSound sem rt input [1] ∧ limits rt input = none ∧
    plan.converted ∧ plan.rebuilt ∧ plan.claimed = false ∧ plan.metadata = [1] ∧
    faithful rt input plan ∧ witnessed plan ∧
    faithful rt input { plan with converted := false } = false ∧
    faithful rt input { plan with claimed := true } = false ∧
    limits rt changed = none ∧ (transfer rt changed).claimed = false ∧
    limits rt raw = none ∧ (transfer rt raw).converted = false ∧
    (transfer rt raw).rebuilt ∧ (transfer rt raw).claimed = false ∧
    limits rt miss = some .metadata ∧
    s.journal 0 = some (.forwarded plan) ∧ s.copies 0 = 2 ∧ counter s .metadata = 0 := by decide

#guard (run monitored [trip 1]).gate == some (.tripped 1 7)
#guard ((foreignStep { routes := [] }).unreservedReport).count == 1

/-- Neither metadata path can introduce a dispatcher-only authorization refusal into Streamer
admission (`req~up-streamer-discard-only-listed~2`). -/
theorem no_route_policy (sem : MetadataSemantics) (r : Route) (f : Frame) :
    limitsUnder sem r f ≠ some .routeUnauthorized := by
  unfold limitsUnder checkPayload
  repeat' first | split | contradiction
  all_goals simp <;> split <;> simp

/-- The capacity-only cause never increments the overflow bucket, for any failure detail. -/
theorem capacity_code (reason : UCode) :
    code (.retentionFull reason) = .resourceExhausted ∧
    bucket (.retentionFull reason) = bucket (.failed reason) ∧
    bucket (.retentionFull reason) ≠ bucket .full := by
  simp [code, bucket]

#guard lossAt (stopped (.failure .unavailable) { oneSlot with transient := [] }) 1 ==
  some (.failed .unavailable, some .unavailable)
#guard code (.failed .deadlineExceeded) == .internal && code .expired == .deadlineExceeded
#guard code .unreserved == .internal && code (.encoding 0) == .permissionDenied
#guard let sem : MetadataSemantics := ⟨fun _ b => some (b, 0), fun _ _ _ _ => false⟩
  let rt := { r with semantics := sem }
  let msg := { f with metadata := { raw := [2], conversion := some [1] }, meaning := [1] }
  limits rt msg == none && (transfer rt msg).converted && (transfer rt msg).metadata == [1]


/-! ## Native frame capacity and refusal order -/

/-- A reserved native frame that needs more envelope fields than the egress offers is refused as
`.envelope` (`req~up-streamer-frame-checked-envelope~1`). -/
theorem limits_native_envelope (r : Route) (f : Frame) (n e i st : Nat)
    (hp : f.payload = .native n e i st) (hs : f.source = r.source)
    (hw : width f + 1 > r.envelopeSlots) : limits r f = some .envelope := by
  simp [limits, headerWidth, hp, hs, hw]

/-- Within the envelope, `limits` is the held `limitsUnder` decision. -/
theorem limits_eq_under (r : Route) (f : Frame) (hw : headerWidth f ≤ r.envelopeSlots) :
    limits r f = limitsUnder r.semantics r f := by
  simp [limits, Nat.not_lt.mpr hw]

/-- Without a native payload the envelope width is the held `width`. -/
theorem headerWidth_not_native (f : Frame) (hp : ∀ n e i st, f.payload ≠ .native n e i st) :
    headerWidth f = width f := by
  cases h : f.payload with
  | native n e i st => exact absurd h (hp n e i st)
  | _ => simp [headerWidth, h]

/-- Checked activation refuses two routes reserving one source address. -/
theorem activateChecked_dup (routes : List Route) (h : ¬ (routes.map Route.source).Nodup) :
    activateChecked routes = none := by
  simp [activateChecked, h]

/-- Checked activation is the held `activate` on distinct source addresses. -/
theorem activateChecked_spec (routes : List Route) (st : Streamer)
    (ok : activateChecked routes = some st) :
    (routes.map Route.source).Nodup ∧ activate routes = some st := by
  unfold activateChecked at ok
  split at ok
  · split at ok
    · exact ⟨by assumption, ok⟩
    · cases ok
  · cases ok

private theorem filter_source_le_one (routes : List Route) (x : Uri)
    (nd : (routes.map Route.source).Nodup) :
    (routes.filter (fun r => x == r.source)).length ≤ 1 := by
  induction routes with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
    by_cases hx : (x == r.source) = true
    · have none : rs.filter (fun r => x == r.source) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hyx
        have : y.source = r.source := by
          simp only [beq_iff_eq] at hx hyx; rw [← hyx, hx]
        exact nd.1 ⟨y, hy, this⟩
      simp [hx, none]
    · simp only [List.filter_cons, hx]
      simpa using ih nd.2

/-- After checked activation at most one route reserves any frame, so `ingest` admits and
accounts each frame on one route only (`req~up-streamer-config-invalid-refused~1`). -/
theorem activateChecked_single_reserver (routes : List Route) (st : Streamer)
    (ok : activateChecked routes = some st) (f : Frame) :
    (st.routes.filter (fun x => reserves x.1 f)).length ≤ 1 := by
  obtain ⟨nd, act⟩ := activateChecked_spec routes st ok
  unfold activate at act
  split at act
  · cases act
    rw [List.filter_map, List.length_map]
    exact filter_source_le_one routes f.source nd
  · cases act

/-- With no retained room the post-failure decision never retains,
whatever the overflow policy. The sealed text ends retry when the retained budget is full and
counts it as a send failure answered `ResourceExhausted`; the overflow policy applies only to a
frame that finds no egress capacity at admission (`req~up-streamer-overflow-policy~1`). -/
theorem postFailure_full_never_retains (r : Route) (closed : Bool) (t : Ticket)
    (w : Option Nat) (status : UCode) : postFailure r closed t w status false ≠ .retain := by
  unfold postFailure failed
  split
  · simp
  · split
    · simp
    · split
      · split <;> simp_all
      · simp

namespace HammerFixA1

private def src : Uri := ⟨"ecua", 1, 1, 1, 0x8000⟩
private def ident : Id := ⟨0x0190000000007001, 0x8000000000000001⟩
private def route1 : Route :=
  { id := 1, source := src, ingress := .slot, egress := .slot, names := [7], envelopeSlots := 5 }
private def route2 : Route := { route1 with id := 2 }
private def serFrame : Frame :=
  { id := ident, kind := .publish, source := src, payload := .serialized 0 [0x01] }
private def natFrame : Frame :=
  { id := ident, kind := .publish, source := src, payload := .native 7 4 4 0x1000 }

/-- The native frame needs as many
envelope fields as the serialized one and is refused the same way, and duplicate source
reservations are refused at checked activation. -/
theorem h2_09_envelope_and_activation_regression :
    headerWidth serFrame = 6 ∧ headerWidth natFrame = 6 ∧
    limits route1 serFrame = some .envelope ∧ limits route1 natFrame = some .envelope ∧
    limits { route1 with envelopeSlots := 6 } natFrame = none ∧
    (activateChecked [route1, route2]).isNone = true ∧
    (activateChecked [route1]).isSome = true := by
  decide

end HammerFixA1

/-! ## Separated ingress and egress storage, full native identity -/

/-- (`B3`) The forwarding admission refuses a native frame on a route with a byte-only leg on
either side: a byte-only binding is not native storage evidence. -/
theorem checkPayload_byte_only_refused (r : Route) (n size initialized storage : Nat)
    (bytes : r.ingress = .bytes ∨ r.egress = .bytes) :
    checkPayload r (.native n size initialized storage) = some .native := by
  have none_ : r.legs = none := by
    unfold Route.legs
    rcases bytes with h | h <;> rw [h] <;> simp [Binding.storage]
  simp [checkPayload, none_]

/-- (`B3`) A native frame admitted by the forwarding admission has native storage evidence on
both legs. -/
theorem checkPayload_native_storage (r : Route) (n size initialized storage : Nat)
    (ok : checkPayload r (.native n size initialized storage) = none) :
    ∃ legs, r.legs = some legs := by
  simp only [checkPayload] at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact Option.isSome_iff_exists.mp h.1.2
  · cases ok

/-- (`B3`) On a slot-or-bytes route, native storage evidence on both legs is exactly the slot to
slot rule: the storage-aware forwarding admission keeps every legacy decision. -/
theorem legs_isSome_legacy (r : Route) (ing : r.ingress ≠ .owned) (egr : r.egress ≠ .owned) :
    r.legs.isSome = (r.ingress == .slot && r.egress == .slot) := by
  unfold Route.legs
  cases hi : r.ingress <;> cases he : r.egress <;> simp_all [Binding.storage]

/-- (`B3`) Identity-checked native admission refines the forwarding admission: whatever it admits,
`checkPayload` admits too, so it never admits a route without native storage evidence. -/
theorem checkNative_refines (r : Route) (declared : List NativeIdentity) (i e : NativeIdentity)
    (p : Payload) (ok : checkNative r declared i e p = none) : checkPayload r p = none := by
  cases p with
  | native n size initialized storage =>
    simp only [checkNative] at ok
    cases h : checkPayload r (.native n size initialized storage) with
    | none => rfl
    | some c => rw [h] at ok; cases ok
  | absent | serialized _ _ => exact ok

/-- (`B3`) Identity-checked native admission refuses a byte-only leg on either side. -/
theorem checkNative_byte_only_refused (r : Route) (declared : List NativeIdentity)
    (i e : NativeIdentity) (n size initialized storage : Nat)
    (bytes : r.ingress = .bytes ∨ r.egress = .bytes) :
    checkNative r declared i e (.native n size initialized storage) = some .native := by
  simp [checkNative, checkPayload_byte_only_refused r n size initialized storage bytes]

/-- (`B3`, restated) Native admission does not depend on which kind of native storage either leg
has: any two bindings that evidence native storage (a lending slot or Owned storage) are
admitted alike. Byte-only legs are excluded by `checkNative_byte_only_refused`. -/
theorem checkNative_binding_independent (r : Route) (bi be : Binding)
    (declared : List NativeIdentity) (i e : NativeIdentity) (p : Payload)
    (hi : bi.storage.isSome = true) (he : be.storage.isSome = true)
    (ri : r.ingress.storage.isSome = true) (re : r.egress.storage.isSome = true) :
    checkNative { r with ingress := bi, egress := be } declared i e p =
      checkNative r declared i e p := by
  have same : ({ r with ingress := bi, egress := be } : Route).legs.isSome = r.legs.isSome := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp he
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ri
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp re
    simp [Route.legs, hx, hy, hu, hv]
  cases p <;> simp [checkNative, checkPayload, same]

/-- With the same declared, aligned identity on both legs, native admission
agrees with `checkPayload` for every route, including the legacy slot-to-slot fixture. -/
theorem checkNative_slot_regression (r : Route) (declared : List NativeIdentity)
    (id : NativeIdentity) (n size initialized storage : Nat)
    (name : id.name = n)
    (mem : declared.contains id = true) (aligned : 0 < id.alignment) :
    checkNative r declared id id (.native n size initialized storage) =
      checkPayload r (.native n size initialized storage) := by
  have mem' : id ∈ declared := by simpa using mem
  cases h : checkPayload r (.native n size initialized storage) <;>
    simp [checkNative, h, name, mem', aligned]

/-- No transcoding: a native frame is admitted only with one declared identity, equal on both
legs and naming the frame's representation. -/
theorem checkNative_no_transcoding (r : Route) (declared : List NativeIdentity)
    (i e : NativeIdentity) (n size initialized storage : Nat)
    (ok : checkNative r declared i e (.native n size initialized storage) = none) :
    i = e ∧ i.name = n ∧ declared.contains i = true := by
  simp only [checkNative] at ok
  cases h : checkPayload r (.native n size initialized storage) with
  | some c => rw [h] at ok; cases ok
  | none =>
    rw [h] at ok
    simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at ok
    split at ok
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1.1.2, hc.1.1.1, hc.1.2⟩
    · cases ok

/-- Every pairing of ingress and egress storage costs exactly one payload copy per submit
attempt: the Streamer copies into a lending egress slot, the binding copies toward an owned
egress. -/
theorem nativeLegs_one_copy (legs : NativeLegs) :
    legs.streamerCopies + legs.bindingCopies = 1 := by
  cases legs with
  | mk i e => cases e <;> rfl

/-- (`B3`, restated) A binding evidences native storage exactly for a lending slot and for Owned
storage. -/
theorem binding_storage (b : Binding) :
    Binding.storage b =
      (if b = .slot then some .zeroCopySlot
       else if b = .owned then some .ownedPrivate else none) := by
  cases b <;> rfl

/-- (`B3`, transfer path) The planned Streamer copies of a native carrier on a route with native
storage are exactly the copies its egress storage assigns to the Streamer; the Streamer's
executed attempt makes the same number. -/
theorem transfer_copies_legs (r : Route) (f : Frame) (legs : NativeLegs)
    (hl : r.legs = some legs) (present : f.payload ≠ .absent) (i n : Nat) :
    (transfer r f).copies = legs.streamerCopies ∧
      (attempt r i f n).copies = legs.streamerCopies := by
  have hp : (f.payload == .absent) = false := by simpa using present
  unfold Route.legs at hl
  cases heg : r.egress <;> cases hig : r.ingress <;>
    simp only [heg, hig, Binding.storage, Option.some.injEq, reduceCtorEq] at hl <;>
    subst hl <;>
    simp [transfer, transferUnder, attempt, heg, hp, present, NativeLegs.streamerCopies]

/-- (`B3`) The identity-checked forwarding admission agrees with `refusal` on every frame that
carries no native payload. -/
theorem refusalNative_non_native (r : Route) (declared : List NativeIdentity)
    (i e : NativeIdentity) (closed : Bool) (wall : Option Nat) (f : Frame)
    (plain : ∀ n size initialized storage, f.payload ≠ .native n size initialized storage) :
    refusalNative r declared i e closed wall f = refusal r closed wall f := by
  have same : checkNative r declared i e f.payload = checkPayload r f.payload := by
    cases h : f.payload with
    | native n size initialized storage => exact absurd h (plain n size initialized storage)
    | absent | serialized _ _ => rfl
  simp [refusalNative, refusal, limitsNative, limits, limitsNativeUnder, limitsUnder, same]

/-- (`B3`) The identity-checked static admission keeps the `limitsUnder` precedence: a foreign
source is `.unreserved`, then an unrepresentable envelope is `.envelope`, then metadata without a
sound reuse or conversion is `.metadata`, then the native decision, then payload size
(`.payload`) and token length (`.token`). -/
theorem limitsNativeUnder_precedence (sem : MetadataSemantics) (r : Route)
    (declared : List NativeIdentity) (i e : NativeIdentity) (f : Frame) :
    ((f.source != r.source) = true →
      limitsNativeUnder sem r declared i e f = some .unreserved) ∧
    ((f.source != r.source) = false → (!envelope f || width f > r.envelopeSlots) = true →
      limitsNativeUnder sem r declared i e f = some .envelope) ∧
    ((f.source != r.source) = false → (!envelope f || width f > r.envelopeSlots) = false →
      metadataOK sem r f = false → limitsNativeUnder sem r declared i e f = some .metadata) ∧
    ((f.source != r.source) = false → (!envelope f || width f > r.envelopeSlots) = false →
      metadataOK sem r f = true → checkNative r declared i e f.payload = none →
      f.payload.size > r.maxPayload → limitsNativeUnder sem r declared i e f = some .payload) ∧
    ((f.source != r.source) = false → (!envelope f || width f > r.envelopeSlots) = false →
      metadataOK sem r f = true → checkNative r declared i e f.payload = none →
      f.payload.size ≤ r.maxPayload → (f.token.getD []).length > r.maxToken →
      limitsNativeUnder sem r declared i e f = some .token) := by
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 h5 => ?_,
    fun h1 h2 h3 h4 h5 h6 => ?_⟩ <;>
    simp_all [limitsNativeUnder, Nat.not_lt.mpr]

/-- (`B3`) The identity-checked forwarding admission refuses a native frame whose route has a
byte-only leg with `.native`, after the reservation, envelope and metadata checks. -/
theorem limitsNative_byte_only_refused (r : Route) (declared : List NativeIdentity)
    (i e : NativeIdentity) (f : Frame) (n size initialized storage : Nat)
    (native : f.payload = .native n size initialized storage)
    (bytes : r.ingress = .bytes ∨ r.egress = .bytes)
    (reserved : f.source = r.source) (fits : (!envelope f || width f > r.envelopeSlots) = false)
    (narrow : headerWidth f ≤ r.envelopeSlots) (metaOK : metadataOK r.semantics r f = true) :
    limitsNative r declared i e f = some .native := by
  have refused := checkNative_byte_only_refused r declared i e n size initialized storage bytes
  have wideFalse : ¬ headerWidth f > r.envelopeSlots := Nat.not_lt.mpr narrow
  simp [limitsNative, limitsNativeUnder, reserved, wideFalse, fits, metaOK, native, refused]

/-- The checked `limitsNative` keeps the native-width `.envelope` refusal of
`limits`: a reserved frame whose header is wider than the route's envelope is refused as
`.envelope` before any storage or identity check, whatever the legs and identities. -/
theorem limitsNative_wide_envelope (r : Route) (declared : List NativeIdentity)
    (i e : NativeIdentity) (f : Frame) (reserved : f.source = r.source)
    (wide : headerWidth f > r.envelopeSlots) :
    limitsNative r declared i e f = some .envelope := by
  simp [limitsNative, reserved, wide]

/-- (`B3`) The identity-checked forwarding admission keeps the `refusal` precedence: expiry, then
the unreadable clock (both from `expiry`), then the closed gate (`.gated`), then the checked
static limits. -/
theorem refusalNative_precedence (r : Route) (declared : List NativeIdentity)
    (i e : NativeIdentity) (closed : Bool) (wall : Option Nat) (f : Frame) :
    (∀ why, expiry f wall = some why → refusalNative r declared i e closed wall f = some why) ∧
    (expiry f wall = none → closed = true →
      refusalNative r declared i e closed wall f = some .gated) ∧
    (expiry f wall = none → closed = false →
      refusalNative r declared i e closed wall f = limitsNative r declared i e f) := by
  refine ⟨fun why h => by simp [refusalNative, h], fun h c => by simp [refusalNative, h, c],
    fun h c => by simp [refusalNative, h, c]⟩

/-- (`B3`) The identity-checked static admission refines `limitsUnder`. -/
theorem limitsNativeUnder_refines (sem : MetadataSemantics) (r : Route)
    (declared : List NativeIdentity) (i e : NativeIdentity) (f : Frame)
    (ok : limitsNativeUnder sem r declared i e f = none) : limitsUnder sem r f = none := by
  unfold limitsNativeUnder at ok
  unfold limitsUnder
  split at ok
  · cases ok
  · rename_i h1
    rw [ite_eq_right h1]
    split at ok
    · cases ok
    · rename_i h2
      rw [ite_eq_right h2]
      split at ok
      · cases ok
      · rename_i h3
        rw [ite_eq_right h3]
        cases hc : checkNative r declared i e f.payload with
        | some c => rw [hc] at ok; cases ok
        | none =>
          rw [checkNative_refines r declared i e f.payload hc]
          rw [hc] at ok
          exact ok

/-- (`B3`) The identity-checked forwarding admission refines `refusal`: whatever it admits,
`refusal` admits too. -/
theorem refusalNative_refines (r : Route) (declared : List NativeIdentity)
    (i e : NativeIdentity) (closed : Bool) (wall : Option Nat) (f : Frame)
    (ok : refusalNative r declared i e closed wall f = none) : refusal r closed wall f = none := by
  unfold refusalNative at ok
  unfold refusal
  cases hx : expiry f wall with
  | some why => rw [hx] at ok; cases ok
  | none =>
    rw [hx] at ok
    cases closed with
    | true => cases ok
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ok ⊢
      unfold limitsNative at ok
      unfold limits
      split at ok
      · cases ok
      · rename_i h
        rw [ite_eq_right h]
        exact limitsNativeUnder_refines _ r declared i e f ok

namespace W0DCarrier

private def src : Uri := ⟨"ecua", 1, 1, 1, 0x8000⟩
private def ident : Id := ⟨0x0190000000007001, 0x8000000000000001⟩
private def route1 : Route :=
  { id := 1, source := src, ingress := .slot, egress := .slot, names := [7], envelopeSlots := 6 }
private def natPayload : Payload := .native 7 4 4 0x1000
private def natId : NativeIdentity := ⟨7, 0x0011, 8⟩
private def natFrame : Frame :=
  { id := ident, kind := .publish, source := src, payload := natPayload }
private def ownedIn : Route := { route1 with ingress := .owned }
private def ownedOut : Route := { route1 with egress := .owned }
private def bytesIn : Route := { route1 with ingress := .bytes }
private def forward (r : Route) : State :=
  run r [{ event := .receiveFrame (.message natFrame) .available .worker },
    { event := .start 0 }, { event := .finish 0 .success }]

/-- (`B3`, restated) Owned + Native regression with a real Owned witness: an Owned ingress (or
egress) leg evidences owned private storage and is admitted with the full identity on both legs,
by `checkNative` and by the forwarding admission itself, while a byte-only leg stays refused; a
transcoding attempt (another encoding on egress) and an undeclared identity are refused. -/
theorem owned_native_regression :
    ownedIn.legs = some ⟨.ownedPrivate, .zeroCopySlot⟩ ∧
    ownedOut.legs = some ⟨.zeroCopySlot, .ownedPrivate⟩ ∧ bytesIn.legs = none ∧
    checkPayload ownedIn natPayload = none ∧ checkPayload route1 natPayload = none ∧
    checkPayload bytesIn natPayload = some .native ∧
    checkNative ownedIn [natId] natId natId natPayload = none ∧
    checkNative ownedOut [natId] natId natId natPayload = none ∧
    checkNative bytesIn [natId] natId natId natPayload = some .native ∧
    checkNative route1 [natId] natId { natId with encoding := 0x0012 } natPayload =
      some .native ∧
    checkNative route1 [] natId natId natPayload = some .native := by
  decide

/-- (`B3`, full receive and transfer path) Through the Streamer's own receive, submit and
successful return: an Owned-to-slot route forwards the native frame with one Streamer copy into
the egress loan; a slot-to-Owned route forwards it with no Streamer copy (the Owned egress
binding copies once); a byte-only ingress is refused at receive as `.native` and never
forwarded. The identity-checked admission agrees. -/
theorem owned_native_forwarding_path :
    refusalNative ownedIn [natId] natId natId false (some 0) natFrame = none ∧
    refusalNative ownedOut [natId] natId natId false (some 0) natFrame = none ∧
    refusalNative bytesIn [natId] natId natId false (some 0) natFrame = some .native ∧
    ((forward ownedIn).journal 0).any (fun x => match x with
      | .forwarded c => c.copies == 1 | _ => false) = true ∧
    (forward ownedIn).copies 0 = 1 ∧
    ((forward ownedOut).journal 0).any (fun x => match x with
      | .forwarded c => c.copies == 0 | _ => false) = true ∧
    (forward ownedOut).copies 0 = 0 ∧
    ((forward bytesIn).journal 0).any (fun x => match x with
      | .discarded l => l.cause == .native | _ => false) = true := by
  decide +kernel

end W0DCarrier

/-! ## Wildcard-source refusal -/

/-- Checked activation refuses any route whose source is not concrete (a wildcard source). -/
theorem activateChecked_wildcard (routes : List Route) (r : Route) (mem : r ∈ routes)
    (wild : r.source.concrete = false) : activateChecked routes = none := by
  have hall : routes.all (fun r => r.source.concrete) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [List.all_eq_true] at h
    simp [h r mem] at wild
  simp [activateChecked, hall]

/-- Every route of a checked activation reserves a concrete source. -/
theorem activateChecked_concrete (routes : List Route) (st : Streamer)
    (ok : activateChecked routes = some st) : ∀ r ∈ routes, r.source.concrete = true := by
  intro r mem
  cases h : r.source.concrete with
  | true => rfl
  | false => rw [activateChecked_wildcard routes r mem h] at ok; cases ok

/-! ## Publish-only grouped `1 → K` fan-out -/

/-- A grouped activation reserves every source once, with concrete sources only, and activates
its single routes through `activateChecked`. -/
theorem activateGrouped_spec (singles : List Route) (groups : List FanoutGroup)
    (p : Streamer × List Grouped) (ok : activateGrouped singles groups = some p) :
    (singles.map Route.source ++ groups.map FanoutGroup.source).Nodup ∧
      groups.all (fun g => g.source.concrete) = true ∧
      groups.all FanoutGroup.wellFormed = true ∧ activateChecked singles = some p.1 := by
  unfold activateGrouped at ok
  dsimp only at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h.1.1.1, h.2, h.1.2, hst⟩
  · cases ok

/-- A frame of another message type is refused at the group: no child sees it and no ingress
reservation is taken. -/
theorem ingestGrouped_non_publish (gs : Grouped) (f : Frame) (cap : Nat → Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse)
    (src : f.source = gs.group.source) (kind : f.kind ≠ .publish) :
    let g := ingestGrouped gs f cap wall who rev
    g.states = gs.states ∧ g.reservations = gs.reservations ∧ g.refused = gs.refused + 1 := by
  have hk : (f.kind != .publish) = true := by
    revert kind
    cases f.kind <;> decide
  simp only [ingestGrouped, src, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hk]
  exact ⟨trivial, trivial, trivial⟩

/-! ### Child-local events never take -/

private theorem settle_keeps_next (s : State) (i : Nat) (x : Final) :
    (settle s i x).next = s.next := by
  unfold settle
  split <;> rfl

private theorem account_keeps_next (r : Route) (s : State) (i : Nat) (input : Option Frame)
    (why : Cause) (who : CounterOwner) (rev : Reverse) (d : Option FailureDetail) :
    (account r s i input why who rev d).next = s.next := by
  unfold account
  split
  · rfl
  · exact settle_keeps_next ..

private theorem drop_keeps_next (r : Route) (s : State) (i : Nat) (why : Cause) (rev : Reverse)
    (d : Option FailureDetail) : (drop r s i why rev d).next = s.next := by
  unfold drop
  split
  · rfl
  · exact account_keeps_next ..

private theorem park_keeps_next (r : Route) (s : State) (i : Nat) (t : Ticket)
    (w : Option Nat) (rev : Reverse) : (park r s i t w rev).next = s.next := by
  unfold park
  split
  · rfl
  · split
    · dsimp only
      split
      · exact drop_keeps_next ..
      · exact (account_keeps_next ..).trans (drop_keeps_next ..)
    · exact account_keeps_next ..

private theorem onFailure_keeps_next (r : Route) (s : State) (i : Nat) (t : Ticket)
    (w : Option Nat) (c : UCode) (rev : Reverse) : (onFailure r s i t w c rev).next = s.next := by
  unfold onFailure
  dsimp only
  split
  · exact drop_keeps_next ..
  · exact park_keeps_next ..

private theorem returned_keeps_next (r : Route) (s : State) (i : Nat) (t : Ticket)
    (w : Option Nat) (a : Return) (rev : Reverse) : (returned r s i t w a rev).next = s.next := by
  unfold returned
  dsimp only
  split
  · rfl
  · cases a with
    | success =>
      dsimp only
      split
      · exact settle_keeps_next ..
      · exact drop_keeps_next ..
    | failure => exact onFailure_keeps_next ..
    | ackLost => exact onFailure_keeps_next ..

/-- A non-ingress route event (gate, start, return, drain, release or reverse
completion) never takes: the admission ordinal is unchanged. -/
theorem step_next_of_not_ingress (r : Route) (s : State) (w : Option Nat) (v : Reverse)
    (e : Event) (h : e.ingress = false) : (step r s w v e).next = s.next := by
  cases e with
  | receiveFrame => simp [Event.ingress] at h
  | close c =>
    simp only [step]
    split <;> rfl
  | start i =>
    simp only [step]
    cases s.pending i with
    | none => rfl
    | some t =>
      simp only [Option.elim, submit]
      split
      · rfl
      · split
        · exact drop_keeps_next ..
        · rfl
  | finish i a =>
    simp only [step]
    cases s.pending i with
    | none => rfl
    | some t => exact returned_keeps_next ..
  | drain i =>
    simp only [step, sweep]
    split
    · rfl
    · split
      · rfl
      · split
        · exact drop_keeps_next ..
        · split
          · exact drop_keeps_next ..
          · rfl
  | release i | reverseDone i =>
    simp only [step]
    split <;> rfl

/-- One route ingress takes at most one admission ordinal. -/
theorem receiveFrame_next_le (r : Route) (s : State) (x : Ingress) (cap : Capacity)
    (w : Option Nat) (who : CounterOwner) (v : Reverse) :
    (receiveFrame r s x cap w who v).next ≤ s.next + 1 := by
  unfold receiveFrame
  split
  · omega
  · unfold receiveCore
    split
    · exact Nat.le_succ _
    · split
      · exact Nat.le_of_eq (account_keeps_next ..)
      · split
        · exact Nat.le_of_eq (account_keeps_next ..)
        · dsimp only
          split
          · exact Nat.le_of_eq (park_keeps_next ..)
          · exact Nat.le_refl _

/-! ### Evidence-checked release and reconciliation -/

/-- Every child take listed by a live reservation. -/
def Grouped.listed (gs : Grouped) : List (Nat × Nat) := gs.reservations.flatMap Reservation.pending

/-- Releasing never touches the child route states. -/
theorem release_states (gs : Grouped) (sel : Nat → Nat × Nat → Bool) :
    (gs.release sel).states = gs.states := rfl

/-- Each reservation left by a release is a nonempty, ordinal-preserving restriction of a live
reservation to the takes the release did not select with terminal evidence. -/
theorem release_mem (gs : Grouped) (sel : Nat → Nat × Nat → Bool) (r' : Reservation)
    (mem : r' ∈ (gs.release sel).reservations) :
    ∃ r ∈ gs.reservations, r'.ordinal = r.ordinal ∧ r'.pending ≠ [] ∧
      ∀ p, p ∈ r'.pending ↔
        p ∈ r.pending ∧ !(sel r.ordinal p && childClosed gs p.1 p.2) = true := by
  simp only [Grouped.release, List.mem_filter, List.mem_map] at mem
  obtain ⟨⟨r, hr, rfl⟩, ne⟩ := mem
  refine ⟨r, hr, rfl, ?_, fun p => List.mem_filter⟩
  intro e
  rw [e] at ne
  cases ne

/-- Releasing keeps every take that the release does not select with terminal evidence, in a
reservation of the same ordinal. -/
theorem release_keeps (gs : Grouped) (sel : Nat → Nat × Nat → Bool) (r : Reservation)
    (mem : r ∈ gs.reservations) (p : Nat × Nat) (hp : p ∈ r.pending)
    (kept : !(sel r.ordinal p && childClosed gs p.1 p.2) = true) :
    ∃ r' ∈ (gs.release sel).reservations, r'.ordinal = r.ordinal ∧ p ∈ r'.pending := by
  let r' : Reservation :=
    { r with pending := r.pending.filter fun q => !(sel r.ordinal q && childClosed gs q.1 q.2) }
  have hf : p ∈ r'.pending := List.mem_filter.mpr ⟨hp, kept⟩
  refine ⟨r', ?_, rfl, hf⟩
  simp only [Grouped.release, List.mem_filter, List.mem_map]
  refine ⟨⟨r, mem, rfl⟩, ?_⟩
  show (!r'.pending.isEmpty) = true
  cases h : r'.pending with
  | nil => rw [h] at hf; cases hf
  | cons _ _ => rfl

/-- (evidence-checked release) Whatever its selection, a release never removes an open
take: a take without terminal evidence in its child's own journal keeps its reservation under the
same group ordinal. -/
theorem release_never_releases_open (gs : Grouped) (sel : Nat → Nat × Nat → Bool)
    (r : Reservation) (mem : r ∈ gs.reservations) (p : Nat × Nat) (hp : p ∈ r.pending)
    (open_ : childClosed gs p.1 p.2 = false) :
    ∃ r' ∈ (gs.release sel).reservations, r'.ordinal = r.ordinal ∧ p ∈ r'.pending :=
  release_keeps gs sel r mem p hp (by simp [open_])

/-- A released listing only drops takes. -/
theorem release_listed (gs : Grouped) (sel : Nat → Nat × Nat → Bool) (p : Nat × Nat)
    (h : p ∈ (gs.release sel).listed) :
    ∃ r ∈ gs.reservations, p ∈ r.pending ∧ !(sel r.ordinal p && childClosed gs p.1 p.2) = true := by
  obtain ⟨r', hr', hp⟩ := List.mem_flatMap.mp h
  obtain ⟨r, hr, -, -, iff⟩ := release_mem gs sel r' hr'
  exact ⟨r, hr, (iff p).mp hp⟩

private theorem count_release (rs : List Reservation) (keep : Nat → Nat × Nat → Bool)
    (p : Nat × Nat) (kp : ∀ o, keep o p = true) :
    (((rs.map fun r =>
        ({ r with pending := r.pending.filter (keep r.ordinal) } : Reservation)).filter
      fun r => !r.pending.isEmpty).flatMap Reservation.pending).count p =
      (rs.flatMap Reservation.pending).count p := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.filter_cons, List.flatMap_cons, List.count_append]
    split
    · rw [List.flatMap_cons, List.count_append, ih, List.count_filter (kp r.ordinal)]
    · rename_i h
      rw [ih]
      cases e : r.pending.filter (keep r.ordinal) with
      | nil =>
        have z : (r.pending.filter (keep r.ordinal)).count p = 0 := by rw [e]; rfl
        rw [List.count_filter (kp r.ordinal)] at z
        omega
      | cons _ _ => simp [e] at h

/-- A release keeps the count of every open take in the listing. -/
theorem release_count (gs : Grouped) (sel : Nat → Nat × Nat → Bool) (p : Nat × Nat)
    (open_ : childClosed gs p.1 p.2 = false) :
    (gs.release sel).listed.count p = gs.listed.count p :=
  count_release gs.reservations (fun o q => !(sel o q && childClosed gs q.1 q.2)) p
    (by simp [open_])

private theorem nodup_map_inj {α β : Type} {g : α → β} :
    ∀ {l : List α}, (l.map g).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → g x = g y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hxa | hxl <;> rcases List.mem_cons.mp hy with hya | hyl
    · rw [hxa, hya]
    · subst hxa
      exact (h.1 (e ▸ List.mem_map_of_mem hyl)).elim
    · subst hya
      exact (h.1 (e.symm ▸ List.mem_map_of_mem hxl)).elim
    · exact nodup_map_inj h.2 hxl hyl e

/-- Under unique child identities, an open take of a child has no terminal evidence. -/
theorem childClosed_eq_false {gs : Grouped} (ids : (gs.states.map fun x => x.1.id).Nodup)
    {x : Route × State} (hx : x ∈ gs.states) {o : Nat} (h : x.2.journal o = none) :
    childClosed gs x.1.id o = false := by
  unfold childClosed
  rw [List.any_eq_false]
  intro y hy
  by_cases e : y.1.id = x.1.id
  · have := nodup_map_inj ids hy hx e
    subst this
    simp [h]
  · simp [e]

/-- Without terminal evidence, every child of that identity is open at that ordinal. -/
theorem journal_of_childClosed {gs : Grouped} {c o : Nat} (h : childClosed gs c o = false)
    {x : Route × State} (hx : x ∈ gs.states) (e : x.1.id = c) : x.2.journal o = none := by
  unfold childClosed at h
  rw [List.any_eq_false] at h
  have := h x hx
  cases hj : x.2.journal o with
  | none => rfl
  | some v => simp [e, hj] at this

/-- One take per frame: an ingress adds at most one reservation, whatever the number of
children. -/
theorem ingestGrouped_single_reservation (gs : Grouped) (f : Frame) (cap : Nat → Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse) :
    (ingestGrouped gs f cap wall who rev).reservations.length ≤ gs.reservations.length + 1 := by
  unfold ingestGrouped
  split
  · simp
  · split
    · simp
    · dsimp only
      simp only [Grouped.reconcile, Grouped.release, List.length_append]
      have k := List.length_filter_le (fun (r : Reservation) => !r.pending.isEmpty)
        (gs.reservations.map fun r =>
          ({ r with pending := r.pending.filter fun p => !(true && childClosed
            ({ gs with
              states := gs.states.map fun x =>
                (x.1, receiveFrame x.1 x.2 (.message f) (cap x.1.id) wall who rev),
              next := gs.next + 1 } : Grouped) p.1 p.2) } : Reservation))
      rw [List.length_map] at k
      split <;> simp only [List.length_nil, List.length_singleton] <;> omega

/-- The Publish branch of a grouped ingress: every child takes under its own capacity sample, the
live reservations are reconciled against the post-ingress child journals, and the fresh
reservation under the group ordinal `gs.next` lists the children that took the frame and are
open. -/
theorem ingestGrouped_publish (gs : Grouped) (f : Frame) (cap : Nat → Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse) (src : f.source = gs.group.source)
    (kind : f.kind = .publish) :
    ingestGrouped gs f cap wall who rev =
      let take := fun (x : Route × State) =>
        receiveFrame x.1 x.2 (.message f) (cap x.1.id) wall who rev
      let pending :=
        (gs.states.filter fun x => tookOpen x.2 (take x)).map fun x => (x.1.id, x.2.next)
      let moved : Grouped :=
        { gs with states := gs.states.map fun x => (x.1, take x), next := gs.next + 1 }
      let kept := moved.reconcile
      { kept with
        reservations :=
          kept.reservations ++ if pending.isEmpty then [] else [⟨gs.next, pending⟩] } := by
  have h1 : (f.source != gs.group.source) = false := by simp [src]
  have h2 : (f.kind != .publish) = false := by rw [kind]; decide
  simp only [ingestGrouped, h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- Child independence: each child applies its own route transition to the grouped Publish
frame under its own capacity observation `cap child.id` (sampled before its take), its own gate
and its own counters. -/
theorem ingestGrouped_children (gs : Grouped) (f : Frame) (cap : Nat → Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse) (src : f.source = gs.group.source)
    (kind : f.kind = .publish) :
    (ingestGrouped gs f cap wall who rev).states =
      gs.states.map fun x =>
        (x.1, receiveFrame x.1 x.2 (.message f) (cap x.1.id) wall who rev) := by
  rw [ingestGrouped_publish gs f cap wall who rev src kind]
  rfl

/-- Keyed by group ordinal: every take listed by the reservation under the
fresh ordinal `gs.next` of an ingress is a real open take of that child: the child advanced its own
ordinal past the recorded child-local ordinal and holds no terminal journal entry for it. Earlier
reservations keep their own, smaller ordinals. -/
theorem ingestGrouped_pending_open (gs : Grouped) (f : Frame) (cap : Nat → Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse)
    (older : ∀ r ∈ gs.reservations, r.ordinal < gs.next) (r : Reservation)
    (mem : r ∈ (ingestGrouped gs f cap wall who rev).reservations)
    (fresh : r.ordinal = gs.next) (p : Nat × Nat) (hp : p ∈ r.pending) :
    ∃ x ∈ gs.states, x.1.id = p.1 ∧ p.2 = x.2.next ∧
      tookOpen x.2 (receiveFrame x.1 x.2 (.message f) (cap x.1.id) wall who rev) = true := by
  by_cases src : f.source = gs.group.source
  · by_cases kind : f.kind = .publish
    · rw [ingestGrouped_publish gs f cap wall who rev src kind] at mem
      rcases List.mem_append.mp mem with old | new
      · obtain ⟨r0, h0, e, -⟩ := release_mem _ _ r old
        have := older r0 h0
        omega
      · split at new
        · cases new
        · simp only [List.mem_singleton] at new
          subst new
          simp only [List.mem_map, List.mem_filter] at hp
          obtain ⟨x, ⟨hx, took⟩, rfl⟩ := hp
          exact ⟨x, hx, rfl, rfl, took⟩
    · have hk : (f.kind != .publish) = true := by
        revert kind
        cases f.kind <;> decide
      have h1 : (f.source != gs.group.source) = false := by simp [src]
      simp only [ingestGrouped, h1, hk, Bool.false_eq_true, ↓reduceIte] at mem
      have := older r mem
      omega
  · have h1 : (f.source != gs.group.source) = true := bne_iff_ne.mpr src
    simp only [ingestGrouped, h1, ↓reduceIte] at mem
    have := older r mem
    omega

/-- A child holds a grouped frame open exactly when it took the frame and has not yet reached a
terminal disposition for it. -/
theorem tookOpen_iff (before after : State) :
    tookOpen before after = true ↔
      after.next = before.next + 1 ∧ after.journal before.next = none := by
  simp [tookOpen]

/-! ### Reachable fan-out coherence -/

/-- Fan-out reservation coherence: child identities are unique; every live reservation is
nonempty and older than the next group ordinal; every listed take is an open take of its child;
and every open child take is listed exactly once. -/
structure Grouped.Coherent (gs : Grouped) : Prop where
  /-- Unique child identities. -/
  ids : (gs.states.map fun x => x.1.id).Nodup
  /-- No empty reservation. -/
  nonempty : ∀ r ∈ gs.reservations, r.pending ≠ []
  /-- Reservation ordinals precede the next group ordinal. -/
  ordinals : ∀ r ∈ gs.reservations, r.ordinal < gs.next
  /-- Every listed take is open in its own child. -/
  listedOpen : ∀ p ∈ gs.listed,
    ∃ x ∈ gs.states, x.1.id = p.1 ∧ p.2 < x.2.next ∧ x.2.journal p.2 = none
  /-- Every open child take is listed exactly once. -/
  openListed : ∀ x ∈ gs.states, ∀ o, o < x.2.next → x.2.journal o = none →
    gs.listed.count (x.1.id, o) = 1

/-- No coherent group reserves a take with terminal evidence. -/
theorem Grouped.Coherent.unreleased {gs : Grouped} (h : gs.Coherent) (p : Nat × Nat)
    (hp : p ∈ gs.listed) : childClosed gs p.1 p.2 = false := by
  obtain ⟨x, hx, e, -, hj⟩ := h.listedOpen p hp
  rw [← e]
  exact childClosed_eq_false h.ids hx hj

private theorem one_reservation (rs : List Reservation) (p : Nat × Nat)
    (h : (rs.flatMap Reservation.pending).count p = 1) :
    (rs.filter fun r => decide (p ∈ r.pending)).length = 1 := by
  induction rs with
  | nil => simp at h
  | cons r rs ih =>
    rw [List.flatMap_cons, List.count_append] at h
    rw [List.filter_cons]
    by_cases hp : p ∈ r.pending
    · have pos : 0 < r.pending.count p := List.count_pos_iff.mpr hp
      have rest : (rs.flatMap Reservation.pending).count p = 0 := by omega
      have none : (rs.filter fun r => decide (p ∈ r.pending)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r' hr' hin
        simp only [decide_eq_true_eq] at hin
        exact List.count_eq_zero.mp rest (List.mem_flatMap.mpr ⟨r', hr', hin⟩)
      simp [hp, none]
    · have z : r.pending.count p = 0 := List.count_eq_zero_of_not_mem hp
      simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

/-- In a coherent group every open child take belongs to exactly one live reservation. -/
theorem Grouped.Coherent.exactly_one {gs : Grouped} (h : gs.Coherent) {x : Route × State}
    (hx : x ∈ gs.states) {o : Nat} (lt : o < x.2.next) (op : x.2.journal o = none) :
    (gs.reservations.filter fun r => decide ((x.1.id, o) ∈ r.pending)).length = 1 :=
  one_reservation _ _ (h.openListed x hx o lt op)

/-- A checked grouped activation starts coherent: unique child identities, no take and no
reservation. -/
theorem activateGrouped_coherent {singles : List Route} {groups : List FanoutGroup}
    {p : Streamer × List Grouped} (ok : activateGrouped singles groups = some p) :
    ∀ g ∈ p.2, g.Coherent := by
  unfold activateGrouped at ok
  dsimp only at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp ok
    intro g hg
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hg
    have wf := List.all_eq_true.mp h.1.2 G hG
    simp only [FanoutGroup.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at wf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using wf.2
    · intro r hr; cases hr
    · intro r hr; cases hr
    · intro q hq; cases hq
    · intro x hx o lt
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      cases lt
  · cases ok

/-- Every release, whatever its selection, preserves coherence. -/
theorem release_coherent {gs : Grouped} (h : gs.Coherent) (sel : Nat → Nat × Nat → Bool) :
    (gs.release sel).Coherent where
  ids := h.ids
  nonempty := fun r' mem => (release_mem gs sel r' mem).choose_spec.2.2.1
  ordinals := fun r' mem => by
    obtain ⟨r, hr, e, -⟩ := release_mem gs sel r' mem
    exact e ▸ h.ordinals r hr
  listedOpen := fun p hp => by
    obtain ⟨r, hr, hm, -⟩ := release_listed gs sel p hp
    exact h.listedOpen p (List.mem_flatMap.mpr ⟨r, hr, hm⟩)
  openListed := fun x hx o lt hj =>
    (release_count gs sel _ (childClosed_eq_false h.ids hx hj)).trans (h.openListed x hx o lt hj)

/-- Replacing each child state by a successor that keeps its admission ordinal and every journal
entry, then reconciling, preserves coherence. -/
private theorem advance_coherent {gs : Grouped} (h : gs.Coherent) (F : Route × State → State)
    (same : ∀ x ∈ gs.states, (F x).next = x.2.next)
    (stable : ∀ x ∈ gs.states, ∀ o v, x.2.journal o = some v → (F x).journal o = some v) :
    ({ gs with states := gs.states.map fun x => (x.1, F x) } : Grouped).reconcile.Coherent := by
  let moved : Grouped := { gs with states := gs.states.map fun x => (x.1, F x) }
  have ids : (moved.states.map fun x => x.1.id).Nodup := by
    simpa [moved, List.map_map, Function.comp_def] using h.ids
  have opened : ∀ x ∈ gs.states, ∀ o, (F x).journal o = none → x.2.journal o = none := by
    intro x hx o hj
    cases e : x.2.journal o with
    | none => rfl
    | some v => rw [stable x hx o v e] at hj; cases hj
  refine ⟨ids, fun r' mem => (release_mem moved _ r' mem).choose_spec.2.2.1, ?_, ?_, ?_⟩
  · intro r' mem
    obtain ⟨r, hr, e, -⟩ := release_mem moved _ r' mem
    exact e ▸ h.ordinals r hr
  · intro p hp
    obtain ⟨r, hr, hm, keep⟩ := release_listed moved _ p hp
    obtain ⟨x, hx, e, lt, -⟩ := h.listedOpen p (List.mem_flatMap.mpr ⟨r, hr, hm⟩)
    have closed : childClosed moved p.1 p.2 = false := by simpa using keep
    have hy : (x.1, F x) ∈ moved.states := List.mem_map_of_mem hx
    refine ⟨(x.1, F x), hy, e, ?_, journal_of_childClosed closed hy e⟩
    rw [same x hx]
    exact lt
  · intro y hy o lt hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [same x hx] at lt
    have hj0 := opened x hx o hj
    rw [show moved.reconcile = moved.release (fun _ _ => true) from rfl,
      release_count moved _ _ (childClosed_eq_false ids hy hj)]
    exact h.openListed x hx o lt hj0

/-- Every child event preserves coherence. A rejected ingress changes nothing; any
other event keeps each child's admission ordinal and journal, and the group reconciles. -/
theorem childStep_coherent {gs : Grouped} (h : gs.Coherent) (c : Nat) (a : Input) :
    (childStep gs c a).Coherent := by
  unfold childStep
  split
  · exact h
  · rename_i hi
    have hi' : a.event.ingress = false := by simpa using hi
    let F : Route × State → State := fun x => if x.1.id == c then applyInput x.1 x.2 a else x.2
    have eq : (gs.states.map fun (x : Route × State) =>
        if x.1.id == c then (x.1, applyInput x.1 x.2 a) else x) =
        gs.states.map fun x => (x.1, F x) := by
      apply List.map_congr_left
      intro x _
      simp only [F]
      split <;> rfl
    rw [eq]
    refine advance_coherent h F (fun x _ => ?_) (fun x _ o v e => ?_)
    · simp only [F]
      split
      · exact step_next_of_not_ingress x.1 x.2 a.wall a.reverse a.event hi'
      · rfl
    · simp only [F]
      split
      · exact (step_invariant x.1 x.2 a.wall a.reverse a.event).stable o v e
      · exact e

/-- Every grouped ingress preserves coherence: old takes that became
terminal during the ingress (an oldest-ticket eviction) are released at once, the surviving
takes keep their reservations and ordinals, and every new open take is listed exactly once, under
the fresh ordinal. -/
theorem ingestGrouped_coherent {gs : Grouped} (h : gs.Coherent) (f : Frame)
    (cap : Nat → Capacity) (wall : Option Nat) (who : CounterOwner) (rev : Reverse) :
    (ingestGrouped gs f cap wall who rev).Coherent := by
  by_cases src : f.source = gs.group.source
  case neg =>
    have h1 : (f.source != gs.group.source) = true := bne_iff_ne.mpr src
    simp only [ingestGrouped, h1, ↓reduceIte]
    exact h
  by_cases kind : f.kind = .publish
  case neg =>
    have hk : (f.kind != .publish) = true := by
      revert kind
      cases f.kind <;> decide
    have h1 : (f.source != gs.group.source) = false := by simp [src]
    simp only [ingestGrouped, h1, hk, Bool.false_eq_true, ↓reduceIte]
    exact ⟨h.ids, h.nonempty, h.ordinals, h.listedOpen, h.openListed⟩
  rw [ingestGrouped_publish gs f cap wall who rev src kind]
  generalize hT : (fun (x : Route × State) =>
    receiveFrame x.1 x.2 (.message f) (cap x.1.id) wall who rev) = T
  have ext : ∀ x ∈ gs.states, Extends x.1 x.2 (T x) := by
    intro x _
    rw [← hT]
    exact step_invariant x.1 x.2 wall rev (.receiveFrame (.message f) (cap x.1.id) who)
  have le1 : ∀ x ∈ gs.states, (T x).next ≤ x.2.next + 1 := by
    intro x _
    rw [← hT]
    exact receiveFrame_next_le ..
  dsimp only
  generalize hP : ((gs.states.filter fun x => tookOpen x.2 (T x)).map
    fun x => (x.1.id, x.2.next)) = P
  let moved : Grouped :=
    { gs with states := gs.states.map fun x => (x.1, T x), next := gs.next + 1 }
  have ids : (moved.states.map fun x => x.1.id).Nodup := by
    simpa [moved, List.map_map, Function.comp_def] using h.ids
  have memP : ∀ q ∈ P, ∃ x ∈ gs.states, q = (x.1.id, x.2.next) ∧ tookOpen x.2 (T x) = true := by
    intro q hq
    rw [← hP] at hq
    simp only [List.mem_map, List.mem_filter] at hq
    obtain ⟨x, ⟨hx, took⟩, rfl⟩ := hq
    exact ⟨x, hx, rfl, took⟩
  have nodupP : P.Nodup := by
    rw [← hP]
    apply List.Pairwise.of_map (S := (· ≠ ·)) Prod.fst (fun a b hab e => hab (congrArg Prod.fst e))
    rw [List.map_map]
    exact (List.Sublist.map _ List.filter_sublist).nodup h.ids
  have listedEq : ({ moved.reconcile with
      reservations := moved.reconcile.reservations ++
        if P.isEmpty then [] else [⟨gs.next, P⟩] } : Grouped).listed =
      moved.reconcile.listed ++ P := by
    simp only [Grouped.listed, List.flatMap_append]
    congr 1
    split
    · rename_i e
      simp only [List.flatMap_nil]
      exact (List.isEmpty_iff.mp e).symm
    · simp
  have keptSub :
      ∀ q ∈ moved.reconcile.listed, q ∈ gs.listed ∧ childClosed moved q.1 q.2 = false := by
    intro q hq
    obtain ⟨r, hr, hm, keep⟩ := release_listed moved _ q hq
    exact ⟨List.mem_flatMap.mpr ⟨r, hr, hm⟩, by simpa using keep⟩
  refine ⟨ids, ?_, ?_, ?_, ?_⟩
  · intro r mem
    rcases List.mem_append.mp mem with old | new
    · exact (release_mem moved _ r old).choose_spec.2.2.1
    · split at new
      · cases new
      · rename_i e
        simp only [List.mem_singleton] at new
        subst new
        intro z
        exact e (List.isEmpty_iff.mpr z)
  · intro r mem
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨r0, h0, e, -⟩ := release_mem moved _ r old
      have := h.ordinals r0 h0
      show r.ordinal < gs.next + 1
      omega
    · split at new
      · cases new
      · simp only [List.mem_singleton] at new
        subst new
        show gs.next < gs.next + 1
        omega
  · intro q hq
    rw [listedEq] at hq
    rcases List.mem_append.mp hq with old | new
    · obtain ⟨inOld, closed⟩ := keptSub q old
      obtain ⟨x, hx, e, lt, -⟩ := h.listedOpen q inOld
      have hy : (x.1, T x) ∈ moved.states := List.mem_map_of_mem hx
      refine ⟨(x.1, T x), hy, e, Nat.lt_of_lt_of_le lt (ext x hx).count,
        journal_of_childClosed closed hy e⟩
      -- the post state carries no terminal evidence at the listed ordinal
    · obtain ⟨x, hx, rfl, took⟩ := memP q new
      obtain ⟨n1, j1⟩ := (tookOpen_iff _ _).mp took
      exact ⟨(x.1, T x), List.mem_map_of_mem hx, rfl, by simp [n1], j1⟩
  · intro y hy o lt hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    dsimp only at lt hj
    rw [listedEq, List.count_append]
    have hj0 : x.2.journal o = none := by
      cases e : x.2.journal o with
      | none => rfl
      | some v => rw [(ext x hx).stable o v e] at hj; cases hj
    by_cases old : o < x.2.next
    · have kept : moved.reconcile.listed.count (x.1.id, o) = 1 := by
        rw [show moved.reconcile = moved.release (fun _ _ => true) from rfl,
          release_count moved _ _ (childClosed_eq_false ids hy hj)]
        exact h.openListed x hx o old hj0
      have fresh : P.count (x.1.id, o) = 0 := by
        apply List.count_eq_zero_of_not_mem
        intro m
        obtain ⟨z, hz, e, -⟩ := memP _ m
        simp only [Prod.mk.injEq] at e
        have := nodup_map_inj h.ids hz hx e.1.symm
        subst this
        omega
      dsimp only
      omega
    · have eqo : o = x.2.next := by have := le1 x hx; omega
      subst eqo
      have took : tookOpen x.2 (T x) = true :=
        (tookOpen_iff _ _).mpr ⟨by have := le1 x hx; omega, hj⟩
      have inP : (x.1.id, x.2.next) ∈ P := by
        rw [← hP]
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, took⟩, rfl⟩
      have fresh : P.count (x.1.id, x.2.next) = 1 := nodupP.count_of_mem inP
      have kept : moved.reconcile.listed.count (x.1.id, x.2.next) = 0 := by
        apply List.count_eq_zero_of_not_mem
        intro m
        obtain ⟨inOld, -⟩ := keptSub _ m
        obtain ⟨z, hz, e, lt', -⟩ := h.listedOpen _ inOld
        have := nodup_map_inj h.ids hz hx e
        subst this
        omega
      dsimp only
      omega

/-- The public fan-out API: checked activation, grouped ingress, child events and releases
(`childTerminal` and `Grouped.reconcile` are releases). -/
inductive GroupedReachable : Grouped → Prop where
  /-- A group of a checked grouped activation. -/
  | activate {singles : List Route} {groups : List FanoutGroup} {p : Streamer × List Grouped}
      {g : Grouped} : activateGrouped singles groups = some p → g ∈ p.2 → GroupedReachable g
  /-- One grouped ingress. -/
  | ingest {g : Grouped} (f : Frame) (cap : Nat → Capacity) (wall : Option Nat)
      (who : CounterOwner) (rev : Reverse) :
      GroupedReachable g → GroupedReachable (ingestGrouped g f cap wall who rev)
  /-- One child event. -/
  | child {g : Grouped} (c : Nat) (a : Input) :
      GroupedReachable g → GroupedReachable (childStep g c a)
  /-- One release under any selection. -/
  | release {g : Grouped} (sel : Nat → Nat × Nat → Bool) :
      GroupedReachable g → GroupedReachable (g.release sel)

/-- Every group reachable through the public fan-out API is coherent. -/
theorem reachable_coherent {g : Grouped} (h : GroupedReachable g) : g.Coherent := by
  induction h with
  | activate ok mem => exact activateGrouped_coherent ok _ mem
  | ingest f cap wall who rev _ ih => exact ingestGrouped_coherent ih f cap wall who rev
  | child c a _ ih => exact childStep_coherent ih c a
  | release sel _ ih => exact release_coherent ih sel

/-- A checked child terminal report is a public step. -/
theorem GroupedReachable.terminal {g : Grouped} (h : GroupedReachable g) (o c : Nat) :
    GroupedReachable (childTerminal g o c) :=
  .release _ h

/-- A reconciliation is a public step. -/
theorem GroupedReachable.reconcile {g : Grouped} (h : GroupedReachable g) :
    GroupedReachable g.reconcile :=
  .release _ h

/-- Every open child take reachable through the public fan-out API belongs to
exactly one live group reservation: no child take exists outside a reservation, and none is
reserved twice. -/
theorem reachable_open_take_one_reservation {g : Grouped} (h : GroupedReachable g)
    {x : Route × State} (hx : x ∈ g.states) {o : Nat} (lt : o < x.2.next)
    (op : x.2.journal o = none) :
    (g.reservations.filter fun r => decide ((x.1.id, o) ∈ r.pending)).length = 1 :=
  (reachable_coherent h).exactly_one hx lt op

/-- No group reachable through the public fan-out API reserves a terminal child
take: every listed take is a real open take of its child, with no terminal journal evidence. -/
theorem reachable_no_terminal_reserved {g : Grouped} (h : GroupedReachable g) (r : Reservation)
    (mem : r ∈ g.reservations) (p : Nat × Nat) (hp : p ∈ r.pending) :
    childClosed g p.1 p.2 = false ∧
      ∃ x ∈ g.states, x.1.id = p.1 ∧ p.2 < x.2.next ∧ x.2.journal p.2 = none :=
  have inL : p ∈ g.listed := List.mem_flatMap.mpr ⟨r, mem, hp⟩
  ⟨(reachable_coherent h).unreleased p inL, (reachable_coherent h).listedOpen p inL⟩

/-- (reconciliation at ingress, keyed by group ordinal) After a grouped ingress from a
coherent group no reservation lists a take with terminal evidence in its child's post-ingress
journal: a take terminated during the ingress (an oldest-ticket eviction) is released by the
ingress itself, and a reservation whose last take terminated is gone. -/
theorem ingestGrouped_reconciled {gs : Grouped} (h : gs.Coherent) (f : Frame)
    (cap : Nat → Capacity) (wall : Option Nat) (who : CounterOwner) (rev : Reverse)
    (r : Reservation) (mem : r ∈ (ingestGrouped gs f cap wall who rev).reservations)
    (p : Nat × Nat) (hp : p ∈ r.pending) :
    childClosed (ingestGrouped gs f cap wall who rev) p.1 p.2 = false :=
  (ingestGrouped_coherent h f cap wall who rev).unreleased p (List.mem_flatMap.mpr ⟨r, mem, hp⟩)

/-- (no early release under ingress) For every grouped ingress, from any
group: every take listed by a live reservation whose child journal, after the ingress, still holds
no terminal entry keeps a reservation under exactly the same group ordinal. -/
theorem ingestGrouped_never_releases_open (gs : Grouped) (f : Frame) (cap : Nat → Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse) (r : Reservation)
    (mem : r ∈ gs.reservations) (p : Nat × Nat) (hp : p ∈ r.pending)
    (open_ : childClosed (ingestGrouped gs f cap wall who rev) p.1 p.2 = false) :
    ∃ r' ∈ (ingestGrouped gs f cap wall who rev).reservations, r'.ordinal = r.ordinal ∧
      p ∈ r'.pending := by
  by_cases src : f.source = gs.group.source
  · by_cases kind : f.kind = .publish
    · rw [ingestGrouped_publish gs f cap wall who rev src kind] at open_ ⊢
      let moved : Grouped :=
        { gs with
          states := gs.states.map fun x =>
            (x.1, receiveFrame x.1 x.2 (.message f) (cap x.1.id) wall who rev)
          next := gs.next + 1 }
      obtain ⟨r', hr', ho, hp'⟩ :=
        release_never_releases_open moved (fun _ _ => true) r mem p hp open_
      exact ⟨r', List.mem_append_left _ hr', ho, hp'⟩
    · have hk : (f.kind != .publish) = true := by
        revert kind
        cases f.kind <;> decide
      have h1 : (f.source != gs.group.source) = false := by simp [src]
      simp only [ingestGrouped, h1, hk, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r, mem, rfl, hp⟩
  · have h1 : (f.source != gs.group.source) = true := bne_iff_ne.mpr src
    simp only [ingestGrouped, h1, ↓reduceIte]
    exact ⟨r, mem, rfl, hp⟩

/-- (survivor ordinals) For every grouped ingress, from any group, every
reservation after the ingress either survives from before it, under exactly the same group
ordinal and listing only takes that reservation already listed, or carries the group ordinal
`gs.next` of the fresh reservation. No ingress renumbers a surviving reservation. This statement
fixes only the ordinal of a non-surviving reservation: that an ingress adds at most one, and which
takes it lists, are `ingestGrouped_single_reservation` and `ingestGrouped_pending_open`. -/
theorem ingestGrouped_survivor_ordinal (gs : Grouped) (f : Frame) (cap : Nat → Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse) (r' : Reservation)
    (mem : r' ∈ (ingestGrouped gs f cap wall who rev).reservations) :
    (∃ r ∈ gs.reservations, r'.ordinal = r.ordinal ∧ ∀ p ∈ r'.pending, p ∈ r.pending) ∨
      r'.ordinal = gs.next := by
  by_cases src : f.source = gs.group.source
  · by_cases kind : f.kind = .publish
    · rw [ingestGrouped_publish gs f cap wall who rev src kind] at mem
      rcases List.mem_append.mp mem with old | new
      · obtain ⟨r, hr, ho, -, iff⟩ := release_mem _ _ r' old
        exact .inl ⟨r, hr, ho, fun p hp => ((iff p).mp hp).1⟩
      · split at new
        · cases new
        · simp only [List.mem_singleton] at new
          subst new
          exact .inr rfl
    · have hk : (f.kind != .publish) = true := by
        revert kind
        cases f.kind <;> decide
      have h1 : (f.source != gs.group.source) = false := by simp [src]
      simp only [ingestGrouped, h1, hk, Bool.false_eq_true, ↓reduceIte] at mem
      exact .inl ⟨r', mem, rfl, fun _ hp => hp⟩
  · have h1 : (f.source != gs.group.source) = true := bne_iff_ne.mpr src
    simp only [ingestGrouped, h1, ↓reduceIte] at mem
    exact .inl ⟨r', mem, rfl, fun _ hp => hp⟩

/-- (`B4`, no early release): a terminal report never clears a reservation while any open take
of it lacks terminal evidence in its child's own journal. The report is checked, not trusted. -/
theorem childTerminal_never_releases_open (gs : Grouped) (o c : Nat) (r : Reservation)
    (mem : r ∈ gs.reservations) (p : Nat × Nat) (hp : p ∈ r.pending)
    (open_ : childClosed gs p.1 p.2 = false) :
    ∃ r' ∈ (childTerminal gs o c).reservations, r'.ordinal = r.ordinal ∧ p ∈ r'.pending :=
  release_never_releases_open gs _ r mem p hp open_

/-- A child ingress event is rejected: it changes neither the group nor any child
state, so no child take can exist outside a group reservation. -/
theorem childStep_ingress_rejected (gs : Grouped) (c : Nat) (a : Input)
    (h : a.event.ingress = true) : childStep gs c a = gs := by
  simp [childStep, h]

/-- In particular a raw `.receiveFrame` addressed to one child is inert. -/
theorem childStep_receiveFrame (gs : Grouped) (c : Nat) (x : Ingress) (k : Capacity)
    (o : CounterOwner) (w : Option Nat) (v : Reverse) :
    childStep gs c { event := .receiveFrame x k o, wall := w, reverse := v } = gs :=
  childStep_ingress_rejected gs c _ rfl

/-- Child events never take: every child keeps its route and its admission
ordinal. -/
theorem childStep_next (gs : Grouped) (c : Nat) (a : Input) :
    (childStep gs c a).states.map (fun x => (x.1.id, x.2.next)) =
      gs.states.map fun x => (x.1.id, x.2.next) := by
  unfold childStep
  split
  · rfl
  · rename_i hi
    have hi' : a.event.ingress = false := by simpa using hi
    show (gs.states.map fun (x : Route × State) =>
        if x.1.id == c then (x.1, applyInput x.1 x.2 a) else x).map
        (fun x => (x.1.id, x.2.next)) = _
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    split
    · simp [applyInput, step_next_of_not_ingress x.1 x.2 a.wall a.reverse a.event hi']
    · rfl

/-- (`B4`, no early release under child transitions): after a child event the group and the
child states advance together, and every open take whose child journal (after the event) still
has no terminal entry keeps its reservation. -/
theorem childStep_never_releases_open (gs : Grouped) (c : Nat) (a : Input) (r : Reservation)
    (mem : r ∈ gs.reservations) (p : Nat × Nat) (hp : p ∈ r.pending)
    (open_ : childClosed (childStep gs c a) p.1 p.2 = false) :
    ∃ r' ∈ (childStep gs c a).reservations, r'.ordinal = r.ordinal ∧ p ∈ r'.pending := by
  by_cases hi : a.event.ingress = true
  · rw [childStep_ingress_rejected gs c a hi]
    exact ⟨r, mem, rfl, hp⟩
  · have key : ∀ m : Grouped, m.reservations = gs.reservations →
        childClosed m.reconcile p.1 p.2 = false →
        ∃ r' ∈ m.reconcile.reservations, r'.ordinal = r.ordinal ∧ p ∈ r'.pending :=
      fun m hm hc => release_never_releases_open m _ r (hm ▸ mem) p hp hc
    simp only [childStep, hi, Bool.false_eq_true, ↓reduceIte] at open_ ⊢
    exact key _ (by rfl) open_

/-- A non-ingress child event applies the route transition to exactly that child's own state. -/
theorem childStep_states (gs : Grouped) (c : Nat) (a : Input) (h : a.event.ingress = false) :
    (childStep gs c a).states =
      gs.states.map fun x => if x.1.id == c then (x.1, applyInput x.1 x.2 a) else x := by
  simp [childStep, h, Grouped.reconcile, release_states]

/-- Releasing changes nothing when no live take is selected with terminal evidence and every
reservation is nonempty. -/
theorem release_all_kept (gs : Grouped) (sel : Nat → Nat × Nat → Bool)
    (nonempty : ∀ r ∈ gs.reservations, r.pending ≠ [])
    (all : ∀ r ∈ gs.reservations, ∀ p ∈ r.pending,
      (sel r.ordinal p && childClosed gs p.1 p.2) = false) :
    gs.release sel = gs := by
  have h1 : (gs.reservations.map fun r =>
      ({ r with pending := r.pending.filter fun p => !(sel r.ordinal p && childClosed gs p.1 p.2) }
        : Reservation)) = gs.reservations := by
    rw [List.map_congr_left (g := id) (fun r mem => ?_), List.map_id]
    cases r with
    | mk o ps =>
      simp only [id, Reservation.mk.injEq, true_and]
      exact List.filter_eq_self.mpr (fun q hq => by simp [all _ mem q hq])
  have h2 : (gs.reservations.filter fun r => !r.pending.isEmpty) = gs.reservations := by
    apply List.filter_eq_self.mpr
    intro r mem
    simpa [List.isEmpty_iff] using nonempty r mem
  simp only [Grouped.release, h1, h2]

/-- (`B4`): an unbacked report (no open take of that child has terminal evidence) changes
nothing. -/
theorem childTerminal_unbacked (gs : Grouped) (o c : Nat)
    (nonempty : ∀ r ∈ gs.reservations, r.pending ≠ [])
    (unbacked : ∀ r ∈ gs.reservations, ∀ p ∈ r.pending, p.1 = c → childClosed gs p.1 p.2 = false) :
    childTerminal gs o c = gs := by
  apply release_all_kept gs _ nonempty
  intro r mem p hp
  by_cases hc : p.1 = c
  · simp [unbacked r mem p hp hc]
  · simp [hc]

/-- The reservation is released when its last open take is terminal in its child's journal. -/
theorem childTerminal_last_releases (gs : Grouped) (o c l : Nat)
    (only : gs.reservations = [⟨o, [(c, l)]⟩]) (closed : childClosed gs c l = true) :
    (childTerminal gs o c).reservations = [] := by
  simp [childTerminal, Grouped.release, only, closed]

/-- While another child is open the single source reservation is held. -/
theorem childTerminal_holds_until_last (gs : Grouped) (o c₁ l₁ c₂ l₂ : Nat)
    (two : gs.reservations = [⟨o, [(c₁, l₁), (c₂, l₂)]⟩]) (ne : c₂ ≠ c₁)
    (closed : childClosed gs c₁ l₁ = true) :
    (childTerminal gs o c₁).reservations = [⟨o, [(c₂, l₂)]⟩] := by
  simp [childTerminal, Grouped.release, two, closed, ne]

namespace W0DFanout

private def src : Uri := ⟨"ecua", 1, 1, 1, 0x8000⟩
private def ident : Id := ⟨0x0190000000007001, 0x8000000000000001⟩
private def child1 : Route := { id := 1, source := src, envelopeSlots := 6 }
private def child2 : Route := { child1 with id := 2 }
private def group : FanoutGroup := ⟨src, [child1, child2]⟩
private def pubFrame : Frame :=
  { id := ident, kind := .publish, source := src, payload := .serialized 0 [0x01] }
private def wildRoute : Route := { child1 with source := { src with resource := 0xFFFF } }
private def grouped : Option Grouped :=
  (activateGrouped [] [group]).bind fun p => p.2.head?
private def all : Nat → Capacity := fun _ => .available

/-- Fan-out regression: two routes on one source stay refused by `activateChecked` (source
`Nodup` kept), the same two children activate as one Publish group, a wildcard source is
refused, a Request is refused at the group, and a Publish frame takes one reservation of both
open children at their child-local ordinals. -/
theorem grouped_fanout_regression :
    (activateChecked [child1, child2]).isNone = true ∧
    (activateChecked [wildRoute]).isNone = true ∧
    (activateChecked [child1]).isSome = true ∧
    (activateGrouped [] [{ group with source := wildRoute.source }]).isNone = true ∧
    grouped.any (fun g =>
      let req := ingestGrouped g { pubFrame with kind := .request } all (some 0) .worker {}
      let pub := ingestGrouped g pubFrame all (some 0) .worker {}
      req.reservations.isEmpty && req.refused == 1 &&
      pub.reservations == [⟨0, [(1, 0), (2, 0)]⟩]) = true := by
  decide +kernel

private def two1 : Route := { child1 with capacity := 2 }
private def one2 : Route := { child2 with capacity := 1 }
private def mixed : Grouped :=
  { group := ⟨src, [two1, one2]⟩, states := [(two1, {}), (one2, {})] }
private def onlyFirst : Nat → Capacity := fun i => if i = 1 then .available else .leave
private def start (i : Nat) : Input := { event := .start i }
private def done (i : Nat) : Input := { event := .finish i .success }

/-- (`B4`) Fan-out terminal-evidence regression. Mixed capacity observations: the first Publish
is taken by child 1 only. Diverging child ordinals: the second Publish is open at child 1's
ordinal `1` and child 2's ordinal `0`. Early and repeated reports release nothing while the
child tickets are open, and both children stay full (capacities `2` and `1`), so a repeated
Publish is taken by neither. Actual forwarding (start and successful return on the child's own
state) releases exactly that child's take; each reservation is released only after its last
child forwarded, and a further Publish is then taken again by both children. -/
theorem fanout_terminal_evidence_regression :
    (let g1 := ingestGrouped mixed pubFrame onlyFirst (some 0) .worker {}
     let g2 := ingestGrouped g1 pubFrame all (some 0) .worker {}
     let early := childTerminal (childTerminal (childTerminal g2 1 1) 1 2) 1 1
     let again := ingestGrouped early pubFrame all (some 0) .worker {}
     let f1 := childStep (childStep early 1 (start 1)) 1 (done 1)
     let f2 := childStep (childStep f1 2 (start 0)) 2 (done 0)
     let f3 := childStep (childStep f2 1 (start 0)) 1 (done 0)
     let g3 := ingestGrouped f3 pubFrame all (some 0) .worker {}
     let opened := fun (g : Grouped) => g.states.map fun x => (x.2.next, x.2.occupied)
     g1.reservations == [⟨0, [(1, 0)]⟩] &&
      g2.reservations == [⟨0, [(1, 0)]⟩, ⟨1, [(1, 1), (2, 0)]⟩] &&
      opened g2 == [(2, [1, 0]), (1, [0])] &&
      early.reservations == g2.reservations && opened early == opened g2 &&
      again.reservations == g2.reservations && opened again == opened g2 &&
      f1.reservations == [⟨0, [(1, 0)]⟩, ⟨1, [(2, 0)]⟩] &&
      (childTerminal f1 1 2).reservations == f1.reservations &&
      f2.reservations == [⟨0, [(1, 0)]⟩] &&
      f3.reservations == [] &&
      g3.reservations == [⟨2, [(1, 2), (2, 1)]⟩]) = true := by
  decide +kernel

private def rawTake : Input := { event := .receiveFrame (.message pubFrame) .available .worker }

/-- Direct child ingress regression from the checked activation of `group`. A raw
`.receiveFrame` addressed to child 1 would, as a route event, take the frame at ordinal `0`; as a
child event of the group it is rejected: no child takes, the group ordinal and reservations stay
empty, and the same frame still enters through `ingestGrouped` as one reservation of both open
children. A release that selects every take cannot strip those open takes. -/
theorem direct_child_ingress_rejected :
    grouped.any (fun g =>
      let direct := childStep g 1 rawTake
      let raw := applyInput child1 {} rawTake
      let pub := ingestGrouped direct pubFrame all (some 0) .worker {}
      raw.next == 1 && (raw.journal 0).isNone &&
      direct.reservations.isEmpty && direct.next == 0 &&
      direct.states.map (fun x => (x.2.next, x.2.occupied)) == [(0, []), (0, [])] &&
      pub.reservations == [⟨0, [(1, 0), (2, 0)]⟩] &&
      (pub.release fun _ _ => true).reservations == pub.reservations &&
      (childStep pub 2 rawTake).reservations == pub.reservations) = true := by
  decide +kernel

private def victim : Route := { child1 with capacity := 2, slots := 1, overflow := .oldest }
private def roomy : Route := { child2 with capacity := 2, slots := 2 }
private def lone : Option Grouped := (activateGrouped [] [⟨src, [victim]⟩]).bind fun p => p.2.head?
private def pair : Option Grouped :=
  (activateGrouped [] [⟨src, [victim, roomy]⟩]).bind fun p => p.2.head?
private def full : Nat → Capacity := fun _ => .full
private def evictedFull (s : State) (i : Nat) : Bool :=
  (s.journal i).any fun d => match d with
    | .discarded l => l.cause == .full
    | .forwarded _ => false

/-- Eviction reconciliation regression from checked activations. Single victim: child
1 (capacity `2`, one retention slot, oldest overflow) parks ordinal `0`; a second Publish evicts it
(`discarded`, cause `full`) and parks ordinal `1`, and the ingress itself releases reservation `0`
whose last take became terminal, leaving only reservation `1`. Mixed children: the same eviction
prunes only child 1's take from reservation `0`, which keeps its original ordinal for the still
open sibling take of child 2; once child 2 forwards it, reservation `0` is released. -/
theorem eviction_reconciled_regression :
    lone.any (fun g =>
      let g1 := ingestGrouped g pubFrame full (some 0) .worker {}
      let g2 := ingestGrouped g1 pubFrame full (some 0) .worker {}
      g1.reservations == [⟨0, [(1, 0)]⟩] &&
      g2.reservations == [⟨1, [(1, 1)]⟩] &&
      g2.states.all (fun x => evictedFull x.2 0 && (x.2.journal 1).isNone)) &&
    pair.any (fun g =>
      let p1 := ingestGrouped g pubFrame full (some 0) .worker {}
      let p2 := ingestGrouped p1 pubFrame full (some 0) .worker {}
      let p3 := childStep (childStep p2 2 (start 0)) 2 (done 0)
      p1.reservations == [⟨0, [(1, 0), (2, 0)]⟩] &&
      p2.reservations == [⟨0, [(2, 0)]⟩, ⟨1, [(1, 1), (2, 1)]⟩] &&
      p2.states.map (fun x => (evictedFull x.2 0, (x.2.journal 0).isNone)) ==
        [(true, false), (false, true)] &&
      p3.reservations == [⟨1, [(1, 1), (2, 1)]⟩]) = true := by
  decide +kernel

end W0DFanout

/-! ## Completed-pass supervision with incarnation -/

/-- A watchdog access or timer tick carries no pass evidence and never renews the monitor. -/
theorem passMonitor_access_no_renew (p : PassMonitor) (i : Nat) :
    p.step (.access i) = p := rfl

/-- A completed pass of another (earlier or unknown) incarnation is ignored. -/
theorem passMonitor_stale_ignored (p : PassMonitor) (i t : Nat) (stale : i ≠ p.incarnation) :
    p.step (.passCompleted i t) = p := by
  simp [PassMonitor.step, stale]

/-- With no completed pass, an observation strictly after the threshold trips the monitor. -/
theorem passMonitor_stall_trips (p : PassMonitor) (t : Nat) (late : p.anchor + p.threshold < t) :
    (p.step (.observe (some t))).stalled = true := by
  simp [PassMonitor.step, late]

/-- An unreadable observation clock cannot certify progress and trips the monitor. -/
theorem passMonitor_unreadable_trips (p : PassMonitor) :
    (p.step (.observe none)).stalled = true := rfl

/-- A completion exactly at the threshold wins: it renews before the same-instant
observation, which then finds no stall. -/
theorem passMonitor_completion_at_threshold_wins (p : PassMonitor) (open_ : p.stalled = false)
    (t : Nat) (at_ : t = p.anchor + p.threshold) :
    ((p.step (.passCompleted p.incarnation t)).step (.observe (some t))).stalled = false := by
  subst at_
  have h1 : ¬ (p.anchor + p.threshold < p.anchor) := by omega
  have h2 : ¬ (p.anchor + p.threshold + p.threshold < p.anchor + p.threshold) := by omega
  have s1 : p.step (.passCompleted p.incarnation (p.anchor + p.threshold)) =
      { p with lastPass := some (p.anchor + p.threshold), passes := p.passes + 1 } := by
    simp only [PassMonitor.step, open_, bne_self_eq_false, Bool.or_false, h1, decide_false,
      Bool.false_eq_true, ↓reduceIte]
  rw [s1]
  simp only [PassMonitor.step, PassMonitor.anchor, Option.getD_some]
  simp only [PassMonitor.anchor] at h2
  simp only [h2, ↓reduceIte]
  exact open_

/-- A stall latches: only a supervised restart into a newer incarnation clears it. -/
theorem passMonitor_stall_latches (p : PassMonitor) (stalled : p.stalled = true)
    (e : MonitorEvent) (notRestart : ∀ i t, e ≠ .restart i t) : (p.step e).stalled = true := by
  cases e with
  | passCompleted i t => simp [PassMonitor.step, stalled]
  | access i => exact stalled
  | observe r =>
    cases r with
    | none => rfl
    | some t =>
      simp only [PassMonitor.step]
      split
      · rfl
      · exact stalled
  | restart i t => exact absurd rfl (notRestart i t)

/-- A restart into a newer incarnation starts fresh; one into the same or an older incarnation
is ignored, so stale handles never cross incarnations. -/
theorem passMonitor_restart (p : PassMonitor) (i t : Nat) :
    p.step (.restart i t) =
      if p.incarnation < i then { incarnation := i, started := t, threshold := p.threshold }
      else p := rfl

/-- Replaying monitor events is a left fold of single steps. -/
theorem passMonitor_run_cons (p : PassMonitor) (e : MonitorEvent) (es : List MonitorEvent) :
    PassMonitor.run p (e :: es) = PassMonitor.run (p.step e) es := rfl

/-- Regression: timer accesses without completed passes trip the monitor; a completed pass of
the current incarnation keeps it open; a delayed pass of the previous incarnation after a
restart is ignored. -/
theorem passMonitor_regression :
    let p : PassMonitor := ⟨1, 0, 10, none, 0, false⟩
    (p.run [.access 1, .access 1, .observe (some 11)]).stalled = true ∧
    (p.run [.passCompleted 1 10, .observe (some 11)]).stalled = false ∧
    (p.run [.restart 2 5, .passCompleted 1 6]).passes = 0 ∧
    (p.run [.restart 2 5, .passCompleted 2 6]).passes = 1 := by
  decide


/-! ### `authorityOnly`: every conjunct -/

/-- A Publish sink authority filter requires every conjunct: a valid, non-empty, non-wildcard
host and the wildcard service, instance, major and resource. -/
theorem authorityOnly_iff (u : Uri) :
    authorityOnly u = true ↔ validHost u.host = true ∧ u.host ≠ "" ∧ u.host ≠ "*" ∧
      u.service = 65535 ∧ u.instanceId = 65535 ∧ u.major = 255 ∧ u.resource = 65535 := by
  simp [authorityOnly, and_assoc]

/-- A valid named host with a non-wildcard service is not an authority-only sink. -/
theorem authorityOnly_service_required (u : Uri) (h : u.service ≠ 65535) :
    authorityOnly u = false := by
  simp [authorityOnly, h]

end UPProtocol.Execution.Streamer

namespace UPProtocol.Execution

private theorem hostChar_eq_basics (c : Char) :
    hostChar c = UPProtocol.Basics.UUri.hostChar c := by
  simp [hostChar, UPProtocol.Basics.UUri.hostChar, BEq.beq, Bool.or_assoc]

private theorem hostChar_slash : hostChar '/' = false := by decide

private theorem startsWith_lbracket_false (s : String) (c : Char) (cs : List Char)
    (h : s.toList = c :: cs) (hc : c ≠ '[') : s.startsWith "[" = false := by
  have hs : s = String.ofList (c :: cs) := by rw [← h, String.ofList_toList]
  subst hs
  simp [Ne.symm hc]

/-- Universal authority-validator equivalence between `Execution.validHost` and the
authority-side clauses of `UPProtocol.Basics.UUri.wellFormed`. -/
theorem validHost_eq_basics (s : String) :
    validHost s =
      (s.length ≤ 128 && (s.isEmpty || UPProtocol.Basics.UUri.hostOnly s) &&
        !s.toList.contains '/') := by
  unfold validHost
  dsimp only
  have hlen : s.toList.length = s.length := String.length_toList
  rw [hlen]
  cases hcs : s.toList with
  | nil =>
    have hs : s = "" := by rw [← String.ofList_toList (s := s), hcs]
    subst hs; decide
  | cons c cs =>
    have hne : s.isEmpty = false := by
      have hne0 : s ≠ "" := by
        intro heq; subst heq; simp at hcs
      simp [String.isEmpty, hne0]
    by_cases hstar : c = '*' ∧ cs = []
    · rcases hstar with ⟨rfl, rfl⟩
      have hs : s = "*" := by rw [← String.ofList_toList (s := s), hcs]
      subst hs
      have hsw : "*".startsWith "[" = false := startsWith_lbracket_false "*" '*' [] rfl (by decide)
      simp [UPProtocol.Basics.UUri.hostOnly, hsw, UPProtocol.Basics.UUri.anyAuthority]
    · by_cases hbr : c = '['
      · subst hbr
        simp [hne, Bool.and_assoc]
      · have hsw : s.startsWith "[" = false := startsWith_lbracket_false s c cs hcs hbr
        have hneStar : (s == UPProtocol.Basics.UUri.anyAuthority) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          subst heq
          simp [UPProtocol.Basics.UUri.anyAuthority] at hcs
          exact hstar ⟨hcs.1.symm, hcs.2⟩
        have hho : UPProtocol.Basics.UUri.hostOnly s = (c :: cs).all hostChar := by
          unfold UPProtocol.Basics.UUri.hostOnly
          simp only [hsw, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hneStar, hne,
            Bool.not_false, Bool.true_and, Bool.false_or, hcs]
          congr 1
          funext x
          exact (hostChar_eq_basics x).symm
        rw [hne, Bool.false_or, hho]
        have hmatch_rhs :
            (decide (s.length ≤ 128) && (c :: cs).all hostChar) =
              (decide (s.length ≤ 128) && (c :: cs).all hostChar && !(c :: cs).contains '/') := by
          cases hall : (c :: cs).all hostChar with
          | false => simp
          | true =>
            have hnoslash : '/' ∉ (c :: cs) := by
              intro hmem
              have hch := List.all_eq_true.mp hall '/' hmem
              rw [hostChar_slash] at hch
              cases hch
            simp [hnoslash]
        rw [← hmatch_rhs]
        cases cs with
        | nil =>
          have hcstar : c ≠ '*' := fun h => hstar ⟨h, rfl⟩
          split <;> simp_all
        | cons c2 cs2 =>
          split <;> simp_all

/-- Universal checked-use URI agreement: `Execution.Uri.valid` matches
`UPProtocol.Basics.UUri.wellFormed` on every `Execution.Uri`. -/
theorem Uri.valid_eq_basics (u : Uri) : u.valid = u.toBasics.wellFormed := by
  unfold Uri.valid UPProtocol.Basics.UUri.wellFormed Uri.toBasics
  rw [validHost_eq_basics u.host]
  have hinst : (u.instanceId != 0) =
      (⟨u.instanceId.toNat, u.instanceId.toNat_lt⟩ != (0 : UPProtocol.Basics.Id16)) := by
    by_cases h : u.instanceId = 0
    · rw [h]; decide
    · have hne : (⟨u.instanceId.toNat, u.instanceId.toNat_lt⟩ : UPProtocol.Basics.Id16) ≠ 0 := by
        intro heq
        apply h
        have h0 : u.instanceId.toNat = 0 := congrArg Fin.val heq
        exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
      have h1 : (u.instanceId != 0) = true := bne_iff_ne.mpr h
      have h2 : (⟨u.instanceId.toNat, u.instanceId.toNat_lt⟩ !=
          (0 : UPProtocol.Basics.Id16)) = true := bne_iff_ne.mpr hne
      rw [h1, h2]
  rw [hinst]
  cases decide (u.host.length ≤ 128) <;>
    cases (u.host.isEmpty || UPProtocol.Basics.UUri.hostOnly u.host) <;>
    cases u.host.toList.contains '/' <;>
    cases (⟨u.instanceId.toNat, u.instanceId.toNat_lt⟩ != (0 : UPProtocol.Basics.Id16)) <;>
    rfl


end UPProtocol.Execution

namespace UPProtocol.Execution.Streamer.Fenced

/-- Every matching child must be terminal and free of forward, active and reverse
custody before the physical ledger can drop the pair. -/
theorem child_release_evidence (gs : Grouped) (r : Route) (s : State) (i : Nat)
    (mem : (r,s) ∈ gs.states) (free : freeChild gs (r.id,i)) :
    (s.journal i).isSome ∧ i ∉ s.occupied ∧ s.activeSlot i = none ∧ s.busy ≠ some i := by
  simp only [freeChild, Bool.and_eq_true, List.all_eq_true] at free
  have h := free.2 (r,s) mem
  simpa [and_assoc] using h

/-- A terminal journal cannot release a still-owned child. -/
theorem held_keeps (gs : Grouped) (r : Reservation) (p : Nat × Nat)
    (mem : r ∈ gs.reservations) (hp : p ∈ r.pending) (held : freeChild gs p = false) :
    ∃ r' ∈ (reconcilePhysical gs).reservations, r'.ordinal = r.ordinal ∧ p ∈ r'.pending := by
  exact release_keeps gs (fun _ q => freeChild gs q) r mem p hp (by simp [held])

/-- Time regression cannot clear a latched stall by restarting. -/
theorem restart_order (p : PassMonitor) (n i t : Nat) (bad : t < n) :
    supervised p n (.restart i t) = (p,n) := by simp [supervised, bad]

/-- The worker's completed pass cannot mask a missed watchdog interval. -/
theorem pump_late (r : Route) (s : State) (b : Nat) (xs : List Input)
    (p : PassMonitor) (last now : Nat) (order : last ≤ now) (late : p.anchor + p.threshold < now) :
    (pumpPass r s b xs p last now).2.1.stalled = true := by
  simp [pumpPass, supervised, Nat.not_lt.mpr order, PassMonitor.step, late]
  split <;> rfl

/-- A cycle prevents even the provisional reservation. -/
theorem cyclic (xs : List Edge) (cap n : Nat) (e : Edge)
    (h : reaches xs e.input xs.length e.output) : reserveRoute xs cap n e = none := by
  simp [reserveRoute, h]

/-- Cancellation does not leave a reverse reservation. -/
theorem install_cancelled (xs : List Edge) (c n : Nat) (e : Edge) (b : Bool) :
    installRoute xs c n e b true = xs := by
  unfold installRoute
  split <;> simp

/-- Two authorized responders for the same owner must be the same node. -/
theorem sole_responder (o e c a b t s i n : Nat) (v : Bool) (x : Transit)
    (seen : List (Nat × Nat)) (ha : responder o e c a t s i n v x seen)
    (hb : responder o e c b t s i n v x seen) : a = b := by
  simp [responder] at ha hb
  grind

/-- Native loans do not enter a serialized conversion callback. -/
theorem no_handle (a b : UInt16) (pairs : List (UInt16 × UInt16)) (id n init k : Nat)
    (f : Bytes → Option (Bytes × Bytes)) :
    translateBody a b pairs (.native id n init k) f = none := rfl

/-- Every explicit cause preserves its original diagnostic. -/
theorem cause_preserved (why : Cause) :
    disposition (some why) false = .mapped why (code why) := rfl

/-- A physical owner blocks completion even when the parent already closed. -/
theorem drain_debt (s : Drain) (n : Nat) (debt : s.physical ≠ []) (live : s.final = none) :
    (removeRoute s s.generation n true).final = none := by simp [removeRoute, debt, live]

private def clock : PassMonitor := ⟨1,0,10,none,0,false⟩
private def path : Transit := ⟨3,4,10,5,[1]⟩
private def edge : Edge := ⟨1,2,0,3⟩
private def waiting : Drain := ⟨[edge],3,false,false,[1],[2],0,none⟩
#guard (supervised clock 0 (.passCompleted 1 11)).1.stalled
#guard !(supervised clock 0 (.passCompleted 1 10)).1.stalled
#guard reserveRoute [] 1 0 edge == none && reserveRoute [] 1 1 edge == some [edge]
#guard reserveRoute [edge] 2 2 ⟨2,1,1,4⟩ == none
#guard responder 2 1 1 2 15 0 0 1 true path []
#guard !responder 2 1 1 3 15 0 0 1 true path []
#guard !responder 2 1 1 2 16 0 0 1 true path []
#guard !responder 2 1 1 2 15 0 0 1 true path [(3,4)]
#guard (removeRoute waiting 3 7 true).wake && (removeRoute waiting 3 7 true).final == none
#guard removeRoute waiting 2 7 true == waiting
#guard disposition (some (.failed .dataLoss)) true == .unknownConfirmation
#guard translateBody 8 2 [(8,2)] (.serialized 8 [1]) (fun b => some (b,[1])) == none

/-- A split horizon prevents a port from becoming its own next hop. -/
theorem loopback_path (xs : List Edge) (p k : Nat) : reaches xs p k p = true := by
  cases k <;> simp [reaches]

/-- Neither public physical ingress path may advance a group or touch a child
unless the frame is a Publish from the configured source. -/
theorem physical_admission (gs : Grouped) (f : Frame) (cap : Nat → Capacity) (w : Option Nat)
    (owner : CounterOwner) (rev : Reverse) (bad : f.source ≠ gs.group.source ∨ f.kind ≠ .publish) :
    let a := stagePhysical gs f cap w owner rev
    let b := ingestPhysical gs f cap w owner rev
    a = b ∧ a.states = gs.states ∧ a.reservations = gs.reservations ∧ a.next = gs.next := by
  by_cases src : f.source = gs.group.source
  · have kind := bad.resolve_left (fun h => h src)
    have hk : (f.kind != .publish) = true := by
      revert kind
      cases f.kind <;> decide
    simp [stagePhysical, ingestPhysical, src, hk]
  · simp [stagePhysical, ingestPhysical, src]

/-- The physical and journal projections apply the same route transitions. -/
theorem physical_children (gs : Grouped) (f : Frame) (cap : Nat → Capacity) (w : Option Nat)
    (owner : CounterOwner) (rev : Reverse) :
    (ingestPhysical gs f cap w owner rev).states = (ingestGrouped gs f cap w owner rev).states ∧
    (ingestPhysical gs f cap w owner rev).next = (ingestGrouped gs f cap w owner rev).next := by
  unfold ingestPhysical ingestGrouped
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  simp_all [reconcilePhysical, Grouped.reconcile, Grouped.release, stagePhysical, List.map_map,
    Function.comp_def]

/-- An actual advance reserves that child's old ordinal, even if already journaled. -/
theorem actual_take (gs : Grouped) (f : Frame) (cap : Nat → Capacity) (w : Option Nat)
    (owner : CounterOwner) (rev : Reverse) (src : f.source = gs.group.source)
    (kind : f.kind = .publish) (r : Route) (s : State) (child : (r,s) ∈ gs.states)
    (took : (receiveFrame r s (.message f) (cap r.id) w owner rev).next = s.next + 1)
    (held : freeChild (stagePhysical gs f cap w owner rev) (r.id,s.next) = false) :
    ∃ a ∈ (ingestPhysical gs f cap w owner rev).reservations,
      a.ordinal = gs.next ∧ (r.id,s.next) ∈ a.pending := by
  simp only [ingestPhysical,src,kind,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  let moved := stagePhysical gs f cap w owner rev
  obtain ⟨a,mem,ord,hp⟩ : ∃ a ∈ moved.reservations, a.ordinal = gs.next ∧
      (r.id,s.next) ∈ a.pending := by
    have hs : ¬(f.source != gs.group.source) = true := by simp [src]
    have hk : ¬(f.kind != .publish) = true := by rw [kind]; decide
    simp only [moved,stagePhysical,ite_eq_right hs,ite_eq_right hk,
      List.mem_append,List.mem_singleton]
    refine ⟨_,Or.inr rfl,rfl,?_⟩
    refine List.mem_map.mpr ⟨((r,s),receiveFrame r s (.message f) (cap r.id) w owner rev),?_,rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(r,s),child,rfl⟩,by simp [took]⟩
  obtain ⟨b,hb,eq,mem'⟩ := held_keeps moved a _ mem hp held
  exact ⟨b,hb,eq.trans ord,mem'⟩

/-- Previously charged children use the same post-ingress release criterion. -/
theorem previous_take (gs : Grouped) (f : Frame) (cap : Nat → Capacity) (w : Option Nat)
    (owner : CounterOwner) (rev : Reverse) (a : Reservation) (p : Nat × Nat)
    (mem : a ∈ gs.reservations) (hp : p ∈ a.pending)
    (held : freeChild (ingestPhysical gs f cap w owner rev) p = false) :
    ∃ b ∈ (ingestPhysical gs f cap w owner rev).reservations,
      b.ordinal = a.ordinal ∧ p ∈ b.pending := by
  unfold ingestPhysical at held ⊢
  split <;> rename_i h <;> simp only [h,↓reduceIte] at held
  · exact ⟨a,mem,rfl,hp⟩
  split <;> rename_i h <;> simp only [h,↓reduceIte] at held
  · exact ⟨a,mem,rfl,hp⟩
  refine held_keeps (stagePhysical gs f cap w owner rev) a p ?_ hp held
  rename_i src
  simp only [stagePhysical,ite_eq_right src,ite_eq_right h]
  exact List.mem_append_left _ mem

/-- Physical worker steps retain each unreleased child under its original ordinal. -/
theorem worker_keeps (gs : Grouped) (child : Nat) (i : Input) (a : Reservation) (p : Nat × Nat)
    (mem : a ∈ gs.reservations) (hp : p ∈ a.pending)
    (held : freeChild (workerPhysical gs child i) p = false) :
    ∃ b ∈ (workerPhysical gs child i).reservations, b.ordinal = a.ordinal ∧ p ∈ b.pending :=
  held_keeps {childStep gs child i with reservations := gs.reservations} a p mem hp held

/-- A child's worker does not fabricate a new group admission. -/
theorem child_worker (gs : Grouped) (child : Nat) (i : Input) :
    (workerPhysical gs child i).next = gs.next := by
  simp [workerPhysical, reconcilePhysical, Grouped.release, childStep, Grouped.reconcile]
  split <;> rfl

/-- When reverse space is exhausted the ingress cannot be forwarded. -/
theorem reverse_full (a : Mandate) (xs : List ReverseRow) (x : Transit) (p n k h t s : Nat) :
    openReverse a xs x p n k 0 h t s = none := by simp [openReverse,guard]

/-- Retained outcomes never extend a busy or retry deadline. -/
theorem result_deadline (xs : List ReverseRow) (x : Transit) (g p id t : Nat) (u : UCode) :
    (rememberResult xs x g p id t u).map ReverseRow.deadline = xs.map ReverseRow.deadline := by
  simp only [rememberResult,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  split <;> rfl

/-- No directory handover can strand reverse debt. -/
theorem directory_debt (xs ys : List Edge) (auth : Bool) (o c e n k m : Nat) (s : Drain)
    (h : s.reverse ≠ []) : refreshRoutes xs ys auth o c e n k m s = xs := by
  simp [refreshRoutes,h]

/-- An older final report cannot retire the current generation. -/
theorem directory_stale (xs ys : List Edge) (auth : Bool) (o c e n k m : Nat) (s : Drain)
    (old : s.generation < e) : refreshRoutes xs ys auth o c e n k m s = xs := by
  simp [refreshRoutes, Nat.ne_of_lt old]

/-- Every successful replacement has the exact fenced, quiescent predecessor. -/
theorem directory_fence (xs ys : List Edge) (auth : Bool) (o c e n k m : Nat) (s : Drain)
    (changed : refreshRoutes xs ys auth o c e n k m s ≠ xs) :
    s.generation = e ∧ s.directory = xs ∧ (∀ a ∈ xs, a.generation = e) ∧
    s.closing ∧ s.wake = false ∧ s.final.isSome ∧ s.reverse = [] ∧ s.physical = [] ∧
    s.callbacks = 0 := by
  unfold refreshRoutes at changed
  split at changed
  · contradiction
  next h =>
    simp at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,gen⟩,dir⟩,edges⟩,closed⟩,asleep⟩,fin⟩,rev⟩,phys⟩,cb⟩,_⟩
    exact ⟨gen,dir,edges,closed,asleep,Option.isSome_iff_ne_none.mpr fin,rev,phys,cb⟩

private def sampleRoute : Route := {id := 1, source := ⟨"a",1,1,1,32768⟩}
#guard
  let g : Grouped := {group := ⟨sampleRoute.source,[sampleRoute]⟩,states := [(sampleRoute,{})]}
  let f : Frame := {id := ⟨28672,9223372036854775808⟩,kind := .notification,
                    source := sampleRoute.source}
  let t := stagePhysical g f (fun _ => .available) none .worker {}
  t.refused == 1 && t.reservations.isEmpty && t.states.all (fun x => x.2.next == 0)

private def discardedAtIngress : Grouped :=
  let g : Grouped := {group := ⟨sampleRoute.source,[sampleRoute]⟩,states := [(sampleRoute,{})]}
  let expired : Frame := {id := ⟨28672,9223372036854775808⟩,kind := .publish,
                          source := sampleRoute.source,ttl := 2}
  ingestPhysical g expired (fun _ => .available) (some 3) .worker {}
#guard discardedAtIngress.reservations == [⟨0,[(1,0)]⟩] &&
  discardedAtIngress.states.any (fun x => counter x.2 .expired == 1 && x.2.occupied == [0])
#guard (workerPhysical discardedAtIngress 1 {event := .release 0}).reservations.isEmpty
private def holding (owners : List Nat) : Grouped :=
  let lost : Final := .discarded ⟨1,.routeUnauthorized,.worker,none,none⟩
  { group := ⟨sampleRoute.source,[sampleRoute]⟩, next := 1, reservations := [⟨0,[(1,0)]⟩],
    states := [(sampleRoute,{occupied := owners, journal := fun _ => some lost})] }
#guard (holding [0]).reconcile.reservations == []
#guard (reconcilePhysical (holding [0])).reservations == [⟨0,[(1,0)]⟩]
#guard (reconcilePhysical (holding [])).reservations == []
private def auth : Mandate := ⟨2,3,3,true,0,2⟩
#guard openReverse auth [] path 2 0 1 1 2 9 1 == some [⟨path,3,2,0,15,none⟩]
#guard openReverse auth [] path 2 0 1 1 2 9 0 == none
#guard openReverse auth [⟨path,3,2,0,15,some .unavailable⟩] path 2 1 2 2 2 15 0 == none
#guard openReverse auth [] path 3 0 1 1 2 9 1 == none
private def drained := removeRoute {waiting with reverse := [], physical := []} 3 7 true
#guard refreshRoutes [edge] [] true 1 1 3 4 2 2 drained == []
#guard refreshRoutes [edge] [] true 1 1 3 4 2 2 {drained with generation := 2} == [edge]
#guard refreshRoutes [edge] [] true 1 1 3 4 2 2 {drained with directory := []} == [edge]
#guard refreshRoutes [edge] [] true 1 1 2 3 2 2 waiting == [edge]
#guard refreshRoutes [edge] [edge,⟨2,1,1,3⟩] true 1 1 2 3 2 2
  {waiting with reverse := [],physical := []} == [edge]

/-- Both settled and unsettled reservations occupy their slot through the deadline. -/
theorem retirement_exact (s : List ReverseRow) (r : ReverseRow) (t : Nat) :
    r ∈ retireReverse s t ↔ r ∈ s ∧ t ≤ r.deadline := by simp [retireReverse]

/-- Even the same port and wire ID cannot complete an unrelated reservation. -/
theorem stale_result (r : ReverseRow) (x : Transit) (g port id t : Nat) (u : UCode)
    (h : r.call ≠ x ∨ r.generation ≠ g) :
    rememberResult [r] x g port id t u = [r] := by
  rcases h with h | h <;> simp [rememberResult, h]

/-- A backward observation clock on an active incarnation's completed pass fails closed
just like `.observe` and `pumpPass`, preserving `recorded`. -/
theorem passCompleted_backward_clock_stalls (p : PassMonitor) (recorded t : Nat)
    (bad : t < recorded) :
    supervised p recorded (.passCompleted p.incarnation t) =
      (p.step (.observe none), recorded) ∧
    (supervised p recorded (.passCompleted p.incarnation t)).1.stalled = true := by
  simp [supervised, bad, PassMonitor.step]

/-- A stale incarnation's completed pass leaves both monitor and recorded clock unchanged,
even when its timestamp precedes `recorded`. -/
theorem passCompleted_stale_incarnation_ignored (p : PassMonitor) (recorded i t : Nat)
    (stale : i ≠ p.incarnation) :
    supervised p recorded (.passCompleted i t) = (p, recorded) := by
  simp [supervised, stale]

#guard
  let advanced := supervised clock 0 (.passCompleted 1 5)
  !advanced.1.stalled && advanced.2 == 5 &&
  (supervised advanced.1 advanced.2 (.passCompleted 1 0)).1.stalled &&
  (supervised advanced.1 advanced.2 (.passCompleted 1 0)).2 == 5 &&
  supervised advanced.1 advanced.2 (.passCompleted 1 0) ==
    supervised advanced.1 advanced.2 (.observe (some 0)) &&
  (supervised advanced.1 advanced.2 (.passCompleted 1 0)).1.stalled ==
    (pumpPass sampleRoute {} 1 [] advanced.1 advanced.2 0).2.1.stalled &&
  supervised advanced.1 advanced.2 (.passCompleted 0 0) == advanced

end UPProtocol.Execution.Streamer.Fenced
