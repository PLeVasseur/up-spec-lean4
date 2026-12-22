import UPProtocol.Spec.Execution.Streamer
import UPProtocol.Thm.Basics.UAttributes

/-!
# Reverse routing, transfer and gate races

## Main theorems
`UPProtocol.Execution.Uri.valid_iff_parts`, `UPProtocol.Execution.validHost_eq_basics`, and
`UPProtocol.Execution.Uri.valid_eq_basics` prove universal URI/host equivalence with
`UPProtocol.Basics.UUri.wellFormed`. `UPProtocol.Execution.Proto.uri_decode_equiv` and
`UPProtocol.Execution.Proto.status_decode_equiv` prove protobuf decode-equivalence of
`Execution.Proto` explicit-default writers through the `Basics.Proto` readers.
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

/-- Boundary regressions (`E11` / `B20`): wildcard `"*"`, and zero `instanceId` rejection
(128/129-character length and bracketed IPv6 host boundaries checked by `#guard` below). -/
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

/-- (`dsn~up-attributes-traceparent~3`, `LB-X1`):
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

/-- Full forwarding-path regression (`E04` / `B10` / `ODD-B-B02`):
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


/-! ## W0C-HAMMERFIX-A1 `H2-09`, `H3-07` -/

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
  · exact ⟨by assumption, ok⟩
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

/-- `H3-07` prong A (no defect): with no retained room the post-failure decision never retains,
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

/-- `H2-09` and `H3-07` prong B regression on the Hammer-2 fixture: the native frame needs as many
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

namespace Proto

private theorem varint_fuel_eq (k₁ k₂ n : Nat) (p₁ : 0 < k₁) (p₂ : 0 < k₂)
    (h₁ : n < 128 ^ k₁) (h₂ : n < 128 ^ k₂) :
    UPProtocol.Basics.Proto.varint k₁ n = UPProtocol.Basics.Proto.varint k₂ n := by
  induction k₁ generalizing k₂ n with
  | zero => omega
  | succ a ih =>
    cases k₂ with
    | zero => omega
    | succ b =>
      rw [UPProtocol.Basics.Proto.varint, UPProtocol.Basics.Proto.varint]
      split
      · rfl
      · rename_i hge
        have pa : 0 < a := by cases a <;> simp_all <;> omega
        have pb : 0 < b := by cases b <;> simp_all <;> omega
        rw [Nat.pow_succ] at h₁ h₂
        have ha : n / 128 < 128 ^ a := (Nat.div_lt_iff_lt_mul (k := 128) (by decide)).mpr h₁
        have hb : n / 128 < 128 ^ b := (Nat.div_lt_iff_lt_mul (k := 128) (by decide)).mpr h₂
        congr 1
        exact ih b (n / 128) pa pb ha hb

private theorem varint_eq_basics5 (n : Nat) (h : n < 128 ^ 5) :
    varint n = UPProtocol.Basics.Proto.varint 5 n :=
  varint_fuel_eq 10 5 n (by decide) (by decide) (by omega) h

private theorem string_round_trip_data (s : String) :
    UPProtocol.Basics.Proto.string? s.toUTF8.data.toList = some s := by
  unfold UPProtocol.Basics.Proto.string?
  have h : (⟨s.toUTF8.data.toList.toArray⟩ : ByteArray) = s.toByteArray := by
    cases hb : s.toByteArray
    simp [String.toUTF8, hb]
  rw [h]
  simp [String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

private theorem utf8_data_length (s : String) : s.toUTF8.data.toList.length = s.toUTF8.size := by
  cases s.toUTF8; simp [ByteArray.size]

private theorem fields_exec_scalar2 (k : Nat) (f : UPProtocol.Basics.Proto.Fields)
    (n : Nat) (tail : Bytes) (hn : n < 65536) :
    UPProtocol.Basics.Proto.fields? (some .current) (k + 1) f (scalar 2 n ++ tail) =
      UPProtocol.Basics.Proto.fields? (some .current) k { f with entity := some n } tail := by
  have hv5 := varint_eq_basics5 n (by omega)
  have hkey : varint (8 * 2) = [16] := by decide
  have hrv := UPProtocol.Basics.Proto.varint_inverse 5 n tail (by decide) (by omega)
  have h32 : n < 2^32 := by omega
  unfold scalar
  rw [hkey, hv5, List.append_assoc, List.singleton_append, UPProtocol.Basics.Proto.fields?]
  simp [UPProtocol.Basics.Proto.readVar, UPProtocol.Basics.Proto.keyValid,
    UPProtocol.Basics.Proto.maxField, UPProtocol.Basics.Proto.knownUriNumeric,
    UPProtocol.Basics.Proto.limit, hrv, h32, hn, guard]

private theorem fields_exec_scalar3 (k : Nat) (f : UPProtocol.Basics.Proto.Fields)
    (n : Nat) (tail : Bytes) (hn : n < 65536) :
    UPProtocol.Basics.Proto.fields? (some .current) (k + 1) f (scalar 3 n ++ tail) =
      UPProtocol.Basics.Proto.fields? (some .current) k { f with third := some n } tail := by
  have hv5 := varint_eq_basics5 n (by omega)
  have hkey : varint (8 * 3) = [24] := by decide
  have hrv := UPProtocol.Basics.Proto.varint_inverse 5 n tail (by decide) (by omega)
  have h32 : n < 2^32 := by omega
  unfold scalar
  rw [hkey, hv5, List.append_assoc, List.singleton_append, UPProtocol.Basics.Proto.fields?]
  simp [UPProtocol.Basics.Proto.readVar, UPProtocol.Basics.Proto.keyValid,
    UPProtocol.Basics.Proto.maxField, UPProtocol.Basics.Proto.knownUriNumeric,
    UPProtocol.Basics.Proto.limit, hrv, h32, hn, guard]

private theorem fields_exec_scalar4 (k : Nat) (f : UPProtocol.Basics.Proto.Fields)
    (n : Nat) (tail : Bytes) (hn : n < 256) :
    UPProtocol.Basics.Proto.fields? (some .current) (k + 1) f (scalar 4 n ++ tail) =
      UPProtocol.Basics.Proto.fields? (some .current) k { f with fourth := some n } tail := by
  have hv5 := varint_eq_basics5 n (by omega)
  have hkey : varint (8 * 4) = [32] := by decide
  have hrv := UPProtocol.Basics.Proto.varint_inverse 5 n tail (by decide) (by omega)
  have h32 : n < 2^32 := by omega
  unfold scalar
  rw [hkey, hv5, List.append_assoc, List.singleton_append, UPProtocol.Basics.Proto.fields?]
  simp [UPProtocol.Basics.Proto.readVar, UPProtocol.Basics.Proto.keyValid,
    UPProtocol.Basics.Proto.maxField, UPProtocol.Basics.Proto.knownUriNumeric,
    UPProtocol.Basics.Proto.limit, hrv, h32, hn, guard]

private theorem fields_exec_scalar5 (k : Nat) (f : UPProtocol.Basics.Proto.Fields)
    (n : Nat) (tail : Bytes) (hn : n < 65536) :
    UPProtocol.Basics.Proto.fields? (some .current) (k + 1) f (scalar 5 n ++ tail) =
      UPProtocol.Basics.Proto.fields? (some .current) k { f with fifth := some n } tail := by
  have hv5 := varint_eq_basics5 n (by omega)
  have hkey : varint (8 * 5) = [40] := by decide
  have hrv := UPProtocol.Basics.Proto.varint_inverse 5 n tail (by decide) (by omega)
  have h32 : n < 2^32 := by omega
  unfold scalar
  rw [hkey, hv5, List.append_assoc, List.singleton_append, UPProtocol.Basics.Proto.fields?]
  simp [UPProtocol.Basics.Proto.readVar, UPProtocol.Basics.Proto.keyValid,
    UPProtocol.Basics.Proto.maxField, UPProtocol.Basics.Proto.knownUriNumeric,
    UPProtocol.Basics.Proto.limit, hrv, h32, hn, guard]

private theorem scalar_length_ge_two (tag n : Nat) (htag : 8 * tag < 128) (hn : n < 128 ^ 5) :
    2 ≤ (scalar tag n).length := by
  unfold scalar
  rw [List.length_append, varint_eq_basics5 (8 * tag) (by omega), varint_eq_basics5 n hn]
  have h1 := UPProtocol.Basics.Proto.varint_pos_length 5 (8 * tag) (by decide)
  have h2 := UPProtocol.Basics.Proto.varint_pos_length 5 n (by decide)
  omega

private theorem blob_length_ge_two (tag : Nat) (bs : Bytes)
    (htag : 8 * tag + 2 < 128) (hlen : bs.length < 128 ^ 5) :
    2 ≤ (blob tag bs).length := by
  unfold blob
  rw [List.length_append, List.length_append,
    varint_eq_basics5 (8 * tag + 2) (by omega), varint_eq_basics5 bs.length hlen]
  have h1 := UPProtocol.Basics.Proto.varint_pos_length 5 (8 * tag + 2) (by decide)
  have h2 := UPProtocol.Basics.Proto.varint_pos_length 5 bs.length (by decide)
  omega

/-- Decoding `Execution.Proto.uri u` through `Basics.Proto.uri? .current` recovers `u.toBasics`
for every `Uri` whose UTF-8 authority fits in protobuf `int32` length. -/
theorem uri_decode_basics (u : Uri) (hhost : u.host.toUTF8.size < 2^31) :
    UPProtocol.Basics.Proto.uri? .current (uri u) = some u.toBasics := by
  cases u with
  | mk host svc inst maj res =>
    dsimp only at hhost
    let bs := host.toUTF8.data.toList
    have hlen : bs.length < 2^31 := by simpa [bs, utf8_data_length] using hhost
    let s2 := scalar 2 svc.toNat
    let s3 := scalar 3 inst.toNat
    let s4 := scalar 4 maj.toNat
    let s5 := scalar 5 res.toNat
    have hl2 : 2 ≤ s2.length :=
      scalar_length_ge_two 2 svc.toNat (by decide) (by have := svc.toNat_lt; omega)
    have hl3 : 2 ≤ s3.length :=
      scalar_length_ge_two 3 inst.toNat (by decide) (by have := inst.toNat_lt; omega)
    have hl4 : 2 ≤ s4.length :=
      scalar_length_ge_two 4 maj.toNat (by decide) (by have := maj.toNat_lt; omega)
    have hl5 : 2 ≤ s5.length :=
      scalar_length_ge_two 5 res.toNat (by decide) (by have := res.toNat_lt; omega)
    have hbl : 2 ≤ (blob 1 bs).length :=
      blob_length_ge_two 1 bs (by decide) (by omega)
    let tail := s2 ++ (s3 ++ (s4 ++ s5))
    have hfull : uri ⟨host, svc, inst, maj, res⟩ = blob 1 bs ++ tail := by
      simp [uri, bs, tail, s2, s3, s4, s5, List.append_assoc]
    have hfuel : 5 ≤ (blob 1 bs ++ tail).length := by
      simp only [tail, List.length_append]; omega
    obtain ⟨k, hk⟩ : ∃ k, (blob 1 bs ++ tail).length = k + 5 :=
      ⟨(blob 1 bs ++ tail).length - 5, by omega⟩
    unfold UPProtocol.Basics.Proto.uri?
    rw [hfull, hk]
    have hrb := UPProtocol.Basics.Proto.readBlock_inverse bs tail hlen
    rw [List.append_assoc] at hrb
    have hbv : varint bs.length = UPProtocol.Basics.Proto.varint 5 bs.length :=
      varint_eq_basics5 bs.length (by omega)
    have hbk : varint (8 * 1 + 2) = [10] := by decide
    have hstr : UPProtocol.Basics.Proto.string? bs = some host := string_round_trip_data host
    have hstep1 : UPProtocol.Basics.Proto.fields? (some .current) (k + 5) {} (blob 1 bs ++ tail) =
        UPProtocol.Basics.Proto.fields? (some .current) (k + 4) { host := some host } tail := by
      unfold blob
      rw [hbk, hbv, List.append_assoc, List.append_assoc, List.singleton_append]
      rw [UPProtocol.Basics.Proto.fields?]
      simp only [UPProtocol.Basics.Proto.readVar, show (10 : UInt8).toNat = 10 by decide,
        show 10 < 128 by decide, ↓reduceIte, Bind.bind, Option.bind_some,
        show UPProtocol.Basics.Proto.keyValid 10 = true by decide, guard, Pure.pure,
        show 10 / 8 = 1 by decide, show 10 % 8 = 2 by decide, hrb, hstr]
    rw [hstep1]
    dsimp only [tail, s2, s3, s4, s5]
    rw [fields_exec_scalar2 (k + 3) _ svc.toNat _ svc.toNat_lt]
    rw [fields_exec_scalar3 (k + 2) _ inst.toNat _ inst.toNat_lt]
    rw [fields_exec_scalar4 (k + 1) _ maj.toNat _ maj.toNat_lt]
    have h5 := fields_exec_scalar5 k
      { host := some host, entity := some svc.toNat, third := some inst.toNat,
        fourth := some maj.toNat } res.toNat [] res.toNat_lt
    rw [List.append_nil] at h5
    rw [h5]
    simp [UPProtocol.Basics.Proto.fields?, UPProtocol.Basics.Proto.convert?,
      UPProtocol.Basics.UUri.fromFields?, Uri.toBasics, svc.toNat_lt, inst.toNat_lt,
      maj.toNat_lt, res.toNat_lt]

/-- Explicit-default `Execution.Proto.uri` and default-eliding `Basics.Proto.uri` are
decode-equivalent under `Basics.Proto.uri? .current`. -/
theorem uri_decode_equiv (u : Uri) (hhost : u.host.toUTF8.size < 2^31) :
    UPProtocol.Basics.Proto.uri? .current (uri u) =
      UPProtocol.Basics.Proto.uri? .current (UPProtocol.Basics.Proto.uri u.toBasics) := by
  rw [uri_decode_basics u hhost, UPProtocol.Basics.Proto.uri_round_trip u.toBasics hhost]

private theorem readStatus_exec_details (ds : List Bytes) (acc : UPProtocol.Basics.Proto.UStatus)
    (fuel : Nat) (hfuel : (ds.flatMap (blob 3)).length ≤ fuel)
    (hdet : ∀ d ∈ ds, UPProtocol.Basics.Proto.anyValid d = true ∧ d.length < 2^31) :
    UPProtocol.Basics.Proto.readStatus fuel acc (ds.flatMap (blob 3)) =
      some { acc with details := acc.details ++ ds } := by
  induction ds generalizing acc fuel with
  | nil => simp [UPProtocol.Basics.Proto.readStatus]
  | cons d rest ih =>
    have ⟨hvalid, hlen⟩ := hdet d (by simp)
    have hrest : ∀ x ∈ rest, UPProtocol.Basics.Proto.anyValid x = true ∧ x.length < 2^31 :=
      fun x hx => hdet x (by simp [hx])
    have hblob3 : blob 3 d = 26 :: (UPProtocol.Basics.Proto.varint 5 d.length ++ d) := by
      unfold blob
      have hbk : varint (8 * 3 + 2) = [26] := by decide
      rw [hbk, varint_eq_basics5 d.length (by omega), List.singleton_append, List.cons_append]
    rw [List.flatMap_cons, hblob3, List.cons_append, List.append_assoc] at hfuel ⊢
    cases fuel with
    | zero => simp at hfuel
    | succ k =>
      have hrb := UPProtocol.Basics.Proto.readBlock_inverse d (rest.flatMap (blob 3)) hlen
      rw [List.append_assoc] at hrb
      have hstep : UPProtocol.Basics.Proto.readStatus (k + 1) acc
          (26 :: (UPProtocol.Basics.Proto.varint 5 d.length ++ (d ++ rest.flatMap (blob 3)))) =
          UPProtocol.Basics.Proto.readStatus k { acc with details := acc.details ++ [d] }
            (rest.flatMap (blob 3)) := by
        rw [UPProtocol.Basics.Proto.readStatus]
        simp [UPProtocol.Basics.Proto.readVar, UPProtocol.Basics.Proto.keyValid,
          UPProtocol.Basics.Proto.maxField, guard, hrb, hvalid]
      rw [hstep]
      have hk : (rest.flatMap (blob 3)).length ≤ k := by
        simp only [List.length_cons, List.length_append] at hfuel
        omega
      rw [ih { acc with details := acc.details ++ [d] } k hk hrest]
      simp [List.append_assoc]

/-- Decoding `Execution.Proto.status s` through `Basics.Proto.status?` recovers
`s.toReceived.toBasics` for every representable `Status`, including explicit `code = .ok`. -/
theorem status_decode_basics (s : Status)
    (hrep : UPProtocol.Basics.Proto.statusRepresentable s.toReceived.toBasics = true) :
    UPProtocol.Basics.Proto.status? (status s) = some s.toReceived.toBasics := by
  have ⟨hmsg, hdet⟩ := (UPProtocol.Basics.Proto.statusRepresentable_iff _).mp hrep
  cases s with
  | mk code msg details =>
    dsimp only [Status.toReceived, ReceivedStatus.toBasics, RawCode.ofUCode] at hmsg hdet ⊢
    have hcode_lt : code.toNat < 128 := by cases code <;> decide
    have hsc : scalar 1 code.toNat = [8, UInt8.ofNat code.toNat] := by
      unfold scalar varint
      simp [UPProtocol.Basics.Proto.varint, hcode_lt]
    have htoNat : (UInt8.ofNat code.toNat).toNat = code.toNat := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hint : UPProtocol.Basics.Proto.int32? code.toNat =
        some (UPProtocol.Basics.Proto.ofUCode code) := by
      unfold UPProtocol.Basics.Proto.int32? UPProtocol.Basics.Proto.ofUCode
      have h31 : code.toNat < 2^31 := by omega
      simp [h31]
    let tail := msg.toList.flatMap (fun m => blob 2 m.toUTF8.data.toList) ++
      details.flatMap (blob 3)
    have hst : status ⟨code, msg, details⟩ = 8 :: UInt8.ofNat code.toNat :: tail := by
      simp [status, hsc, tail]
    unfold UPProtocol.Basics.Proto.status?
    rw [hst]
    simp only [List.length_cons]
    have hstep1 : UPProtocol.Basics.Proto.readStatus (tail.length + 1 + 1) { code := 0 }
        (8 :: UInt8.ofNat code.toNat :: tail) =
        UPProtocol.Basics.Proto.readStatus (tail.length + 1)
          { code := UPProtocol.Basics.Proto.ofUCode code } tail := by
      rw [UPProtocol.Basics.Proto.readStatus]
      simp only [UPProtocol.Basics.Proto.readVar, show (8 : UInt8).toNat = 8 by decide,
        show 8 < 128 by decide, ↓reduceIte, Bind.bind, Option.bind_some,
        show UPProtocol.Basics.Proto.keyValid 8 = true by decide, guard, Pure.pure,
        show 8 / 8 = 1 by decide, show 8 % 8 = 0 by decide,
        UPProtocol.Basics.Proto.readU64, htoNat, hcode_lt, Option.filter,
        decide_eq_true (show code.toNat < 2^64 by omega), hint]
    rw [hstep1]
    cases msg with
    | none =>
      simp only [tail, Option.toList_none, List.flatMap_nil, List.nil_append]
      rw [readStatus_exec_details details _ _ (by omega) hdet]
      simp
    | some m =>
      have hm : m.toUTF8.size < 2^31 := hmsg m rfl
      let mbs := m.toUTF8.data.toList
      have hml : mbs.length < 2^31 := by simpa [mbs, utf8_data_length] using hm
      have hblob2 : blob 2 mbs = 18 :: (UPProtocol.Basics.Proto.varint 5 mbs.length ++ mbs) := by
        unfold blob
        have hbk : varint (8 * 2 + 2) = [18] := by decide
        rw [hbk, varint_eq_basics5 mbs.length (by omega), List.singleton_append, List.cons_append]
      have hrb := UPProtocol.Basics.Proto.readBlock_inverse mbs (details.flatMap (blob 3)) hml
      rw [List.append_assoc] at hrb
      have hstr : UPProtocol.Basics.Proto.string? mbs = some m := string_round_trip_data m
      have htail_eq : tail = 18 :: (UPProtocol.Basics.Proto.varint 5 mbs.length ++
          (mbs ++ details.flatMap (blob 3))) := by
        simp only [tail, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change blob 2 mbs ++ details.flatMap (blob 3) = _
        rw [hblob2, List.cons_append, List.append_assoc]
      rw [htail_eq]
      have hstep2 : UPProtocol.Basics.Proto.readStatus
          ((18 :: (UPProtocol.Basics.Proto.varint 5 mbs.length ++
            (mbs ++ details.flatMap (blob 3)))).length + 1)
          { code := UPProtocol.Basics.Proto.ofUCode code }
          (18 :: (UPProtocol.Basics.Proto.varint 5 mbs.length ++
            (mbs ++ details.flatMap (blob 3)))) =
          UPProtocol.Basics.Proto.readStatus
            ((18 :: (UPProtocol.Basics.Proto.varint 5 mbs.length ++
              (mbs ++ details.flatMap (blob 3)))).length)
            { code := UPProtocol.Basics.Proto.ofUCode code, message := some m }
            (details.flatMap (blob 3)) := by
        rw [UPProtocol.Basics.Proto.readStatus]
        simp only [UPProtocol.Basics.Proto.readVar, show (18 : UInt8).toNat = 18 by decide,
          show 18 < 128 by decide, ↓reduceIte, Bind.bind, Option.bind_some,
          show UPProtocol.Basics.Proto.keyValid 18 = true by decide, guard, Pure.pure,
          show 18 / 8 = 2 by decide, show 18 % 8 = 2 by decide,
          show (2 : Nat) ≠ 1 by decide, hrb, hstr]
      rw [hstep2]
      rw [readStatus_exec_details details _ _ (by simp [List.length_append]; omega) hdet]
      simp

/-- Explicit-default `Execution.Proto.status` and default-eliding `Basics.Proto.status` are
decode-equivalent under `Basics.Proto.status?`. -/
theorem status_decode_equiv (s : Status)
    (hrep : UPProtocol.Basics.Proto.statusRepresentable s.toReceived.toBasics = true) :
    UPProtocol.Basics.Proto.status? (status s) =
      UPProtocol.Basics.Proto.status? (UPProtocol.Basics.Proto.status s.toReceived.toBasics) := by
  have ⟨hmsg, hdet⟩ := (UPProtocol.Basics.Proto.statusRepresentable_iff _).mp hrep
  rw [status_decode_basics s hrep,
    UPProtocol.Basics.Proto.status_round_trip s.toReceived.toBasics hmsg hdet]

end Proto

end UPProtocol.Execution
