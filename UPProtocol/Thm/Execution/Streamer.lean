import UPProtocol.Spec.Execution.Streamer
import UPProtocol.Thm.Basics.UAttributes

/-!
# Reverse routing, transfer and gate races

## Main theorems
`UPProtocol.Execution.Uri.valid_iff_parts` characterizes checked execution URI validity.
`unreserved_loss`, `ingest_unreserved_request_generated`, and `ingest_unreserved_request_gen_failed`
bind RPC error generation evidence to the journal and unreserved event log.
`traceValid_iff_basics` proves universal traceparent equivalence with `UPProtocol.Basics`.
`transfer_faithfulUnder`, `corrupt_conversion_rejected`, and
`streamer_metadata_forwarding_regression`
establish semantic metadata conversion preservation under route-bound `MetadataSemantics` across
the full forwarding path (see also `reachable_forwarded_faithfulUnder` in `Conservation`). The small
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

/-- A checked transfer preserves the carrier and uses at most one copy with no decoding. -/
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

/-- No frame admitted for forwarding can bypass the common decoded shape checks. -/
theorem admitted_shape (r : Route) (f : Frame) (ok : limits r f = none) :
    f.id.valid ∧ f.trace.all traceValid ∧ shape f := by
  unfold limits limitsUnder at ok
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

/-- Every fresh unreserved request loss records exactly one skip, for any selected cause. -/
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
    let a : ErrorReply := ⟨(r.id, i), f.id, u, r.source, f.priority, f.ttl, code c⟩
    t.busy = some i ∧
      t.journal i = some (.discarded ⟨r.id, c, .worker, some ⟨some a, .sent⟩⟩) ∧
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

/-- An admitted frame (its static limits passed) always has a semantic metadata witness: sound
reuse of eligible bytes or an actual specified meaning- and context-preserving conversion. -/
theorem admitted_witnessed (r : Route) (f : Frame) (ok : limits r f = none) :
    witnessed (transfer r f) = true ∧ witnessedUnder r.semantics r (transfer r f) = true := by
  unfold limits limitsUnder at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · rename_i _ _ hreu
        split at ok
        · cases ok
        · rename_i hsound
          simp [witnessed, witnessedUnder, transfer, transferUnder, hreu,
            show reuseSound r.semantics r f = true by simpa using hsound]
      · rename_i _ _ hreu
        cases hc : f.metadata.conversion with
        | none => simp [hc] at ok
        | some out =>
          simp only [hc] at ok
          split at ok
          · cases ok
          · rename_i hsound
            simp [witnessed, witnessedUnder, transfer, transferUnder, hreu, hc,
              show conversionSound r.semantics r f out = true by simpa using hsound]

/-- A completed `.success` of an invoked ticket carrying a faithful transfer is ALWAYS final,
even if the gate closed or the TTL passed while submit was in progress
(`req~up-streamer-dispatch-obligations~2`, `req~up-streamer-refusal-cause-precedence~2`). -/
theorem commit (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat) (v : Reverse)
    (invoked : t.stage = .invoked) (fresh : s.journal i = none)
    (hfaithful : faithfulUnder r.semantics r t.frame t.carrier = true) :
    let u := returned r s i t w .success v
    u.journal i = some (.forwarded t.carrier) ∧ u.physical = s.physical ++ [i] ∧
      u.violations = s.violations ∧ u.pending i = none := by
  simp [returned, invoked, settle, fresh, hfaithful]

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
    s.journal 0 = some (.discarded ⟨4, .malformed, .primitive, none⟩) ∧ s.busy = none := by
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
      (if input.metadata.reusable then input.metadata.raw
       else input.metadata.conversion.getD []) = true
  · simp [hc]
  · simp [Bool.eq_false_iff.mpr hc]

/-- Faithfulness needs a witness: an ineligible header with no specified conversion
admits no faithful transfer at all, so the absent-conversion default cannot pass. -/
theorem no_default_conversion (route : Route) (input : Frame) (out : Transfer)
    (ineligible : input.metadata.reusable = false) (absent : input.metadata.conversion = none)
    (same : out.frame = input) : faithful route input out = false := by
  subst same
  simp [faithful, faithfulUnder, witnessedUnder, ineligible, absent]

/-- An ineligible header with a specified conversion is converted even on an equal layout.
The transfer retains its payload and context and drops a stale claim. -/
theorem convert_required (route : Route) (input : Frame) (bytes : Bytes)
    (bad : input.metadata.reusable = false) (change : input.metadata.changed)
    (can : input.metadata.conversion = some bytes) :
    let out := transfer route input
    out.converted ∧ out.metadata = bytes ∧ out.claimed = false ∧
      out.frame.protection = input.protection ∧ out.frame.payload = input.payload := by
  simp [transfer, transferUnder, bad, change, can]

/-- Lack of conversion is refused as `.metadata` after earlier checks. -/
theorem metadata_refusal (route : Route) (input : Frame)
    (src : input.source = route.source) (checked : envelope input)
    (fits : width input ≤ route.envelopeSlots)
    (bad : input.metadata.reusable = false) (missing : input.metadata.conversion = none) :
    limits route input = some .metadata := by
  simp [limits, limitsUnder, src, checked, Nat.not_lt.mpr fits, bad, missing]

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
zero loss, zero violation and zero RPC error. -/
theorem handoff_clock :
    let late := run r [take, beginSend, { event := .finish 0 .success, wall := some 4 }]
    late.physical = [0] ∧ late.violations = [] ∧ counter late .expired = 0 ∧
    late.journal 0 = some (.forwarded (transfer r f)) ∧ late.busy = none := by decide

/-- A frame this route does not reserve leaves the route state untouched, whatever
its gate, capacity or retention: no slot is taken and no route counter moves. -/
theorem foreign_untouched (r : Route) (s : State) (f : Frame) (cap : Capacity)
    (wall : Option Nat) (who : CounterOwner) (rev : Reverse) (other : f.source ≠ r.source) :
    receiveFrame r s (.message f) cap wall who rev = s := by
  simp [receiveFrame, foreign, reserves, other]

/-- A frame no route reserves is counted once Streamer-wide with explicit generation evidence;
every route is unchanged (`04:STR-03`). -/
theorem ingest_unreserved (st : Streamer) (f : Frame) (cap : Capacity) (wall : Option Nat)
    (who : CounterOwner) (rev : Reverse) (none_ : ∀ x ∈ st.routes, reserves x.1 f = false) :
    let t := ingest st f cap wall who rev
    t.routes = st.routes ∧ t.unreserved = st.unreserved + 1 ∧
      t.unsentRpc = st.unsentRpc + (if f.kind = .request then 1 else 0) ∧
      t.unreservedLog = st.unreservedLog ++ [unreservedEvent st.unreserved f rev] := by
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
(`Internal`), preempting closed-gate `.failed.unavailable`. -/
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
with zero loss, zero violations and zero RPC errors. -/
theorem late_success_commits_cleanly :
    let rt : Route := { id := 1, source := src }
    let s := run rt [take, beginSend, { event := .finish 0 .success, wall := some 4 }]
    s.physical = [0] ∧ s.violations = [] ∧ s.busy = none ∧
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

/--  (`dsn~dispatcher-rpc-error-commstatus-permission-denied~3`,
`dsn~dispatcher-rpc-error-commstatus-internal~3`):
1. An unexpired RPC request on an open route where route authorization is denied maps to
   `UCode.permissionDenied` (not `Internal` or `InvalidArgument`).
2. An otherwise unmapped send failure such as `UCode.outOfRange` maps to `UCode.internal`, while
   `UCode.unknown` stays `UCode.unknown`. -/
theorem route_permission_denied_and_internal_fallback :
    let deniedRt : Route := { r with routeAuthorized := false }
    let s := run deniedRt [{ take with wall := some 0 }]
    causeAndCode s = some (.routeUnauthorized, some .permissionDenied) ∧
    code .routeUnauthorized = .permissionDenied ∧
    code (.failed .outOfRange) = .internal ∧
    code (.failed .unknown) = .unknown := by decide

/-! ## Track B Wave TB-1 Theorems (`LB-X1`, `04:STR-01`, `04:STR-02`, `04:STR-03`, Stage 5 `~2`) -/

/-- (`04:STR-01`, `LB-X1`): Streamer traceparent validation agrees identically with
`UPProtocol.Basics.traceValue` for every string, preserving the allowed empty string. -/
theorem traceValid_iff_basics (s : String) :
    traceValid s = (s.isEmpty || UPProtocol.Basics.traceValue s) := by
  simp [traceValid, UPProtocol.Basics.traceValueOptional,
    UPProtocol.Basics.traceValue_eq_knownPrefix, UPProtocol.Basics.traceValueKnownPrefix]

/-- (`04:STR-01`): Controls, spaces, newlines, NUL, and version-`00` extensions are rejected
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

/-- (`04:STR-02`, `req~up-streamer-carrier-metadata-conversion-meaning-preserved~1`,
`req~up-streamer-carrier-metadata-conversion-context-preserved~1`,
`req~up-streamer-carrier-metadata-conversion-no-protection-claim-on-input-change~1`):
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
  have hmeta :
      (input.metadata.reusable = true → reuseSound sem route input = true) ∧
      (input.metadata.reusable = false →
        ∃ bytes, input.metadata.conversion = some bytes ∧
          conversionSound sem route input bytes = true) := by
    unfold limitsUnder at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · split at ok
        · rename_i _ _ hreu
          split at ok
          · cases ok
          · rename_i hsound
            exact ⟨fun _ => by simpa using hsound, fun h => by simp [h] at hreu⟩
        · rename_i _ _ hreu
          cases hc : input.metadata.conversion with
          | none => simp [hc] at ok
          | some bytes =>
            simp only [hc] at ok
            split at ok
            · cases ok
            · rename_i hsound
              exact ⟨fun h => by simp [h] at hreu, fun _ => ⟨bytes, rfl, by simpa using hsound⟩⟩
  cases hr : input.metadata.reusable with
  | true =>
    have hs := hmeta.1 hr
    simp only [reuseSound, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
    refine ⟨?_, ?_, ?_⟩
    · simp [faithfulUnder, witnessedUnder, transferUnder, hr, reuseSound, hs.1, hs.2]
    · simp [transferUnder, hr, hs.1]
    · intro hchg; simp [transferUnder, hr, hs.2] at hchg
  | false =>
    obtain ⟨bytes, hc, hs⟩ := hmeta.2 hr
    simp only [conversionSound, beq_iff_eq] at hs
    refine ⟨?_, ?_, ?_⟩
    · by_cases hchg :
          sem.coveredInputChanged input.layout input.metadata.raw route.outputLayout bytes = true
      · simp [faithfulUnder, witnessedUnder, transferUnder, hr, hc, conversionSound, hs, hchg]
      · have hchgF :
            sem.coveredInputChanged input.layout input.metadata.raw route.outputLayout bytes =
              false := Bool.eq_false_iff.mpr hchg
        simp [faithfulUnder, witnessedUnder, transferUnder, hr, hc, conversionSound, hs, hchgF]
    · simp [transferUnder, hr, hc, hs]
    · intro hchg
      simp [transferUnder, hr, hc] at hchg
      simp [transferUnder, hr, hc, hchg]

/-- (`04:STR-02`): A conversion outputting bytes whose decoded egress `(meaning, protection)`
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
  · simp [limitsUnder, src, checked, Nat.not_lt.mpr fits, ineligible, conv, hcs]
  · simp [witnessedUnder, transferUnder, ineligible, conv, hcs]
  · simp [faithfulUnder, witnessedUnder, transferUnder, ineligible, conv, hcs]

/-- (`04:STR-02`, C3 regression): With `raw = [1]`, `meaning = [1]`, `parses = false`, and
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
    sLate.physical = [0] ∧ sLate.violations = [] ∧ counter sLate .expired = 0 ∧
    sLate.journal 0 = some (.forwarded (transfer rt goodConv)) ∧
    refusal rt false (some 4) badC3 = some .expired ∧
    refusal rt false none badC3 = some .clock ∧
    refusal rt true (some 0) badC3 = some .gated ∧
    refusal rt false (some 0) badC3 = some .metadata := by decide

/-- (`04:STR-03`): An unreserved answerable RPC request with an available response-ID source
records exactly one generation attempt with the constructed correlated `ErrorReply` and
`InvalidArgument` status, zero transport calls, one unsent report, and zero route changes. -/
theorem ingest_unreserved_request_generated (st : Streamer) (req : Frame) (sink : Uri)
    (cap : Capacity) (wall : Option Nat) (who : CounterOwner) (rev : Reverse)
    (none_ : ∀ x ∈ st.routes, reserves x.1 req = false)
    (kind : req.kind = .request) (idOk : rev.idSourceAvailable = true)
    (ans : answerable req = true) (hsink : req.sink = some sink) :
    let t := ingest st req cap wall who rev
    let expectedReply : ErrorReply :=
      ⟨(0, st.unreserved), req.id, sink, req.source, req.priority, req.ttl, .invalidArgument⟩
    let expectedEv : UnreservedEvent :=
      ⟨st.unreserved, true, some (.generated expectedReply), 0, 1⟩
    t.routes = st.routes ∧ t.unreserved = st.unreserved + 1 ∧
      t.unsentRpc = st.unsentRpc + 1 ∧
      t.unreservedLog = st.unreservedLog ++ [expectedEv] := by
  have hany : st.routes.any (fun x => reserves x.1 req) = false := by
    rw [List.any_eq_false]; intro x mem; simp [none_ x mem]
  simp [ingest, hany, unreservedEvent, attemptUnreservedError, kind, idOk, ans, hsink, code]

/-- (`04:STR-03`): An unreserved RPC request whose generation fails (unavailable response-ID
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
      ⟨st.unreserved, true, some (.failed rev.idSourceAvailable (answerable req)), 0, 1⟩
    t.routes = st.routes ∧ t.unreserved = st.unreserved + 1 ∧
      t.unsentRpc = st.unsentRpc + 1 ∧
      t.unreservedLog = st.unreservedLog ++ [expectedEv] := by
  have hany : st.routes.any (fun x => reserves x.1 req) = false := by
    rw [List.any_eq_false]; intro x mem; simp [none_ x mem]
  rcases noGen with hid | hans
  · simp [ingest, hany, unreservedEvent, attemptUnreservedError, kind, hid]
  · simp [ingest, hany, unreservedEvent, attemptUnreservedError, kind, hans]

/-- (`04:STR-03`, generation-failure contrast): When the response-ID source is unavailable on a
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

-- Concrete Stage 5 `#guard`s for `req~up-streamer-refusal-cause-precedence~2` & `04:STR-03`.
#guard (match (run r [take, beginSend, close,
    { event := .finish 0 (.failure .invalidArgument) }]).journal 0 with
  | some (.discarded l) => l.cause == .gatedFailed .invalidArgument
  | _ => false) = true
#guard (ingest { routes := [(r, {})] }
    { f with source := ⟨"other", 10, 1, 1, 0⟩ } .available (some 0) .worker {}).unreservedLog =
  [⟨0, true, some (.generated ⟨(0, 0), f.id, ⟨"b", 5, 1, 1, 1⟩, ⟨"other", 10, 1, 1, 0⟩,
    f.priority, f.ttl, .invalidArgument⟩), 0, 1⟩]
#guard (ingest { routes := [(r, {})] }
    { f with source := ⟨"other", 10, 1, 1, 0⟩ } .available (some 0) .worker
    { idSourceAvailable := false }).unreservedLog =
  [⟨0, true, some (.failed false true), 0, 1⟩]
#guard (ingest { routes := [(r, {})] }
    { f with kind := .publish, source := ⟨"other", 10, 1, 1, 32768⟩, sink := none }
    .available (some 0) .worker {}).unreservedLog =
  [⟨0, false, none, 0, 0⟩]

end UPProtocol.Execution.Streamer
