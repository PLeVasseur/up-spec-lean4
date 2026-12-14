import UPProtocol.Spec.Execution.Streamer

/-!
# Reverse routing, transfer and gate races

## Main theorems
 `unreserved_loss` binds the report to the real journal. The small traces below
exercise expiry precedence, absent messages and in-progress submissions.

## up-spec References
* up-l2/dispatchers/README.adoc:70-97,133-216,317-370,386-441
  (`dsn~dispatcher-rpc-error-commstatus-permission-denied~3`,
  `dsn~dispatcher-rpc-error-commstatus-internal~3`)
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:95-108,271-283,390-448,469-617
* up-l2/streamer/workers-and-route-gates.adoc:431-455,628
* up-l2/streamer/egress-metadata-and-invariants.adoc:24-59,139-199,525-550,724-759
* up-l2/streamer/per-frame-checks-and-filters.adoc:52-70,315-334,376,831
-/

namespace UPProtocol.Execution.Streamer

/-- A checked transfer preserves the carrier and uses at most one copy with no decoding. -/
theorem copy_bound (r : Route) (f : Frame) :
    (transfer r f).frame = f ∧ (transfer r f).copies ≤ 1 ∧
    (transfer r f).layout = r.outputLayout ∧ (transfer r f).decoded = false := by
  simp [transfer]
  split <;> decide

/-- The strict choice respects both ends of the Streamer window and refuses at +1. -/
theorem expiry_window (f : Frame) (now : Nat) (pos : f.ttl ≠ 0) :
    let last := f.id.created + f.ttl.toNat
    (now ≤ last → expiry f (some now) = none) ∧
      expiry f (some (last + 1)) = some .expired ∧
      (last + 2 ≤ now → expiry f (some now) = some .expired) := by
  simp [expiry, pos]
  omega

/-- Exhaustive refusal precedence table (`req~up-streamer-refusal-cause-precedence~1`):
1. Expiry (`expired`, `DeadlineExceeded`) beats unreadable clock, gate and all static limits.
2. Unreadable clock (`clock`, `Internal`) beats closed gate and all static limits.
3. Closed gate (`gated`, `Unavailable`) beats static limits when time is admissible.
4. Otherwise static `limits r f` governs. -/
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
  unfold limits at ok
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
  · have valid : answerable f := by simp [attempts] at can; exact can.1.1.1.2
    cases h : f.sink <;> simp [report, can, valid, h] <;>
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

/-- An admitted frame (its static limits passed) always has a metadata witness: reuse
of eligible bytes or an actual specified conversion. -/
theorem admitted_witnessed (r : Route) (f : Frame) (ok : limits r f = none) :
    witnessed (transfer r f) = true := by
  have hm : f.metadata.reusable = true ∨ f.metadata.conversion.isSome = true := by
    unfold limits at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · split at ok
        · cases ok
        · rename_i _ _ h
          cases hr : f.metadata.reusable
          · right
            cases hc : f.metadata.conversion <;> simp_all
          · left; rfl
  cases hr : f.metadata.reusable with
  | true => simp [witnessed, transfer, hr]
  | false =>
    have hc : f.metadata.conversion.isSome = true := by simpa [hr] using hm
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hc
    simp [witnessed, transfer, hr, hc']

/-- A completed `.success` of an admitted frame is ALWAYS final, even if the gate closed or the
TTL passed while submit was in progress (`per-frame-checks-and-filters.adoc:364-366`). -/
theorem commit (r : Route) (s : State) (i : Nat) (t : Ticket) (w : Option Nat) (v : Reverse)
    (invoked : t.stage = .invoked) (fresh : s.journal i = none)
    (admitted : limits r t.frame = none) :
    let u := returned r s i t w .success v
    u.journal i = some (.forwarded (transfer r t.frame)) ∧ u.physical = s.physical ++ [i] ∧
      u.violations = s.violations ∧ u.pending i = none := by
  simp [returned, invoked, settle, fresh, admitted_witnessed r t.frame admitted]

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

/-- The conversion implementation refines the separate observed-carrier predicate. -/
theorem transfer_faithful (route : Route) (input : Frame) (admitted : limits route input = none) :
    faithful route input (transfer route input) = true := by
  have w := admitted_witnessed route input admitted
  unfold faithful
  rw [w]
  simp [transfer]

/-- Faithfulness needs a witness: an ineligible header with no specified conversion
admits no faithful transfer at all, so the absent-conversion default cannot pass. -/
theorem no_default_conversion (route : Route) (input : Frame) (out : Transfer)
    (ineligible : input.metadata.reusable = false) (absent : input.metadata.conversion = none)
    (same : out.frame = input) : faithful route input out = false := by
  subst same
  simp [faithful, witnessed, ineligible, absent]

/-- An ineligible header with a specified conversion is converted even on an equal layout.
The transfer retains its payload and context and drops a stale claim. -/
theorem convert_required (route : Route) (input : Frame) (bytes : Bytes)
    (bad : input.metadata.reusable = false) (change : input.metadata.changed)
    (can : input.metadata.conversion = some bytes) :
    let out := transfer route input
    out.converted ∧ out.metadata = bytes ∧ out.claimed = false ∧
      out.frame.protection = input.protection ∧ out.frame.payload = input.payload := by
  simp [transfer, bad, change, can]

/-- Lack of conversion is the only metadata refusal after earlier checks. -/
theorem metadata_refusal (route : Route) (input : Frame)
    (src : input.source = route.source) (checked : envelope input)
    (fits : width input ≤ route.envelopeSlots)
    (bad : input.metadata.reusable = false) (missing : input.metadata.conversion = none) :
    limits route input = some .metadata := by
  simp [limits, src, checked, Nat.not_lt.mpr fits, bad, missing]

/-- Corrupting the protected context violates carrier fidelity on every binding. -/
theorem context_required (route : Route) (input : Frame) (out : Transfer)
    (bad : out.frame.protection ≠ input.protection) : faithful route input out = false := by
  have ne : out.frame ≠ input := fun h => bad (congrArg Frame.protection h)
  simp [faithful, ne]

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

/-- A frame no route reserves is counted once Streamer-wide; every route is unchanged. -/
theorem ingest_unreserved (st : Streamer) (f : Frame) (cap : Capacity) (wall : Option Nat)
    (who : CounterOwner) (rev : Reverse) (none_ : ∀ x ∈ st.routes, reserves x.1 f = false) :
    let t := ingest st f cap wall who rev
    t.routes = st.routes ∧ t.unreserved = st.unreserved + 1 ∧
      t.unsentRpc = st.unsentRpc + (if f.kind = .request then 1 else 0) := by
  have : st.routes.any (fun x => reserves x.1 f) = false := by
    rw [List.any_eq_false]; intro x mem; simp [none_ x mem]
  simp [ingest, this]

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

end UPProtocol.Execution.Streamer
