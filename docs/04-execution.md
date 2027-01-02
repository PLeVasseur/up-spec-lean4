# Execution guide

Start with the [neutral examples](../UPProtocol/Examples/Execution.lean).
Each trace starts from a small deployment and checks the result of changing an event,
a clock sample or a policy. The [specifications](../UPProtocol/Spec/Execution.lean) and
[proofs](../UPProtocol/Thm/Execution.lean) use the namespace `UPProtocol.Execution`.
The [profile examples](../UPProtocol/Examples/Profile.lean) have their own imports.

This Lean suite targets the sealed Stage 5 up-spec tree
`44d43ce34f28020c1a7d0ea400c6d661fe86c2ba`. The rule IDs below refer to that tree, and file
paths in the rule references are relative to it. These finite models carry zero SDK credit.

## Neutral RPC from creation to disposal

### Addresses and status (04:WIRE-01)

[Wire](../UPProtocol/Spec/Execution/Wire.lean) checks decoded addresses.
`Uri.valid` requires a nonzero instance and `validHost` checks host syntax and the
128-character limit. `Uri.checked` returns a value with proof of validity. A valid pattern
can still contain wildcards. `Uri.topic` requires a concrete topic.
See `Uri.valid_iff_parts` and `basics/uri.adoc` under
`dsn~uri-authority-name-length-reject~1` and `dsn~uri-host-only-reject~2`.

`RawCode` preserves signed 32-bit values. An absent response status defaults to zero.
A supplied 17 or −1 stays intact on a plain route. For failures, `Rpc.consume` keeps
matching decoded details separate from `Rpc.Delivery.mismatchedDetails`. It extracts a
result from a response and confers no permission to accept it. See `basics/error_model.adoc`
(`dsn~service-error-model-failed-rpc~3`) and `basics/uattributes.adoc`
(`dsn~up-attributes-response-commstatus-unrecognized~1`).

### Following one request

In the [call trace](../UPProtocol/Examples/Execution.lean#L41-L104), a positive microsecond
rounds up to one millisecond. [Rpc](../UPProtocol/Spec/Execution/Rpc.lean) rejects zero,
negative and out-of-range timeouts before sending. A call sent at 100 can accept its
response at 101 and observe that same decision at 120.

1. `Rpc.receiveRequest` checks each `Rpc.RequestReceipt` against the actual request and receipt
   time. `Rpc.requestFailure` stops at the first failed applicable check. Envelope, metadata,
   peer and sender membership precede TTL, payload admission and preflight, E2E verification
   and decoding. `Rpc.dispatch` rechecks the retained receipt using receipt time.
2. A successful server handoff queues a `Rpc.HandlerReply` with creation time and handler status.
   `Rpc.Response` carries no verdict. `Rpc.Event.deliver` requires a matching queued reply.
   `Rpc.bindAction` checks the associated request and response IDs and the reply projection.
   The request identifies the issuer, so another request may reuse that response ID.
   `Rpc.HandlerReply.bindWire` prevents a handler's ordinary answer from becoming a
   final or advisory refusal. The receiver must still establish wire acceptance.
3. `Rpc.tied` requires a pending sent call, a fresh copy serial, passing prerequisite gates,
   correlation, matching request, tenure, acceptance sample and exact checked packet.
   `Rpc.classify` tests applicable raw sender membership, response age and wire evidence.
   Only empty names use the configured local authority for correlation. The membership
   check sees the original raw sender. A positive response TTL requires creation time
   and an age sample, independent of the acceptance sample. Zero skips the age read.
   A processed serial cannot tie again, so replaying a refused copy adds no second charge.
4. After these gates a plain error needs only its effective status. A plain success needs
   permission for an absent payload or a passing wire check for present bytes, even when
   empty. Protected traffic requires a header and the applicable check on the same copy.
   A final refusal commits `Aborted` with its kind. An advisory keeps the call open.
   An ordinary refusal records its cause without replacing the last advisory.

The [neutral proofs](../UPProtocol/Thm/Execution/Rpc.lean) include `Rpc.server_ordered`,
`Rpc.dispatch_requires_receipt`, `Rpc.admitted_binding`, `Rpc.protected_terminal` and
`Rpc.refusal_agreement`. See `up-l2/api.adoc` at `req~rpc-request-gate-order~1`,
`req~rpc-tie-first~1`, `req~rpc-client-permitted-absence~1` and
`req~rpc-client-prewire-branches~1`. Transport handoff and receipt are separate events
under `up-l1/utransport.adoc` (`dsn~utransport-send-handed-over~1`,
`dsn~utransport-receive-unexpired~1`).

### Who wins at the deadline? (04:RPC-01)

**The first qualifying terminal event wins.** For a pending call with
`D = start + ttl = 110`, an ordinary timer at 110 cannot cause expiry. An earlier
cancellation, terminal send failure or qualifying peer failure can still end the call.
Acceptance means that the response passed all applicable checks while the call was pending.
A frame arriving on its own does not commit anything.

| Serialized events at 110 | Decision |
| --- | --- |
| Timer only | Pending |
| Timer, then acceptance | Delivered |
| Cancellation, then otherwise eligible response | Abandoned |
| Acceptance, then cancellation | Delivered, with the handle subsequently dropped |
| Required deadline-clock read fails before acceptance | DeadlineExceeded |

Run the [equal-time traces](../UPProtocol/Examples/Execution.lean#L813-L861).
At 111, `Rpc.drive` applies strict expiry before abandonment, and `Rpc.step` applies
`Rpc.closeAllDue` across both slots before the next system event. A failed required
clock read also expires a pending call. Both paths snapshot the latest admitted advisory,
otherwise the latest ordinary refusal, otherwise no diagnostic (`Rpc.observed_timeout_causes`).
The [advisory trace](../UPProtocol/Examples/Execution.lean#L169-L181) shows the caller's
observation. See `up-l2/api.adoc` at lines 731–742 and 819–830 under
`dsn~communication-layer-rpc-client-deadline-clock~1`,
`dsn~communication-layer-rpc-client-terminal-event~2`,
`dsn~communication-layer-rpc-client-advisory-keeps-pending~1` and
`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`.

Losing a handle disarms its registration and leaves the work charged. Runtime completion
can still occur. Explicit abandonment while pending can commit cancellation and release
eligible owners. After delivery, abandonment disposes of the handle without changing
the committed result. See `Rpc.loss_and_abandonment_trace`, `Rpc.async_terminal_wakes`,
`Rpc.terminal_trace`, `Rpc.delivered_balance` and
`up-l2/execution/notifications-abandonment-and-timers.adoc` under
`req~sdk-owned-frame-async-kept-forgotten-capacity-charged~1` and
`req~sdk-owned-frame-async-kept-forgotten-slot-not-reused~1`.

## Rust Profile RPC

The [profile specification](../UPProtocol/Spec/Profile/Execution/Rpc.lean) and
[profile proofs](../UPProtocol/Thm/Profile/Execution/Rpc.lean) use
`UPProtocol.Profile.Execution.Rpc`. Keep their assumptions separate from the neutral model.

### Clocks and serialized order

`ClockSample` separates monotonic and wall time. The wall clock drives the call deadline,
response age and server TTL. A backwards monotonic sample becomes a failed monotonic
read without discarding the wall sample. A failed required wall read expires pending calls
and records a deadline-clock failure per expired call. The read itself incurs no frame
refusal. A later response can count as late, and clock recovery cannot reopen a decision.

`stepInstant` processes the supplied order. For one sent, pending, protected call in slot
`false` with no expected peer or incarnation, take a correlated success passing admission
and `checkProtected`. At wall time D = 110, `[closeDue, closeDeadline, deliver]`
delivers. At that same time `[abandon, deliver]` abandons and `[deliver, abandon]`
preserves the delivery. An empty instant at 110 leaves the call pending. An empty instant
at 111 expires it if it is still pending.

`stepInstant_append` allows batch splitting **in the same order**.
`equal_time_success_at_deadline_wins` assumes an open slot, a sent request, no peer or
incarnation constraints and a checked success. The success permutations in
[`deadline_equality_all_orders`](../UPProtocol/Thm/Profile/Execution/Rpc.lean#L2792-L2820)
concern timers and delivery. Changing the position of cancellation can change the result.
`empty_instant_closes` includes the failed-read case with the other slot empty.

### Response route setup

[`setupResponseRoute`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L779-L792) runs before
any request can leave. On a protected call it first validates the response plan with
`Profile.Wires.Identity.validateReceiving` under the receiving role bound in
`Protection.role` (`"client"` by default), before comparing the plan with the invocation. A
refusal is observed as
[`LocalFailure.receivingRole`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L640-L642). The
issue names the receiving role, the origin (receiver or a named sending relation), any
sending role, the offending sender, every affected sender and the cause.
[`validation_failure_named`](../UPProtocol/Thm/Profile/Execution/Rpc.lean#L1498-L1516) states
this for every plan problem, including an authority mismatch, with no premise on the
invocation tuple. An internally valid plan bound to another method, message kind, route
resource or a fixed sink fails
[`tupleMismatch`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L758-L760) and is refused with
the named [`tupleIssue`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L766-L768): the
receiving role, the receiver origin, the first declared sender, every affected declared sender
and `routeMismatch`
([`tuple_mismatch_named`](../UPProtocol/Thm/Profile/Execution/Rpc.lean#L1524-L1533)).
`receiving_role_setup_diagnostics` runs a relation without a locality, one receiver fault
shared by two senders and a canonical locality conflict.
[`misbound_receiving_setup_diagnostics`](../UPProtocol/Thm/Profile/Execution/Rpc.lean#L4441-L4453)
runs, under the role `clientA`, a receiver declaration bound to resource 2 beside a sender
relation for resource 1 (`routeMismatch` naming the sending role and its sender), an illegal
response sink over two senders (`invalidTuple` naming both), and an internally valid
resource-2 plan supplied to a resource-1 call (the named `tupleIssue`). Each is observed
through invoke, submit and observe with zero traffic, no return charge and no ingress debit,
and the valid plan submits once. A protected call without a binding, or a bound tag out of
range, is still `.wireSetup`. A valid plan that the invocation's own local authority
contradicts is still `.authorityMismatch`.

A native response composition then runs its full profile setup on the exact context,
agreement and 48-byte header.
[`Composition.setupIssue`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L179-L186) equals
`setupNativeProfile` (`setupIssue_eq_setupNativeProfile`), and a failure is observed as
`LocalFailure.nativeSetup` with its typed cause (`native_setup_refused`).
`native_response_setup_refused` covers a direct writer at level 0 or 1 below a reader at
level 2 (`insufficientDirectWriter`) and identifier 0 (`identifierRange`). Each leaves no
request, no handoff, no return charge and no ingress debit. `context19` still submits.

### What the bridge checks

The response verdict is computed from the retained copy. It is never a caller input.
[`RefusalKind`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L77-L92) is closed: seven
constructors for byte-32 values 1–7, and `RefusalKind.ofNat?` returns `none` for every other
value, 999 included.
[`ResponseVerdict`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L384-L395) is `refused`,
`unprotected`, `terminal`, `final k` or `advisory k`, with `k` a `RefusalKind`.

[`checkProtected`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L530-L538) returns
`unprotected` for an absent outer payload, an absent packet or an encoding other than the
selected wire's. It reads no header field first. Otherwise
[`verifyResponse`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L482-L514) checks that
exact image.

- **Serialized.**
  [`verifySerialized`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L457-L475) runs
  `Serialized.checkReply` for setup, the physical ceiling, integrity, the numerical ID, the
  request echo, the status and the reader, in that order. A crossed setup cannot supply a
  substitute ID.
- **Native.** The packet's raw sender and status must match the response. Then
  [`nativePreflight`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L271-L279) checks
  access, extent and, on a Value, alignment and writer agreement. CRC integrity over the
  meaningful spans, source binding, `classifyID`, `Wires.Rpc.checkEcho` and Value evidence
  follow.

Each row then reaches
[`checkedBody`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L443-L448), which compares the
response's projected body and parsed diagnostic with the checked value or the selected
control-detail grammar. Any difference is `refused .wireCorrupt`. This holds for final and
advisory rows as well as for success and ordinary failure. Last,
[`checkedRow`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L517-L526) consumes the neutral
`wireClass` on the same copy. An undefined kind becomes `wireCorrupt`, never a control.
Matching numeric status alone is not enough
(`up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc` at lines 905–911,
`req~wire-e2e-client-response-status-agreement~3`).

The [paired control traces](../UPProtocol/Examples/Profile.lean#L744-L761) deliver a
header-only `Aborted` row with kind 3 to `sysA14_1` at wall 102. With no projected body, the
final row (result 2) completes with code 10 and `finalRefusalKind = some 3`, and the
advisory row (result 3) records advisory 3 and stays pending. With a projected body `[17]`,
both rows are refused with one `wireCorrupt` debit, no advisory and no terminal result.

[`ResponseVerdict.toNeutral`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L398-L411) is
only a **tag projection**.
[`profile_verdict_projects_to_neutral`](../UPProtocol/Thm/Profile/Execution/Rpc.lean#L321-L326)
quantifies over `k : RefusalKind` and proves four tag equations: `final k` projects to
`finalRefusal k.toNat`, `advisory k` to `advisory k.toNat`, `unprotected` to
`refused .unprotected` and `terminal` to `terminal`. These equations establish neither
admission nor trace refinement. A refinement proof would need to relate admitted histories
and observable results in both systems. Compare the
[neutral refusal checks](../UPProtocol/Examples/Execution.lean#L863-L877) and
`up-l2/api.adoc` at lines 949–960 (`req~rpc-client-prewire-branches~1`).

`deliverIngress` checks tenure, submission, correlation and configured peer constraints. On
a tied response, `applyTiedResponse` checks applicable raw sender membership before response
age. The age read can be separate from the call clock. The plain branch uses the status,
absence permission or payload verdict as applicable.

### Server admission

The server model starts after the shared transport receive path. There, check 2 of metadata
admission keeps a request with TTL 0, present or elided, because `Metadata.receivable`
relaxes only that rule. Send validation keeps the positive request TTL. The route read gate
then runs the tie and applicable membership, and stops a zero-TTL request once as
`ReadEvent.zeroTtl`, before any clock read or decode (`zero_ttl_read_never_decodes`,
`zero_ttl_request_receive_order`). The
[composed receive traces](../UPProtocol/Examples/Profile.lean#L905-L1016) hand the server a
projection of that same frame: its request identity, endpoints, creation time, TTL (zero when
elided), priority, payload presence, encoding and bytes. A plain route answers
`InvalidArgument`, and a protected route stays silent with its replay state unchanged. A
zero-TTL frame never dispatches. The positive controls dispatch the frame's own request: the
protected one carries its actual 49-byte packet on a 64-byte route. An earlier filter or
membership refusal keeps its own cause and reaches no server check.

[`screenServer`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L1966-L1977) first applies an
installed protected receiver's raw declared-sender membership, `Receiver.admitsSource`. It
triggers on an empty source authority or an empty fixed-sink authority and derives no ID. An
undeclared caller is counted once as `undeclaredSource`, silently, with no TTL check or TTL
cause (`server_admit_undeclared_source_first`). Then
[`requestTimeCheck`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L1913-L1920) refuses zero
TTL, an unreadable wall clock or strict expiry, in that order (`server_admit_zero_ttl`).
`server_admit_rejects_expired_request` claims expiry only after that membership passes.
Payload admission, preflight, the wire verdict and decode follow.

[`serverAdmit_refusal_exact`](../UPProtocol/Thm/Profile/Execution/Rpc.lean#L2342-L2377)
assumes a registered method, a matching request method and a screened decision with a
counted cause. It places no condition on the handler, which may be occupied, or on earlier
dispatch, so it covers repeated copies too. The refusal posts one count and one route fault,
submits one frame owner and leaves the handler and dispatch list unchanged. A silent
decision adds no answer. Payload presence alone cannot establish valid protected bytes.
`serverComplete` records the answer and handoff outcome for an active handler.

Every server answer goes through
[`addAnswer`](../UPProtocol/Spec/Profile/Execution/Rpc.lean#L2120-L2123), which assigns the
issuer's next fresh odd response ID, skipping the request ID even for a foreign
odd request, and advances `answerNext`. This covers success, ordinary
error, `InvalidArgument` and control answers. The `reqid` echo, tag and wire disposition are
unchanged. Requests issued by the same system use even IDs, and answers use odd IDs.
[`runProfile_answer_ids_unique`](../UPProtocol/Thm/Profile/Execution/Rpc.lean#L2678-L2680)
proves that every trace gives distinct emissions distinct IDs (`dsn~up-attributes-id~3`).
The examples check a completion followed by a repeated copy's advisory (IDs 1 and 3, both
echoing request 0) and two independent `InvalidArgument` refusals (IDs 1 and 3).

### Accounting and ownership

`deliverIngress_ledger_exact` relates one ingress to its deciding cause. The total changes
by zero or one (`deliverIngress_refusal_conservation`). An admitted advisory leaves the call
open and has priority in the expiry diagnostic.

A delivered result can be observed while its lease stays live. Reuse requires a terminal
outcome, no retained owners and no live lease. Explicit lease drop and abandonment can end
the lease. See `live_lease_blocks_reuse` and `dropped_lease_allows_reuse`.

The profile rules are under `safety/requirements/up-rust/` in
`up-l1/runtime/allocation-waits-clocks-and-qos.adoc` (`req~ssr-rpc-ttl-wall-clock~1`),
`up-l2/api/rpc-response-admission-and-outcomes.adoc` (`req~ssr-rpc-ttl-end-names-cause~2`,
`req~ssr-rpc-ttl-end-names-advisory~2`, `req~ssr-rpc-ttl-end-names-last-refusal~3`),
`up-l2/api/rpc-server-requests.adoc` (`req~ssr-peer-rpc-check-order~2`,
`req~ssr-peer-rpc-prerequisites-first~1`, `req~ssr-peer-rpc-undecodable-answered~2`),
`up-l2/api/rpc-deadlines-and-correlation.adoc`
(`req~ssr-peer-rpc-slot-not-returned-early~1`),
`up-l1/route-observation/ttl-judgement-and-rounding.adoc`
(`req~ssr-qos-rpc-ttl-zero-server~2`, `req~ssr-qos-rpc-ttl-zero-cause-named~1`),
`up-l1/wires/e2e/sender-membership-refusals.adoc`
(`req~ssr-e2e-undeclared-source-counted~1`, `req~ssr-e2e-undeclared-source-no-ttl-cause~1`,
`req~ssr-e2e-undeclared-source-no-ttl-check~1`),
`up-l1/wires/e2e/receiving-declarations.adoc`
(`req~ssr-e2e-receiving-role-refusal-role-named~1`,
`req~ssr-e2e-receiving-role-refusal-sender-named~2`,
`req~ssr-e2e-receiving-contexts-refusal-named~1`),
`up-l1/integrity/integrity-levels-and-views.adoc`
(`req~ssr-integrity-lower-writer-refused~1`) and `up-l1/wires/e2e-native-profile-v1.adoc`
(`req~ssr-e2e-native-identifier-refused~1`).

## Streamer and Carrier

[Carrier](../UPProtocol/Spec/Execution/Carrier.lean) defines frame checks and transfer plans.
[Streamer](../UPProtocol/Spec/Execution/Streamer.lean) records what the worker does with
each occurrence. Follow the [route examples](../UPProtocol/Examples/Execution.lean#L192-L374)
and [proofs](../UPProtocol/Thm/Execution/Streamer.lean) in the `Streamer` namespace.

### Checks before submission (04:STR-01)

`Streamer.traceValid` delegates to `UPProtocol.Basics.traceValueOptional` under the known
prefix policy (`traceValid_iff_basics`, `basics/uattributes.adoc`,
`dsn~up-attributes-traceparent~3`). Once a route is identified, `refusal` checks expiry
or clock failure, then gate closure, then static limits. Those limits check source,
envelope and width, metadata, native representation or encoding filter, payload size
and token size. A rejected encoding can give `PermissionDenied`. The general dispatcher
mapping for `routeUnauthorized` supplies no additional Streamer gate.
See `up-l2/streamer/per-frame-checks-and-filters.adoc`
(`req~up-streamer-refusal-cause-precedence~2`) and `up-l2/dispatchers/README.adoc`
(`dsn~dispatcher-rpc-error-commstatus-permission-denied~3`).

### Metadata and copies (04:STR-02)

Under the route's `MetadataSemantics`, egress metadata must decode to the same meaning
and protection context. A changed covered input clears the protection claim. If reuse
is declined, admission needs a sound conversion. A layout change can require rebuilding
placement even when bytes stay unchanged. See `transfer_faithfulUnder`,
`declined_reuse_converts`, `metadata_c3_regression` and
`up-l2/streamer/egress-metadata-and-invariants.adoc`
(`req~up-streamer-carrier-metadata-convert-or-refuse~1`,
`req~up-streamer-carrier-metadata-conversion-meaning-preserved~1`).

`Transfer` describes a plan. `State.tx` records actual attempts. There are zero payload
copies before submission or for byte forwarding. Each slot refill uses a fresh loan and
costs at most one copy. The bound is one plus the retry limit. See `actual_copy_bound`,
`exact_slot_attempt` and `return_consumes` in
[Conservation](../UPProtocol/Thm/Execution/Conservation.lean) and
`up-l2/streamer/forwarding-and-payloads.adoc` (`req~up-streamer-carrier-one-payload-copy~2`).

### Failure, retry and reporting

A successful return commits the forward even if time elapsed or the gate closed during
submission. On failure or lost acknowledgment, `postFailure` checks expiry, clock and
gate before retry eligibility. Only actual expiry maps to `DeadlineExceeded`. A transport
timeout by itself maps to `Internal`. A closed gate gives `gatedFailed` and `Unavailable`.
When only lack of retention space prevents retry, `retentionFull` gives
`ResourceExhausted`. Both preserve the status and count one send failure.
`Loss.failure` retains concurrent reasons. See `retention_stop_codes`,
`retention_competing_causes` and [Retry](../UPProtocol/Thm/Execution/Retry.lean).

`State.owners` includes retained work during a retry. Only parked tickets can be evicted.
An existing reservation counts as available to its owner. Eviction checks expiry, clock
and gate before reporting a full queue. Drain rescans parked tickets even on an open route.
The [journal](../UPProtocol/Thm/Execution/Journal.lean) records the disposition.
`Streamer.scheduled_drain` assumes enough service opportunities for the parked ticket.
See `trace_balanced`, `accounted`, `trace_fits`, `shared_slots` and `parked_drain`.

Operator and indexed monitor records preserve the first closure. The increment reaching
4,294,967,295 is exact. The next sets sticky overflow. Setup indices distinguish monitors
with identical conditions. Global unreserved and unsent counts also saturate.
See `up-l2/streamer/workers-and-route-gates.adoc` (`def~up-streamer-gate-cause-record~1`,
`req~up-streamer-gate-cause-arithmetic-documented~1`,
`req~up-streamer-submit-success-forwarded~1`).

### An unreserved request (04:STR-03)

`ingest` leaves every route untouched and records the global loss. An answerable request
with an available ID source generates a correlated `Internal` error for this isolated
mismatch. With no ID or unusable attributes, generation fails. Both cases record zero
transport calls and one unsent report. Reserved and unreserved IDs are disjoint even
at route zero. Activation rejects duplicate route IDs. See
`ingest_unreserved_request_generated`, `ingest_unreserved_request_gen_failed`,
`generated_keys_unique` and `route_zero_distinct`.

The dispatcher rules in `up-l2/dispatchers/README.adoc` include
`def~dispatcher-selected-cause-ucode-mapping~1`,
`dsn~dispatcher-rpc-error-commstatus-resource-exhausted~3`,
`dsn~dispatcher-rpc-error-commstatus-invalid-argument~3`,
`dsn~dispatcher-loss-cause-reported~2`, `dsn~dispatcher-rpc-error-response~2`,
`dsn~dispatcher-rpc-error-commstatus-internal~3` and
`dsn~dispatcher-rpc-error-response-unsent-accounted~1`. The Streamer rules in
`up-l2/streamer/loss-accounting-and-rpc-errors.adoc` include
`req~up-streamer-discard-cause-counted~1`,
`req~up-streamer-dispatch-obligations~2`, `req~up-streamer-discard-only-listed~2`,
`req~up-streamer-rpc-error-response~3` and `req~up-streamer-rpc-error-other-cause-code~3`.

## Shared Subscriptions

[Subscription](../UPProtocol/Spec/Execution/Subscription.lean) processes one topic in
`Subscription.step`. `Subscription.Directory.stepV4` shares observer registrations and
numeric bindings across topics, collecting matching rows into a single fetch.
V3 observer registration remains topic-specific.

### Service decision versus RPC deadline

* **V4** uses a service retry decision at exactly 300,000 ms after each send.
  At that instant a current start reply processed first can activate the client.
  Timer first ends that attempt's current status and leaves the client pending.
  The timer itself neither sends nor expires the RPC. The service checks continued
  need again at resend. See [both orders](../UPProtocol/Examples/Execution.lean#L388-L393)
  and `Subscription.timer_orders`.
* **Stop retries** share one logical command. The first eligible confirmation settles
  the stop exactly once and ends further retries. In the
  [two-attempt trace](../UPProtocol/Examples/Execution.lean#L900-L923), the service sends
  retry `U2` at 300,000 ms. If the original attempt `U1` confirms at its deadline `D`
  (360,000 ms), `U2` can still reach the peer. Its later attributable `OK` counts as a
  duplicate. At `D + 1` (360,001 ms), `U1` can no longer settle the stop.
* **V3** uses a minimum of five minutes, allowing a longer configured interval.
  `Subscription.decisionTime` waits through the due millisecond. A pending member's
  cancellation can send a stop even with a silent pending survivor. A nonmember cannot.
  An unanswered, unsuperseded stop stays required until positive confirmation,
  supersession or authorized reset. Failure before timeout earns no retry. After timeout
  a failure ends that RPC and preserves the retry already earned. The
  [service proofs](../UPProtocol/Thm/Execution/Service.lean) show arbitrarily many rounds
  with the survivor in `Subscription.survivor_rounds_after_failure`.
  `Subscription.scheduled_attempts` assumes valid endpoints, continuing need and a schedule
  supplying ticks, timers, queue and retry events. Read-only turns can leave work waiting.

See `up-l3/usubscription/v3/README.adoc` at 1065–1105 under
`req~usubscription-v3-remote-max-timeout~1`,
`req~usubscription-v3-remote-unsubscribe-max-timeout~1`,
`req~usubscription-v3-remote-retry-indefinitely~1` and
`req~usubscription-v3-pending-cancel-stop-required-with-survivor~1`.
The v4 decisions are in `up-l3/usubscription/v4/reset-objects-and-sequences.adoc` at
221–262 under `req~usubscription-v4-remote-max-timeout~3`,
`req~usubscription-v4-remote-unsubscribe-timeout~2`,
`def~usubscription-v4-remote-command-required~3`,
`req~usubscription-v4-remote-retry-indefinitely~3` and
`req~usubscription-v4-remote-unsubscribe-late-expired-no-settle~2`.

### Membership, repairs and relay

V4 classifies each canonical caller against the publisher and transport domain.
`Policy.remoteForwarding` governs downsampling. `Policy.usesPeer` also requires a distinct
peer for relay. A local relationship can become active directly. A current replacement
must cover all peer-dependent rows before another holder can join it. A residual grant
cannot promote unrelated pending callers. An outstanding stop forces a new start.

A malformed terminal answer can end ordinary retry while peer interest remains possible.
Last remote expiry then triggers one withdrawal unless coverage has ended or a stop
is outstanding. Reset preserves transit deadlines and transport ordering. For an unordered
peer, the model tracks the latest logical stop confirmation across retries, checks
the echoed topic and admissible status on stale starts, and separates duplicate suppression
from withdrawal when no clients remain. See the
[subscription proofs](../UPProtocol/Thm/Execution/Subscription.lean) under
`reset_rpc_deadlines`, `latest_stop_repair` and `empty_first_answer`, and the v4 rules
in `up-l3/usubscription/v4/overview-and-subscriber.adoc` under
`req~usubscription-v4-remote-stale-stop-repair~2` and
`req~usubscription-v4-remote-stale-start-repair~3`.

[SubscriptionWire](../UPProtocol/Spec/Execution/SubscriptionWire.lean) checks the relay
before a call enters transit. The envelope TTL must be 1 through 4,294,967,295 ms.
`decodeTimestamp` requires an exact millisecond through 253,402,300,799,999 ms.
`Event.joinWire` distinguishes an omitted expiry from an invalid one. Numeric shorthand
must fit below 65,535. Fetch and notification records preserve the subscriber URI
and status. `Output.sink?` recovers the v4 destination after reset. V3 uses the RPC source
for subscriber identity. See `up-core-api/uprotocol/core/usubscription/v3/usubscription.proto`
and `up-core-api/uprotocol/core/usubscription/v4/usubscription.proto`.

## Discovery

Use [Discovery](../UPProtocol/Spec/Execution/Discovery.lean) with its
[proofs](../UPProtocol/Thm/Execution/Discovery.lean). The
[lookup traces](../UPProtocol/Examples/Execution.lean#L544-L580) show the difference between
a local input error, a server decision and the result observed by the RPC caller.

### Keys, visibility and time

Apply CAP to the winning topic after freshness selection. Set `Query.maxLevel` to the
deployment ceiling N. Its default is the largest representable UInt32. A permitted,
unhidden caller passes exactly when caller ≤ threshold ≤ N. Only absence selects N.
An explicit zero admits only caller zero. Invalid declarations fail closed. See
`basics/permissions.adoc` lines 34–39 and 150–165,
`dsn~permissions-declared-level-used~1` and
`dsn~permissions-missing-declaration-most-permissive~1`.

The upstream example in `up-l3/udiscovery/v3/service.adoc` lines 332–336 describes
a change from 1 to 3 as restrictive. That reverses CAP. For caller 1 a fresher 0
demonstrates revocation. Parent visibility assurance, hidden topics, service policy
and the independent expiry check are unchanged.

`Discovery.stub` rejects missing or invalid input and recursive FindServices without
a wildcard authority. The service rejects a wildcard service type. `Discovery.invoke`
uses the configured local authority for RPC correlation. A service denial accepted at D
survives later observation. A lost reply or first acceptance attempt past D leaves a
still-pending client to expire. `Discovery.committed` records decision history.
Only `Rpc.Slot.observed` records actual observation.

FindServices matches all five fields against concrete resource-zero instances.
Resource 0 and the wildcard 65535 can match the same instance. A method resource of 1
does not match it. GetServiceTopics can match multiple concrete topics.
See `up-l3/udiscovery/v3/client.adoc` under `dsn~discovery-client-apis-rpc-client~1`,
`dsn~discovery-findservices-mandatory-ue-id~1`,
`dsn~discovery-findservices-instance-uri-matching~2`,
`dsn~discovery-findservices-error-permission-denied~4` and
`dsn~discovery-getservicetopics-wildcard-support~3` (line 280).

`Discovery.visit` accepts parent and root replies only on the outstanding dispatch,
with the expected site and full visibility assurance. This applies to empty replies too.
An ordinary recursive wildcard lookup waits for the parent chain. A failed branch stops
the query without partial local results. A recognized parent reconciliation read stays
local for either recursive flag. Its scope excludes parent-derived data before selection.

Each positive dispatch fits the remaining budget and the 32-bit TTL. A response can
arrive at equality, although a new hop needs positive time. The search checks both
the original deadline and the outstanding grant. `visitTimed` expires a pending call
on a failed required clock read. A consumed grant no longer limits caller filtering.
See `up-l3/udiscovery/v3/service.adoc` under
`dsn~discovery-findservices-error-notfound~3`,
`dsn~discovery-recursive-parent-child-identity~1`,
`dsn~discovery-recursive-local-first~3`,
`dsn~discovery-recursive-central~4`, `dsn~discovery-recursive-async~5`,
`dsn~discovery-recursive-failed-branch-stop~1` (line 224),
`dsn~discovery-recursive-budget-propagation~2` (line 242) and
`dsn~discovery-recursive-parent-full-visibility-assured~1`.

### Which record wins?

The model qualifies local names for export, checks liveness and validates records
before testing writer consistency. Conflicting descriptions of one live version can
fail a lookup. Each node merges its own records with the returning branch, selecting
one complete record per key. The preference order is local authority, direct grantee,
replicated child, fresh parent, then cached parent. The latest sequence wins within a
writer and provenance. Across writers of equal rank, lower configured priority wins,
then lower writer ID. A hidden winner cannot be replaced just to expose a lower rank.
Unavailable service policy on any winner prevents success.

`Level.reply` gives creation and receipt times, defaulting to the synchronous sample.
`fromParent` measures residence from creation. The entry becomes usable at receipt
and expires at the first applicable upper bound. `encodeHop` exports only encodable
winners and preserves earlier metadata bounds. Each receiver rechecks freshness.
A visible finite winner with less than a second left needs an eligible renewal.
`resolveWith` checks key, recency, scope and visibility again. A parent renewal needs
a fresh assured grant. If the winner remains unencodable, the call fails with
`Unavailable` while budget remains or `DeadlineExceeded` at zero budget.
The example renews a one-second descriptor to a new six-second version and preserves
the other topic. See `intermediate_precedence`, `authorized_resolveWith` and
`resolved_lifetime`, plus the service rules `dsn~discovery-query-evaluation-order~2`,
`dsn~discovery-recursive-merge-precedence~3`,
`dsn~discovery-recursive-caller-visibility-at-child~1`,
`dsn~discovery-recursive-internal~3` and
`dsn~discovery-cached-entry-no-zero-ttl-reexport~1`.

### Replication and reconciliation

Only valid, live branch topics enter `upwardCandidates`. A parent cache can serve a
local query without becoming an upward winner. `Registry.commit` compares canonical
keys and queues changes. Explicit loss of a live winner can require a removal when
the parent may hold it. Expiry alone or a never-advertised key does not create that
obligation. See the [history controls](../UPProtocol/Examples/Execution.lean#L711-L747).

`Link.transmit` recomputes the winner at source expiry even with empty work lists.
A suppressed or failed send cannot confirm a push. `Link.pull` tracks the actual
parent slice separately. A confirmed removal or paired read showing an empty slice
can discharge a withdrawal. A delayed snapshot can restore the obligation.
See `expired_winner_retry`, `withdrawal_history`, `restored_retry` and `pull_winner_retry`.

Use `beginSync` when initiating a read, with distinct request IDs for concurrent reads.
`reconcile` checks the returned token, scope and intervening mutations. Only an assured
success or assured `NotFound` can replace or clear that child slice. A conflicting write
can force a refetch. Only a matching retry generation can clear its retry. Snapshot
lifetimes start at response origin. See `reconcile_outside_winner`, `abort_refetch` and
`pre_abort_read_keeps_retry`.

The service rules include `def~discovery-upward-candidate-set~1`,
`dsn~discovery-upward-replication-branch-winner~1`,
`dsn~discovery-reconciliation-snapshot-branch-winners~1`,
`dsn~discovery-upward-replication-last-winner-removed~1`,
`dsn~discovery-data-reconciliation-replicator-api~3` (line 850) and
`dsn~discovery-data-reconciliation-full-scope~1`.
The messages are in `up-core-api/uprotocol/core/udiscovery/v3/udiscovery.proto`
and `up-core-api/uprotocol/core/udiscovery/v3/udiscovery_replicator.proto`.

## uTwin

[Twin](../UPProtocol/Spec/Execution/Twin.lean) stores valid managed publications in
arrival order. A later arrival with storage outcome `.stored` can have an older UUID timestamp.
With `.failed`, the replacement clears only that key in the same transition. A permitted read
without fallback then returns `NotFound`, even with stale reads enabled. See
`Twin.stored_latest`, `Twin.failed_replacement` and `Twin.failed_replacement_miss`
in the [cache proofs](../UPProtocol/Thm/Execution/Twin.lean).

`Twin.batch` checks every `Uri.topic` before deduplication, permissions and lookups.
A method, wildcard, zero instance or invalid host rejects the entire batch.
The [private 74-byte fixture](../UPProtocol/Examples/Wires.lean#L2346-L2355)
includes a present, empty payload. `Twin.field_round_trip` covers the modeled record
projection. See `up-core-api/uprotocol/core/utwin/v2/utwin.proto` at lines 32–75 and
`up-l3/utwin/v2/README.adoc` under `req~utwin-interface~1`,
`req~utwin-store-last-published-event~2`,
`req~utwin-replacement-failure-invalidates-prior~1`, `def~utwin-concrete-topic-uri~1`,
`dsn~utwin-getlastmessages-nonconcrete-topic-rejected~1`,
`dsn~utwin-getlastmessages-batch-correspondence~1` and `dsn~utwin-getlastmessages-notfound~2`.

## Proof boundaries and assumptions

The neutral modules import no profile or safety modules. They operate on typed inputs
for decoded scalars, caller identity, wire verification and storage outcomes.
Metadata conversion depends on the supplied decoder and covered-input policy.
Scheduled progress results assume the stated service events and establish no platform
fairness guarantee.


## Concurrent calls in v0.11.2

[demux](../UPProtocol/Spec/Safety/Deadlines.lean) uses authenticated peer incarnation,
generation and the reversed client key. Only a unique match can change a pending
slot. A reply must pass receive policy and message eligibility, including its wall-clock
TTL. Only a caller-accepted terminal arrival completes the call. A failed required boot
read expires it. An idle tick at the inclusive cutoff still permits a reply at that tick.
Notification precedes retirement.
The older two-slot event traces exercise the concrete profile separately.
`checkPlainWith` takes a bounded diagnostic reader. Rows 2 and 3 have no application
detail. The original `checkPlain` uses the Protobuf compatibility reader.

## Receive release, finite drain and `SourceAccess`

### Honest `Rx::release` dispositions

[`ReleaseOutcome`](../UPProtocol/Spec/Transport/Iceoryx2.lean#L338) separates the three
per-route release outcomes returned by `Rx::release`:

1. **`SharedRelinquished` (`sharedRelinquished`):** a read-only shared-memory subscriber
   relinquishes its local sample handle without mutating shared memory, claiming an
   exclusive scrub, or asserting physical return-queue reclamation. Stock `iceoryx2`
   subscribers report this disposition
   ([`iceoryx2ReleaseOutcome_honest`](../UPProtocol/Examples/Transport/Iceoryx2.lean#L149)).
2. **`ExclusiveScrubbed` (`exclusiveScrubbed`):** an exclusively owned slot was wiped
   and recycled for reuse (`claimsExclusiveScrub = true`).
3. **`PhysicallyReturned` (`physicallyReturned`):** the backend positively confirmed
   physical return of the slot to its producer pool (`claimsPhysicalReturn = true`).

No release outcome claims both an exclusive scrub and physical return confirmation
(`releaseOutcome_claims_disjoint`).

### Bounded-count finite drain and inclusive retirement cutoff

[`DrainState`](../UPProtocol/Spec/Transport/Iceoryx2.lean#L393) specifies the
bounded-count finite receive drain contract for a fixed
[`DrainMark`](../UPProtocol/Spec/Transport/Iceoryx2.lean#L365):

- **Bounded-count guarantee:** each issued mark tracks a remaining budget of at most
  `maxFrames` dequeued frames, which may include concurrent arrivals up to that bound.
- **Bounded issuance and fail-closed exhaustion:** epochs advance strictly monotonically
  from `1` through `u64::MAX` (`drainEpochMax = 2^64 - 1`, `DrainState.issueMark_monotonic`).
  Once `issued = u64::MAX`, further mark issuance fails closed with the permanently
  rejected sentinel `DrainMark(0)` (`DrainMark.exhausted`,
  `DrainState.issueMark_saturated_exhausted`) without wrapping or re-issuing prior marks;
  recovery requires opening a fresh subscriber with a fresh `TransportOrigin`.
- **Inclusive retirement cutoff:** route retirement (`DrainState.retireAll`) and
  oldest-window cache eviction advance `retiredThrough` monotonically via `max`
  (`DrainState.retireAll_monotone`, initial value `0`). A mark is admitted iff
  `0 < mark`, `mark ≤ issued`, and `¬(mark ≤ retiredThrough)` (strictly greater than the
  inclusive cutoff). Every mark `mark ≤ retiredThrough` — including `DrainMark(u64::MAX)`
  after retirement at saturation — is permanently refused without dequeuing
  (`DrainState.retireAll_rejects_all_issued`, `DrainState.retireAll_rejects_u64Max`,
  `DrainState.exhausted_never_admitted`).
- **Charging unit:** every dequeued frame consumes one unit of the mark's remaining
  budget, malformed frames included (`DrainState.poll_dequeued_charges_budget`);
  an empty poll leaves the remaining budget unchanged (`DrainState.poll_empty_preserves_budget`).

### `SourceAccess` single volatile copy-out and canonical native admission

[`AccessClass`](../UPProtocol/Spec/Transport/Iceoryx2.lean#L258) separates setup-fixed
`Held` routes (direct slice borrow permitted) from `SourceAccess` routes:

- **No direct slice borrow:** on `SourceAccess`, direct `&[u8]` borrow (`directBorrow`,
  `ProjectedSample.borrowSlice`) is refused with `directBorrowRefused`
  (`FAILED_PRECONDITION`, `directBorrow_sourceAccess_refused`), and the projected
  `UPProtocol.Wires.Native.Frame` sets `exclusive = false`, refusing every
  `Native.Path.direct` view (`sampleToNativeFrame_sourceAccess_refuses_direct`).
- **Sample-to-frame projection under `profileLimits`:**
  [`projectSample`](../UPProtocol/Spec/Transport/Iceoryx2.lean#L577) and its profile lift
  [`sampleToNativeFrame`](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L1057) project
  an `iceoryx2` [`ShmSample`](../UPProtocol/Spec/Transport/Iceoryx2.lean#L503) to
  `UPProtocol.Wires.Native.Frame` under mandatory `profileLimits` (nonzero metadata `m > 0`,
  enclosing ceiling `M + P + A - 1`), strict non-overflowing one-past-MAX bounds
  (`headerBase + 40 ≤ addressMax`, `base + size ≤ addressMax`,
  `payloadBase + extent ≤ addressMax`), header/region disjointness, non-zero aligned
  addresses, and `payloadBytes.length ≤ initialized ≤ extent`
  ([`projectSample_sound`](../UPProtocol/Thm/Transport/Iceoryx2.lean#L459),
  [`sampleToNativeFrame_sound`](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L1993),
  [`sampleToNativeFrame_implies_physical`](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L2042)).
- **Ordered protected `SourceAccess` admission:**
  [`admitSourceAccessProtected`](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L1136)
  and end-to-end
  [`receiveSourceAccessSample`](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L1166)
  delegate all protected admission authority to canonical `UPProtocol.Wires.Native.assess`
  and return a [`ProtectedReceiveResult`](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L1100)
  pairing [`ProtectedDeliveryOutcome`](../UPProtocol/Spec/Profile/Transport/Iceoryx2.lean#L1084)
  with the canonical `Native.Report` (preserving replay receipts, client state updates, and
  charges) in strict order:
  1. Plain (`.plain`) routes are refused first with `unprotectedRoute` (`none`) for every
     copy outcome, before inspecting the copy
     ([`admitSourceAccessProtected_plain_refused`](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L2289)).
  2. A torn copy-out ([`SourceCopyOutcome`](../UPProtocol/Spec/Transport/Iceoryx2.lean#L273)
     `.torn`) never delivers for any mode, agreement, or frame
     ([`SourceCopyOutcome.torn_refused_integrity`](../UPProtocol/Thm/Transport/Iceoryx2.lean#L255),
     [`admitSourceAccessProtected_torn_never_delivered`](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L2310));
     on a protected route passing canonical pre-copy admission it resolves with
     `InvalidE2eIntegrity` (`SourceAccessRefusal.invalidE2eIntegrity`, status `DATA_LOSS`,
     wire refusal `.wire .corrupt`,
     [`sourceAccess_torn_protected_precopy_refused_integrity`](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L2354)),
     while pre-copy refusals preserve their canonical cause.
  3. An intact `.copied snapshot` is judged by `Native.assess` only when `nf.packet.present`
     and `snapshot.length = nf.packet.bytes.length`, delivering an image only for Value shapes
     (`shape.value = true`,
     [`admitSourceAccessProtected_delivered_refines_assess`](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L2391),
     [`receiveSourceAccessSample_delivered_refines_assess`](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L2490))
     and returning `.headerOnly shape` with no image for verified header-only replies
     ([`admitSourceAccessProtected_nonValue_headerOnly`](../UPProtocol/Thm/Profile/Transport/Iceoryx2.lean#L2521)).
