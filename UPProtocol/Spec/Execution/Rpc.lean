import UPProtocol.Spec.Execution.Wire

/-!
# RPC provider and caller in a two-slot runtime

## Main definitions
The caller creates an invocation, hands off, accepts once, then observes.
`drive` closes any pending tenure strictly past its logical deadline `D` before any other
transition, including abandonment or handle loss, preserves signed 32-bit wire status
codes verbatim including unrecognized numbers, distinguishes admitted terminal responses,
admitted final wire refusals, admitted non-terminal advisories, and refused arrivals via
`classify`, and separates ordered transport receipt (`receive`) from
handler `dispatch`. `step` closes all due tenures across both slots before advancing
any event.

## up-spec References
* up-l2/api.adoc:514-536,722-760,774-960 (`req~rpc-request-gate-order~1`,
  `req~rpc-tie-first~1`, `req~rpc-client-prewire-branches~1`, `req~rpc-client-permitted-absence~1`,
  `dsn~communication-layer-rpc-client-terminal-event~2`,
  `dsn~communication-layer-rpc-client-advisory-keeps-pending~1`,
  `dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`)
* basics/error_model.adoc:228-309
  (`dsn~service-error-model-failed-rpc~3`, `dsn~service-error-model-failed-rpc-status~2`)
* basics/uattributes.adoc:342-351,807-959 (`dsn~up-attributes-ttl-timeout~3`,
  `dsn~up-attributes-client-response-match~2`)
* up-l1/utransport.adoc:519-521,651-653,885-887 (`dsn~utransport-send-handed-over~1`,
  `dsn~utransport-receive-unexpired~1`)
* up-l2/rpc-response-admission.adoc:58-63,136-160
  (`req~rpc-ttl-order~1`, `req~rpc-rejection-once~1`, `req~rpc-refusal-cause~1`)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc:113-124,319-321,1043-1045
  (`req~wire-e2e-common-response-result-value~1`, `req~wire-e2e-common-corrupt-response-tuples~1`)
* up-l1/wires/e2e/frame-checks-and-refusals.adoc:217-219,403-406,612-614
  (`req~wire-e2e-identity-mismatch-refused~1`, `req~wire-e2e-undeclared-before-mismatch~1`,
  `req~wire-e2e-refusal-named~1`)
* up-l1/wires/e2e-profile-v1/sender-membership.adoc:899-913
  (`req~wire-e2e-data-id-membership-established~2`)
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc:773-781,891-911,949-951,
  1071-1073,1123-1140,1268-1272
  (`req~wire-e2e-client-response-status-agreement~3`, `req~wire-e2e-client-mismatch-last-refusal~1`,
  `req~wire-e2e-data-id-undeclared-source-response-refused-last-refusal-recorded~2`,
  `req~wire-e2e-data-id-undeclared-source-timeout-names-advisory-refusal~3`,
  `req~wire-e2e-data-id-undeclared-source-timeout-names-last-refusal~3`)
* up-l2/execution/notifications-abandonment-and-timers.adoc:590-644,790-818
  (`req~sdk-owned-frame-async-kept-forgotten-capacity-charged~1`,
  `req~sdk-owned-frame-async-kept-forgotten-slot-not-reused~1`)
-/

namespace UPProtocol.Execution.Rpc

/-- Inputs before timeout rounding. -/
structure Invocation where
  /-- Service method address. -/
  method : Uri
  /-- Reply-to address. -/
  source : Uri
  /-- Signed microseconds. -/
  micros : Int
  /-- Omission selects CS4. -/
  priority : Option UPriority := none
  /-- Optional request body. -/
  payload : Option Bytes := none
  /-- Require an admitted protected response. -/
  protectedRoute : Bool := false
  /-- Whether the operation contract permits an absent OK response payload. -/
  allowAbsentPayload : Bool := false
  /-- Configured client authority for empty local references. Empty disables resolution. -/
  localAuthority : String := ""
  deriving DecidableEq, Repr

/-- Immutable sent request. The slot trace is the source of fresh local IDs. -/
structure Request where
  /-- Abstract request identifier. -/
  id : Nat
  /-- Monotonic creation time. -/
  start : Nat
  /-- Destination. -/
  method : Uri
  /-- Reply address. -/
  source : Uri
  /-- Rounded ms. -/
  ttl : Nat
  /-- Effective priority. -/
  priority : UPriority
  /-- Original body. -/
  payload : Option Bytes
  /-- Client route mode. -/
  protectedRoute : Bool
  /-- Operation contract permits an absent OK response payload. -/
  allowAbsentPayload : Bool := false
  deriving DecidableEq, Repr

/-- Validate before constructing a request. Even a positive microsecond gets a full ms. -/
def prepare (id now : Nat) (i : Invocation) : Except UCode Request :=
  let ttl := (i.micros.toNat + 999) / 1000
  let p := i.priority.getD .cs4
  if i.method.method && i.source.reply && p.isRpcEligible && 0 < ttl && ttl ≤ 0xffffffff then
    .ok ⟨id, now, i.method, i.source, ttl, p, i.payload, i.protectedRoute, i.allowAbsentPayload⟩
  else .error .invalidArgument

/-- Two example method result contracts, both requiring payload presence. -/
inductive ResultType where
  /-- Fieldless message, serialized by the registered codec's `encodeEmpty`. -/
  | empty
  /-- Application bytes, kept verbatim (a contracted zero-length payload included). -/
  | record
  deriving DecidableEq, Repr

/-- A handler returns a typed success or a non-OK status with optional diagnostics. -/
inductive Finish where
  /-- For a fieldless method the registered codec's `encodeEmpty` is sent instead of `bytes`. -/
  | success (bytes : Bytes)
  /-- Rejected if the code is OK. -/
  | failure (error : Status) (includeDetails : Bool)
  deriving DecidableEq, Repr

/-- First refusing gate for a tied copy. These causes are independent of the call status. -/
inductive RefusalCause where
  /-- Applicable raw sender lookup failed. -/
  | undeclaredSource
  /-- Creation or ingress time unavailable for positive TTL. -/
  | ageUnavailable
  /-- The response itself has expired. -/
  | responseExpired
  /-- Missing required application bytes. -/
  | missingPayload
  /-- Undeclared or inconsistent payload encoding. -/
  | encoding
  /-- Missing required protection. -/
  | unprotected
  /-- Invalid wire tuple or corrupt frame. -/
  | corrupt
  /-- The numerical Data-ID is absent from the route's declared sender set. -/
  | undeclaredID
  /-- A declared numerical Data-ID differs from the expected server Data-ID. -/
  | identityMismatch
  /-- Verified status differs from effective outer status. -/
  | statusMismatch
  /-- The wire found an incorrect request echo. -/
  | echoMismatch
  /-- Verified class contradicts the actual handler reply. -/
  | inconsistentEvidence
  /-- Authentication failed. -/
  | unauthenticated
  /-- No applicable verification result. -/
  | failedPrecondition
  deriving DecidableEq, Repr

/-- Output of the client admission checks. A raw response carries no verdict. -/
inductive ArrivalClass where
  /-- Admitted regular terminal response (success or ordinary error). -/
  | terminal
  /-- Admitted terminal final wire refusal (e.g., E2E result 2) carrying its named kind. -/
  | finalRefusal (kind : Nat)
  /-- Admitted non-terminal wire advisory (e.g., E2E result 3) carrying its named kind;
  keeps the call open and occupies the advisory priority slot. -/
  | advisory (kind : Nat)
  /-- Refused by applicable admission or wire checks (including unprotected arrivals on a
  protected route); keeps the call open and NEVER populates `advisory`. -/
  | refused (reason : RefusalCause)
  deriving DecidableEq, Repr

/-- Raw response and optional decoded UStatus candidate supplied by the wire-format layer.
Uses signed 32-bit `RawCode` so unrecognized wire statuses reach callers intact. -/
structure Response where
  /-- Issuer-local response identifier. The request identifies the answering endpoint. -/
  id : Nat
  /-- Request correlation id. -/
  reqid : Nat
  /-- Original sink. -/
  source : Uri
  /-- Original source. -/
  sink : Uri
  /-- Copied request TTL. -/
  ttl : Nat
  /-- Copied priority. -/
  priority : UPriority
  /-- Absent normalizes to effective OK (`0`); unrecognized signed codes survive verbatim. -/
  code : Option RawCode
  /-- Application bytes after removing any outer wire header. -/
  body : Option Bytes
  /-- Trusted decode of body by the registered wire format. Field order is immaterial. -/
  parsed : Option ReceivedStatus := none
  deriving DecidableEq, Repr

/-- Correlate and serialize canonical provider replies under the registered status codec `c`.
Request IDs are even, provider IDs odd. A fieldless success carries `c.encodeEmpty`, so the
selected format governs its octets; a record success keeps the handler's bytes verbatim.
Diagnostic details exist only when `c` represents them; the absent registration
`UPProtocol.Basics.StatusCodec.unsupported` refuses every detail. -/
def answer (c : UPProtocol.Basics.StatusCodec) (r : Request) (kind : ResultType) (f : Finish) :
    Option Response :=
  let base : Response :=
    ⟨2 * r.id + 1, r.id, r.method, r.source, r.ttl, r.priority, some (RawCode.ofUCode .ok), none,
      none⟩
  match f with
  | .success data =>
    some { base with body := some (if kind == .empty then c.encodeEmpty else data) }
  | .failure err details =>
    if err.code = .ok then none
    else
      let failure := { base with code := some (RawCode.ofUCode err.code) }
      if details then
        (err.write? c).map fun bs =>
          { failure with parsed := some err.toReceived, body := some bs }
      else some failure

/-- Diagnostic reason attached to a logical deadline expiry. Computed identically whether expiry
occurred strictly past the deadline or on a failed required deadline-clock read (recorded
separately in `Slot.clockFailed`). -/
inductive TimeoutReason where
  /-- Last admitted non-terminal wire advisory kind (highest priority). -/
  | advisory (kind : Nat)
  /-- Last admission/wire refusal reason (never promoted to advisory). -/
  | refused (reason : RefusalCause)
  /-- Pure deadline expiry with no prior refusal. -/
  | deadline
  deriving DecidableEq, Repr

/-- Application outcome. Retains exact signed `RawCode`, optional matched diagnostics, optional
mismatched diagnostic candidate, and explicit tag for admitted final wire refusals. -/
structure Delivery where
  /-- Exact completion status (`0` = OK; nonzero includes unrecognized signed codes). -/
  code : RawCode
  /-- Success or diagnostic bytes. -/
  bytes : Option Bytes := none
  /-- Matched decoded diagnostics (`d.code = code`). -/
  details : Option ReceivedStatus := none
  /-- Mismatched decoded diagnostics exposed only as diagnostics (`d.code ≠ code`). -/
  mismatchedDetails : Option ReceivedStatus := none
  /-- Present iff this terminal error is an admitted final wire refusal (distinct from ordinary
  `Aborted` and non-terminal advisories). -/
  finalRefusalKind : Option Nat := none
  /-- Snapshot of the refusal history on local expiry. Silence has no refusal cause. -/
  timeout : Option TimeoutReason := none
  deriving DecidableEq, Repr

/-- Construct a delivery for a canonical `UCode`. -/
def Delivery.ofUCode (c : UCode) : Delivery := { code := RawCode.ofUCode c }

/-- Generic consumers tolerate absent successful payloads. Failure is governed by raw signed
commstatus; mismatched decoded details are exposed separately as diagnostics. -/
def consume (a : Response) : Delivery :=
  let code : RawCode := a.code.getD 0
  let matched := a.parsed.filter fun d => a.body.isSome && decide (d.code = code)
  let mismatched := a.parsed.filter fun d => a.body.isSome && decide (d.code ≠ code)
  if code == 0 then ⟨0, a.body, none, none, none, none⟩
  else ⟨code, a.body, matched, mismatched, none, none⟩

/-- Identity within a particular slot and tenure. -/
inductive Owner where
  /-- Request storage. -/
  | request
  /-- Result storage. -/
  | result
  /-- Notification storage. -/
  | callback
  deriving DecidableEq, Repr

/-- Per-owner eligibility for one release pass. -/
structure Pass where
  /-- Release can complete. -/
  ready : List Owner := []
  /-- Owners whose operation may wait. -/
  waiting : List Owner := []
  /-- Route prohibits waiting on abandonment. -/
  nonwaiting : Bool := true
  deriving DecidableEq, Repr

/-- Owners that must remain charged under this route policy. -/
def Pass.canFree (p : Pass) (o : Owner) : Bool :=
  p.ready.contains o && !(p.nonwaiting && p.waiting.contains o)

/-- Remove only eligible identities. Released owners never re-enter this tenure. -/
def clean (held : List Owner) (p : Pass) : List Owner :=
  held.filter fun o => !p.canFree o

/-- Callback storage belongs to the slot and carries a replacement generation. -/
structure Registration where
  /-- Replacement generation. -/
  serial : Nat
  /-- Scheduler callback identity. -/
  target : Nat
  /-- One timer is armed. -/
  armed : Bool
  deriving DecidableEq, Repr

/-- Serialized terminal decision, independent of caller access to the handle. -/
inductive End where
  /-- Single accepted result. -/
  | delivered (d : Delivery)
  /-- Explicit abandonment. -/
  | abandoned
  deriving DecidableEq, Repr

/-- State for a single invocation. The timer never supplies a response. -/
structure Slot where
  /-- Local generation. -/
  tenure : Nat
  /-- Last monotonic sample. -/
  now : Nat
  /-- Absent only for validation failure. -/
  request : Option Request := none
  /-- Request entered transport. -/
  sent : Bool := false
  /-- At most one live registration. -/
  reg : Option Registration := none
  /-- Last assigned registration. -/
  serial : Nat := 0
  /-- Latched event, including during registration. -/
  ready : Bool := false
  /-- Callback deliveries. -/
  wakes : List Nat := []
  /-- Still charged. -/
  owned : List Owner := [.request, .result, .callback]
  /-- Release history. -/
  released : List Owner := []
  /-- Acceptance decision. -/
  outcome : Option End := none
  /-- Later caller observation. -/
  observed : Option Delivery := none
  /-- Explicit disposal is independent of the immutable decision. -/
  dropped : Bool := false
  /-- The handle was lost without disposal. Protocol progress continues, cleanup does not. -/
  forgotten : Bool := false
  /-- Admitted non-terminal wire advisory kind ONLY. -/
  advisory : Option Nat := none
  /-- Newest first, one entry per nonterminal copy in this tenure. None marks an advisory. -/
  processed : List (Nat × Option RefusalCause) := []
  /-- Whether expiry occurred due to a failed required deadline-clock read. -/
  clockFailed : Bool := false
  /-- Correlation context fixed for this tenure. No arriving copy can select it. -/
  localAuthority : String := ""
  deriving DecidableEq, Repr

/-- Refusal accounting and timeout naming use the same per-copy evidence. -/
def Slot.refused (s : Slot) : Nat := s.processed.countP (·.2.isSome)

/-- Last ordinary refusal, skipping admitted advisories. -/
def Slot.lastRefusal (s : Slot) : Option RefusalCause := s.processed.findSome? Prod.snd

/-- Diagnostic for a deadline on a route. An admitted advisory takes precedence over ordinary
refusals; unprotected or refused arrivals NEVER populate `advisory`. A failed deadline-clock
read (recorded in `Slot.clockFailed`) never overwrites a prior advisory or refusal diagnostic. -/
def timeoutReason (s : Slot) : TimeoutReason :=
  match s.advisory with
  | some k => .advisory k
  | none =>
    match s.lastRefusal with
    | some c => .refused c
    | none => .deadline

/-- Attach the last advisory, else the last ordinary refusal, at the expiry decision. -/
def expiry (s : Slot) : Delivery :=
  let d := Delivery.ofUCode .deadlineExceeded
  match timeoutReason s with
  | .deadline => d
  | reason => { d with timeout := some reason }

/-- Losing a handle disarms its registration without releasing any owner or cancelling work. -/
def forgetHandle (s : Slot) : Slot :=
  { s with forgotten := true, reg := none, ready := false }

/-- No action can install a caller-supplied request. -/
def beginCall (tenure id now : Nat) (i : Invocation) : Slot :=
  match prepare id now i with
  | .error code => { tenure, now, outcome := some (.delivered (Delivery.ofUCode code)) }
  | .ok r => { tenure, now, request := some r, localAuthority := i.localAuthority }

/-- Release eligible charges and append each released identity to the audit history. -/
def release (s : Slot) (p : Pass) : Slot :=
  { s with owned := clean s.owned p, released := s.released ++ s.owned.filter p.canFree }

/-- Completion retires callbacks but leaves results available for observation. -/
def finish (s : Slot) (e : End) : Slot :=
  { s with outcome := some e, reg := none, ready := false }

/-- Wake-before-retire: an asynchronous step that retires the registration delivers
the registered waiter its own wake in that step unless it was already woken in it. -/
def wakeRetired (before after : Slot) : Slot :=
  match before.reg with
  | some g =>
    if after.reg.isNone && !(after.wakes.drop before.wakes.length).contains g.target then
      { after with wakes := after.wakes ++ [g.target] }
    else after
  | none => after

/-- Close a pending tenure strictly past its logical deadline `D = r.start + r.ttl` before any
other transition, including abandonment or handle loss. Wakes any retired waiter. -/
def closeIfExpired (s : Slot) (now : Nat) : Slot :=
  match s.outcome, s.request with
  | none, some r =>
    if now > r.start + r.ttl then
      let closed := finish { s with now := max s.now now }
        (.delivered (expiry s))
      wakeRetired s closed
    else { s with now := max s.now now }
  | _, _ => { s with now := max s.now now }

/-- Correlation is checked separately from carrier admission. -/
def correlated (r : Request) (a : Response) : Bool :=
  a.reqid == r.id && a.source == r.method && a.sink == r.source

/-- Only empty local references may acquire the configured concrete authority. -/
def resolveLocal (host : String) (u : Uri) : Uri :=
  if u.host.isEmpty && !host.isEmpty && host != "*" && validHost host then { u with host }
  else u

/-- Compare both endpoint pairs in the caller's address space. The original request and
checked raw packet stay intact for the remaining gates, including sender membership. -/
def correlatedIn (s : Slot) (r : Request) (a : Response) : Bool :=
  let view := resolveLocal s.localAuthority
  correlated { r with method := view r.method, source := view r.source }
    { a with source := view a.source, sink := view a.sink }

/-- Evidence supplied by the ingress adapter. An inapplicable gate passes vacuously. -/
structure Prerequisites where
  /-- Envelope admission. -/
  envelope : Bool
  /-- Metadata admission. -/
  metadata : Bool
  /-- Peer classification, including any required identity and incarnation match. -/
  peer : Bool
  /-- Applicable pre-substitution declared-sender membership. -/
  member : Bool
  deriving DecidableEq, Repr

/-- Observed outer payload, independent of the optional application bytes inside it. -/
inductive Outer where
  /-- No outer payload. -/
  | absent
  /-- Payload with a declared plain encoding. -/
  | plain
  /-- Protected encoding with a physically present method header. -/
  | header
  /-- Undeclared encoding or malformed payload. -/
  | invalid
  deriving DecidableEq, Repr

/-- Retained response copy and its wall-clock evidence, distinct from the call deadline. -/
structure ResponseCopy where
  /-- Copy identity, even if all bytes coincide. -/
  serial : Nat
  /-- Exact message and decoded projections. -/
  response : Response
  /-- Outer presence and encoding, before decoding. -/
  outer : Outer
  /-- Creation timestamp from the response ID, unavailable if the lookup failed. -/
  createdAt : Option Nat
  /-- Response-age sample at ingress, independent of the acceptance clock. -/
  ageRead : Option Nat
  deriving DecidableEq, Repr

/-- No timestamp lookup for zero TTL. A positive TTL requires both age inputs. -/
def ResponseCopy.fresh (c : ResponseCopy) : Bool :=
  if c.response.ttl == 0 then true
  else match c.createdAt, c.ageRead with
    | some created, some wall => wall ≤ created + c.response.ttl
    | _, _ => false

/-- Typed results from checking retained bytes. Verified cases attest integrity, identity,
echo and composition checks. Status agreement and refusal bounds are checked here. -/
inductive ResponseWire where
  /-- No wire check, usable only for a plain error or permitted plain absence. -/
  | unchecked
  /-- Plain payload wire passed. -/
  | plainChecked
  /-- Verified ordinary header, with its closed-domain status (result 0 or 1). -/
  | ordinary (status : UCode)
  /-- Verified result 2, including the actual header status and refusal byte. -/
  | final (status : UCode) (kind : Nat)
  /-- Verified result 3, including the actual header status and refusal byte. -/
  | advisory (status : UCode) (kind : Nat)
  /-- The wire rejected this copy. -/
  | rejected (reason : RefusalCause)
  deriving DecidableEq, Repr

/-- The verifier names the complete checked packet and the exact accepting call. -/
structure ResponseEvidence where
  /-- Originating request including its route and payload contract. -/
  request : Request
  /-- Call generation for the tie. -/
  tenure : Nat
  /-- Acceptance clock sample. -/
  sample : Nat
  /-- Exact input to the verifier. -/
  checked : ResponseCopy
  /-- Envelope, metadata, peer and membership checks for this copy. -/
  gates : Prerequisites
  /-- Wire result on that same input. -/
  wire : ResponseWire
  deriving DecidableEq, Repr

/-- A received copy paired with a candidate verification record. -/
structure Arrival where
  /-- Actual ingress. -/
  packet : ResponseCopy
  /-- Checked independently against the actual ingress and live slot. -/
  evidence : ResponseEvidence
  deriving DecidableEq, Repr

/-- A failed pre-tie check has no slot effect, even on the wake latch. -/
def tied (s : Slot) (r : Request) (x : Arrival) : Bool :=
  let e := x.evidence
  !s.processed.any (·.1 == x.packet.serial) &&
    s.outcome.isNone && s.sent && e.gates.envelope && e.gates.metadata && e.gates.peer &&
    decide (s.request = some r ∧ e.request = r ∧ e.tenure = s.tenure ∧ e.sample = s.now ∧
      e.checked = x.packet) && correlatedIn s r x.packet.response

/-- Final and advisory header tuples share the same closed status and kind domains. -/
def validRefusal (st : UCode) (k : Nat) : Bool :=
  decide (st = .aborted ∧ 1 ≤ k ∧ k ≤ 7)

/-- Check the applicable wire branch, without constructing a caller result. -/
def wireClass (r : Request) (c : ResponseCopy) (w : ResponseWire) : ArrivalClass :=
  let code := c.response.code.getD 0
  if !r.protectedRoute then
    if code != 0 then .terminal
    else if c.outer == .absent && c.response.body.isNone && r.allowAbsentPayload then .terminal
    else if c.outer == .plain && c.response.body.isSome && w == .plainChecked then .terminal
    else if c.outer == .absent then .refused .missingPayload
    else if c.outer != .plain || c.response.body.isNone then .refused .encoding
    else match w with
      | .rejected why => .refused why
      | _ => .refused .failedPrecondition
  else if c.outer != .header then .refused .unprotected
  else match w with
    | .ordinary st =>
      if code != RawCode.ofUCode st then .refused .statusMismatch
      else if code == 0 && c.response.body.isNone && !r.allowAbsentPayload then
        .refused .missingPayload
      else .terminal
    | .final st k | .advisory st k =>
      if !validRefusal st k then .refused .corrupt
      else if code != RawCode.ofUCode st then .refused .statusMismatch
      else if w == .final st k then .finalRefusal k else .advisory k
    | .rejected why => .refused why
    | _ => .refused .failedPrecondition

/-- Tie before membership, response age and wire admission. Untied copies record nothing. -/
def classify (s : Slot) (r : Request) (x : Arrival) : Option ArrivalClass :=
  if !tied s r x then none
  else if r.protectedRoute && x.packet.response.source.host.isEmpty &&
      !x.evidence.gates.member then some (.refused .undeclaredSource)
  else if !x.packet.fresh then
    some (.refused (if x.packet.createdAt.isNone || x.packet.ageRead.isNone then
      .ageUnavailable else .responseExpired))
  else some (wireClass r x.packet x.evidence.wire)

/-- Timeout and accepted answer share the same sampled acceptance clock. -/
def progress (s : Slot) (r : Request) (a : Option Arrival) : Slot :=
  if s.outcome.isSome || s.request != some r then s
  else if s.now > r.start + r.ttl then finish s (.delivered (expiry s))
  else match a with
    | none => s
    | some x =>
      match classify s r x with
      | none => s
      | some (.refused why) =>
        { s with processed := (x.packet.serial, some why) :: s.processed }
      | some (.advisory kind) =>
        { s with advisory := some kind, processed := (x.packet.serial, none) :: s.processed }
      | some (.finalRefusal kind) =>
        finish s (.delivered {
          code := x.packet.response.code.getD 0
          finalRefusalKind := some kind })
      | some .terminal => finish s (.delivered (consume x.packet.response))

/-- Recheck the latched event after registration. Callback delivery consumes the latch. -/
def recheck (s : Slot) : Slot :=
  match s.reg with
  | none => s
  | some reg =>
    if s.ready then { s with ready := false, wakes := s.wakes ++ [reg.target] } else s

/-- Caller event. Tenure and monotone sample are supplied independently. -/
inductive Action where
  /-- Transport handoff or local send failure. -/
  | submit (code : UCode)
  /-- Incoming answer. -/
  | response (arrival : Arrival)
  /-- Initial registration or own replacement. -/
  | register (target : Nat)
  /-- Arm this registration. -/
  | arm (serial : Nat)
  /-- Scheduler timer delivery. -/
  | fire (serial : Nat)
  /-- Event being awaited. -/
  | notify
  /-- Explicit progress. -/
  | poll
  /-- Runtime observes peer failure. -/
  | peerDeath
  /-- Required deadline-clock read failed while pending ( neutral parity). -/
  | clockFailed
  /-- Owner-specific cleanup on the abandoning step. -/
  | abandon (pass : Pass)
  /-- Handle lost without cleanup. -/
  | lose
  /-- Read committed outcome. -/
  | observe
  /-- Deferred owner release. -/
  | cleanup (pass : Pass)

/-- Install or replace the callback and its timer before returning pending.
Only poll and register are external wait operations. Other events are runtime inputs. -/
def waitStep (s : Slot) (r : Request) (target : Nat) : Slot :=
  let g := s.serial + 1
  progress (recheck { s with serial := g, reg := some ⟨g, target, true⟩ }) r none

/-- A valid wake causes another progress step, preserving the authoritative deadline. -/
def activeCore (s : Slot) (r : Request) : Action → Slot
  | .submit code =>
    if s.now > r.start + r.ttl then progress s r none
    else if s.sent then s
    else if code = .ok then { s with sent := true }
    else finish s (.delivered (Delivery.ofUCode code))
  | .response a =>
    if tied s r a then progress (recheck { s with ready := true }) r (some a)
    else progress s r none
  | .poll =>
    if s.forgotten then s else waitStep s r ((s.reg.map Registration.target).getD s.tenure)
  | .register target => if s.forgotten then s else waitStep s r target
  | .notify => progress (recheck { s with ready := true }) r none
  | .arm n =>
    if s.forgotten then s else
      { s with reg := s.reg.map fun g => if g.serial == n then { g with armed := true } else g }
  | .fire n =>
    if s.reg.any (fun g => g.serial == n && g.armed) then
      progress (recheck { s with ready := true }) r none
    else s
  | .peerDeath =>
    let t := recheck { s with ready := true }
    if s.now > r.start + r.ttl then progress t r none
    else if s.sent then finish t (.delivered (Delivery.ofUCode .unavailable)) else s
  | .clockFailed =>
    finish { s with clockFailed := true } (.delivered (expiry s))
  | .abandon pass => if s.forgotten then s else release (finish s .abandoned) pass
  | .lose => forgetHandle s
  | _ => s

/-- Runtime events complete asynchronously; poll and register are the caller's own synchronous
progress, and abandonment, loss and observation are caller actions. -/
def Action.async : Action → Bool
  | .submit _ | .response _ | .notify | .fire _ | .peerDeath | .clockFailed => true
  | _ => false

/-- Caller and runtime transitions. Every asynchronous terminal edge goes through
`wakeRetired`, so a registered waiter is never left without a wake. -/
def active (s : Slot) (r : Request) (a : Action) : Slot :=
  if a.async then wakeRetired s (activeCore s r a) else activeCore s r a

/-- Terminal processing never changes the decision. A lost handle remains charged. -/
def retired (s : Slot) (e : End) (a : Action) : Slot :=
  if s.forgotten then s else
  match e, a with
  | .delivered _, .lose => if s.dropped || s.owned.isEmpty then s else forgetHandle s
  | .delivered d, .observe => if s.dropped then s else { s with observed := some d }
  | .delivered _, .abandon pass => release { s with dropped := true } pass
  | .abandoned, .cleanup pass => release s pass
  | .delivered _, .cleanup pass => if s.dropped || s.observed.isSome then release s pass else s
  | _, _ => s

/-- Refuse old samples and callback generations before touching the slot. Strictly past logical
deadline `D` (`r.start + r.ttl < now`), close the pending tenure as `DeadlineExceeded` FIRST
before running any transition — separating handle disposal from decision commitment. -/
def drive (s : Slot) (generation now : Nat) (a : Action) : Slot :=
  if generation != s.tenure || now < s.now then s
  else
    let t := closeIfExpired s now
    match t.outcome, t.request with
    | some e, _ => retired t e a
    | none, some r => active t r a
    | _, _ => t

/-- Typed protection result for a particular received request. -/
inductive RequestWire where
  /-- No protected verification. -/
  | unchecked
  /-- The protected frame passed all applicable verification. -/
  | verified
  /-- Verification refused the frame. -/
  | rejected
  deriving DecidableEq, Repr

/-- Evidence from the server ingress adapter, attached to one received request copy. -/
structure RequestReceipt where
  /-- Complete checked request including route and original bytes. -/
  request : Request
  /-- Transport receipt clock sample. -/
  receivedAt : Nat
  /-- Prerequisite checks. -/
  gates : Prerequisites
  /-- Physical payload form. -/
  outer : Outer
  /-- Server operation permits an absent plain request payload. -/
  allowAbsent : Bool
  /-- Payload admission, including any required preflight. -/
  preflight : Bool
  /-- Applicable verification result. -/
  wire : RequestWire
  /-- Decoder result for a present application payload. -/
  decoded : Bool
  deriving DecidableEq, Repr

/-- Stop at the first failed applicable gate. Permitted absence skips the decoder. -/
def requestFailure (r : Request) (now : Nat) (e : RequestReceipt) : Option UCode :=
  if e.request != r || e.receivedAt != now then some .failedPrecondition
  else if !e.gates.envelope then some .invalidArgument
  else if !e.gates.metadata then some .failedPrecondition
  else if !e.gates.peer then some .unauthenticated
  else if r.protectedRoute && (r.source.host.isEmpty || r.method.host.isEmpty) &&
      !e.gates.member then some .permissionDenied
  else if r.ttl == 0 then some .invalidArgument
  else if now < r.start || now > r.start + r.ttl then some .deadlineExceeded
  else if !r.protectedRoute && r.payload.isNone then
    if e.outer == .absent && e.allowAbsent then none else some .invalidArgument
  else if e.outer != (if r.protectedRoute then .header else .plain) || !e.preflight then
    some .invalidArgument
  else if r.protectedRoute && e.wire != .verified then some .unauthenticated
  else if r.payload.isSome && !e.decoded then some .dataLoss
  else none

/-- A handler only emits ordinary results (success or error, refusal kind zero).
The creation time comes from the response ID, independently of the runtime sample. -/
structure HandlerReply where
  /-- Packet handed to transport. -/
  response : Response
  /-- Wall timestamp at response creation. -/
  createdAt : Nat
  /-- Ordinary status from the handler, including application Aborted. -/
  status : UCode
  deriving DecidableEq, Repr

/-- One method handler can run concurrently with arbitrary indexed caller slots. -/
structure System where
  /-- Runtime sample. -/
  now : Nat := 0
  /-- Fresh generation, also unique across slots. -/
  next : Nat := 0
  /-- Independent caller registrations indexed by slot key. -/
  slots : Nat → Option Slot := fun _ => none
  /-- Registered handler. -/
  method : Option (Uri × ResultType) := none
  /-- Already dispatched work. -/
  handler : Option (Request × ResultType) := none
  /-- Successful handoffs. -/
  traffic : List Request := []
  /-- Transport-admitted requests with verified receipt timestamp (`receivedAt ≤ start + ttl`). -/
  received : List RequestReceipt := []
  /-- Peer effects, once per request. -/
  dispatched : List Nat := []
  /-- Ordinary handler replies retained with their status and creation timestamp. -/
  replies : List HandlerReply := []
  /-- Capacity and transport failures. -/
  refusals : List UCode := []
  /-- Status-detail and fieldless-message codec registered by the method contract. The default
  registers none. -/
  statusCodec : UPProtocol.Basics.StatusCodec := .unsupported

/-- One runtime operation at a monotonic clock sample. -/
inductive Event where
  /-- Allocate an unused or released slot. -/
  | invoke (index : Nat) (i : Invocation)
  /-- Tagged caller event. -/
  | act (index : Nat) (generation : Nat) (a : Action)
  /-- Attach handler. -/
  | register (u : Uri) (kind : ResultType)
  /-- Block future dispatch. -/
  | unregister
  /-- Explicit transport receipt checking request TTL (`r.start ≤ now ≤ start + ttl`). -/
  | receive (id : Nat) (receipt : RequestReceipt)
  /-- Peer handles a transport-admitted request. -/
  | dispatch (id : Nat)
  /-- Complete with the creation timestamp from the emitted response ID. -/
  | complete (result : Finish) (handoff : UCode) (createdAt : Nat)
  /-- Route a server answer to the caller. -/
  | deliver (index : Nat) (generation id : Nat) (arrival : Arrival)

/-- Close every pending slot strictly past its deadline across the whole system. -/
def closeAllDue (m : System) (now : Nat) : System :=
  { m with
    now
    slots := fun i => (m.slots i).map (fun s => closeIfExpired s now) }

/-- Update only the addressed slot. Append a handoff exactly on the unsent-to-sent edge. -/
def put (m : System) (i : Nat) (s : Slot) (transmit : Bool) : System :=
  { m with
    slots := fun k => if k == i then some s else m.slots k,
    traffic := m.traffic ++ (if transmit then s.request.toList else []) }

/-- The caller has given up its handle: it was not forgotten (a lost handle stays charged), and
it was either dropped or the call was abandoned. -/
def handleGivenUp (s : Slot) : Bool := !s.forgotten && (s.dropped || s.outcome == some .abandoned)

/-- Release, terminal retirement and the caller giving up its handle are all required for reuse.
Logical completion and owned-resource release alone never return the slot: a delivered call
whose handle is still held (observed, cleaned up, but not dropped) or was forgotten keeps its
slot. The handle is given up by dropping it (`dropped`) or by abandoning the call
(`.abandoned`) (`req~sdk-owned-frame-async-kept-forgotten-slot-not-reused~1`). -/
def available (s : Slot) : Bool := s.outcome.isSome && s.owned.isEmpty && handleGivenUp s

/-- A capacity refusal is observable and does not overwrite admitted work. -/
def refuse (m : System) (c : UCode) : System := { m with refusals := m.refusals ++ [c] }

/-- A verifier can reject a local handoff but cannot turn it into a refusal answer.
This check never upgrades unchecked input. The ordinary branch still checks outer status. -/
def HandlerReply.bindWire (q : HandlerReply) : ResponseWire → ResponseWire
  | .final st k | .advisory st k =>
    .rejected (if validRefusal st k then .inconsistentEvidence else .corrupt)
  | .ordinary st =>
    if st = q.status then .ordinary st else .rejected .statusMismatch
  | w => w

/-- A system request ID fixes its method and issuer. A different request may receive the
same response ID from another issuer without inheriting this handoff. -/
def HandlerReply.answers (q : HandlerReply) (a : Response) : Bool :=
  q.response.reqid == a.reqid && q.response.id == a.id

/-- Check the sent endpoints against the request. The tie checks the raw received endpoints
in the caller's context. Only protected routes compare received status at the wire gate.
The bytes must match even without a decoded candidate. Use the queued projection only
for this comparison when omitted. Neither the packet nor the checked copy changes. -/
def bindAction (m : System) : Action → Option Action
  | .response x =>
    let a := x.packet.response
    match m.replies.find? (·.answers a) with
    | none => some (.response x)
    | some q =>
      let r := x.evidence.request
      let sent := { a with
        source := r.method
        sink := r.source
        code := if r.protectedRoute then q.response.code else a.code
        parsed := a.parsed <|> q.response.parsed }
      if sent != q.response || (a.ttl != 0 && x.packet.createdAt.any (· != q.createdAt)) then none
      else
        let e := { x.evidence with wire := q.bindWire x.evidence.wire }
        some (.response { x with evidence := e })
  | a => some a

/-- Bind any local reply before driving the addressed slot. -/
def act (m : System) (i : Nat) (n : Nat) (a : Action) : System :=
  match m.slots i, bindAction m a with
  | none, _ => m
  | some _, none => refuse m .failedPrecondition
  | some s, some action =>
    let t := drive s n m.now action
    put m i t (!s.sent && t.sent)

/-- Retain only a matching receipt that passed all applicable gates in order. -/
def receiveRequest (m : System) (id : Nat) (e : RequestReceipt) : System :=
  match m.traffic.find? (·.id == id) with
  | none => refuse m .notFound
  | some r =>
    match requestFailure r m.now e with
    | some why => refuse m why
    | none =>
      if m.received.any (fun p => p.request.id == id) then refuse m .failedPrecondition
      else { m with received := m.received ++ [e] }

/-- Check the stored evidence against actual traffic, using receipt time for request TTL. -/
def dispatch (m : System) (id : Nat) : System :=
  if m.handler.isSome then refuse m .resourceExhausted
  else match m.method, m.traffic.find? (·.id == id),
      m.received.find? (fun e => e.request.id == id) with
    | some (u, k), some r, some e =>
      if r.method == u && !m.dispatched.contains id && e.receivedAt ≤ m.now &&
          (requestFailure r e.receivedAt e).isNone then
        { m with handler := some (r, k), dispatched := m.dispatched ++ [id] }
      else refuse m .failedPrecondition
    | _, _, _ => refuse m .notFound

/-- Couple registrations, requests, transport receipt, peer effects, handoff outcomes and
delivery. Closes every pending tenure strictly past `D` before any transition. -/
def step (m : System) (now : Nat) (e : Event) : System :=
  if now < m.now then m else
  let t := closeAllDue m now
  match e with
  | .invoke i args =>
    if (t.slots i).all available then
      put { t with next := t.next + 1 } i (beginCall t.next (2 * t.next) now args) false
    else refuse t .resourceExhausted
  | .act i n a => act t i n a
  | .register u k =>
    if !u.method then refuse t .invalidArgument
    else if t.handler.isSome || t.method.isSome then refuse t .resourceExhausted
    else { t with method := some (u, k) }
  | .unregister => { t with method := none }
  | .receive id e => receiveRequest t id e
  | .dispatch id => dispatch t id
  | .complete result code createdAt =>
    match t.handler with
    | none => refuse t .failedPrecondition
    | some (r, k) =>
      match answer t.statusCodec r k result with
      | none => refuse t .invalidArgument
      | some a =>
        let done := { t with handler := none }
        let status := match result with
          | .success _ => UCode.ok
          | .failure err _ => err.code
        if code = .ok then { done with replies := t.replies ++ [⟨a, createdAt, status⟩] }
        else refuse done code
  | .deliver i n id x =>
    if id != x.packet.response.id then refuse t .failedPrecondition
    else if t.replies.any (·.answers x.packet.response) then act t i n (.response x)
    else refuse t .notFound

/-- Execute a finite runtime trace from a supplied initial system. -/
def runFrom (m : System) (es : List (Nat × Event)) : System :=
  es.foldl (fun m e => step m e.1 e.2) m

/-- Execute a finite runtime trace. -/
def run (es : List (Nat × Event)) : System := es.foldl (fun m e => step m e.1 e.2) {}

end UPProtocol.Execution.Rpc
