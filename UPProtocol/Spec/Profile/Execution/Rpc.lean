import UPProtocol.Spec.Execution.Rpc
import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Spec.Profile.Wires.Serialized

/-!
# Profile Execution RPC: clocks, tenure tie, wire age, ledger, server admission & leases

Owns all Rust-profile RPC refinements above neutral `UPProtocol.Spec.Execution.Rpc`:
* Typed `ResponseVerdict` bound to the actual `Response` status/body,
  distinguishing plain-route non-OK, contract-permitted absence, and plain-route present-payload
  wire checks; unprotected counted once and NEVER populates `lastAdvisory`.
* Separate fallible wall-clock (`wall`) and monotonic-clock (`mono`)
  domains; failed required deadline-clock read expires every pending call once and counts
  `deadlineClockFailures` without frame refusals; well-formed instant execution (`stepInstant`)
  runs all eligible equal-time completions at `D` before the closing phase at `D`.
* Full tenure tie (slot, tenure, sent, correlation, peer ID,
  peer incarnation) runs FIRST outside the call slot — mismatches NEVER mutate `lastOrdinary` or
  `timeoutDiag`. After a successful tie, applicable pre-substitution declared-sender membership
  (E2E non-explicit-only route with empty raw source authority) runs BEFORE wall-clock/TTL checks.
* Single response TTL (`ev.response.ttl`) and wall-clock age
  check; zero TTL skips clock read and never expires; positive TTL uses wall time independently
  of call deadline, matching `UPProtocol.Profile.Wires.Serialized`.
* Single external arrival entry point (`deliver` ->
  `deliverIngress`) with unified per-cause route ledger (`IngressCounters`) conserving exact
  refusal count `1` on every refusing exit.
* Distinct `ServerRequest` with ordered 4-stage admission (TTL/clock -> payload/
  protected-native preflight -> E2E wire -> decode), separate per-cause server counters, and
  explicit handler completion (`serverComplete`) with sent/unsent answer accounting.
* Independent `leaseHeld: Bool` blocking slot reuse until explicit `dropLease`.

## Main definitions

`ClockSample`, `PreWireRefusal`, `ResponseVerdict`, `ArrivalEvidence`, `TimeoutDiagnostic`,
`ProfileSlot`, `IngressCounters`, `ServerRequest`, `ServerAdmitVerdict`, `ProfileSystem`,
`ProfileAction`, `ProfileEvent`, `deliverIngress`, `serverAdmit`, `stepProfile`, `stepInstant`,
`runProfile`.

## Main theorems

See `UPProtocol.Thm.Profile.Execution.Rpc`.

## up-spec References

* `safety/requirements/up-rust/up-l2/api/rpc-response-admission-and-outcomes.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-deadlines-and-correlation.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-server-requests.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-server-refusals-and-sets.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-response-checks.adoc`
* `safety/requirements/up-rust/up-l1/runtime/allocation-waits-clocks-and-qos.adoc`
* `safety/requirements/up-rust/up-l1/route-observation/ttl-judgement-and-rounding.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/server-refusal-answers.adoc`
* `safety/requirements/up-rust/up-l1/runtime/lease-drops.adoc`
-/

namespace UPProtocol.Profile.Execution.Rpc

open UPProtocol.Execution
open UPProtocol.Execution.Rpc

/-- Dual clock sample separating monotonic time from wall time.
`wall = none` represents a failed required wall-clock read (expiring pending RPC calls);
an ordinary wall-clock adjustment is never reinterpreted as monotonic rollback. -/
structure ClockSample where
  /-- Monotonic clock reading (`none` = monotonic read failure / rollback). -/
  mono : Option Nat
  /-- Wall clock reading (`none` = wall clock unreadable/unavailable). -/
  wall : Option Nat
  deriving DecidableEq, Repr

/-- Convenience constructor when both clocks read the same valid millisecond sample. -/
def ClockSample.both (t : Nat) : ClockSample := ⟨some t, some t⟩

/-- Convenience constructor when wall clock reading fails while monotonic clock is valid. -/
def ClockSample.wallFailed (monoMs : Nat) : ClockSample := ⟨some monoMs, none⟩

/-- Pre-wire and wire admission refusal causes at the Rust RPC boundary. -/
inductive PreWireRefusal where
  /-- Sender failed applicable pre-substitution declared-sender membership check. -/
  | membership
  /-- Positive-TTL response wire age exceeded `ev.response.ttl` under wall clock (DC1(e)). -/
  | wireExpired
  /-- Wall clock reading unavailable or invalid on a positive-TTL response. -/
  | wallClockInvalid
  /-- Header/framing corruption, plain-route wire failure, or inconsistent verdict. -/
  | wireCorrupt
  /-- Absent OK payload when the operation contract requires a payload. -/
  | missingPayload
  deriving DecidableEq, Repr

/-- Typed response verdict replacing bare `protectedReply: Bool`. -/
inductive ResponseVerdict where
  /-- Failed pre-wire or wire integrity checks (applicable on BOTH plain and protected routes). -/
  | preWireRefusal (cause : PreWireRefusal)
  /-- Plain-route present payload passed the route's wire check. -/
  | plainPayloadOk
  /-- Ordinary unprotected response on a protected route. Counted once in route and slot
  unprotected counters and NEVER populates `lastAdvisory`. -/
  | unprotected (code : RawCode)
  /-- Verified E2E result 2: terminal `Aborted` with named E2E refusal kind. -/
  | verifiedFinal (kind : Nat)
  /-- Verified E2E result 3: nonterminal advisory with named E2E refusal kind; call stays OPEN. -/
  | verifiedAdvisory (kind : Nat)
  /-- Verified E2E result 1: terminal ordinary failure with exact signed status and optional
  diagnostics (retaining unknown signed codes like `17` or `-1`). -/
  | verifiedOrdinaryFailure (status : RawCode) (body : Option Bytes)
      (parsed : Option ReceivedStatus)
  /-- Verified E2E result 0: terminal regular success answer. -/
  | verifiedSuccess (body : Option Bytes)
  deriving DecidableEq, Repr

/-- Project a profile verdict to the neutral `Execution.Rpc.ArrivalClass`. -/
def ResponseVerdict.toNeutral : ResponseVerdict → ArrivalClass
  | .preWireRefusal _ => .refused .failedPrecondition
  | .unprotected _ => .refused .unauthenticated
  | .verifiedFinal k => .finalRefusal k
  | .verifiedAdvisory k => .advisory k
  | .plainPayloadOk | .verifiedOrdinaryFailure .. | .verifiedSuccess _ => .terminal

/-- Valid E2E refusal kind tags (non-zero wire refusal codes from `e2e-profile-v1`). -/
def validRefusalKind (k : Nat) : Bool := 1 ≤ k && k ≤ 8

/-- Explicit ordered arrival evidence carried across the Rust admission boundary.
Uses `response.ttl` as the SINGLE response TTL (eliminating duplicate-TTL bypass, /
) and separates `rawSource` (pre-substitution source for membership trigger) from peer
identity/incarnation tie fields. -/
structure ArrivalEvidence where
  /-- Underlying neutral response metadata (carries the single `ttl`, `code`, `body`). -/
  response : Response
  /-- Response creation wall timestamp derived from the response UUIDv7. -/
  responseCreatedAt : Nat
  /-- Uncompleted raw source UUri before authority substitution (empty host triggers membership
  on non-explicit-only E2E routes). Defaults to `response.source`. -/
  rawSource : Uri := response.source
  /-- Result of declared-sender membership check on `rawSource`. -/
  peerMember : Bool := true
  /-- Observed peer identity when peer identity tie is enforced. -/
  peerId : Option Uri := none
  /-- Observed peer incarnation when incarnation tie is enforced. -/
  peerIncarnation : Option Nat := none
  /-- Typed wire/protection verdict (bound to `response` by `verdictConsistent`). -/
  verdict : ResponseVerdict
  deriving DecidableEq, Repr

/-- Ordinary refusal recorded inside a tied call slot separately from verified advisories. -/
inductive OrdinaryRefusal where
  /-- Pre-wire or wire refusal cause (NEVER peer tenure-tie mismatch). -/
  | preWire (cause : PreWireRefusal)
  /-- Unprotected response refusal. -/
  | unprotected (code : RawCode)
  deriving DecidableEq, Repr

/-- Timeout diagnostic surfacing the last verified advisory ahead of any ordinary refusal,
plus explicit required deadline-clock read failure. -/
inductive TimeoutDiagnostic where
  /-- Required deadline-clock read failed while pending. -/
  | deadlineClockReadFailure
  /-- Last verified result-3 advisory kind. -/
  | verifiedAdvisory (kind : Nat)
  /-- Last ordinary pre-wire or unprotected refusal. -/
  | ordinaryRefusal (cause : OrdinaryRefusal)
  /-- Pure deadline expiry with no prior refusal. -/
  | deadline
  deriving DecidableEq, Repr

/-- Profile terminal delivery carrying exact signed `RawCode`, matched and mismatched diagnostics,
and optional verified final refusal kind. -/
structure ProfileDelivery where
  /-- Exact signed completion status (`0` = OK; retains unknown signed codes like `17`, `-1`). -/
  code : RawCode
  /-- Optional payload or diagnostic bytes. -/
  bytes : Option Bytes := none
  /-- Optional matched diagnostic status (`d.code = code`). -/
  details : Option ReceivedStatus := none
  /-- Optional mismatched diagnostic status exposed only as diagnostics (`d.code ≠ code`). -/
  mismatchedDetails : Option ReceivedStatus := none
  /-- Named E2E refusal kind for verified result-2 final rejections. -/
  finalRefusalKind : Option Nat := none
  deriving DecidableEq, Repr

/-- Construct a profile delivery for a canonical `UCode`. -/
def ProfileDelivery.ofUCode (c : UCode) : ProfileDelivery := { code := RawCode.ofUCode c }

/-- Profile terminal state. -/
inductive ProfileEnd where
  /-- Completed with a delivery. -/
  | delivered (d : ProfileDelivery)
  /-- Explicitly abandoned before logical deadline. -/
  | abandoned
  /-- Handle lost without cleanup. -/
  | lost
  deriving DecidableEq, Repr

/-- Profile RPC call slot separating logical deadline completion, observation, timer delivery,
owner charges, lease ownership (`leaseHeld`), peer ties, and typed protected diagnostics. -/
structure ProfileSlot where
  /-- Local generation / tenure. -/
  tenure : Nat
  /-- Last wall-clock sample seen by this slot. -/
  wallNow : Nat
  /-- Validated request (absent only on local validation failure). -/
  request : Option Request := none
  /-- Expected peer identity when peer identity tie is enforced. -/
  expectedPeer : Option Uri := none
  /-- Expected peer incarnation when incarnation tie is enforced. -/
  expectedIncarnation : Option Nat := none
  /-- Explicit-only route skips empty-authority declared-sender membership. -/
  explicitOnlyRoute : Bool := false
  /-- Request handed off to transport. -/
  sent : Bool := false
  /-- Still-charged owner identities. -/
  owned : List Owner := [.request, .result, .callback]
  /-- Released owner audit log. -/
  released : List Owner := []
  /-- Independent caller lease handle ownership. Observing does NOT clear this. -/
  leaseHeld : Bool := true
  /-- Immutable terminal outcome once decided. -/
  outcome : Option ProfileEnd := none
  /-- Wall timestamp of logical completion (separate from observation & timer delivery). -/
  logicalClosedAt : Option Nat := none
  /-- Caller observation of delivered outcome. -/
  observed : Option ProfileDelivery := none
  /-- Timestamp of observation. -/
  observedAt : Option Nat := none
  /-- Whether an asynchronous timer wakeup was delivered. -/
  timerDelivered : Bool := false
  /-- Last verified result-3 advisory kind ONLY. -/
  lastAdvisory : Option Nat := none
  /-- Last ordinary pre-wire or unprotected refusal (NEVER mutated by failed peer tie). -/
  lastOrdinary : Option OrdinaryRefusal := none
  /-- Count of unprotected responses on this protected call. -/
  unprotectedCount : Nat := 0
  /-- Recorded timeout diagnostic on logical deadline close. -/
  timeoutDiag : Option TimeoutDiagnostic := none
  deriving DecidableEq, Repr

/-- Compute timeout diagnostic: last verified advisory takes precedence over last ordinary
refusal; unprotected responses never enter `lastAdvisory`. -/
def timeoutDiagnostic (s : ProfileSlot) : TimeoutDiagnostic :=
  match s.lastAdvisory with
  | some k => .verifiedAdvisory k
  | none =>
    match s.lastOrdinary with
    | some o => .ordinaryRefusal o
    | none => .deadline

/-- Logical wall-clock deadline `D = r.start + r.ttl` (`req~ssr-rpc-ttl-wall-clock~1`). -/
def callDeadline (r : Request) : Nat := r.start + r.ttl

/-- Initialize a profile slot with `leaseHeld = true` at wall creation time `wallNow`. -/
def beginProfileCall (tenure id wallNow : Nat) (i : Invocation)
    (expectedIncarnation : Option Nat := none) (expectedPeer : Option Uri := none)
    (explicitOnlyRoute : Bool := false) : ProfileSlot :=
  match prepare id wallNow i with
  | .error code =>
    { tenure, wallNow, expectedPeer, expectedIncarnation, explicitOnlyRoute, leaseHeld := true,
      outcome := some (.delivered (ProfileDelivery.ofUCode code)),
      logicalClosedAt := some wallNow }
  | .ok r =>
    { tenure, wallNow, request := some r, expectedPeer, expectedIncarnation, explicitOnlyRoute,
      leaseHeld := true }

/-- Close a single slot at its logical wall-clock deadline `D` if it is still pending and
`D < wall` (when `strict = true`) or `D ≤ wall` (when `strict = false`). -/
def closeSlotIfDue (s : ProfileSlot) (wall : Nat) (strict : Bool) : ProfileSlot :=
  match s.outcome, s.request with
  | none, some r =>
    let d := callDeadline r
    let isDue := if strict then d < wall else d ≤ wall
    if isDue then
      { s with
        wallNow := wall
        outcome := some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
        logicalClosedAt := some d
        timeoutDiag := some (timeoutDiagnostic s) }
    else { s with wallNow := wall }
  | _, _ => { s with wallNow := wall }

/-- Expire a still-pending slot due to a failed required wall-clock read.
Returns `(updatedSlot, expiredNow)` where `expiredNow = true` iff this call transitioned from
pending to expired (so already-committed outcomes are kept untouched and not recounted). -/
def expireSlotOnClockFailure (s : ProfileSlot) : ProfileSlot × Bool :=
  match s.outcome, s.request with
  | none, some _ =>
    ({ s with
        outcome := some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
        timeoutDiag := some .deadlineClockReadFailure }, true)
  | _, _ => (s, false)

/-- Check full tenure tie: slot presence, matching tenure, open call, sent request, correlation,
peer identity tie, and peer incarnation tie. -/
inductive TieResult where
  /-- Tie succeeded for active sent request `r`. -/
  | tied (r : Request)
  /-- Response arrived after completion or for an old/reused tenure. -/
  | late
  /-- Response arrived before the request was handed off. -/
  | preSend
  /-- Response did not match request correlation. -/
  | unrelated
  /-- Correlated request matched slot, but peer identity or incarnation failed tie. -/
  | peerMismatch
  deriving DecidableEq, Repr

/-- Perform the complete tenure tie BEFORE touching the call slot. -/
def checkTenureTie (slot : Option ProfileSlot) (generation : Nat) (ev : ArrivalEvidence) :
    TieResult :=
  match slot with
  | none => .unrelated
  | some s =>
    if s.tenure != generation || s.outcome.isSome then .late
    else if !s.sent then .preSend
    else match s.request with
      | none => .unrelated
      | some r =>
        if !correlated r ev.response then .unrelated
        else if s.expectedPeer.any (fun p => ev.peerId != some p) ||
            s.expectedIncarnation.any (fun exp => ev.peerIncarnation != some exp) then
          .peerMismatch
        else .tied r

/-- Applicable pre-substitution declared-sender membership trigger (`rpc-response-checks.adoc:252`,
): runs on non-explicit-only E2E routes when raw source has empty authority. -/
def membershipApplies (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence) : Bool :=
  r.protectedRoute && !s.explicitOnlyRoute && ev.rawSource.host == ""

/-- Check post-tie pre-wire admission in strict sealed order:
1. Applicable declared-sender membership (BEFORE wall clock or TTL!).
2. Response wire TTL age using SINGLE `ev.response.ttl` and fallible `wallNow` (zero TTL skips
   wall-clock read and never expires!). -/
def checkArrivalAdmission (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (wallNow : Option Nat) : Option PreWireRefusal :=
  if membershipApplies s r ev && !ev.peerMember then some .membership
  else if ev.response.ttl == 0 then none
  else match wallNow with
    | none => some .wallClockInvalid
    | some w =>
      if w > ev.responseCreatedAt + ev.response.ttl then some .wireExpired else none

/-- Check that a protected-route verdict is consistent with the actual response attributes and
body, preventing forged verdicts that disagree with outer `commstatus` or carry invalid refusal
kinds. -/
def protectedVerdictConsistent (ev : ArrivalEvidence) : Bool :=
  match ev.verdict with
  | .preWireRefusal _ | .unprotected _ => true
  | .plainPayloadOk => false
  | .verifiedAdvisory kind =>
    ev.response.code == some (RawCode.ofUCode .aborted) && validRefusalKind kind
  | .verifiedFinal kind =>
    ev.response.code == some (RawCode.ofUCode .aborted) && validRefusalKind kind
  | .verifiedOrdinaryFailure status body _ =>
    status != 0 && ev.response.code == some status && ev.response.body == body
  | .verifiedSuccess body =>
    (ev.response.code.getD 0 == 0) && ev.response.body == body && body.isSome

/-- Unified client-arrival outcome tag for exact route-ledger accounting. -/
inductive ClientRefusalCause where
  /-- Late arrival for completed/old tenure. -/
  | late
  /-- Pre-send arrival. -/
  | preSend
  /-- Unrelated request correlation. -/
  | unrelated
  /-- Failed peer identity or incarnation tie (recorded outside call slot). -/
  | peerTieMismatch
  /-- Failed applicable raw declared-sender membership. -/
  | undeclaredSource
  /-- Positive-TTL response expired under wall clock. -/
  | wireExpired
  /-- Wall clock unreadable for positive-TTL response. -/
  | wallClockInvalid
  /-- Wire corruption, plain-route wire refusal, or inconsistent verdict. -/
  | wireCorrupt
  /-- Absent OK payload disallowed by operation contract. -/
  | missingPayload
  /-- Unprotected response on protected route. -/
  | unprotected
  deriving DecidableEq, Repr

/-- Map a `PreWireRefusal` to its exact route-ledger refusal cause. -/
def PreWireRefusal.toCause : PreWireRefusal → ClientRefusalCause
  | .membership => .undeclaredSource
  | .wireExpired => .wireExpired
  | .wallClockInvalid => .wallClockInvalid
  | .wireCorrupt => .wireCorrupt
  | .missingPayload => .missingPayload

/-- Internal response application for a ALREADY-TIED open slot at `wallNow ≤ callDeadline r`
Returns `(updatedSlot, optionalRefusalCause)` so the
single external `deliverIngress` path debits the route ledger ONCE under the deciding cause. -/
def applyTiedResponse (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (wallNow : Option Nat) : ProfileSlot × Option ClientRefusalCause :=
  match checkArrivalAdmission s r ev wallNow with
  | some pre =>
    ({ s with lastOrdinary := some (.preWire pre) }, some pre.toCause)
  | none =>
    let closedAt := wallNow
    if !r.protectedRoute then
      let rawCode : RawCode := ev.response.code.getD 0
      if rawCode != 0 then
        -- Non-E2E non-OK completes directly without invoking payload wire check.
        let d := consume ev.response
        ({ s with
          outcome := some (.delivered ⟨d.code, d.bytes, d.details, d.mismatchedDetails, none⟩)
          logicalClosedAt := closedAt }, none)
      else match ev.response.body with
        | none =>
          -- Non-E2E OK with absent payload depends on operation contract.
          if r.allowAbsentPayload then
            ({ s with
              outcome := some (.delivered ⟨0, none, none, none, none⟩)
              logicalClosedAt := closedAt }, none)
          else
            ({ s with lastOrdinary := some (.preWire .missingPayload) }, some .missingPayload)
        | some b =>
          -- Non-E2E OK with present payload MUST pass wire check.
          match ev.verdict with
          | .preWireRefusal cause =>
            ({ s with lastOrdinary := some (.preWire cause) }, some cause.toCause)
          | .plainPayloadOk =>
            ({ s with
              outcome := some (.delivered ⟨0, some b, none, none, none⟩)
              logicalClosedAt := closedAt }, none)
          | .verifiedSuccess body =>
            if body == some b then
              ({ s with
                outcome := some (.delivered ⟨0, some b, none, none, none⟩)
                logicalClosedAt := closedAt }, none)
            else
              ({ s with lastOrdinary := some (.preWire .wireCorrupt) }, some .wireCorrupt)
          | _ =>
            ({ s with lastOrdinary := some (.preWire .wireCorrupt) }, some .wireCorrupt)
    else
      -- Protected (E2E) route: require consistent wire verdict.
      if !protectedVerdictConsistent ev then
        ({ s with lastOrdinary := some (.preWire .wireCorrupt) }, some .wireCorrupt)
      else match ev.verdict with
        | .preWireRefusal cause =>
          ({ s with lastOrdinary := some (.preWire cause) }, some cause.toCause)
        | .unprotected code =>
          ({ s with
            unprotectedCount := s.unprotectedCount + 1
            lastOrdinary := some (.unprotected code) }, some .unprotected)
        | .verifiedAdvisory kind =>
          ({ s with lastAdvisory := some kind }, none)
        | .verifiedFinal kind =>
          ({ s with
            outcome := some (.delivered
              { code := RawCode.ofUCode .aborted, finalRefusalKind := some kind })
            logicalClosedAt := closedAt }, none)
        | .verifiedOrdinaryFailure status body parsed =>
          let matched := parsed.filter fun d => body.isSome && decide (d.code = status)
          let mismatched := parsed.filter fun d => body.isSome && decide (d.code ≠ status)
          ({ s with
            outcome := some (.delivered ⟨status, body, matched, mismatched, none⟩)
            logicalClosedAt := closedAt }, none)
        | .verifiedSuccess body =>
          ({ s with
            outcome := some (.delivered ⟨0, body, none, none, none⟩)
            logicalClosedAt := closedAt }, none)
        | .plainPayloadOk =>
          ({ s with lastOrdinary := some (.preWire .wireCorrupt) }, some .wireCorrupt)

/-- Release eligible owners from the slot. Does NOT clear `leaseHeld`. -/
def releaseOwners (s : ProfileSlot) (p : Pass) : ProfileSlot :=
  { s with owned := clean s.owned p, released := s.released ++ s.owned.filter p.canFree }

/-- Slot reuse requires terminal outcome, zero remaining owner charges, AND explicit
lease drop (`leaseHeld = false`). -/
def slotAvailable (s : ProfileSlot) : Bool :=
  s.outcome.isSome && s.owned.isEmpty && !s.leaseHeld

/-- Caller and lifecycle actions on a profile slot. Response arrivals are NOT a slot action:
they enter ONLY through `ProfileEvent.deliver` -> `deliverIngress`. -/
inductive ProfileAction where
  /-- Submit request to transport. -/
  | submit (code : UCode)
  /-- Timer closing phase at deadline `D` after equal-time completions. -/
  | closeDeadline
  /-- Explicit caller abandonment (only wins BEFORE logical deadline close). -/
  | abandon (pass : Pass)
  /-- Caller observes delivered result (does NOT drop lease). -/
  | observe
  /-- Explicit caller lease drop (enables reuse once outcome & owners are cleared). -/
  | dropLease
  /-- Deferred owner cleanup pass (does NOT drop lease). -/
  | cleanup (pass : Pass)
  deriving DecidableEq, Repr

/-- Drive a single profile slot at wall time `wallNow` for caller/lifecycle actions.
Strictly past `D` (`D < wall`), the slot closes at `D` FIRST before any later action (`abandon`
at `D + 1`, etc.) can run. -/
def driveProfile (s : ProfileSlot) (generation wall : Nat) (a : ProfileAction) : ProfileSlot :=
  if generation != s.tenure then s
  else
    let s1 := closeSlotIfDue s wall true
    match s1.outcome, s1.request with
    | some (.delivered d), _ =>
      match a with
      | .observe =>
        if !s1.leaseHeld then s1
        else { s1 with observed := some d, observedAt := some wall }
      | .dropLease => { s1 with leaseHeld := false }
      | .abandon pass => releaseOwners { s1 with leaseHeld := false } pass
      | .cleanup pass =>
        if !s1.leaseHeld || s1.observed.isSome then releaseOwners s1 pass else s1
      | .closeDeadline => { s1 with timerDelivered := true }
      | _ => s1
    | some .abandoned, _ =>
      match a with
      | .dropLease => { s1 with leaseHeld := false }
      | .cleanup pass => releaseOwners s1 pass
      | _ => s1
    | some .lost, _ => s1
    | none, some _ =>
      match a with
      | .submit code =>
        if s1.sent then s1
        else if code = .ok then { s1 with sent := true }
        else { s1 with
          outcome := some (.delivered (ProfileDelivery.ofUCode code))
          logicalClosedAt := some wall }
      | .closeDeadline =>
        let closed := closeSlotIfDue s1 wall false
        { closed with timerDelivered := true }
      | .abandon pass =>
        releaseOwners { s1 with
          outcome := some .abandoned
          logicalClosedAt := some wall
          leaseHeld := false } pass
      | .dropLease => { s1 with leaseHeld := false }
      | .cleanup pass => releaseOwners s1 pass
      | .observe => s1
    | none, none => s1

/-- Unified external route-and-cause refusal ledger outside individual call slots
-/
structure IngressCounters where
  /-- Responses arriving after completion, for an old tenure, or after slot reuse. -/
  lateResponses : Nat := 0
  /-- Responses arriving before the request was sent. -/
  preSendResponses : Nat := 0
  /-- Responses matching no live slot or failing request correlation. -/
  unrelatedResponses : Nat := 0
  /-- Responses failing peer identity or peer incarnation tie (outside slot). -/
  peerTieMismatch : Nat := 0
  /-- Tied responses refused by applicable declared-sender membership check. -/
  undeclaredSource : Nat := 0
  /-- Tied positive-TTL responses refused as expired under wall clock. -/
  wireExpired : Nat := 0
  /-- Tied positive-TTL responses refused on unreadable wall clock. -/
  wallClockInvalid : Nat := 0
  /-- Tied responses refused for wire corruption, plain-route wire refusal, or verdict mismatch. -/
  wireCorrupt : Nat := 0
  /-- Tied plain-route OK responses refused for missing required payload. -/
  missingPayload : Nat := 0
  /-- Tied protected-route responses refused as unprotected. -/
  unprotectedResponses : Nat := 0
  /-- Pending RPC calls ended as expired due to a failed required deadline-clock read. -/
  deadlineClockFailures : Nat := 0
  /-- Server requests refused for zero TTL. -/
  serverZeroTtl : Nat := 0
  /-- Server requests refused for unreadable wall clock. -/
  serverClockInvalid : Nat := 0
  /-- Server requests refused as expired under wall clock. -/
  serverExpired : Nat := 0
  /-- Server requests refused at payload admission / protected-native preflight. -/
  serverPreflightRefusals : Nat := 0
  /-- Server requests refused by E2E wire verification (including unprotected). -/
  serverWireRefusals : Nat := 0
  /-- Server requests refused at payload decode. -/
  serverDecodeRefusals : Nat := 0
  deriving DecidableEq, Repr

/-- Debit exactly one client refusal cause in the unified route ledger. -/
def IngressCounters.recordClientRefusal (ic : IngressCounters) :
    ClientRefusalCause → IngressCounters
  | .late => { ic with lateResponses := ic.lateResponses + 1 }
  | .preSend => { ic with preSendResponses := ic.preSendResponses + 1 }
  | .unrelated => { ic with unrelatedResponses := ic.unrelatedResponses + 1 }
  | .peerTieMismatch => { ic with peerTieMismatch := ic.peerTieMismatch + 1 }
  | .undeclaredSource => { ic with undeclaredSource := ic.undeclaredSource + 1 }
  | .wireExpired => { ic with wireExpired := ic.wireExpired + 1 }
  | .wallClockInvalid => { ic with wallClockInvalid := ic.wallClockInvalid + 1 }
  | .wireCorrupt => { ic with wireCorrupt := ic.wireCorrupt + 1 }
  | .missingPayload => { ic with missingPayload := ic.missingPayload + 1 }
  | .unprotected => { ic with unprotectedResponses := ic.unprotectedResponses + 1 }

/-- Total client response refusals recorded across all causes in the route ledger. -/
def IngressCounters.totalClientRefusals (ic : IngressCounters) : Nat :=
  ic.lateResponses + ic.preSendResponses + ic.unrelatedResponses + ic.peerTieMismatch +
    ic.undeclaredSource + ic.wireExpired + ic.wallClockInvalid + ic.wireCorrupt +
    ic.missingPayload + ic.unprotectedResponses

/-- Total server admission refusals across all distinct server causes. -/
def IngressCounters.totalServerRefusals (ic : IngressCounters) : Nat :=
  ic.serverZeroTtl + ic.serverClockInvalid + ic.serverExpired +
    ic.serverPreflightRefusals + ic.serverWireRefusals + ic.serverDecodeRefusals

/-- Server E2E wire verification outcome for an incoming request. -/
inductive ServerWireVerdict where
  /-- E2E wire verification succeeded. -/
  | ok
  /-- Request lacked protection on a protected route. -/
  | unprotected
  /-- E2E wire refused the request, producing a final or advisory refusal class. -/
  | refused (final : Bool) (kind : Nat)
  deriving DecidableEq, Repr

/-- Incoming server request distinct from outbound `Invocation`/`Request`, carrying
ordered check evidence per `rpc-server-requests.adoc:524-534`. -/
structure ServerRequest where
  /-- Request identifier. -/
  id : Nat
  /-- Target method URI. -/
  method : Uri
  /-- Caller reply-to URI. -/
  source : Uri
  /-- Request creation wall timestamp from UUIDv7. -/
  createdAt : Nat
  /-- Request wire TTL (`0` is refused at Step 1 before payload checks). -/
  ttl : Nat
  /-- Request priority. -/
  priority : UPriority := .cs4
  /-- Whether this server route selects the E2E wire. -/
  protectedRoute : Bool := false
  /-- Received application payload (absent on a protected route fails preflight/unprotected). -/
  payload : Option Bytes := none
  /-- Result of Step 2 payload admission / protected-native preflight. -/
  preflightOk : Bool := true
  /-- Result of Step 3 E2E wire check (evaluated only after Stages 1–2 succeed). -/
  wireVerdict : ServerWireVerdict := .ok
  /-- Result of payload decode (evaluated only after Steps 1–3 succeed). -/
  decodeOk : Bool := true
  deriving DecidableEq, Repr

/-- Server-side request admission verdict distinguishing every ordered check stage. -/
inductive ServerAdmitVerdict where
  /-- Request passed all 4 ordered stages and was dispatched to handler. -/
  | admitted
  /-- Step 1: zero-TTL RPC request refused before payload checks. -/
  | zeroTtl
  /-- Step 1: wall clock unreadable/invalid before payload checks. -/
  | invalidClock
  /-- Step 1: request expired under wall clock before payload checks. -/
  | expired
  /-- Step 2: payload admission / protected-native preflight failed (incl. protected empty). -/
  | preflightFailed
  /-- Step 3: E2E wire check refused request (unprotected or E2E refusal). -/
  | wireRefused (final : Bool) (kind : Option Nat)
  /-- payload decode failed after E2E wire passed. -/
  | decodeFailed
  /-- No matching handler, busy handler, or duplicate dispatch. -/
  | unmatched
  deriving DecidableEq, Repr

/-- Server answer record (sent reply or unsent refusal/completion answer). -/
structure ServerAnswer where
  /-- Correlated request ID. -/
  reqId : Nat
  /-- Canonical response status code. -/
  code : UCode
  /-- Optional E2E refusal kind for server refusal answers. -/
  refusalKind : Option Nat := none
  /-- Whether reverse handoff succeeded (`false` = accounted unsent answer). -/
  sent : Bool
  deriving DecidableEq, Repr

/-- Two-slot profile RPC system with dual clock domains, unified route ledger, server ordered
admission and completion, and lease-guarded slot reuse. -/
structure ProfileSystem where
  /-- Last valid monotonic sample (never rolled back by ordinary wall-clock adjustments). -/
  monoNow : Nat := 0
  /-- Current wall-clock sample (`none` when last read failed). -/
  wallNow : Option Nat := some 0
  /-- Monotonic tenure counter across slots. -/
  next : Nat := 0
  /-- Two caller slots. -/
  slots : Bool → Option ProfileSlot := fun _ => none
  /-- Registered server handler. -/
  method : Option (Uri × ResultType) := none
  /-- Currently executing server handler (carrying admitted `ServerRequest`). -/
  handler : Option (ServerRequest × ResultType) := none
  /-- Handed-off outbound requests. -/
  traffic : List Request := []
  /-- Admitted and dispatched server request IDs. -/
  dispatched : List Nat := []
  /-- Server answers emitted (sent or accounted unsent). -/
  serverAnswers : List ServerAnswer := []
  /-- Capacity and transport refusals. -/
  refusals : List UCode := []
  /-- Unified route-and-cause refusal ledger outside slots. -/
  ingress : IngressCounters := {}

/-- Close all due slots across the system using wall time (strictly past `D` when `strict = true`,
or at/past `D` when `strict = false`). When `wall = none` (failed required deadline-clock read),
expire every still-pending slot and increment `deadlineClockFailures` ONCE per expired slot
without adding any frame refusal count. -/
def closeAllDue (m : ProfileSystem) (clk : ClockSample) (strict : Bool) : ProfileSystem :=
  let nextMono := match clk.mono with
    | some mn => max m.monoNow mn
    | none => m.monoNow
  match clk.wall with
  | some w =>
    { m with
      monoNow := nextMono
      wallNow := some w
      slots := fun i => (m.slots i).map (fun s => closeSlotIfDue s w strict) }
  | none =>
    let r0 := (m.slots false).map expireSlotOnClockFailure
    let r1 := (m.slots true).map expireSlotOnClockFailure
    let count0 := if r0.any Prod.snd then 1 else 0
    let count1 := if r1.any Prod.snd then 1 else 0
    { m with
      monoNow := nextMono
      wallNow := none
      slots := fun i => if i then r1.map Prod.fst else r0.map Prod.fst
      ingress := { m.ingress with
        deadlineClockFailures := m.ingress.deadlineClockFailures + count0 + count1 } }

/-- Record a server answer (sent or unsent). -/
def addAnswer (m : ProfileSystem) (a : ServerAnswer) : ProfileSystem :=
  { m with serverAnswers := m.serverAnswers ++ [a] }

/-- Ordered 4-stage server admission BEFORE handler dispatch (
`rpc-server-requests.adoc:524-534`):
Step 1: TTL/wall-clock (`zeroTtl`, `invalidClock`, `expired`) — stops before payload checks!
Step 2: Payload admission & protected-native preflight (refuses protected empty payload!).
Step 3: E2E wire check (on protected routes).
Payload decode (after E2E wire). -/
def serverAdmit (m : ProfileSystem) (req : ServerRequest) (reverseCanSend : Bool := true) :
    ServerAdmitVerdict × ProfileSystem :=
  if m.handler.isSome then
    (.unmatched, { m with refusals := m.refusals ++ [.resourceExhausted] })
  else match m.method with
    | none => (.unmatched, { m with refusals := m.refusals ++ [.notFound] })
    | some (u, k) =>
      if req.method != u || m.dispatched.contains req.id then
        (.unmatched, { m with refusals := m.refusals ++ [.failedPrecondition] })
      -- Step 1: TTL / wall clock
      else if req.ttl == 0 then
        let m' := addAnswer { m with
          refusals := m.refusals ++ [.invalidArgument]
          ingress := { m.ingress with serverZeroTtl := m.ingress.serverZeroTtl + 1 } }
          ⟨req.id, .invalidArgument, none, reverseCanSend⟩
        (.zeroTtl, m')
      else match m.wallNow with
        | none =>
          let m' := addAnswer { m with
            refusals := m.refusals ++ [.unavailable]
            ingress := { m.ingress with
              serverClockInvalid := m.ingress.serverClockInvalid + 1 } }
            ⟨req.id, .unavailable, none, reverseCanSend⟩
          (.invalidClock, m')
        | some w =>
          if w > req.createdAt + req.ttl then
            let m' := addAnswer { m with
              refusals := m.refusals ++ [.deadlineExceeded]
              ingress := { m.ingress with serverExpired := m.ingress.serverExpired + 1 } }
              ⟨req.id, .deadlineExceeded, none, reverseCanSend⟩
            (.expired, m')
          -- Step 2: payload admission / protected-native preflight
          else if (req.protectedRoute && req.payload.isNone) || !req.preflightOk then
            let m' := addAnswer { m with
              refusals := m.refusals ++ [.invalidArgument]
              ingress := { m.ingress with
                serverPreflightRefusals := m.ingress.serverPreflightRefusals + 1 } }
              ⟨req.id, .invalidArgument, none, reverseCanSend⟩
            (.preflightFailed, m')
          -- Step 3: E2E wire verification on protected route
          else if req.protectedRoute && req.wireVerdict != .ok then
            match req.wireVerdict with
            | .unprotected =>
              let m' := addAnswer { m with
                refusals := m.refusals ++ [.unauthenticated]
                ingress := { m.ingress with
                  serverWireRefusals := m.ingress.serverWireRefusals + 1 } }
                ⟨req.id, .unauthenticated, none, reverseCanSend⟩
              (.wireRefused false none, m')
            | .refused final kind =>
              let m' := addAnswer { m with
                refusals := m.refusals ++ [.aborted]
                ingress := { m.ingress with
                  serverWireRefusals := m.ingress.serverWireRefusals + 1 } }
                ⟨req.id, .aborted, some kind, reverseCanSend⟩
              (.wireRefused final (some kind), m')
            | .ok => (.unmatched, m)
          -- payload decode
          else if !req.decodeOk then
            let m' := addAnswer { m with
              refusals := m.refusals ++ [.invalidArgument]
              ingress := { m.ingress with
                serverDecodeRefusals := m.ingress.serverDecodeRefusals + 1 } }
              ⟨req.id, .invalidArgument, none, reverseCanSend⟩
            (.decodeFailed, m')
          else
            (.admitted, { m with
              handler := some (req, k)
              dispatched := m.dispatched ++ [req.id] })

/-- Complete the currently running server handler and record its sent or unsent answer
-/
def serverComplete (m : ProfileSystem) (result : Finish) (reverseCanSend : Bool := true) :
    ProfileSystem :=
  match m.handler with
  | none => { m with refusals := m.refusals ++ [.failedPrecondition] }
  | some (req, _) =>
    match result with
    | .success _ =>
      addAnswer { m with handler := none } ⟨req.id, .ok, none, reverseCanSend⟩
    | .failure err _ =>
      if err.code = .ok then { m with refusals := m.refusals ++ [.invalidArgument] }
      else addAnswer { m with handler := none } ⟨req.id, err.code, none, reverseCanSend⟩

/-- Single external arrival entry point.
Runs full tenure tie FIRST outside the call slot, then post-tie admission and wire checks, and
debits the unified route ledger by EXACTLY 1 under the deciding cause for every refusal. -/
def deliverIngress (m : ProfileSystem) (i : Bool) (generation : Nat)
    (ev : ArrivalEvidence) : ProfileSystem :=
  match checkTenureTie (m.slots i) generation ev with
  | .late => { m with ingress := m.ingress.recordClientRefusal .late }
  | .preSend => { m with ingress := m.ingress.recordClientRefusal .preSend }
  | .unrelated => { m with ingress := m.ingress.recordClientRefusal .unrelated }
  | .peerMismatch => { m with ingress := m.ingress.recordClientRefusal .peerTieMismatch }
  | .tied r =>
    match m.slots i with
    | none => { m with ingress := m.ingress.recordClientRefusal .unrelated }
    | some s =>
      let (s', refusal?) := applyTiedResponse s r ev m.wallNow
      let ingress' := match refusal? with
        | none => m.ingress
        | some cause => m.ingress.recordClientRefusal cause
      { m with
        slots := fun k => if k == i then some s' else m.slots k
        ingress := ingress' }

/-- Runtime events on `ProfileSystem`. -/
inductive ProfileEvent where
  /-- Allocate an available slot (requires `slotAvailable`, i.e., `leaseHeld = false`). -/
  | invoke (index : Bool) (i : Invocation) (expectedIncarnation : Option Nat := none)
      (expectedPeer : Option Uri := none) (explicitOnlyRoute : Bool := false)
  /-- Execute a caller/lifecycle slot action (never a response arrival). -/
  | act (index : Bool) (generation : Nat) (a : ProfileAction)
  /-- Close all due calls at exact deadline `D` (closing phase). -/
  | closeDue
  /-- Register method handler. -/
  | register (u : Uri) (kind : ResultType)
  /-- Ordered 4-stage server request admission & dispatch. -/
  | serverAdmit (req : ServerRequest) (reverseCanSend : Bool := true)
  /-- Complete the active server handler and record sent/unsent answer. -/
  | serverComplete (result : Finish) (reverseCanSend : Bool := true)
  /-- Single external response arrival path through `deliverIngress`. -/
  | deliver (index : Bool) (generation : Nat) (ev : ArrivalEvidence)
  deriving DecidableEq, Repr

/-- Advance the profile system at dual clock sample `clk`.
Monotonic rollback (`clk.mono = some mn` with `mn < m.monoNow`) is rejected; an ordinary
wall-clock adjustment is NEVER treated as monotonic rollback.
Strictly past wall deadline (`D < wall`), or on failed wall read (`clk.wall = none`), all pending
due calls close FIRST before any event can act. -/
def stepProfile (m : ProfileSystem) (clk : ClockSample) (e : ProfileEvent) : ProfileSystem :=
  if clk.mono.any (· < m.monoNow) then m
  else
    let t := closeAllDue m clk true
    match e with
    | .invoke i args expInc expPeer expOnly =>
      match t.wallNow with
      | none => { t with refusals := t.refusals ++ [.unavailable] }
      | some w =>
        if (t.slots i).all slotAvailable then
          let s := beginProfileCall t.next (2 * t.next) w args expInc expPeer expOnly
          { t with
            next := t.next + 1
            slots := fun k => if k == i then some s else t.slots k }
        else { t with refusals := t.refusals ++ [.resourceExhausted] }
    | .act i gen a =>
      match t.wallNow, t.slots i with
      | some w, some s =>
        let s' := driveProfile s gen w a
        let transmit := !s.sent && s'.sent
        { t with
          slots := fun k => if k == i then some s' else t.slots k
          traffic := t.traffic ++ (if transmit then s'.request.toList else []) }
      | _, _ => t
    | .closeDue => closeAllDue t clk false
    | .register u k =>
      if !u.method then { t with refusals := t.refusals ++ [.invalidArgument] }
      else if t.handler.isSome || t.method.isSome then
        { t with refusals := t.refusals ++ [.resourceExhausted] }
      else { t with method := some (u, k) }
    | .serverAdmit req revOk => (serverAdmit t req revOk).2
    | .serverComplete res revOk => serverComplete t res revOk
    | .deliver i gen ev => deliverIngress t i gen ev

/-- Well-formed instant execution: runs ALL non-closing events at `clk` FIRST so
eligible equal-time completions at `t = D` always precede the closing phase, then runs `closeDue`
at `clk` so any call still pending at `t = D` (even after non-terminal events) closes at `D`. -/
def stepInstant (m : ProfileSystem) (clk : ClockSample) (events : List ProfileEvent) :
    ProfileSystem :=
  let nonClosing := events.filter fun e => match e with | .closeDue => false | _ => true
  let afterEvents := nonClosing.foldl (fun st ev => stepProfile st clk ev) m
  stepProfile afterEvents clk .closeDue

/-- Execute a finite trace of timestamped profile RPC events. -/
def runProfile (es : List (ClockSample × ProfileEvent)) : ProfileSystem :=
  es.foldl (fun m e => stepProfile m e.1 e.2) {}

/-- Execute a finite trace of well-formed instants (each instant serializes arrivals before
closing at `D`). -/
def runProfileInstants (instants : List (ClockSample × List ProfileEvent)) : ProfileSystem :=
  instants.foldl (fun m inst => stepInstant m inst.1 inst.2) {}

end UPProtocol.Profile.Execution.Rpc
