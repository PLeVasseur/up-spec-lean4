import UPProtocol.Spec.Execution.Rpc
import UPProtocol.Spec.Profile.Wires.Rpc
import UPProtocol.Spec.Profile.Wires.Serialized

/-!
# Profile Execution RPC: clocks, tenure tie, wire age, ledger, server admission & leases

Owns all Rust-profile RPC refinements above neutral `UPProtocol.Spec.Execution.Rpc`:
* Typed `ResponseVerdict` bound to the actual `Response` status/body by `checkProtected`, which
  admits only the Profile 1 closed ranges (`RefusalKind` 1–7, protected status 0–16); plain-route
  non-OK, contract-permitted absence and plain-route present-payload wire checks are distinct;
  an unprotected response is counted once and NEVER populates `lastAdvisory`.
* Separate fallible wall-clock (`wall`) and monotonic-clock (`mono`) domains. A monotonic sample
  that steps back is normalized to a failed monotonic read (`ClockSample.normalize`); it NEVER
  discards the step. A failed required deadline-clock read (`wall = none`) expires every pending
  call once, counts `deadlineClockFailures` without frame refusals, and still lets
  time-independent caller actions (observe, lease drop, eligible cleanup) run.
* Strict logical expiry everywhere: a pending call expires only when `D < wall` (or on a failed
  required deadline-clock read). A completion committed at `wall ≤ D` is timely; no timer, closing
  event or batch split can expire a call at `wall = D`.
* One refusal diagnostic for both expiry paths (`timeoutDiagnostic`): the last verified advisory,
  else the latest ordinary tied refusal, else `deadline`; the expiry cause (`ExpiryCause`) is
  recorded separately and never overwrites the diagnostic.
* Full tenure tie (slot, tenure, sent, correlation, peer ID, peer incarnation) runs FIRST outside
  the call slot. After a successful tie, applicable pre-substitution declared-sender membership
  runs BEFORE the response-age check.
* Single response TTL (`ev.response.ttl`) checked against a response-age wall read that may be
  the deadline sample (`AgeRead.sameAsDeadline`) or an independent read (`AgeRead.separate`).
* Single external arrival entry point (`deliver` -> `deliverIngress`) that debits exactly one
  named cause in the flat exact ledger (`IngressCounters`) and in the route-keyed exact ledger
  (`routeFaults`), whose saturating projection (`faultObservation`) is the bounded fault counter.
* Distinct `ServerRequest` with the ordered server checks (TTL/clock -> payload presence &
  encoding / protected-native preflight -> E2E wire -> decode). `serverCheck` states, per first
  refusing cause, the one counter and the permitted reply (`ServerReply`): silent,
  `InvalidArgument`,
  or the wire refusal answer with its class unchanged. Silent refusals record no answer.
* Owner release gated by use state (`ownerInUse`) and an independent `leaseHeld: Bool` blocking
  slot reuse until explicit `dropLease`.

## Main definitions

`ClockSample`, `RefusalKind`, `PreWireRefusal`, `ResponseVerdict`, `CheckedProtected`,
`ArrivalEvidence`, `TimeoutDiagnostic`, `ExpiryCause`, `ProfileSlot`, `IngressCounters`,
`FaultCause`, `ServerRequest`, `ServerAdmitVerdict`, `ServerReply`, `serverCheck`,
`ProfileSystem`, `ProfileAction`, `ProfileEvent`, `deliverIngress`, `serverAdmit`, `stepProfile`,
`stepInstant`, `runProfile`.

## Main theorems

See `UPProtocol.Thm.Profile.Execution.Rpc`.

## up-spec References

* `safety/requirements/up-rust/up-l2/api/rpc-response-admission-and-outcomes.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-deadlines-and-correlation.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-server-requests.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-server-refusals-and-sets.adoc`
* `safety/requirements/up-rust/up-l2/api/rpc-response-checks.adoc`
* `safety/requirements/up-rust/up-l1/runtime/allocation-waits-clocks-and-qos.adoc`
* `safety/requirements/up-rust/up-l1/runtime/bounded-work-and-waits.adoc`
* `safety/requirements/up-rust/up-l1/route-observation/ttl-judgement-and-rounding.adoc`
* `safety/requirements/up-rust/up-l1/route-observation/loss-counting-and-reports.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/server-refusal-answers.adoc`
* `safety/requirements/up-rust/up-l1/wires/e2e/refusals-and-unprotected.adoc`
* `safety/requirements/up-rust/up-l1/runtime/lease-drops.adoc`
* `up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc`
-/

namespace UPProtocol.Profile.Execution.Rpc

open UPProtocol.Execution
open UPProtocol.Execution.Rpc

/-! ## Clock samples -/

/-- Dual clock sample separating monotonic time from wall time.
`wall = none` represents a failed required wall-clock read (expiring pending RPC calls);
`mono = none` represents a failed monotonic read. An ordinary wall-clock adjustment is never
reinterpreted as monotonic rollback. A raw monotonic value below the last valid reading is a
failed monotonic read, made explicit by `ClockSample.normalize`. -/
structure ClockSample where
  /-- Monotonic clock reading (`none` = monotonic read failure, including rollback). -/
  mono : Option Nat
  /-- Wall clock reading (`none` = wall clock unreadable/unavailable). -/
  wall : Option Nat
  deriving DecidableEq, Repr

/-- Convenience constructor when both clocks read the same valid millisecond sample. -/
def ClockSample.both (t : Nat) : ClockSample := ⟨some t, some t⟩

/-- Convenience constructor when wall clock reading fails while monotonic clock is valid. -/
def ClockSample.wallFailed (monoMs : Nat) : ClockSample := ⟨some monoMs, none⟩

/-- A sample is well-formed against the last valid monotonic reading `monoNow` when its monotonic
value, if any, does not step back. -/
def ClockSample.wellFormed (monoNow : Nat) (clk : ClockSample) : Bool :=
  clk.mono.all (monoNow ≤ ·)

/-- Checked sample constructor: a monotonic value that steps back below `monoNow` is a failed
monotonic read (`mono = none`, `req~ssr-clock-failure-expired~1`); the wall read is kept
unchanged, so a failed wall read is never hidden by a monotonic anomaly. -/
def ClockSample.normalize (monoNow : Nat) (clk : ClockSample) : ClockSample :=
  { clk with mono := clk.mono.filter (monoNow ≤ ·) }

/-- Source of the wall reading used for a response's own age (message-TTL) check. -/
inductive AgeRead where
  /-- The age check uses the same wall sample as the step's call-deadline read. -/
  | sameAsDeadline
  /-- The age check made its own wall read (`none` = that read failed), independent of the
  call-deadline read. -/
  | separate (wall : Option Nat)
  deriving DecidableEq, Repr

/-! ## Profile 1 closed wire ranges -/

/-- The seven named E2E profile 1 wire refusal kinds (byte 32, values 1 through 7,
`req~wire-e2e-common-refusal-kind-range~1`). -/
inductive RefusalKind where
  /-- Kind 1: `stale`. -/
  | stale
  /-- Kind 2: `repeat`. -/
  | repeated
  /-- Kind 3: `out of window`. -/
  | outOfWindow
  /-- Kind 4: `below the floor`. -/
  | belowFloor
  /-- Kind 5: `contended`. -/
  | contended
  /-- Kind 6: `retired`. -/
  | retired
  /-- Kind 7: `older`. -/
  | older
  deriving DecidableEq, Repr

/-- Byte-32 encoding of a refusal kind. -/
def RefusalKind.toNat : RefusalKind → Nat
  | .stale => 1
  | .repeated => 2
  | .outOfWindow => 3
  | .belowFloor => 4
  | .contended => 5
  | .retired => 6
  | .older => 7

/-- Checked decoding of byte 32: only 1 through 7 name a refusal kind. -/
def RefusalKind.ofNat? : Nat → Option RefusalKind
  | 1 => some .stale
  | 2 => some .repeated
  | 3 => some .outOfWindow
  | 4 => some .belowFloor
  | 5 => some .contended
  | 6 => some .retired
  | 7 => some .older
  | _ => none

/-- Wire-assigned class of a refusal answer (result 2 = final, result 3 = advisory). -/
inductive RefusalClass where
  /-- Result 2: terminal final refusal. -/
  | final
  /-- Result 3: non-terminal advisory refusal. -/
  | advisory
  deriving DecidableEq, Repr

/-- Valid E2E refusal kind tags: exactly the seven defined kinds 1 through 7. -/
def validRefusalKind (k : Nat) : Bool := (RefusalKind.ofNat? k).isSome

/-- Profile 1 admits only status values 0 through 16 (`req~wire-e2e-common-status-range~1`). -/
def validProtectedStatus (c : RawCode) : Bool := 0 ≤ c.toInt && c.toInt ≤ 16

/-! ## Client arrival evidence and verdicts -/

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

/-- Typed response verdict supplied at the wire boundary. On a protected route it is admitted
only through `checkProtected`, which binds it to the response and the Profile 1 closed ranges. -/
inductive ResponseVerdict where
  /-- Failed pre-wire or wire integrity checks (applicable on BOTH plain and protected routes). -/
  | preWireRefusal (cause : PreWireRefusal)
  /-- Plain-route present payload passed the route's wire check. -/
  | plainPayloadOk
  /-- Ordinary unprotected response on a protected route. Counted once in route and slot
  unprotected counters and NEVER populates `lastAdvisory`. -/
  | unprotected (code : RawCode)
  /-- Claimed E2E result 2: terminal `Aborted` with byte-32 refusal kind (admitted only for 1–7). -/
  | verifiedFinal (kind : Nat)
  /-- Claimed E2E result 3: nonterminal advisory with byte-32 refusal kind (admitted only for
  1–7); call stays OPEN. -/
  | verifiedAdvisory (kind : Nat)
  /-- Claimed E2E result 1: terminal ordinary failure with signed status (admitted only for
  Profile 1 statuses 1–16 matching the outer `commstatus`) and optional diagnostics. Unknown
  signed codes survive only on plain routes. -/
  | verifiedOrdinaryFailure (status : RawCode) (body : Option Bytes)
      (parsed : Option ReceivedStatus)
  /-- Claimed E2E result 0: terminal regular success answer. -/
  | verifiedSuccess (body : Option Bytes)
  deriving DecidableEq, Repr

/-- Project a profile verdict to the neutral `Execution.Rpc.ArrivalClass` tag. This is a tag
projection only; it is not a trace refinement. -/
def ResponseVerdict.toNeutral : ResponseVerdict → ArrivalClass
  | .preWireRefusal _ => .refused .failedPrecondition
  | .unprotected _ => .refused .unauthenticated
  | .verifiedFinal k => .finalRefusal k
  | .verifiedAdvisory k => .advisory k
  | .plainPayloadOk | .verifiedOrdinaryFailure .. | .verifiedSuccess _ => .terminal

/-- Explicit ordered arrival evidence carried across the Rust admission boundary.
Uses `response.ttl` as the SINGLE response TTL and separates `rawSource` (pre-substitution
source for membership trigger) from peer identity/incarnation tie fields. -/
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
  /-- Typed wire/protection verdict (bound to `response` by `checkProtected`). -/
  verdict : ResponseVerdict
  /-- Wall reading used for this response's own age check (default: the deadline sample). -/
  ageRead : AgeRead := .sameAsDeadline
  deriving DecidableEq, Repr

/-- Wall reading used for the response-age check, given the step's deadline wall sample. -/
def ArrivalEvidence.ageWall (ev : ArrivalEvidence) (deadlineWall : Option Nat) : Option Nat :=
  match ev.ageRead with
  | .sameAsDeadline => deadlineWall
  | .separate w => w

/-- Protected-route verdict after binding to the response attributes and the Profile 1 closed
ranges. Only `checkProtected` produces it, so a refusal kind outside 1–7 or a protected status
outside 1–16 can never reach a call. -/
inductive CheckedProtected where
  /-- Pre-wire or wire refusal. -/
  | preWire (cause : PreWireRefusal)
  /-- Unprotected response. -/
  | unprotected (code : RawCode)
  /-- Result 2 final refusal with a defined kind. -/
  | final (kind : RefusalKind)
  /-- Result 3 advisory refusal with a defined kind. -/
  | advisory (kind : RefusalKind)
  /-- Result 1 ordinary failure with Profile 1 status 1–16 equal to the outer `commstatus`. -/
  | ordinaryFailure (status : RawCode) (body : Option Bytes) (parsed : Option ReceivedStatus)
  /-- Result 0 success with present body. -/
  | success (body : Option Bytes)
  deriving DecidableEq, Repr

/-- Bind a protected-route verdict to the actual response and the Profile 1 closed ranges.
`none` means the verdict is inconsistent or out of range (refused as `wireCorrupt`). -/
def checkProtected (ev : ArrivalEvidence) : Option CheckedProtected :=
  match ev.verdict with
  | .preWireRefusal c => some (.preWire c)
  | .unprotected c => some (.unprotected c)
  | .plainPayloadOk => none
  | .verifiedAdvisory k =>
    if ev.response.code == some (RawCode.ofUCode .aborted) then
      (RefusalKind.ofNat? k).map .advisory
    else none
  | .verifiedFinal k =>
    if ev.response.code == some (RawCode.ofUCode .aborted) then
      (RefusalKind.ofNat? k).map .final
    else none
  | .verifiedOrdinaryFailure status body parsed =>
    if status != 0 && validProtectedStatus status && ev.response.code == some status &&
        ev.response.body == body && ev.response.parsed == parsed then
      some (.ordinaryFailure status body ev.response.parsed)
    else none
  | .verifiedSuccess body =>
    if (ev.response.code.getD 0 == 0) && ev.response.body == body && body.isSome then
      some (.success body)
    else none

/-- A protected-route verdict is consistent when `checkProtected` admits it. -/
def protectedVerdictConsistent (ev : ArrivalEvidence) : Bool := (checkProtected ev).isSome

/-! ## Call slots -/

/-- Ordinary refusal recorded inside a tied call slot separately from verified advisories. -/
inductive OrdinaryRefusal where
  /-- Pre-wire or wire refusal cause (NEVER peer tenure-tie mismatch). -/
  | preWire (cause : PreWireRefusal)
  /-- Unprotected response refusal. -/
  | unprotected (code : RawCode)
  deriving DecidableEq, Repr

/-- Refusal diagnostic named by an expiry: the last verified advisory ahead of any ordinary
refusal (`req~ssr-rpc-ttl-end-names-advisory~2`), else the latest ordinary tied refusal
(`req~ssr-rpc-ttl-end-names-last-refusal~3`), else expiry alone. The same diagnostic is computed
for both expiry paths; the expiry cause is recorded separately as `ExpiryCause`. -/
inductive TimeoutDiagnostic where
  /-- Last verified result-3 advisory kind. -/
  | verifiedAdvisory (kind : Nat)
  /-- Last ordinary pre-wire or unprotected refusal. -/
  | ordinaryRefusal (cause : OrdinaryRefusal)
  /-- Expiry with no prior refusal. -/
  | deadline
  deriving DecidableEq, Repr

/-- Why a pending call ended with expiry. -/
inductive ExpiryCause where
  /-- Still pending strictly after the logical deadline (`D < wall`). -/
  | deadlinePassed
  /-- Still pending when a required deadline-clock read failed. -/
  | clockReadFailed
  deriving DecidableEq, Repr

/-- Profile terminal delivery carrying exact signed `RawCode`, matched and mismatched diagnostics,
and optional verified final refusal kind. -/
structure ProfileDelivery where
  /-- Exact signed completion status (`0` = OK; plain routes retain unknown signed codes). -/
  code : RawCode
  /-- Optional payload or diagnostic bytes. -/
  bytes : Option Bytes := none
  /-- Optional matched diagnostic status (`d.code = code`). -/
  details : Option ReceivedStatus := none
  /-- Optional mismatched diagnostic status exposed only as diagnostics (`d.code ≠ code`). -/
  mismatchedDetails : Option ReceivedStatus := none
  /-- Named E2E refusal kind (1–7) for verified result-2 final rejections. -/
  finalRefusalKind : Option Nat := none
  deriving DecidableEq, Repr

/-- Construct a profile delivery for a canonical `UCode`. -/
def ProfileDelivery.ofUCode (c : UCode) : ProfileDelivery := { code := RawCode.ofUCode c }

/-- Profile terminal state. -/
inductive ProfileEnd where
  /-- Completed with a delivery. -/
  | delivered (d : ProfileDelivery)
  /-- Explicitly abandoned at or before the logical deadline. -/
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
  /-- Logical completion time: the commit wall time, or `D` for a deadline expiry. -/
  logicalClosedAt : Option Nat := none
  /-- Caller observation of delivered outcome. -/
  observed : Option ProfileDelivery := none
  /-- Wall time of observation (`none` when observed while the wall clock was unreadable). -/
  observedAt : Option Nat := none
  /-- Whether an asynchronous timer wakeup was delivered. -/
  timerDelivered : Bool := false
  /-- Last verified result-3 advisory kind ONLY. -/
  lastAdvisory : Option Nat := none
  /-- Last ordinary pre-wire or unprotected refusal (NEVER mutated by failed peer tie). -/
  lastOrdinary : Option OrdinaryRefusal := none
  /-- Count of unprotected responses on this protected call. -/
  unprotectedCount : Nat := 0
  /-- Refusal diagnostic recorded on expiry. -/
  timeoutDiag : Option TimeoutDiagnostic := none
  /-- Expiry cause recorded on expiry, separately from the refusal diagnostic. -/
  expiryCause : Option ExpiryCause := none
  deriving DecidableEq, Repr

/-- Compute the expiry diagnostic: last verified advisory takes precedence over last ordinary
refusal; unprotected responses never enter `lastAdvisory`. -/
def timeoutDiagnostic (s : ProfileSlot) : TimeoutDiagnostic :=
  match s.lastAdvisory with
  | some k => .verifiedAdvisory k
  | none =>
    match s.lastOrdinary with
    | some o => .ordinaryRefusal o
    | none => .deadline

/-- Logical wall-clock deadline `D = r.start + r.ttl` (`req~ssr-rpc-ttl-wall-clock~1`,
`req~ssr-peer-rpc-ends~1`). -/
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

/-- Strict logical expiry: close a still-pending slot only when `D < wall`
(`req~ssr-rpc-ttl-end-names-cause~2`, `req~ssr-deadline-late-refused~1`). At `wall = D` the call
stays pending, so a completion committed at `D` remains timely. -/
def closeSlotIfDue (s : ProfileSlot) (wall : Nat) : ProfileSlot :=
  match s.outcome, s.request with
  | none, some r =>
    if callDeadline r < wall then
      { s with
        wallNow := wall
        outcome := some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
        logicalClosedAt := some (callDeadline r)
        timeoutDiag := some (timeoutDiagnostic s)
        expiryCause := some .deadlinePassed }
    else { s with wallNow := wall }
  | _, _ => { s with wallNow := wall }

/-- Expire a still-pending slot due to a failed required wall-clock read
(`req~ssr-clock-failure-expired~1`). The refusal diagnostic is the same `timeoutDiagnostic` as on
ordinary expiry; the clock failure is recorded only in `expiryCause`. Returns
`(updatedSlot, expiredNow)` where `expiredNow = true` iff this call transitioned from pending to
expired (already-committed outcomes are kept untouched and not recounted). -/
def expireSlotOnClockFailure (s : ProfileSlot) : ProfileSlot × Bool :=
  match s.outcome, s.request with
  | none, some _ =>
    ({ s with
        outcome := some (.delivered (ProfileDelivery.ofUCode .deadlineExceeded))
        timeoutDiag := some (timeoutDiagnostic s)
        expiryCause := some .clockReadFailed }, true)
  | _, _ => (s, false)

/-- Result of the complete tenure tie: slot presence, matching tenure, open call, sent request,
correlation, peer identity tie, and peer incarnation tie. -/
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

/-- Applicable pre-substitution declared-sender membership trigger (`rpc-response-checks.adoc`):
runs on non-explicit-only E2E routes when raw source has empty authority. -/
def membershipApplies (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence) : Bool :=
  r.protectedRoute && !s.explicitOnlyRoute && ev.rawSource.host == ""

/-- Check post-tie pre-wire admission in strict sealed order:
1. Applicable declared-sender membership (BEFORE any response-age read).
2. Response wire TTL age using SINGLE `ev.response.ttl` and the response-age wall read
   `ev.ageWall wallNow` (zero TTL skips the read and never expires). -/
def checkArrivalAdmission (s : ProfileSlot) (r : Request) (ev : ArrivalEvidence)
    (wallNow : Option Nat) : Option PreWireRefusal :=
  if membershipApplies s r ev && !ev.peerMember then some .membership
  else if ev.response.ttl == 0 then none
  else match ev.ageWall wallNow with
    | none => some .wallClockInvalid
    | some w =>
      if w > ev.responseCreatedAt + ev.response.ttl then some .wireExpired else none

/-- Unified client-arrival refusal cause for exact route-ledger accounting. -/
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
  /-- Wire corruption, plain-route wire refusal, or inconsistent/out-of-range verdict. -/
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

/-- Internal response application for an ALREADY-TIED open slot (`wallNow ≤ callDeadline r` or
the call would already have expired). Returns `(updatedSlot, optionalRefusalCause)` so the single
external `deliverIngress` path debits the route ledger ONCE under the deciding cause. -/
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
      -- Protected (E2E) route: only a verdict admitted by `checkProtected` can act.
      match checkProtected ev with
      | none =>
        ({ s with lastOrdinary := some (.preWire .wireCorrupt) }, some .wireCorrupt)
      | some (.preWire cause) =>
        ({ s with lastOrdinary := some (.preWire cause) }, some cause.toCause)
      | some (.unprotected code) =>
        ({ s with
          unprotectedCount := s.unprotectedCount + 1
          lastOrdinary := some (.unprotected code) }, some .unprotected)
      | some (.advisory kind) =>
        ({ s with lastAdvisory := some kind.toNat }, none)
      | some (.final kind) =>
        ({ s with
          outcome := some (.delivered
            { code := RawCode.ofUCode .aborted, finalRefusalKind := some kind.toNat })
          logicalClosedAt := closedAt }, none)
      | some (.ordinaryFailure status body parsed) =>
        let matched := parsed.filter fun d => body.isSome && decide (d.code = status)
        let mismatched := parsed.filter fun d => body.isSome && decide (d.code ≠ status)
        ({ s with
          outcome := some (.delivered ⟨status, body, matched, mismatched, none⟩)
          logicalClosedAt := closedAt }, none)
      | some (.success body) =>
        ({ s with
          outcome := some (.delivered ⟨0, body, none, none, none⟩)
          logicalClosedAt := closedAt }, none)

/-! ## Owner release and leases -/

/-- Owners still in use by the slot's current state. While the call is pending every owner is in
use (the request may still be in transport; result and callback storage await a response). After
delivery, result and callback storage stay in use while a live lease has not observed the result.
Release eligibility is thus indexed by use state, not only by caller-supplied readiness
(`req~ssr-peer-rpc-slot-not-returned-early~1`, `req~ssr-peer-rpc-release-storage-charged~1`). -/
def ownerInUse (s : ProfileSlot) : Owner → Bool
  | .request => s.outcome.isNone
  | .result =>
    s.outcome.isNone ||
      (s.outcome.any (fun e => match e with | .delivered _ => true | _ => false) &&
        s.leaseHeld && s.observed.isNone)
  | .callback =>
    s.outcome.isNone ||
      (s.outcome.any (fun e => match e with | .delivered _ => true | _ => false) &&
        s.leaseHeld && s.observed.isNone)

/-- Restrict a caller-supplied release pass to owners not in use by the slot. -/
def gatedPass (s : ProfileSlot) (p : Pass) : Pass :=
  { p with ready := p.ready.filter (fun o => !ownerInUse s o) }

/-- Release eligible owners from the slot (gated by `ownerInUse`). Does NOT clear `leaseHeld`. -/
def releaseOwners (s : ProfileSlot) (p : Pass) : ProfileSlot :=
  let q := gatedPass s p
  { s with owned := clean s.owned q, released := s.released ++ s.owned.filter q.canFree }

/-- Slot reuse requires terminal outcome, zero remaining owner charges, AND explicit
lease drop (`leaseHeld = false`, `req~ssr-peer-rpc-slot-returned~1`). -/
def slotAvailable (s : ProfileSlot) : Bool :=
  s.outcome.isSome && s.owned.isEmpty && !s.leaseHeld

/-- Caller and lifecycle actions on a profile slot. Response arrivals are NOT a slot action:
they enter ONLY through `ProfileEvent.deliver` -> `deliverIngress`. -/
inductive ProfileAction where
  /-- Submit request to transport. -/
  | submit (code : UCode)
  /-- Asynchronous timer wakeup. It never expires a call at `wall = D`; expiry is strict. -/
  | closeDeadline
  /-- Explicit caller abandonment (wins only at or before the logical deadline). -/
  | abandon (pass : Pass)
  /-- Caller observes delivered result (does NOT drop lease). -/
  | observe
  /-- Explicit caller lease drop (enables reuse once outcome & owners are cleared). -/
  | dropLease
  /-- Deferred owner cleanup pass (does NOT drop lease). -/
  | cleanup (pass : Pass)
  deriving DecidableEq, Repr

/-- Caller action on a slot with a delivered outcome; no action needs a fresh wall value. -/
def driveDelivered (s1 : ProfileSlot) (d : ProfileDelivery) (wall : Option Nat)
    (a : ProfileAction) : ProfileSlot :=
  match a with
  | .observe =>
    if !s1.leaseHeld then s1
    else { s1 with observed := some d, observedAt := wall }
  | .dropLease => { s1 with leaseHeld := false }
  | .abandon pass => releaseOwners { s1 with leaseHeld := false } pass
  | .cleanup pass => releaseOwners s1 pass
  | .closeDeadline => { s1 with timerDelivered := true }
  | .submit _ => s1

/-- Caller action on an abandoned slot. -/
def driveAbandoned (s1 : ProfileSlot) (a : ProfileAction) : ProfileSlot :=
  match a with
  | .dropLease => { s1 with leaseHeld := false }
  | .cleanup pass => releaseOwners s1 pass
  | .observe | .abandon _ | .closeDeadline | .submit _ => s1

/-- Caller action on a still-pending call (submit and abandon need a readable wall value). -/
def drivePending (s1 : ProfileSlot) (wall : Option Nat) (a : ProfileAction) : ProfileSlot :=
  match a with
  | .submit code =>
    match wall with
    | some w =>
      if s1.sent then s1
      else if code = .ok then { s1 with sent := true }
      else { s1 with
        outcome := some (.delivered (ProfileDelivery.ofUCode code))
        logicalClosedAt := some w }
    | none => s1
  | .closeDeadline => { s1 with timerDelivered := true }
  | .abandon pass =>
    match wall with
    | some w =>
      releaseOwners { s1 with
        outcome := some .abandoned
        logicalClosedAt := some w
        leaseHeld := false } pass
    | none => s1
  | .dropLease => { s1 with leaseHeld := false }
  | .cleanup pass => releaseOwners s1 pass
  | .observe => s1

/-- Apply a caller/lifecycle action to a slot whose due expiry has already been applied.
`wall` is the step's wall sample when readable. Actions on a committed outcome (observe, lease
drop, cleanup, timer delivery) never need a fresh wall value; time-dependent actions on a pending
call (submit, abandon) need one. -/
def driveSettled (s1 : ProfileSlot) (wall : Option Nat) (a : ProfileAction) : ProfileSlot :=
  match s1.outcome with
  | some (.delivered d) => driveDelivered s1 d wall a
  | some .abandoned => driveAbandoned s1 a
  | some .lost => s1
  | none =>
    match s1.request with
    | some _ => drivePending s1 wall a
    | none => s1

/-- Drive a single profile slot at readable wall time `wall`. Strictly past `D` (`D < wall`) the
slot expires at `D` FIRST, before any later action (`abandon` at `D + 1`, etc.) can run; at
`wall = D` it stays pending. -/
def driveProfile (s : ProfileSlot) (generation wall : Nat) (a : ProfileAction) : ProfileSlot :=
  if generation != s.tenure then s
  else driveSettled (closeSlotIfDue s wall) (some wall) a

/-- Drive a single profile slot when the required wall-clock read failed: a still-pending call
expires first (`req~ssr-clock-failure-expired~1`), and the action then runs on the committed
outcome without a wall value (`req~ssr-clock-failure-outcome-exposed~1`). -/
def driveProfileUnclocked (s : ProfileSlot) (generation : Nat) (a : ProfileAction) :
    ProfileSlot :=
  if generation != s.tenure then s
  else driveSettled (expireSlotOnClockFailure s).1 none a

/-! ## Ledgers -/

/-- Unified flat exact refusal ledger (ghost totals) outside individual call slots. -/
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
  /-- Tied positive-TTL responses refused on unreadable response-age wall clock. -/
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
  /-- Server requests refused at payload admission (non-E2E) or protected-native preflight. -/
  serverPreflightRefusals : Nat := 0
  /-- Server E2E wire refusals carrying a named refusal kind (1–7). -/
  serverWireRefusals : Nat := 0
  /-- Server requests refused at payload decode. -/
  serverDecodeRefusals : Nat := 0
  /-- Protected-route server requests with no E2E header (own route counter, not E2E counter). -/
  serverUnprotected : Nat := 0
  /-- Server E2E wire refusals as `corrupt`. -/
  serverWireCorrupt : Nat := 0
  /-- Server E2E wire refusals as identity mismatch. -/
  serverWireIdentityMismatch : Nat := 0
  /-- Server E2E wire refusals as non-corrupt undeclared data ID. -/
  serverWireUndeclaredId : Nat := 0
  /-- Permitted refusal answers that could not be sent (own event, not a request count). -/
  serverUnsentAnswers : Nat := 0
  deriving DecidableEq, Repr

/-- Debit exactly one client refusal cause in the flat ledger. -/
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

/-- Read the flat-ledger bucket of a client refusal cause. -/
def ClientRefusalCause.count (ic : IngressCounters) : ClientRefusalCause → Nat
  | .late => ic.lateResponses
  | .preSend => ic.preSendResponses
  | .unrelated => ic.unrelatedResponses
  | .peerTieMismatch => ic.peerTieMismatch
  | .undeclaredSource => ic.undeclaredSource
  | .wireExpired => ic.wireExpired
  | .wallClockInvalid => ic.wallClockInvalid
  | .wireCorrupt => ic.wireCorrupt
  | .missingPayload => ic.missingPayload
  | .unprotected => ic.unprotectedResponses

/-- Total client response refusals recorded across all causes in the flat ledger. -/
def IngressCounters.totalClientRefusals (ic : IngressCounters) : Nat :=
  ic.lateResponses + ic.preSendResponses + ic.unrelatedResponses + ic.peerTieMismatch +
    ic.undeclaredSource + ic.wireExpired + ic.wallClockInvalid + ic.wireCorrupt +
    ic.missingPayload + ic.unprotectedResponses

/-- Server request refusal cause: the first refusing check of the ordered server checks. -/
inductive ServerRefusalCause where
  /-- Check 1: zero TTL. -/
  | zeroTtl
  /-- Check 1: wall clock cannot be read. -/
  | clockInvalid
  /-- Check 1: positive-TTL request expired. -/
  | expired
  /-- Check 2 (E2E route): no E2E header (absent payload or non-E2E encoding). -/
  | unprotected
  /-- Check 2: non-E2E payload admission, or protected-native preflight. -/
  | preflight
  /-- Check 3: E2E wire finds the request corrupt. -/
  | wireCorrupt
  /-- Check 3: E2E wire identity mismatch. -/
  | wireIdentityMismatch
  /-- Check 3: non-corrupt undeclared data ID. -/
  | wireUndeclaredId
  /-- Check 3: E2E wire refusal with a named kind. -/
  | wireKind (kind : RefusalKind)
  /-- Check 4: payload decode failure. -/
  | decode
  deriving DecidableEq, Repr

/-- Debit exactly one server refusal cause in the flat ledger. -/
def IngressCounters.recordServerRefusal (ic : IngressCounters) :
    ServerRefusalCause → IngressCounters
  | .zeroTtl => { ic with serverZeroTtl := ic.serverZeroTtl + 1 }
  | .clockInvalid => { ic with serverClockInvalid := ic.serverClockInvalid + 1 }
  | .expired => { ic with serverExpired := ic.serverExpired + 1 }
  | .unprotected => { ic with serverUnprotected := ic.serverUnprotected + 1 }
  | .preflight => { ic with serverPreflightRefusals := ic.serverPreflightRefusals + 1 }
  | .wireCorrupt => { ic with serverWireCorrupt := ic.serverWireCorrupt + 1 }
  | .wireIdentityMismatch =>
    { ic with serverWireIdentityMismatch := ic.serverWireIdentityMismatch + 1 }
  | .wireUndeclaredId => { ic with serverWireUndeclaredId := ic.serverWireUndeclaredId + 1 }
  | .wireKind _ => { ic with serverWireRefusals := ic.serverWireRefusals + 1 }
  | .decode => { ic with serverDecodeRefusals := ic.serverDecodeRefusals + 1 }

/-- Total server request refusals across all distinct server causes (one count per request;
unsent answers are separate events and are not included). -/
def IngressCounters.totalServerRefusals (ic : IngressCounters) : Nat :=
  ic.serverZeroTtl + ic.serverClockInvalid + ic.serverExpired + ic.serverUnprotected +
    ic.serverPreflightRefusals + ic.serverWireCorrupt + ic.serverWireIdentityMismatch +
    ic.serverWireUndeclaredId + ic.serverWireRefusals + ic.serverDecodeRefusals

/-- Route-keyed fault cause. -/
inductive FaultCause where
  /-- Client response refusal. -/
  | client (c : ClientRefusalCause)
  /-- Server request refusal. -/
  | server (c : ServerRefusalCause)
  /-- Pending call ended by a failed required deadline-clock read. -/
  | deadlineClockFailure
  deriving DecidableEq, Repr

/-- Fault counter saturation value `2^32 − 1` (`req~ssr-fault-counter-saturates~1`). -/
def faultCeiling : Nat := 2 ^ 32 - 1

/-- Saturating projection of an exact ghost total to the observable fault counter. -/
def saturate (n : Nat) : Nat := min n faultCeiling

/-- Increment exactly one `(route, cause)` cell of an exact route-keyed ledger. -/
def bumpFault (f : Uri → FaultCause → Nat) (u : Uri) (c : FaultCause) :
    Uri → FaultCause → Nat :=
  fun u' c' => if u' = u ∧ c' = c then f u' c' + 1 else f u' c'

/-! ## Server requests -/

/-- Server E2E wire verification outcome for a request that passed checks 1 and 2. -/
inductive ServerWireVerdict where
  /-- E2E wire verification succeeded. -/
  | ok
  /-- E2E wire finds the request corrupt (whatever data ID it names). -/
  | corrupt
  /-- Non-corrupt request whose declared data ID differs from the expected one. -/
  | identityMismatch
  /-- Non-corrupt request whose data ID was never declared. -/
  | undeclaredDataId
  /-- Other E2E wire refusal with its wire-assigned class and named kind. -/
  | refused (cls : RefusalClass) (kind : RefusalKind)
  deriving DecidableEq, Repr

/-- Incoming server request distinct from outbound `Invocation`/`Request`, carrying
ordered check evidence per `rpc-server-requests.adoc` (`req~ssr-peer-rpc-check-order~2`).
Explicit assumption: a `ServerRequest` has a parsable header and has already passed the
prerequisite admission checks (binding envelope, metadata admission, peer classification and
applicable E2E declared-sender membership, `req~ssr-peer-rpc-prerequisites-first~1`); requests
refused there get no answer and never reach `serverAdmit`. The wire verdict, preflight and
decode fields are wire-boundary evidence; `serverCheck` fixes their order, count and reply. -/
structure ServerRequest where
  /-- Request identifier. -/
  id : Nat
  /-- Target method URI. -/
  method : Uri
  /-- Caller reply-to URI. -/
  source : Uri
  /-- Request creation wall timestamp from UUIDv7. -/
  createdAt : Nat
  /-- Request wire TTL (`0` is refused at check 1 before payload checks). -/
  ttl : Nat
  /-- Request priority. -/
  priority : UPriority := .cs4
  /-- Whether this server route selects the E2E wire. -/
  protectedRoute : Bool := false
  /-- Received application payload. -/
  payload : Option Bytes := none
  /-- Whether the payload's encoding identifier names the E2E wire (E2E routes; a present
  payload naming another encoding has no E2E header). -/
  payloadNamesE2e : Bool := true
  /-- Result of check 2 payload admission (non-E2E) / protected-native preflight (E2E). -/
  preflightOk : Bool := true
  /-- Result of check 3 E2E wire check (evaluated only after checks 1–2 succeed). -/
  wireVerdict : ServerWireVerdict := .ok
  /-- Result of payload decode (check 4, only when the request has a payload). -/
  decodeOk : Bool := true
  deriving DecidableEq, Repr

/-- Server-side request admission verdict distinguishing every ordered check stage. -/
inductive ServerAdmitVerdict where
  /-- Request passed all ordered checks and was dispatched to handler. -/
  | admitted
  /-- Check 1: zero-TTL RPC request refused before payload checks. -/
  | zeroTtl
  /-- Check 1: wall clock unreadable/invalid before payload checks. -/
  | invalidClock
  /-- Check 1: request expired under wall clock before payload checks. -/
  | expired
  /-- Check 2 (E2E route): request has no E2E header. -/
  | unprotected
  /-- Check 2: payload admission (non-E2E) or protected-native preflight (E2E) failed. -/
  | preflightFailed
  /-- Check 3: E2E wire refused the request with this wire verdict. -/
  | wireRefused (verdict : ServerWireVerdict)
  /-- Check 4: payload decode failed. -/
  | decodeFailed
  /-- No matching handler, busy handler, or duplicate dispatch. -/
  | unmatched
  deriving DecidableEq, Repr

/-- Reply that the server is permitted to give for a refusal (`rpc-server-refusals-and-sets`). -/
inductive ServerReply where
  /-- No answer: expired, clock-unreadable, E2E pre-wire, corrupt and identity-mismatch
  refusals (`req~ssr-peer-rpc-expired-not-answered~1`, `req~ssr-peer-rpc-pre-e2e-not-answered~1`,
  `req~ssr-e2e-server-no-answer-corrupt-or-mismatch~1`). -/
  | silent
  /-- `InvalidArgument`: non-E2E zero TTL / payload admission, undeclared data ID, decode. -/
  | invalidArgument
  /-- The wire's refusal answer with its class unchanged (`req~ssr-e2e-class-unchanged~1`). -/
  | wireRefusal (cls : RefusalClass) (kind : RefusalKind)
  deriving DecidableEq, Repr

/-- Full server decision for one request: verdict, the one refusal cause it counts, and the
permitted reply. -/
structure ServerDecision where
  /-- Admission verdict. -/
  verdict : ServerAdmitVerdict
  /-- The one counted cause (`none` iff admitted). -/
  cause : Option ServerRefusalCause
  /-- Permitted reply. -/
  reply : ServerReply
  deriving DecidableEq, Repr

/-- Check 4: decode, only when the request has a payload. -/
def serverDecodeCheck (req : ServerRequest) : ServerDecision :=
  if req.payload.isSome && !req.decodeOk then ⟨.decodeFailed, some .decode, .invalidArgument⟩
  else ⟨.admitted, none, .silent⟩

/-- Ordered server checks stopping at the first refusal (`req~ssr-peer-rpc-check-order~2`),
returning the verdict, its one counted cause and the permitted reply. -/
def serverCheck (wallNow : Option Nat) (req : ServerRequest) : ServerDecision :=
  if req.ttl == 0 then
    ⟨.zeroTtl, some .zeroTtl, if req.protectedRoute then .silent else .invalidArgument⟩
  else match wallNow with
    | none => ⟨.invalidClock, some .clockInvalid, .silent⟩
    | some w =>
      if w > req.createdAt + req.ttl then ⟨.expired, some .expired, .silent⟩
      else if req.protectedRoute then
        if req.payload.isNone || !req.payloadNamesE2e then
          ⟨.unprotected, some .unprotected, .silent⟩
        else if !req.preflightOk then ⟨.preflightFailed, some .preflight, .silent⟩
        else match req.wireVerdict with
          | .corrupt => ⟨.wireRefused .corrupt, some .wireCorrupt, .silent⟩
          | .identityMismatch =>
            ⟨.wireRefused .identityMismatch, some .wireIdentityMismatch, .silent⟩
          | .undeclaredDataId =>
            ⟨.wireRefused .undeclaredDataId, some .wireUndeclaredId, .invalidArgument⟩
          | .refused cls k =>
            ⟨.wireRefused (.refused cls k), some (.wireKind k), .wireRefusal cls k⟩
          | .ok => serverDecodeCheck req
      else if !req.preflightOk then ⟨.preflightFailed, some .preflight, .invalidArgument⟩
      else serverDecodeCheck req

/-- Local refusal status recorded for a server refusal verdict. -/
def ServerAdmitVerdict.localCode : ServerAdmitVerdict → UCode
  | .zeroTtl | .preflightFailed | .decodeFailed => .invalidArgument
  | .invalidClock => .unavailable
  | .expired => .deadlineExceeded
  | .unprotected => .unauthenticated
  | .wireRefused .corrupt => .dataLoss
  | .wireRefused .identityMismatch => .failedPrecondition
  | .wireRefused .undeclaredDataId => .invalidArgument
  | .wireRefused (.refused _ _) => .aborted
  | .wireRefused .ok | .admitted | .unmatched => .failedPrecondition

/-- Server answer record (sent reply or generated-but-unsent answer). Silent refusals record
no answer at all. -/
structure ServerAnswer where
  /-- Correlated request ID. -/
  reqId : Nat
  /-- Canonical response status code. -/
  code : UCode
  /-- Wire refusal class and kind for a wire refusal answer (class preserved unchanged). -/
  wireRefusal : Option (RefusalClass × RefusalKind) := none
  /-- Whether reverse handoff succeeded (`false` = generated but unsent answer). -/
  sent : Bool
  deriving DecidableEq, Repr

/-! ## System -/

/-- Two-slot profile RPC system with dual clock domains, flat and route-keyed exact ledgers,
ordered server admission and completion, and lease-guarded slot reuse. -/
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
  /-- Server answers emitted (sent or generated-but-unsent). -/
  serverAnswers : List ServerAnswer := []
  /-- Local capacity, transport and admission refusals. -/
  refusals : List UCode := []
  /-- Flat exact refusal ledger outside slots. -/
  ingress : IngressCounters := {}
  /-- Route-keyed exact ghost ledger; `faultObservation` is its saturating projection. -/
  routeFaults : Uri → FaultCause → Nat := fun _ _ => 0

/-- Observable bounded fault counter of `(route, cause)`. -/
def faultObservation (m : ProfileSystem) (u : Uri) (c : FaultCause) : Nat :=
  saturate (m.routeFaults u c)

/-- Expire slot `i` on a failed required deadline-clock read when it is still pending, counting
the expiry once in `deadlineClockFailures` and under the call's route, with no frame refusal
(`req~ssr-clock-failure-counted~1`, `req~ssr-clock-failure-no-frame-refusal~1`). -/
def expireIndexOnClockFailure (m : ProfileSystem) (i : Bool) : ProfileSystem :=
  match m.slots i with
  | none => m
  | some s =>
    match s.outcome, s.request with
    | none, some r =>
      { m with
        slots := fun k => if k == i then some (expireSlotOnClockFailure s).1 else m.slots k
        ingress := { m.ingress with
          deadlineClockFailures := m.ingress.deadlineClockFailures + 1 }
        routeFaults := bumpFault m.routeFaults r.method .deadlineClockFailure }
    | _, _ => m

/-- Apply the step's clock sample: on a readable wall, strictly expire every slot with `D < wall`;
on a failed wall read, expire every still-pending slot once. -/
def closeAllDue (m : ProfileSystem) (clk : ClockSample) : ProfileSystem :=
  let nextMono := match clk.mono with
    | some mn => max m.monoNow mn
    | none => m.monoNow
  match clk.wall with
  | some w =>
    { m with
      monoNow := nextMono
      wallNow := some w
      slots := fun i => (m.slots i).map (fun s => closeSlotIfDue s w) }
  | none =>
    expireIndexOnClockFailure
      (expireIndexOnClockFailure { m with monoNow := nextMono, wallNow := none } false) true

/-- Record a server answer (sent or unsent) without counting. -/
def addAnswer (m : ProfileSystem) (a : ServerAnswer) : ProfileSystem :=
  { m with serverAnswers := m.serverAnswers ++ [a] }

/-- Emit the permitted refusal reply: nothing when silent; otherwise record the answer and
count it once as its own event when it cannot be sent
(`req~ssr-peer-rpc-unsent-answer-counted~1`,
`req~ssr-peer-rpc-unsent-answer-not-request-count~1`). -/
def emitReply (m : ProfileSystem) (reqId : Nat) (reply : ServerReply) (canSend : Bool) :
    ProfileSystem :=
  let unsent (m' : ProfileSystem) : ProfileSystem :=
    if canSend then m'
    else { m' with ingress := { m'.ingress with
      serverUnsentAnswers := m'.ingress.serverUnsentAnswers + 1 } }
  match reply with
  | .silent => m
  | .invalidArgument => unsent (addAnswer m ⟨reqId, .invalidArgument, none, canSend⟩)
  | .wireRefusal cls k => unsent (addAnswer m ⟨reqId, .aborted, some (cls, k), canSend⟩)

/-- Ordered server admission BEFORE handler dispatch. A refusal records the local refusal, counts
its one cause (flat and route-keyed), and emits only the permitted reply of `serverCheck`. -/
def serverAdmit (m : ProfileSystem) (req : ServerRequest) (reverseCanSend : Bool := true) :
    ServerAdmitVerdict × ProfileSystem :=
  if m.handler.isSome then
    (.unmatched, { m with refusals := m.refusals ++ [.resourceExhausted] })
  else match m.method with
    | none => (.unmatched, { m with refusals := m.refusals ++ [.notFound] })
    | some (u, k) =>
      if req.method != u || m.dispatched.contains req.id then
        (.unmatched, { m with refusals := m.refusals ++ [.failedPrecondition] })
      else
        let dec := serverCheck m.wallNow req
        match dec.cause with
        | none =>
          (.admitted, { m with
            handler := some (req, k)
            dispatched := m.dispatched ++ [req.id] })
        | some c =>
          let m1 := { m with
            refusals := m.refusals ++ [dec.verdict.localCode]
            ingress := m.ingress.recordServerRefusal c
            routeFaults := bumpFault m.routeFaults req.method (.server c) }
          (dec.verdict, emitReply m1 req.id dec.reply reverseCanSend)

/-- Complete the currently running server handler and record its sent or unsent answer. -/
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

/-- Debit one client refusal cause in the flat ledger and under route `u`. -/
def recordClient (m : ProfileSystem) (u : Uri) (c : ClientRefusalCause) : ProfileSystem :=
  { m with
    ingress := m.ingress.recordClientRefusal c
    routeFaults := bumpFault m.routeFaults u (.client c) }

/-- Deciding refusal cause of an arrival, stated from the tie and the tied-response checks
(`none` = accepted: the call completed or recorded a verified advisory). -/
def arrivalCause (m : ProfileSystem) (i : Bool) (generation : Nat) (ev : ArrivalEvidence) :
    Option ClientRefusalCause :=
  match checkTenureTie (m.slots i) generation ev with
  | .late => some .late
  | .preSend => some .preSend
  | .unrelated => some .unrelated
  | .peerMismatch => some .peerTieMismatch
  | .tied r =>
    match m.slots i with
    | none => some .unrelated
    | some s => (applyTiedResponse s r ev m.wallNow).2

/-- Single external arrival entry point.
Runs full tenure tie FIRST outside the call slot, then post-tie admission and wire checks, and
debits the flat and route-keyed ledgers by EXACTLY 1 under the deciding cause for every refusal
(route key: the responding method `ev.response.source`). -/
def deliverIngress (m : ProfileSystem) (i : Bool) (generation : Nat)
    (ev : ArrivalEvidence) : ProfileSystem :=
  let u := ev.response.source
  match checkTenureTie (m.slots i) generation ev with
  | .late => recordClient m u .late
  | .preSend => recordClient m u .preSend
  | .unrelated => recordClient m u .unrelated
  | .peerMismatch => recordClient m u .peerTieMismatch
  | .tied r =>
    match m.slots i with
    | none => recordClient m u .unrelated
    | some s =>
      let (s', refusal?) := applyTiedResponse s r ev m.wallNow
      let m1 := { m with slots := fun k => if k == i then some s' else m.slots k }
      match refusal? with
      | none => m1
      | some cause => recordClient m1 u cause

/-- Runtime events on `ProfileSystem`. -/
inductive ProfileEvent where
  /-- Allocate an available slot (requires `slotAvailable`, i.e., `leaseHeld = false`). -/
  | invoke (index : Bool) (i : Invocation) (expectedIncarnation : Option Nat := none)
      (expectedPeer : Option Uri := none) (explicitOnlyRoute : Bool := false)
  /-- Execute a caller/lifecycle slot action (never a response arrival). -/
  | act (index : Bool) (generation : Nat) (a : ProfileAction)
  /-- Deadline timer wakeup: only the step's strict expiry applies (no expiry at `wall = D`). -/
  | closeDue
  /-- Register method handler. -/
  | register (u : Uri) (kind : ResultType)
  /-- Ordered server request admission & dispatch. -/
  | serverAdmit (req : ServerRequest) (reverseCanSend : Bool := true)
  /-- Complete the active server handler and record sent/unsent answer. -/
  | serverComplete (result : Finish) (reverseCanSend : Bool := true)
  /-- Single external response arrival path through `deliverIngress`. -/
  | deliver (index : Bool) (generation : Nat) (ev : ArrivalEvidence)
  deriving DecidableEq, Repr

/-- Advance the profile system at raw dual clock sample `raw`.
The sample is first normalized (`ClockSample.normalize`): a monotonic value that steps back is a
failed monotonic read and NEVER discards the step; an ordinary wall-clock adjustment is never
treated as monotonic rollback. Then strictly past the wall deadline (`D < wall`), or on a failed
wall read (`raw.wall = none`), every due pending call closes FIRST before the event acts. A
concurrent failed deadline read is thus ordered before an arrival in the same step: the call
expires first and the arrival counts as late. -/
def stepProfile (m : ProfileSystem) (raw : ClockSample) (e : ProfileEvent) : ProfileSystem :=
  let t := closeAllDue m (raw.normalize m.monoNow)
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
    match t.slots i with
    | none => t
    | some s =>
      let s' := match t.wallNow with
        | some w => driveProfile s gen w a
        | none => driveProfileUnclocked s gen a
      let transmit := !s.sent && s'.sent
      { t with
        slots := fun k => if k == i then some s' else t.slots k
        traffic := t.traffic ++ (if transmit then s'.request.toList else []) }
  | .closeDue => t
  | .register u k =>
    if !u.method then { t with refusals := t.refusals ++ [.invalidArgument] }
    else if t.handler.isSome || t.method.isSome then
      { t with refusals := t.refusals ++ [.resourceExhausted] }
    else { t with method := some (u, k) }
  | .serverAdmit req revOk => (serverAdmit t req revOk).2
  | .serverComplete res revOk => serverComplete t res revOk
  | .deliver i gen ev => deliverIngress t i gen ev

/-- Instant execution: observe `clk` and run every event at `clk` in caller order. An empty
instant still observes `clk` via `stepProfile m clk .closeDue` so pending calls strictly past `D`
or under a failed wall-clock read expire immediately. Expiry is strict, so no event order within
an instant at `wall ≤ D` (including `closeDue` or `closeDeadline` before a completion) can make a
timely completion lose to expiry, and splitting or merging equal-time batches (including empty
prefixes or suffixes) gives the same result (`stepInstant_append`). -/
def stepInstant (m : ProfileSystem) (clk : ClockSample) (events : List ProfileEvent) :
    ProfileSystem :=
  match events with
  | [] => stepProfile m clk .closeDue
  | _ => events.foldl (fun st ev => stepProfile st clk ev) m

/-- Execute a finite trace of timestamped profile RPC events. -/
def runProfile (es : List (ClockSample × ProfileEvent)) : ProfileSystem :=
  es.foldl (fun m e => stepProfile m e.1 e.2) {}

/-- Execute a finite trace of instants. -/
def runProfileInstants (instants : List (ClockSample × List ProfileEvent)) : ProfileSystem :=
  instants.foldl (fun m inst => stepInstant m inst.1 inst.2) {}

end UPProtocol.Profile.Execution.Rpc
