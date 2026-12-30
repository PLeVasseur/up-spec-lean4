import UPProtocol.Spec.Wires.Slots

/-!
# Response admission, call tenure and server refusal classes

## Main definitions
`answer` classifies wire refusals. `correlate`, `step` and `postOnce` model live calls and
single-use frame accounting.

## Main theorems
`final_excludes_delivery` and `advisory_precedes` separate server and client decisions.

## up-spec References
* up-l1/wires/e2e-profile-v1/refusals-and-responses.adoc
  (req~wire-e2e-data-id-undeclared-source-response-membership-after-tenure-tie~1)
* up-l1/wires/e2e-profile-v1/common-header-and-crc.adoc
  (req~wire-e2e-refusal-without-proof-advisory~1)
* up-l1/wires/e2e/frame-checks-and-refusals.adoc (req~wire-e2e-refusal-named~1)
* up-l1/wires/serialized/format-and-encoding.adoc (req~wire-serialized-identifier-originatable~1)
* basics/payload_encoding_registry.adoc (aou~payload-encoding-origination-reserved~1,
  aou~payload-encoding-contract-defined~2)
* up-l1/wires/native/bounded-execution-and-deadlines.adoc
  (req~wire-native-deadline-acceptance-events~4, req~wire-native-rpc-ttl-wall-clock~2,
  req~wire-native-clock-failure-fail-closed~1)
-/

namespace UPProtocol.Wires.Rpc

open E2E

open Replay

/-- Response admission distinguishes integrity, numerical identity, echo and status. -/
inductive Failure where
  /-- Invalid configuration. -/
  | setup
  /-- Undeclared raw source. -/
  | membership
  /-- Invalid source or route. -/
  | invalidMetadata
  /-- The call's own deadline `D` passed before acceptance (call expiry). -/
  | ttl
  /-- A required wall-clock read failed; the affected call deadline counts as expired
  (`req~wire-native-clock-failure-fail-closed~1`). This is call expiry, not a refusal of the
  arriving frame: it ends the call and posts no frame debit (`chargesFrame` is `false`), unlike
  the charged `ttl` refusal. -/
  | clockFailure
  /-- The response itself is older than its matched TTL at the observed wall time. Frame-only:
  the call stays pending for a later reply. -/
  | responseAge
  /-- A bounded native operation missed its own monotonic deadline. Frame-only. -/
  | operation
  /-- Missing payload or another encoding on a protected route. -/
  | unprotected
  /-- Serialized extent or carrier admission. -/
  | encoding
  /-- Native extent outside the admitted set. -/
  | nativeShape
  /-- Failed native access preflight. -/
  | storage
  /-- Rejected writer evidence. -/
  | writer
  /-- Stateful request or topic refusal. -/
  | replay (why : Cause)
  /-- E2E verification failure. -/
  | wire (why : Fault)
  /-- Echoed Source ID differs. -/
  | misaddressed
  /-- Echoed incarnation differs. -/
  | stale
  /-- Echoed request counter differs. -/
  | wrongCall
  /-- Outer and protected status differ. -/
  | outerStatus
  /-- Ill-formed inner encoding after wire acceptance. -/
  | invalidInput
  /-- Declared fallible resource unavailable. -/
  | allocationFailed
  deriving Repr, DecidableEq

/-- A failed read of the call's own deadline clock is call-clock expiry, not a refusal of the
arriving message: it ends the call but posts no frame debit. Every other failure is a
message refusal charged once to the frame. -/
def Failure.chargesFrame : Failure → Bool
  | .clockFailure => false
  | _ => true

/-- An admitted frame has a present outer payload, even when the inner extent is zero. -/
structure Packet where
  /-- Complete physical extent. -/
  bytes : Bytes
  /-- Admitted raw source. -/
  sender : RawSource
  /-- Raw outer `commstatus` exactly as received: `none` when absent, otherwise the signed
  32-bit value, including unrecognized values such as `17`, `65536` or negatives. -/
  status : Option Int32
  /-- Outer payload identifier. -/
  encoding : Nat
  /-- Distinguish missing and zero-length payloads. -/
  present : Bool := true
  deriving Repr, DecidableEq

/-- Effective outer status: only absence defaults to `0`; a present value keeps its number
without narrowing into the closed protected domain. -/
def Packet.outer (p : Packet) : Int := (p.status.map Int32.toInt).getD 0

/-- Check request counter, incarnation and client ID independently of the outer status, then
compare the protected status with the effective outer status without narrowing. -/
def checkEcho (call : Call) (bs : Bytes) : Option Failure :=
  if field bs 24 4 ≠ call.clientID then some .misaddressed
  else if (stamp bs).incarnation ≠ call.sent.incarnation then some .stale
  else if (stamp bs).counter ≠ call.sent.counter then some .wrongCall
  else if (field bs 30 2 : Int) ≠ call.commstatus then some .outerStatus
  else none

/-- Identity of one detail body grammar carried by error or refusal answers: its payload
identifier, grammar and version. Local resource policy (allocation sites) is not part of it. -/
structure Grammar where
  /-- Detail body payload encoding identifier. -/
  encoding : Nat
  /-- Detail grammar identity. -/
  grammar : Nat
  /-- Detail grammar version. -/
  version : Nat
  deriving DecidableEq, Repr

/-- Description of the whole on-wire format of one serialized composition: the inner success
grammar and, separately, the presence and grammar of ordinary error detail and of refusal
(advisory and final) detail. Two compositions with different descriptions are different formats,
so one identifier fixes the structural interpretation of every response row. -/
structure Described where
  /-- Inner serialized wire's payload encoding identifier. -/
  inner : Nat
  /-- Inner grammar identity. -/
  grammar : Nat
  /-- Inner grammar version. -/
  version : Nat
  /-- Ordinary error detail grammar, or `none` for header-only error answers. -/
  errorDetail : Option Grammar
  /-- Advisory and final refusal detail grammar, or `none` for header-only refusals. -/
  controlDetail : Option Grammar
  deriving DecidableEq, Repr

/-- A deployment assigns each identifier to exactly one serialized composition description
(`req~wire-e2e-serialized-distinct-encoding-id~1`). -/
structure Deployment where
  /-- Agreed native protection identifier if selected. -/
  native : Option Nat
  /-- One identifier per distinct serialized composition, with that composition's description. -/
  serialized : List (Nat × Described)
  deriving DecidableEq, Repr

/-- Whether an encoding identifier lies in the private-use range `0xF000..0xFFFE`. -/
def isPrivateId (id : Nat) : Bool := decide (0xf000 ≤ id ∧ id ≤ 0xfffe)

/-- Identifier-space class of a payload encoding identifier, following the registry partition of
`0x0000..0xFFFF`; larger values lie outside the identifier space. -/
inductive IdClass where
  /-- `0x0000`: meaning delegated to a defining binding or contract. -/
  | contract
  /-- `0x0001..0xDFFF`: registry assignment space, including unassigned values. -/
  | registry
  /-- `0xE000..0xEFFF` and `0xFFFF`: never originated. -/
  | reserved
  /-- `0xF000..0xFFFE`: meaningful only under a deployment agreement. -/
  | privateUse
  /-- Above `0xFFFF`: not a payload encoding identifier. -/
  | outOfRange
  deriving DecidableEq, Repr

/-- Classify an identifier into its identifier-space class. -/
def idClass (id : Nat) : IdClass :=
  if id = 0 then .contract
  else if id < 0xe000 then .registry
  else if id < 0xf000 ∨ id = 0xffff then .reserved
  else if id ≤ 0xfffe then .privateUse
  else .outOfRange

/-- All inner and detail format grammar assignments referenced by one serialized description. -/
def describedGrammars (desc : Described) : List Grammar :=
  ⟨desc.inner, desc.grammar, desc.version⟩ ::
    desc.errorDetail.toList ++ desc.controlDetail.toList

/-- Every inner and detail grammar assignment appearing across a deployment's serialized entries:
the inner success, ordinary error and refusal (control) grammars of every composition. -/
def deploymentGrammars (dep : Deployment) : List Grammar :=
  dep.serialized.flatMap (fun p => describedGrammars p.2)

/-- Private-identifier exclusivity across one deployment
(`req~wire-xcdr2-identifier-not-other-format~2`,
`req~wire-e2e-serialized-distinct-encoding-id~1`): no inner, error or control private-use
identifier reuses the deployment's native identifier, any outer serialized composition
identifier, or a private identifier bound to another format or version in the same deployment.
`extra` carries further standalone assignments checked by a deployment policy. Unrelated
deployments remain independent. It sits below both the native and the serialized consumers.

Origination scope (`req~wire-serialized-identifier-originatable~1`,
`aou~payload-encoding-origination-reserved~1`): this registry model is restricted to agreed
private-use inner and detail identifiers. Every inner, error and control identifier must be in
class `privateUse`. Reserved and out-of-range values are never originated. Registry assignments
and contract-defined `0` (`aou~payload-encoding-contract-defined~2`) need a registry snapshot or
a defining contract that this model does not carry, so they are refused rather than admitted
without evidence. -/
def privateGrammarsConsistent (dep : Deployment) (extra : List Grammar := []) : Bool :=
  let outerIds := dep.serialized.map (·.1)
  let gs := deploymentGrammars dep ++ extra
  gs.all fun g =>
    idClass g.encoding == .privateUse &&
      dep.native != some g.encoding &&
      decide (g.encoding ∉ outerIds) &&
      gs.all fun g' =>
        decide (g'.encoding = g.encoding → g'.grammar = g.grammar ∧ g'.version = g.version)

/-- Private-use scope. A colliding registry cannot enable either composition. Identifiers are
unique, no description is listed under two identifiers (so the assignment is a bijection), and
every inner, error and control grammar of every composition keeps its private identifier
exclusive of the native and outer identifiers (`privateGrammarsConsistent`), so one shared
registry check gates the native and the serialized routes alike. -/
def Deployment.valid (d : Deployment) : Bool :=
  let ids := d.native.toList ++ d.serialized.map (·.1)
  decide ids.Nodup && decide (d.serialized.map (·.2)).Nodup &&
    ids.all (fun n => decide (0xf000 ≤ n ∧ n ≤ 0xfffe)) && privateGrammarsConsistent d

/-- Whether the deployment assigns this identifier to exactly this description. -/
def Deployment.assigns (d : Deployment) (id : Nat) (c : Described) : Bool :=
  d.serialized.contains (id, c)

/-- Trace of the common gates following metadata and, for replies, tenure admission. -/
inductive Gate where
  /-- Check raw membership. -/
  | membership
  /-- Check the applicable clocks. -/
  | time
  /-- Check presence and the protected identifier. -/
  | protection
  /-- Enter composition-specific processing. -/
  | composition
  deriving Repr, DecidableEq

/-- A refusal stops before the continuation. The trace records only entered gates. -/
inductive Screen (α : Type) where
  /-- No clocks or payload inspection. -/
  | missing
  /-- No format inspection. -/
  | expired
  /-- No wire access. -/
  | unprotected
  /-- The continuation ran. -/
  | checked (result : α)

/-- Observable gate prefix from the actual execution branch. -/
def Screen.trace {α : Type} : Screen α → List Gate
  | .missing => [.membership]
  | .expired => [.membership,.time]
  | .unprotected => [.membership,.time,.protection]
  | .checked _ => [.membership,.time,.protection,.composition]

/-- Separately bound time inputs of one reply arrival: the wall reading (`none` when
the read failed), the validated response creation time and matched TTL, and whether a bounded
native operation committed success by its own monotonic deadline. -/
structure Clocks where
  /-- Wall-clock reading at the acceptance instant, or a failed read. -/
  wall : Option Nat
  /-- Validated response creation time (message ID timestamp), if checked. -/
  created : Option Nat := none
  /-- TTL copied from the matched request, if checked. -/
  ttl : Option Nat := none
  /-- Native operation outcome; `true` when no separate operation bound applies. -/
  operation : Bool := true
  deriving DecidableEq, Repr

/-- Explicit response-age evidence: a matched TTL of zero (no age bound), or a matched positive
TTL together with a validated creation time. Absent fields are not evidence, so a consumer that
requires an age decision can refuse to treat missing inputs as a pass. -/
def Clocks.ageDecided (k : Clocks) : Bool :=
  k.ttl == some 0 || (k.ttl.any (0 < ·) && k.created.isSome)

/-- Distinct time judgements that were previously collapsed into one. -/
inductive Verdict where
  /-- Every applicable bound holds. -/
  | onTime
  /-- The call deadline passed (`now > D`). -/
  | callExpired
  /-- The wall clock could not be read. -/
  | clockFailed
  /-- The response is older than its own TTL (`now > created + ttl`, positive TTL). -/
  | responseAged
  /-- The native operation missed its monotonic deadline. -/
  | operationExpired
  deriving DecidableEq, Repr

/-- Judge one arrival. Clock failure and call expiry concern the call; response age and the
operation bound concern only this frame. A positive matched TTL whose creation time is missing
cannot be shown unexpired, so it fails closed as `.responseAged`
(`dsn~up-attributes-ttl-timeout~3`). -/
def timeVerdict (deadline : Nat) (k : Clocks) : Verdict :=
  match k.wall with
  | none => .clockFailed
  | some now =>
    if !isWithinDeadline now deadline then .callExpired
    else if k.ttl.any (fun ttl => 0 < ttl && k.created.all (fun t => t + ttl < now)) then
      .responseAged
    else if !k.operation then .operationExpired
    else .onTime

/-- Refusal named by a time verdict. -/
def Verdict.failure : Verdict → Failure
  | .onTime | .callExpired => .ttl
  | .clockFailed => .clockFailure
  | .responseAged => .responseAge
  | .operationExpired => .operation

/-- Only call expiry and a failed clock read end the call; the other refusals are frame-only. -/
def Failure.endsCall : Failure → Bool
  | .ttl | .clockFailure => true
  | _ => false

/-- Use delayed computations even in strict execution. -/
def screen {α : Type} (plan : Plan) (sender : RawSource) (timed protectedID : Unit → Bool)
    (check : Unit → α) : Screen α :=
  if !member plan sender then .missing
  else if !timed () then .expired
  else if !protectedID () then .unprotected
  else .checked (check ())

/-- Immutable call identity including a generation to disambiguate slot reuse. -/
structure Tenure where
  /-- Correlated method. -/
  method : Nat
  /-- Request correlation identifier. -/
  requestID : Nat
  /-- Slot reuse generation. -/
  generation : Nat
  deriving DecidableEq, Repr

/-- Client bookkeeping is separate from the sender replay table. -/
structure Client where
  /-- Current request identity. -/
  tenure : Tenure
  /-- This method's server set. -/
  plan : Plan
  /-- Request sender Data-ID. -/
  clientID : Nat
  /-- Outstanding request stamp. -/
  sent : Stamp
  /-- Wall-time TTL boundary. -/
  deadline : Nat
  /-- Still pending. -/
  openCall : Bool := true
  /-- Arrival check in progress. -/
  claimed : Bool := false
  /-- Most recent ordinary refusal. -/
  last : Option Failure := none
  /-- Most recent admitted advisory kind. -/
  advisory : Option Nat := none

/-- A claim is issued for a particular pending call and its exact route. -/
structure Claim (c : Client) where
  /-- Observed tie. -/
  observed : Tenure
  /-- Exactly this generation. -/
  same : observed = c.tenure
  /-- Method-specific declaration. -/
  method : c.plan.key.resource = c.tenure.method
  /-- Response route evidence. -/
  response : c.plan.key.kind = .response
  /-- Call is still pending. -/
  pending : c.openCall = true
  /-- No other arrival holds this claim. -/
  free : c.claimed = false

/-- A failed tie cannot write a call record. -/
def correlate (c : Client) (t : Tenure) : Option (Claim c) :=
  if h : t = c.tenure ∧ c.plan.key.resource = c.tenure.method ∧
      c.plan.key.kind = .response ∧ c.openCall = true ∧ c.claimed = false then
    match h with
    | ⟨same,method,kind,live,free⟩ => some ⟨t,same,method,kind,live,free⟩
  else none

/-- The caller serializes arrivals by publishing this reservation until the check finishes. -/
def claimed {c : Client} (_token : Claim c) : Client := {c with claimed := true}

/-- Per-frame return representation, including a deferred but still charged owner. -/
inductive Owner where
  /-- Live frame. -/
  | held
  /-- Transferred but still charged. -/
  | deferred
  /-- Credit restored. -/
  | returned
  deriving DecidableEq, Repr

/-- No transfer is repeated. Only completion restores the credit: a deferred owner stays
deferred until an immediate completion returns it, and a returned owner stays returned. -/
def returnOwner (o : Owner) (immediate : Bool) : Owner :=
  match o with
  | .returned => .returned
  | _ => if immediate then .returned else .deferred

/-- The accounting bin selected for one debit. Several exact refusal names share a bin: every
E2E refusal (`wire`, `replay`, echo and status) posts to the single `e2e` route total, while the
exact name stays on `Charge.cause` (`req~wire-e2e-refusal-named~1`). -/
inductive Counter where
  /-- Pre-substitution source refusal. -/
  | membership
  /-- Missing E2E header. -/
  | unprotected
  /-- Ordinary E2E refusal. -/
  | e2e
  /-- Other element preflight or inner processing. -/
  | element (why : Failure)
  deriving Repr, DecidableEq

/-- One accounting delta and disposition for the whole refused frame. -/
structure Charge where
  /-- Affected route. -/
  route : RouteKey
  /-- The precise refusal reported for this frame. -/
  cause : Failure
  /-- The selected accounting bin (`counterFor cause`); distinct causes may share it. -/
  counter : Counter
  /-- One increment. -/
  count : Nat
  /-- Transfer to the reserved return path. -/
  owner : Owner
  deriving Repr, DecidableEq

/-- Preflight is separate from wire refusal accounting. -/
def counterFor : Failure → Counter
  | .membership => .membership
  | .unprotected => .unprotected
  | .wire _ | .replay _ | .misaddressed | .stale | .wrongCall | .outerStatus => .e2e
  | why => .element why

/-- Transfer the charged frame intact. A later return completion restores credit. -/
def debit (k : RouteKey) (why : Failure) : Charge :=
  ⟨k,why,counterFor why,1,returnOwner .held false⟩

/-- Logical route counters. All names in the E2E family share that route total. -/
abbrev Counters := RouteKey → Counter → Nat

/-- Apply a returned delta exactly once to the receiver's current route totals. -/
def post (counts : Counters) (d : Charge) : Counters :=
  fun k bin =>
    if k = d.route ∧ bin = d.counter then sat (counts k bin + d.count)
    else counts k bin

/-- Disjoint per-route stores. Each actual receiving route, identified by its tied
plan (declaration, sender relations and configured authority), owns its own counters. Two
services sharing a response resource number therefore never merge their totals. -/
abbrev Ledger := Plan → Counters

/-- Post a charge only into the store of the tied plan whose key it names. A charge naming a
different key is refused and changes no store. -/
def postTo (l : Ledger) (p : Plan) (d : Charge) : Ledger :=
  if d.route = p.key then fun q => if q = p then post (l q) d else l q else l

/-- Single-use frame accounting history tracking charged frame identities so a refused
frame can be posted at most once. -/
structure ChargeHistory where
  /-- Current per-plan refusal ledger. -/
  ledger : Ledger := fun _ _ _ => 0
  /-- Frame identities already debited. -/
  chargedFrames : List Nat := []

/-- A single-frame debit: its cause is charged to the frame, it names the bin that
`counterFor` selects for that cause, and it carries exactly one increment. -/
def Charge.unitEligible (d : Charge) : Bool :=
  d.cause.chargesFrame && d.counter == counterFor d.cause && d.count == 1

/-- Debit a refused frame identity at most once into the tied plan's store. Only a
`Charge.unitEligible` charge naming the tied plan's key is posted; any other charge is
refused before the frame is recorded, so it changes nothing. -/
def postOnce (h : ChargeHistory) (frameId : Nat) (p : Plan) (d : Charge) : ChargeHistory :=
  if frameId ∈ h.chargedFrames || d.route != p.key || !d.unitEligible then h
  else { ledger := postTo h.ledger p d, chargedFrames := frameId :: h.chargedFrames }

/-- Release the arrival claim in the same tenure and retain separate refusal records. -/
def refuse {c : Client} (token : Claim c) (why : Failure) : Client :=
  {claimed token with claimed := false, last := some why}

/-- Completion at TTL reports the last advisory ahead of any later ordinary refusal. -/
inductive Timeout where
  /-- Last advisory kind. -/
  | advisory (kind : Nat)
  /-- Last ordinary refusal. -/
  | refusal (cause : Failure)
  /-- No earlier refusal. -/
  | deadline
  deriving Repr, DecidableEq

/-- Only ordinary success carries an application value. Final refusal implies Aborted. -/
inductive Outcome (α : Type) where
  /-- Application value, or a verified Value label on native routes. -/
  | value (result : α)
  /-- Ordinary failure with status and optional serialized detail. -/
  | ordinary (status : UCode) (detail : Option Bytes)
  /-- Terminal Aborted with the protected refusal kind. -/
  | finalRejection (kind : Nat)
  /-- Nonterminal advice, never a successful value. -/
  | advisory (kind : Nat)
  deriving Repr, DecidableEq

/-- Publication of an application value is restricted to a successful result. -/
def Outcome.application {α : Type} : Outcome α → Option α
  | .value v => some v
  | _ => none

/-- Completion status at the client boundary. Only advice leaves the call pending. -/
def Outcome.completionStatus {α : Type} : Outcome α → Option UCode
  | .value _ => some .ok
  | .ordinary status _ => some status
  | .finalRejection _ => some .aborted
  | .advisory _ => none

/-- Classify a verified row without asking a consumer to reinterpret the packet. An ordinary
error reports the protected status, which status agreement has already tied to the outer value. -/
def outcome {α : Type} (p : Packet) (value : α) (detail : Option Bytes) : Outcome α :=
  match field p.bytes 29 1 with
  | 0 => .value value
  | 1 => .ordinary ((UCode.ofNat? (field p.bytes 30 2)).getD .unknown) detail
  | 2 => .finalRejection (field p.bytes 32 1)
  | _ => .advisory (field p.bytes 32 1)

/-- Release the tied arrival. Advice is the only accepted nonterminal case. -/
def accept {α : Type} {c : Client} (token : Claim c) : Outcome α → Client
  | .advisory k => {claimed token with claimed := false, advisory := some k}
  | _ => {claimed token with claimed := false, openCall := false}

/-- Last admitted advisory takes precedence at expiry. -/
def timeoutName (c : Client) : Timeout :=
  match c.advisory with
  | some k => .advisory k
  | none => (c.last.map Timeout.refusal).getD .deadline

/-- A timer and an arrival at one instant form a single event, carrying the current claim.
A missing wall reading expires the bound. The caller supplies a timer only without an arrival. -/
inductive Event (c : Client) (α : Type) where
  /-- No arrival competes at this instant. -/
  | timer
  /-- A tied, checked arrival. -/
  | arrival (token : Claim c) (decision : Except Failure (Outcome α))

/-- Return the terminal state along with its timeout indication, if any. -/
structure Update where
  /-- New tenure state. -/
  call : Client
  /-- Terminal timer event. -/
  timeout : Option Timeout := none

/-- Acceptance at equality precedes expiry. A refused arrival releases its claim.
Only an idle timer, the time gate or the instant's own reading can expire a call. Earlier
refusals never run the clock.
An idle observation at exactly `t = D` commits nothing: the timer ends a still-pending call only
on the first decision strictly after `D`, or on a failed wall-clock read. A provisional arrival
claim never delays expiry: the expiring timer revokes the claim and closes the call once
(`dsn~communication-layer-rpc-client-timeout-deadline-exceeded~2`). Any other refusal keeps
the call pending only at a timely readable instant (`t ≤ D`). Delivered with a reading after `D`
or a failed read, the refusal is recorded and the call expires at that same instant, as a late
or unreadable success does, so no verdict paired with a late or failed reading can leave an
expired call open for a later rolled-back reading to complete. -/
def step {α : Type} (c : Client) (now : Option Nat) (event : Event c α) : Update :=
  let stop := fun x : Client => Update.mk {x with openCall := false} (some (timeoutName x))
  match event with
  | .timer =>
    if c.openCall && now.all (fun t => c.deadline < t) then stop {c with claimed := false}
    else {call := c}
  | .arrival _ (.error .ttl) => stop {c with claimed := false}
  | .arrival _ (.error .clockFailure) => stop {c with claimed := false}
  | .arrival token (.error why) =>
    if now.any (fun t => t ≤ c.deadline) then {call := refuse token why}
    else stop (refuse token why)
  | .arrival token (.ok result) =>
    if now.any (fun t => t ≤ c.deadline) then {call := accept token result}
    else stop {c with claimed := false}

/-- Due-first step: a call strictly past `D`, or with a failed wall read, expires by the timer
alone before the arrival acts (matching `commitHeldDueFirst`). -/
def stepDueFirst {α : Type} (c : Client) (now : Option Nat) (event : Event c α) : Update :=
  if c.openCall && now.all (fun t => c.deadline < t) then step (α := Unit) c now .timer
  else step c now event

/-- Serialized idle event, signalled by the caller. Reusing the returned state prevents repeat
timeout reports. Expiry strictly after `D` or on a failed read also revokes a provisional
claim; at `t = D` the call stays pending. -/
def expire (c : Client) (now : Nat) : Update := step (α := Unit) c (some now) .timer

/-! ### Atomic arrival claim threaded through the reply pipelines

`Claim c` is evidence over the *free* pre-state, so it cannot be handed to a later transition on
the claimed state. `HeldClaim c` is the matching evidence over the claimed state itself: the
reservation is published (`claimed = true`) for exactly the tied tenure. `acquireClaim` takes
the claim in one exclusive step and returns the claimed state with its `HeldClaim` token; a
concurrent arrival correlating against that state is refused (`correlate` needs
`claimed = false`). `commitHeld` consumes the token on the claimed state and releases the
reservation on every exit, so the one serialized decision order
(`dsn~communication-layer-rpc-client-terminal-event~2`) is carried by the state itself
(`req~rpc-claim-correlation-key~1`, `req~rpc-mismatch-claim~1`). A split
implementation re-validates the current state with `HeldClaim.check` before committing. -/

/-- A published arrival claim on the claimed state, for exactly the tied tenure. -/
structure HeldClaim (c : Client) where
  /-- Observed tie. -/
  observed : Tenure
  /-- Exactly this generation. -/
  same : observed = c.tenure
  /-- Method-specific declaration. -/
  method : c.plan.key.resource = c.tenure.method
  /-- Response route evidence. -/
  response : c.plan.key.kind = .response
  /-- Call is still pending. -/
  pending : c.openCall = true
  /-- The reservation is published: this arrival owns the claim. -/
  busy : c.claimed = true

/-- Hand a free-state claim to the claimed state it publishes. -/
def Claim.held {c : Client} (token : Claim c) : HeldClaim (claimed token) :=
  ⟨token.observed, token.same, token.method, token.response, token.pending, rfl⟩

/-- Take the arrival claim in one exclusive step: the claimed state and its held token. -/
def acquireClaim (c : Client) (t : Tenure) : Option ((c' : Client) × HeldClaim c') :=
  (correlate c t).map fun token => ⟨claimed token, token.held⟩

/-- Re-validate a held claim against the current state, for a split lowering that commits in a
later step: the call is still pending, still claimed and still the observed tenure. -/
def HeldClaim.check (c : Client) (t : Tenure) : Option (HeldClaim c) :=
  if h : t = c.tenure ∧ c.plan.key.resource = c.tenure.method ∧
      c.plan.key.kind = .response ∧ c.openCall = true ∧ c.claimed = true then
    match h with
    | ⟨same,method,kind,live,busy⟩ => some ⟨t,same,method,kind,live,busy⟩
  else none

/-- Release a held claim with a frame refusal, keeping the call's tenure. -/
def HeldClaim.refuse {c : Client} (_held : HeldClaim c) (why : Failure) : Client :=
  {c with claimed := false, last := some why}

/-- Release a held claim on acceptance. Advice is the only accepted nonterminal case. -/
def HeldClaim.accept {α : Type} {c : Client} (_held : HeldClaim c) : Outcome α → Client
  | .advisory k => {c with claimed := false, advisory := some k}
  | _ => {c with claimed := false, openCall := false}

/-- An event on the claimed state: the idle timer, or the checked arrival holding the claim. -/
inductive HeldClaimEvent (c : Client) (α : Type) where
  /-- No arrival competes at this instant. -/
  | timer
  /-- The arrival that holds the published claim, with its decision. -/
  | arrival (held : HeldClaim c) (decision : Except Failure (Outcome α))

/-- Commit a decision on the claimed state. It follows `step` exactly, but its input is the state
with the reservation published, and every exit (refusal, advisory, terminal, expiry) releases the
reservation. An expiring timer revokes the claim and closes the call once. -/
def commitHeld {α : Type} (c : Client) (now : Option Nat) (event : HeldClaimEvent c α) : Update :=
  let stop := fun x : Client => Update.mk {x with openCall := false} (some (timeoutName x))
  match event with
  | .timer =>
    if c.openCall && now.all (fun t => c.deadline < t) then stop {c with claimed := false}
    else {call := c}
  | .arrival _ (.error .ttl) => stop {c with claimed := false}
  | .arrival _ (.error .clockFailure) => stop {c with claimed := false}
  | .arrival held (.error why) =>
    if now.any (fun t => t ≤ c.deadline) then {call := held.refuse why}
    else stop (held.refuse why)
  | .arrival held (.ok result) =>
    if now.any (fun t => t ≤ c.deadline) then {call := held.accept result}
    else stop {c with claimed := false}

/-- Due-first commit: a call strictly past `D`, or with a failed wall read, expires by the timer
alone before the held arrival acts; otherwise the held arrival commits. -/
def commitHeldDueFirst {α : Type} (c : Client) (now : Option Nat) (event : HeldClaimEvent c α) :
    Update :=
  if c.openCall && now.all (fun t => c.deadline < t) then commitHeld (α := Unit) c now .timer
  else commitHeld c now event

/-- Server-side wire disposition, separate from the client's numerical validation. -/
inductive Answer where
  /-- Send nothing. -/
  | silent
  /-- Ordinary status 3. -/
  | invalidArgument
  /-- Protected refusal with finality and kind. -/
  | control (isFinal : Bool) (kind : Nat)
  deriving Repr, DecidableEq

/-- Shared replay fact, evaluated on the history just before judgment: the refused tag was never
delivered by this slot and never will be. Which of these facts make an answer final is a
profile decision supplied to `answer` as a `FinalityRule`. In the `.retired` case
`x.retiredHigh` is the displaced reference window high captured by `account` on the last
immediate restart; reading it as the retired incarnation's lifetime high needs the strict
history premise (no re-adoption, `Chain` and `StrictPast` in the theorem layer). -/
def undeliverable (p : Policy) (x : Slot) (s : Stamp) (why : Cause) : Bool :=
  match reference x.state with
  | none => false
  | some r =>
    match why with
    | .stale =>
      !p.increasing && decide (s.incarnation ≠ r.incarnation ∧ s.counter < p.limit.value) &&
        x.first.any (· != s.incarnation)
    | .retired =>
      p.increasing && p.strict && decide (r.retired = some s.incarnation) &&
        x.retiredHigh.any (fun h => h < s.counter)
    | .older =>
      p.increasing && p.strict && decide (s.incarnation < r.incarnation) &&
        r.retired.all (fun i => i < s.incarnation)
    | _ => false

/-- A finality classifier over shared replay facts, supplied by the deploying profile. -/
abbrev FinalityRule := Policy → Slot → Stamp → Cause → Bool

/-- The neutral rule classes no refusal as final: every answer is advisory unless a profile
supplies a stronger rule over `undeliverable`. -/
def advisoryOnly : FinalityRule := fun _ _ _ _ => false

/-- Corruption and mismatch cannot be echoed. Undeclared numbers get ordinary error status.
The supplied rule can only narrow finality: an answer is final only when the rule selects it and
the shared `undeliverable` proof holds, so a refusal without proof of non-delivery stays advisory
for every rule (`req~wire-e2e-refusal-without-proof-advisory~1`). -/
def answer (final : FinalityRule) (p : Policy) (x : Slot) (s : Stamp) (why : Cause) : Answer :=
  if p.route ≠ .request then .silent
  else match refusalKind why with
    | none => .silent
    | some 0 => .invalidArgument
    | some k => .control (final p x s why && undeliverable p x s why) k

/-- Map a server decision to its exact protected response fields. -/
def toReply (server client : Nat) (sent : Stamp) : Answer → Option Reply
  | .silent => none
  | .invalidArgument => some ⟨server,client,sent,1,.invalidArgument,0⟩
  | .control final kind => some ⟨server,client,sent,if final then 2 else 3,.aborted,kind⟩

end UPProtocol.Wires.Rpc
