import UPProtocol.Spec.Execution.Wire

/-!
# Immutable Streamer admission and egress projections

## Main definitions
An ingress either contains a message or is malformed. Header and payload data
determine representation checks and carrier transfer.

## up-spec References
* up-l2/dispatchers/README.adoc:107-196,313-345,402-441
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:75-105,193-253,395-439,460-608
* up-l2/streamer/workers-and-route-gates.adoc:390-504
* up-l2/streamer/egress-metadata-and-invariants.adoc:127-199,520-652
* up-l2/streamer/per-frame-checks-and-filters.adoc:67-320,493-601,700-736
* up-l2/streamer/forwarding-and-payloads.adoc:115-288,397-475,637-661,792-831
-/

namespace UPProtocol.Execution.Streamer

/-- Bound transport kind. -/
inductive Binding where
  /-- Byte-only leg. -/
  | bytes
  /-- Direct egress slot. -/
  | slot
  deriving DecidableEq, Repr

/-- Serialized data and native storage have distinct identifier spaces. -/
inductive Payload where
  /-- No identifier. -/
  | absent
  /-- Opaque serialized data. -/
  | serialized (encoding : UInt16) (bytes : Bytes)
  /-- Opaque loan. -/
  | native (name : Nat) (extent initialized : Nat) (storage : Nat)
  deriving DecidableEq, Repr

/-- Size is available without reading opaque data. -/
def Payload.size : Payload → Nat
  | .absent => 0
  | .serialized _ b => b.length
  | .native _ n _ _ => n

/-- Header plus preserved protection and representation context. -/
structure Frame where
  /-- Message UUID. -/
  id : Id
  /-- Message class. -/
  kind : UMessageType
  /-- Ingress source. -/
  source : Uri
  /-- Destination when required. -/
  sink : Option Uri := none
  /-- Original priority. -/
  priority : UPriority := .cs4
  /-- Zero bypasses the wall-clock test. -/
  ttl : UInt32 := 0
  /-- Token bytes. -/
  token : Option Bytes := none
  /-- Request correlation. -/
  reqid : Option Id := none
  /-- Response status. -/
  status : Option UCode := none
  /-- Consumer permission. -/
  permission : Option UInt32 := none
  /-- Trace parent. -/
  trace : Option String := none
  /-- Retained value. -/
  payload : Payload := .absent
  /-- Metadata layout. -/
  layout : Nat := 0
  /-- Decoded metadata semantics. -/
  meaning : Bytes := []
  /-- Opaque protection context. -/
  protection : Nat := 0
  deriving DecidableEq, Repr

/-- Structural checks on the modeled envelope after parsing. -/
def envelope (f : Frame) : Bool :=
  f.id.valid && match f.kind with
    | .unspecified => false
    | .publish => f.source.topic && f.sink.isNone
    | .notification => f.source.topic && f.sink.any Uri.reply
    | .request => f.source.reply && f.sink.any Uri.method && f.ttl > 0 &&
      f.priority.isRpcEligible && f.reqid.isNone && f.status.isNone
    | .response => f.source.method && f.sink.any Uri.reply && f.reqid.any Id.valid

/-- Static non-waiting overflow strategies. -/
inductive Overflow where
  /-- Refuse incoming. -/
  | newest
  /-- Evict oldest retained frame. -/
  | oldest
  /-- Binding-specific all-or-nothing refusal. -/
  | atomic
  deriving DecidableEq, Repr

/-- Diagnostics distinguish operator action from each monitor condition. -/
inductive Closure where
  /-- Operator disable. -/
  | disabled
  /-- Monitor condition id. -/
  | tripped (condition : Nat)
  deriving DecidableEq, Repr

/-- Configured branch of the unresolved precedence rules. -/
inductive Order where
  /-- Known expiry first. -/
  | dispatcher
  /-- Closed gate first. -/
  | gate
  /-- Ordinary limit choice first. -/
  | check
  deriving DecidableEq, Repr

/-- Locked deployment projection. -/
structure Route where
  /-- Route identity. -/
  id : Nat
  /-- Exact reserved ingress address. -/
  source : Uri
  /-- Input binding. -/
  ingress : Binding := .bytes
  /-- Output binding. -/
  egress : Binding := .slot
  /-- Layouts with a specified conversion. -/
  layouts : List Nat := [0]
  /-- Egress placement format. -/
  outputLayout : Nat := 0
  /-- Declared native representations. -/
  names : List Nat := []
  /-- Filter id and exact members. -/
  encoding : Option (Nat × List UInt16) := none
  /-- Byte or extent limit. -/
  maxPayload : Nat := 65535
  /-- Token limit in bytes. -/
  maxToken : Nat := 1024
  /-- Representable optional and mandatory fields. -/
  envelopeSlots : Nat := 12
  /-- Retention bound. -/
  slots : Nat := 2
  /-- Positive for retry-eligible deployments. -/
  retries : Nat := 1
  /-- Transient result codes. -/
  transient : List UCode := [.unavailable]
  /-- Independently retryable codes. -/
  eligible : List UCode := [.unavailable]
  /-- Declared non-waiting profile. -/
  overflow : Overflow := .newest
  /-- Authorize exhaustion and ineligibility as discard causes. -/
  amended : Bool := false
  /-- Competing refusal policy. -/
  order : Order := .dispatcher
  deriving Repr

/-- Distinct counters including the full filter identity. -/
inductive Cause where
  /-- No message. -/
  | malformed
  /-- Strictly late. -/
  | expired
  /-- Unreadable wall clock. -/
  | clock
  /-- Closed route. -/
  | gated
  /-- Wrong source. -/
  | unreserved
  /-- Unsupported or insufficiently initialized native carrier. -/
  | native
  /-- No conversion. -/
  | metadata
  /-- Named policy denial. -/
  | encoding (id : Nat)
  /-- Payload too large. -/
  | payload
  /-- Token too long. -/
  | token
  /-- Unrepresentable header. -/
  | envelope
  /-- Capacity or eviction. -/
  | full
  /-- Non-transient send or no retention space. -/
  | failed
  /-- Retry limit reached. -/
  | exhausted
  /-- Policy denies retry. -/
  | ineligible
  deriving DecidableEq, Repr

/-- Only serialized carriers enter a deployment filter. -/
def checkPayload (r : Route) (p : Payload) : Option Cause :=
  match p with
  | .absent => none
  | .native n size initialized _ =>
    if r.names.contains n && initialized ≥ size && r.ingress == .slot && r.egress == .slot then
      none else some .native
  | .serialized id _ =>
    match r.encoding with
    | none => none
    | some (name, ids) => if ids.contains id then none else some (.encoding name)

/-- Count fields to be represented by this binding's envelope. -/
def width (f : Frame) : Nat :=
  5 + [f.sink.isSome, f.token.isSome, f.reqid.isSome, f.status.isSome, f.permission.isSome,
    f.trace.isSome, (match f.payload with | .serialized .. => true | _ => false)].count true

/-- Static checks cannot change while a request is parked. -/
def limits (r : Route) (f : Frame) : Option Cause :=
  if f.source != r.source then some .unreserved
  else if !envelope f || width f > r.envelopeSlots then some .envelope
  else if f.layout != r.outputLayout && !r.layouts.contains f.layout then some .metadata
  else checkPayload r f.payload <|>
    if f.payload.size > r.maxPayload then some .payload
    else if (f.token.getD []).length > r.maxToken then some .token else none

/-- Wall time comes from the sampling event. Creation comes only from the identifier. -/
def expiry (f : Frame) (wall : Option Nat) : Option Cause :=
  if f.ttl == 0 then none
  else match wall with
    | none => some .clock
    | some now => if now > f.id.created + f.ttl.toNat then some .expired else none

-- SPEC-GAP [A04-S01]: Select one counter. Do not derive reverse eligibility from it.
/-- Applicable gate, TTL and per-frame checks at the same sample. -/
def refusal (r : Route) (closed : Bool) (wall : Option Nat) (f : Frame) : Option Cause :=
  let time := expiry f wall
  if r.order == .dispatcher && time == some .expired then some .expired
  else if r.order == .check && (limits r f).isSome then limits r f
  else if closed then some .gated
  else if time == some .expired then some .expired
  else limits r f <|> time

/-- Carried data plus observable conversion, placement and copy effects. -/
structure Transfer where
  /-- Original logical message. -/
  frame : Frame
  /-- Physical output layout. -/
  layout : Nat
  /-- Conversion was required. -/
  converted : Bool
  /-- Address of direct handoff or destination slot. -/
  destination : Binding
  /-- Direct payload copies. -/
  copies : Nat
  /-- Payload-reader invocation. -/
  decoded : Bool
  deriving DecidableEq, Repr

/-- A byte leg receives the original bytes. A slot receives at most one direct copy. -/
def transfer (r : Route) (f : Frame) : Transfer :=
  let copy := if r.egress == .slot && f.payload != .absent then 1 else 0
  ⟨f, r.outputLayout, f.layout != r.outputLayout, r.egress, copy, false⟩

/-- Check a separately observed egress against the binding and opaque identity contract. -/
def faithful (r : Route) (f : Frame) (out : Transfer) : Bool :=
  out.frame == f && out.layout == r.outputLayout && out.destination == r.egress &&
    out.converted == (f.layout != r.outputLayout) && !out.decoded &&
    out.copies == (if r.egress == .slot && f.payload != .absent then 1 else 0)

/-- Selected disposition's code for a recognizable request. -/
def code : Cause → UCode
  | .expired => .deadlineExceeded
  | .clock => .internal
  | .gated | .failed | .exhausted | .ineligible => .unavailable
  | .encoding _ => .permissionDenied
  | .full => .resourceExhausted
  | _ => .invalidArgument

end UPProtocol.Execution.Streamer
