import UPProtocol.Spec.Execution.Wire

/-!
# Immutable Streamer admission and egress projections

## Main definitions
An ingress either contains a message or is malformed. Header and payload data
determine representation checks and carrier transfer.

## up-spec References
* up-l2/dispatchers/README.adoc:70-97,133-216,317-370,386-441
  (`dsn~dispatcher-rpc-error-commstatus-permission-denied~3`,
  `dsn~dispatcher-rpc-error-commstatus-internal~3`)
* up-l2/streamer/loss-accounting-and-rpc-errors.adoc:95-108,271-283,390-448,469-617
* up-l2/streamer/workers-and-route-gates.adoc:431-455,628
* up-l2/streamer/egress-metadata-and-invariants.adoc:24-59,139-199,525-550,724-759
* up-l2/streamer/per-frame-checks-and-filters.adoc:52-70,143-255,315-334,376,831
* up-l2/streamer/forwarding-and-payloads.adoc:19-43,115-288,664-715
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

/-- Results from the egress wire grammar and its specified converter.
These are route-specific observations, independent of envelope placement. -/
structure Metadata where
  /-- Original metadata. -/
  raw : Bytes := []
  /-- Parses in the selected egress grammar. -/
  parses : Bool := true
  /-- Interpretation agrees in both grammars. -/
  sameMeaning : Bool := true
  /-- Fits the egress metadata limits. -/
  fits : Bool := true
  /-- A field still requires an update. -/
  update : Bool := false
  /-- Output of a specified meaning- and context-preserving conversion, if available. -/
  conversion : Option Bytes := none
  /-- Protection coverage includes an input changed by conversion. -/
  changed : Bool := false
  deriving DecidableEq, Repr

/-- Exact conjunction for metadata byte reuse in the decision matrix. -/
def Metadata.reusable (m : Metadata) : Bool :=
  m.parses && m.sameMeaning && m.fits && !m.update

/-- Native route admission evidence furnished by the binding. -/
inductive NativePath where
  /-- Stable held view, compatible layout and trusted writer. -/
  | held
  /-- Upward or unknown writer with separate race-free access and validated copy. -/
  | sourceAccess
  /-- Invalid tenure, incompatible representation or missing access evidence. -/
  | invalid
  deriving DecidableEq, Repr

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
  /-- Response status (retaining signed 32-bit unrecognized wire codes). -/
  status : Option RawCode := none
  /-- Consumer permission. -/
  permission : Option UInt32 := none
  /-- Trace parent. -/
  trace : Option String := none
  /-- Retained value. -/
  payload : Payload := .absent
  /-- Metadata layout. -/
  layout : Nat := 0
  /-- Metadata bytes and egress evidence. -/
  metadata : Metadata := {}
  /-- Protection claim independent of retained context. -/
  claimed : Bool := false
  /-- Decoded metadata semantics. -/
  meaning : Bytes := []
  /-- Opaque protection context. -/
  protection : Nat := 0
  deriving DecidableEq, Repr

private def hexField (n : Nat) (xs : List Char) : Bool :=
  xs.length == n && xs.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Same W3C known-prefix profile as Basics.traceValue. Empty means no trace. -/
def traceValid (s : String) : Bool :=
  s.isEmpty || match s.toList.splitOn '-' with
    | v :: tid :: parent :: flags :: rest =>
      hexField 2 v && v != ['f', 'f'] && (v != ['0', '0'] || rest.isEmpty) &&
      hexField 32 tid && tid.any (· != '0') && hexField 16 parent &&
      parent.any (· != '0') && hexField 2 flags
    | _ => false

/-- A targeted Publish names only an authority. All four numeric fields are wildcards. -/
def authorityOnly (u : Uri) : Bool :=
  u.host != "" && u.host != "*" && u.service == 65535 && u.instanceId == 65535 &&
    u.major == 255 && u.resource == 65535

/-- Decoded Classic shape. Payload constructors carry their required representation IDs. -/
def shape (f : Frame) : Bool :=
  let noAuth := f.permission.isNone && f.token.isNone
  let noReply := f.reqid.isNone && f.status.isNone
  match f.kind with
  | .unspecified => false
  | .publish => f.source.topic && f.sink.all authorityOnly && noReply && noAuth
  | .notification => f.source.topic && f.sink.any Uri.reply && noReply && noAuth
  | .request => f.source.reply && f.sink.any Uri.method && f.ttl > 0 &&
    f.priority.isRpcEligible && noReply
  | .response => f.source.method && f.sink.any Uri.reply && f.reqid.any Id.valid && noAuth

/-- Common checked-use boundary before binding-specific capacity tests. -/
def envelope (f : Frame) : Bool := f.id.valid && f.trace.all traceValid && shape f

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
  /-- Setup-time native access classification. -/
  nativePath : NativePath := .held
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
  /-- Total forward slots including active, parked and awaiting release. -/
  capacity : Nat := 8
  /-- Route-level send authorization for this client/route (
  `dsn~dispatcher-rpc-error-commstatus-permission-denied~3`). -/
  routeAuthorized : Bool := true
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
  /-- Client verified and permitted to invoke, but unauthorized to send on this route
  (`dsn~dispatcher-rpc-error-commstatus-permission-denied~3`). -/
  | routeUnauthorized
  /-- Capacity or eviction. -/
  | full
  /-- Unparked failure with reason preserved for the reverse response. -/
  | failed (reason : UCode)
  deriving DecidableEq, Repr

/-- Only serialized carriers enter a deployment filter. -/
def checkPayload (r : Route) (p : Payload) : Option Cause :=
  match p with
  | .absent => none
  | .native n size initialized _ =>
    if r.names.contains n && initialized ≥ size && r.ingress == .slot &&
        r.egress == .slot && r.nativePath != .invalid then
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
  else if !f.metadata.reusable && f.metadata.conversion.isNone then some .metadata
  else checkPayload r f.payload <|>
    if f.payload.size > r.maxPayload then some .payload
    else if (f.token.getD []).length > r.maxToken then some .token
    else if !r.routeAuthorized then some .routeUnauthorized
    else none

/-- Wall time comes from the sampling event. Creation comes only from the identifier. -/
def expiry (f : Frame) (wall : Option Nat) : Option Cause :=
  if f.ttl == 0 then none
  else match wall with
    | none => some .clock
    | some now => if now > f.id.created + f.ttl.toNat then some .expired else none

/-- Precedence (`req~up-streamer-refusal-cause-precedence~1`):
expiry first, then unreadable clock, then closed gate, then static limits. -/
def refusal (r : Route) (closed : Bool) (wall : Option Nat) (f : Frame) : Option Cause :=
  match expiry f wall with
  | some why => some why
  | none => if closed then some .gated else limits r f

/-- Carried data plus observable conversion, placement and copy effects. -/
structure Transfer where
  /-- Original logical message. -/
  frame : Frame
  /-- Physical output layout. -/
  layout : Nat
  /-- Conversion was required. -/
  converted : Bool
  /-- Rebuilding placement is independent of byte conversion. -/
  rebuilt : Bool
  /-- Egress metadata bytes. -/
  metadata : Bytes
  /-- Surviving protection claim. -/
  claimed : Bool
  /-- Native read mechanism when applicable. -/
  readPath : Option NativePath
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
  let m := f.metadata
  let data := if m.reusable then m.raw else m.conversion.getD []
  let path := match f.payload with | .native .. => some r.nativePath | _ => none
  ⟨f, r.outputLayout, !m.reusable, f.layout != r.outputLayout, data,
    f.claimed && (m.reusable || !m.changed), path, r.egress, copy, false⟩

/-- Admissible egress metadata: the original bytes are reused when eligible, and
otherwise the output carries an actual specified conversion. An absent conversion has no
default; such an input admits no transfer. -/
def witnessed (x : Transfer) : Bool :=
  if x.frame.metadata.reusable then x.metadata == x.frame.metadata.raw
  else x.frame.metadata.conversion == some x.metadata

/-- Check a separately observed egress against the binding and opaque identity contract. -/
def faithful (r : Route) (f : Frame) (out : Transfer) : Bool :=
  out.frame == f && out.layout == r.outputLayout && out.destination == r.egress &&
    out.rebuilt == (f.layout != r.outputLayout) && !out.decoded &&
    out.converted == !f.metadata.reusable && witnessed out &&
    out.claimed == (f.claimed && (f.metadata.reusable || !f.metadata.changed)) &&
    out.readPath == (match f.payload with | .native .. => some r.nativePath | _ => none) &&
    out.copies == (if r.egress == .slot && f.payload != .absent then 1 else 0)

/-- Selected disposition's code for a recognizable request (route-only authorization
denial maps to `PermissionDenied` under `dsn~dispatcher-rpc-error-commstatus-permission-denied~3`,
and otherwise unmapped send failures such as `OutOfRange` map to `Internal` under
`dsn~dispatcher-rpc-error-commstatus-internal~3`). -/
def code : Cause → UCode
  | .expired => .deadlineExceeded
  | .clock => .internal
  | .gated => .unavailable
  | .failed reason => match reason with
    | .unavailable | .invalidArgument | .permissionDenied | .unauthenticated
    | .resourceExhausted | .internal | .deadlineExceeded | .unknown => reason
    | _ => .internal
  | .encoding _ | .routeUnauthorized => .permissionDenied
  | .full => .resourceExhausted
  | _ => .invalidArgument

/-- Send failures share a counter even when their return codes differ. -/
def bucket : Cause → Cause
  | .failed _ => .failed .unknown
  | c => c

end UPProtocol.Execution.Streamer
