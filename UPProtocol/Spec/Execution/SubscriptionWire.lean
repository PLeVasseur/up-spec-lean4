import UPProtocol.Spec.Execution.Wire

/-!
# Versioned uSubscription relay

## Main definitions
`relay` builds the envelope and the payload as format-neutral schema fields
(`UPProtocol.Basics.Field`); the serialized wire format that renders them is chosen by the
binding, not here. `decode` isolates client states.

## up-spec References
* up-l3/usubscription/v3/README.adoc:162-185,263-280
* up-l3/usubscription/v4/topics-states-and-notifications.adoc:65-103,166-184
* dsn~up-attributes-request-ttl~2
* dsn~up-attributes-ttl-finer-unit-overflow~1
* dsn~usubscription-v4-subscription-expiration-granularity~2
* req~usubscription-v4-subscribe-expiration-off-grid-rejected~1
* up-core-api/uprotocol/core/usubscription/{v3,v4}/usubscription.proto
-/

namespace UPProtocol.Execution.Subscription

/-- Service generation. -/
inductive Version where
  /-- Nested state. -/
  | v3
  /-- Scalar state. -/
  | v4
  deriving DecidableEq, Repr

/-- Relationship status excludes the separate stop confirmation. -/
inductive Relation where
  /-- Unsubscribed, possibly still tracked. -/
  | off
  /-- Subscribe pending. -/
  | pending
  /-- Subscribed. -/
  | active
  deriving DecidableEq, Repr

/-- Command kind, separate from its logical sequence and wire attempt. -/
inductive Kind where
  /-- Subscribe. -/
  | start
  /-- Unsubscribe. -/
  | stop
  deriving DecidableEq, Repr

/-- Holder preferences in normalized nonnegative Unix milliseconds. -/
structure Options where
  /-- Absolute end, inclusive. -/
  expiry : Option Nat := none
  /-- Requested sampling interval in either version. -/
  period : Option UInt32 := none
  deriving DecidableEq, Repr

/-- Independent of endpoint checks. A wildcard instance is legal on a v4 topic. -/
def validTopic (v : Version) (u : Uri) : Bool :=
  match v with
  | .v3 => u.topic
  | .v4 => u.valid && u.host != "" && u.host != "*" && u.service != 65535 &&
    u.resource ≥ 32768 && u.resource != 65535

/-- Versioned client code point. -/
def tag (v : Version) (r : Relation) : Nat :=
  (if v == .v3 then 0 else 1) + match r with
    | .off => 0
    | .pending => 1
    | .active => 2

/-- Decode a present status object or v4 scalar. Missing v3 inner state defaults to zero. -/
def decode (v : Version) (field : Option Nat) : Option Relation :=
  let n := field.getD 0
  if n == tag v .off then some .off
  else if n == tag v .pending then some .pending
  else if n == tag v .active then some .active else none

/-- Schema field for the status of a Subscribe response, excluding the returned topic. -/
def statusField (v : Version) (r : Relation) : UPProtocol.Basics.Field :=
  match v with
  | .v3 => .message 1 [.scalar 1 (tag v r)]
  | .v4 => .scalar 2 (tag v r)

/-- Last whole millisecond of 9999-12-31 UTC in the nonnegative Timestamp domain. -/
def maxTimestamp : Nat := 253402300799999

/-- Only Subscribe carries an expiration. Check before constructing a relay. -/
def Options.validFor (o : Options) (k : Kind) : Bool :=
  k == .stop || o.expiry.all (· ≤ maxTimestamp)

/-- Validate the full mathematical duration before any narrowing. -/
def validTTL (ms : Nat) : Bool := 0 < ms && ms ≤ 4294967295

/-- Primitive field projection. The checked producer is `relay`. -/
def timestamp (ms : Nat) : List UPProtocol.Basics.Field :=
  [.scalar 1 (ms / 1000), .scalar 2 (ms % 1000 * 1000000)]

/-- Decode a Google Timestamp `(seconds, nanos)` at the wire boundary:
rejects negative components, out-of-range nanos (`≥ 10^9`), and off-grid sub-millisecond
nanoseconds (`nanos % 1000000 ≠ 0`). -/
def decodeTimestamp (seconds nanos : Int) : Option Nat :=
  if 0 ≤ seconds && seconds ≤ 253402300799 && 0 ≤ nanos && nanos < 1000000000 &&
      nanos % 1000000 == 0 then
    some (seconds.toNat * 1000 + nanos.toNat / 1000000)
  else none

/-- Decode a present instant exactly. Absence and malformed input remain distinct. -/
def decodeOptions (expiry : Option (Int × Int)) (period : Option UInt32) : Option Options :=
  match expiry with
  | none => some { period }
  | some (seconds, nanos) => (decodeTimestamp seconds nanos).map fun ms =>
    { expiry := some ms, period }

/-- Nested v3 attributes. Any details are pre-encoded by the caller. -/
structure V3Attributes where
  /-- Common time and sampling options. -/
  options : Options
  /-- Producer-specific details, excluded from the directory's shared relay policy. -/
  details : List Bytes := []

/-- Preserve present zero. An entirely absent attribute set needs no wrapper. -/
def v3Fields (a : V3Attributes) : List UPProtocol.Basics.Field :=
  let body := (a.options.expiry.toList.map fun t => .message 1 (timestamp t)) ++
    a.details.map (.bytes 2) ++
    a.options.period.toList.map (fun p => .scalar 3 p.toNat)
  if a.options.expiry.isSome || !a.details.isEmpty || a.options.period.isSome then
    [.message 3 body] else []

/-- V4 uses direct scalar fields, without a details list. -/
def v4Fields (o : Options) : List UPProtocol.Basics.Field :=
  (o.expiry.toList.map fun t => .message 2 (timestamp t)) ++
    o.period.toList.map fun p => .scalar 3 p.toNat

/-- Tag list is derived from the same fields that form the payload. Subscriber identity is
carried in the RPC source UUri, not in reserved field 2. -/
def fields (v : Version) (u : Uri) (k : Kind) (o : Options) : List UPProtocol.Basics.Field :=
  let topic := [.message 1 u.fields]
  match k, v with
  | .stop, _ => topic
  | .start, .v3 => topic ++ v3Fields { options := o }
  | .start, .v4 => topic ++ v4Fields o

/-- Checked remote request projection. -/
structure Relay where
  /-- Concrete local service identity. -/
  source : Uri
  /-- Concrete service at the topic authority. -/
  sink : Uri
  /-- Validated request TTL in milliseconds, carried outside the method payload. -/
  ttl : Nat
  /-- Format-neutral payload schema fields in field order, each carrying its field number. -/
  body : List UPProtocol.Basics.Field
  deriving DecidableEq, Repr

/-- Both endpoints use service type zero. Reject invalid endpoints before making a call. -/
def relay (v : Version) (host : String) (src dst : UInt16) (u : Uri) (k : Kind)
    (o : Options) (ttl : Nat := 300000) : Option Relay :=
  let major := if v == .v3 then 3 else 4
  let a : Uri := ⟨host, 0, src, major, 0⟩
  let b : Uri := ⟨u.host, 0, dst, major, if k == .start then 1 else 2⟩
  if a.reply && b.method && validTopic v u && host != "" && u.host != "" &&
      (host != u.host || src != dst) && validTTL ttl && o.validFor k then
    some ⟨a, b, ttl, fields v u k o⟩
  else none

end UPProtocol.Execution.Subscription
