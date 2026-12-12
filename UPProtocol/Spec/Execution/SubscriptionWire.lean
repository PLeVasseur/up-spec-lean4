import UPProtocol.Spec.Execution.Wire

/-!
# Versioned uSubscription relay

## Main definitions
`relay` builds the envelope and serialized payload. `decode` isolates client states.

## up-spec References
* up-l3/usubscription/v3/README.adoc:162-178,264,389-415
* up-l3/usubscription/v4/topics-states-and-notifications.adoc:62-92,165-168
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
  /-- Requested sampling interval in v4. -/
  period : Option UInt32 := none
  deriving DecidableEq, Repr

/-- Independent of endpoint checks. A wildcard instance is legal on a v4 topic. -/
def validTopic (v : Version) (u : Uri) : Bool :=
  match v with
  | .v3 => u.topic
  | .v4 => u.host != "" && u.host != "*" && u.service != 65535 &&
    u.resource ≥ 32768 && u.resource != 65535

/-- Versioned client code point. -/
def tag (v : Version) (r : Relation) : Nat :=
  (if v == .v3 then 0 else 1) + match r with
    | .off => 0
    | .pending => 1
    | .active => 2

-- SPEC-GAP [A04-S24]: Default decoding differs. Reject non-client states explicitly.
/-- Decode a present status object or v4 scalar. Missing v3 inner state defaults to zero. -/
def decode (v : Version) (field : Option Nat) : Option Relation :=
  let n := field.getD 0
  if n == tag v .off then some .off
  else if n == tag v .pending then some .pending
  else if n == tag v .active then some .active else none

/-- Wire bytes for the status field of a Subscribe response, excluding the returned topic. -/
def statusBytes (v : Version) (r : Relation) : Bytes :=
  match v with
  | .v3 => Proto.blob 1 (Proto.scalar 1 (tag v r))
  | .v4 => Proto.scalar 2 (tag v r)

/-- Encode a normalized Google Timestamp within the caller's supported calendar range. -/
def timestamp (ms : Nat) : Bytes :=
  Proto.scalar 1 (ms / 1000) ++ Proto.scalar 2 (ms % 1000 * 1000000)

-- SPEC-GAP [A04-S08]: v3 comments mention identity. Field 2 is reserved in both requests.
/-- Tag list is derived from the same fields that form the payload. -/
def fields (v : Version) (u : Uri) (k : Kind) (o : Options) : List (Nat × Bytes) :=
  let topic := [(1, Proto.blob 1 (Proto.uri u))]
  match k, v with
  | .stop, _ => topic
  | .start, .v3 =>
    topic ++ o.expiry.toList.map fun t => (3, Proto.blob 3 (Proto.blob 1 (timestamp t)))
  | .start, .v4 =>
    topic ++ (o.expiry.toList.map fun t => (2, Proto.blob 2 (timestamp t))) ++
      o.period.toList.map fun p => (3, Proto.scalar 3 p.toNat)

/-- Checked remote request projection. -/
structure Relay where
  /-- Concrete local service identity. -/
  source : Uri
  /-- Concrete service at the topic authority. -/
  sink : Uri
  /-- Tagged protobuf fields, including each wire key. -/
  body : List (Nat × Bytes)
  deriving DecidableEq, Repr

/-- Serialize a relay in field order. -/
def Relay.bytes (r : Relay) : Bytes := r.body.flatMap Prod.snd

/-- Both endpoints use service type zero. Reject invalid endpoints before making a call. -/
def relay (v : Version) (host : String) (src dst : UInt16) (u : Uri) (k : Kind)
    (o : Options) : Option Relay :=
  let major := if v == .v3 then 3 else 4
  let a : Uri := ⟨host, 0, src, major, 0⟩
  let b : Uri := ⟨u.host, 0, dst, major, if k == .start then 1 else 2⟩
  if a.reply && b.method && validTopic v u && host != "" && u.host != "" then
    some ⟨a, b, fields v u k o⟩
  else none

end UPProtocol.Execution.Subscription
