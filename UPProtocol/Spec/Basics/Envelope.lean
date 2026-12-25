import UPProtocol.Spec.Basics.Registry

/-! # Explicit capacity, wire agreement and checked origination -/
namespace UPProtocol.Basics

/-- Capacity is a caller choice, independent of the wire and machine word width. -/
inductive Capacity where
  /-- No credentials or trace. -/
  | compact
  /-- Up to 512 credential octets. -/
  | ecu
  /-- Up to 2048 credential octets. -/
  | standard
  /-- Up to 4096 credential octets. -/
  | largeToken
  deriving DecidableEq

/-- Credential and trace ceilings in UTF-8 bytes. -/
def capacities : Capacity → Nat × Nat
  | .compact => (0, 0)
  | .ecu => (512, 128)
  | .standard => (2048, 128)
  | .largeToken => (4096, 128)

/-- Protocol generation, envelope grammar and serialization are independent of tag 12. -/
structure WireId where
  /-- Agreed API generation. -/
  generation : Nat
  /-- Agreed outer grammar. -/
  envelope : Nat
  /-- Agreed serialization. -/
  format : Nat
  deriving DecidableEq

/-- Reject unconsumed input, unnegotiated grammars and invalid decoded presence. -/
def decodeExact (agreed actual : WireId) (parse : Bytes → Option (Raw × Option Bytes × Nat))
    (input : Bytes) : Option UMessage := do
  guard (agreed = actual)
  let (raw, payload, consumed) ← parse input
  guard (consumed = input.length)
  let a ← decode? raw
  guard (valid a payload.isSome)
  return ⟨some a, payload⟩

/-- Assignment and private agreement are different sources of authority. -/
def encodingAllowed (assigned agreed : List Id16) (n : Id16) : Bool :=
  match Registry.encodingClass n with
  | .registry => Registry.assignedEncoding n && assigned.contains n
  | .privateUse | .contract => agreed.contains n
  | .reserved => false

/-- Never widen or truncate to fit. A length is also representable in the common counter. -/
def textFits (n limit : Nat) : Bool := decide (n ≤ limit ∧ n < 2^32)

/-- Reject terminal controls, directional formatting and Unicode line separators. -/
def tokenChar (c : Char) : Bool :=
  let n := c.toNat
  decide (32 ≤ n ∧ (n < 127 ∨ 159 < n) ∧ n ≠ 0x61c ∧ n ≠ 0x200e ∧ n ≠ 0x200f ∧
    (n < 0x2028 ∨ 0x202e < n) ∧ (n < 0x2066 ∨ 0x2069 < n))

/-- Tokens are length-delimited, present and nonempty. -/
def validToken (t : String) : Bool := !t.isEmpty && t.toList.all tokenChar

/-- Counter width applies to both fields before either local storage budget. -/
def textBudget (limits : Nat × Nat) (token trace : Nat) : UCode :=
  if token ≥ 2^32 ∨ trace ≥ 2^32 then .outOfRange
  else if token > limits.1 ∨ trace > limits.2 then .resourceExhausted
  else .ok

/-- The supplied byte count is checked before invoking the UTF-8 decoder. -/
def tokenFromBytes (p : Capacity) (bs : ByteArray) : Except UCode String :=
  let status := textBudget (capacities p) bs.size 0
  if status ≠ .ok then .error status
  else match String.fromUTF8? bs with
    | none => .error .invalidArgument
    | some t => if validToken t then .ok t else .error .invalidArgument

/-- Check independently decidable header faults before sizing. Do not scan either text
until both lengths are representable and within the selected local budgets. -/
def originate (p : Capacity) (assigned agreed : List Id16) (a : UAttributes)
    (payload : Option Bytes) : UCode :=
  if !validWith nonEmptyExtensionPolicy {a with traceparent := none} payload.isSome ||
      !a.encoding.all (encodingAllowed assigned agreed) ||
      (a.kind == .response && !a.commstatus.any (fun n => decide (0 ≤ n ∧ n ≤ 16))) ||
      a.token.any String.isEmpty || a.traceparent.any String.isEmpty then .invalidArgument
  else
    let status := textBudget (capacities p)
      ((a.token.map String.utf8ByteSize).getD 0) ((a.traceparent.map String.utf8ByteSize).getD 0)
    if status ≠ .ok then status
    else if !validWith nonEmptyExtensionPolicy a payload.isSome || !a.token.all validToken then
      .invalidArgument
    else .ok

/-- Resolve one concrete endpoint against its own authenticated authority and authorize the
result. The filter never supplies an authority to a candidate. -/
def resolveEndpoint (ingress : String) (filter candidate : UUri) (allowed : UUri → Bool) :
    Option UUri :=
  let u := if candidate.authorityName.isEmpty then { candidate with authorityName := ingress }
           else candidate
  if !ingress.isEmpty && u.authorityName == ingress && decide u.concrete &&
      filter.checkedMatch u == some true && allowed u then some u else none

/-- Public diagnostics expose only a bounded status code and length, never message content. -/
def diagnostic (status : UCode) (m : UMessage) : Nat × Option Nat :=
  (status.toNat, m.payload.map fun bs => min bs.length (2^32 - 1))

/-- Authority origins are independent. A local omission resolves only against the
configured local name. A remote omission requires the authenticated routing key. -/
inductive Ingress where
  /-- Local production under a named authority. -/
  | localHost (host : String)
  /-- Peer identity and optional authority independently observed on the route. -/
  | remote (peer : String) (key : Option String)

/-- Validate both ends before exposing a resolved message to a listener. -/
def resolveIngress (origin : Ingress) (destination : String) (src : UUri)
    (dst : Option UUri) (a : UAttributes) : Option UAttributes := do
  let raw ← a.source
  let sender ← match origin with
    | .localHost h => some h
    | .remote peer key =>
      if key.any (· != peer) || (raw.authorityName.isEmpty && key.isNone) then none
      else some peer
  let source ← resolveEndpoint sender src raw (fun _ => true)
  let sink ← match dst, a.sink with
    | none, none => some none
    | some f, some u =>
      if a.kind == .publish then
        if publishSink (some u) && u.authorityName == destination && f.checkedMatch u == some true
        then some (some u)
        else none
      else (resolveEndpoint destination f u (fun _ => true)).map some
    | _, _ => none
  return { a with source := some source, sink }

/-- Check the resolved record and the authenticated claims before listener selection. -/
def authorizeIngress (origin : Ingress) (destination : String) (src : UUri)
    (dst : Option UUri) (secure : Option Scalar32) (credential : Option String)
    (allow : UAttributes → Bool) (a : UAttributes) (body : Bool) : Option UAttributes :=
  (resolveIngress origin destination src dst a).filter fun checked =>
    checked.token.all validToken && validWith nonEmptyExtensionPolicy checked body &&
      allow checked && checked.permissionLevel == secure && checked.token == credential

/-- Non-owner observations never carry credentials. -/
def observeIngress (a : UAttributes) : UAttributes :=
  { a with token := none, permissionLevel := none }

/-- First refusal at the public validation, installation and copy boundary. -/
structure Checks where
  /-- Syntax, attributes, and setup bounds. -/
  valid : Bool := true
  /-- Stable source observation. -/
  stable : Bool := true
  /-- Committed data conforms to the negotiated format. -/
  intact : Bool := true
  /-- Current route binding. -/
  openRoute : Bool := true
  /-- ACL after resolution. -/
  authorized : Bool := true
  /-- Required exact byte count. -/
  size : Nat := 0
  /-- Caller-supplied length. -/
  capacity : Nat := 0
  /-- Allocation ceiling, including raw-field storage. -/
  available : Nat := 0

/-- Check the envelope before route status. Integrity precedes output-size errors. -/
def refusal (c : Checks) : UCode :=
  if !c.valid then .invalidArgument
  else if !c.openRoute then .notFound
  else if !c.authorized then .permissionDenied
  else if !c.stable then .aborted
  else if !c.intact then .dataLoss
  else if c.size ≥ 2^32 ∨ c.size > c.capacity then .outOfRange
  else if c.size > c.available then .resourceExhausted
  else .ok

/-- Exact construction failure before narrowing. -/
inductive UriIssue where
  /-- Authority exceeds the byte ceiling. -/
  | hostLength
  /-- Malformed host. -/
  | grammar
  /-- Type is wider than sixteen bits. -/
  | typeWidth
  /-- Instance is wider than sixteen bits. -/
  | instanceWidth
  /-- Instance zero is reserved. -/
  | zeroInstance
  /-- Version is wider than eight bits. -/
  | versionWidth
  /-- Resource is wider than sixteen bits. -/
  | resourceWidth
  deriving DecidableEq, BEq

/-- Keep raw range and structural validation failures distinct. -/
def checkedUri (host : String) (t i v r : Nat) : Except UriIssue UUri :=
  if host.utf8ByteSize > 128 then .error .hostLength
  else if !host.isEmpty && !UUri.hostOnly host then .error .grammar
  else if ht : t < 65536 then
    if hi : i < 65536 then
      if i = 0 then .error .zeroInstance
      else if hv : v < 256 then
        if hr : r < 65536 then .ok ⟨host, ⟨t, ht⟩, ⟨i, hi⟩, ⟨v, hv⟩, ⟨r, hr⟩⟩
        else .error .resourceWidth
      else .error .versionWidth
    else .error .instanceWidth
  else .error .typeWidth

end UPProtocol.Basics
