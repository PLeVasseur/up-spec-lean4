import UPProtocol.Spec.Basics.Identity
import UPProtocol.Spec.Wires.Profile

/-!
# Canonical Data-ID derivation and sender relations

## Main definitions
`deriveID` validates raw tuples. `configureRoute` checks relation and ID uniqueness.

## Main theorems
`membership_first` and `bound_id` separate raw admission from numeric declaration.

## up-spec References
* up-l1/wires/e2e-profile-v1/data-id-derivation.adoc (req~wire-e2e-data-id-profile-v1~2)
* up-l1/wires/e2e-profile-v1/sender-membership.adoc (req~wire-e2e-data-id-membership-exact~1,
  req~wire-e2e-data-id-setup-authority-context-checked~2)
-/

namespace UPProtocol.Wires.E2E

/-- One sending role and the locality declared by that role for these exact route fields. -/
structure Relation where
  /-- Sending role label. -/
  role : String
  /-- Uncompleted sender metadata. -/
  sender : RawSource
  /-- Role-specific declaration. -/
  key : RouteKey
  /-- Independently configured authority at this sender. -/
  configured : Configured
  deriving DecidableEq, Repr

/-- An empty source or applicable fixed sink requires exact pre-substitution membership. -/
def required (k : RouteKey) (s : RawSource) : Bool :=
  s.authority.isEmpty || k.sink.any (fun dest => dest.authority.isEmpty)

/-- Receiver configuration binds an ordered sender set to a single method or topic. -/
structure Plan where
  /-- Receiver declaration. -/
  key : RouteKey
  /-- Relations for this route only. -/
  senders : List Relation
  /-- Configured receiver authority, independent of the route declaration. -/
  configured : Configured
  deriving Repr, DecidableEq

/-- Named failures distinguish malformed declarations, conflicting roles and collisions. -/
inductive Problem where
  /-- No declaration. -/
  | missingLocality
  /-- Invalid locality spelling. -/
  | invalidLocality
  /-- Invalid configured local authority, never read as intentional absence. -/
  | invalidConfiguration
  /-- Configured and declared contexts disagree. -/
  | authorityMismatch
  /-- Canonical locality differs across roles. -/
  | localityConflict
  /-- Route fields disagree. -/
  | routeMismatch
  /-- Wrong route resource. -/
  | incoherentResource
  /-- Invalid derivation input or route key. -/
  | invalidTuple
  /-- Duplicate raw source. -/
  | duplicateSender
  /-- Numerical ID already assigned. -/
  | collision
  deriving DecidableEq, Repr

/-- The failing route and role, with the offending sender and every declared raw sender affected
by the refusal. A shared receiver fault retains every affected declared sender in declaration
order (empty when `p.senders = []`); a single-relation fault retains `[r.sender]`. -/
structure Issue where
  /-- Receiving route. -/
  route : RouteKey
  /-- Receiver or named sending role. -/
  role : String
  /-- First or offending raw sender (`none` for a receiver fault with zero affected senders). -/
  sender : Option RawSource
  /-- Refusal by name. -/
  problem : Problem
  /-- Every declared raw sender affected by this refusal. -/
  affectedSenders : List RawSource := []
  deriving DecidableEq, Repr

/-- Validate route kind, resource range and fixed-sink applicability independently of whether
any sender relations are present. -/
def validRouteKey (k : RouteKey) : Bool :=
  let topic := fun n => decide (0x8000 ≤ n ∧ n < 0xffff)
  let method := fun n => decide (1 ≤ n ∧ n ≤ 0x7fff)
  match context k.locality with
  | none => false
  | some ctx =>
    match k.kind, k.sink with
    | .publish, none => topic k.resource
    | .response, none => method k.resource
    | .notification, some dest =>
      topic k.resource &&
      match normalize ctx dest with
      | some c => (uriBytes c).isSome && decide (c.resource = 0)
      | none => false
    | .request, some dest =>
      method k.resource &&
      match normalize ctx dest with
      | some c => (uriBytes c).isSome && method c.resource && decide (c.resource = k.resource)
      | none => false
    | _, _ => false

/-- Setup authority-context check for one role
(`req~wire-e2e-data-id-setup-authority-context-checked~2`).
Declaration completeness and validity come first; then the configured value is validated; the
two comparison values agree exactly when equal: `none` with explicit `none`, `N` with `N`. -/
def authorityAgreement (c : Configured) (d : Locality) : Except Problem Bool :=
  if d = .missing then .error .missingLocality
  else match context d with
    | none => .error .invalidLocality
    | some declared => match c.context with
      | none => .error .invalidConfiguration
      | some configured => .ok (configured == declared)

/-- Declared raw senders on `p` whose derivation requires empty-authority completion. -/
def emptyAuthoritySenders (p : Plan) : List RawSource :=
  (p.senders.filter (fun rel => required p.key rel.sender)).map Relation.sender

/-- Compare complete canonical authority values on exactly the empty-input relations. -/
def checkRelation (p : Plan) (r : Relation) : Except Issue Nat := do
  let bad := fun why => Issue.mk p.key r.role (some r.sender) why [r.sender]
  let recInvalid :=
    let xs := p.senders.map Relation.sender
    let affected := if r.sender ∈ xs then xs else r.sender :: xs
    Issue.mk p.key "receiver" (some r.sender) .invalidLocality affected
  let receiverAuth := fun why =>
    let xs := emptyAuthoritySenders p
    let affected := if r.sender ∈ xs then xs else r.sender :: xs
    Issue.mk p.key "receiver" (some r.sender) why affected
  if {r.key with locality := p.key.locality} ≠ p.key then throw (bad .routeMismatch)
  if r.key.locality = .missing then throw (bad .missingLocality)
  let some peer := context r.key.locality | throw (bad .invalidLocality)
  let some here := context p.key.locality | throw recInvalid
  if required p.key r.sender then
    match authorityAgreement p.configured p.key.locality with
    | .error why => throw (receiverAuth why)
    | .ok false => throw (receiverAuth .authorityMismatch)
    | .ok true => pure ()
    match authorityAgreement r.configured r.key.locality with
    | .error why => throw (bad why)
    | .ok false => throw (bad .authorityMismatch)
    | .ok true => pure ()
    if peer ≠ here then throw (bad .localityConflict)
  let resource := if p.key.kind == .request then (p.key.sink.map RawSource.resource).getD 0
    else r.sender.resource
  if resource ≠ p.key.resource then throw (bad .incoherentResource)
  let some id := deriveID r.key r.sender | throw (bad .invalidTuple)
  return id

/-- Accumulate names and numerical IDs in declaration order, refusing the first conflict. -/
def collectIDs (p : Plan) (seen : List RawSource) (ids : List Nat) :
    List Relation → Except Issue (List Nat)
  | [] => .ok ids.reverse
  | r :: rs => do
    let bad := fun why => Issue.mk p.key r.role (some r.sender) why [r.sender]
    let n ← checkRelation p r
    if r.sender ∈ seen then throw (bad .duplicateSender)
    if n ∈ ids then throw (bad .collision)
    collectIDs p (r.sender :: seen) (n :: ids) rs

/-- Validate receiver locality, route key (kind, range, fixed-sink applicability), and
receiver authority agreement whenever the applicable fixed sink has an empty authority, BEFORE
iterating sender relations, so empty sender lists cannot skip receiver checks and shared
receiver faults retain every affected declared sender. -/
def validate (p : Plan) : Except Issue (List Nat) :=
  let allSenders := p.senders.map Relation.sender
  let receiver := fun why =>
    Issue.mk p.key "receiver" (p.senders.head?.map Relation.sender) why allSenders
  if p.key.locality = .missing then .error (receiver .missingLocality)
  else if (context p.key.locality).isNone then .error (receiver .invalidLocality)
  else if !validRouteKey p.key then .error (receiver .invalidTuple)
  else if p.key.sink.any (fun dest => dest.authority.isEmpty) then
    match authorityAgreement p.configured p.key.locality with
    | .error why => .error (receiver why)
    | .ok false => .error (receiver .authorityMismatch)
    | .ok true => collectIDs p [] [] p.senders
  else collectIDs p [] [] p.senders

/-- An enabled route binds the validated plan to its exact list of IDs. -/
structure Enabled (p : Plan) where
  /-- Numerical checks never consult other methods. -/
  ids : List Nat
  /-- Preserve validation evidence under use. -/
  valid : validate p = .ok ids

/-- Reject with full context before enabling the table. -/
def enable (p : Plan) : Except Issue (Enabled p) :=
  match h : validate p with
  | .error why => .error why
  | .ok ids => .ok ⟨ids,h⟩

/-- Internal projection for the byte-driven receiver. -/
def configureRoute (p : Plan) : Option (List Nat) :=
  (enable p).toOption.map Enabled.ids

/-- Exact comparison of raw structured source fields before locality completion. -/
def member (p : Plan) (s : RawSource) : Bool :=
  !required p.key s || decide (s ∈ p.senders.map Relation.sender)

/-- Record whether the expected ID was derived or admission stopped earlier. -/
inductive Admission where
  /-- Invalid route configuration. -/
  | setup
  /-- Required raw relation absent. -/
  | undeclaredSource
  /-- Tuple outside the derivation domain. -/
  | invalidMetadata
  /-- Derived and declared numbers. -/
  | bound (numbers : Numbers)
  deriving Repr, DecidableEq

/-- Operate only after envelope, metadata, peer and (for replies) tenure admission. -/
def bindSource (p : Plan) (s : RawSource) : Admission :=
  if !member p s then .undeclaredSource
  else match configureRoute p, deriveID p.key s with
    | none, _ => .setup
    | _, none => .invalidMetadata
    | some ids, some n => .bound ⟨n,ids⟩

/-- Wire refusal for a frame whose source admission bound no numbers, judged only after the
frame was found intact. A Data-ID outside every ID declared for the route's senders is an
undeclared data ID, never an identity mismatch (`req~wire-e2e-undeclared-before-mismatch~1`).
`none` leaves the caller's identity-mismatch refusal in place. -/
def unboundFault (p : Plan) (dataID : Nat) : Option Fault :=
  if (configureRoute p).any (fun ids => dataID ∉ ids) then some .undeclaredID else none

end UPProtocol.Wires.E2E
